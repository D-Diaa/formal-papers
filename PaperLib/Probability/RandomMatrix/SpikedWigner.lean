module

public import PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Normalized GOE Matrices, Orthogonal Invariance, and Rank-One Spiked Wigner Matrices

This module develops textbook finite-dimensional foundations for normalized Gaussian Orthogonal
Ensemble (GOE) matrices and rank-one additive spiked Wigner perturbations, built purely under
standard Lean axioms:

1. **Normalized GOE matrices** (`namespace ProbabilityTheory`):
   - `ProbabilityTheory.normalizedGoeEntryVariance`,
     `ProbabilityTheory.normalizedGoeMatrixMeasure`, and
     `ProbabilityTheory.IsNormalizedGOEMatrix`, where diagonal entries have variance `2 / n` and
     strictly upper-triangular entries have variance `1 / n`.
   - Full coordinate, symmetry, measurability, integrability, expectation, canonical-law, and
     `1 / √n`-rescaling API linking `IsNormalizedGOEMatrix` to `IsGOEMatrix` from
     `PaperLib.Probability.RandomMatrix.MatrixQuadraticLaw`, together with the exact
     quadratic-form law
     `ProbabilityTheory.IsNormalizedGOEMatrix.hasLaw_quadForm`.
2. **Orthogonal conjugation invariance and matrix-vector Gaussian laws**
   (`namespace ProbabilityTheory`):
   - Exact orthogonal invariance of `goeMatrixMeasure`, `IsGOEMatrix`,
     `normalizedGoeMatrixMeasure`, and `IsNormalizedGOEMatrix` under conjugation `A ↦ Q * A * Qᵀ`
     for every real orthogonal matrix `Q` satisfying `Q * Qᵀ = 1`, proved via Frobenius-norm
     preservation and `ProbabilityTheory.stdGaussian_map`.
   - Exact bilinear-form law `ProbabilityTheory.IsGOEMatrix.hasLaw_bilinearForm` and exact
     multivariate Gaussian distribution of `G.toEuclideanLin z` and `W.toEuclideanLin z` for
     arbitrary and unit vectors `z` (`ProbabilityTheory.IsGOEMatrix.hasLaw_toEuclideanLin`,
     `ProbabilityTheory.IsNormalizedGOEMatrix.hasLaw_toEuclideanLin_of_norm_eq_one`).
3. **Rank-one spiked Wigner matrices and Krylov power expansion** (`namespace Matrix`):
   - Universe-polymorphic rank-one additive spiked matrix `Matrix.spikedWigner lam v W`, with
     entrywise, transpose, symmetry, boundary, matrix-vector, Rayleigh-quotient, and exact
     recursive Krylov / power-iteration decomposition
     `Matrix.spikedWigner_pow_toEuclideanLin_decomp`.
4. **Non-degenerate intended-domain witness** (`namespace ProbabilityTheory`):
   - `ProbabilityTheory.exists_fin_two_spikedWigner_normalizedGOE_witness` on `Fin 2` with a
     unit spike, nontrivial orthogonal rotation, and normalized GOE law.
-/

open MeasureTheory PaperLib.ProbabilityTheory
open scoped Matrix NNReal InnerProductSpace

public section

namespace ProbabilityTheory

/-! ### Normalized GOE entry variance and canonical measure -/

/-- Entry variance of an `n × n` normalized GOE matrix: `2 / n` on the diagonal and `1 / n` off
the diagonal. -/
noncomputable def normalizedGoeEntryVariance (n : ℕ) (i j : Fin n) : ℝ≥0 :=
  if i = j then 2 / (n : ℝ≥0) else 1 / (n : ℝ≥0)

/-- Definitional unfolding of `ProbabilityTheory.normalizedGoeEntryVariance`. -/
theorem normalizedGoeEntryVariance_def (n : ℕ) (i j : Fin n) :
    normalizedGoeEntryVariance n i j = if i = j then 2 / (n : ℝ≥0) else 1 / (n : ℝ≥0) := by
  rfl

/-- Diagonal entries of a normalized GOE matrix have variance `2 / n`. -/
@[simp, grind =]
theorem normalizedGoeEntryVariance_self (n : ℕ) (i : Fin n) :
    normalizedGoeEntryVariance n i i = 2 / (n : ℝ≥0) := by
  simp [normalizedGoeEntryVariance_def]

/-- Off-diagonal entries of a normalized GOE matrix have variance `1 / n`. -/
@[simp, grind =]
theorem normalizedGoeEntryVariance_of_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    normalizedGoeEntryVariance n i j = 1 / (n : ℝ≥0) := by
  simp [normalizedGoeEntryVariance_def, hij]

/-- The normalized GOE entry variance is symmetric in `(i, j)`. -/
theorem normalizedGoeEntryVariance_symm (n : ℕ) (i j : Fin n) :
    normalizedGoeEntryVariance n i j = normalizedGoeEntryVariance n j i := by
  by_cases h : i = j
  · subst h
    rfl
  · rw [normalizedGoeEntryVariance_of_ne n h, normalizedGoeEntryVariance_of_ne n (Ne.symm h)]

/-- The normalized GOE entry variance is the unnormalized GOE entry variance divided by `n`. -/
theorem normalizedGoeEntryVariance_eq_div_goeEntryVariance (n : ℕ) (i j : Fin n) :
    normalizedGoeEntryVariance n i j = goeEntryVariance i j / (n : ℝ≥0) := by
  by_cases h : i = j
  · subst h
    simp
  · simp [h]

/-- Canonical probability measure of an `n × n` normalized GOE matrix on
`Matrix (Fin n) (Fin n) ℝ`, constructed by pushing forward independent centered Gaussian
upper-triangular coordinates with variances `normalizedGoeEntryVariance n i j` through
`ProbabilityTheory.goeMatrixFromUpper`. -/
noncomputable def normalizedGoeMatrixMeasure (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
    gaussianReal 0 (normalizedGoeEntryVariance n u.1.1 u.1.2)).map goeMatrixFromUpper

/-- Definitional unfolding of `ProbabilityTheory.normalizedGoeMatrixMeasure`. -/
theorem normalizedGoeMatrixMeasure_def (n : ℕ) :
    normalizedGoeMatrixMeasure n =
      (Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
        gaussianReal 0 (normalizedGoeEntryVariance n u.1.1 u.1.2)).map goeMatrixFromUpper := by
  rfl

/-- `ProbabilityTheory.normalizedGoeMatrixMeasure n` is a probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_normalizedGoeMatrixMeasure (n : ℕ) :
    IsProbabilityMeasure (normalizedGoeMatrixMeasure n) := by
  rw [normalizedGoeMatrixMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_goeMatrixFromUpper.aemeasurable).2
    inferInstance

/-! ### Normalized GOE predicate and basic API -/

/-- Predicate asserting that `W : Ω → Matrix (Fin n) (Fin n) ℝ` is a normalized real Gaussian
Orthogonal Ensemble (Wigner) matrix under `P`: `P` is a probability measure, `W ω` is `P`-almost
surely symmetric (`IsHermitian`), the upper-triangular entries `(W · i j)_{i ≤ j}` are mutually
independent under `P`, diagonal entries have law `gaussianReal 0 (2 / n)`, and strictly
upper-triangular entries have law `gaussianReal 0 (1 / n)`. -/
def IsNormalizedGOEMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (W : Ω → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧
    (∀ᵐ ω ∂P, (W ω).IsHermitian) ∧
    iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ W ω u.1.1 u.1.2) P ∧
    (∀ i, HasLaw (fun ω ↦ W ω i i) (gaussianReal 0 (2 / (n : ℝ≥0))) P) ∧
    (∀ i j, i < j → HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 (1 / (n : ℝ≥0))) P)

/-- Definitional unfolding of `ProbabilityTheory.IsNormalizedGOEMatrix`. -/
theorem isNormalizedGOEMatrix_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (W : Ω → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) :
    IsNormalizedGOEMatrix W P =
      (IsProbabilityMeasure P ∧
        (∀ᵐ ω ∂P, (W ω).IsHermitian) ∧
        iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ W ω u.1.1 u.1.2) P ∧
        (∀ i, HasLaw (fun ω ↦ W ω i i) (gaussianReal 0 (2 / (n : ℝ≥0))) P) ∧
        (∀ i j, i < j → HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 (1 / (n : ℝ≥0))) P)) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsNormalizedGOEMatrix` by its five defining
conditions. -/
@[simp, grind =]
theorem isNormalizedGOEMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (W : Ω → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) :
    IsNormalizedGOEMatrix W P ↔
      IsProbabilityMeasure P ∧
        (∀ᵐ ω ∂P, (W ω).IsHermitian) ∧
        iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ W ω u.1.1 u.1.2) P ∧
        (∀ i, HasLaw (fun ω ↦ W ω i i) (gaussianReal 0 (2 / (n : ℝ≥0))) P) ∧
        (∀ i j, i < j → HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 (1 / (n : ℝ≥0))) P) := by
  rfl

section IsNormalizedGOEMatrixAPI

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {W : Ω → Matrix (Fin n) (Fin n) ℝ}
  {P : Measure Ω}

/-- Convenience constructor for `ProbabilityTheory.IsNormalizedGOEMatrix` from pointwise symmetry
`∀ ω, (W ω).IsHermitian`. -/
theorem IsNormalizedGOEMatrix.of_forall (hP : IsProbabilityMeasure P)
    (hHerm : ∀ ω, (W ω).IsHermitian)
    (hindep : iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ W ω u.1.1 u.1.2) P)
    (hdiag : ∀ i, HasLaw (fun ω ↦ W ω i i) (gaussianReal 0 (2 / (n : ℝ≥0))) P)
    (hoff : ∀ i j, i < j → HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 (1 / (n : ℝ≥0))) P) :
    IsNormalizedGOEMatrix W P :=
  ⟨hP, Filter.Eventually.of_forall hHerm, hindep, hdiag, hoff⟩

/-- A normalized GOE matrix lives on a probability space. -/
theorem IsNormalizedGOEMatrix.isProbabilityMeasure (hW : IsNormalizedGOEMatrix W P) :
    IsProbabilityMeasure P :=
  hW.1

/-- A normalized GOE matrix is `P`-almost surely symmetric (`IsHermitian`). -/
theorem IsNormalizedGOEMatrix.ae_isHermitian (hW : IsNormalizedGOEMatrix W P) :
    ∀ᵐ ω ∂P, (W ω).IsHermitian :=
  hW.2.1

/-- `P`-almost everywhere entry symmetry `W ω j i = W ω i j` for a normalized GOE matrix. -/
theorem IsNormalizedGOEMatrix.ae_apply_symm (hW : IsNormalizedGOEMatrix W P) (i j : Fin n) :
    ∀ᵐ ω ∂P, W ω j i = W ω i j :=
  hW.ae_isHermitian.mono fun ω hω ↦ by simpa only [star_trivial] using hω.apply i j

/-- The upper-triangular entries of a normalized GOE matrix are mutually independent. -/
theorem IsNormalizedGOEMatrix.iIndepFun_upper (hW : IsNormalizedGOEMatrix W P) :
    iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦ fun ω ↦ W ω u.1.1 u.1.2) P :=
  hW.2.2.1

/-- Diagonal entries of a normalized GOE matrix have law `gaussianReal 0 (2 / n)`. -/
theorem IsNormalizedGOEMatrix.hasLaw_diag (hW : IsNormalizedGOEMatrix W P) (i : Fin n) :
    HasLaw (fun ω ↦ W ω i i) (gaussianReal 0 (2 / (n : ℝ≥0))) P :=
  hW.2.2.2.1 i

/-- Strictly upper-triangular entries of a normalized GOE matrix have law
`gaussianReal 0 (1 / n)`. -/
theorem IsNormalizedGOEMatrix.hasLaw_of_lt (hW : IsNormalizedGOEMatrix W P) {i j : Fin n}
    (hij : i < j) : HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 (1 / (n : ℝ≥0))) P :=
  hW.2.2.2.2 i j hij

/-- Distinct-index entries of a normalized GOE matrix have law `gaussianReal 0 (1 / n)`. -/
theorem IsNormalizedGOEMatrix.hasLaw_of_ne (hW : IsNormalizedGOEMatrix W P) {i j : Fin n}
    (hij : i ≠ j) : HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 (1 / (n : ℝ≥0))) P := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hW.hasLaw_of_lt hlt
  · exact (hW.hasLaw_of_lt hlt).congr (hW.ae_apply_symm j i)

/-- Every entry `(i, j)` of a normalized GOE matrix has law
`gaussianReal 0 (normalizedGoeEntryVariance n i j)`. -/
theorem IsNormalizedGOEMatrix.hasLaw_apply (hW : IsNormalizedGOEMatrix W P) (i j : Fin n) :
    HasLaw (fun ω ↦ W ω i j) (gaussianReal 0 (normalizedGoeEntryVariance n i j)) P := by
  by_cases h : i = j
  · subst h
    simpa only [normalizedGoeEntryVariance_self] using hW.hasLaw_diag i
  · simpa only [normalizedGoeEntryVariance_of_ne n h] using hW.hasLaw_of_ne h

/-- Every entry `(i, j)` of a normalized GOE matrix is `AEMeasurable` under `P`. -/
theorem IsNormalizedGOEMatrix.aemeasurable_apply (hW : IsNormalizedGOEMatrix W P) (i j : Fin n) :
    AEMeasurable (fun ω ↦ W ω i j) P :=
  (hW.hasLaw_apply i j).aemeasurable

/-- A normalized GOE matrix map `W : Ω → Matrix (Fin n) (Fin n) ℝ` is `AEMeasurable` under `P`. -/
theorem IsNormalizedGOEMatrix.aemeasurable (hW : IsNormalizedGOEMatrix W P) : AEMeasurable W P :=
  aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hW.aemeasurable_apply i j

/-- Every entry `(i, j)` of a normalized GOE matrix is `P`-integrable. -/
theorem IsNormalizedGOEMatrix.integrable_apply (hW : IsNormalizedGOEMatrix W P) (i j : Fin n) :
    Integrable (fun ω ↦ W ω i j) P :=
  (hW.hasLaw_apply i j).integrable (memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))

/-- Every entry `(i, j)` of a normalized GOE matrix has expectation `0`. -/
theorem IsNormalizedGOEMatrix.integral_apply (hW : IsNormalizedGOEMatrix W P) (i j : Fin n) :
    ∫ ω, W ω i j ∂P = 0 := by
  rw [(hW.hasLaw_apply i j).integral_eq, integral_id_gaussianReal]

/-- A normalized GOE matrix has law equal to the canonical measure
`ProbabilityTheory.normalizedGoeMatrixMeasure n`. -/
theorem IsNormalizedGOEMatrix.hasLaw_normalizedGoeMatrixMeasure (hW : IsNormalizedGOEMatrix W P) :
    HasLaw W (normalizedGoeMatrixMeasure n) P := by
  have hpi : HasLaw (fun ω u ↦ W ω u.1.1 u.1.2)
      (Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
        gaussianReal 0 (normalizedGoeEntryVariance n u.1.1 u.1.2)) P :=
    hW.iIndepFun_upper.hasLaw_pi fun u ↦ hW.hasLaw_apply u.1.1 u.1.2
  have hcomp : HasLaw (fun ω ↦ goeMatrixFromUpper (fun u ↦ W ω u.1.1 u.1.2))
      (normalizedGoeMatrixMeasure n) P :=
    (hasLaw_map measurable_goeMatrixFromUpper.aemeasurable).comp hpi
  exact hcomp.congr (hW.ae_isHermitian.mono fun ω hω ↦ (goeMatrixFromUpper_eq_self hω).symm)

end IsNormalizedGOEMatrixAPI

private lemma measurableSet_isHermitian_fin (n : ℕ) :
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

/-- The identity map on `Matrix (Fin n) (Fin n) ℝ` is a normalized GOE matrix under
`ProbabilityTheory.normalizedGoeMatrixMeasure n`. -/
theorem isNormalizedGOEMatrix_id_normalizedGoeMatrixMeasure (n : ℕ) :
    IsNormalizedGOEMatrix id (normalizedGoeMatrixMeasure n) := by
  let μπ : Measure ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :=
    Measure.pi fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
      gaussianReal 0 (normalizedGoeEntryVariance n u.1.1 u.1.2)
  have haeHerm : ∀ᵐ A ∂normalizedGoeMatrixMeasure n, A.IsHermitian := by
    rw [normalizedGoeMatrixMeasure_def,
      ae_map_iff measurable_goeMatrixFromUpper.aemeasurable (measurableSet_isHermitian_fin n)]
    exact Filter.Eventually.of_forall fun x ↦ isHermitian_goeMatrixFromUpper x
  let extract : Matrix (Fin n) (Fin n) ℝ → ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :=
    fun A u ↦ A u.1.1 u.1.2
  have hextract_meas : Measurable extract :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.1.2).comp (measurable_pi_apply u.1.1)
  have hcomp : extract ∘ goeMatrixFromUpper = id := by
    funext x u
    exact goeMatrixFromUpper_apply_of_le x u.2
  have hmap_extract : (normalizedGoeMatrixMeasure n).map extract = μπ := by
    rw [normalizedGoeMatrixMeasure_def, Measure.map_map hextract_meas measurable_goeMatrixFromUpper,
      hcomp, Measure.map_id]
  have hlaw_u : ∀ u : {p : Fin n × Fin n // p.1 ≤ p.2},
      HasLaw (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A u.1.1 u.1.2)
        (gaussianReal 0 (normalizedGoeEntryVariance n u.1.1 u.1.2))
        (normalizedGoeMatrixMeasure n) := by
    intro u
    have hev := (measurePreserving_eval (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
      gaussianReal 0 (normalizedGoeEntryVariance n u.1.1 u.1.2)) u).hasLaw
    have hex : HasLaw extract μπ (normalizedGoeMatrixMeasure n) :=
      ⟨hextract_meas.aemeasurable, hmap_extract⟩
    exact hev.comp hex
  have hindep : iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
      fun A : Matrix (Fin n) (Fin n) ℝ ↦ A u.1.1 u.1.2) (normalizedGoeMatrixMeasure n) := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun u ↦ (hlaw_u u).aemeasurable]
    rw [show (fun (A : Matrix (Fin n) (Fin n) ℝ) u ↦ A u.1.1 u.1.2) = extract from rfl,
      hmap_extract]
    exact congrArg Measure.pi (funext fun u ↦ (hlaw_u u).map_eq.symm)
  refine ⟨inferInstance, haeHerm, hindep, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa only [id_eq, normalizedGoeEntryVariance_self] using hlaw_u ⟨(i, i), le_rfl⟩
  · simpa only [id_eq, normalizedGoeEntryVariance_of_ne n hij.ne] using hlaw_u ⟨(i, j), hij.le⟩

/-- On a probability space `(Ω, P)`, `W` is a normalized GOE matrix if and only if `W` has law
`ProbabilityTheory.normalizedGoeMatrixMeasure n`. -/
theorem hasLaw_normalizedGoeMatrixMeasure_iff_isNormalizedGOEMatrix
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {W : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] :
    HasLaw W (normalizedGoeMatrixMeasure n) P ↔ IsNormalizedGOEMatrix W P := by
  refine ⟨fun hW ↦ ?_, fun hW ↦ hW.hasLaw_normalizedGoeMatrixMeasure⟩
  have hid := isNormalizedGOEMatrix_id_normalizedGoeMatrixMeasure n
  have hae : ∀ᵐ ω ∂P, (W ω).IsHermitian := by
    rw [← hW.map_eq] at hid
    exact ae_of_ae_map hW.aemeasurable hid.ae_isHermitian
  let extract : Matrix (Fin n) (Fin n) ℝ → ({p : Fin n × Fin n // p.1 ≤ p.2} → ℝ) :=
    fun A u ↦ A u.1.1 u.1.2
  have hextract_meas : Measurable extract :=
    measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u.1.2).comp (measurable_pi_apply u.1.1)
  have hlaw_u : ∀ u : {p : Fin n × Fin n // p.1 ≤ p.2},
      HasLaw (fun ω ↦ W ω u.1.1 u.1.2)
        (gaussianReal 0 (normalizedGoeEntryVariance n u.1.1 u.1.2)) P := by
    intro u
    exact (hid.hasLaw_apply u.1.1 u.1.2).comp hW
  have hindep : iIndepFun (fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
      fun ω ↦ W ω u.1.1 u.1.2) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun u ↦ (hlaw_u u).aemeasurable]
    have hcomp_eq : (fun ω (u : {p : Fin n × Fin n // p.1 ≤ p.2}) ↦ W ω u.1.1 u.1.2) =
        extract ∘ W := rfl
    rw [hcomp_eq, ← AEMeasurable.map_map_of_aemeasurable hextract_meas.aemeasurable hW.aemeasurable,
      hW.map_eq]
    have hpi_id := (iIndepFun_iff_map_fun_eq_pi_map
      fun u : {p : Fin n × Fin n // p.1 ≤ p.2} ↦
        (hid.hasLaw_apply u.1.1 u.1.2).aemeasurable).mp hid.iIndepFun_upper
    simp only [id_eq] at hpi_id
    rw [show extract = (fun (A : Matrix (Fin n) (Fin n) ℝ)
      (u : {p : Fin n × Fin n // p.1 ≤ p.2}) ↦ A u.1.1 u.1.2) from rfl, hpi_id]
    refine congrArg Measure.pi (funext fun u ↦ ?_)
    have h1 := (hid.hasLaw_apply u.1.1 u.1.2).map_eq
    simp only [id_eq] at h1
    rw [h1, (hlaw_u u).map_eq]
  refine ⟨inferInstance, hae, hindep, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simpa only [normalizedGoeEntryVariance_self] using hlaw_u ⟨(i, i), le_rfl⟩
  · simpa only [normalizedGoeEntryVariance_of_ne n hij.ne] using hlaw_u ⟨(i, j), hij.le⟩

/-! ### Rescaling between GOE and normalized GOE matrices -/

private lemma hasLaw_const_mul_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (c : ℝ) :
    HasLaw (fun ω ↦ c * X ω)
      (gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c) * v)) P := by
  have hmap : (gaussianReal 0 v).map (fun x : ℝ ↦ c * x) =
      gaussianReal 0 (NNReal.mk (c ^ 2) (sq_nonneg c) * v) := by
    simpa only [mul_zero] using gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := v) c
  have hcomp : HasLaw (fun ω ↦ c * X ω) ((gaussianReal 0 v).map (fun x : ℝ ↦ c * x)) P :=
    (hasLaw_map (measurable_const_mul c).aemeasurable).comp hX
  rwa [hmap] at hcomp

private lemma isHermitian_smul_real {n : ℕ} (c : ℝ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- For `1 ≤ n`, a random matrix `W` is a normalized GOE matrix if and only if `√n • W` is an
unnormalized GOE matrix. -/
theorem isNormalizedGOEMatrix_iff_isGOEMatrix_sqrt_smul {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 1 ≤ n) {W : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} :
    IsNormalizedGOEMatrix W P ↔ IsGOEMatrix (fun ω ↦ Real.sqrt n • W ω) P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hn_nn_ne : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hsq_nn : NNReal.mk (Real.sqrt n ^ 2) (sq_nonneg _) = (n : ℝ≥0) := by
    apply NNReal.coe_injective
    simp [Real.sq_sqrt hn_pos.le]
  have hinv_sq_nn : NNReal.mk ((Real.sqrt n)⁻¹ ^ 2) (sq_nonneg _) = (n : ℝ≥0)⁻¹ := by
    apply NNReal.coe_injective
    simp [inv_pow, Real.sq_sqrt hn_pos.le]
  constructor
  · intro hW
    have : IsProbabilityMeasure P := hW.isProbabilityMeasure
    refine (isGOEMatrix_iff _ _).mpr ⟨hW.isProbabilityMeasure, ?_, ?_, ?_, ?_⟩
    · exact hW.ae_isHermitian.mono fun ω hω ↦ isHermitian_smul_real (Real.sqrt n) hω
    · simpa only [Function.comp_def, Matrix.smul_apply, smul_eq_mul] using
        hW.iIndepFun_upper.comp (fun _ x ↦ Real.sqrt n * x) (fun _ ↦ measurable_const_mul _)
    · intro i
      have h := hasLaw_const_mul_gaussianReal (hW.hasLaw_diag i) (Real.sqrt n)
      rw [hsq_nn, mul_div_cancel₀ _ hn_nn_ne] at h
      simpa only [Matrix.smul_apply, smul_eq_mul] using h
    · intro i j hij
      have h := hasLaw_const_mul_gaussianReal (hW.hasLaw_of_lt hij) (Real.sqrt n)
      rw [hsq_nn, mul_div_cancel₀ _ hn_nn_ne] at h
      simpa only [Matrix.smul_apply, smul_eq_mul] using h
  · intro hG
    have : IsProbabilityMeasure P := hG.isProbabilityMeasure
    refine ⟨hG.isProbabilityMeasure, ?_, ?_, ?_, ?_⟩
    · refine hG.ae_isHermitian.mono fun ω hω ↦ ?_
      have hscaled := isHermitian_smul_real (Real.sqrt n)⁻¹ hω
      rwa [inv_smul_smul₀ hsqrt_ne] at hscaled
    · have hind := hG.iIndepFun_upper.comp (fun _ x ↦ (Real.sqrt n)⁻¹ * x)
        (fun _ ↦ measurable_const_mul _)
      simpa only [Function.comp_def, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ hsqrt_ne] using hind
    · intro i
      have h := hasLaw_const_mul_gaussianReal (hG.hasLaw_diag i) (Real.sqrt n)⁻¹
      rw [hinv_sq_nn, inv_mul_eq_div] at h
      simpa only [Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hsqrt_ne] using h
    · intro i j hij
      have h := hasLaw_const_mul_gaussianReal (hG.hasLaw_of_lt hij) (Real.sqrt n)⁻¹
      rw [hinv_sq_nn, inv_mul_eq_div] at h
      simpa only [Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hsqrt_ne] using h

/-- For `1 ≤ n`, rescaling a GOE matrix by `(√n)⁻¹` yields a normalized GOE matrix. -/
theorem IsGOEMatrix.inv_sqrt_smul_isNormalizedGOEMatrix {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 1 ≤ n) {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P) :
    IsNormalizedGOEMatrix (fun ω ↦ (Real.sqrt n)⁻¹ • G ω) P := by
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  rw [isNormalizedGOEMatrix_iff_isGOEMatrix_sqrt_smul hn]
  simpa only [smul_inv_smul₀ hsqrt_ne] using hG

/-- For `1 ≤ n`, `normalizedGoeMatrixMeasure n` is the pushforward of `goeMatrixMeasure n` under
scalar multiplication by `(√n)⁻¹`. -/
theorem normalizedGoeMatrixMeasure_eq_map_goeMatrixMeasure {n : ℕ} (hn : 1 ≤ n) :
    normalizedGoeMatrixMeasure n = (goeMatrixMeasure n).map ((Real.sqrt n)⁻¹ • ·) := by
  have hnorm :=
    IsGOEMatrix.inv_sqrt_smul_isNormalizedGOEMatrix hn (isGOEMatrix_id_goeMatrixMeasure n)
  exact hnorm.hasLaw_normalizedGoeMatrixMeasure.map_eq.symm

/-- Quadratic-form law for a normalized GOE matrix: for `1 ≤ n`, any `W` satisfying
`IsNormalizedGOEMatrix W P`, and any `x : Fin n → ℝ`, `x ⬝ᵥ (W ω *ᵥ x)` has centered Gaussian
distribution with variance `(2 / n) * (x ⬝ᵥ x) ^ 2`. -/
theorem IsNormalizedGOEMatrix.hasLaw_quadForm {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 1 ≤ n) {W : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    (hW : IsNormalizedGOEMatrix W P) (x : Fin n → ℝ) :
    HasLaw (fun ω ↦ x ⬝ᵥ (W ω *ᵥ x))
      (gaussianReal 0 (NNReal.mk (2 / (n : ℝ) * (x ⬝ᵥ x) ^ 2) (by positivity))) P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hG : IsGOEMatrix (fun ω ↦ Real.sqrt n • W ω) P :=
    (isNormalizedGOEMatrix_iff_isGOEMatrix_sqrt_smul hn).mp hW
  have hquad := hasLaw_const_mul_gaussianReal (hG.hasLaw_quadForm x) (Real.sqrt n)⁻¹
  have hvar : NNReal.mk ((Real.sqrt n)⁻¹ ^ 2) (sq_nonneg _) *
      NNReal.mk (2 * (x ⬝ᵥ x) ^ 2) (by positivity) =
      NNReal.mk (2 / (n : ℝ) * (x ⬝ᵥ x) ^ 2) (by positivity) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_mk, inv_pow, Real.sq_sqrt hn_pos.le]
    ring
  rw [hvar] at hquad
  refine hquad.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_cancel_left₀ hsqrt_ne]

/-! ### Orthogonal conjugation invariance of GOE and normalized GOE matrices -/

private lemma symmetrizedGaussianMatrix_conj_orthogonal {n : ℕ}
    (Q R : Matrix (Fin n) (Fin n) ℝ) :
    symmetrizedGaussianMatrix (Q * R * Qᵀ) = Q * symmetrizedGaussianMatrix R * Qᵀ := by
  rw [symmetrizedGaussianMatrix_def, symmetrizedGaussianMatrix_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_add, ← Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]

private lemma sum_sq_eq_trace_transpose_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ p : Fin n × Fin n, A p.1 p.2 ^ 2 = Matrix.trace (Aᵀ * A) := by
  rw [Fintype.sum_prod_type_right, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.diag, Matrix.mul_apply, sq]

private noncomputable def orthogonalConjLinearEquiv {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) :
    EuclideanSpace ℝ (Fin n × Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  let hQtQ : Qᵀ * Q = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hQ
  let matOf : EuclideanSpace ℝ (Fin n × Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x i j ↦ x (i, j)
  { toFun := fun x ↦ WithLp.toLp 2 fun p : Fin n × Fin n ↦ (Q * matOf x * Qᵀ) p.1 p.2
    invFun := fun x ↦ WithLp.toLp 2 fun p : Fin n × Fin n ↦ (Qᵀ * matOf x * Q) p.1 p.2
    map_add' := fun x y ↦ by
      ext p
      have hof : matOf (x + y) = matOf x + matOf y := by
        ext i j; rfl
      have hmul : Q * matOf (x + y) * Qᵀ = Q * matOf x * Qᵀ + Q * matOf y * Qᵀ := by
        rw [hof, Matrix.mul_add, Matrix.add_mul]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M p.1 p.2) hmul
    map_smul' := fun c x ↦ by
      ext p
      have hof : matOf (c • x) = c • matOf x := by
        ext i j; rfl
      have hmul : Q * matOf (c • x) * Qᵀ = c • (Q * matOf x * Qᵀ) := by
        rw [hof, Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M p.1 p.2) hmul
    left_inv := fun x ↦ by
      ext p
      have hmat : Qᵀ * (Q * matOf x * Qᵀ) * Q = matOf x := by
        calc
          Qᵀ * (Q * matOf x * Qᵀ) * Q
              = (Qᵀ * Q) * matOf x * (Qᵀ * Q) := by simp only [Matrix.mul_assoc]
          _ = matOf x := by simp [hQtQ]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M p.1 p.2) hmat
    right_inv := fun x ↦ by
      ext p
      have hmat : Q * (Qᵀ * matOf x * Q) * Qᵀ = matOf x := by
        calc
          Q * (Qᵀ * matOf x * Q) * Qᵀ
              = (Q * Qᵀ) * matOf x * (Q * Qᵀ) := by simp only [Matrix.mul_assoc]
          _ = matOf x := by simp [hQ]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M p.1 p.2) hmat }

private noncomputable def orthogonalConjIsometry {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q * Qᵀ = 1) :
    EuclideanSpace ℝ (Fin n × Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  let hQtQ : Qᵀ * Q = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hQ
  { toLinearEquiv := orthogonalConjLinearEquiv hQ
    norm_map' := fun x ↦ by
      have hsq : ‖orthogonalConjLinearEquiv hQ x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        let R : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ x (i, j)
        change ∑ p : Fin n × Fin n, (Q * R * Qᵀ) p.1 p.2 ^ 2 =
          ∑ p : Fin n × Fin n, R p.1 p.2 ^ 2
        rw [sum_sq_eq_trace_transpose_mul (Q * R * Qᵀ), sum_sq_eq_trace_transpose_mul R]
        have hmul : (Q * R * Qᵀ)ᵀ * (Q * R * Qᵀ) = Q * (Rᵀ * R) * Qᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
          calc
            Q * (Rᵀ * Qᵀ) * (Q * R * Qᵀ)
                = Q * Rᵀ * (Qᵀ * Q) * R * Qᵀ := by simp only [Matrix.mul_assoc]
            _ = Q * (Rᵀ * R) * Qᵀ := by simp [hQtQ, Matrix.mul_assoc]
        rw [hmul, Matrix.trace_mul_cycle, hQtQ, Matrix.one_mul]
      nlinarith [norm_nonneg (orthogonalConjLinearEquiv hQ x), norm_nonneg x] }

/-- Orthogonal conjugation invariance of the canonical GOE measure: for any real orthogonal matrix
`Q` satisfying `Q * Qᵀ = 1`, pushing `goeMatrixMeasure n` forward by `A ↦ Q * A * Qᵀ` leaves
`goeMatrixMeasure n` unchanged. -/
theorem goeMatrixMeasure_map_conj_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) :
    (goeMatrixMeasure n).map (fun A ↦ Q * A * Qᵀ) = goeMatrixMeasure n := by
  let S : EuclideanSpace ℝ (Fin n × Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ symmetrizedGaussianMatrix (fun i j ↦ x (i, j))
  have hS_cont : Continuous S := by
    refine continuous_symmetrizedGaussianMatrix.comp ?_
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (EuclideanSpace.proj (i, j)).continuous
  have hS_meas : Measurable S := hS_cont.measurable
  have hconj_meas : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Q * A * Qᵀ) :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hstd_S : (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))).map S = goeMatrixMeasure n := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map hS_meas (WithLp.measurable_toLp 2 _)]
    exact (isGOEMatrix_symmetrizedGaussianMatrix_pi n).hasLaw_goeMatrixMeasure.map_eq
  let T := orthogonalConjIsometry hQ
  have hT_meas : Measurable T := T.continuous.measurable
  have hequiv : (fun A ↦ Q * A * Qᵀ) ∘ S = S ∘ T := by
    funext x
    let R : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ x (i, j)
    change Q * symmetrizedGaussianMatrix R * Qᵀ = symmetrizedGaussianMatrix (Q * R * Qᵀ)
    exact (symmetrizedGaussianMatrix_conj_orthogonal Q R).symm
  calc
    (goeMatrixMeasure n).map (fun A ↦ Q * A * Qᵀ)
        = ((stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))).map S).map (fun A ↦ Q * A * Qᵀ) := by
          rw [hstd_S]
    _ = (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))).map ((fun A ↦ Q * A * Qᵀ) ∘ S) := by
          rw [Measure.map_map hconj_meas hS_meas]
    _ = (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))).map (S ∘ T) := by
          rw [hequiv]
    _ = ((stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))).map T).map S := by
          rw [Measure.map_map hS_meas hT_meas]
    _ = (stdGaussian (EuclideanSpace ℝ (Fin n × Fin n))).map S := by
          rw [stdGaussian_map T]
    _ = goeMatrixMeasure n := hstd_S

/-- Orthogonal conjugation invariance of `ProbabilityTheory.IsGOEMatrix`: if `G` is a GOE matrix
under `P` and `Q * Qᵀ = 1`, then `Q * G * Qᵀ` is also a GOE matrix under `P`. -/
theorem IsGOEMatrix.conj_orthogonal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) (hG : IsGOEMatrix G P) :
    IsGOEMatrix (fun ω ↦ Q * G ω * Qᵀ) P := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  rw [← hasLaw_goeMatrixMeasure_iff_isGOEMatrix]
  have hconj_meas : Measurable (fun A : Matrix (Fin n) (Fin n) ℝ ↦ Q * A * Qᵀ) :=
    ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hcomp := (hasLaw_map (P := goeMatrixMeasure n) hconj_meas.aemeasurable).comp
    hG.hasLaw_goeMatrixMeasure
  rwa [goeMatrixMeasure_map_conj_orthogonal hQ] at hcomp

/-- Orthogonal conjugation invariance of `ProbabilityTheory.IsNormalizedGOEMatrix`: if `W` is a
normalized GOE matrix under `P` and `Q * Qᵀ = 1`, then `Q * W * Qᵀ` is also a normalized GOE
matrix under `P`. -/
theorem IsNormalizedGOEMatrix.conj_orthogonal {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) (hW : IsNormalizedGOEMatrix W P) :
    IsNormalizedGOEMatrix (fun ω ↦ Q * W ω * Qᵀ) P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : (fun ω ↦ Q * W ω * Qᵀ) = W := funext fun ω ↦ Subsingleton.elim _ _
    rwa [hsub]
  · rw [isNormalizedGOEMatrix_iff_isGOEMatrix_sqrt_smul hn] at hW ⊢
    have hconj := IsGOEMatrix.conj_orthogonal hQ hW
    have heq : (fun ω ↦ Real.sqrt n • (Q * W ω * Qᵀ)) =
        (fun ω ↦ Q * (Real.sqrt n • W ω) * Qᵀ) := by
      funext ω
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rwa [heq]

/-- Orthogonal conjugation invariance of `ProbabilityTheory.normalizedGoeMatrixMeasure`: for any
real orthogonal matrix `Q` satisfying `Q * Qᵀ = 1`, pushing `normalizedGoeMatrixMeasure n` forward
by `A ↦ Q * A * Qᵀ` leaves `normalizedGoeMatrixMeasure n` unchanged. -/
theorem normalizedGoeMatrixMeasure_map_conj_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q * Qᵀ = 1) :
    (normalizedGoeMatrixMeasure n).map (fun A ↦ Q * A * Qᵀ) = normalizedGoeMatrixMeasure n := by
  have h := (isNormalizedGOEMatrix_id_normalizedGoeMatrixMeasure n).conj_orthogonal hQ
  exact h.hasLaw_normalizedGoeMatrixMeasure.map_eq

/-! ### Exact bilinear-form and matrix-vector Gaussian laws -/

private lemma sum_upper_eq_sum_prod_symm {n : ℕ} (f : Fin n → Fin n → ℝ)
    (hf : ∀ i j, f j i = f i j) :
    ∑ u : {p : Fin n × Fin n // p.1 ≤ p.2},
        (if u.1.1 = u.1.2 then f u.1.1 u.1.2 else 2 * f u.1.1 u.1.2) =
      ∑ i : Fin n, ∑ j : Fin n, f i j := by
  classical
  let U := {p : Fin n × Fin n // p.1 ≤ p.2}
  have hsplit_rhs : ∑ i : Fin n, ∑ j : Fin n, f i j =
      (∑ u : U, f u.1.1 u.1.2) +
        ∑ p : {p : Fin n × Fin n // ¬ (p.1 ≤ p.2)}, f p.1.1 p.1.2 := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_subtype_add_sum_subtype (fun p : Fin n × Fin n ↦ p.1 ≤ p.2)
      fun p ↦ f p.1 p.2).symm
  have hsplit_lhs : ∑ u : U, (if u.1.1 = u.1.2 then f u.1.1 u.1.2 else 2 * f u.1.1 u.1.2) =
      (∑ u : U, f u.1.1 u.1.2) +
        ∑ u : U, (if u.1.1 = u.1.2 then 0 else f u.1.1 u.1.2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : u.1.1 = u.1.2 <;> simp [h, two_mul]
  let e : {u : U // u.1.1 ≠ u.1.2} ≃ {p : Fin n × Fin n // ¬ (p.1 ≤ p.2)} :=
    { toFun := fun u ↦ ⟨(u.1.1.2, u.1.1.1), not_le_of_gt (lt_of_le_of_ne u.1.2 u.2)⟩
      invFun := fun p ↦ ⟨⟨(p.1.2, p.1.1), (not_le.mp p.2).le⟩, (not_le.mp p.2).ne⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have htail : ∑ u : U, (if u.1.1 = u.1.2 then 0 else f u.1.1 u.1.2) =
      ∑ p : {p : Fin n × Fin n // ¬ (p.1 ≤ p.2)}, f p.1.1 p.1.2 := by
    have hite : ∑ u : U, (if u.1.1 = u.1.2 then 0 else f u.1.1 u.1.2) =
        ∑ u : {u : U // u.1.1 ≠ u.1.2}, f u.1.1.1 u.1.1.2 := by
      have hsum := Fintype.sum_subtype_add_sum_subtype (fun u : U ↦ u.1.1 = u.1.2)
        fun u ↦ if u.1.1 = u.1.2 then (0 : ℝ) else f u.1.1 u.1.2
      rw [← hsum]
      have h1 : ∑ u : {u : U // u.1.1 = u.1.2},
          (if u.1.1.1 = u.1.1.2 then (0 : ℝ) else f u.1.1.1 u.1.1.2) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd u.2 h
      have h2 : ∑ u : {u : U // ¬ (u.1.1 = u.1.2)},
          (if u.1.1.1 = u.1.1.2 then (0 : ℝ) else f u.1.1.1 u.1.1.2) =
          ∑ u : {u : U // u.1.1 ≠ u.1.2}, f u.1.1.1 u.1.1.2 :=
        Finset.sum_congr rfl fun u _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h u.2
      rw [h1, zero_add, h2]
    rw [hite]
    exact Fintype.sum_equiv e _ _ fun u ↦ (hf u.1.1.1 u.1.1.2).symm
  rw [hsplit_lhs, hsplit_rhs, htail]

/-- Bilinear-form law for a real GOE matrix: for any `G` satisfying `IsGOEMatrix G P` and any
vectors `x z : Fin n → ℝ`, `x ⬝ᵥ (G ω *ᵥ z)` has centered Gaussian distribution with variance
`(x ⬝ᵥ x) * (z ⬝ᵥ z) + (x ⬝ᵥ z) ^ 2`. -/
theorem IsGOEMatrix.hasLaw_bilinearForm {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    (x z : Fin n → ℝ) :
    HasLaw (fun ω ↦ x ⬝ᵥ (G ω *ᵥ z))
      (gaussianReal 0 (NNReal.mk ((x ⬝ᵥ x) * (z ⬝ᵥ z) + (x ⬝ᵥ z) ^ 2)
        (add_nonneg
          (mul_nonneg
            (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
            (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)))
          (sq_nonneg _)))) P := by
  let U := {p : Fin n × Fin n // p.1 ≤ p.2}
  let c : U → ℝ := fun u ↦
    if u.1.1 = u.1.2 then x u.1.1 * z u.1.1
    else x u.1.1 * z u.1.2 + x u.1.2 * z u.1.1
  have hsum_law :=
    PaperLib.ProbabilityTheory.iIndepFun.hasLaw_sum_const_mul_gaussianReal hG.iIndepFun_upper c
    fun u ↦ hG.hasLaw_apply u.1.1 u.1.2
  have hmean : (∑ u : U, c u * 0) = 0 := by simp
  have hvar : (∑ u : U, NNReal.mk (c u ^ 2) (sq_nonneg _) * goeEntryVariance u.1.1 u.1.2) =
      NNReal.mk ((x ⬝ᵥ x) * (z ⬝ᵥ z) + (x ⬝ᵥ z) ^ 2)
        (add_nonneg
          (mul_nonneg
            (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i))
            (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)))
          (sq_nonneg _)) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_mk]
    let g : Fin n → Fin n → ℝ := fun i j ↦ (x i * z j + x j * z i) ^ 2 / 2
    have hterm : ∀ u : U, c u ^ 2 * (goeEntryVariance u.1.1 u.1.2 : ℝ) =
        if u.1.1 = u.1.2 then g u.1.1 u.1.2 else 2 * g u.1.1 u.1.2 := by
      intro u
      by_cases h : u.1.1 = u.1.2
      · simp only [c, g, h, ↓reduceIte, goeEntryVariance_self, NNReal.coe_ofNat]
        ring
      · simp only [c, g, h, ↓reduceIte, goeEntryVariance_of_ne h, NNReal.coe_one, mul_one]
        ring
    simp_rw [hterm]
    rw [sum_upper_eq_sum_prod_symm g fun i j ↦ by simp only [g]; ring]
    have hexpand : ∀ i j : Fin n, g i j =
        (x i * x i) * (z j * z j) / 2 + (x i * z i) * (x j * z j) +
          (x j * x j) * (z i * z i) / 2 := by
      intro i j
      simp only [g]
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.sum_mul]
    have hswap : ∑ i : Fin n, (∑ j : Fin n, x j * x j) * (z i * z i) =
        (∑ j : Fin n, x j * x j) * (∑ i : Fin n, z i * z i) := by
      rw [← Finset.mul_sum]
    rw [hswap]
    simp only [dotProduct, sq]
    ring
  rw [hmean, hvar] at hsum_law
  refine hsum_law.congr (hG.ae_isHermitian.mono fun ω hω ↦ ?_)
  let f : Fin n → Fin n → ℝ := fun i j ↦ (x i * z j + x j * z i) / 2 * G ω i j
  have hsym : ∀ i j : Fin n, f j i = f i j := by
    intro i j
    have hij : G ω j i = G ω i j := by simpa only [star_trivial] using hω.apply i j
    simp only [f, hij]
    ring
  have hbilin : x ⬝ᵥ (G ω *ᵥ z) = ∑ i : Fin n, ∑ j : Fin n, f i j := by
    have h1 : x ⬝ᵥ (G ω *ᵥ z) = ∑ i : Fin n, ∑ j : Fin n, x i * z j * G ω i j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : x ⬝ᵥ (G ω *ᵥ z) = ∑ i : Fin n, ∑ j : Fin n, x j * z i * G ω i j := by
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : G ω j i = G ω i j := by simpa only [star_trivial] using hω.apply i j
      rw [hij]
    have hadd : 2 * (x ⬝ᵥ (G ω *ᵥ z)) = 2 * ∑ i : Fin n, ∑ j : Fin n, f i j := by
      calc
        2 * (x ⬝ᵥ (G ω *ᵥ z)) = x ⬝ᵥ (G ω *ᵥ z) + x ⬝ᵥ (G ω *ᵥ z) := two_mul _
        _ = (∑ i, ∑ j, x i * z j * G ω i j) + ∑ i, ∑ j, x j * z i * G ω i j :=
              congrArg₂ (· + ·) h1 h2
        _ = ∑ i, ∑ j, (x i * z j * G ω i j + x j * z i * G ω i j) := by
              simp_rw [← Finset.sum_add_distrib]
        _ = 2 * ∑ i, ∑ j, f i j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by simp only [f]; ring
    linarith
  dsimp only
  rw [hbilin, ← sum_upper_eq_sum_prod_symm f hsym]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : u.1.1 = u.1.2
  · simp only [c, f, h, ↓reduceIte]
    ring
  · simp only [c, f, h, ↓reduceIte]
    ring

private lemma posSemidef_goeCov {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ((‖z‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec z.ofLp z.ofLp).PosSemidef := by
  refine (Matrix.PosSemidef.one.smul (sq_nonneg ‖z‖)).add ?_
  simpa using Matrix.posSemidef_vecMulVec_self_star z.ofLp

/-- Exact multivariate Gaussian distribution of a GOE matrix-vector product: for any `G`
satisfying `IsGOEMatrix G P` and any `z : EuclideanSpace ℝ (Fin n)`, `(G ω).toEuclideanLin z`
has centered multivariate Gaussian law with covariance `‖z‖ ^ 2 • 1 + z zᵀ`. -/
theorem IsGOEMatrix.hasLaw_toEuclideanLin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    (z : EuclideanSpace ℝ (Fin n)) :
    HasLaw (fun ω ↦ (G ω).toEuclideanLin z)
      (multivariateGaussian 0
        ((‖z‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec z.ofLp z.ofLp)) P := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let S : Matrix (Fin n) (Fin n) ℝ :=
    (‖z‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec z.ofLp z.ofLp
  have hS : S.PosSemidef := posSemidef_goeCov z
  have hlin_cont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.toEuclideanLin z) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    change Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ∑ j : Fin n, A i j * z.ofLp j)
    fun_prop
  have hae : AEMeasurable (fun ω ↦ (G ω).toEuclideanLin z) P :=
    hlin_cont.measurable.comp_aemeasurable hG.aemeasurable
  refine ⟨hae, ?_⟩
  apply Measure.ext_of_charFun
  ext x
  have hquad_S : x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) =
      (x.ofLp ⬝ᵥ x.ofLp) * (z.ofLp ⬝ᵥ z.ofLp) + (x.ofLp ⬝ᵥ z.ofLp) ^ 2 := by
    have hz : ‖z‖ ^ 2 = z.ofLp ⬝ᵥ z.ofLp := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    simp only [S, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, op_smul_eq_mul, hz]
    rw [dotProduct_comm z.ofLp x.ofLp]
    ring
  rw [charFun_multivariateGaussian hS x, charFun_map_eq_charFun_map_inner_one hae x]
  have hinner_eq : (fun ω ↦ ⟪(G ω).toEuclideanLin z, x⟫_ℝ) =
      (fun ω ↦ x.ofLp ⬝ᵥ (G ω *ᵥ z.ofLp)) := by
    funext ω
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    rfl
  rw [hinner_eq, (IsGOEMatrix.hasLaw_bilinearForm hG x.ofLp z.ofLp).map_eq, charFun_gaussianReal]
  simp [hquad_S]

/-- Exact multivariate Gaussian distribution of a GOE matrix applied to a unit vector `z`:
`(G ω).toEuclideanLin z` has law `multivariateGaussian 0 (1 + z zᵀ)`. -/
theorem IsGOEMatrix.hasLaw_toEuclideanLin_of_norm_eq_one {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hG : IsGOEMatrix G P)
    {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ = 1) :
    HasLaw (fun ω ↦ (G ω).toEuclideanLin z)
      (multivariateGaussian 0 (1 + Matrix.vecMulVec z.ofLp z.ofLp)) P := by
  simpa [hz] using IsGOEMatrix.hasLaw_toEuclideanLin hG z

/-- Exact multivariate Gaussian distribution of a normalized GOE matrix-vector product: for
`1 ≤ n`, `IsNormalizedGOEMatrix W P`, and any `z : EuclideanSpace ℝ (Fin n)`,
`(W ω).toEuclideanLin z` has law `multivariateGaussian 0 ((n : ℝ)⁻¹ • (‖z‖ ^ 2 • 1 + z zᵀ))`. -/
theorem IsNormalizedGOEMatrix.hasLaw_toEuclideanLin {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 1 ≤ n) {W : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω}
    (hW : IsNormalizedGOEMatrix W P) (z : EuclideanSpace ℝ (Fin n)) :
    HasLaw (fun ω ↦ (W ω).toEuclideanLin z)
      (multivariateGaussian 0
        ((n : ℝ)⁻¹ •
          ((‖z‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec z.ofLp z.ofLp))) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hG : IsGOEMatrix (fun ω ↦ Real.sqrt n • W ω) P :=
    (isNormalizedGOEMatrix_iff_isGOEMatrix_sqrt_smul hn).mp hW
  let S : Matrix (Fin n) (Fin n) ℝ :=
    (n : ℝ)⁻¹ • ((‖z‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec z.ofLp z.ofLp)
  have hS : S.PosSemidef := (posSemidef_goeCov z).smul (inv_nonneg.mpr hn_pos.le)
  have hG_lin := IsGOEMatrix.hasLaw_toEuclideanLin hG z
  have hsmul : (fun ω ↦ (W ω).toEuclideanLin z) =
      fun ω ↦ (Real.sqrt n)⁻¹ • ((Real.sqrt n • W ω).toEuclideanLin z) := by
    funext ω
    simp [inv_smul_smul₀ hsqrt_ne]
  have hae : AEMeasurable (fun ω ↦ (W ω).toEuclideanLin z) P := by
    rw [hsmul]
    exact (measurable_const_smul (Real.sqrt n)⁻¹).comp_aemeasurable hG_lin.aemeasurable
  refine ⟨hae, ?_⟩
  apply Measure.ext_of_charFun
  ext x
  rw [charFun_multivariateGaussian hS x, hsmul,
    charFun_map_smul_comp hG_lin.aemeasurable (Real.sqrt n)⁻¹ x,
    hG_lin.map_eq, charFun_multivariateGaussian (posSemidef_goeCov z)]
  have hquad : (((Real.sqrt n)⁻¹ • x).ofLp) ⬝ᵥ
      (((‖z‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec z.ofLp z.ofLp) *ᵥ
        ((Real.sqrt n)⁻¹ • x).ofLp) =
      x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) := by
    let S₀ : Matrix (Fin n) (Fin n) ℝ :=
      (‖z‖ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.vecMulVec z.ofLp z.ofLp
    change ((Real.sqrt n)⁻¹ • x).ofLp ⬝ᵥ (S₀ *ᵥ ((Real.sqrt n)⁻¹ • x).ofLp) =
      x.ofLp ⬝ᵥ (((n : ℝ)⁻¹ • S₀) *ᵥ x.ofLp)
    simp only [WithLp.ofLp_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    have hinv : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hn_pos.le]
    rw [← mul_assoc, hinv]
  rw [hquad]
  simp

/-- Exact multivariate Gaussian distribution of a normalized GOE matrix applied to a unit vector
`z`: for `1 ≤ n` and `‖z‖ = 1`, `(W ω).toEuclideanLin z` has law
`multivariateGaussian 0 ((n : ℝ)⁻¹ • (1 + z zᵀ))`. -/
theorem IsNormalizedGOEMatrix.hasLaw_toEuclideanLin_of_norm_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (hn : 1 ≤ n)
    {W : Ω → Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} (hW : IsNormalizedGOEMatrix W P)
    {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ = 1) :
    HasLaw (fun ω ↦ (W ω).toEuclideanLin z)
      (multivariateGaussian 0 ((n : ℝ)⁻¹ • (1 + Matrix.vecMulVec z.ofLp z.ofLp))) P := by
  simpa [hz] using hW.hasLaw_toEuclideanLin hn z

end ProbabilityTheory

/-! ### Rank-one spiked Wigner matrices and Krylov power expansion -/

namespace Matrix

section SpikedWignerBasic

variable {ι : Type*}

/-- Rank-one additive spiked Wigner matrix `λ v vᵀ + W` for signal strength `lam : ℝ`, spike
vector `v : EuclideanSpace ℝ ι`, and noise matrix `W : Matrix ι ι ℝ`. -/
def spikedWigner (lam : ℝ) (v : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  lam • Matrix.vecMulVec v.ofLp v.ofLp + W

/-- Definitional unfolding of `Matrix.spikedWigner`. -/
theorem spikedWigner_def (lam : ℝ) (v : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ) :
    spikedWigner lam v W = lam • Matrix.vecMulVec v.ofLp v.ofLp + W := by
  rfl

/-- Entrywise evaluation of `Matrix.spikedWigner`. -/
@[simp, grind =]
theorem spikedWigner_apply (lam : ℝ) (v : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ) (i j : ι) :
    spikedWigner lam v W i j = lam * (v i * v j) + W i j := by
  simp [spikedWigner_def, Matrix.vecMulVec_apply]

/-- Transposing a spiked Wigner matrix transposes only the noise term `W`. -/
theorem spikedWigner_transpose (lam : ℝ) (v : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ) :
    (spikedWigner lam v W)ᵀ = spikedWigner lam v Wᵀ := by
  ext i j
  simp [mul_comm]

/-- Adding a rank-one real spike preserves matrix symmetry (`IsHermitian`). -/
theorem isHermitian_spikedWigner (lam : ℝ) (v : EuclideanSpace ℝ ι) {W : Matrix ι ι ℝ}
    (hW : W.IsHermitian) : (spikedWigner lam v W).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, spikedWigner_transpose]
  have hWt : Wᵀ = W := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hW
  rw [hWt]

/-- At zero signal strength `lam = 0`, `Matrix.spikedWigner` reduces to the noise matrix `W`. -/
@[simp]
theorem spikedWigner_zero_snr (v : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ) :
    spikedWigner 0 v W = W := by
  simp [spikedWigner_def]

/-- At zero noise `W = 0`, `Matrix.spikedWigner` reduces to the rank-one spike `lam • v vᵀ`. -/
@[simp]
theorem spikedWigner_zero_noise (lam : ℝ) (v : EuclideanSpace ℝ ι) :
    spikedWigner lam v 0 = lam • Matrix.vecMulVec v.ofLp v.ofLp := by
  simp [spikedWigner_def]

/-- Flipping the sign of the spike vector leaves `Matrix.spikedWigner` invariant. -/
@[simp]
theorem spikedWigner_neg_spike (lam : ℝ) (v : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ) :
    spikedWigner lam (-v) W = spikedWigner lam v W := by
  ext i j
  simp

end SpikedWignerBasic

section SpikedWignerAction

variable {ι : Type*} [Fintype ι]

/-- Matrix-vector action of `Matrix.spikedWigner` on `u : ι → ℝ`. -/
theorem spikedWigner_mulVec (lam : ℝ) (v : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ) (u : ι → ℝ) :
    spikedWigner lam v W *ᵥ u = (lam * (v.ofLp ⬝ᵥ u)) • v.ofLp + W *ᵥ u := by
  ext i
  simp only [spikedWigner_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, op_smul_eq_mul]
  ring

variable [DecidableEq ι]

/-- Euclidean linear action of `Matrix.spikedWigner` on `u : EuclideanSpace ℝ ι`. -/
theorem spikedWigner_toEuclideanLin (lam : ℝ) (v : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    (spikedWigner lam v W).toEuclideanLin u = (lam * ⟪v, u⟫_ℝ) • v + W.toEuclideanLin u := by
  ext i
  have hinner : ⟪v, u⟫_ℝ = v.ofLp ⬝ᵥ u.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have h := congrFun (spikedWigner_mulVec lam v W u.ofLp) i
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hinner] using h

/-- Quadratic form (Rayleigh numerator) of `Matrix.spikedWigner` at `u : EuclideanSpace ℝ ι`. -/
theorem inner_spikedWigner_toEuclideanLin (lam : ℝ) (v : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    ⟪u, (spikedWigner lam v W).toEuclideanLin u⟫_ℝ =
      lam * ⟪v, u⟫_ℝ ^ 2 + ⟪u, W.toEuclideanLin u⟫_ℝ := by
  rw [spikedWigner_toEuclideanLin, inner_add_right, inner_smul_right, real_inner_comm u v]
  ring

/-! ### Krylov / power-iteration expansion for spiked Wigner matrices -/

/-- Recursive scalar coefficients in the Krylov expansion of `(spikedWigner lam v W) ^ s` applied
to `u`: `spikedWignerPowerCoeff lam v W u s k` is the coefficient of `(W ^ k).toEuclideanLin v`
for `k < s` (and `0` for `s = 0` or `k ≥ s`). -/
noncomputable def spikedWignerPowerCoeff (lam : ℝ) (v : EuclideanSpace ℝ ι)
    (W : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | s + 1, 0 =>
      lam * (⟪v, (W ^ s).toEuclideanLin u⟫_ℝ +
        ∑ k ∈ Finset.range s,
          spikedWignerPowerCoeff lam v W u s k * ⟪v, (W ^ k).toEuclideanLin v⟫_ℝ)
  | s + 1, k + 1 => spikedWignerPowerCoeff lam v W u s k

/-- At power `s = 0`, all Krylov coefficients vanish. -/
@[simp, grind =]
theorem spikedWignerPowerCoeff_zero (lam : ℝ) (v : EuclideanSpace ℝ ι)
    (W : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) (k : ℕ) :
    spikedWignerPowerCoeff lam v W u 0 k = 0 := by
  rfl

/-- Recurrence for the `k = 0` Krylov coefficient at step `s + 1`. -/
@[simp]
theorem spikedWignerPowerCoeff_succ_zero (lam : ℝ) (v : EuclideanSpace ℝ ι)
    (W : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) (s : ℕ) :
    spikedWignerPowerCoeff lam v W u (s + 1) 0 =
      lam * (⟪v, (W ^ s).toEuclideanLin u⟫_ℝ +
        ∑ k ∈ Finset.range s,
          spikedWignerPowerCoeff lam v W u s k * ⟪v, (W ^ k).toEuclideanLin v⟫_ℝ) := by
  rfl

/-- Shift invariance of Krylov coefficients: advancing both power and Krylov index preserves the
coefficient. -/
@[simp, grind =]
theorem spikedWignerPowerCoeff_succ_succ (lam : ℝ) (v : EuclideanSpace ℝ ι)
    (W : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) (s k : ℕ) :
    spikedWignerPowerCoeff lam v W u (s + 1) (k + 1) = spikedWignerPowerCoeff lam v W u s k := by
  rfl

private lemma toEuclideanLin_mul_apply (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  have h := Matrix.toLin_mul b b b A B
  exact congrArg (fun f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι ↦ f x) h

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℝ ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  rfl

/-- Exact Krylov / power-iteration decomposition of `(spikedWigner lam v W) ^ s` applied to any
vector `u : EuclideanSpace ℝ ι`:
`((spikedWigner lam v W) ^ s).toEuclideanLin u` equals
`(W ^ s).toEuclideanLin u + ∑ k ∈ Finset.range s, c(s, k) • (W ^ k).toEuclideanLin v`. -/
theorem spikedWigner_pow_toEuclideanLin_decomp (lam : ℝ) (v : EuclideanSpace ℝ ι)
    (W : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) (s : ℕ) :
    ((spikedWigner lam v W) ^ s).toEuclideanLin u =
      (W ^ s).toEuclideanLin u +
        ∑ k ∈ Finset.range s,
          spikedWignerPowerCoeff lam v W u s k • (W ^ k).toEuclideanLin v := by
  induction s with
  | zero =>
      simp
  | succ s ih =>
      rw [pow_succ', toEuclideanLin_mul_apply, ih, spikedWigner_toEuclideanLin, inner_add_right,
        inner_sum, map_add, map_sum]
      simp_rw [inner_smul_right, map_smul, ← toEuclideanLin_mul_apply, ← pow_succ']
      rw [Finset.sum_range_succ']
      simp only [spikedWignerPowerCoeff_succ_zero, spikedWignerPowerCoeff_succ_succ, pow_zero,
        toEuclideanLin_one_apply]
      abel

/-- The leading Krylov coefficient `spikedWignerPowerCoeff lam v W u (s + 1) 0` equals
`lam * ⟪v, ((spikedWigner lam v W) ^ s).toEuclideanLin u⟫_ℝ`. -/
theorem spikedWignerPowerCoeff_succ_zero_eq_inner (lam : ℝ)
    (v : EuclideanSpace ℝ ι) (W : Matrix ι ι ℝ) (u : EuclideanSpace ℝ ι) (s : ℕ) :
    spikedWignerPowerCoeff lam v W u (s + 1) 0 =
      lam * ⟪v, ((spikedWigner lam v W) ^ s).toEuclideanLin u⟫_ℝ := by
  rw [spikedWigner_pow_toEuclideanLin_decomp, inner_add_right, inner_sum]
  simp_rw [inner_smul_right]
  rfl

end SpikedWignerAction

end Matrix

/-! ### Non-degenerate intended-domain witness -/

namespace ProbabilityTheory

/-- Concrete two-dimensional intended-domain witness: on `Fin 2`, there exist a unit spike
`v : EuclideanSpace ℝ (Fin 2)` (`‖v‖ = 1`) and a nontrivial orthogonal rotation
`Q : Matrix (Fin 2) (Fin 2) ℝ` (`Q ≠ 1`, `Q * Qᵀ = 1`) such that under
`normalizedGoeMatrixMeasure 2`:
1. `id` is a normalized GOE matrix,
2. `A ↦ Q * A * Qᵀ` is also a normalized GOE matrix,
3. `A ↦ A.toEuclideanLin v` has law `multivariateGaussian 0 ((2 : ℝ)⁻¹ • (1 + v vᵀ))`, and
4. `Matrix.spikedWigner 2 v A` is almost surely symmetric. -/
theorem exists_fin_two_spikedWigner_normalizedGOE_witness :
    ∃ (v : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ),
      ‖v‖ = 1 ∧
      Q ≠ 1 ∧
      Q * Qᵀ = 1 ∧
      IsNormalizedGOEMatrix id (normalizedGoeMatrixMeasure 2) ∧
      IsNormalizedGOEMatrix (fun A ↦ Q * A * Qᵀ) (normalizedGoeMatrixMeasure 2) ∧
      HasLaw (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A.toEuclideanLin v)
        (multivariateGaussian 0 ((2 : ℝ)⁻¹ • (1 + Matrix.vecMulVec v.ofLp v.ofLp)))
        (normalizedGoeMatrixMeasure 2) ∧
      (∀ᵐ A ∂normalizedGoeMatrixMeasure 2, (Matrix.spikedWigner 2 v A).IsHermitian) := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 : ℝ) / 5, (4 : ℝ) / 5]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := ![![(3 : ℝ) / 5, -(4 : ℝ) / 5], ![(4 : ℝ) / 5, (3 : ℝ) / 5]]
  have hv : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [v, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg v]
  have hQ_ne : Q ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [Q] at h00
  have hQ : Q * Qᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [Q] <;> norm_num
  have hW : IsNormalizedGOEMatrix id (normalizedGoeMatrixMeasure 2) :=
    isNormalizedGOEMatrix_id_normalizedGoeMatrixMeasure 2
  refine ⟨v, Q, hv, hQ_ne, hQ, hW, hW.conj_orthogonal hQ, ?_, ?_⟩
  · simpa using hW.hasLaw_toEuclideanLin_of_norm_eq_one (by decide : 1 ≤ 2) hv
  · exact hW.ae_isHermitian.mono fun A hA ↦ Matrix.isHermitian_spikedWigner 2 v hA

end ProbabilityTheory
