module

public import PaperLib.Analysis.Matrix.MetricProjection
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Augmented Kullback–Leibler Divergences and Total-Variation Distances

This module introduces the foundational definitions and basic data-processing inequalities for
dimension-augmented Kullback–Leibler divergences and normalized total-variation distances between
Borel probability measures on Euclidean spaces `EuclideanSpace ℝ (Fin d)` and
`EuclideanSpace ℝ (Fin n)`:

1. **Row-orthonormal Stiefel matrices and affine projections**:
   `PaperLib.InformationTheory.stiefelRowSet`
   ($\{V \in \mathbb{R}^{d \times n} \mid V V^\top = I_d\}$), its transpose equivalence with
   `Matrix.stiefelMatrixSet` and `Matrix.IsOrthonormalCols`, nonemptiness iff $d \le n$,
   closedness, compactness, and the affine projection map
   `PaperLib.InformationTheory.affineStiefelProj`.
2. **Stiefel embedding sets and projection sets**:
   `PaperLib.InformationTheory.stiefelEmbeddings`,
   `PaperLib.InformationTheory.stiefelDensityEmbeddings`, and
   `PaperLib.InformationTheory.stiefelProjections`, together with membership characterizations,
   inclusion, and nonemptiness of `stiefelProjections Q d` whenever $d \le n$ and `Q` is a
   probability measure.
3. **Augmented KL divergences and augmented TV distances**:
   the projection-based (`augKLLower`, `augTVLower`) and density-embedding-based (`augKLUpper`,
   `augTVUpper`) divergences, elementary infimum/data-processing inequalities
   `augKLLower_le_augKLUpper` and `augTVLower_le_augTVUpper`, $[0, 1]$-bounds for the
   total-variation distances, and concrete Gaussian witnesses on $d = 1, n = 2$.

## Main definitions

* `PaperLib.InformationTheory.stiefelRowSet`: row-orthonormal $d \times n$ real Stiefel matrices
  $\{V \mid V V^\top = I_d\}$.
* `PaperLib.InformationTheory.affineStiefelProj`: affine projection $x \mapsto V x + b$ from
  `EuclideanSpace ℝ (Fin n)` to `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.InformationTheory.stiefelEmbeddings`,
  `PaperLib.InformationTheory.stiefelDensityEmbeddings`: probability measures (and
  Lebesgue-absolutely-continuous measures) pushing forward to `P` along an affine Stiefel
  projection.
* `PaperLib.InformationTheory.stiefelProjections`: pushforwards of `Q` along affine Stiefel
  projections.
* `PaperLib.InformationTheory.augKLLower`, `PaperLib.InformationTheory.augKLUpper`: lower
  (projection-based) and upper (density-embedding-based) augmented KL divergences.
* `PaperLib.InformationTheory.augTVLower`, `PaperLib.InformationTheory.augTVUpper`: lower
  (projection-based) and upper (density-embedding-based) augmented normalized total-variation
  distances.

## Main results

* Stiefel matrix properties: `PaperLib.InformationTheory.stiefelRowSet_def`,
  `PaperLib.InformationTheory.mem_stiefelRowSet_iff`,
  `PaperLib.InformationTheory.mem_stiefelRowSet_iff_transpose_mem_stiefelMatrixSet`,
  `PaperLib.InformationTheory.mem_stiefelRowSet_iff_isOrthonormalCols_transpose`,
  `PaperLib.InformationTheory.stiefelRowSet_nonempty_iff`,
  `PaperLib.InformationTheory.isClosed_stiefelRowSet`,
  `PaperLib.InformationTheory.isCompact_stiefelRowSet`.
* Affine projection regularity: `PaperLib.InformationTheory.affineStiefelProj_def`,
  `PaperLib.InformationTheory.affineStiefelProj_apply`,
  `PaperLib.InformationTheory.continuous_affineStiefelProj`,
  `PaperLib.InformationTheory.measurable_affineStiefelProj`.
* Embedding and projection sets: `PaperLib.InformationTheory.stiefelEmbeddings_def`,
  `PaperLib.InformationTheory.mem_stiefelEmbeddings_iff`,
  `PaperLib.InformationTheory.stiefelDensityEmbeddings_def`,
  `PaperLib.InformationTheory.mem_stiefelDensityEmbeddings_iff`,
  `PaperLib.InformationTheory.stiefelProjections_def`,
  `PaperLib.InformationTheory.mem_stiefelProjections_iff`,
  `PaperLib.InformationTheory.stiefelDensityEmbeddings_subset_stiefelEmbeddings`,
  `PaperLib.InformationTheory.map_affineStiefelProj_mem_stiefelProjections`,
  `PaperLib.InformationTheory.stiefelProjections_nonempty_of_le`.
* Augmented divergence inequalities and bounds: `PaperLib.InformationTheory.augKLLower_def`,
  `PaperLib.InformationTheory.augKLUpper_def`, `PaperLib.InformationTheory.augTVLower_def`,
  `PaperLib.InformationTheory.augTVUpper_def`,
  `PaperLib.InformationTheory.augKLLower_le_klDiv_of_mem`,
  `PaperLib.InformationTheory.augKLUpper_le_klDiv_of_mem`,
  `PaperLib.InformationTheory.augTVLower_le_probTvDist_of_mem`,
  `PaperLib.InformationTheory.augTVUpper_le_probTvDist_of_mem`,
  `PaperLib.InformationTheory.augKLLower_le_augKLUpper`,
  `PaperLib.InformationTheory.augTVLower_le_augTVUpper`,
  `PaperLib.InformationTheory.augTVLower_nonneg`, `PaperLib.InformationTheory.augTVLower_le_one`,
  `PaperLib.InformationTheory.augTVUpper_nonneg`, `PaperLib.InformationTheory.augTVUpper_le_one`.
* Gaussian witnesses ($d = 1, n = 2$):
  `PaperLib.InformationTheory.augKLLower_stdGaussian_fin_one_two`,
  `PaperLib.InformationTheory.augKLUpper_stdGaussian_fin_one_two`,
  `PaperLib.InformationTheory.augTVLower_stdGaussian_fin_one_two`,
  `PaperLib.InformationTheory.augTVUpper_stdGaussian_fin_one_two`,
  `PaperLib.InformationTheory.augTVLower_shifted_scaled_stdGaussian_pos`.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006 (ISBN `978-0-471-24195-9`, DOI `10.1002/047174882x`).
* V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007
  (ISBN `978-3-540-34513-8`, DOI `10.1007/978-3-540-34514-5`).
* F.-P. Paty and M. Cuturi, *Subspace Robust Wasserstein Distances*, 2019
  (DOI `10.48550/arxiv.1901.08949`, `arXiv:1901.08949`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal MatrixOrder Matrix

namespace PaperLib.InformationTheory

/-! ### 1. Row-orthonormal Stiefel matrices and affine projections -/

section StiefelRowSet

/-- The set of `d × n` real matrices with orthonormal rows: `{V | V * Vᵀ = 1}`. -/
def stiefelRowSet (d n : ℕ) : Set (Matrix (Fin d) (Fin n) ℝ) :=
  {V | V * Vᵀ = 1}

/-- Definitional expansion of `stiefelRowSet`. -/
theorem stiefelRowSet_def (d n : ℕ) :
    stiefelRowSet d n = {V : Matrix (Fin d) (Fin n) ℝ | V * Vᵀ = 1} := by rfl

/-- Membership criterion for `stiefelRowSet`. -/
@[simp, grind =]
theorem mem_stiefelRowSet_iff {d n : ℕ} {V : Matrix (Fin d) (Fin n) ℝ} :
    V ∈ stiefelRowSet d n ↔ V * Vᵀ = 1 := by exact Iff.rfl

/-- A matrix `V` has orthonormal rows iff its transpose `Vᵀ` has orthonormal columns. -/
theorem mem_stiefelRowSet_iff_isOrthonormalCols_transpose {d n : ℕ}
    {V : Matrix (Fin d) (Fin n) ℝ} :
    V ∈ stiefelRowSet d n ↔ Vᵀ.IsOrthonormalCols := by
  rw [mem_stiefelRowSet_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]

/-- Bridge between `stiefelRowSet d n` and `Matrix.stiefelMatrixSet (Fin n) (Fin d)` via
matrix transpose. -/
theorem mem_stiefelRowSet_iff_transpose_mem_stiefelMatrixSet {d n : ℕ}
    {V : Matrix (Fin d) (Fin n) ℝ} :
    V ∈ stiefelRowSet d n ↔ Vᵀ ∈ Matrix.stiefelMatrixSet (Fin n) (Fin d) := by
  rw [mem_stiefelRowSet_iff_isOrthonormalCols_transpose, Matrix.mem_stiefelMatrixSet_iff]

private lemma stiefelRowSet_eq_preimage_transpose (d n : ℕ) :
    stiefelRowSet d n = Matrix.transpose ⁻¹' Matrix.stiefelMatrixSet (Fin n) (Fin d) := by
  ext V
  exact mem_stiefelRowSet_iff_transpose_mem_stiefelMatrixSet

private lemma stiefelRowSet_eq_image_transpose (d n : ℕ) :
    stiefelRowSet d n = Matrix.transpose '' Matrix.stiefelMatrixSet (Fin n) (Fin d) := by
  ext V
  rw [mem_stiefelRowSet_iff_transpose_mem_stiefelMatrixSet]
  refine ⟨fun hV ↦ ⟨Vᵀ, hV, Matrix.transpose_transpose V⟩, ?_⟩
  rintro ⟨Q, hQ, rfl⟩
  simpa only [Matrix.transpose_transpose] using hQ

/-- `stiefelRowSet d n` is nonempty if and only if `d ≤ n`. -/
theorem stiefelRowSet_nonempty_iff (d n : ℕ) :
    (stiefelRowSet d n).Nonempty ↔ d ≤ n := by
  rw [stiefelRowSet_eq_image_transpose, Set.image_nonempty, Matrix.stiefelMatrixSet_nonempty_iff,
    Fintype.card_fin, Fintype.card_fin]

/-- `stiefelRowSet d n` is closed in `Matrix (Fin d) (Fin n) ℝ`. -/
theorem isClosed_stiefelRowSet (d n : ℕ) : IsClosed (stiefelRowSet d n) := by
  rw [stiefelRowSet_eq_preimage_transpose]
  exact (Matrix.isClosed_stiefelMatrixSet (Fin n) (Fin d)).preimage continuous_id.matrix_transpose

/-- `stiefelRowSet d n` is compact in `Matrix (Fin d) (Fin n) ℝ`. -/
theorem isCompact_stiefelRowSet (d n : ℕ) : IsCompact (stiefelRowSet d n) := by
  rw [stiefelRowSet_eq_image_transpose]
  exact (Matrix.isCompact_stiefelMatrixSet (Fin n) (Fin d)).image continuous_id.matrix_transpose

end StiefelRowSet

section AffineProj

/-- The affine projection `x ↦ V x + b` from `EuclideanSpace ℝ (Fin n)` to
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def affineStiefelProj {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin d) :=
  V.toEuclideanLin x + b

/-- Definitional expansion of `affineStiefelProj`. -/
theorem affineStiefelProj_def {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    affineStiefelProj V b = fun x ↦ V.toEuclideanLin x + b := by rfl

/-- Evaluation formula for `affineStiefelProj`. -/
@[simp]
theorem affineStiefelProj_apply {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin n)) :
    affineStiefelProj V b x = V.toEuclideanLin x + b := by rfl

/-- Every affine projection `affineStiefelProj V b` is continuous. -/
@[continuity, fun_prop]
theorem continuous_affineStiefelProj {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : Continuous (affineStiefelProj V b) := by
  rw [affineStiefelProj_def]
  exact V.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const

/-- Every affine projection `affineStiefelProj V b` is Borel measurable. -/
@[fun_prop]
theorem measurable_affineStiefelProj {d n : ℕ} (V : Matrix (Fin d) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) : Measurable (affineStiefelProj V b) :=
  (continuous_affineStiefelProj V b).measurable

end AffineProj

/-! ### 2. Stiefel embedding sets, density embedding sets, and projection sets -/

section EmbeddingAndProjectionSets

/-- The set of probability measures on `EuclideanSpace ℝ (Fin n)` that push forward to `P`
along some affine Stiefel projection `affineStiefelProj V b` with `V ∈ stiefelRowSet d n`. -/
def stiefelEmbeddings {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {α | IsProbabilityMeasure α ∧ ∃ V ∈ stiefelRowSet d n, ∃ b, α.map (affineStiefelProj V b) = P}

/-- Definitional expansion of `stiefelEmbeddings`. -/
theorem stiefelEmbeddings_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    stiefelEmbeddings P n =
      {α | IsProbabilityMeasure α ∧
        ∃ V ∈ stiefelRowSet d n, ∃ b, α.map (affineStiefelProj V b) = P} := by rfl

/-- Membership criterion for `stiefelEmbeddings`. -/
theorem mem_stiefelEmbeddings_iff {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    {α : Measure (EuclideanSpace ℝ (Fin n))} :
    α ∈ stiefelEmbeddings P n ↔
      IsProbabilityMeasure α ∧
        ∃ V ∈ stiefelRowSet d n, ∃ b, α.map (affineStiefelProj V b) = P := by exact Iff.rfl

/-- The set of Lebesgue-absolutely-continuous Stiefel embeddings of `P` into
`EuclideanSpace ℝ (Fin n)`. -/
def stiefelDensityEmbeddings {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {α ∈ stiefelEmbeddings P n | α ≪ volume}

/-- Definitional expansion of `stiefelDensityEmbeddings`. -/
theorem stiefelDensityEmbeddings_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    stiefelDensityEmbeddings P n = {α ∈ stiefelEmbeddings P n | α ≪ volume} := by rfl

/-- Membership criterion for `stiefelDensityEmbeddings`. -/
theorem mem_stiefelDensityEmbeddings_iff {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    {α : Measure (EuclideanSpace ℝ (Fin n))} :
    α ∈ stiefelDensityEmbeddings P n ↔ α ∈ stiefelEmbeddings P n ∧ α ≪ volume := by exact Iff.rfl

/-- Every density Stiefel embedding belongs to `stiefelEmbeddings`. -/
theorem stiefelDensityEmbeddings_subset_stiefelEmbeddings {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) (n : ℕ) :
    stiefelDensityEmbeddings P n ⊆ stiefelEmbeddings P n :=
  fun _ hα ↦ hα.1

/-- The set of probability measures on `EuclideanSpace ℝ (Fin d)` obtained as pushforwards of
`Q` along affine Stiefel projections `affineStiefelProj V b` with `V ∈ stiefelRowSet d n`. -/
def stiefelProjections {n : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin n))) (d : ℕ) :
    Set (Measure (EuclideanSpace ℝ (Fin d))) :=
  {β | IsProbabilityMeasure β ∧ ∃ V ∈ stiefelRowSet d n, ∃ b, Q.map (affineStiefelProj V b) = β}

/-- Definitional expansion of `stiefelProjections`. -/
theorem stiefelProjections_def {n : ℕ} (Q : Measure (EuclideanSpace ℝ (Fin n))) (d : ℕ) :
    stiefelProjections Q d =
      {β | IsProbabilityMeasure β ∧
        ∃ V ∈ stiefelRowSet d n, ∃ b, Q.map (affineStiefelProj V b) = β} := by rfl

/-- Membership criterion for `stiefelProjections`. -/
theorem mem_stiefelProjections_iff {d n : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    {β : Measure (EuclideanSpace ℝ (Fin d))} :
    β ∈ stiefelProjections Q d ↔
      IsProbabilityMeasure β ∧
        ∃ V ∈ stiefelRowSet d n, ∃ b, Q.map (affineStiefelProj V b) = β := by exact Iff.rfl

/-- Any pushforward of a probability measure `Q` along `affineStiefelProj V b` with
`V ∈ stiefelRowSet d n` belongs to `stiefelProjections Q d`. -/
theorem map_affineStiefelProj_mem_stiefelProjections {d n : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Q]
    {V : Matrix (Fin d) (Fin n) ℝ} (hV : V ∈ stiefelRowSet d n)
    (b : EuclideanSpace ℝ (Fin d)) :
    Q.map (affineStiefelProj V b) ∈ stiefelProjections Q d :=
  ⟨inferInstance, V, hV, b, rfl⟩

/-- When `d ≤ n` and `Q` is a probability measure, `stiefelProjections Q d` is nonempty. -/
theorem stiefelProjections_nonempty_of_le {d n : ℕ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure Q] (hdn : d ≤ n) :
    (stiefelProjections Q d).Nonempty := by
  obtain ⟨V, hV⟩ := (stiefelRowSet_nonempty_iff d n).mpr hdn
  exact ⟨Q.map (affineStiefelProj V 0), map_affineStiefelProj_mem_stiefelProjections hV 0⟩

end EmbeddingAndProjectionSets

/-! ### 3. Augmented KL divergences and augmented TV distances -/

section AugmentedDivergences

/-- Lower (projection-based) augmented Kullback–Leibler divergence
`⨅ β ∈ stiefelProjections Q d, klDiv P β`. -/
noncomputable def augKLLower {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ β ∈ stiefelProjections Q d, klDiv P β

/-- Definitional expansion of `augKLLower`. -/
theorem augKLLower_def {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    augKLLower P Q = ⨅ β ∈ stiefelProjections Q d, klDiv P β := by rfl

/-- Upper (density-embedding-based) augmented Kullback–Leibler divergence
`⨅ α ∈ stiefelDensityEmbeddings P n, klDiv α Q`. -/
noncomputable def augKLUpper {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ α ∈ stiefelDensityEmbeddings P n, klDiv α Q

/-- Definitional expansion of `augKLUpper`. -/
theorem augKLUpper_def {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    augKLUpper P Q = ⨅ α ∈ stiefelDensityEmbeddings P n, klDiv α Q := by rfl

/-- Lower (projection-based) augmented normalized total-variation distance
`sInf ((fun β ↦ ProbabilityTheory.probTvDist P β) '' stiefelProjections Q d)`. -/
noncomputable def augTVLower {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf ((fun β ↦ ProbabilityTheory.probTvDist P β) '' stiefelProjections Q d)

/-- Definitional expansion of `augTVLower`. -/
theorem augTVLower_def {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    augTVLower P Q =
      sInf ((fun β ↦ ProbabilityTheory.probTvDist P β) '' stiefelProjections Q d) := by rfl

/-- Upper (density-embedding-based) augmented normalized total-variation distance
`sInf ((fun α ↦ ProbabilityTheory.probTvDist α Q) '' stiefelDensityEmbeddings P n)`. -/
noncomputable def augTVUpper {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf ((fun α ↦ ProbabilityTheory.probTvDist α Q) '' stiefelDensityEmbeddings P n)

/-- Definitional expansion of `augTVUpper`. -/
theorem augTVUpper_def {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    augTVUpper P Q =
      sInf ((fun α ↦ ProbabilityTheory.probTvDist α Q) '' stiefelDensityEmbeddings P n) := by rfl

/-- Every Stiefel projection `β ∈ stiefelProjections Q d` upper-bounds `augKLLower P Q`. -/
theorem augKLLower_le_klDiv_of_mem {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    {Q : Measure (EuclideanSpace ℝ (Fin n))} {β : Measure (EuclideanSpace ℝ (Fin d))}
    (hβ : β ∈ stiefelProjections Q d) :
    augKLLower P Q ≤ klDiv P β := by
  rw [augKLLower_def]
  exact iInf₂_le β hβ

/-- Every density Stiefel embedding `α ∈ stiefelDensityEmbeddings P n` upper-bounds
`augKLUpper P Q`. -/
theorem augKLUpper_le_klDiv_of_mem {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (Q : Measure (EuclideanSpace ℝ (Fin n))) {α : Measure (EuclideanSpace ℝ (Fin n))}
    (hα : α ∈ stiefelDensityEmbeddings P n) :
    augKLUpper P Q ≤ klDiv α Q := by
  rw [augKLUpper_def]
  exact iInf₂_le α hα

/-- Every Stiefel projection `β ∈ stiefelProjections Q d` upper-bounds `augTVLower P Q`. -/
theorem augTVLower_le_probTvDist_of_mem {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    {Q : Measure (EuclideanSpace ℝ (Fin n))} {β : Measure (EuclideanSpace ℝ (Fin d))}
    (hβ : β ∈ stiefelProjections Q d) :
    augTVLower P Q ≤ ProbabilityTheory.probTvDist P β := by
  rw [augTVLower_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact ProbabilityTheory.probTvDist_nonneg _ _⟩
    ⟨β, hβ, rfl⟩

/-- Every density Stiefel embedding `α ∈ stiefelDensityEmbeddings P n` upper-bounds
`augTVUpper P Q`. -/
theorem augTVUpper_le_probTvDist_of_mem {d n : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    (Q : Measure (EuclideanSpace ℝ (Fin n))) {α : Measure (EuclideanSpace ℝ (Fin n))}
    (hα : α ∈ stiefelDensityEmbeddings P n) :
    augTVUpper P Q ≤ ProbabilityTheory.probTvDist α Q := by
  rw [augTVUpper_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact ProbabilityTheory.probTvDist_nonneg _ _⟩
    ⟨α, hα, rfl⟩

/-- Data-processing inequality between lower and upper augmented KL divergences:
`augKLLower P Q ≤ augKLUpper P Q` for any `P` and probability measure `Q`. -/
theorem augKLLower_le_augKLUpper {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q] :
    augKLLower P Q ≤ augKLUpper P Q := by
  rw [augKLUpper_def]
  refine le_iInf₂ fun α hα ↦ ?_
  obtain ⟨hprob_α, V, hV, b, hmap⟩ :=
    mem_stiefelEmbeddings_iff.mp (stiefelDensityEmbeddings_subset_stiefelEmbeddings P n hα)
  have hβ : Q.map (affineStiefelProj V b) ∈ stiefelProjections Q d :=
    map_affineStiefelProj_mem_stiefelProjections hV b
  calc augKLLower P Q
      ≤ klDiv P (Q.map (affineStiefelProj V b)) := augKLLower_le_klDiv_of_mem P hβ
    _ = klDiv (α.map (affineStiefelProj V b)) (Q.map (affineStiefelProj V b)) := by rw [hmap]
    _ ≤ klDiv α Q := klDiv_map_le α Q (measurable_affineStiefelProj V b)

/-- Data-processing inequality between lower and upper augmented normalized TV distances when
`stiefelDensityEmbeddings P n` is nonempty. -/
theorem augTVLower_le_augTVUpper {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    (hne : (stiefelDensityEmbeddings P n).Nonempty) :
    augTVLower P Q ≤ augTVUpper P Q := by
  rw [augTVUpper_def]
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨α, hα, rfl⟩
  obtain ⟨_, V, hV, b, hmap⟩ :=
    mem_stiefelEmbeddings_iff.mp (stiefelDensityEmbeddings_subset_stiefelEmbeddings P n hα)
  have hβ : Q.map (affineStiefelProj V b) ∈ stiefelProjections Q d :=
    map_affineStiefelProj_mem_stiefelProjections hV b
  calc augTVLower P Q
      ≤ ProbabilityTheory.probTvDist P (Q.map (affineStiefelProj V b)) :=
        augTVLower_le_probTvDist_of_mem P hβ
    _ = ProbabilityTheory.probTvDist (α.map (affineStiefelProj V b))
          (Q.map (affineStiefelProj V b)) := by rw [hmap]
    _ ≤ ProbabilityTheory.probTvDist α Q :=
        ProbabilityTheory.probTvDist_map_le (measurable_affineStiefelProj V b) α Q

/-- Nonnegativity of `augTVLower`. -/
theorem augTVLower_nonneg {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) : 0 ≤ augTVLower P Q := by
  rw [augTVLower_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ ProbabilityTheory.probTvDist_nonneg _ _

/-- Upper bound `augTVLower P Q ≤ 1` when `d ≤ n` and `P`, `Q` are probability measures. -/
theorem augTVLower_le_one {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hdn : d ≤ n) : augTVLower P Q ≤ 1 := by
  obtain ⟨β, hβ⟩ := stiefelProjections_nonempty_of_le (Q := Q) hdn
  have hprob_β : IsProbabilityMeasure β := (mem_stiefelProjections_iff.mp hβ).1
  exact (augTVLower_le_probTvDist_of_mem P hβ).trans (ProbabilityTheory.probTvDist_le_one P β)

/-- Nonnegativity of `augTVUpper`. -/
theorem augTVUpper_nonneg {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) : 0 ≤ augTVUpper P Q := by
  rw [augTVUpper_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ ProbabilityTheory.probTvDist_nonneg _ _

/-- Upper bound `augTVUpper P Q ≤ 1` when `stiefelDensityEmbeddings P n` is nonempty and `Q` is
a probability measure. -/
theorem augTVUpper_le_one {d n : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (Q : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Q]
    (hne : (stiefelDensityEmbeddings P n).Nonempty) :
    augTVUpper P Q ≤ 1 := by
  obtain ⟨α, hα⟩ := hne
  have hprob_α : IsProbabilityMeasure α :=
    (mem_stiefelEmbeddings_iff.mp (stiefelDensityEmbeddings_subset_stiefelEmbeddings P n hα)).1
  exact (augTVUpper_le_probTvDist_of_mem Q hα).trans (ProbabilityTheory.probTvDist_le_one α Q)

end AugmentedDivergences

/-! ### 4. Concrete Gaussian witnesses for `d = 1, n = 2` -/

section Witnesses

private def projFirstCoordOneTwo : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

private lemma projFirstCoordOneTwo_mem_stiefelRowSet :
    projFirstCoordOneTwo ∈ stiefelRowSet 1 2 := by
  rw [mem_stiefelRowSet_iff]
  ext i j
  fin_cases i
  fin_cases j
  simp [projFirstCoordOneTwo, Matrix.mul_apply]

private lemma map_affineStiefelProj_stdGaussian_fin_one_two
    {V : Matrix (Fin 1) (Fin 2) ℝ} (hV : V ∈ stiefelRowSet 1 2)
    (b : EuclideanSpace ℝ (Fin 1)) :
    (stdGaussian (EuclideanSpace ℝ (Fin 2))).map (affineStiefelProj V b) =
      multivariateGaussian b 1 := by
  rw [← multivariateGaussian_zero_one, affineStiefelProj_def,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one V b,
    map_zero, zero_add, Matrix.mul_one, mem_stiefelRowSet_iff.mp hV]

private lemma stdGaussian_fin_one_mem_stiefelProjections_stdGaussian_fin_two :
    stdGaussian (EuclideanSpace ℝ (Fin 1)) ∈
      stiefelProjections (stdGaussian (EuclideanSpace ℝ (Fin 2))) 1 := by
  refine mem_stiefelProjections_iff.mpr ⟨inferInstance, projFirstCoordOneTwo,
    projFirstCoordOneTwo_mem_stiefelRowSet, 0, ?_⟩
  rw [map_affineStiefelProj_stdGaussian_fin_one_two projFirstCoordOneTwo_mem_stiefelRowSet 0,
    multivariateGaussian_zero_one]

private lemma stdGaussian_fin_two_mem_stiefelDensityEmbeddings_stdGaussian_fin_one :
    stdGaussian (EuclideanSpace ℝ (Fin 2)) ∈
      stiefelDensityEmbeddings (stdGaussian (EuclideanSpace ℝ (Fin 1))) 2 := by
  refine mem_stiefelDensityEmbeddings_iff.mpr ⟨mem_stiefelEmbeddings_iff.mpr
    ⟨inferInstance, projFirstCoordOneTwo, projFirstCoordOneTwo_mem_stiefelRowSet, 0, ?_⟩, ?_⟩
  · rw [map_affineStiefelProj_stdGaussian_fin_one_two projFirstCoordOneTwo_mem_stiefelRowSet 0,
      multivariateGaussian_zero_one]
  · rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _

/-- Concrete witness (`d = 1, n = 2`): `augKLLower` vanishes between standard Gaussians. -/
theorem augKLLower_stdGaussian_fin_one_two :
    augKLLower (stdGaussian (EuclideanSpace ℝ (Fin 1)))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) = 0 :=
  le_antisymm (by
    simpa only [klDiv_self] using augKLLower_le_klDiv_of_mem
      (stdGaussian (EuclideanSpace ℝ (Fin 1)))
      stdGaussian_fin_one_mem_stiefelProjections_stdGaussian_fin_two) bot_le

/-- Concrete witness (`d = 1, n = 2`): `augKLUpper` vanishes between standard Gaussians. -/
theorem augKLUpper_stdGaussian_fin_one_two :
    augKLUpper (stdGaussian (EuclideanSpace ℝ (Fin 1)))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) = 0 :=
  le_antisymm (by
    simpa only [klDiv_self] using augKLUpper_le_klDiv_of_mem
      (stdGaussian (EuclideanSpace ℝ (Fin 2)))
      stdGaussian_fin_two_mem_stiefelDensityEmbeddings_stdGaussian_fin_one) bot_le

/-- Concrete witness (`d = 1, n = 2`): `augTVLower` vanishes between standard Gaussians. -/
theorem augTVLower_stdGaussian_fin_one_two :
    augTVLower (stdGaussian (EuclideanSpace ℝ (Fin 1)))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) = 0 :=
  le_antisymm (by
    simpa only [ProbabilityTheory.probTvDist_self] using augTVLower_le_probTvDist_of_mem
      (stdGaussian (EuclideanSpace ℝ (Fin 1)))
      stdGaussian_fin_one_mem_stiefelProjections_stdGaussian_fin_two)
    (augTVLower_nonneg _ _)

/-- Concrete witness (`d = 1, n = 2`): `augTVUpper` vanishes between standard Gaussians. -/
theorem augTVUpper_stdGaussian_fin_one_two :
    augTVUpper (stdGaussian (EuclideanSpace ℝ (Fin 1)))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) = 0 :=
  le_antisymm (by
    simpa only [ProbabilityTheory.probTvDist_self] using augTVUpper_le_probTvDist_of_mem
      (stdGaussian (EuclideanSpace ℝ (Fin 2)))
      stdGaussian_fin_two_mem_stiefelDensityEmbeddings_stdGaussian_fin_one)
    (augTVUpper_nonneg _ _)

private lemma probTvDist_gaussianReal_four_one_ge (m₀ b₀ : ℝ) :
    (3 / 8 : ℝ) * (√(2 * π))⁻¹ ≤
      ProbabilityTheory.probTvDist (gaussianReal m₀ 4) (gaussianReal b₀ 1) := by
  let S : Set ℝ := Set.Icc (b₀ - 1 / 2) (b₀ + 1 / 2)
  have hS : MeasurableSet S := measurableSet_Icc
  have hvol : volume.real S = 1 := by
    rw [measureReal_def, Real.volume_Icc]
    norm_num [ENNReal.toReal_ofReal]
  have hupper : (gaussianReal m₀ 4).real S ≤ (1 / 2 : ℝ) * (√(2 * π))⁻¹ := by
    rw [measureReal_def, gaussianReal_apply_eq_integral m₀ (by norm_num),
      ENNReal.toReal_ofReal (setIntegral_nonneg hS fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
    have hconst : ∫ _ in S, (1 / 2 : ℝ) * (√(2 * π))⁻¹ = (1 / 2 : ℝ) * (√(2 * π))⁻¹ := by
      rw [setIntegral_const, hvol, smul_eq_mul, one_mul]
    rw [← hconst]
    refine setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
      (integrableOn_const measure_Icc_lt_top.ne) hS fun x _ ↦ ?_
    rw [gaussianPDFReal_def]
    dsimp only
    have hexp : rexp (-(x - m₀) ^ 2 / (2 * (4 : ℝ≥0))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by norm_num))
    have hsqrt4 : √(2 * π * ((4 : ℝ≥0) : ℝ)) = 2 * √(2 * π) := by
      rw [show (2 * π * ((4 : ℝ≥0) : ℝ)) = (2 * π) * 2 ^ 2 by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      ring
    calc (√(2 * π * ((4 : ℝ≥0) : ℝ)))⁻¹ * rexp (-(x - m₀) ^ 2 / (2 * (4 : ℝ≥0)))
        ≤ (√(2 * π * ((4 : ℝ≥0) : ℝ)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = (1 / 2 : ℝ) * (√(2 * π))⁻¹ := by rw [mul_one, hsqrt4, mul_inv]; ring
  have hlower : (7 / 8 : ℝ) * (√(2 * π))⁻¹ ≤ (gaussianReal b₀ 1).real S := by
    rw [measureReal_def, gaussianReal_apply_eq_integral b₀ (by norm_num),
      ENNReal.toReal_ofReal (setIntegral_nonneg hS fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)]
    have hconst : ∫ _ in S, (7 / 8 : ℝ) * (√(2 * π))⁻¹ = (7 / 8 : ℝ) * (√(2 * π))⁻¹ := by
      rw [setIntegral_const, hvol, smul_eq_mul, one_mul]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
      (integrable_gaussianPDFReal _ _).integrableOn hS fun x hx ↦ ?_
    rw [gaussianPDFReal_def]
    dsimp only
    have hsq : (x - b₀) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have h1 : -(1 / 2 : ℝ) ≤ x - b₀ := by linarith [hx.1]
      have h2 : x - b₀ ≤ 1 / 2 := by linarith [hx.2]
      nlinarith
    have hexp : (7 / 8 : ℝ) ≤ rexp (-(x - b₀) ^ 2 / (2 * (1 : ℝ≥0))) := by
      calc (7 / 8 : ℝ) = -(1 / 8 : ℝ) + 1 := by norm_num
        _ ≤ rexp (-(1 / 8 : ℝ)) := Real.add_one_le_exp _
        _ ≤ rexp (-(x - b₀) ^ 2 / (2 * (1 : ℝ≥0))) :=
            Real.exp_le_exp.mpr (by norm_num at hsq ⊢; linarith)
    calc (7 / 8 : ℝ) * (√(2 * π))⁻¹
        = (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * (7 / 8 : ℝ) := by simp [mul_comm]
      _ ≤ (√(2 * π * ((1 : ℝ≥0) : ℝ)))⁻¹ * rexp (-(x - b₀) ^ 2 / (2 * (1 : ℝ≥0))) :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hdiff : (3 / 8 : ℝ) * (√(2 * π))⁻¹ ≤
      |(gaussianReal m₀ 4).real S - (gaussianReal b₀ 1).real S| := by
    have h1 : (3 / 8 : ℝ) * (√(2 * π))⁻¹ ≤
        (gaussianReal b₀ 1).real S - (gaussianReal m₀ 4).real S := by
      linarith
    exact h1.trans (by rw [abs_sub_comm]; exact le_abs_self _)
  exact hdiff.trans (ProbabilityTheory.abs_measureReal_sub_le_probTvDist
    (gaussianReal m₀ 4) (gaussianReal b₀ 1) hS)

/-- Concrete shifted and scaled witness (`d = 1, n = 2`): scaling `stdGaussian` on
`EuclideanSpace ℝ (Fin 1)` by `2` and shifting by `e₀` gives strictly positive `augTVLower`
against `stdGaussian (EuclideanSpace ℝ (Fin 2))`. -/
theorem augTVLower_shifted_scaled_stdGaussian_pos :
    0 < augTVLower
      ((stdGaussian (EuclideanSpace ℝ (Fin 1))).map
        (fun x ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ) + (2 : ℝ) • x))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  let m : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let P : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun x ↦ m + (2 : ℝ) • x)
  let Q : Measure (EuclideanSpace ℝ (Fin 2)) := stdGaussian (EuclideanSpace ℝ (Fin 2))
  have hP_eq : P = multivariateGaussian m ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
    dsimp [P]
    rw [← multivariateGaussian_zero_one,
      TauCeti.Probability.map_add_smul_multivariateGaussian 0 Matrix.PosSemidef.one m 2,
      smul_zero, add_zero]
    norm_num
  have hS4 : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  have hP_eval : P.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = gaussianReal (m 0) 4 := by
    rw [hP_eq, (measurePreserving_eval_multivariateGaussian hS4 (μ := m) (i := 0)).map_eq]
    congr 1
    simp
  have hc_pos : 0 < (3 / 8 : ℝ) * (√(2 * π))⁻¹ := by positivity
  refine hc_pos.trans_le ?_
  rw [augTVLower_def]
  refine le_csInf ((stiefelProjections_nonempty_of_le (Q := Q) (by norm_num)).image _) ?_
  rintro _ ⟨β, hβ, rfl⟩
  obtain ⟨_, V, hV, b, hmap⟩ := mem_stiefelProjections_iff.mp hβ
  have hβ_eq : β = multivariateGaussian b 1 := by
    rw [← hmap]
    exact map_affineStiefelProj_stdGaussian_fin_one_two hV b
  have hβ_eval : β.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) = gaussianReal (b 0) 1 := by
    rw [hβ_eq, (measurePreserving_eval_multivariateGaussian Matrix.PosSemidef.one
      (μ := b) (i := 0)).map_eq]
    congr 1
    simp
  calc (3 / 8 : ℝ) * (√(2 * π))⁻¹
      ≤ ProbabilityTheory.probTvDist (gaussianReal (m 0) 4) (gaussianReal (b 0) 1) :=
        probTvDist_gaussianReal_four_one_ge (m 0) (b 0)
    _ = ProbabilityTheory.probTvDist (P.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0))
          (β.map (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0)) := by rw [hP_eval, hβ_eval]
    _ ≤ ProbabilityTheory.probTvDist P β :=
        ProbabilityTheory.probTvDist_map_le (by fun_prop) P β

end Witnesses

end PaperLib.InformationTheory
