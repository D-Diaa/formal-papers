module

public import PaperLib.AlgebraicTopology.PersistentHomology.MagnitudeHomology.SimilarityMatrix
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Matrix Magnitude, Finite Subspace Metric, and Basic Metric Magnitude

Foundational theory of matrix magnitude and finite metric-space magnitude on canonical Mathlib and
`MagnitudeHomology` types: matrix weightings/coweightings and `Matrix.magnitude` (sum invariance,
symmetric, invertible, positive definite, empty); Hausdorff metric on `Metric.NonemptyFinset M`;
scale-`t` metric magnitude `Metric.finiteMagAt`, `Metric.finiteMag`, empty/singleton/pair formulas,
isometry invariance, and `Metric.ScaledProd`; the explicit $\tanh$ formula and $t \to 0^+$ limit $1$
on finite subsets of $\mathbb{R}$; and concrete positive/negative witnesses.

## Main declarations

* `Matrix.IsWeighting`, `Matrix.IsCoweighting`, `Matrix.HasMagnitude`, `Matrix.magnitude`,
  `Matrix.IsWeighting.sum_eq_sum_of_isCoweighting`, `Matrix.IsWeighting.magnitude_eq_sum`,
  `Matrix.IsSymm.hasMagnitude_iff_exists_isWeighting`, `Matrix.hasMagnitude_of_isUnit`,
  `Matrix.magnitude_eq_sum_adjugate_div_det`, `Matrix.continuousOn_magnitude_isUnit`,
  `Matrix.PosDef.hasMagnitude`, `Matrix.PosDef.magnitude_eq_sum_inv`,
  `Matrix.posDef_of_isEmpty`, `Matrix.magnitude_of_isEmpty`.
* `Metric.NonemptyFinset`, `Metric.NonemptyFinset.toNonemptyCompacts`,
  `Metric.instMetricSpaceNonemptyFinset`, `Metric.isometry_toNonemptyCompacts`,
  `Metric.denseRange_toNonemptyCompacts`.
* `Metric.HasMetricMagAt`, `Metric.finiteMagAt`, `Metric.HasMetricMag`, `Metric.finiteMag`,
  `Metric.finiteMag_empty`, `Metric.finiteMag_singleton`, `Metric.finiteMag_pair`,
  `Isometry.finiteMagAt_map`, `Metric.ScaledProd`, `Metric.finiteMag_scaledProd_slice`.
* `Metric.hasMetricMagAt_image_strictMono_real`, `Metric.finiteMagAt_image_strictMono_real`,
  `Metric.finiteMag_image_strictMono_real`,
  `Metric.tendsto_finiteMagAt_image_strictMono_real_nhdsGT_zero`.
* `Metric.finiteMag_zero_one_two`, `Matrix.notCoweightableTwoByTwo`.

## Source correspondence

* Layer 3 infrastructure for metric magnitude following Leinster (*The magnitude of metric spaces*)
  and Kališnik--Lešnik (*Tractable Metric Spaces and the Continuity of Magnitude*).
-/

@[expose] public section

open PaperLib

namespace Matrix

/-! ### Weightings, coweightings, and matrix magnitude -/

section Weighting

variable {α R : Type*} [Fintype α] [Semiring R]

/-- A vector `w : α → R` is a *weighting* for `A : Matrix α α R` if `A *ᵥ w = 1`. -/
def IsWeighting (A : Matrix α α R) (w : α → R) : Prop := A *ᵥ w = 1

lemma isWeighting_def (A : Matrix α α R) (w : α → R) :
    A.IsWeighting w ↔ A *ᵥ w = 1 := Iff.rfl

@[simp, grind =] lemma isWeighting_iff (A : Matrix α α R) (w : α → R) :
    A.IsWeighting w ↔ A *ᵥ w = 1 := Iff.rfl

/-- Entrywise sum characterization of `Matrix.IsWeighting`. -/
theorem isWeighting_iff_sum (A : Matrix α α R) (w : α → R) :
    A.IsWeighting w ↔ ∀ i : α, ∑ j : α, A i j * w j = 1 := by
  rw [isWeighting_iff, funext_iff]; simp [Matrix.mulVec, dotProduct]

/-- A vector `v : α → R` is a *coweighting* for `A : Matrix α α R` if `Aᵀ *ᵥ v = 1`. -/
def IsCoweighting (A : Matrix α α R) (v : α → R) : Prop := Aᵀ *ᵥ v = 1

lemma isCoweighting_def (A : Matrix α α R) (v : α → R) :
    A.IsCoweighting v ↔ Aᵀ *ᵥ v = 1 := Iff.rfl

@[simp, grind =] lemma isCoweighting_iff (A : Matrix α α R) (v : α → R) :
    A.IsCoweighting v ↔ Aᵀ *ᵥ v = 1 := Iff.rfl

/-- Entrywise sum characterization of `Matrix.IsCoweighting`. -/
theorem isCoweighting_iff_sum (A : Matrix α α R) (v : α → R) :
    A.IsCoweighting v ↔ ∀ j : α, ∑ i : α, A i j * v i = 1 := by
  rw [isCoweighting_iff, funext_iff]; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

lemma isCoweighting_transpose_iff (A : Matrix α α R) (v : α → R) :
    Aᵀ.IsCoweighting v ↔ A.IsWeighting v := by
  rw [isCoweighting_iff, Matrix.transpose_transpose, isWeighting_iff]

lemma isWeighting_transpose_iff (A : Matrix α α R) (v : α → R) :
    Aᵀ.IsWeighting v ↔ A.IsCoweighting v := Iff.rfl

/-- On a symmetric matrix, coweightings coincide with weightings. -/
theorem IsSymm.isCoweighting_iff {A : Matrix α α R} (hA : A.IsSymm) (v : α → R) :
    A.IsCoweighting v ↔ A.IsWeighting v := by
  rw [Matrix.isCoweighting_iff, hA.eq, Matrix.isWeighting_iff]

/-- A square matrix `A` has magnitude if it admits both a weighting and a coweighting. -/
def HasMagnitude (A : Matrix α α R) : Prop :=
  (∃ w : α → R, A.IsWeighting w) ∧ (∃ v : α → R, A.IsCoweighting v)

lemma hasMagnitude_def (A : Matrix α α R) :
    A.HasMagnitude ↔ (∃ w, A.IsWeighting w) ∧ (∃ v, A.IsCoweighting v) := Iff.rfl

@[simp, grind =] lemma hasMagnitude_iff (A : Matrix α α R) :
    A.HasMagnitude ↔ (∃ w, A.IsWeighting w) ∧ (∃ v, A.IsCoweighting v) := Iff.rfl

lemma hasMagnitude_transpose_iff (A : Matrix α α R) :
    Aᵀ.HasMagnitude ↔ A.HasMagnitude := by
  rw [hasMagnitude_iff, hasMagnitude_iff, and_comm]
  simp only [isWeighting_transpose_iff, isCoweighting_transpose_iff]

/-- A symmetric matrix has magnitude if and only if it admits a weighting. -/
theorem IsSymm.hasMagnitude_iff_exists_isWeighting {A : Matrix α α R} (hA : A.IsSymm) :
    A.HasMagnitude ↔ ∃ w : α → R, A.IsWeighting w := by
  rw [hasMagnitude_iff]; simp only [hA.isCoweighting_iff, and_self]

/-- Standalone symmetric characterization of `Matrix.HasMagnitude`. -/
theorem hasMagnitude_iff_exists_isWeighting {A : Matrix α α R} (hA : A.IsSymm) :
    A.HasMagnitude ↔ ∃ w : α → R, A.IsWeighting w := hA.hasMagnitude_iff_exists_isWeighting

end Weighting

section SumInvariance

variable {α R : Type*} [Fintype α] [CommSemiring R]

/-- Any weighting `w` and coweighting `v` of `A` have the same component sum. -/
theorem IsWeighting.sum_eq_sum_of_isCoweighting {A : Matrix α α R} {w v : α → R}
    (hw : A.IsWeighting w) (hv : A.IsCoweighting v) : ∑ i : α, w i = ∑ i : α, v i := by
  rw [isWeighting_iff_sum] at hw; rw [isCoweighting_iff_sum] at hv
  calc ∑ j : α, w j = ∑ j : α, (∑ i : α, A i j * v i) * w j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hv j, one_mul]
    _ = ∑ i : α, (∑ j : α, A i j * w j) * v i := by
        simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : α, v i := Finset.sum_congr rfl fun i _ ↦ by rw [hw i, one_mul]

end SumInvariance

section RealMagnitude

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The magnitude of `A : Matrix α α ℝ`, equal to the component sum of a weighting when
`A.HasMagnitude` holds and `0` otherwise. -/
noncomputable def magnitude (A : Matrix α α ℝ) : ℝ := by
  classical exact if h : A.HasMagnitude then ∑ i : α, h.1.choose i else 0

lemma magnitude_def (A : Matrix α α ℝ) : A.magnitude =
    by classical exact if h : A.HasMagnitude then ∑ i : α, h.1.choose i else 0 := rfl

/-- Outside `Matrix.HasMagnitude`, the totalized `Matrix.magnitude` returns `0`. -/
theorem magnitude_of_not_hasMagnitude {A : Matrix α α ℝ} (hA : ¬ A.HasMagnitude) :
    A.magnitude = 0 := by classical rw [magnitude_def]; simp only [hA, ↓reduceDIte]

/-- If `A` has magnitude and `w` is a weighting of `A`, then `A.magnitude = ∑ i, w i`. -/
theorem IsWeighting.magnitude_eq_sum {A : Matrix α α ℝ} {w : α → ℝ}
    (hw : A.IsWeighting w) (hA : A.HasMagnitude) : A.magnitude = ∑ i : α, w i := by
  classical rw [magnitude_def]; simp only [hA, ↓reduceDIte]
  obtain ⟨v, hv⟩ := hA.2
  exact (hA.1.choose_spec.sum_eq_sum_of_isCoweighting hv).trans
    (hw.sum_eq_sum_of_isCoweighting hv).symm

/-- If `A` has magnitude and `v` is a coweighting of `A`, then `A.magnitude = ∑ i, v i`. -/
theorem IsCoweighting.magnitude_eq_sum {A : Matrix α α ℝ} {v : α → ℝ}
    (hv : A.IsCoweighting v) (hA : A.HasMagnitude) : A.magnitude = ∑ i : α, v i := by
  obtain ⟨w, hw⟩ := hA.1; rw [hw.magnitude_eq_sum hA, hw.sum_eq_sum_of_isCoweighting hv]

/-- If `A` is symmetric and `w` is a weighting of `A`, then `A.magnitude = ∑ i, w i`. -/
theorem IsSymm.magnitude_eq_sum {A : Matrix α α ℝ} (hA : A.IsSymm) {w : α → ℝ}
    (hw : A.IsWeighting w) : A.magnitude = ∑ i : α, w i :=
  hw.magnitude_eq_sum (hA.hasMagnitude_iff_exists_isWeighting.mpr ⟨w, hw⟩)

/-- Transposing a real square matrix preserves its magnitude. -/
@[simp] theorem magnitude_transpose (A : Matrix α α ℝ) : Aᵀ.magnitude = A.magnitude := by
  by_cases hA : A.HasMagnitude
  · obtain ⟨w, hw⟩ := hA.1
    rw [((isCoweighting_transpose_iff A w).mpr hw).magnitude_eq_sum
        ((hasMagnitude_transpose_iff A).mpr hA), hw.magnitude_eq_sum hA]
  · rw [magnitude_of_not_hasMagnitude hA,
      magnitude_of_not_hasMagnitude (by rwa [hasMagnitude_transpose_iff])]

private lemma isWeighting_submatrix_equiv {R : Type*} [Semiring R] (e : β ≃ α)
    {A : Matrix α α R} {w : α → R} (hw : A.IsWeighting w) :
    (A.submatrix e e).IsWeighting (w ∘ e) := by
  rw [isWeighting_iff_sum]; intro i; have hrow := (isWeighting_iff_sum _ _).mp hw (e i)
  rw [← e.sum_comp fun j ↦ A (e i) j * w j] at hrow; simpa [Matrix.submatrix_apply] using hrow

private lemma exists_isWeighting_submatrix_equiv {R : Type*} [Semiring R] (e : β ≃ α)
    (A : Matrix α α R) :
    (∃ w : β → R, (A.submatrix e e).IsWeighting w) ↔ ∃ w : α → R, A.IsWeighting w := by
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w ∘ e.symm, (isWeighting_iff_sum _ _).mpr fun i ↦ ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨w ∘ e, isWeighting_submatrix_equiv e hw⟩⟩
  have hrow := (isWeighting_iff_sum _ _).mp hw (e.symm i)
  rw [← e.sum_comp fun j ↦ A i j * (w ∘ e.symm) j]; simpa [Matrix.submatrix_apply] using hrow

/-- Reindexing a square matrix by an equivalence preserves `Matrix.HasMagnitude`. -/
theorem hasMagnitude_submatrix_equiv {R : Type*} [Semiring R] (e : β ≃ α) (A : Matrix α α R) :
    (A.submatrix e e).HasMagnitude ↔ A.HasMagnitude := by
  rw [hasMagnitude_iff, hasMagnitude_iff]
  refine and_congr (exists_isWeighting_submatrix_equiv e A) ?_
  simpa only [← isWeighting_transpose_iff, ← Matrix.transpose_submatrix] using
    exists_isWeighting_submatrix_equiv e Aᵀ

/-- Reindexing a real square matrix by an equivalence preserves `Matrix.magnitude`. -/
theorem magnitude_submatrix_equiv (e : β ≃ α) (A : Matrix α α ℝ) :
    (A.submatrix e e).magnitude = A.magnitude := by
  by_cases hA : A.HasMagnitude
  · obtain ⟨w, hw⟩ := hA.1
    rw [(isWeighting_submatrix_equiv e hw).magnitude_eq_sum
        ((hasMagnitude_submatrix_equiv e A).mpr hA), hw.magnitude_eq_sum hA]
    exact e.sum_comp w
  · rw [magnitude_of_not_hasMagnitude hA,
      magnitude_of_not_hasMagnitude (mt (hasMagnitude_submatrix_equiv e A).mp hA)]

end RealMagnitude

section InvertibleAndPosDef

variable {α : Type*} [Fintype α]

section Decidable

variable [DecidableEq α]

/-- Every invertible real matrix admits the weighting `A⁻¹ *ᵥ 1`. -/
theorem isWeighting_inv_mulVec_one {A : Matrix α α ℝ} (hA : IsUnit A) :
    A.IsWeighting (A⁻¹ *ᵥ 1) := by
  rw [isWeighting_iff, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]

/-- Every invertible real matrix admits the coweighting `A⁻¹ᵀ *ᵥ 1`. -/
theorem isCoweighting_inv_transpose_mulVec_one {A : Matrix α α ℝ} (hA : IsUnit A) :
    A.IsCoweighting (A⁻¹ᵀ *ᵥ 1) := by
  rw [isCoweighting_iff, Matrix.transpose_nonsing_inv, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact
      (Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]

/-- Every invertible real matrix has magnitude (`Matrix.HasMagnitude`). -/
theorem hasMagnitude_of_isUnit {A : Matrix α α ℝ} (hA : IsUnit A) : A.HasMagnitude :=
  ⟨⟨A⁻¹ *ᵥ 1, isWeighting_inv_mulVec_one hA⟩,
    ⟨A⁻¹ᵀ *ᵥ 1, isCoweighting_inv_transpose_mulVec_one hA⟩⟩

/-- For an invertible real matrix `A`, `A.magnitude` is the sum of all entries of `A⁻¹`. -/
theorem magnitude_eq_sum_inv_of_isUnit {A : Matrix α α ℝ} (hA : IsUnit A) :
    A.magnitude = ∑ i : α, ∑ j : α, A⁻¹ i j := by
  rw [(isWeighting_inv_mulVec_one hA).magnitude_eq_sum (hasMagnitude_of_isUnit hA)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct]

/-- For an invertible real matrix `A`, `A.magnitude = (∑ i, ∑ j, A.adjugate i j) / A.det`. -/
theorem magnitude_eq_sum_adjugate_div_det {A : Matrix α α ℝ} (hA : IsUnit A) :
    A.magnitude = (∑ i : α, ∑ j : α, A.adjugate i j) / A.det := by
  rw [magnitude_eq_sum_inv_of_isUnit hA, Matrix.inv_def A, Ring.inverse_eq_inv]
  simp_rw [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; rw [div_eq_inv_mul]

/-- `Matrix.magnitude` is continuous on the open set of invertible real `α × α` matrices. -/
theorem continuousOn_magnitude_isUnit : ContinuousOn (Matrix.magnitude : Matrix α α ℝ → ℝ)
    {A : Matrix α α ℝ | IsUnit A} :=
  ((continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      continuous_id.matrix_adjugate.matrix_elem i j).continuousOn.div
    continuous_id.matrix_det.continuousOn fun A hA ↦
      ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero).congr
    fun _ hA ↦ magnitude_eq_sum_adjugate_div_det hA

/-- For a positive definite real matrix `A`, `A.magnitude = ∑ i, ∑ j, A⁻¹ i j`. -/
theorem PosDef.magnitude_eq_sum_inv {A : Matrix α α ℝ} (hA : A.PosDef) :
    A.magnitude = ∑ i : α, ∑ j : α, A⁻¹ i j := magnitude_eq_sum_inv_of_isUnit hA.isUnit

end Decidable

/-- Every positive definite real matrix has magnitude (`Matrix.HasMagnitude`). -/
theorem PosDef.hasMagnitude {A : Matrix α α ℝ} (hA : A.PosDef) : A.HasMagnitude := by
  classical exact hasMagnitude_of_isUnit hA.isUnit

end InvertibleAndPosDef

section EmptyMatrix

/-- Every matrix indexed by an empty type is positive definite. -/
theorem posDef_of_isEmpty {α R : Type*} [IsEmpty α] [Ring R] [PartialOrder R] [StarRing R]
    (A : Matrix α α R) : A.PosDef := by
  refine ⟨?_, fun x hx ↦ absurd (Subsingleton.elim x 0) hx⟩; ext i _; exact isEmptyElim i

/-- Every square matrix indexed by an empty type has magnitude. -/
theorem hasMagnitude_of_isEmpty {α R : Type*} [Fintype α] [IsEmpty α] [Semiring R]
    (A : Matrix α α R) : A.HasMagnitude :=
  ⟨⟨0, by rw [isWeighting_iff, funext_iff]; exact isEmptyElim⟩,
    ⟨0, by rw [isCoweighting_iff, funext_iff]; exact isEmptyElim⟩⟩

/-- The magnitude of any empty real matrix is `0`. -/
@[simp] theorem magnitude_of_isEmpty {α : Type*} [Fintype α] [IsEmpty α] (A : Matrix α α ℝ) :
    A.magnitude = 0 := by
  rw [(show A.IsWeighting 0 by rw [isWeighting_iff, funext_iff]; exact isEmptyElim).magnitude_eq_sum
    (hasMagnitude_of_isEmpty A), Finset.sum_eq_zero]
  exact fun i _ ↦ isEmptyElim i

end EmptyMatrix

end Matrix

namespace Metric

/-! ### Metric space of nonempty finite subsets -/

/-- The type of nonempty finite subsets of a type `M`. -/
abbrev NonemptyFinset (M : Type*) : Type _ := { F : Finset M // F.Nonempty }

namespace NonemptyFinset

/-- Embed a nonempty finite subset as a `TopologicalSpace.NonemptyCompacts M`. -/
def toNonemptyCompacts {M : Type*} [TopologicalSpace M] (F : NonemptyFinset M) :
    TopologicalSpace.NonemptyCompacts M :=
  ⟨⟨(F.1 : Set M), F.1.finite_toSet.isCompact⟩, F.2⟩

@[simp, grind =] theorem toNonemptyCompacts_coe {M : Type*} [TopologicalSpace M]
    (F : NonemptyFinset M) : (F.toNonemptyCompacts : Set M) = F.1 := rfl

/-- `NonemptyFinset.toNonemptyCompacts` is injective. -/
theorem toNonemptyCompacts_injective {M : Type*} [TopologicalSpace M] :
    Function.Injective (toNonemptyCompacts (M := M)) := fun _ _ hFG ↦ Subtype.ext <|
  Finset.coe_injective (congrArg (fun K : TopologicalSpace.NonemptyCompacts M ↦ (K : Set M)) hFG)

end NonemptyFinset

/-- The Hausdorff metric on `Metric.NonemptyFinset M`, induced via `toNonemptyCompacts`. -/
noncomputable instance instMetricSpaceNonemptyFinset {M : Type*} [MetricSpace M] :
    MetricSpace (NonemptyFinset M) := MetricSpace.induced NonemptyFinset.toNonemptyCompacts
  NonemptyFinset.toNonemptyCompacts_injective inferInstance

/-- Distance in `Metric.NonemptyFinset M` equals the Hausdorff distance of the underlying sets. -/
theorem nonemptyFinset_dist_eq {M : Type*} [MetricSpace M] (F G : NonemptyFinset M) :
    dist F G = hausdorffDist (F.1 : Set M) G.1 := rfl

/-- The embedding `Metric.NonemptyFinset.toNonemptyCompacts` is an isometry. -/
theorem isometry_toNonemptyCompacts {M : Type*} [MetricSpace M] :
    Isometry (NonemptyFinset.toNonemptyCompacts (M := M)) := fun _ _ ↦ rfl

/-- Nonempty finite subsets are dense in `TopologicalSpace.NonemptyCompacts M`. -/
theorem denseRange_toNonemptyCompacts {M : Type*} [MetricSpace M] :
    DenseRange (NonemptyFinset.toNonemptyCompacts (M := M)) := by
  intro K; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨t, htK, ht_fin, ht_cov⟩ := K.isCompact.finite_cover_balls (by positivity : 0 < ε / 2)
  have ht_ne : t.Nonempty := by
    obtain ⟨x, hxK⟩ := K.nonempty; obtain ⟨y, hy⟩ := Set.mem_iUnion₂.mp (ht_cov hxK)
    exact ⟨y, hy.1⟩
  let F : NonemptyFinset M := ⟨ht_fin.toFinset, ht_fin.toFinset_nonempty.mpr ht_ne⟩
  refine ⟨F.toNonemptyCompacts, ⟨F, rfl⟩, ?_⟩
  rw [dist_comm, TopologicalSpace.NonemptyCompacts.dist_eq, NonemptyFinset.toNonemptyCompacts_coe]
  have hhd : hausdorffDist (F.1 : Set M) (K : Set M) ≤ ε / 2 := by
    refine hausdorffDist_le_of_mem_dist (by positivity) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [ht_fin.coe_toFinset] at hx; exact ⟨x, htK hx, by rw [dist_self]; positivity⟩
    · obtain ⟨y, hy_t, hyx⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
      rw [Metric.mem_ball] at hyx; exact ⟨y, ht_fin.coe_toFinset ▸ hy_t, hyx.le⟩
  linarith

/-! ### Metric magnitude of finite subsets -/

/-- Matrix weighting for `MagnitudeHomology.similarityMatrix X q` agrees with
`MagnitudeHomology.IsWeightingVector q`. -/
theorem isWeighting_similarityMatrix_iff {X : Type*} [PseudoMetricSpace X] [Fintype X]
    (q : ℝ) (w : X → ℝ) :
    (MagnitudeHomology.similarityMatrix X q).IsWeighting w ↔
      MagnitudeHomology.IsWeightingVector q w := by
  rw [Matrix.isWeighting_iff, MagnitudeHomology.isWeightingVector_iff]

private lemma two_div_one_add_exp_neg (u : ℝ) :
    2 / (1 + Real.exp (-u)) = 1 + Real.tanh (u / 2) := by
  rw [Real.tanh_eq]
  have h4 : 4 * (Real.exp (u / 2) * Real.exp (-u)) = 4 * Real.exp (-(u / 2)) := by
    rw [← Real.exp_add]; congr 2; ring
  field_simp [(by positivity : 0 < 1 + Real.exp (-u)).ne',
    (by positivity : 0 < Real.exp (u / 2) + Real.exp (-(u / 2))).ne']; linarith

private lemma sum_pair_sub {M : Type*} [DecidableEq M] {x y : M} (hxy : x ≠ y)
    (f : ↥({x, y} : Finset M) → ℝ) :
    ∑ b : ↥({x, y} : Finset M), f b = f ⟨x, by simp⟩ + f ⟨y, by simp⟩ := by
  have huniv : (Finset.univ : Finset ↥({x, y} : Finset M)) =
      {⟨x, by simp⟩, ⟨y, by simp⟩} := by
    ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (Finset.mem_insert.mp z.2).imp Subtype.ext
      (fun h ↦ Subtype.ext (Finset.mem_singleton.mp h))
  change ∑ b ∈ (Finset.univ : Finset ↥({x, y} : Finset M)), f b = _
  rw [huniv, Finset.sum_pair (fun h ↦ hxy (congrArg Subtype.val h))]

section MetricMagDefs

variable {M : Type*} [PseudoMetricSpace M]

/-- Predicate expressing that `F : Finset M` has magnitude at scale `t : ℝ` ($Z_{e^{-t}}$). -/
def HasMetricMagAt (F : Finset M) (t : ℝ) : Prop :=
  (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))).HasMagnitude

lemma hasMetricMagAt_def (F : Finset M) (t : ℝ) : HasMetricMagAt F t ↔
    (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))).HasMagnitude := Iff.rfl

/-- `HasMetricMagAt F t` holds iff there exists a weighting vector at scale `e^{-t}`. -/
theorem hasMetricMagAt_iff_exists_isWeightingVector (F : Finset M) (t : ℝ) :
    HasMetricMagAt F t ↔
      ∃ w : ↥F → ℝ, MagnitudeHomology.IsWeightingVector (Real.exp (-t)) w := by
  have hsymm := MagnitudeHomology.isSymm_similarityMatrix (↥F) (Real.exp (-t))
  rw [hasMetricMagAt_def, hsymm.hasMagnitude_iff_exists_isWeighting]
  simp only [isWeighting_similarityMatrix_iff]

/-- Magnitude of `F : Finset M` at scale `t : ℝ` (totalized to `0` if `¬ HasMetricMagAt F t`). -/
noncomputable def finiteMagAt (F : Finset M) (t : ℝ) : ℝ :=
  (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))).magnitude

lemma finiteMagAt_def (F : Finset M) (t : ℝ) :
    finiteMagAt F t = (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t))).magnitude := rfl

/-- Outside `HasMetricMagAt F t`, the totalized `Metric.finiteMagAt F t` returns `0`. -/
theorem finiteMagAt_of_not_hasMetricMagAt {F : Finset M} {t : ℝ} (hF : ¬ HasMetricMagAt F t) :
    finiteMagAt F t = 0 := Matrix.magnitude_of_not_hasMagnitude hF

/-- Any weighting vector `w` on `↥F` at scale `e^{-t}` computes `Metric.finiteMagAt F t`. -/
theorem finiteMagAt_eq_sum_of_isWeightingVector {F : Finset M} {t : ℝ} {w : ↥F → ℝ}
    (hw : MagnitudeHomology.IsWeightingVector (Real.exp (-t)) w) :
    finiteMagAt F t = ∑ x : ↥F, w x :=
  (MagnitudeHomology.isSymm_similarityMatrix (↥F) (Real.exp (-t))).magnitude_eq_sum
    ((isWeighting_similarityMatrix_iff (Real.exp (-t)) w).mpr hw)

/-- Predicate expressing that `F : Finset M` has magnitude at unit scale `t = 1`. -/
def HasMetricMag (F : Finset M) : Prop := HasMetricMagAt F 1

lemma hasMetricMag_def (F : Finset M) : HasMetricMag F ↔ HasMetricMagAt F 1 := Iff.rfl

@[simp] lemma hasMetricMag_iff_hasMetricMagAt_one (F : Finset M) :
    HasMetricMag F ↔ HasMetricMagAt F 1 := Iff.rfl

/-- Unit-scale magnitude `finiteMag F := finiteMagAt F 1` of `F : Finset M`. -/
noncomputable def finiteMag (F : Finset M) : ℝ := finiteMagAt F 1

lemma finiteMag_def (F : Finset M) : finiteMag F = finiteMagAt F 1 := rfl

@[simp] lemma finiteMag_eq_finiteMagAt_one (F : Finset M) : finiteMag F = finiteMagAt F 1 := rfl

/-- When `HasMetricMag F` fails, `Metric.finiteMag F` returns `0`. -/
theorem finiteMag_of_not_hasMetricMag {F : Finset M} (hF : ¬ HasMetricMag F) :
    finiteMag F = 0 := finiteMagAt_of_not_hasMetricMagAt hF

/-- Any weighting vector `w` on `↥F` at scale `e^{-1}` computes `Metric.finiteMag F`. -/
theorem finiteMag_eq_sum_of_isWeightingVector {F : Finset M} {w : ↥F → ℝ}
    (hw : MagnitudeHomology.IsWeightingVector (Real.exp (-1)) w) :
    finiteMag F = ∑ x : ↥F, w x := finiteMagAt_eq_sum_of_isWeightingVector hw

/-- Invertibility of `Z_{e^{-t}}` implies `HasMetricMagAt F t`. -/
theorem hasMetricMagAt_of_isUnit_similarityMatrix [DecidableEq M] {F : Finset M} {t : ℝ}
    (hu : IsUnit (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t)))) :
    HasMetricMagAt F t := Matrix.hasMagnitude_of_isUnit hu

/-- Bridge to `MagnitudeHomology.metricMagnitude` whenever `Z_{e^{-t}}` is invertible. -/
theorem finiteMagAt_eq_metricMagnitude_of_isUnit [DecidableEq M] {F : Finset M} {t : ℝ}
    (hu : IsUnit (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t)))) :
    finiteMagAt F t = MagnitudeHomology.metricMagnitude (↥F) (Real.exp (-t)) := by
  have hw := MagnitudeHomology.isWeightingVector_inv_mulVec_one hu
  rw [finiteMagAt_eq_sum_of_isWeightingVector hw,
    MagnitudeHomology.metricMagnitude_eq_sum_of_isWeightingVector hu hw]

/-- Unit-scale bridge to `MagnitudeHomology.metricMagnitude`. -/
theorem finiteMag_eq_metricMagnitude_of_isUnit [DecidableEq M] {F : Finset M}
    (hu : IsUnit (MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-1)))) :
    finiteMag F = MagnitudeHomology.metricMagnitude (↥F) (Real.exp (-1)) :=
  finiteMagAt_eq_metricMagnitude_of_isUnit hu

/-! ### Empty, singleton, and pair magnitude formulas -/
@[simp] theorem hasMetricMagAt_empty (t : ℝ) : HasMetricMagAt (∅ : Finset M) t :=
  Matrix.hasMagnitude_of_isEmpty _

@[simp] theorem finiteMagAt_empty (t : ℝ) : finiteMagAt (∅ : Finset M) t = 0 :=
  Matrix.magnitude_of_isEmpty _

/-- The empty finite subset has unit-scale metric magnitude. -/
theorem hasMetricMag_empty : HasMetricMag (∅ : Finset M) := hasMetricMagAt_empty 1

/-- The unit-scale metric magnitude of the empty finite subset is `0`. -/
theorem finiteMag_empty : finiteMag (∅ : Finset M) = 0 := finiteMagAt_empty 1

private lemma singleton_isWeightingVector (x : M) (t : ℝ) :
    MagnitudeHomology.IsWeightingVector (X := ↥({x} : Finset M))
      (Real.exp (-t)) (fun _ ↦ 1) := by
  rw [MagnitudeHomology.isWeightingVector_iff_sum]; intro a
  have hsub : ∀ b : ↥({x} : Finset M), b = a := fun b ↦
    Subtype.ext ((Finset.mem_singleton.mp b.2).trans (Finset.mem_singleton.mp a.2).symm)
  rw [Fintype.sum_eq_single a (fun b hb ↦ absurd (hsub b) hb)]; simp

@[simp] theorem hasMetricMagAt_singleton (x : M) (t : ℝ) : HasMetricMagAt ({x} : Finset M) t :=
  (hasMetricMagAt_iff_exists_isWeightingVector _ _).mpr ⟨_, singleton_isWeightingVector x t⟩

@[simp] theorem finiteMagAt_singleton (x : M) (t : ℝ) : finiteMagAt ({x} : Finset M) t = 1 := by
  rw [finiteMagAt_eq_sum_of_isWeightingVector (singleton_isWeightingVector x t)]; simp

/-- Any singleton finite subset has unit-scale metric magnitude. -/
theorem hasMetricMag_singleton (x : M) : HasMetricMag ({x} : Finset M) :=
  hasMetricMagAt_singleton x 1

/-- The unit-scale metric magnitude of any singleton finite subset is `1`. -/
theorem finiteMag_singleton (x : M) : finiteMag ({x} : Finset M) = 1 :=
  finiteMagAt_singleton x 1

section Pair

variable [DecidableEq M]

private lemma isWeightingVector_pair {x y : M} (hxy : x ≠ y) (t : ℝ) :
    MagnitudeHomology.IsWeightingVector (X := ↥({x, y} : Finset M)) (Real.exp (-t))
      (fun _ ↦ (1 + Real.exp (-t) ^ dist x y)⁻¹) := by
  have hden : 1 + Real.exp (-t) ^ dist x y ≠ 0 := by positivity
  rw [MagnitudeHomology.isWeightingVector_iff_sum]; intro a; rw [sum_pair_sub hxy]
  rcases Finset.mem_insert.mp a.2 with hax | hay
  · obtain rfl : a = ⟨x, by simp⟩ := Subtype.ext hax
    change Real.exp (-t) ^ dist x x * _ + Real.exp (-t) ^ dist x y * _ = 1
    rw [dist_self, Real.rpow_zero]; field_simp [hden]
  · obtain rfl : a = ⟨y, by simp⟩ := Subtype.ext (Finset.mem_singleton.mp hay)
    change Real.exp (-t) ^ dist y x * _ + Real.exp (-t) ^ dist y y * _ = 1
    rw [dist_comm y x, dist_self, Real.rpow_zero]; field_simp [hden]; ring

/-- Every two-point subspace `{x, y}` (`x ≠ y`) has magnitude at every scale `t`. -/
theorem hasMetricMagAt_pair {x y : M} (hxy : x ≠ y) (t : ℝ) :
    HasMetricMagAt ({x, y} : Finset M) t :=
  (hasMetricMagAt_iff_exists_isWeightingVector _ _).mpr ⟨_, isWeightingVector_pair hxy t⟩

/-- Exponential rational formula for the scale-`t` magnitude of `{x, y}` (`x ≠ y`). -/
theorem finiteMagAt_pair_eq_div {x y : M} (hxy : x ≠ y) (t : ℝ) :
    finiteMagAt ({x, y} : Finset M) t = 2 / (1 + Real.exp (-(t * dist x y))) := by
  rw [finiteMagAt_eq_sum_of_isWeightingVector (isWeightingVector_pair hxy t),
    sum_pair_sub hxy, ← Real.exp_mul, show -t * dist x y = -(t * dist x y) by ring]; ring

/-- Hyperbolic-tangent formula for the scale-`t` magnitude of `{x, y}` (`x ≠ y`). -/
theorem finiteMagAt_pair {x y : M} (hxy : x ≠ y) (t : ℝ) :
    finiteMagAt ({x, y} : Finset M) t = 1 + Real.tanh (t * dist x y / 2) := by
  rw [finiteMagAt_pair_eq_div hxy t, two_div_one_add_exp_neg (t * dist x y)]

/-- Every two-point subspace `{x, y}` (`x ≠ y`) has unit-scale magnitude. -/
theorem hasMetricMag_pair {x y : M} (hxy : x ≠ y) : HasMetricMag ({x, y} : Finset M) :=
  hasMetricMagAt_pair hxy 1

/-- Rational formula for the unit-scale magnitude of `{x, y}` (`x ≠ y`). -/
theorem finiteMag_pair_eq_div {x y : M} (hxy : x ≠ y) :
    finiteMag ({x, y} : Finset M) = 2 / (1 + Real.exp (-dist x y)) := by
  simpa [finiteMag_eq_finiteMagAt_one] using finiteMagAt_pair_eq_div hxy 1

/-- Hyperbolic-tangent formula for the unit-scale magnitude of `{x, y}` (`x ≠ y`). -/
theorem finiteMag_pair {x y : M} (hxy : x ≠ y) :
    finiteMag ({x, y} : Finset M) = 1 + Real.tanh (dist x y / 2) := by
  simpa [finiteMag_eq_finiteMagAt_one] using finiteMagAt_pair hxy 1

end Pair

end MetricMagDefs

private noncomputable def mapSubtypeEquiv {M N : Type*} (f : M ↪ N) (F : Finset M) :
    ↥F ≃ ↥(F.map f) where
  toFun x := ⟨f x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨(Finset.mem_map.mp y.2).choose, (Finset.mem_map.mp y.2).choose_spec.1⟩
  left_inv x := Subtype.ext <| f.injective <|
    (Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)).choose_spec.2
  right_inv y := Subtype.ext (Finset.mem_map.mp y.2).choose_spec.2

section IsometryInvariance

private lemma similarityMatrix_map_submatrix {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) (hf_inj : Function.Injective f)
    (F : Finset M) (q : ℝ) :
    (MagnitudeHomology.similarityMatrix (↥(F.map ⟨f, hf_inj⟩)) q).submatrix
      (mapSubtypeEquiv ⟨f, hf_inj⟩ F) (mapSubtypeEquiv ⟨f, hf_inj⟩ F) =
      MagnitudeHomology.similarityMatrix (↥F) q := by
  ext x y; simp only [Matrix.submatrix_apply, MagnitudeHomology.similarityMatrix_apply]
  exact congrArg (q ^ ·) (hf.dist_eq x.1 y.1)

/-- Isometric embeddings preserve `Metric.HasMetricMagAt`. -/
theorem _root_.Isometry.hasMetricMagAt_map {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) (hf_inj : Function.Injective f)
    (F : Finset M) (t : ℝ) : HasMetricMagAt (F.map ⟨f, hf_inj⟩) t ↔ HasMetricMagAt F t := by
  rw [hasMetricMagAt_def, hasMetricMagAt_def, ← similarityMatrix_map_submatrix hf hf_inj F]
  exact (Matrix.hasMagnitude_submatrix_equiv (mapSubtypeEquiv ⟨f, hf_inj⟩ F) _).symm

/-- Isometric embeddings preserve `Metric.finiteMagAt`. -/
theorem _root_.Isometry.finiteMagAt_map {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) (hf_inj : Function.Injective f)
    (F : Finset M) (t : ℝ) : finiteMagAt (F.map ⟨f, hf_inj⟩) t = finiteMagAt F t := by
  rw [finiteMagAt_def, finiteMagAt_def, ← similarityMatrix_map_submatrix hf hf_inj F]
  exact (Matrix.magnitude_submatrix_equiv (mapSubtypeEquiv ⟨f, hf_inj⟩ F) _).symm

/-- Isometric embeddings preserve `Metric.HasMetricMag`. -/
theorem _root_.Isometry.hasMetricMag_map {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) (hf_inj : Function.Injective f)
    (F : Finset M) : HasMetricMag (F.map ⟨f, hf_inj⟩) ↔ HasMetricMag F :=
  hf.hasMetricMagAt_map hf_inj F 1

/-- Isometric embeddings preserve `Metric.finiteMag`. -/
theorem _root_.Isometry.finiteMag_map {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) (hf_inj : Function.Injective f)
    (F : Finset M) : finiteMag (F.map ⟨f, hf_inj⟩) = finiteMag F :=
  hf.finiteMagAt_map hf_inj F 1

end IsometryInvariance

/-! ### Pointed scaled product metric on `X × {t : ℝ // 0 < t}` -/

section ScaledProd

/-- A point in `X × {t : ℝ // 0 < t}` equipped with the pointed scaled metric relative to
`a : X`. -/
@[ext]
structure ScaledProd (X : Type*) (a : X) where
  /-- Spatial point in `X`. -/
  pt : X
  /-- Positive scale coordinate in `(0, ∞)`. -/
  scale : {t : ℝ // 0 < t}

/-- Distance function on `Metric.ScaledProd X a`. -/
noncomputable def scaledProdDist {X : Type*} [MetricSpace X] (a : X)
    (p q : ScaledProd X a) : ℝ := by
  classical exact if p.scale = q.scale then p.scale.1 * dist p.pt q.pt
    else p.scale.1 * dist p.pt a + q.scale.1 * dist q.pt a + |p.scale.1 - q.scale.1|

private lemma scaledProdDist_self {X : Type*} [MetricSpace X] (a : X) (p : ScaledProd X a) :
    scaledProdDist a p p = 0 := by classical simp [scaledProdDist]

private lemma scaledProdDist_comm {X : Type*} [MetricSpace X] (a : X) (p q : ScaledProd X a) :
    scaledProdDist a p q = scaledProdDist a q p := by
  classical by_cases hpq : p.scale = q.scale
  · simp [scaledProdDist, hpq, dist_comm]
  · simp only [scaledProdDist, hpq, ↓reduceIte, Ne.symm hpq, abs_sub_comm]; ring

private lemma scaledProdDist_eq_zero {X : Type*} [MetricSpace X] (a : X)
    (p q : ScaledProd X a) (h : scaledProdDist a p q = 0) : p = q := by
  classical rcases p with ⟨px, pt⟩; rcases q with ⟨qx, qt⟩
  by_cases hpq : pt = qt
  · subst hpq; simp only [scaledProdDist, ↓reduceIte, mul_eq_zero] at h
    exact h.elim (fun h0 ↦ absurd h0 pt.2.ne')
      (fun hd ↦ ScaledProd.ext (dist_eq_zero.mp hd) rfl)
  · simp only [scaledProdDist, hpq, ↓reduceIte] at h
    have habs : 0 < |pt.1 - qt.1| := abs_pos.mpr (sub_ne_zero.mpr (mt Subtype.ext hpq))
    linarith [mul_nonneg pt.2.le (dist_nonneg (x := px) (y := a)),
      mul_nonneg qt.2.le (dist_nonneg (x := qx) (y := a))]

private lemma scaledProdDist_triangle {X : Type*} [MetricSpace X] (a : X)
    (p q r : ScaledProd X a) :
    scaledProdDist a p r ≤ scaledProdDist a p q + scaledProdDist a q r := by
  classical rcases p with ⟨px, pt⟩; rcases q with ⟨qx, qt⟩; rcases r with ⟨rx, rt⟩
  by_cases hpq : pt = qt <;> by_cases hqr : qt = rt
  · subst hpq hqr; simp only [scaledProdDist, ↓reduceIte, ← mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle px qx rx) pt.2.le
  · subst hpq; simp only [scaledProdDist, hqr, ↓reduceIte]
    linarith [mul_le_mul_of_nonneg_left (dist_triangle px qx a) pt.2.le]
  · subst hqr; simp only [scaledProdDist, hpq, ↓reduceIte]
    have htri := mul_le_mul_of_nonneg_left (dist_triangle rx qx a) qt.2.le
    rw [dist_comm rx qx] at htri; linarith
  · by_cases hpr : pt = rt
    · subst hpr; simp only [scaledProdDist, hpq, Ne.symm hpq, ↓reduceIte]
      have htri := mul_le_mul_of_nonneg_left (dist_triangle px a rx) pt.2.le
      rw [dist_comm a rx] at htri
      linarith [mul_nonneg qt.2.le (dist_nonneg (x := qx) (y := a)),
        abs_nonneg (pt.1 - qt.1), abs_nonneg (qt.1 - pt.1)]
    · simp only [scaledProdDist, hpq, hqr, hpr, ↓reduceIte]
      linarith [mul_nonneg qt.2.le (dist_nonneg (x := qx) (y := a)), abs_sub_le pt.1 qt.1 rt.1]

/-- Pointed scaled metric on `ScaledProd X a`, whose slice at scale `t` is isometric to `t X`. -/
noncomputable instance instMetricSpaceScaledProd {X : Type*} [MetricSpace X] (a : X) :
    MetricSpace (ScaledProd X a) where
  dist := scaledProdDist a
  dist_self := by exact scaledProdDist_self a
  dist_comm := by exact scaledProdDist_comm a
  dist_triangle := by exact scaledProdDist_triangle a
  eq_of_dist_eq_zero := by exact scaledProdDist_eq_zero a _ _

@[simp] theorem scaledProd_dist_eq_same {X : Type*} [MetricSpace X] (a : X) (x y : X)
    (t : {t : ℝ // 0 < t}) : dist (⟨x, t⟩ : ScaledProd X a) ⟨y, t⟩ = t.1 * dist x y := by
  classical change scaledProdDist a ⟨x, t⟩ ⟨y, t⟩ = _; simp [scaledProdDist]

/-- Distance formula between distinct scale slices of `Metric.ScaledProd X a`. -/
theorem scaledProd_dist_eq_ne {X : Type*} [MetricSpace X] (a : X) (x y : X)
    {t u : {t : ℝ // 0 < t}} (htu : t ≠ u) : dist (⟨x, t⟩ : ScaledProd X a) ⟨y, u⟩ =
      t.1 * dist x a + u.1 * dist y a + |t.1 - u.1| := by
  classical change scaledProdDist a ⟨x, t⟩ ⟨y, u⟩ = _; simp [scaledProdDist, htu]

/-- The embedding `x ↦ (x, t)` of `X` into the `t`-slice of `Metric.ScaledProd X a`. -/
def ScaledProd.sliceEmb {X : Type*} (a : X) (t : {t : ℝ // 0 < t}) : X ↪ ScaledProd X a where
  toFun x := ⟨x, t⟩
  inj' _ _ h := congrArg ScaledProd.pt h

@[simp] lemma ScaledProd.sliceEmb_apply {X : Type*} (a : X) (t : {t : ℝ // 0 < t}) (x : X) :
    ScaledProd.sliceEmb a t x = ⟨x, t⟩ := rfl

private lemma similarityMatrix_scaledProd_slice {X : Type*} [MetricSpace X] (a : X)
    (t : {t : ℝ // 0 < t}) (F : Finset X) :
    (MagnitudeHomology.similarityMatrix (↥(F.map (ScaledProd.sliceEmb a t)))
        (Real.exp (-1))).submatrix (mapSubtypeEquiv (ScaledProd.sliceEmb a t) F)
        (mapSubtypeEquiv (ScaledProd.sliceEmb a t) F) =
      MagnitudeHomology.similarityMatrix (↥F) (Real.exp (-t.1)) := by
  ext x y; simp only [Matrix.submatrix_apply, MagnitudeHomology.similarityMatrix_apply]
  change (Real.exp (-1)) ^ dist (⟨x.1, t⟩ : ScaledProd X a) ⟨y.1, t⟩ =
    (Real.exp (-t.1)) ^ dist x.1 y.1
  rw [scaledProd_dist_eq_same, ← Real.exp_mul, ← Real.exp_mul]; congr 1; ring

/-- The `t`-slice `F × {t}` inside `Metric.ScaledProd X a` has unit-scale magnitude iff `F` has
magnitude at scale `t`. -/
theorem hasMetricMag_scaledProd_slice {X : Type*} [MetricSpace X] (a : X)
    (t : {t : ℝ // 0 < t}) (F : Finset X) :
    HasMetricMag (F.map (ScaledProd.sliceEmb a t)) ↔ HasMetricMagAt F t.1 := by
  rw [hasMetricMag_def, hasMetricMagAt_def, hasMetricMagAt_def,
    ← similarityMatrix_scaledProd_slice a t F]
  exact (Matrix.hasMagnitude_submatrix_equiv (mapSubtypeEquiv (ScaledProd.sliceEmb a t) F) _).symm

/-- `mag(M × {t}) = mag(t M)`: the unit-scale magnitude of `F × {t}` inside
`Metric.ScaledProd X a` equals `Metric.finiteMagAt F t`. -/
theorem finiteMag_scaledProd_slice {X : Type*} [MetricSpace X] (a : X)
    (t : {t : ℝ // 0 < t}) (F : Finset X) :
    finiteMag (F.map (ScaledProd.sliceEmb a t)) = finiteMagAt F t.1 := by
  rw [finiteMag_def, finiteMagAt_def, finiteMagAt_def,
    ← similarityMatrix_scaledProd_slice a t F]
  exact (Matrix.magnitude_submatrix_equiv (mapSubtypeEquiv (ScaledProd.sliceEmb a t) F) _).symm

end ScaledProd

/-! ### Explicit magnitude of finite subsets of `ℝ` -/

section RealFinset

private noncomputable def gapL (n : ℕ) (a : Fin n → ℝ) (t : ℝ) (j : Fin n) : ℝ :=
  if hj : 0 < j.1 then (1 + Real.exp (-t * (a j - a ⟨j.1 - 1, by omega⟩)))⁻¹ else 1

private noncomputable def gapR (n : ℕ) (a : Fin n → ℝ) (t : ℝ) (j : Fin n) : ℝ :=
  if hj : j.1 + 1 < n then (1 + Real.exp (-t * (a ⟨j.1 + 1, hj⟩ - a j)))⁻¹ else 1

private noncomputable def lineWt (n : ℕ) (a : Fin n → ℝ) (t : ℝ) (j : Fin n) : ℝ :=
  gapL n a t j + gapR n a t j - 1

private lemma gapL_zero {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (hn : 0 < n) :
    gapL n a t ⟨0, hn⟩ = 1 := by simp [gapL]

private lemma gapR_last {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (hn : 0 < n) :
    gapR n a t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = 1 := by
  simp [gapR, show ¬ (n - 1 + 1 < n) by omega]

private lemma gapL_succ_eq_gapR {n : ℕ} (a : Fin n → ℝ) (t : ℝ) {k : ℕ} (hk : k + 1 < n) :
    gapL n a t ⟨k + 1, hk⟩ = gapR n a t ⟨k, by omega⟩ := by
  simp [gapL, gapR, hk]

private lemma lineWt_left_step {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (i : Fin n)
    {k : ℕ} (hk : k + 1 < n) :
    Real.exp (-t * (a i - a ⟨k, by omega⟩)) * gapR n a t ⟨k, by omega⟩ +
      Real.exp (-t * (a i - a ⟨k + 1, hk⟩)) * (gapL n a t ⟨k + 1, hk⟩ - 1) = 0 := by
  rw [gapL_succ_eq_gapR a t hk]; simp only [gapR, hk, ↓reduceDIte]
  have hpos : 0 < 1 + Real.exp (-t * (a ⟨k + 1, hk⟩ - a ⟨k, by omega⟩)) := by positivity
  have hexp : Real.exp (-t * (a i - a ⟨k, by omega⟩)) =
      Real.exp (-t * (a i - a ⟨k + 1, hk⟩)) *
        Real.exp (-t * (a ⟨k + 1, hk⟩ - a ⟨k, by omega⟩)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; field_simp [hpos.ne']; ring

private lemma lineWt_left_filter {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    ∀ k : ℕ, (hk : k ≤ i.1) → ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < k),
        Real.exp (-t * (a i - a j)) * lineWt n a t j = if hk0 : 0 < k then
      Real.exp (-t * (a i - a ⟨k - 1, by omega⟩)) * gapR n a t ⟨k - 1, by omega⟩
      else 0 := by
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < n := by have := i.isLt; omega
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.1 < k + 1) =
        insert ⟨k, hk_lt⟩ (Finset.univ.filter (fun j : Fin n ↦ j.1 < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), ih (Nat.le_of_succ_le hk)]
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    by_cases hk0 : k = 0
    · subst hk0; simp [lineWt, gapL_zero a t (Nat.zero_lt_of_lt hk_lt)]
    · have hstep := lineWt_left_step a t i (k := k - 1) (by omega)
      rw [show (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, hk_lt⟩ from Fin.ext (by dsimp; omega)]
        at hstep
      simp only [Nat.pos_of_ne_zero hk0, ↓reduceDIte, lineWt]; linarith

private lemma lineWt_left_eq {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
      Real.exp (-t * (a i - a j)) * lineWt n a t j = 1 - gapL n a t i := by
  change ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), _ = _
  rw [lineWt_left_filter a t i i.1 le_rfl]
  by_cases hi0 : i.1 = 0
  · rw [show i = ⟨0, i.pos⟩ from Fin.ext hi0, gapL_zero]; simp
  · have hkm : i.1 - 1 + 1 < n := by have := i.isLt; omega
    have hi_eq : (⟨i.1 - 1 + 1, hkm⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    have hleft := (gapL_succ_eq_gapR a t hkm).symm; rw [hi_eq] at hleft
    simp only [Nat.pos_of_ne_zero hi0, ↓reduceDIte, ← hleft, gapR, hkm, hi_eq]
    have hpos : 0 < 1 + Real.exp (-t * (a i - a ⟨i.1 - 1, by omega⟩)) := by positivity
    field_simp [hpos.ne']; ring

private def finRev {n : ℕ} (j : Fin n) : Fin n := ⟨n - 1 - j.1, by have := j.isLt; omega⟩

private lemma finRev_finRev {n : ℕ} (j : Fin n) : finRev (finRev j) = j :=
  Fin.ext (by dsimp [finRev]; have := j.isLt; omega)

private lemma gapL_rev {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (j : Fin n) :
    gapL n (fun k ↦ -a (finRev k)) t (finRev j) = gapR n a t j := by
  have hj_lt := j.isLt; by_cases hj : j.1 + 1 < n
  · simp only [gapL, finRev, show 0 < n - 1 - j.1 by omega, ↓reduceDIte, gapR, hj]
    rw [show (⟨n - 1 - (n - 1 - j.1 - 1), by omega⟩ : Fin n) = ⟨j.1 + 1, hj⟩ from
      Fin.ext (by dsimp; omega), show (⟨n - 1 - (n - 1 - j.1), by omega⟩ : Fin n) = j from
      Fin.ext (by dsimp; omega)]
    congr 3; ring
  · simp [gapL, gapR, finRev, hj, show ¬ (0 < n - 1 - j.1) by omega]

private lemma gapR_rev {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (j : Fin n) :
    gapR n (fun k ↦ -a (finRev k)) t (finRev j) = gapL n a t j := by
  have hj_lt := j.isLt; by_cases hj : 0 < j.1
  · simp only [gapR, finRev, show (n - 1 - j.1) + 1 < n by omega, ↓reduceDIte, gapL, hj]
    rw [show (⟨n - 1 - (n - 1 - j.1 + 1), by omega⟩ : Fin n) = ⟨j.1 - 1, by omega⟩ from
      Fin.ext (by dsimp; omega), show (⟨n - 1 - (n - 1 - j.1), by omega⟩ : Fin n) = j from
      Fin.ext (by dsimp; omega)]
    congr 3; ring
  · simp [gapR, gapL, finRev, hj, show ¬ ((n - 1 - j.1) + 1 < n) by omega]

private lemma lineWt_right_eq {n : ℕ} (a : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      Real.exp (-t * (a j - a i)) * lineWt n a t j = 1 - gapR n a t i := by
  let b : Fin n → ℝ := fun k ↦ -a (finRev k)
  have hleft := lineWt_left_eq b t (finRev i); rw [gapL_rev] at hleft; rw [← hleft]
  refine Finset.sum_bij (fun j _ ↦ finRev j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by
      have hij : i.1 < j.1 := (Finset.mem_filter.mp hj).2; have := j.isLt; omega)⟩)
    (fun j₁ _ j₂ _ h ↦ by simpa [finRev_finRev] using congrArg finRev h)
    (fun k hk ↦ ⟨finRev k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by
      have hki : k.1 < (finRev i).1 := (Finset.mem_filter.mp hk).2
      have := i.isLt; dsimp [finRev] at hki ⊢; omega)⟩, finRev_finRev k⟩)
    (fun j _ ↦ by simp only [lineWt, b, gapL_rev, gapR_rev, finRev_finRev]; congr 2 <;> ring)

private lemma lineWt_isWeighting {n : ℕ} (a : Fin n → ℝ) (ha : StrictMono a) (t : ℝ)
    (i : Fin n) : ∑ j : Fin n, Real.exp (-t) ^ |a i - a j| * lineWt n a t j = 1 := by
  have hfL : (Finset.univ.erase i).filter (fun j : Fin n ↦ j < i) =
      Finset.univ.filter (fun j : Fin n ↦ j < i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
      true_and, and_iff_right_iff_imp]; exact fun h ↦ ne_of_lt h
  have hfR : (Finset.univ.erase i).filter (fun j : Fin n ↦ ¬ j < i) =
      Finset.univ.filter (fun j : Fin n ↦ i < j) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, not_lt]
    exact ⟨fun h ↦ ⟨trivial, lt_of_le_of_ne h.2 h.1.1.symm⟩,
      fun h ↦ ⟨⟨ne_of_gt h.2, trivial⟩, le_of_lt h.2⟩⟩
  have hL : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
      Real.exp (-t) ^ |a i - a j| * lineWt n a t j = 1 - gapL n a t i := by
    rw [← lineWt_left_eq a t i]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [abs_of_pos (sub_pos.mpr (ha (Finset.mem_filter.mp hj).2)), ← Real.exp_mul]
  have hR : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      Real.exp (-t) ^ |a i - a j| * lineWt n a t j = 1 - gapR n a t i := by
    rw [← lineWt_right_eq a t i]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [abs_of_neg (sub_neg.mpr (ha (Finset.mem_filter.mp hj).2)), neg_sub, ← Real.exp_mul]
  change ∑ j ∈ Finset.univ, _ = 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j ↦ j < i),
    hfL, hfR, hL, hR, sub_self, abs_zero, Real.rpow_zero, one_mul, lineWt]; ring

private lemma sum_lineWt {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (t : ℝ) :
    ∑ j : Fin n, lineWt n a t j = 1 + ∑ i : Fin (n - 1),
      Real.tanh (t * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) / 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let d : Fin m → ℝ := fun i ↦ a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩
  let u : Fin m → ℝ := fun i ↦ (1 + Real.exp (-t * d i))⁻¹
  have hsumL : ∑ j : Fin m.succ, gapL m.succ a t j = 1 + ∑ i : Fin m, u i := by
    rw [Fin.sum_univ_succ]; refine congrArg₂ (· + ·) (gapL_zero a t (Nat.succ_pos m))
      (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [gapL, Fin.val_succ, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]; rfl
  have hsumR : ∑ j : Fin m.succ, gapR m.succ a t j = 1 + ∑ i : Fin m, u i := by
    rw [Fin.sum_univ_castSucc, add_comm]; refine congrArg₂ (· + ·)
      (gapR_last a t (Nat.succ_pos m)) (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [gapR, Fin.val_castSucc, Nat.succ_lt_succ_iff, i.isLt, ↓reduceDIte]; rfl
  calc ∑ j : Fin m.succ, lineWt m.succ a t j
      = ∑ j : Fin m.succ, gapL m.succ a t j + ∑ j : Fin m.succ, gapR m.succ a t j -
          ∑ _ : Fin m.succ, (1 : ℝ) := by
        simp only [lineWt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = 1 + ∑ i : Fin m, (u i + u i - 1) := by
        rw [hsumL, hsumR, (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring :
          ∑ _ : Fin m.succ, (1 : ℝ) = 1 + ∑ _ : Fin m, (1 : ℝ))]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    _ = 1 + ∑ i : Fin m, Real.tanh (t * d i / 2) := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h2 : u i + u i = 2 / (1 + Real.exp (-(t * d i))) := by
          simp only [u]; rw [neg_mul_eq_neg_mul]; ring
        linarith [h2, two_div_one_add_exp_neg (t * d i)]

private noncomputable def finImageEquiv {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a) :
    ↥(Finset.image a Finset.univ) ≃ Fin n where
  toFun y := (Finset.mem_image.mp y.2).choose
  invFun i := ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
  left_inv y := Subtype.ext (Finset.mem_image.mp y.2).choose_spec.2
  right_inv i := ha.injective
    (Finset.mem_image.mp (Finset.mem_image_of_mem a (Finset.mem_univ i))).choose_spec.2

private lemma lineWt_isWeightingVector_image {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a)
    (t : ℝ) : MagnitudeHomology.IsWeightingVector (X := ↥(Finset.image a Finset.univ))
      (Real.exp (-t)) (fun x ↦ lineWt n a t (finImageEquiv ha x)) := by
  let e := finImageEquiv ha; rw [MagnitudeHomology.isWeightingVector_iff_sum]; intro x
  rw [← lineWt_isWeighting a ha t (e x), ← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdist : dist x (e.symm j) = |a (e x) - a j| := by
    change dist x.1 (e.symm j).1 = _
    rw [((Finset.mem_image.mp x.2).choose_spec.2).symm, Real.dist_eq]; rfl
  rw [e.apply_symm_apply j, hdist]

/-- Any finite strictly increasing subset of `ℝ` has magnitude at every scale `t : ℝ`. -/
theorem hasMetricMagAt_image_strictMono_real {n : ℕ} {a : Fin n → ℝ}
    (ha : StrictMono a) (t : ℝ) : HasMetricMagAt (Finset.image a Finset.univ) t :=
  (hasMetricMagAt_iff_exists_isWeightingVector _ _).mpr ⟨_, lineWt_isWeightingVector_image ha t⟩

/-- Explicit $\tanh$ formula for the scale-`t` magnitude of a strictly increasing subset of
`ℝ`. -/
theorem finiteMagAt_image_strictMono_real {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : StrictMono a) (t : ℝ) : finiteMagAt (Finset.image a Finset.univ) t = 1 +
      ∑ i : Fin (n - 1),
        Real.tanh (t * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) / 2) := by
  rw [finiteMagAt_eq_sum_of_isWeightingVector (lineWt_isWeightingVector_image ha t),
    Equiv.sum_comp (finImageEquiv ha)]
  exact sum_lineWt hn a t

/-- Any finite strictly increasing subset of `ℝ` has unit-scale magnitude. -/
theorem hasMetricMag_image_strictMono_real {n : ℕ} {a : Fin n → ℝ} (ha : StrictMono a) :
    HasMetricMag (Finset.image a Finset.univ) := hasMetricMagAt_image_strictMono_real ha 1

/-- Unit-scale magnitude of any nonempty finite strictly increasing subset of `ℝ`. -/
theorem finiteMag_image_strictMono_real {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : StrictMono a) : finiteMag (Finset.image a Finset.univ) = 1 +
      ∑ i : Fin (n - 1), Real.tanh ((a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) / 2) := by
  simpa [finiteMag_eq_finiteMagAt_one] using finiteMagAt_image_strictMono_real hn ha 1

private lemma continuous_real_tanh : Continuous Real.tanh := by
  rw [funext Real.tanh_eq]
  exact (Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)).div
    (Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)) fun x ↦ by positivity

/-- One-point property for every nonempty finite subset of `ℝ`: `finiteMagAt F t → 1` as
`t → 0+`. -/
theorem tendsto_finiteMagAt_image_strictMono_real_nhdsGT_zero {n : ℕ} (hn : 0 < n)
    {a : Fin n → ℝ} (ha : StrictMono a) :
    Filter.Tendsto (fun t ↦ finiteMagAt (Finset.image a Finset.univ) t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let g : ℝ → ℝ := fun t ↦
    1 + ∑ i : Fin (n - 1), Real.tanh (t * (a ⟨i.1 + 1, by omega⟩ - a ⟨i.1, by omega⟩) / 2)
  have hg_cont : Continuous g := continuous_const.add <| continuous_finsetSum Finset.univ
    fun _ _ ↦ continuous_real_tanh.comp ((continuous_id.mul continuous_const).div_const 2)
  refine ((show g 0 = 1 by simp [g, Real.tanh_eq]) ▸
    hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  exact (finiteMagAt_image_strictMono_real hn ha t).symm

end RealFinset

/-! ### Concrete positive and negative witnesses -/

section Witnesses

private lemma image_finThree_eq_zero_one_two :
    Finset.image (fun i : Fin 3 ↦ (i : ℝ)) Finset.univ = ({0, 1, 2} : Finset ℝ) := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ by fin_cases i <;> norm_num, fun h ↦ by
    rcases h with rfl | rfl | rfl <;> [exact ⟨0, by norm_num⟩; exact ⟨1, by norm_num⟩;
      exact ⟨2, by norm_num⟩]⟩

/-- Positive non-vacuity witness: `{0, 1, 2} ⊆ ℝ` has unit-scale magnitude. -/
theorem hasMetricMag_zero_one_two : HasMetricMag ({0, 1, 2} : Finset ℝ) := by
  rw [← image_finThree_eq_zero_one_two]
  exact hasMetricMag_image_strictMono_real (fun _ _ hij ↦ Nat.cast_lt.mpr hij)

/-- Positive evaluation witness: `finiteMag {0, 1, 2} = 1 + 2 * Real.tanh (1 / 2)`. -/
theorem finiteMag_zero_one_two :
    finiteMag ({0, 1, 2} : Finset ℝ) = 1 + 2 * Real.tanh (1 / 2) := by
  rw [← image_finThree_eq_zero_one_two,
    finiteMag_image_strictMono_real (by decide) (fun _ _ hij ↦ Nat.cast_lt.mpr hij),
    Fin.sum_univ_two]
  norm_num; ring

end Witnesses

end Metric

namespace Matrix

/-- Asymmetric $2 \times 2$ witness matrix $\begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$ having
a weighting `(1, 0)` but no coweighting. -/
def notCoweightableTwoByTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- The vector `(1, 0)` is a weighting of `Matrix.notCoweightableTwoByTwo`. -/
theorem isWeighting_notCoweightableTwoByTwo :
    notCoweightableTwoByTwo.IsWeighting (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
  rw [isWeighting_iff_sum]; intro i; rw [Fin.sum_univ_two]; simp [notCoweightableTwoByTwo]

/-- `Matrix.notCoweightableTwoByTwo` admits no coweighting. -/
theorem not_exists_isCoweighting_notCoweightableTwoByTwo :
    ¬ ∃ v : Fin 2 → ℝ, notCoweightableTwoByTwo.IsCoweighting v := by
  rintro ⟨v, hv⟩; rw [isCoweighting_iff_sum] at hv
  have h1 := hv 1; rw [Fin.sum_univ_two] at h1; simp [notCoweightableTwoByTwo] at h1

/-- `Matrix.notCoweightableTwoByTwo` does not have magnitude (`¬ Matrix.HasMagnitude`). -/
theorem not_hasMagnitude_notCoweightableTwoByTwo : ¬ notCoweightableTwoByTwo.HasMagnitude :=
  fun h ↦ not_exists_isCoweighting_notCoweightableTwoByTwo h.2

/-- Totalized magnitude of `Matrix.notCoweightableTwoByTwo` defaults to `0`. -/
theorem magnitude_notCoweightableTwoByTwo : notCoweightableTwoByTwo.magnitude = 0 :=
  magnitude_of_not_hasMagnitude not_hasMagnitude_notCoweightableTwoByTwo

end Matrix
