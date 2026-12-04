module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.MeasureTheory.Measure.Real

/-!
# Finite Point Configurations, Normalized Volume, and Triangulations

Domain-agnostic theory of finite point configurations $A : J \to \mathbb{R}^\iota$, developing
simplex and configuration convex hulls, homogenized coordinate matrices, normalized Lebesgue volume,
the volume–determinant identity $\mathrm{vol}_{\mathbb{Z}}(\mathrm{conv}(A_s)) =
|\det \widetilde{A}_s|$, full-dimensional and unimodular simplices, geometric triangulations and
volume additivity, simplicial complex operations (`faceComplex`, `simplicialLink`, `maxLink`,
`join`), the dual ridge graph `dualGraph`, and the two distinct unimodular triangulations of the
unit square on `Bool × Bool`.

## Main definitions

- `PaperLib.PointConfiguration.simplexHull`, `PaperLib.PointConfiguration.configHull`,
  `PaperLib.PointConfiguration.IsFullDim`: convex hulls of vertex subsets and full configurations,
  and full-dimensionality (`affineSpan ℝ (Set.range A) = ⊤`).
- `PaperLib.PointConfiguration.homogenizedMatrix`,
  `PaperLib.PointConfiguration.normalizedSimplexVolume`,
  `PaperLib.PointConfiguration.normalizedVolume`: homogenized $(|\iota|+1) \times (|\iota|+1)$
  coordinate matrix and normalized Lebesgue volumes scaled by $|\iota|!$.
- `PaperLib.PointConfiguration.IsFullSimplex`, `PaperLib.PointConfiguration.IsUnimodularSimplex`,
  `PaperLib.PointConfiguration.IsTriangulation`,
  `PaperLib.PointConfiguration.IsUnimodularTriangulation`: full-dimensional and unimodular
  simplices and geometric triangulations.
- `PaperLib.PointConfiguration.faceComplex`, `PaperLib.PointConfiguration.simplicialLink`,
  `PaperLib.PointConfiguration.maxLink`, `PaperLib.PointConfiguration.join`,
  `PaperLib.PointConfiguration.dualGraph`: abstract simplicial operations on facet families and the
  dual ridge adjacency graph of a triangulation.
- `PaperLib.PointConfiguration.unitSquareConfig`,
  `PaperLib.PointConfiguration.unitSquareTriangDiag`,
  `PaperLib.PointConfiguration.unitSquareTriangAntiDiag`: concrete 2-dimensional unit square
  configuration on `Bool × Bool` with its diagonal and anti-diagonal triangulations.

## Main results

- `PaperLib.PointConfiguration.abs_det_homogenizedMatrix_eq`,
  `PaperLib.PointConfiguration.normalizedSimplexVolume_eq_abs_det`: permutation invariance of the
  homogenized absolute determinant and the fundamental volume–determinant identity equating
  `normalizedSimplexVolume A s` with `|Matrix.det (homogenizedMatrix A s e)|`.
- `PaperLib.PointConfiguration.isFullSimplex_iff_card_and_affineSpan_eq_top`,
  `PaperLib.PointConfiguration.isFullSimplex_iff_card_and_normalizedSimplexVolume_pos`,
  `PaperLib.PointConfiguration.isFullSimplex_iff_card_and_normalizedSimplexVolume_ne_zero`:
  affine-span and normalized-volume characterizations of full-dimensional simplices.
- `PaperLib.PointConfiguration.IsTriangulation.nonempty_of_isFullDim`,
  `PaperLib.PointConfiguration.IsTriangulation.exists_mem_of_extremePoints`,
  `PaperLib.PointConfiguration.IsTriangulation.biUnion_eq_univ_of_extremePoints`,
  `PaperLib.PointConfiguration.sum_normalizedSimplexVolume_eq`,
  `PaperLib.PointConfiguration.card_eq_normalizedVolume_of_isUnimodularTriangulation`:
  extreme-point vertex coverage, normalized volume additivity, and simplex count of unimodular
  triangulations.
- `PaperLib.PointConfiguration.faceComplex_maxLink`, `PaperLib.PointConfiguration.join_comm`:
  link generation from maximal facets and commutativity of simplicial join.
- `PaperLib.PointConfiguration.isFullDim_unitSquareConfig`,
  `PaperLib.PointConfiguration.unitSquareTriangDiag_ne_unitSquareTriangAntiDiag`,
  `PaperLib.PointConfiguration.isUnimodularTriangulation_unitSquareTriangDiag`,
  `PaperLib.PointConfiguration.isUnimodularTriangulation_unitSquareTriangAntiDiag`,
  `PaperLib.PointConfiguration.normalizedVolume_unitSquareConfig`: non-degenerate witness that the
  unit square is full-dimensional of normalized volume `2` with two distinct unimodular
  triangulations.

## References

- J. A. De Loera, J. Rambau, and F. Santos, *Triangulations: Structures for Algorithms and
  Applications*, Springer, 2010.
- I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994 (`DOI 10.1007/978-0-8176-4771-1`).
- L. J. Billera, P. Filliman, and B. Sturmfels, *Constructions and complexity of secondary
  polytopes*, Advances in Mathematics 83 (1990), 155–179 (`DOI 10.1016/0001-8708(90)90077-z`).
- H. Edelsbrunner and N. R. Shah, *Incremental topological flipping works for regular
  triangulations*, Algorithmica 15 (1996), 223–241 (`DOI 10.1007/bf01975867`).
- J. Matoušek, *Lectures on Discrete Geometry*, Springer, 2002
  (`DOI 10.1007/978-1-4613-0039-7`).
-/

public section

open scoped Matrix
open Function MeasureTheory

namespace PaperLib.PointConfiguration

/-! ### 1. Configuration Geometry & Convex Hulls -/

section Hulls

variable {J ι : Type*}

/-- Convex hull $\mathrm{conv}(A(s)) \subseteq \mathbb{R}^\iota$ of the points of `A` indexed by
`s : Finset J`. -/
def simplexHull (A : J → (ι → ℝ)) (s : Finset J) : Set (ι → ℝ) :=
  convexHull ℝ (A '' (s : Set J))

/-- Definitional unfolding of `PaperLib.PointConfiguration.simplexHull`. -/
theorem simplexHull_def (A : J → (ι → ℝ)) (s : Finset J) :
    simplexHull A s = convexHull ℝ (A '' (s : Set J)) := by rfl

/-- Convex hull $\mathrm{conv}(A(J)) \subseteq \mathbb{R}^\iota$ of the entire point configuration
`A`. -/
def configHull (A : J → (ι → ℝ)) : Set (ι → ℝ) :=
  convexHull ℝ (Set.range A)

/-- Definitional unfolding of `PaperLib.PointConfiguration.configHull`. -/
theorem configHull_def (A : J → (ι → ℝ)) :
    configHull A = convexHull ℝ (Set.range A) := by rfl

/-- A point configuration `A : J → (ι → ℝ)` is full-dimensional if its affine span is the entire
ambient space `ι → ℝ`. -/
def IsFullDim (A : J → (ι → ℝ)) : Prop :=
  affineSpan ℝ (Set.range A) = ⊤

/-- Definitional unfolding of `PaperLib.PointConfiguration.IsFullDim`. -/
theorem isFullDim_def (A : J → (ι → ℝ)) :
    IsFullDim A = (affineSpan ℝ (Set.range A) = ⊤) := by rfl

@[simp, grind =]
lemma isFullDim_iff {A : J → (ι → ℝ)} :
    IsFullDim A ↔ affineSpan ℝ (Set.range A) = ⊤ := Iff.rfl

/-- Every full-dimensional point configuration has a nonempty index type. -/
theorem IsFullDim.nonempty {A : J → (ι → ℝ)} (h : IsFullDim A) : Nonempty J := by
  by_contra hJ
  rw [not_nonempty_iff] at hJ
  have hempty : Set.range A = ∅ := by
    ext x
    simp
  have hbot : affineSpan ℝ (Set.range A) = ⊥ := by simp [hempty]
  exact bot_ne_top (hbot.symm.trans h)

@[simp, grind =]
lemma simplexHull_empty (A : J → (ι → ℝ)) : simplexHull A ∅ = ∅ := by
  simp [simplexHull]

@[simp, grind =]
lemma simplexHull_singleton (A : J → (ι → ℝ)) (j : J) : simplexHull A {j} = {A j} := by
  simp [simplexHull]

/-- `simplexHull A s` is convex. -/
theorem convex_simplexHull (A : J → (ι → ℝ)) (s : Finset J) : Convex ℝ (simplexHull A s) :=
  convex_convexHull ℝ _

/-- `configHull A` is convex. -/
theorem convex_configHull (A : J → (ι → ℝ)) : Convex ℝ (configHull A) :=
  convex_convexHull ℝ _

/-- Monotonicity of `simplexHull` in the vertex subset `s`. -/
theorem simplexHull_mono (A : J → (ι → ℝ)) {s₁ s₂ : Finset J} (h : s₁ ⊆ s₂) :
    simplexHull A s₁ ⊆ simplexHull A s₂ :=
  convexHull_mono (Set.image_mono h)

/-- Every vertex indexed by `j ∈ s` belongs to `simplexHull A s`. -/
theorem apply_mem_simplexHull (A : J → (ι → ℝ)) {s : Finset J} {j : J} (hj : j ∈ s) :
    A j ∈ simplexHull A s :=
  subset_convexHull ℝ _ ⟨j, hj, rfl⟩

/-- Every point `A j` belongs to `configHull A`. -/
theorem apply_mem_configHull (A : J → (ι → ℝ)) (j : J) : A j ∈ configHull A :=
  subset_convexHull ℝ _ ⟨j, rfl⟩

/-- Every `simplexHull A s` is contained in `configHull A`. -/
theorem simplexHull_subset_configHull (A : J → (ι → ℝ)) (s : Finset J) :
    simplexHull A s ⊆ configHull A :=
  convexHull_mono (Set.image_subset_range A s)

@[simp, grind =]
lemma simplexHull_univ [Fintype J] (A : J → (ι → ℝ)) :
    simplexHull A Finset.univ = configHull A := by
  simp [simplexHull, configHull]

@[simp, grind =]
lemma simplexHull_nonempty_iff {A : J → (ι → ℝ)} {s : Finset J} :
    (simplexHull A s).Nonempty ↔ s.Nonempty := by
  simp [simplexHull]

/-- `simplexHull A s` is compact because `s` is finite. -/
theorem isCompact_simplexHull (A : J → (ι → ℝ)) (s : Finset J) :
    IsCompact (simplexHull A s) :=
  (s.finite_toSet.image A).isCompact_convexHull ℝ

/-- `configHull A` is compact when `J` is finite. -/
theorem isCompact_configHull [Finite J] (A : J → (ι → ℝ)) :
    IsCompact (configHull A) :=
  (Set.finite_range A).isCompact_convexHull ℝ

/-- Convex-combination characterization of membership in `simplexHull A s`. -/
theorem mem_simplexHull_iff {A : J → (ι → ℝ)} {s : Finset J} {x : ι → ℝ} :
    x ∈ simplexHull A s ↔
      ∃ w : J → ℝ, (∀ j ∈ s, 0 ≤ w j) ∧ ∑ j ∈ s, w j = 1 ∧ ∑ j ∈ s, w j • A j = x := by
  classical
  let P : Set (ι → ℝ) :=
    {y | ∃ w : J → ℝ, (∀ j ∈ s, 0 ≤ w j) ∧ ∑ j ∈ s, w j = 1 ∧ ∑ j ∈ s, w j • A j = y}
  constructor
  · intro hx
    have hsub : simplexHull A s ⊆ P := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨j₀, hj₀ : j₀ ∈ s, rfl⟩
        refine ⟨fun j ↦ if j = j₀ then 1 else 0,
          fun j _ ↦ by by_cases h : j = j₀ <;> simp [h], ?_, ?_⟩
        · simp [hj₀]
        · simp [ite_smul, hj₀]
      · rintro x₁ ⟨w₁, hw₁0, hw₁1, rfl⟩ x₂ ⟨w₂, hw₂0, hw₂1, rfl⟩ a b ha hb hab
        refine ⟨fun j ↦ a * w₁ j + b * w₂ j,
          fun j hj ↦ add_nonneg (mul_nonneg ha (hw₁0 j hj)) (mul_nonneg hb (hw₂0 j hj)), ?_, ?_⟩
        · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
        · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact hsub hx
  · rintro ⟨w, hw0, hw1, rfl⟩
    rw [← s.centerMass_eq_of_sum_1 A hw1]
    exact s.centerMass_mem_convexHull hw0 (hw1.symm ▸ zero_lt_one) fun j hj ↦ ⟨j, hj, rfl⟩

/-- Convex-combination characterization of `simplexHull A s` using weights on all of `J` supported
inside `s`. -/
theorem mem_simplexHull_iff_fintype [Fintype J] {A : J → (ι → ℝ)} {s : Finset J} {x : ι → ℝ} :
    x ∈ simplexHull A s ↔
      ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ j ∉ s, w j = 0) ∧
        ∑ j, w j = 1 ∧ ∑ j, w j • A j = x := by
  classical
  rw [mem_simplexHull_iff]
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    refine ⟨fun j ↦ if j ∈ s then w j else 0,
      fun j ↦ by by_cases hj : j ∈ s <;> simp [hj, hw0],
      fun j hj ↦ ite_eq_right hj, ?_, ?_⟩
    · rw [← hw1, ← Finset.sum_subset (Finset.subset_univ s)]
      · exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj
      · intro j _ hj; exact ite_eq_right hj
    · rw [← Finset.sum_subset (Finset.subset_univ s)]
      · exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      · intro j _ hj; simp [hj]
  · rintro ⟨w, hw0, hsupp, hw1, rfl⟩
    refine ⟨w, fun j _ ↦ hw0 j, ?_, ?_⟩
    · rw [← hw1]
      exact Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ hsupp j hj
    · exact Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by simp [hsupp j hj]

/-- Convex-combination characterization of `configHull A` for finite `J`. -/
theorem mem_configHull_iff [Fintype J] {A : J → (ι → ℝ)} {x : ι → ℝ} :
    x ∈ configHull A ↔
      ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • A j = x := by
  rw [← simplexHull_univ, mem_simplexHull_iff]
  simp

end Hulls

/-! ### 2. Homogenized Matrices, Normalized Volume, and the Determinant Formula -/

section HomogenizedMatrix

variable {J ι : Type*}

/-- The homogenized matrix of `(A, s)` with respect to an indexing `e : Option ι ≃ s`, with row
`none` equal to `1` and row `some i` recording the `i`-th coordinates `A (e c).1 i`. -/
@[expose]
def homogenizedMatrix (A : J → (ι → ℝ)) (s : Finset J) (e : Option ι ≃ s) :
    Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun r c ↦
    match r with
    | none => 1
    | some i => A (e c).1 i

/-- Definitional unfolding of `PaperLib.PointConfiguration.homogenizedMatrix`. -/
theorem homogenizedMatrix_def (A : J → (ι → ℝ)) (s : Finset J) (e : Option ι ≃ s) :
    homogenizedMatrix A s e =
      Matrix.of fun r c ↦
        match r with
        | none => 1
        | some i => A (e c).1 i := rfl

@[simp, grind =]
lemma homogenizedMatrix_apply_none (A : J → (ι → ℝ)) (s : Finset J) (e : Option ι ≃ s)
    (c : Option ι) :
    homogenizedMatrix A s e none c = 1 := rfl

@[simp, grind =]
lemma homogenizedMatrix_apply_some (A : J → (ι → ℝ)) (s : Finset J) (e : Option ι ≃ s)
    (i : ι) (c : Option ι) :
    homogenizedMatrix A s e (some i) c = A (e c).1 i := rfl

/-- Exact determinant reduction of `homogenizedMatrix A s e` to the edge-difference matrix based at
`e none`. -/
private lemma det_homogenizedMatrix_eq_det_sub [Fintype ι] [DecidableEq ι]
    (A : J → (ι → ℝ)) (s : Finset J) (e : Option ι ≃ s) :
    (homogenizedMatrix A s e).det =
      (Matrix.of fun i c : ι ↦ A (e (some c)).1 i - A (e none).1 i).det := by
  let eOpt : Unit ⊕ ι ≃ Option ι :=
    { toFun := Sum.elim (fun _ ↦ none) some
      invFun := fun r ↦ match r with | none => Sum.inl () | some i => Sum.inr i
      left_inv := by rintro (⟨⟩ | i) <;> rfl
      right_inv := by rintro (_ | i) <;> rfl }
  let D : Matrix ι ι ℝ := Matrix.of fun i c ↦ A (e (some c)).1 i - A (e none).1 i
  let M' : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := (homogenizedMatrix A s e).submatrix eOpt eOpt
  let U : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) (Matrix.of fun _ _ ↦ (-1 : ℝ)) 0
      (1 : Matrix ι ι ℝ)
  have hM'_det : M'.det = (homogenizedMatrix A s e).det :=
    Matrix.det_reindex_self eOpt.symm (homogenizedMatrix A s e)
  have hU_det : U.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hM'_blocks : M' = Matrix.fromBlocks (1 : Matrix Unit Unit ℝ)
      (Matrix.of fun _ _ ↦ (1 : ℝ)) (Matrix.of fun i _ ↦ A (e none).1 i)
      (Matrix.of fun i c ↦ A (e (some c)).1 i) := by
    ext (⟨⟩ | i) (⟨⟩ | c) <;> simp [M', eOpt]
  have hmul : M' * U = Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0
      (Matrix.of fun i _ ↦ A (e none).1 i) D := by
    rw [hM'_blocks, Matrix.fromBlocks_multiply]
    congr 1
    · simp
    · ext ⟨⟩ c; simp
    · simp
    · ext i c
      simp [D, Matrix.mul_apply, sub_eq_add_neg, add_comm]
  have hdet_mul : (M' * U).det = D.det := by
    rw [hmul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  rw [← hM'_det, ← mul_one M'.det, ← hU_det, ← Matrix.det_mul, hdet_mul]

/-- The absolute value of `Matrix.det (homogenizedMatrix A s e)` is independent of the bijection
`e : Option ι ≃ s`. -/
theorem abs_det_homogenizedMatrix_eq [Fintype ι] [DecidableEq ι]
    (A : J → (ι → ℝ)) (s : Finset J) (e₁ e₂ : Option ι ≃ s) :
    |Matrix.det (homogenizedMatrix A s e₁)| = |Matrix.det (homogenizedMatrix A s e₂)| := by
  let σ : Equiv.Perm (Option ι) := e₂.trans e₁.symm
  have hsub : homogenizedMatrix A s e₂ = (homogenizedMatrix A s e₁).submatrix id σ := by
    ext (_ | i) c <;> simp [σ]
  have hdet : (homogenizedMatrix A s e₂).det =
      (Equiv.Perm.sign σ : ℝ) * (homogenizedMatrix A s e₁).det := by
    calc
      (homogenizedMatrix A s e₂).det
        = (((homogenizedMatrix A s e₁).submatrix id σ)ᵀ).det := by
            rw [hsub, Matrix.det_transpose]
      _ = (((homogenizedMatrix A s e₁)ᵀ).submatrix σ id).det := rfl
      _ = (Equiv.Perm.sign σ : ℝ) * ((homogenizedMatrix A s e₁)ᵀ).det :=
            Matrix.det_permute σ ((homogenizedMatrix A s e₁)ᵀ)
      _ = (Equiv.Perm.sign σ : ℝ) * (homogenizedMatrix A s e₁).det := by
            rw [Matrix.det_transpose]
  symm
  rw [hdet, abs_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]

end HomogenizedMatrix

section Volume

variable {J ι : Type*} [Fintype ι]

/-- Normalized volume $|\iota|! \cdot \mathrm{vol}(\mathrm{conv}(A(s)))$ of the simplex hull on `s`,
under which unimodular lattice simplices have normalized volume `1`. -/
noncomputable def normalizedSimplexVolume (A : J → (ι → ℝ)) (s : Finset J) : ℝ :=
  (Fintype.card ι).factorial * MeasureTheory.volume.real (simplexHull A s)

/-- Definitional unfolding of `PaperLib.PointConfiguration.normalizedSimplexVolume`. -/
theorem normalizedSimplexVolume_def (A : J → (ι → ℝ)) (s : Finset J) :
    normalizedSimplexVolume A s =
      (Fintype.card ι).factorial * MeasureTheory.volume.real (simplexHull A s) := by rfl

/-- Normalized volume $|\iota|! \cdot \mathrm{vol}(\mathrm{conv}(A(J)))$ of the configuration hull
`configHull A`. -/
noncomputable def normalizedVolume (A : J → (ι → ℝ)) : ℝ :=
  (Fintype.card ι).factorial * MeasureTheory.volume.real (configHull A)

/-- Definitional unfolding of `PaperLib.PointConfiguration.normalizedVolume`. -/
theorem normalizedVolume_def (A : J → (ι → ℝ)) :
    normalizedVolume A =
      (Fintype.card ι).factorial * MeasureTheory.volume.real (configHull A) := by rfl

/-- `normalizedSimplexVolume A s` is always nonnegative. -/
theorem normalizedSimplexVolume_nonneg (A : J → (ι → ℝ)) (s : Finset J) :
    0 ≤ normalizedSimplexVolume A s :=
  mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

/-- `normalizedVolume A` is always nonnegative. -/
theorem normalizedVolume_nonneg (A : J → (ι → ℝ)) : 0 ≤ normalizedVolume A :=
  mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg

@[simp, grind =]
lemma normalizedSimplexVolume_empty (A : J → (ι → ℝ)) :
    normalizedSimplexVolume A ∅ = 0 := by
  simp [normalizedSimplexVolume, Measure.real]

@[simp, grind =]
lemma normalizedSimplexVolume_univ [Fintype J] (A : J → (ι → ℝ)) :
    normalizedSimplexVolume A Finset.univ = normalizedVolume A := by
  simp [normalizedSimplexVolume, normalizedVolume]

/-- Standard coordinate simplex $\{x \in \mathbb{R}^\kappa \mid x \ge 0,\; \sum_i x_i \le 1\}$. -/
private def coordSimplex (κ : Type*) [Fintype κ] : Set (κ → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- Ordered simplex $\{z \in [0, 1]^n \mid z_0 \le \dots \le z_{n-1}\}$ in `Fin n → ℝ`. -/
private def ordSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {z | (∀ k, 0 ≤ z k ∧ z k ≤ 1) ∧ Monotone z}

private lemma measurableSet_ordSimplex (n : ℕ) : MeasurableSet (ordSimplex n) := by
  have hclosed : IsClosed (ordSimplex n) := by
    have heq : ordSimplex n =
        (⋂ k : Fin n, {z : Fin n → ℝ | 0 ≤ z k} ∩ {z : Fin n → ℝ | z k ≤ 1}) ∩
          ⋂ (i : Fin n) (j : Fin n) (_ : i ≤ j), {z : Fin n → ℝ | z i ≤ z j} := by
      ext z
      simp [ordSimplex, Monotone, forall_and]
    rw [heq]
    refine IsClosed.inter
      (isClosed_iInter fun k ↦ (isClosed_le continuous_const (continuous_apply k)).inter
        (isClosed_le (continuous_apply k) continuous_const))
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
        isClosed_le (continuous_apply i) (continuous_apply j))
  exact hclosed.measurableSet

private lemma measurableSet_coordSimplex (κ : Type*) [Fintype κ] :
    MeasurableSet (coordSimplex κ) := by
  have hclosed : IsClosed (coordSimplex κ) := by
    have heq : coordSimplex κ =
        (⋂ i : κ, {x : κ → ℝ | 0 ≤ x i}) ∩ {x : κ → ℝ | ∑ i : κ, x i ≤ 1} := by
      ext x
      simp [coordSimplex]
    rw [heq]
    have hcont : Continuous (fun x : κ → ℝ ↦ ∑ i : κ, x i) := by fun_prop
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le hcont continuous_const)
  exact hclosed.measurableSet

private lemma volume_eq_coord_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    volume {x : Fin n → ℝ | x i = x j} = 0 := by
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hsub : {x : Fin n → ℝ | x i = x j} ⊆ (LinearMap.ker f : Set (Fin n → ℝ)) := by
    intro x (hx : x i = x j)
    simp [f, hx]
  have hne : LinearMap.ker f ≠ ⊤ := by
    intro htop
    have hmem : Pi.single i (1 : ℝ) ∈ LinearMap.ker f := htop.symm ▸ Submodule.mem_top
    simp [f, hij.symm] at hmem
  exact measure_mono_null hsub (Measure.addHaar_submodule volume (LinearMap.ker f) hne)

private lemma volume_ordSimplex (n : ℕ) :
    volume (ordSimplex n) = ((n.factorial : ENNReal))⁻¹ := by
  let C : Equiv.Perm (Fin n) → Set (Fin n → ℝ) :=
    fun σ ↦ {x : Fin n → ℝ | (∀ k, 0 ≤ x k ∧ x k ≤ 1) ∧ Monotone (x ∘ σ)}
  have hC_eq_pre : ∀ σ : Equiv.Perm (Fin n),
      C σ = (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm ⁻¹' ordSimplex n := by
    intro σ
    ext x
    simp only [C, Set.mem_preimage, ordSimplex, Set.mem_ofPred_eq]
    have hfn : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm x = x ∘ σ := by
      ext k; rfl
    rw [hfn]
    refine and_congr ⟨fun h k ↦ h (σ k), fun h k ↦ ?_⟩ Iff.rfl
    simpa using h (σ.symm k)
  have hC_meas : ∀ σ : Equiv.Perm (Fin n), NullMeasurableSet (C σ) volume := fun σ ↦ by
    rw [hC_eq_pre σ]
    exact ((MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm.measurable
      (measurableSet_ordSimplex n)).nullMeasurableSet
  have hC_vol : ∀ σ : Equiv.Perm (Fin n), volume (C σ) = volume (ordSimplex n) := fun σ ↦ by
    rw [hC_eq_pre σ]
    exact (volume_measurePreserving_piCongrLeft (fun _ : Fin n ↦ ℝ) σ).symm.measure_preimage
      (measurableSet_ordSimplex n).nullMeasurableSet
  have hC_union : (⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), C σ) =
      Set.Icc (0 : Fin n → ℝ) 1 := by
    ext x
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_Icc, Pi.le_def,
      Pi.zero_apply, Pi.one_apply, C, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hσ⟩ ↦ ⟨fun k ↦ (hσ.1 k).1, fun k ↦ (hσ.1 k).2⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨Tuple.sort x, ⟨fun k ↦ ⟨hx0 k, hx1 k⟩, Tuple.monotone_sort x⟩⟩⟩
  have hC_disj : Set.Pairwise (↑(Finset.univ : Finset (Equiv.Perm (Fin n))))
      (AEDisjoint volume on C) := by
    intro σ₁ _ σ₂ _ hne
    have hdiff_ne : (Finset.univ.filter fun k : Fin n ↦ σ₁ k ≠ σ₂ k).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hne
      ext k
      have hk : k ∉ Finset.univ.filter (fun k : Fin n ↦ σ₁ k ≠ σ₂ k) := by simp [hempty]
      have hkeq : σ₁ k = σ₂ k := by
        by_contra hne_k
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne_k⟩)
      rw [hkeq]
    let k₀ : Fin n := (Finset.univ.filter fun k : Fin n ↦ σ₁ k ≠ σ₂ k).min' hdiff_ne
    have hk₀_ne : σ₁ k₀ ≠ σ₂ k₀ :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hdiff_ne)).2
    have hk₀_min : ∀ j < k₀, σ₁ j = σ₂ j := by
      intro j hj
      by_contra hne_j
      exact not_le_of_gt hj (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩))
    have hsub : C σ₁ ∩ C σ₂ ⊆ {x : Fin n → ℝ | x (σ₁ k₀) = x (σ₂ k₀)} := by
      rintro x ⟨hx₁, hx₂⟩
      have hle₂ : k₀ ≤ σ₂.symm (σ₁ k₀) := by
        by_contra hlt
        rw [not_le] at hlt
        have heq := hk₀_min (σ₂.symm (σ₁ k₀)) hlt
        rw [Equiv.apply_symm_apply] at heq
        exact not_le_of_gt hlt (le_of_eq (σ₁.injective heq.symm))
      have hle₁ : k₀ ≤ σ₁.symm (σ₂ k₀) := by
        by_contra hlt
        rw [not_le] at hlt
        have heq := hk₀_min (σ₁.symm (σ₂ k₀)) hlt
        rw [Equiv.apply_symm_apply] at heq
        exact not_le_of_gt hlt (le_of_eq (σ₂.injective heq))
      have hx_le₁ : x (σ₂ k₀) ≤ x (σ₁ k₀) := by simpa using hx₂.2 hle₂
      have hx_le₂ : x (σ₁ k₀) ≤ x (σ₂ k₀) := by simpa using hx₁.2 hle₁
      exact le_antisymm hx_le₂ hx_le₁
    exact measure_mono_null hsub (volume_eq_coord_eq_zero hk₀_ne)
  have hsum : (1 : ENNReal) = (n.factorial : ENNReal) * volume (ordSimplex n) := by
    have hIcc : volume (Set.Icc (0 : Fin n → ℝ) 1) = 1 := by
      rw [Real.volume_Icc_pi]
      simp
    rw [← hIcc, ← hC_union, measure_biUnion_finset₀ hC_disj (fun σ _ ↦ hC_meas σ)]
    simp [hC_vol, Fintype.card_perm, Fintype.card_fin]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm, ← hsum])

private lemma volume_coordSimplex_fin (n : ℕ) :
    volume (coordSimplex (Fin n)) = ((n.factorial : ENNReal))⁻¹ := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun k j ↦ if j ≤ k then 1 else 0
  have hdet : LinearMap.det (Matrix.toLin' M) = 1 := by
    rw [LinearMap.det_toLin']
    have hlow : M.IsLowerTriangular := by
      intro k j hkj
      change k < j at hkj
      exact ite_eq_right (not_le_of_gt hkj)
    rw [Matrix.det_of_isLowerTriangular M hlow]
    simp [M]
  have himg : Matrix.toLin' M '' coordSimplex (Fin n) = ordSimplex n := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy0, hysum⟩, rfl⟩
      refine ⟨fun k ↦ ⟨?_, ?_⟩, fun k₁ k₂ hk ↦ ?_⟩
      · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
        exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> linarith [hy0 j]
      · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans hysum
        split_ifs <;> linarith [hy0 j]
      · simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : j ≤ k₁
        · simp [hj, hj.trans hk]
        · by_cases hj₂ : j ≤ k₂ <;> simp [hj, hj₂, hy0 j]
    · rintro ⟨hz_bds, hz_mono⟩
      rcases n with _ | d
      · exact ⟨0, ⟨fun k ↦ k.elim0, by simp⟩, Subsingleton.elim _ _⟩
      · let y : Fin (d + 1) → ℝ := Fin.cases (z 0) (fun i ↦ z i.succ - z i.castSucc)
        have hy_sum_le : ∀ k : Fin (d + 1),
            (∑ j : Fin (d + 1), if j ≤ k then y j else 0) = z k := by
          refine Fin.induction ?_ ?_
          · rw [Finset.sum_eq_single 0]
            · simp [y]
            · intro j _ hj0
              have hgt : (0 : Fin (d + 1)) < j := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
              simp [not_le_of_gt hgt]
            · simp
          · intro i ih
            have hsplit : (∑ j : Fin (d + 1), if j ≤ i.succ then y j else 0) =
                y i.succ + ∑ j : Fin (d + 1), if j ≤ i.castSucc then y j else 0 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.succ)]
              congr 1
              · simp
              · rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1)))
                    (fun j ↦ if j ≤ i.castSucc then y j else 0) (Finset.mem_univ i.succ)]
                have hnot : ¬ (i.succ ≤ i.castSucc) := not_le_of_gt Fin.castSucc_lt_succ
                simp only [hnot, ↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hj_ne : j ≠ i.succ := Finset.ne_of_mem_erase hj
                have hiff : j ≤ i.succ ↔ j ≤ i.castSucc := by
                  rw [Fin.le_def, Fin.le_def, Fin.val_succ, Fin.val_castSucc]
                  have hval_ne : (j : ℕ) ≠ (i : ℕ) + 1 := fun hv ↦ hj_ne (Fin.ext hv)
                  omega
                simp [hiff]
            rw [hsplit, ih]
            simp [y]
        refine ⟨y, ⟨?_, ?_⟩, ?_⟩
        · refine Fin.cases (hz_bds 0).1 (fun i ↦ ?_)
          simp only [y, Fin.cases_succ, sub_nonneg]
          exact hz_mono (Fin.castSucc_le_succ i)
        · have hall : (∑ j : Fin (d + 1), y j) = z (Fin.last d) := by
            rw [← hy_sum_le (Fin.last d)]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [Fin.le_last j]
          rw [hall]
          exact (hz_bds (Fin.last d)).2
        · ext k
          simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M] using hy_sum_le k
  have hhaar := Measure.addHaar_image_linearMap volume (Matrix.toLin' M) (coordSimplex (Fin n))
  rw [himg, hdet, abs_one, ENNReal.ofReal_one, one_mul] at hhaar
  rw [← hhaar, volume_ordSimplex]

private lemma volume_coordSimplex :
    volume (coordSimplex ι) = (((Fintype.card ι).factorial : ENNReal))⁻¹ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let eM := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e
  have hpre : eM ⁻¹' coordSimplex ι = coordSimplex (Fin (Fintype.card ι)) := by
    ext y
    simp only [eM, Set.mem_preimage, coordSimplex, Set.mem_ofPred_eq,
      MeasurableEquiv.coe_piCongrLeft]
    refine and_congr ⟨fun h k ↦ ?_, fun h i ↦ ?_⟩ ?_
    · simpa [Equiv.piCongrLeft_apply] using h (e k)
    · simpa [Equiv.piCongrLeft_apply] using h (e.symm i)
    · have hsum : (∑ i : ι, Equiv.piCongrLeft (fun _ : ι ↦ ℝ) e y i) =
          ∑ k : Fin (Fintype.card ι), y k := by
        rw [← e.sum_comp]
        exact Finset.sum_congr rfl fun k _ ↦ by simp
      rw [hsum]
  have hmp := (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e).measure_preimage
    (measurableSet_coordSimplex ι).nullMeasurableSet
  rw [hpre] at hmp
  rw [← hmp, volume_coordSimplex_fin]

private lemma simplexHull_eq_translate_image_coordSimplex [DecidableEq ι]
    (A : J → (ι → ℝ)) (s : Finset J) (e : Option ι ≃ s) :
    simplexHull A s =
      (A (e none).1 + ·) ''
        (Matrix.toLin' (Matrix.of fun i c : ι ↦ A (e (some c)).1 i - A (e none).1 i) ''
          coordSimplex ι) := by
  classical
  have hset : A '' (s : Set J) = Set.range (fun r : Option ι ↦ A (e r).1) := by
    ext p
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨e.symm ⟨j, hj⟩, by simp⟩
    · rintro ⟨r, rfl⟩
      exact ⟨(e r).1, (e r).2, rfl⟩
  have hconv : convexHull ℝ (Set.range (fun r : Option ι ↦ A (e r).1)) =
      {p : ι → ℝ | ∃ w : Option ι → ℝ, (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧
        ∑ r, w r • A (e r).1 = p} := by
    ext p
    exact mem_configHull_iff (A := fun r : Option ι ↦ A (e r).1)
  rw [simplexHull_def, hset, hconv]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    refine ⟨fun c ↦ w (some c), ⟨fun c ↦ hw0 (some c), ?_⟩, ?_⟩
    · have hnone : w none + ∑ c : ι, w (some c) = 1 := by
        simpa [Fintype.sum_option] using hw1
      linarith [hw0 none]
    · ext i
      have hnone : w none = 1 - ∑ c : ι, w (some c) := by
        have hs : w none + ∑ c : ι, w (some c) = 1 := by simpa [Fintype.sum_option] using hw1
        linarith
      simp only [Pi.add_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Fintype.sum_option, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hnone]
      calc
        A (e none).1 i + ∑ c : ι, (A (e (some c)).1 i - A (e none).1 i) * w (some c)
          = A (e none).1 i + (∑ c : ι, w (some c) * A (e (some c)).1 i -
              (∑ c : ι, w (some c)) * A (e none).1 i) := by
              congr 1
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun c _ ↦ by ring
        _ = (1 - ∑ c : ι, w (some c)) * A (e none).1 i +
              ∑ c : ι, w (some c) * A (e (some c)).1 i := by ring
  · rintro ⟨x, ⟨hx0, hxsum⟩, rfl⟩
    let w : Option ι → ℝ := fun r ↦ match r with | none => 1 - ∑ c : ι, x c | some c => x c
    refine ⟨w, ?_, ?_, ?_⟩
    · rintro (_ | c)
      · simp only [w]; linarith
      · exact hx0 c
    · simp [w, Fintype.sum_option]
    · ext i
      simp only [w, Fintype.sum_option, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
      calc
        (1 - ∑ c : ι, x c) * A (e none).1 i + ∑ c : ι, x c * A (e (some c)).1 i
          = A (e none).1 i + (∑ c : ι, x c * A (e (some c)).1 i -
              (∑ c : ι, x c) * A (e none).1 i) := by ring
        _ = A (e none).1 i + ∑ c : ι, (A (e (some c)).1 i - A (e none).1 i) * x c := by
              congr 1
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Fundamental Volume–Determinant Formula**: for any vertex subset `s : Finset J` and bijection
`e : Option ι ≃ s`, the normalized volume of `simplexHull A s` equals the absolute determinant of
`homogenizedMatrix A s e`. -/
theorem normalizedSimplexVolume_eq_abs_det [DecidableEq ι]
    (A : J → (ι → ℝ)) (s : Finset J) (e : Option ι ≃ s) :
    normalizedSimplexVolume A s = |Matrix.det (homogenizedMatrix A s e)| := by
  have hvol : volume (simplexHull A s) =
      ENNReal.ofReal |Matrix.det (homogenizedMatrix A s e)| *
        (((Fintype.card ι).factorial : ENNReal))⁻¹ := by
    rw [simplexHull_eq_translate_image_coordSimplex A s e, Set.image_add_left,
      measure_preimage_add, Measure.addHaar_image_linearMap, LinearMap.det_toLin',
      ← det_homogenizedMatrix_eq_det_sub A s e, volume_coordSimplex]
  have hfac_pos : (0 : ℝ) < ((Fintype.card ι).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [normalizedSimplexVolume_def, Measure.real, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_inv, ENNReal.toReal_natCast]
  field_simp [hfac_pos.ne']

/-- Any vertex subset of cardinality at most `Fintype.card ι` spans a proper affine subspace and
therefore has Lebesgue volume zero. -/
theorem volume_simplexHull_eq_zero_of_card_le (A : J → (ι → ℝ)) {s : Finset J}
    (hs : s.card ≤ Fintype.card ι) :
    volume (simplexHull A s) = 0 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hcard : s.card = (s.card - 1) + 1 := (Nat.sub_add_cancel hne.card_pos).symm
    have hfr := finrank_vectorSpan_image_finset_le ℝ A s hcard
    rw [Finset.coe_image] at hfr
    have hlt : Module.finrank ℝ (vectorSpan ℝ (A '' (s : Set J))) <
        Module.finrank ℝ (ι → ℝ) := by
      rw [Module.finrank_pi]
      omega
    have hne_top : affineSpan ℝ (A '' (s : Set J)) ≠ ⊤ := by
      intro htop
      have hdir := congrArg AffineSubspace.direction htop
      rw [direction_affineSpan, AffineSubspace.direction_top] at hdir
      rw [hdir, finrank_top] at hlt
      exact lt_irrefl _ hlt
    have hsub : simplexHull A s ⊆ (affineSpan ℝ (A '' (s : Set J)) : Set (ι → ℝ)) :=
      convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
    exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume _ hne_top)

/-- Any vertex subset of cardinality at most `Fintype.card ι` has normalized simplex volume `0`. -/
theorem normalizedSimplexVolume_eq_zero_of_card_le (A : J → (ι → ℝ)) {s : Finset J}
    (hs : s.card ≤ Fintype.card ι) :
    normalizedSimplexVolume A s = 0 := by
  simp [normalizedSimplexVolume_def, Measure.real, volume_simplexHull_eq_zero_of_card_le A hs]

end Volume

/-! ### 3. Full-Dimensional Simplices, Triangulations, and Volume Additivity -/

section Triangulations

variable {J ι : Type*} [Fintype ι]

/-- A subset `s : Finset J` is a full-dimensional simplex of `A` if `|s| = |\iota| + 1` and its
indexed points are affinely independent over `ℝ`. -/
@[expose]
def IsFullSimplex (A : J → (ι → ℝ)) (s : Finset J) : Prop :=
  s.card = Fintype.card ι + 1 ∧ AffineIndependent ℝ (fun j : s ↦ A j.1)

/-- Definitional unfolding of `PaperLib.PointConfiguration.IsFullSimplex`. -/
theorem isFullSimplex_def (A : J → (ι → ℝ)) (s : Finset J) :
    IsFullSimplex A s =
      (s.card = Fintype.card ι + 1 ∧ AffineIndependent ℝ (fun j : s ↦ A j.1)) := rfl

lemma isFullSimplex_iff {A : J → (ι → ℝ)} {s : Finset J} :
    IsFullSimplex A s ↔
      s.card = Fintype.card ι + 1 ∧ AffineIndependent ℝ (fun j : s ↦ A j.1) := Iff.rfl

/-- Cardinality of a full-dimensional simplex. -/
theorem IsFullSimplex.card_eq {A : J → (ι → ℝ)} {s : Finset J} (h : IsFullSimplex A s) :
    s.card = Fintype.card ι + 1 := h.1

/-- Affine independence of the vertices of a full-dimensional simplex. -/
theorem IsFullSimplex.affineIndependent {A : J → (ι → ℝ)} {s : Finset J} (h : IsFullSimplex A s) :
    AffineIndependent ℝ (fun j : s ↦ A j.1) := h.2

/-- Every full-dimensional simplex is nonempty. -/
theorem IsFullSimplex.nonempty {A : J → (ι → ℝ)} {s : Finset J} (h : IsFullSimplex A s) :
    s.Nonempty := by
  have hc := h.1
  exact Finset.card_pos.mp (by omega)

/-- Equivalence between `IsFullSimplex A s` and having cardinality `|\iota| + 1` with full affine
span `affineSpan ℝ (A '' s) = ⊤`. -/
theorem isFullSimplex_iff_card_and_affineSpan_eq_top {A : J → (ι → ℝ)} {s : Finset J} :
    IsFullSimplex A s ↔
      s.card = Fintype.card ι + 1 ∧ affineSpan ℝ (A '' (s : Set J)) = ⊤ := by
  classical
  refine and_congr_right fun hc ↦ ?_
  have hrange : Set.range (fun j : s ↦ A j.1) = A '' (s : Set J) := by
    ext x; simp
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have himg_ne : (A '' (s : Set J)).Nonempty := hs_ne.to_set.image A
  constructor
  · intro hind
    have hcard_coe : Fintype.card s = Module.finrank ℝ (ι → ℝ) + 1 := by
      rw [Fintype.card_coe, Module.finrank_pi, hc]
    have hv := hind.vectorSpan_eq_top_of_card_eq_finrank_add_one hcard_coe
    rw [hrange, ← direction_affineSpan] at hv
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty
      (himg_ne.mono (subset_affineSpan ℝ _))).mp hv
  · intro htop
    rcases hs_ne with ⟨j₀, hj₀⟩
    rw [affineIndependent_iff_linearIndependent_vsub ℝ (fun j : s ↦ A j.1) ⟨j₀, hj₀⟩]
    let K := {x : s // x ≠ ⟨j₀, hj₀⟩}
    have hcard_K : Fintype.card K = Module.finrank ℝ (ι → ℝ) := by
      have h1 : Fintype.card K = s.card - 1 := by simp [K]
      rw [hc] at h1
      rw [Module.finrank_pi]
      omega
    have hspan_top : ⊤ ≤ Submodule.span ℝ (Set.range fun x : K ↦ A x.1.1 -ᵥ A j₀) := by
      have hdir : vectorSpan ℝ (Set.range fun j : s ↦ A j.1) = ⊤ := by
        rw [hrange, ← direction_affineSpan, htop, AffineSubspace.direction_top]
      rw [← hdir, vectorSpan_range_eq_span_range_vsub_right_ne ℝ (fun j : s ↦ A j.1) ⟨j₀, hj₀⟩]
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan_top hcard_K

/-- The vertices of a full-dimensional simplex affinely span `ι → ℝ`. -/
theorem IsFullSimplex.affineSpan_eq_top {A : J → (ι → ℝ)} {s : Finset J} (h : IsFullSimplex A s) :
    affineSpan ℝ (A '' (s : Set J)) = ⊤ :=
  (isFullSimplex_iff_card_and_affineSpan_eq_top.mp h).2

/-- Any configuration containing a full-dimensional simplex is full-dimensional. -/
theorem IsFullSimplex.isFullDim {A : J → (ι → ℝ)} {s : Finset J} (h : IsFullSimplex A s) :
    IsFullDim A := by
  rw [isFullDim_iff, eq_top_iff, ← h.affineSpan_eq_top]
  exact affineSpan_mono ℝ (Set.image_subset_range A s)

/-- Equivalence between `IsFullSimplex A s` and having cardinality `|\iota| + 1` with nonvanishing
normalized volume. -/
theorem isFullSimplex_iff_card_and_normalizedSimplexVolume_ne_zero {A : J → (ι → ℝ)}
    {s : Finset J} :
    IsFullSimplex A s ↔
      s.card = Fintype.card ι + 1 ∧ normalizedSimplexVolume A s ≠ 0 := by
  classical
  refine and_congr_right fun hc ↦ ?_
  have hcard_eq : Fintype.card (Option ι) = Fintype.card s := by simp [hc]
  let e : Option ι ≃ s := Fintype.equivOfCardEq hcard_eq
  let D : Matrix ι ι ℝ := Matrix.of fun i c ↦ A (e (some c)).1 i - A (e none).1 i
  rw [normalizedSimplexVolume_eq_abs_det A s e, abs_ne_zero,
    det_homogenizedMatrix_eq_det_sub A s e]
  have hind_equiv : AffineIndependent ℝ (fun j : s ↦ A j.1) ↔
      AffineIndependent ℝ (fun r : Option ι ↦ A (e r).1) :=
    (affineIndependent_equiv e).symm
  rw [hind_equiv, affineIndependent_iff_linearIndependent_vsub ℝ
    (fun r : Option ι ↦ A (e r).1) none]
  let eSome : ι ≃ {r : Option ι // r ≠ none} :=
    { toFun := fun c ↦ ⟨some c, Option.some_ne_none c⟩
      invFun := fun r ↦ Option.get r.1 (Option.isSome_iff_ne_none.mpr r.2)
      left_inv := fun c ↦ rfl
      right_inv := fun r ↦ Subtype.ext (Option.some_get _) }
  have hlin : LinearIndependent ℝ
      (fun r : {r : Option ι // r ≠ none} ↦ A (e r.1).1 -ᵥ A (e none).1) ↔
      LinearIndependent ℝ D.col := by
    refine (linearIndependent_equiv' eSome ?_).symm
    ext c i
    simp [eSome, D, Matrix.col_apply]
  rw [hlin]
  constructor
  · intro hcol hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsum : ∑ c : ι, v c • D.col c = 0 := by
      ext i
      simpa [D, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hv0 i
    exact hv_ne (funext fun c ↦ Fintype.linearIndependent_iff.mp hcol v hsum c)
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro v hv c
    have hmv : D *ᵥ v = 0 := by
      ext i
      simpa [D, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hv i
    have hv_zero : v = 0 := by
      by_contra hv_ne
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmv⟩)
    simp [hv_zero]

/-- Equivalence between `IsFullSimplex A s` and having cardinality `|\iota| + 1` with strictly
positive normalized volume. -/
theorem isFullSimplex_iff_card_and_normalizedSimplexVolume_pos {A : J → (ι → ℝ)} {s : Finset J} :
    IsFullSimplex A s ↔
      s.card = Fintype.card ι + 1 ∧ 0 < normalizedSimplexVolume A s := by
  rw [isFullSimplex_iff_card_and_normalizedSimplexVolume_ne_zero]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun hne ↦ lt_of_le_of_ne (normalizedSimplexVolume_nonneg A s) hne.symm, ne_of_gt⟩

/-- Every full-dimensional simplex has strictly positive normalized volume. -/
theorem IsFullSimplex.normalizedSimplexVolume_pos {A : J → (ι → ℝ)} {s : Finset J}
    (h : IsFullSimplex A s) : 0 < normalizedSimplexVolume A s :=
  (isFullSimplex_iff_card_and_normalizedSimplexVolume_pos.mp h).2

/-- Every full-dimensional simplex has nonzero normalized volume. -/
theorem IsFullSimplex.normalizedSimplexVolume_ne_zero {A : J → (ι → ℝ)} {s : Finset J}
    (h : IsFullSimplex A s) : normalizedSimplexVolume A s ≠ 0 :=
  h.normalizedSimplexVolume_pos.ne'

/-- A full-dimensional simplex is unimodular if its normalized volume equals `1`. -/
@[expose]
def IsUnimodularSimplex (A : J → (ι → ℝ)) (s : Finset J) : Prop :=
  IsFullSimplex A s ∧ normalizedSimplexVolume A s = 1

/-- Definitional unfolding of `PaperLib.PointConfiguration.IsUnimodularSimplex`. -/
theorem isUnimodularSimplex_def (A : J → (ι → ℝ)) (s : Finset J) :
    IsUnimodularSimplex A s = (IsFullSimplex A s ∧ normalizedSimplexVolume A s = 1) := rfl

lemma isUnimodularSimplex_iff {A : J → (ι → ℝ)} {s : Finset J} :
    IsUnimodularSimplex A s ↔ IsFullSimplex A s ∧ normalizedSimplexVolume A s = 1 := Iff.rfl

/-- Every unimodular simplex is a full-dimensional simplex. -/
theorem IsUnimodularSimplex.isFullSimplex {A : J → (ι → ℝ)} {s : Finset J}
    (h : IsUnimodularSimplex A s) : IsFullSimplex A s := h.1

/-- Normalized volume of a unimodular simplex equals `1`. -/
theorem IsUnimodularSimplex.normalizedSimplexVolume_eq_one {A : J → (ι → ℝ)} {s : Finset J}
    (h : IsUnimodularSimplex A s) : normalizedSimplexVolume A s = 1 := h.2

/-- Any configuration containing a unimodular simplex is full-dimensional. -/
theorem IsUnimodularSimplex.isFullDim {A : J → (ι → ℝ)} {s : Finset J}
    (h : IsUnimodularSimplex A s) : IsFullDim A :=
  h.1.isFullDim

/-- Characterization of unimodular simplices by cardinality and unit normalized volume alone. -/
theorem isUnimodularSimplex_iff_card_and_normalizedSimplexVolume_eq_one
    {A : J → (ι → ℝ)} {s : Finset J} :
    IsUnimodularSimplex A s ↔
      s.card = Fintype.card ι + 1 ∧ normalizedSimplexVolume A s = 1 := by
  rw [isUnimodularSimplex_iff, isFullSimplex_iff_card_and_normalizedSimplexVolume_pos]
  exact ⟨fun ⟨⟨hc, _⟩, hv⟩ ↦ ⟨hc, hv⟩, fun ⟨hc, hv⟩ ↦ ⟨⟨hc, hv ▸ zero_lt_one⟩, hv⟩⟩

/-- A finite collection `T : Finset (Finset J)` is a geometric triangulation of `A` if every
`s ∈ T` is a full-dimensional simplex, their simplex hulls cover `configHull A`, and any two
simplex hulls intersect in the simplex hull of their common vertex indices. -/
@[expose]
def IsTriangulation [DecidableEq J] (A : J → (ι → ℝ)) (T : Finset (Finset J)) : Prop :=
  (∀ s ∈ T, IsFullSimplex A s) ∧
    (⋃ s ∈ T, simplexHull A s) = configHull A ∧
    (∀ s₁ ∈ T, ∀ s₂ ∈ T, simplexHull A s₁ ∩ simplexHull A s₂ = simplexHull A (s₁ ∩ s₂))

/-- Definitional unfolding of `PaperLib.PointConfiguration.IsTriangulation`. -/
theorem isTriangulation_def [DecidableEq J] (A : J → (ι → ℝ)) (T : Finset (Finset J)) :
    IsTriangulation A T =
      ((∀ s ∈ T, IsFullSimplex A s) ∧
        (⋃ s ∈ T, simplexHull A s) = configHull A ∧
        (∀ s₁ ∈ T, ∀ s₂ ∈ T, simplexHull A s₁ ∩ simplexHull A s₂ = simplexHull A (s₁ ∩ s₂))) :=
  rfl

lemma isTriangulation_iff [DecidableEq J] {A : J → (ι → ℝ)} {T : Finset (Finset J)} :
    IsTriangulation A T ↔
      (∀ s ∈ T, IsFullSimplex A s) ∧
        (⋃ s ∈ T, simplexHull A s) = configHull A ∧
        (∀ s₁ ∈ T, ∀ s₂ ∈ T, simplexHull A s₁ ∩ simplexHull A s₂ = simplexHull A (s₁ ∩ s₂)) :=
  Iff.rfl

/-- Every facet of a triangulation is a full-dimensional simplex. -/
theorem IsTriangulation.isFullSimplex [DecidableEq J] {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    (hT : IsTriangulation A T) {s : Finset J} (hs : s ∈ T) : IsFullSimplex A s :=
  hT.1 s hs

/-- The union of simplex hulls of a triangulation equals `configHull A`. -/
theorem IsTriangulation.biUnion_simplexHull [DecidableEq J] {A : J → (ι → ℝ)}
    {T : Finset (Finset J)} (hT : IsTriangulation A T) :
    (⋃ s ∈ T, simplexHull A s) = configHull A :=
  hT.2.1

/-- Face-to-face intersection identity of a triangulation. -/
theorem IsTriangulation.simplexHull_inter [DecidableEq J] {A : J → (ι → ℝ)}
    {T : Finset (Finset J)} (hT : IsTriangulation A T) {s₁ s₂ : Finset J}
    (hs₁ : s₁ ∈ T) (hs₂ : s₂ ∈ T) :
    simplexHull A s₁ ∩ simplexHull A s₂ = simplexHull A (s₁ ∩ s₂) :=
  hT.2.2 s₁ hs₁ s₂ hs₂

/-- A triangulation `T` of `A` is unimodular if every simplex in `T` has normalized volume `1`. -/
@[expose]
def IsUnimodularTriangulation [DecidableEq J] (A : J → (ι → ℝ)) (T : Finset (Finset J)) : Prop :=
  IsTriangulation A T ∧ ∀ s ∈ T, normalizedSimplexVolume A s = 1

/-- Definitional unfolding of `PaperLib.PointConfiguration.IsUnimodularTriangulation`. -/
theorem isUnimodularTriangulation_def [DecidableEq J] (A : J → (ι → ℝ)) (T : Finset (Finset J)) :
    IsUnimodularTriangulation A T =
      (IsTriangulation A T ∧ ∀ s ∈ T, normalizedSimplexVolume A s = 1) := rfl

lemma isUnimodularTriangulation_iff [DecidableEq J] {A : J → (ι → ℝ)} {T : Finset (Finset J)} :
    IsUnimodularTriangulation A T ↔
      IsTriangulation A T ∧ ∀ s ∈ T, normalizedSimplexVolume A s = 1 := Iff.rfl

/-- Every unimodular triangulation is a triangulation. -/
theorem IsUnimodularTriangulation.isTriangulation [DecidableEq J] {A : J → (ι → ℝ)}
    {T : Finset (Finset J)} (hT : IsUnimodularTriangulation A T) : IsTriangulation A T :=
  hT.1

/-- Every simplex of a unimodular triangulation is a unimodular simplex. -/
theorem IsUnimodularTriangulation.isUnimodularSimplex [DecidableEq J] {A : J → (ι → ℝ)}
    {T : Finset (Finset J)} (hT : IsUnimodularTriangulation A T) {s : Finset J} (hs : s ∈ T) :
    IsUnimodularSimplex A s :=
  ⟨hT.1.isFullSimplex hs, hT.2 s hs⟩

/-- Every triangulation of a full-dimensional configuration is nonempty. -/
theorem IsTriangulation.nonempty_of_isFullDim [DecidableEq J] {A : J → (ι → ℝ)}
    {T : Finset (Finset J)} (hA : IsFullDim A) (hT : IsTriangulation A T) : T.Nonempty := by
  obtain ⟨j₀⟩ := hA.nonempty
  have hmem : A j₀ ∈ ⋃ s ∈ T, simplexHull A s := by
    rw [hT.biUnion_simplexHull]
    exact apply_mem_configHull A j₀
  rcases Set.mem_iUnion₂.mp hmem with ⟨s, hs, _⟩
  exact ⟨s, hs⟩

/-- If `A` is injective and every point `A j` is an extreme point of `configHull A`, then every
index `j : J` belongs to at least one simplex of any triangulation `T` of `A`. -/
theorem IsTriangulation.exists_mem_of_extremePoints [DecidableEq J] {A : J → (ι → ℝ)}
    {T : Finset (Finset J)} (hinj : Function.Injective A)
    (hext : ∀ j, A j ∈ (configHull A).extremePoints ℝ) (hT : IsTriangulation A T) (j : J) :
    ∃ s ∈ T, j ∈ s := by
  have hmem : A j ∈ ⋃ s ∈ T, simplexHull A s := by
    rw [hT.biUnion_simplexHull]
    exact apply_mem_configHull A j
  rcases Set.mem_iUnion₂.mp hmem with ⟨s, hs, hjs⟩
  have hext_s : A j ∈ (simplexHull A s).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset (simplexHull_subset_configHull A s)
      ⟨hjs, hext j⟩
  rcases extremePoints_convexHull_subset hext_s with ⟨j', hj', heq⟩
  exact ⟨s, hs, hinj heq ▸ hj'⟩

/-- If `A` is injective and every point `A j` is an extreme point of `configHull A`, then the union
of vertices across any triangulation `T` of `A` is `Finset.univ`. -/
theorem IsTriangulation.biUnion_eq_univ_of_extremePoints [Fintype J] [DecidableEq J]
    {A : J → (ι → ℝ)} {T : Finset (Finset J)} (hinj : Function.Injective A)
    (hext : ∀ j, A j ∈ (configHull A).extremePoints ℝ) (hT : IsTriangulation A T) :
    T.biUnion id = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact hT.exists_mem_of_extremePoints hinj hext j

/-- **Normalized Volume Additivity**: the sum of normalized volumes of the simplices in any
triangulation `T` of `A` equals `normalizedVolume A`. -/
theorem sum_normalizedSimplexVolume_eq [DecidableEq J] {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    (hT : IsTriangulation A T) :
    ∑ s ∈ T, normalizedSimplexVolume A s = normalizedVolume A := by
  have hdisj : Set.Pairwise (T : Set (Finset J)) (AEDisjoint volume on simplexHull A) := by
    intro s₁ hs₁ s₂ hs₂ hne
    change volume (simplexHull A s₁ ∩ simplexHull A s₂) = 0
    rw [hT.simplexHull_inter hs₁ hs₂]
    have hcard₁ := (hT.isFullSimplex hs₁).card_eq
    have hcard₂ := (hT.isFullSimplex hs₂).card_eq
    have hcard_inter : (s₁ ∩ s₂).card ≤ Fintype.card ι := by
      by_contra hgt
      have hle : s₁.card ≤ (s₁ ∩ s₂).card := by omega
      have heq₁ : s₁ ∩ s₂ = s₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
      have hsub : s₁ ⊆ s₂ := heq₁ ▸ Finset.inter_subset_right
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    exact volume_simplexHull_eq_zero_of_card_le A hcard_inter
  have hmeas : ∀ s ∈ T, NullMeasurableSet (simplexHull A s) volume :=
    fun s _ ↦ (convex_simplexHull A s).nullMeasurableSet volume
  have hfin : ∀ s ∈ T, volume (simplexHull A s) ≠ ⊤ :=
    fun s _ ↦ (isCompact_simplexHull A s).measure_lt_top.ne
  have hreal := measureReal_biUnion_finset₀ hdisj hmeas hfin
  rw [hT.biUnion_simplexHull] at hreal
  simp_rw [normalizedSimplexVolume_def, normalizedVolume_def, ← Finset.mul_sum, hreal]

/-- Every unimodular triangulation of `A` consists of `normalizedVolume A` simplices. -/
theorem card_eq_normalizedVolume_of_isUnimodularTriangulation [DecidableEq J]
    {A : J → (ι → ℝ)} {T : Finset (Finset J)} (hT : IsUnimodularTriangulation A T) :
    (T.card : ℝ) = normalizedVolume A := by
  rw [← sum_normalizedSimplexVolume_eq hT.isTriangulation]
  calc
    (T.card : ℝ) = ∑ _s ∈ T, (1 : ℝ) := by simp
    _ = ∑ s ∈ T, normalizedSimplexVolume A s :=
        Finset.sum_congr rfl fun s hs ↦ (hT.2 s hs).symm

end Triangulations

/-! ### 4. Simplicial Complex Operations & Dual Graph -/

section SimplicialComplex

variable {J ι : Type*}

/-- Downward-closed face complex generated by a finite family of simplices `T`. -/
def faceComplex [DecidableEq J] (T : Finset (Finset J)) : Finset (Finset J) :=
  T.biUnion Finset.powerset

/-- Definitional unfolding of `PaperLib.PointConfiguration.faceComplex`. -/
theorem faceComplex_def [DecidableEq J] (T : Finset (Finset J)) :
    faceComplex T = T.biUnion Finset.powerset := by rfl

@[simp, grind =]
lemma mem_faceComplex [DecidableEq J] {T : Finset (Finset J)} {σ : Finset J} :
    σ ∈ faceComplex T ↔ ∃ s ∈ T, σ ⊆ s := by
  simp [faceComplex]

/-- Every simplex of `T` belongs to `faceComplex T`. -/
theorem subset_faceComplex [DecidableEq J] (T : Finset (Finset J)) : T ⊆ faceComplex T :=
  fun s hs ↦ mem_faceComplex.mpr ⟨s, hs, Finset.Subset.rfl⟩

/-- Downward closure of `faceComplex T`. -/
theorem mem_faceComplex_of_subset [DecidableEq J] {T : Finset (Finset J)} {τ σ : Finset J}
    (hσ : σ ∈ faceComplex T) (h : τ ⊆ σ) : τ ∈ faceComplex T := by
  rcases mem_faceComplex.mp hσ with ⟨s, hs, hσs⟩
  exact mem_faceComplex.mpr ⟨s, hs, h.trans hσs⟩

/-- Simplicial link $\mathrm{link}_T(\tau) = \{\eta \in \Delta(T) \mid \tau \cap \eta = \emptyset,\;
\tau \cup \eta \in \Delta(T)\}$. -/
def simplicialLink [DecidableEq J] (T : Finset (Finset J)) (τ : Finset J) : Finset (Finset J) :=
  (faceComplex T).filter fun η ↦ Disjoint τ η ∧ τ ∪ η ∈ faceComplex T

/-- Definitional unfolding of `PaperLib.PointConfiguration.simplicialLink`. -/
theorem simplicialLink_def [DecidableEq J] (T : Finset (Finset J)) (τ : Finset J) :
    simplicialLink T τ =
      (faceComplex T).filter fun η ↦ Disjoint τ η ∧ τ ∪ η ∈ faceComplex T := by rfl

@[simp, grind =]
lemma mem_link [DecidableEq J] {T : Finset (Finset J)} {τ η : Finset J} :
    η ∈ simplicialLink T τ ↔ Disjoint τ η ∧ τ ∪ η ∈ faceComplex T := by
  simp only [simplicialLink, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_faceComplex_of_subset h.2 Finset.subset_union_right, h⟩⟩

/-- Maximal simplices of the link of `τ` in `T`, obtained as `{s \ τ | s ∈ T, τ ⊆ s}`. -/
def maxLink [DecidableEq J] (T : Finset (Finset J)) (τ : Finset J) : Finset (Finset J) :=
  (T.filter (τ ⊆ ·)).image (· \ τ)

/-- Definitional unfolding of `PaperLib.PointConfiguration.maxLink`. -/
theorem maxLink_def [DecidableEq J] (T : Finset (Finset J)) (τ : Finset J) :
    maxLink T τ = (T.filter (τ ⊆ ·)).image (· \ τ) := by rfl

@[simp, grind =]
lemma mem_maxLink [DecidableEq J] {T : Finset (Finset J)} {τ η : Finset J} :
    η ∈ maxLink T τ ↔ ∃ s ∈ T, τ ⊆ s ∧ s \ τ = η := by
  simp [maxLink, and_assoc]

/-- The face complex generated by `maxLink T τ` coincides with `simplicialLink T τ`. -/
theorem faceComplex_maxLink [DecidableEq J] (T : Finset (Finset J)) (τ : Finset J) :
    faceComplex (maxLink T τ) = simplicialLink T τ := by
  ext η
  simp only [mem_faceComplex, mem_maxLink, mem_link]
  constructor
  · rintro ⟨_, ⟨s, hsT, hτs, rfl⟩, hη⟩
    refine ⟨Finset.disjoint_left.mpr fun x hxτ hxη ↦ (Finset.mem_sdiff.mp (hη hxη)).2 hxτ,
      s, hsT, Finset.union_subset hτs (hη.trans Finset.sdiff_subset)⟩
  · rintro ⟨hdisj, s, hsT, hsub⟩
    refine ⟨s \ τ, ⟨s, hsT, Finset.subset_union_left.trans hsub, rfl⟩, ?_⟩
    intro x hxη
    exact Finset.mem_sdiff.mpr
      ⟨hsub (Finset.mem_union_right τ hxη), Finset.disjoint_right.mp hdisj hxη⟩

/-- Simplicial join $\{a \cup b \mid a \in S_1,\; b \in S_2\}$ of two families of subsets. -/
def join [DecidableEq J] (S₁ S₂ : Finset (Finset J)) : Finset (Finset J) :=
  S₁.biUnion fun a ↦ S₂.image (a ∪ ·)

/-- Definitional unfolding of `PaperLib.PointConfiguration.join`. -/
theorem join_def [DecidableEq J] (S₁ S₂ : Finset (Finset J)) :
    join S₁ S₂ = S₁.biUnion fun a ↦ S₂.image (a ∪ ·) := by rfl

@[simp, grind =]
lemma mem_join [DecidableEq J] {S₁ S₂ : Finset (Finset J)} {σ : Finset J} :
    σ ∈ join S₁ S₂ ↔ ∃ a ∈ S₁, ∃ b ∈ S₂, a ∪ b = σ := by
  simp [join]

/-- Commutativity of `PaperLib.PointConfiguration.join`. -/
theorem join_comm [DecidableEq J] (S₁ S₂ : Finset (Finset J)) :
    join S₁ S₂ = join S₂ S₁ := by
  ext σ
  simp only [mem_join]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, Finset.union_comm b a ▸ h⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, Finset.union_comm a b ▸ h⟩⟩

/-- Dual ridge graph of a family of simplices `T` for a configuration `A : J → (ι → ℝ)`: two
distinct simplices in `T` are adjacent when they share exactly `Fintype.card ι` vertices. -/
def dualGraph [DecidableEq J] [Fintype ι] (_A : J → (ι → ℝ)) (T : Finset (Finset J)) :
    SimpleGraph {s // s ∈ T} where
  Adj σ₁ σ₂ := σ₁ ≠ σ₂ ∧ (σ₁.1 ∩ σ₂.1).card = Fintype.card ι
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `PaperLib.PointConfiguration.dualGraph`. -/
@[simp, grind =]
lemma dualGraph_adj [DecidableEq J] [Fintype ι] {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    {σ₁ σ₂ : {s // s ∈ T}} :
    (dualGraph A T).Adj σ₁ σ₂ ↔ σ₁ ≠ σ₂ ∧ (σ₁.1 ∩ σ₂.1).card = Fintype.card ι := Iff.rfl

end SimplicialComplex

/-! ### 5. Concrete Witness: Unit Square on `Bool × Bool` -/

section UnitSquare

/-- Point configuration of the 2-dimensional unit square $[0, 1]^2$, indexed by `Bool × Bool`. -/
@[expose]
def unitSquareConfig (p : Bool × Bool) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then (if p.1 then 1 else 0) else (if p.2 then 1 else 0)

/-- Definitional unfolding of `PaperLib.PointConfiguration.unitSquareConfig`. -/
theorem unitSquareConfig_def (p : Bool × Bool) :
    unitSquareConfig p =
      fun i ↦ if i = 0 then (if p.1 then 1 else 0) else (if p.2 then 1 else 0) := rfl

@[simp, grind =]
lemma unitSquareConfig_apply_zero (p : Bool × Bool) :
    unitSquareConfig p 0 = if p.1 then 1 else 0 := rfl

@[simp, grind =]
lemma unitSquareConfig_apply_one (p : Bool × Bool) :
    unitSquareConfig p 1 = if p.2 then 1 else 0 := rfl

/-- Diagonal triangulation of `unitSquareConfig` along $x_0 = x_1$. -/
@[expose]
def unitSquareTriangDiag : Finset (Finset (Bool × Bool)) :=
  {{(false, false), (true, false), (true, true)},
    {(false, false), (false, true), (true, true)}}

/-- Definitional unfolding of `PaperLib.PointConfiguration.unitSquareTriangDiag`. -/
theorem unitSquareTriangDiag_def :
    unitSquareTriangDiag =
      {{(false, false), (true, false), (true, true)},
        {(false, false), (false, true), (true, true)}} := rfl

/-- Anti-diagonal triangulation of `unitSquareConfig` along $x_0 + x_1 = 1$. -/
@[expose]
def unitSquareTriangAntiDiag : Finset (Finset (Bool × Bool)) :=
  {{(false, false), (true, false), (false, true)},
    {(true, false), (false, true), (true, true)}}

/-- Definitional unfolding of `PaperLib.PointConfiguration.unitSquareTriangAntiDiag`. -/
theorem unitSquareTriangAntiDiag_def :
    unitSquareTriangAntiDiag =
      {{(false, false), (true, false), (false, true)},
        {(true, false), (false, true), (true, true)}} := rfl

/-- The two triangulations of the unit square are distinct. -/
theorem unitSquareTriangDiag_ne_unitSquareTriangAntiDiag :
    unitSquareTriangDiag ≠ unitSquareTriangAntiDiag := by
  decide

private lemma isUnimodularSimplex_unitSquare_of_triple
    (p₀ p₁ p₂ : Bool × Bool) (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (hdet : |(unitSquareConfig p₁ 0 - unitSquareConfig p₀ 0) *
        (unitSquareConfig p₂ 1 - unitSquareConfig p₀ 1) -
      (unitSquareConfig p₂ 0 - unitSquareConfig p₀ 0) *
        (unitSquareConfig p₁ 1 - unitSquareConfig p₀ 1)| = 1) :
    IsUnimodularSimplex unitSquareConfig {p₀, p₁, p₂} := by
  let s : Finset (Bool × Bool) := {p₀, p₁, p₂}
  have hc : s.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h12]
    · simp [h01, h02]
  rw [isUnimodularSimplex_iff_card_and_normalizedSimplexVolume_eq_one]
  refine ⟨by simpa using hc, ?_⟩
  let f : Option (Fin 2) → s := fun r ↦
    match r with
    | none => ⟨p₀, by simp [s]⟩
    | some 0 => ⟨p₁, by simp [s]⟩
    | some 1 => ⟨p₂, by simp [s]⟩
  have hfinj : Function.Injective f := by
    intro r₁ r₂ h
    have hv : (f r₁).1 = (f r₂).1 := congrArg Subtype.val h
    rcases r₁ with _ | i₁ <;> rcases r₂ with _ | i₂
    · rfl
    · fin_cases i₂ <;> simp [f, h01, h02] at hv
    · fin_cases i₁ <;> simp [f, h01.symm, h02.symm] at hv
    · fin_cases i₁ <;> fin_cases i₂ <;> simp [f, h12, h12.symm] at hv ⊢
  let e : Option (Fin 2) ≃ s :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by simp [hc]⟩)
  rw [normalizedSimplexVolume_eq_abs_det unitSquareConfig s e,
    det_homogenizedMatrix_eq_det_sub unitSquareConfig s e, Matrix.det_fin_two]
  simpa [e, f] using hdet

private lemma configHull_unitSquareConfig :
    configHull unitSquareConfig = Set.Icc (0 : Fin 2 → ℝ) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ (convex_Icc 0 1)
    rintro _ ⟨⟨b₁, b₂⟩, rfl⟩
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i <;> cases b₁ <;> cases b₂ <;> norm_num
  · intro x ⟨hx0, hx1⟩
    have hx0_0 : 0 ≤ x 0 := hx0 0
    have hx1_0 : 0 ≤ x 1 := hx0 1
    have hx0_1 : x 0 ≤ 1 := hx1 0
    have hx1_1 : x 1 ≤ 1 := hx1 1
    rw [mem_configHull_iff]
    refine ⟨fun p ↦ (if p.1 then x 0 else 1 - x 0) * (if p.2 then x 1 else 1 - x 1),
      fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> simp <;> nlinarith, ?_, ?_⟩
    · simp [Fintype.sum_prod_type]
      ring
    · ext i
      fin_cases i <;> simp [Fintype.sum_prod_type] <;> ring

/-- `unitSquareTriangDiag` is a unimodular triangulation of `unitSquareConfig`. -/
theorem isUnimodularTriangulation_unitSquareTriangDiag :
    IsUnimodularTriangulation unitSquareConfig unitSquareTriangDiag := by
  let Δ₁ : Finset (Bool × Bool) := {(false, false), (true, false), (true, true)}
  let Δ₂ : Finset (Bool × Bool) := {(false, false), (false, true), (true, true)}
  have hu₁ : IsUnimodularSimplex unitSquareConfig Δ₁ :=
    isUnimodularSimplex_unitSquare_of_triple (false, false) (true, false) (true, true)
      (by decide) (by decide) (by decide) (by norm_num)
  have hu₂ : IsUnimodularSimplex unitSquareConfig Δ₂ :=
    isUnimodularSimplex_unitSquare_of_triple (false, false) (false, true) (true, true)
      (by decide) (by decide) (by decide) (by norm_num)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    simp only [unitSquareTriangDiag_def, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact hu₁.isFullSimplex
    · exact hu₂.isFullSimplex
  · refine Set.Subset.antisymm
      (Set.iUnion₂_subset fun s _ ↦ simplexHull_subset_configHull unitSquareConfig s) ?_
    rw [configHull_unitSquareConfig]
    intro x ⟨hx0, hx1⟩
    have hx0_0 : 0 ≤ x 0 := hx0 0
    have hx1_0 : 0 ≤ x 1 := hx0 1
    have hx0_1 : x 0 ≤ 1 := hx1 0
    have hx1_1 : x 1 ≤ 1 := hx1 1
    simp only [unitSquareTriangDiag_def, Finset.mem_insert, Finset.mem_singleton,
      Set.iUnion_iUnion_eq_or_left, Set.iUnion_iUnion_eq_left, Set.mem_union]
    rcases le_total (x 1) (x 0) with hle | hle
    · left
      rw [mem_simplexHull_iff_fintype]
      refine ⟨fun p ↦ match p with
        | (false, false) => 1 - x 0
        | (true, false) => x 0 - x 1
        | (false, true) => 0
        | (true, true) => x 1,
        fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> linarith,
        fun ⟨b₁, b₂⟩ hb ↦ by cases b₁ <;> cases b₂ <;> simp at hb ⊢,
        by simp [Fintype.sum_prod_type],
        by ext i; fin_cases i <;> simp [Fintype.sum_prod_type]⟩
    · right
      rw [mem_simplexHull_iff_fintype]
      refine ⟨fun p ↦ match p with
        | (false, false) => 1 - x 1
        | (true, false) => 0
        | (false, true) => x 1 - x 0
        | (true, true) => x 0,
        fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> linarith,
        fun ⟨b₁, b₂⟩ hb ↦ by cases b₁ <;> cases b₂ <;> simp at hb ⊢,
        by simp [Fintype.sum_prod_type],
        by ext i; fin_cases i <;> simp [Fintype.sum_prod_type]⟩
  · have hinter_pair :
        simplexHull unitSquareConfig Δ₁ ∩ simplexHull unitSquareConfig Δ₂ ⊆
          simplexHull unitSquareConfig (Δ₁ ∩ Δ₂) := by
      rintro x ⟨hx₁, hx₂⟩
      rw [mem_simplexHull_iff_fintype] at hx₁ hx₂ ⊢
      rcases hx₁ with ⟨w₁, hw₁0, hw₁s, hw₁1, rfl⟩
      rcases hx₂ with ⟨w₂, hw₂0, hw₂s, _, hw₂eq⟩
      have hw₁_ft : w₁ (false, true) = 0 := hw₁s (false, true) (by decide)
      have hw₂_tf : w₂ (true, false) = 0 := hw₂s (true, false) (by decide)
      have hc0 := congrFun hw₂eq 0
      have hc1 := congrFun hw₂eq 1
      simp [Fintype.sum_prod_type, hw₁_ft, hw₂_tf] at hc0 hc1
      have hw₁_tf : w₁ (true, false) = 0 := by
        linarith [hw₁0 (true, false), hw₂0 (false, true)]
      refine ⟨w₁, hw₁0, ?_, hw₁1, rfl⟩
      rintro ⟨b₁, b₂⟩ hb
      cases b₁ <;> cases b₂
      · exfalso; exact hb (by decide)
      · exact hw₁_ft
      · exact hw₁_tf
      · exfalso; exact hb (by decide)
    intro s₁ hs₁ s₂ hs₂
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (simplexHull_mono _ Finset.inter_subset_left)
        (simplexHull_mono _ Finset.inter_subset_right))
    simp only [unitSquareTriangDiag_def, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · simp
    · exact hinter_pair
    · rw [Set.inter_comm, Finset.inter_comm]; exact hinter_pair
    · simp
  · intro s hs
    simp only [unitSquareTriangDiag_def, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact hu₁.normalizedSimplexVolume_eq_one
    · exact hu₂.normalizedSimplexVolume_eq_one

/-- `unitSquareTriangAntiDiag` is a unimodular triangulation of `unitSquareConfig`. -/
theorem isUnimodularTriangulation_unitSquareTriangAntiDiag :
    IsUnimodularTriangulation unitSquareConfig unitSquareTriangAntiDiag := by
  let Δ₃ : Finset (Bool × Bool) := {(false, false), (true, false), (false, true)}
  let Δ₄ : Finset (Bool × Bool) := {(true, false), (false, true), (true, true)}
  have hu₃ : IsUnimodularSimplex unitSquareConfig Δ₃ :=
    isUnimodularSimplex_unitSquare_of_triple (false, false) (true, false) (false, true)
      (by decide) (by decide) (by decide) (by norm_num)
  have hu₄ : IsUnimodularSimplex unitSquareConfig Δ₄ :=
    isUnimodularSimplex_unitSquare_of_triple (true, false) (false, true) (true, true)
      (by decide) (by decide) (by decide) (by norm_num)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    simp only [unitSquareTriangAntiDiag_def, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact hu₃.isFullSimplex
    · exact hu₄.isFullSimplex
  · refine Set.Subset.antisymm
      (Set.iUnion₂_subset fun s _ ↦ simplexHull_subset_configHull unitSquareConfig s) ?_
    rw [configHull_unitSquareConfig]
    intro x ⟨hx0, hx1⟩
    have hx0_0 : 0 ≤ x 0 := hx0 0
    have hx1_0 : 0 ≤ x 1 := hx0 1
    have hx0_1 : x 0 ≤ 1 := hx1 0
    have hx1_1 : x 1 ≤ 1 := hx1 1
    simp only [unitSquareTriangAntiDiag_def, Finset.mem_insert, Finset.mem_singleton,
      Set.iUnion_iUnion_eq_or_left, Set.iUnion_iUnion_eq_left, Set.mem_union]
    rcases le_total (x 0 + x 1) 1 with hle | hle
    · left
      rw [mem_simplexHull_iff_fintype]
      refine ⟨fun p ↦ match p with
        | (false, false) => 1 - x 0 - x 1
        | (true, false) => x 0
        | (false, true) => x 1
        | (true, true) => 0,
        fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> linarith,
        fun ⟨b₁, b₂⟩ hb ↦ by cases b₁ <;> cases b₂ <;> simp at hb ⊢,
        by simp [Fintype.sum_prod_type],
        by ext i; fin_cases i <;> simp [Fintype.sum_prod_type]⟩
    · right
      rw [mem_simplexHull_iff_fintype]
      refine ⟨fun p ↦ match p with
        | (false, false) => 0
        | (true, false) => 1 - x 1
        | (false, true) => 1 - x 0
        | (true, true) => x 0 + x 1 - 1,
        fun ⟨b₁, b₂⟩ ↦ by cases b₁ <;> cases b₂ <;> linarith,
        fun ⟨b₁, b₂⟩ hb ↦ by cases b₁ <;> cases b₂ <;> simp at hb ⊢,
        by simp [Fintype.sum_prod_type],
        by ext i; fin_cases i <;> simp [Fintype.sum_prod_type]⟩
  · have hinter_pair :
        simplexHull unitSquareConfig Δ₃ ∩ simplexHull unitSquareConfig Δ₄ ⊆
          simplexHull unitSquareConfig (Δ₃ ∩ Δ₄) := by
      rintro x ⟨hx₃, hx₄⟩
      rw [mem_simplexHull_iff_fintype] at hx₃ hx₄ ⊢
      rcases hx₃ with ⟨w₃, hw₃0, hw₃s, hw₃1, rfl⟩
      rcases hx₄ with ⟨w₄, hw₄0, hw₄s, hw₄1, hw₄eq⟩
      have hw₃_tt : w₃ (true, true) = 0 := hw₃s (true, true) (by decide)
      have hw₄_ff : w₄ (false, false) = 0 := hw₄s (false, false) (by decide)
      have hc0 := congrFun hw₄eq 0
      have hc1 := congrFun hw₄eq 1
      simp [Fintype.sum_prod_type, hw₃_tt, hw₄_ff] at hw₃1 hw₄1 hc0 hc1
      have hw₃_ff : w₃ (false, false) = 0 := by
        linarith [hw₃0 (false, false), hw₄0 (true, true)]
      refine ⟨w₃, hw₃0, ?_, by simp [Fintype.sum_prod_type, hw₃_tt]; linarith, rfl⟩
      rintro ⟨b₁, b₂⟩ hb
      cases b₁ <;> cases b₂
      · exact hw₃_ff
      · exfalso; exact hb (by decide)
      · exfalso; exact hb (by decide)
      · exact hw₃_tt
    intro s₁ hs₁ s₂ hs₂
    refine Set.Subset.antisymm ?_
      (Set.subset_inter (simplexHull_mono _ Finset.inter_subset_left)
        (simplexHull_mono _ Finset.inter_subset_right))
    simp only [unitSquareTriangAntiDiag_def, Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · simp
    · exact hinter_pair
    · rw [Set.inter_comm, Finset.inter_comm]; exact hinter_pair
    · simp
  · intro s hs
    simp only [unitSquareTriangAntiDiag_def, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact hu₃.normalizedSimplexVolume_eq_one
    · exact hu₄.normalizedSimplexVolume_eq_one

/-- `unitSquareConfig` is full-dimensional in `Fin 2 → ℝ`. -/
theorem isFullDim_unitSquareConfig : IsFullDim unitSquareConfig :=
  (isUnimodularTriangulation_unitSquareTriangDiag.isUnimodularSimplex
    (s := {(false, false), (true, false), (true, true)})
    (by simp [unitSquareTriangDiag])).isFullDim

/-- The normalized volume of `unitSquareConfig` equals `2`. -/
theorem normalizedVolume_unitSquareConfig : normalizedVolume unitSquareConfig = 2 := by
  rw [← card_eq_normalizedVolume_of_isUnimodularTriangulation
    isUnimodularTriangulation_unitSquareTriangDiag]
  have hcard : unitSquareTriangDiag.card = 2 := by decide
  simp [hcard]

end UnitSquare

end PaperLib.PointConfiguration
