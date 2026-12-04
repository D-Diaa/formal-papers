module

public import PaperLib.Geometry.Metric.NegativeType.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Basic

/-!
# Euclidean $S$-Embeddings, Schoenberg's Theorem, and Circumspheres

This module develops Euclidean $S$-embeddings of pseudo-metric spaces, Schoenberg's finite
$S$-embedding and affine independence characterization of $1$-negative type, the affine centroid
variance identity, uniqueness of affine-hull circumspheres, and the explicit Gram formula for
basis circumsphere centers in the `Metric` namespace:

1. **Euclidean $S$-embeddings**: `Metric.IsSEmbedding` ($\|\iota(x) - \iota(y)\| = \sqrt{d(x, y)}$),
   squared-norm characterization, injectivity on metric spaces, permanence under isometries,
   subspaces, and linear isometries, the zero-sum quadratic form identity
   `Metric.IsSEmbedding.finset_sum_dist_eq_neg_two_norm_sq`, and $1$-negative type
   `Metric.IsSEmbedding.isPNegativeType_one`.
2. **Schoenberg's finite $S$-embedding and affine independence theorems**: the Gromov matrix
   `Metric.gromovMatrix`, positive semidefiniteness under $1$-negative type
   `Metric.IsPNegativeType.posSemidef_gromovMatrix`, finite $S$-embeddability into
   `EuclideanSpace ℝ (Fin (Fintype.card X))` (`Metric.isPNegativeType_one_iff_exists_isSEmbedding`),
   and equivalence of strict $1$-negative type with affine independence
   (`Metric.IsSEmbedding.isStrictPNegativeType_iff_affineIndependent`).
3. **Affine centroid variance**: weighted variance-energy identity
   `Metric.sum_norm_sub_sq_eq_weighted_add_energy` and its $S$-embedding potential specialization
   `Metric.IsSEmbedding.sum_dist_eq_norm_sub_centroid_sq_add_half_energy`.
4. **Affine-hull circumsphere uniqueness**: subsingleton uniqueness
   `Metric.affineSpan_sphere_subsingleton` and `Metric.affineSpan_sphere_eq_of_mem` for spheres
   containing a subset of a real inner-product affine space with center in its affine hull.
5. **Gram formula for basis circumsphere centers**: invertibility of the Gram matrix for linearly
   independent families (`Metric.isUnit_gram_iff_linearIndependent`), comparison with
   $A^\mathsf{T} A$ in `EuclideanSpace` (`Metric.gram_eq_transpose_mul_of_euclideanSpace`), and the
   explicit center `Metric.basisSphereCenter` with equidistance and uniqueness
   (`Metric.dist_basisSphereCenter_eq_norm`, `Metric.norm_basisSphereCenter_sq_eq`,
   `Metric.existsUnique_basisSphereCenter`).
6. **Witnesses (under standard Lean axioms)**: $S$-embeddings of $\{0, 1\} \subseteq \mathbb{R}$ and
   the Hamming square
   $H_2 \subseteq \ell^1(\mathrm{Fin}\, 2)$, affine dependence of $H_2 \subseteq \mathbb{R}^2$, and
   the basis circumsphere of the standard orthonormal basis of $\mathbb{R}^2$.

## Main declarations

* `Metric.IsSEmbedding`, `Metric.isSEmbedding_def`, `Metric.isSEmbedding_iff`,
  `Metric.isSEmbedding_iff_norm_sq`, `Metric.IsSEmbedding.norm_sub`,
  `Metric.IsSEmbedding.norm_sub_sq`, `Metric.IsSEmbedding.dist_eq`,
  `Metric.IsSEmbedding.dist_sq_eq`, `Metric.IsSEmbedding.injective`,
  `Metric.IsSEmbedding.comp_isometry`, `Metric.IsSEmbedding.subtype`,
  `Metric.IsSEmbedding.comp_linearIsometry`,
  `Metric.IsSEmbedding.finset_sum_dist_eq_neg_two_norm_sq`,
  `Metric.IsSEmbedding.sum_dist_eq_neg_two_norm_sq`, `Metric.IsSEmbedding.isPNegativeType_one`.
* `Metric.gromovMatrix`, `Metric.gromovMatrix_def`, `Metric.gromovMatrix_apply`,
  `Metric.isSymm_gromovMatrix`, `Metric.isHermitian_gromovMatrix`,
  `Metric.IsPNegativeType.posSemidef_gromovMatrix`,
  `Metric.isPNegativeType_one_iff_exists_isSEmbedding`,
  `Metric.IsSEmbedding.isStrictPNegativeType_iff_affineIndependent`,
  `Metric.IsStrictPNegativeType.affineIndependent_of_isSEmbedding`.
* `Metric.sum_norm_sub_sq_eq_weighted_add_energy`,
  `Metric.fintype_sum_norm_sub_sq_eq_weighted_add_energy`,
  `Metric.IsSEmbedding.sum_dist_eq_norm_sub_centroid_sq_add_half_energy`.
* `Metric.affineSpan_sphere_subsingleton`, `Metric.affineSpan_sphere_eq_of_mem`.
* `Metric.isUnit_gram_iff_linearIndependent`, `Metric.gram_eq_transpose_mul_of_euclideanSpace`,
  `Metric.basisSphereCenter`, `Metric.basisSphereCenter_def`, `Metric.basisSphereCenter_mem_span`,
  `Metric.dist_basisSphereCenter_eq_norm`, `Metric.norm_basisSphereCenter_sub_eq_norm`,
  `Metric.norm_basisSphereCenter_sq_eq`, `Metric.existsUnique_basisSphereCenter`.
* `Metric.isSEmbedding_twoPoint_id`, `Metric.hammingSquareSEmbed`, `Metric.hammingSquareSEmbed_def`,
  `Metric.hammingSquareSEmbed_apply`, `Metric.isSEmbedding_hammingSquareSEmbed`,
  `Metric.not_affineIndependent_hammingSquareSEmbed`, `Metric.basisSphereCenter_basisFun_finTwo`,
  `Metric.norm_basisSphereCenter_basisFun_finTwo_sq`.
-/

public section

open Matrix
open scoped RealInnerProductSpace

namespace Metric

private lemma finset_sum_norm_sub_sq_eq_neg_two_norm_sq
    {ι V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : Finset ι) (u : ι → V) {ξ : ι → ℝ} (hξ : ∑ i ∈ s, ξ i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, ξ i * ξ j * ‖u i - u j‖ ^ 2 = -2 * ‖∑ i ∈ s, ξ i • u i‖ ^ 2 := by
  have h1 : ∑ i ∈ s, ∑ j ∈ s, ξ i * ξ j * ‖u i‖ ^ 2 = 0 := by
    have hsplit : ∑ i ∈ s, ∑ j ∈ s, ξ i * ξ j * ‖u i‖ ^ 2 =
        (∑ i ∈ s, ξ i * ‖u i‖ ^ 2) * (∑ j ∈ s, ξ j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hξ, mul_zero]
  have h2 : ∑ i ∈ s, ∑ j ∈ s, ξ i * ξ j * ‖u j‖ ^ 2 = 0 := by
    have hsplit : ∑ i ∈ s, ∑ j ∈ s, ξ i * ξ j * ‖u j‖ ^ 2 =
        (∑ i ∈ s, ξ i) * (∑ j ∈ s, ξ j * ‖u j‖ ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hξ, zero_mul]
  have h3 : ∑ i ∈ s, ∑ j ∈ s, ξ i * ξ j * ⟪u i, u j⟫ = ‖∑ i ∈ s, ξ i • u i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hexpand : ∑ i ∈ s, ∑ j ∈ s, ξ i * ξ j * ‖u i - u j‖ ^ 2 =
      (∑ i ∈ s, ∑ j ∈ s, ξ i * ξ j * ‖u i‖ ^ 2) -
        2 * (∑ i ∈ s, ∑ j ∈ s, ξ i * ξ j * ⟪u i, u j⟫) +
        (∑ i ∈ s, ∑ j ∈ s, ξ i * ξ j * ‖u j‖ ^ 2) := by
    simp_rw [norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) rfl
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand, h1, h2, h3]
  ring

/-! ### Euclidean $S$-Embeddings -/

section SEmbedding

/-- A map $\iota : X \to V$ from a pseudo-metric space $X$ into a real seminormed additive
commutative group $V$ is a **Euclidean $S$-embedding** if
$\|\iota(x) - \iota(y)\| = \sqrt{\mathrm{dist}(x, y)}$ for all $x, y \in X$. -/
def IsSEmbedding {X V : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup V]
    (ι : X → V) : Prop :=
  ∀ x y : X, ‖ι x - ι y‖ = √(dist x y)

/-- Definitional unfolding of `Metric.IsSEmbedding`. -/
theorem isSEmbedding_def {X V : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup V]
    (ι : X → V) :
    IsSEmbedding ι = ∀ x y : X, ‖ι x - ι y‖ = √(dist x y) := by rfl

/-- Characterization of `Metric.IsSEmbedding`. -/
@[simp, grind =]
theorem isSEmbedding_iff {X V : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup V]
    {ι : X → V} :
    IsSEmbedding ι ↔ ∀ x y : X, ‖ι x - ι y‖ = √(dist x y) := by rfl

/-- Characterization of `Metric.IsSEmbedding` via squared norms:
$\|\iota(x) - \iota(y)\|^2 = \mathrm{dist}(x, y)$ for all $x, y \in X$. -/
theorem isSEmbedding_iff_norm_sq {X V : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup V]
    {ι : X → V} :
    IsSEmbedding ι ↔ ∀ x y : X, ‖ι x - ι y‖ ^ 2 = dist x y := by
  rw [isSEmbedding_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [eq_comm, Real.sqrt_eq_iff_eq_sq dist_nonneg (norm_nonneg _), eq_comm]

/-- For an $S$-embedding $\iota : X \to V$,
$\|\iota(x) - \iota(y)\| = \sqrt{\mathrm{dist}(x, y)}$. -/
theorem IsSEmbedding.norm_sub {X V : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup V]
    {ι : X → V} (hι : IsSEmbedding ι) (x y : X) :
    ‖ι x - ι y‖ = √(dist x y) :=
  hι x y

/-- For an $S$-embedding $\iota : X \to V$, $\|\iota(x) - \iota(y)\|^2 = \mathrm{dist}(x, y)$. -/
theorem IsSEmbedding.norm_sub_sq {X V : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup V]
    {ι : X → V} (hι : IsSEmbedding ι) (x y : X) :
    ‖ι x - ι y‖ ^ 2 = dist x y :=
  isSEmbedding_iff_norm_sq.mp hι x y

/-- For an $S$-embedding $\iota : X \to V$, $\mathrm{dist}(\iota(x), \iota(y)) =
\sqrt{\mathrm{dist}(x, y)}$. -/
theorem IsSEmbedding.dist_eq {X V : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup V]
    {ι : X → V} (hι : IsSEmbedding ι) (x y : X) :
    dist (ι x) (ι y) = √(dist x y) := by
  rw [dist_eq_norm, hι.norm_sub]

/-- For an $S$-embedding $\iota : X \to V$, $\mathrm{dist}(\iota(x), \iota(y))^2 =
\mathrm{dist}(x, y)$. -/
theorem IsSEmbedding.dist_sq_eq {X V : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup V]
    {ι : X → V} (hι : IsSEmbedding ι) (x y : X) :
    dist (ι x) (ι y) ^ 2 = dist x y := by
  rw [dist_eq_norm, hι.norm_sub_sq]

/-- Every $S$-embedding from a metric space into a seminormed additive commutative group is
injective. -/
theorem IsSEmbedding.injective {X V : Type*} [MetricSpace X] [SeminormedAddCommGroup V]
    {ι : X → V} (hι : IsSEmbedding ι) :
    Function.Injective ι := by
  intro x y hxy
  have hdist : dist x y = 0 := by
    rw [← hι.dist_sq_eq x y, hxy, dist_self]
    norm_num
  exact dist_eq_zero.mp hdist

/-- Precomposing an $S$-embedding with an isometry yields an $S$-embedding. -/
theorem IsSEmbedding.comp_isometry {X Y V : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [SeminormedAddCommGroup V] {f : X → Y} (hf : Isometry f) {ι : Y → V}
    (hι : IsSEmbedding ι) :
    IsSEmbedding (ι ∘ f) :=
  fun x y ↦ by rw [Function.comp_apply, Function.comp_apply, hι.norm_sub, hf.dist_eq]

/-- Restricting an $S$-embedding to any subset $s \subseteq X$ yields an $S$-embedding. -/
theorem IsSEmbedding.subtype {X V : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup V]
    {ι : X → V} (hι : IsSEmbedding ι) (s : Set X) :
    IsSEmbedding (ι ∘ Subtype.val : s → V) :=
  hι.comp_isometry isometry_subtype_coe

/-- Postcomposing an $S$-embedding with a real linear isometry yields an $S$-embedding. -/
theorem IsSEmbedding.comp_linearIsometry {X V W : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {ι : X → V} (hι : IsSEmbedding ι) (f : V →ₗᵢ[ℝ] W) :
    IsSEmbedding (f ∘ ι) :=
  fun x y ↦ by
    rw [Function.comp_apply, Function.comp_apply, ← f.map_sub, f.norm_map, hι.norm_sub]

/-- Zero-sum quadratic form identity for an $S$-embedding into a real inner-product space on any
finite subset `s : Finset X`. -/
theorem IsSEmbedding.finset_sum_dist_eq_neg_two_norm_sq
    {X V : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : X → V} (hι : IsSEmbedding ι) {s : Finset X} {ξ : X → ℝ} (hξ : ∑ x ∈ s, ξ x = 0) :
    ∑ x ∈ s, ∑ y ∈ s, ξ x * ξ y * dist x y = -2 * ‖∑ x ∈ s, ξ x • ι x‖ ^ 2 := by
  simp_rw [← hι.norm_sub_sq]
  exact finset_sum_norm_sub_sq_eq_neg_two_norm_sq s ι hξ

/-- Zero-sum quadratic form identity for an $S$-embedding on a finite pseudo-metric space
`[Fintype X]`. -/
theorem IsSEmbedding.sum_dist_eq_neg_two_norm_sq
    {X V : Type*} [PseudoMetricSpace X] [Fintype X] [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : X → V} (hι : IsSEmbedding ι) {ξ : X → ℝ}
    (hξ : ∑ x : X, ξ x = 0) :
    ∑ x : X, ∑ y : X, ξ x * ξ y * dist x y = -2 * ‖∑ x : X, ξ x • ι x‖ ^ 2 :=
  hι.finset_sum_dist_eq_neg_two_norm_sq hξ

/-- Any pseudo-metric space admitting a Euclidean $S$-embedding into a real inner-product space
has $1$-negative type. -/
theorem IsSEmbedding.isPNegativeType_one
    {X V : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : X → V} (hι : IsSEmbedding ι) :
    IsPNegativeType X 1 := by
  rw [isPNegativeType_one_iff, TauCeti.isConditionallyNegDef_iff]
  refine ⟨fun x y ↦ dist_comm x y, fun n x c hc ↦ ?_⟩
  have hrew : (∑ i : Fin n, ∑ j : Fin n, c i * c j * dist (x i) (x j)) =
      ∑ i : Fin n, ∑ j : Fin n, c i * c j * ‖ι (x i) - ι (x j)‖ ^ 2 := by
    simp_rw [hι.norm_sub_sq]
  rw [hrew, finset_sum_norm_sub_sq_eq_neg_two_norm_sq Finset.univ (fun i ↦ ι (x i)) hc]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

end SEmbedding

/-! ### Schoenberg's Finite $S$-Embedding and Affine Independence Theorems -/

section Schoenberg

/-- The **Gromov matrix** of a pseudo-metric space $X$ based at $x_0 \in X$, with entries
$G(x, y) = \frac{1}{2}(\mathrm{dist}(x, x_0) + \mathrm{dist}(y, x_0) - \mathrm{dist}(x, y))$. -/
noncomputable def gromovMatrix {X : Type*} [PseudoMetricSpace X] (x₀ : X) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ (1 / 2 : ℝ) * (dist x x₀ + dist y x₀ - dist x y)

/-- Definitional unfolding of `Metric.gromovMatrix`. -/
theorem gromovMatrix_def {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    gromovMatrix x₀ = Matrix.of fun x y ↦ (1 / 2 : ℝ) * (dist x x₀ + dist y x₀ - dist x y) := by
  rfl

/-- Entrywise evaluation of `Metric.gromovMatrix`. -/
@[simp, grind =]
theorem gromovMatrix_apply {X : Type*} [PseudoMetricSpace X] (x₀ x y : X) :
    gromovMatrix x₀ x y = (1 / 2 : ℝ) * (dist x x₀ + dist y x₀ - dist x y) := by rfl

/-- The Gromov matrix `Metric.gromovMatrix x₀` is symmetric. -/
theorem isSymm_gromovMatrix {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    (gromovMatrix x₀).IsSymm :=
  Matrix.ext fun x y ↦ by simp [gromovMatrix_apply, dist_comm, add_comm]

/-- The Gromov matrix `Metric.gromovMatrix x₀` is Hermitian. -/
theorem isHermitian_gromovMatrix {X : Type*} [PseudoMetricSpace X] (x₀ : X) :
    (gromovMatrix x₀).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_gromovMatrix x₀

/-- If a finite pseudo-metric space $X$ has $1$-negative type, then its Gromov matrix based at
any $x_0 \in X$ is positive semidefinite. -/
theorem IsPNegativeType.posSemidef_gromovMatrix {X : Type*} [PseudoMetricSpace X] [Finite X]
    (h : IsPNegativeType X 1) (x₀ : X) :
    (gromovMatrix x₀).PosSemidef := by
  have := Fintype.ofFinite X
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_gromovMatrix x₀) fun c ↦ ?_
  let y : Option X → X := Option.elim' x₀ id
  let η : Option X → ℝ := Option.elim' (-∑ x : X, c x) c
  have hη : ∑ i : Option X, η i = 0 := by
    rw [Fintype.sum_option]
    simp [η]
  have hnonpos := h.sum_nonpos y hη
  have h1 : ∑ j : X, (-∑ x : X, c x) * c j * dist x₀ j =
      -(∑ i : X, c i) * (∑ j : X, c j * dist j x₀) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [dist_comm]
    ring
  have h2 : ∑ i : X, c i * (-∑ x : X, c x) * dist i x₀ =
      -(∑ j : X, c j) * (∑ i : X, c i * dist i x₀) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : star c ⬝ᵥ (gromovMatrix x₀ *ᵥ c) =
      (1 / 2 : ℝ) * ((∑ i : X, c i * dist i x₀) * (∑ j : X, c j) +
        (∑ i : X, c i) * (∑ j : X, c j * dist j x₀) -
        ∑ i : X, ∑ j : X, c i * c j * dist i j) := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, gromovMatrix_apply]
    have hrew : ∑ i : X, c i * ∑ j : X, (1 / 2 : ℝ) * (dist i x₀ + dist j x₀ - dist i j) * c j =
        (1 / 2 : ℝ) * ∑ i : X, ∑ j : X,
          (c i * dist i x₀ * c j + c i * (c j * dist j x₀) - c i * c j * dist i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ i : X, ∑ j : X, c i * dist i x₀ * c j =
        (∑ i : X, c i * dist i x₀) * (∑ j : X, c j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    have hb : ∑ i : X, ∑ j : X, c i * (c j * dist j x₀) =
        (∑ i : X, c i) * (∑ j : X, c j * dist j x₀) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [ha, hb]
  have hquad : ∑ i : Option X, ∑ j : Option X, η i * η j * dist (y i) (y j) ^ (1 : ℝ) =
      -2 * (star c ⬝ᵥ (gromovMatrix x₀ *ᵥ c)) := by
    simp_rw [Real.rpow_one, Fintype.sum_option]
    simp only [y, η, Option.elim'_none, Option.elim'_some, id_eq, dist_self, mul_zero, zero_add]
    rw [Finset.sum_add_distrib, h1, h2, h3]
    ring
  rw [hquad] at hnonpos
  linarith

/-- **Schoenberg's finite $S$-embedding theorem**: a finite pseudo-metric space $X$ has
$1$-negative type if and only if it admits a Euclidean $S$-embedding into
`EuclideanSpace ℝ (Fin (Fintype.card X))`. -/
theorem isPNegativeType_one_iff_exists_isSEmbedding
    {X : Type*} [PseudoMetricSpace X] [Fintype X] :
    IsPNegativeType X 1 ↔
      ∃ ι : X → EuclideanSpace ℝ (Fin (Fintype.card X)), IsSEmbedding ι := by
  refine ⟨fun h ↦ ?_, fun ⟨ι, hι⟩ ↦ hι.isPNegativeType_one⟩
  rcases isEmpty_or_nonempty X with hE | hNE
  · exact ⟨isEmptyElim, fun x ↦ isEmptyElim x⟩
  · classical
    let x₀ : X := Classical.arbitrary X
    have hG : (gromovMatrix x₀).PosSemidef := h.posSemidef_gromovMatrix x₀
    let U : Matrix X X ℝ := hG.1.eigenvectorUnitary
    let d : X → ℝ := hG.1.eigenvalues
    let ι₀ : X → EuclideanSpace ℝ X := fun x ↦ WithLp.toLp 2 fun i ↦ √(d i) * U x i
    have hinner (x y : X) : ⟪ι₀ x, ι₀ y⟫ = gromovMatrix x₀ x y := by
      have hspec : gromovMatrix x₀ = U * Matrix.diagonal d * Uᵀ := by
        simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
          hG.1.spectral_theorem
      calc
        ⟪ι₀ x, ι₀ y⟫ = ∑ i : X, (√(d i) * U y i) * (√(d i) * U x i) := by
          simp [ι₀, PiLp.inner_apply, RCLike.inner_apply]
        _ = ∑ i : X, U x i * d i * U y i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hsq : √(d i) * √(d i) = d i := Real.mul_self_sqrt (hG.eigenvalues_nonneg i)
          calc
            (√(d i) * U y i) * (√(d i) * U x i) = U x i * (√(d i) * √(d i)) * U y i := by ring
            _ = U x i * d i * U y i := by rw [hsq]
        _ = (U * Matrix.diagonal d * Uᵀ) x y := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
        _ = gromovMatrix x₀ x y := by rw [← hspec]
    have hι₀ : IsSEmbedding ι₀ := by
      rw [isSEmbedding_iff_norm_sq]
      intro x y
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        hinner x x, hinner x y, hinner y y]
      simp only [gromovMatrix_apply, dist_self, sub_zero]
      ring
    let e : EuclideanSpace ℝ X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Fintype.card X)) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin X)
    exact ⟨e ∘ ι₀, hι₀.comp_linearIsometry e.toLinearIsometry⟩

/-- **Schoenberg's affine independence criterion**: if $\iota : X \to V$ is an $S$-embedding of
a pseudo-metric space $X$ into a real inner-product space $V$, then $X$ has strict $1$-negative
type if and only if $\iota$ is affinely independent over $\mathbb{R}$. -/
theorem IsSEmbedding.isStrictPNegativeType_iff_affineIndependent
    {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : X → V} (hι : IsSEmbedding ι) :
    IsStrictPNegativeType X 1 ↔ AffineIndependent ℝ ι := by
  rw [isStrictPNegativeType_iff, affineIndependent_iff]
  refine ⟨fun ⟨_, hstrict⟩ s ξ hξ hlin x hx ↦ ?_,
    fun hind ↦ ⟨hι.isPNegativeType_one, fun s ξ hξ hquad x hx ↦ ?_⟩⟩
  · have hquad : ∑ a ∈ s, ∑ b ∈ s, ξ a * ξ b * dist a b ^ (1 : ℝ) = 0 := by
      simp_rw [Real.rpow_one]
      rw [hι.finset_sum_dist_eq_neg_two_norm_sq hξ, hlin, norm_zero]
      norm_num
    exact hstrict s ξ hξ hquad x hx
  · simp_rw [Real.rpow_one] at hquad
    rw [hι.finset_sum_dist_eq_neg_two_norm_sq hξ] at hquad
    have hnorm : ‖∑ a ∈ s, ξ a • ι a‖ = 0 := by nlinarith [norm_nonneg (∑ a ∈ s, ξ a • ι a)]
    exact hind s ξ hξ (norm_eq_zero.mp hnorm) x hx

/-- Any $S$-embedding of a pseudo-metric space of strict $1$-negative type into a real
inner-product space is affinely independent. -/
theorem IsStrictPNegativeType.affineIndependent_of_isSEmbedding
    {X V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hX : IsStrictPNegativeType X 1) {ι : X → V} (hι : IsSEmbedding ι) :
    AffineIndependent ℝ ι :=
  hι.isStrictPNegativeType_iff_affineIndependent.mp hX

end Schoenberg

/-! ### Affine Centroid Variance and Potential Identities -/

section CentroidVariance

/-- **Affine centroid variance identity**: for any finite affine combination with weights
$\sum_{i \in s} \alpha_i = 1$ in a real inner-product space and any target vector $v \in V$,
$\sum_{i \in s} \alpha_i \|u_i - v\|^2 = \|\sum_{i \in s} \alpha_i u_i - v\|^2 +
\frac{1}{2} \sum_{i, j \in s} \alpha_i \alpha_j \|u_i - u_j\|^2$. -/
theorem sum_norm_sub_sq_eq_weighted_add_energy
    {ι V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s : Finset ι} {u : ι → V} {α : ι → ℝ} (hα : ∑ i ∈ s, α i = 1) (v : V) :
    ∑ i ∈ s, α i * ‖u i - v‖ ^ 2 =
      ‖(∑ i ∈ s, α i • u i) - v‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, α i * α j * ‖u i - u j‖ ^ 2 := by
  let c : V := ∑ i ∈ s, α i • u i
  have hdev : ∑ i ∈ s, α i • (u i - c) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hα, one_smul, sub_self, c]
  have hcross : ∑ i ∈ s, α i * ⟪u i - c, c - v⟫ = 0 := by
    have hrew : ∑ i ∈ s, α i * ⟪u i - c, c - v⟫ = ⟪∑ i ∈ s, α i • (u i - c), c - v⟫ := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ (inner_smul_left _ _ _).symm
    rw [hrew, hdev, inner_zero_left]
  have hlhs : ∑ i ∈ s, α i * ‖u i - v‖ ^ 2 =
      ‖c - v‖ ^ 2 + ∑ i ∈ s, α i * ‖u i - c‖ ^ 2 := by
    have hsplit (i : ι) : ‖u i - v‖ ^ 2 =
        ‖u i - c‖ ^ 2 + 2 * ⟪u i - c, c - v⟫ + ‖c - v‖ ^ 2 := by
      rw [← sub_add_sub_cancel (u i) c v, norm_add_sq_real]
    simp_rw [hsplit, mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ (2 : ℝ), mul_assoc,
      ← Finset.mul_sum, hcross, mul_zero, add_zero, ← Finset.sum_mul, hα, one_mul, add_comm]
  have henergy : ∑ i ∈ s, ∑ j ∈ s, α i * α j * ‖u i - u j‖ ^ 2 =
      2 * ∑ i ∈ s, α i * ‖u i - c‖ ^ 2 := by
    have ha : ∑ i ∈ s, ∑ j ∈ s, α i * α j * ‖u i - c‖ ^ 2 =
        ∑ i ∈ s, α i * ‖u i - c‖ ^ 2 := by
      have hs : ∑ i ∈ s, ∑ j ∈ s, α i * α j * ‖u i - c‖ ^ 2 =
          (∑ i ∈ s, α i * ‖u i - c‖ ^ 2) * (∑ j ∈ s, α j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs, hα, mul_one]
    have hb : ∑ i ∈ s, ∑ j ∈ s, α i * α j * ‖u j - c‖ ^ 2 =
        ∑ j ∈ s, α j * ‖u j - c‖ ^ 2 := by
      have hs : ∑ i ∈ s, ∑ j ∈ s, α i * α j * ‖u j - c‖ ^ 2 =
          (∑ i ∈ s, α i) * (∑ j ∈ s, α j * ‖u j - c‖ ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hs, hα, one_mul]
    have hc : ∑ i ∈ s, ∑ j ∈ s, α i * α j * (2 * ⟪u i - c, u j - c⟫) = 0 := by
      have hs : ∑ i ∈ s, ∑ j ∈ s, α i * α j * (2 * ⟪u i - c, u j - c⟫) =
          2 * ⟪∑ i ∈ s, α i • (u i - c), ∑ j ∈ s, α j • (u j - c)⟫ := by
        rw [sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
      rw [hs, hdev, inner_zero_left, mul_zero]
    have hexpand : ∑ i ∈ s, ∑ j ∈ s, α i * α j * ‖u i - u j‖ ^ 2 =
        (∑ i ∈ s, ∑ j ∈ s, α i * α j * ‖u i - c‖ ^ 2) -
          (∑ i ∈ s, ∑ j ∈ s, α i * α j * (2 * ⟪u i - c, u j - c⟫)) +
          (∑ i ∈ s, ∑ j ∈ s, α i * α j * ‖u j - c‖ ^ 2) := by
      have hterm (i j : ι) :
          α i * α j * ‖u i - u j‖ ^ 2 =
            α i * α j * ‖u i - c‖ ^ 2 - α i * α j * (2 * ⟪u i - c, u j - c⟫) +
              α i * α j * ‖u j - c‖ ^ 2 := by
        rw [← sub_sub_sub_cancel_right (u i) (u j) c, norm_sub_sq_real]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hexpand, ha, hb, hc, sub_zero, two_mul]
  rw [hlhs, henergy]
  ring

/-- `[Fintype ι]` specialization of `Metric.sum_norm_sub_sq_eq_weighted_add_energy`. -/
theorem fintype_sum_norm_sub_sq_eq_weighted_add_energy
    {ι V : Type*} [Fintype ι] [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u : ι → V} {α : ι → ℝ} (hα : ∑ i : ι, α i = 1) (v : V) :
    ∑ i : ι, α i * ‖u i - v‖ ^ 2 =
      ‖(∑ i : ι, α i • u i) - v‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, α i * α j * ‖u i - u j‖ ^ 2 :=
  sum_norm_sub_sq_eq_weighted_add_energy hα v

/-- **$S$-embedding potential variance identity**: for a finite pseudo-metric space $X$ with
$S$-embedding $\iota : X \to V$ and weights $\sum_{y \in X} \alpha(y) = 1$,
$\sum_{y \in X} \alpha(y)\, \mathrm{dist}(y, x) = \|\sum_{y \in X} \alpha(y) \iota(y) - \iota(x)\|^2
+ \frac{1}{2} \sum_{y, z \in X} \alpha(y) \alpha(z)\, \mathrm{dist}(y, z)$. -/
theorem IsSEmbedding.sum_dist_eq_norm_sub_centroid_sq_add_half_energy
    {X V : Type*} [PseudoMetricSpace X] [Fintype X] [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ι : X → V} (hι : IsSEmbedding ι) {α : X → ℝ}
    (hα : ∑ y : X, α y = 1) (x : X) :
    ∑ y : X, α y * dist y x =
      ‖(∑ y : X, α y • ι y) - ι x‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ y : X, ∑ z : X, α y * α z * dist y z := by
  simp_rw [← hι.norm_sub_sq]
  exact fintype_sum_norm_sub_sq_eq_weighted_add_energy hα (ι x)

end CentroidVariance

/-! ### Uniqueness of Affine-Hull Circumspheres -/

section AffineSphereUniqueness

/-- Any subset $s$ of a Euclidean affine space $P$ is contained in at most one sphere whose
center lies in the affine hull `affineSpan ℝ s`. -/
theorem affineSpan_sphere_subsingleton
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (s : Set P) :
    {cs : EuclideanGeometry.Sphere P |
      cs.center ∈ affineSpan ℝ s ∧ s ⊆ (cs : Set P)}.Subsingleton := by
  rintro cs₁ ⟨hc₁, hs₁⟩ cs₂ ⟨hc₂, hs₂⟩
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · rw [(affineSpan_eq_bot ℝ).mpr rfl] at hc₁
    simp [AffineSubspace.notMem_bot] at hc₁
  · have hdir : cs₁.center -ᵥ cs₂.center ∈ vectorSpan ℝ s := by
      rw [← direction_affineSpan (k := ℝ) (s := s)]
      exact AffineSubspace.vsub_mem_direction hc₁ hc₂
    have horth : cs₁.center -ᵥ cs₂.center ∈ (vectorSpan ℝ s)ᗮ := by
      rw [Submodule.mem_orthogonal', vectorSpan_def]
      refine fun w hw ↦ Submodule.span_induction (fun u hu ↦ ?_) (inner_zero_right _)
        (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
        (fun r x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
      rcases Set.mem_vsub.mp hu with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      exact EuclideanGeometry.inner_vsub_vsub_of_mem_sphere_of_mem_sphere
        (hs₂ hp₂) (hs₂ hp₁) (hs₁ hp₂) (hs₁ hp₁)
    have hv : cs₁.center -ᵥ cs₂.center = 0 :=
      Submodule.disjoint_def.1 (vectorSpan ℝ s).orthogonal_disjoint _ hdir horth
    have hcenter : cs₁.center = cs₂.center := vsub_eq_zero_iff_eq.mp hv
    exact (EuclideanGeometry.Sphere.center_eq_iff_eq_of_mem (hs₁ hp₀) (hs₂ hp₀)).mp hcenter

/-- Equality form of `Metric.affineSpan_sphere_subsingleton`: two spheres containing $s$ with
centers in `affineSpan ℝ s` are equal. -/
theorem affineSpan_sphere_eq_of_mem
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] {s : Set P} {cs₁ cs₂ : EuclideanGeometry.Sphere P}
    (hc₁ : cs₁.center ∈ affineSpan ℝ s) (hs₁ : s ⊆ (cs₁ : Set P))
    (hc₂ : cs₂.center ∈ affineSpan ℝ s) (hs₂ : s ⊆ (cs₂ : Set P)) :
    cs₁ = cs₂ :=
  affineSpan_sphere_subsingleton s ⟨hc₁, hs₁⟩ ⟨hc₂, hs₂⟩

end AffineSphereUniqueness

/-! ### Explicit Gram Formula for Basis Circumsphere Centers -/

section BasisSphereCenter

/-- The real Gram matrix `Matrix.gram ℝ v` of a finite family $v : \kappa \to V$ in a real
inner-product space is a unit if and only if $v$ is linearly independent. -/
theorem isUnit_gram_iff_linearIndependent
    {κ V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {v : κ → V} :
    IsUnit (Matrix.gram ℝ v) ↔ LinearIndependent ℝ v :=
  (Matrix.posSemidef_gram ℝ v).posDef_iff_isUnit.symm.trans
    Matrix.posDef_gram_iff_linearIndependent

/-- In `EuclideanSpace ℝ ι`, the Gram matrix `Matrix.gram ℝ v` equals $A^\mathsf{T} A$, where
$A$ is the matrix whose $j$-th column is $v(j)$. -/
theorem gram_eq_transpose_mul_of_euclideanSpace
    {ι κ : Type*} [Fintype ι] (v : κ → EuclideanSpace ℝ ι) :
    Matrix.gram ℝ v = (Matrix.of fun i j ↦ v j i)ᵀ * (Matrix.of fun i j ↦ v j i) := by
  ext a b
  simp only [Matrix.gram_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The explicit Gram circumsphere center for a finite family $v : \kappa \to V$:
$c = \frac{1}{2} \sum_{i \in \kappa} (G^{-1} b)_i v_i$, where $G = \mathrm{gram}_{\mathbb{R}}(v)$
and $b_j = \|v_j\|^2$. -/
noncomputable def basisSphereCenter
    {κ V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : κ → V) : V :=
  (1 / 2 : ℝ) • ∑ i : κ, ((Matrix.gram ℝ v)⁻¹ *ᵥ fun j ↦ ‖v j‖ ^ 2) i • v i

/-- Definitional unfolding of `Metric.basisSphereCenter`. -/
theorem basisSphereCenter_def
    {κ V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : κ → V) :
    basisSphereCenter v =
      (1 / 2 : ℝ) • ∑ i : κ, ((Matrix.gram ℝ v)⁻¹ *ᵥ fun j ↦ ‖v j‖ ^ 2) i • v i := by
  rfl

/-- `Metric.basisSphereCenter v` lies in the linear span of `Set.range v`. -/
theorem basisSphereCenter_mem_span
    {κ V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : κ → V) :
    basisSphereCenter v ∈ Submodule.span ℝ (Set.range v) := by
  rw [basisSphereCenter_def]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

private lemma two_inner_basisSphereCenter_eq_norm_sq
    {κ V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {v : κ → V} (hv : LinearIndependent ℝ v) (i : κ) :
    2 * ⟪basisSphereCenter v, v i⟫ = ‖v i‖ ^ 2 := by
  let b : κ → ℝ := fun j ↦ ‖v j‖ ^ 2
  let γ : κ → ℝ := (Matrix.gram ℝ v)⁻¹ *ᵥ b
  have hunit : IsUnit (Matrix.gram ℝ v).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_gram_iff_linearIndependent.mpr hv)
  have hmul : Matrix.gram ℝ v *ᵥ γ = b := by
    dsimp only [γ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  calc
    2 * ⟪basisSphereCenter v, v i⟫ = 2 * ((1 / 2 : ℝ) * ∑ j : κ, γ j * ⟪v j, v i⟫) := by
      rw [basisSphereCenter_def, inner_smul_left, sum_inner]
      simp only [inner_smul_left, conj_trivial, γ, b]
    _ = ∑ j : κ, Matrix.gram ℝ v i j * γ j := by
      have hring : 2 * ((1 / 2 : ℝ) * ∑ j : κ, γ j * ⟪v j, v i⟫) =
          ∑ j : κ, γ j * ⟪v j, v i⟫ := by ring
      rw [hring]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.gram_apply, real_inner_comm, mul_comm]
    _ = (Matrix.gram ℝ v *ᵥ γ) i := by rfl
    _ = ‖v i‖ ^ 2 := by rw [hmul]

/-- If $v : \kappa \to V$ is linearly independent, then
`‖basisSphereCenter v - v i‖ = ‖basisSphereCenter v‖`. -/
theorem norm_basisSphereCenter_sub_eq_norm
    {κ V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {v : κ → V} (hv : LinearIndependent ℝ v) (i : κ) :
    ‖basisSphereCenter v - v i‖ = ‖basisSphereCenter v‖ := by
  have hsq : ‖basisSphereCenter v - v i‖ ^ 2 = ‖basisSphereCenter v‖ ^ 2 := by
    rw [norm_sub_sq_real, two_inner_basisSphereCenter_eq_norm_sq hv i]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- If $v : \kappa \to V$ is linearly independent, then `basisSphereCenter v` is equidistant
from $0$ and every $v_i$. -/
theorem dist_basisSphereCenter_eq_norm
    {κ V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {v : κ → V} (hv : LinearIndependent ℝ v) (i : κ) :
    dist (basisSphereCenter v) (v i) = ‖basisSphereCenter v‖ := by
  rw [dist_eq_norm, norm_basisSphereCenter_sub_eq_norm hv i]

/-- Squared-norm formula for `Metric.basisSphereCenter`:
$\|\mathrm{basisSphereCenter}(v)\|^2 = \frac{1}{4} b \cdot G^{-1} b$, where $b_j = \|v_j\|^2$. -/
theorem norm_basisSphereCenter_sq_eq
    {κ V : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : κ → V) :
    ‖basisSphereCenter v‖ ^ 2 =
      (1 / 4 : ℝ) * ((fun j ↦ ‖v j‖ ^ 2) ⬝ᵥ ((Matrix.gram ℝ v)⁻¹ *ᵥ fun j ↦ ‖v j‖ ^ 2)) := by
  let b : κ → ℝ := fun j ↦ ‖v j‖ ^ 2
  let γ : κ → ℝ := (Matrix.gram ℝ v)⁻¹ *ᵥ b
  rw [basisSphereCenter_def, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have hnorm_sum : ‖∑ i : κ, γ i • v i‖ ^ 2 = γ ⬝ᵥ (Matrix.gram ℝ v *ᵥ γ) := by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.star_dotProduct_gram_mulVec v γ γ, star_trivial]
  rw [hnorm_sum]
  by_cases hdet : IsUnit (Matrix.gram ℝ v).det
  · have hmul : Matrix.gram ℝ v *ᵥ γ = b := by
      dsimp only [γ]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [hmul, dotProduct_comm]
    dsimp only [b, γ]
    norm_num
  · have hinv : (Matrix.gram ℝ v)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ hdet
    simp [γ, hinv]

private lemma mem_affineSpan_insert_zero_iff_mem_span
    {V : Type*} [AddCommGroup V] [Module ℝ V] (s : Set V) (x : V) :
    x ∈ affineSpan ℝ (insert (0 : V) s) ↔ x ∈ Submodule.span ℝ s := by
  have hzero : (0 : V) ∈ affineSpan ℝ (insert (0 : V) s) :=
    subset_affineSpan ℝ _ (Set.mem_insert 0 s)
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hzero, vsub_eq_sub, sub_zero,
    direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert (0 : V) s)]
  have himg : ((· -ᵥ (0 : V)) '' insert (0 : V) s) = insert (0 : V) s := by
    ext y
    simp [vsub_eq_sub]
  rw [himg, Submodule.span_insert_zero]

/-- If $v : \kappa \to V$ is linearly independent, then there exists a unique point
$c \in \mathrm{span}_{\mathbb{R}}(\mathrm{range}(v))$ equidistant from $0$ and every $v_i$. -/
theorem existsUnique_basisSphereCenter
    {κ V : Type*} [Finite κ] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {v : κ → V} (hv : LinearIndependent ℝ v) :
    ∃! c : V, c ∈ Submodule.span ℝ (Set.range v) ∧ ∀ i : κ, dist c (v i) = ‖c‖ := by
  have := Fintype.ofFinite κ
  classical
  refine ⟨basisSphereCenter v,
    ⟨basisSphereCenter_mem_span v, fun i ↦ dist_basisSphereCenter_eq_norm hv i⟩, ?_⟩
  rintro c ⟨hc_span, hc_dist⟩
  let s : Set V := insert (0 : V) (Set.range v)
  let cs₁ : EuclideanGeometry.Sphere V := ⟨c, ‖c‖⟩
  let cs₂ : EuclideanGeometry.Sphere V := ⟨basisSphereCenter v, ‖basisSphereCenter v‖⟩
  have hmem₁ : cs₁.center ∈ affineSpan ℝ s :=
    (mem_affineSpan_insert_zero_iff_mem_span (Set.range v) c).mpr hc_span
  have hmem₂ : cs₂.center ∈ affineSpan ℝ s :=
    (mem_affineSpan_insert_zero_iff_mem_span (Set.range v) (basisSphereCenter v)).mpr
      (basisSphereCenter_mem_span v)
  have hsub₁ : s ⊆ (cs₁ : Set V) := by
    rintro x (rfl | ⟨i, rfl⟩)
    · simp [cs₁]
    · exact EuclideanGeometry.mem_sphere'.mpr (hc_dist i)
  have hsub₂ : s ⊆ (cs₂ : Set V) := by
    rintro x (rfl | ⟨i, rfl⟩)
    · simp [cs₂]
    · exact EuclideanGeometry.mem_sphere'.mpr (dist_basisSphereCenter_eq_norm hv i)
  exact congrArg EuclideanGeometry.Sphere.center
    (affineSpan_sphere_eq_of_mem hmem₁ hsub₁ hmem₂ hsub₂)

end BasisSphereCenter

/-! ### Benchmark Witnesses (under standard Lean axioms)-/

section Witnesses

/-- The canonical inclusion $\{0, 1\} \hookrightarrow \mathbb{R}$ is an $S$-embedding. -/
theorem isSEmbedding_twoPoint_id :
    IsSEmbedding (Subtype.val : ({(0 : ℝ), 1} : Set ℝ) → ℝ) := by
  rw [isSEmbedding_iff_norm_sq]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    simp [Subtype.dist_eq, Real.dist_eq]

/-- The natural inclusion $H_2 = \{0, 1\}^2 \hookrightarrow \mathbb{R}^2$ into Euclidean space
`EuclideanSpace ℝ (Fin 2)`. -/
def hammingSquareSEmbed (p : hammingSquareSet) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ p.1 i

/-- Definitional unfolding of `Metric.hammingSquareSEmbed`. -/
theorem hammingSquareSEmbed_def (p : hammingSquareSet) :
    hammingSquareSEmbed p = WithLp.toLp 2 (fun i ↦ p.1 i) := by rfl

/-- Coordinate evaluation of `Metric.hammingSquareSEmbed`. -/
@[simp, grind =]
theorem hammingSquareSEmbed_apply (p : hammingSquareSet) (i : Fin 2) :
    hammingSquareSEmbed p i = p.1 i := by rfl

/-- The natural inclusion of the Hamming square $H_2 \subseteq \ell^1(\mathrm{Fin}\, 2)$ into
`EuclideanSpace ℝ (Fin 2)` is an $S$-embedding. -/
theorem isSEmbedding_hammingSquareSEmbed :
    IsSEmbedding hammingSquareSEmbed := by
  rw [isSEmbedding_iff_norm_sq]
  intro p q
  rw [EuclideanSpace.norm_sq_eq, Subtype.dist_eq, PiLp.dist_eq_of_L1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : p.1 i = 0 ∨ p.1 i = 1 := (mem_hammingSquareSet p.1).mp p.2 i
  have hq : q.1 i = 0 ∨ q.1 i = 1 := (mem_hammingSquareSet q.1).mp q.2 i
  rcases hp with hpx | hpx <;> rcases hq with hqy | hqy <;>
    simp [Real.dist_eq, hpx, hqy]

/-- By Schoenberg's affine independence criterion and the failure of strict $1$-negative type on
$H_2$, the four embedded vertices of the Hamming square in $\mathbb{R}^2$ are affinely
dependent. -/
theorem not_affineIndependent_hammingSquareSEmbed :
    ¬ AffineIndependent ℝ hammingSquareSEmbed := by
  rw [← isSEmbedding_hammingSquareSEmbed.isStrictPNegativeType_iff_affineIndependent]
  exact not_isStrictPNegativeType_hammingSquare_one

/-- For the standard orthonormal basis `EuclideanSpace.basisFun (Fin 2) ℝ`, the explicit Gram
circumsphere center equals $\frac{1}{2}(e_0 + e_1)$. -/
theorem basisSphereCenter_basisFun_finTwo :
    basisSphereCenter (fun i : Fin 2 ↦ EuclideanSpace.basisFun (Fin 2) ℝ i) =
      (1 / 2 : ℝ) • (EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.basisFun (Fin 2) ℝ i
  have hgram : Matrix.gram ℝ v = 1 := by
    rw [Matrix.gram_eq_one_iff_orthonormal]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  rw [basisSphereCenter_def, hgram, inv_one, Matrix.one_mulVec]
  simp [Fin.sum_univ_two]

/-- The squared circumradius of $\{0, e_0, e_1\} \subseteq \mathbb{R}^2$ is $\frac{1}{2}$. -/
theorem norm_basisSphereCenter_basisFun_finTwo_sq :
    ‖basisSphereCenter (fun i : Fin 2 ↦ EuclideanSpace.basisFun (Fin 2) ℝ i)‖ ^ 2 = 1 / 2 := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.basisFun (Fin 2) ℝ i
  have hgram : Matrix.gram ℝ v = 1 := by
    rw [Matrix.gram_eq_one_iff_orthonormal]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal
  rw [norm_basisSphereCenter_sq_eq, hgram, inv_one, Matrix.one_mulVec]
  simp [dotProduct]
  norm_num

end Witnesses

end Metric
