module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import PaperLib.NumberTheory.GeometryOfNumbers.MahlerTransference

import Mathlib.Analysis.Convex.Join

/-!
# Hanner Polytopes, Orthogonal $\ell_\infty$/$\ell_1$-Sums, and Hanner Face Polytopes

Reusable theory of Euclidean orthogonal $\ell_\infty$- and $\ell_1$-sums, axis-aligned and general
Hanner polytopes, and Hanner face polytopes (affine images of full-dimensional faces of Hanner
polytopes), built on `Convex.IsPolytope`, `Convex.IsFullDimensional`, `Convex.IsConvexBody`,
`Convex.symmUnitCube`, `InnerProductSpace.oneSidedPolar`, `Convex.IsKFace`, `Convex.IsSimplex`,
`TauCeti.fullSimplex`, and `ConvexBody.euclideanUnitCrosspolytope`:

- **Euclidean orthogonal block projections and inclusions** (`Convex.euclideanFst`,
  `Convex.euclideanSnd`, `Convex.euclideanInl`, `Convex.euclideanInr`) and **orthogonal
  $\ell_\infty$- and $\ell_1$-sums** (`Convex.euclideanLInfSum`, `Convex.euclideanLOneSum`):
  coordinate, decomposition, and inner-product identities; closure of polytopality,
  full-dimensionality, and origin symmetry; and polar duality swapping $\ell_\infty$-sums with
  $\ell_1$-sums (`Convex.oneSidedPolar_euclideanLOneSum`, `Convex.oneSidedPolar_euclideanLInfSum`).
- **Hanner polytopes** (`Convex.IsAxisHannerPolytope`, `Convex.IsHannerPolytope`): inductive
  generation from $0$- and $1$-dimensional symmetric unit cubes via positive-dimensional orthogonal
  $\ell_\infty$- and $\ell_1$-sums followed by invertible linear maps; polytopality,
  full-dimensionality, origin symmetry, interior origin membership, linear-equivalence invariance,
  polar duality (`Convex.IsHannerPolytope.oneSidedPolar`), and canonical cube and cross-polytope
  families (`Convex.isHannerPolytope_symmUnitCube`,
  `Convex.isHannerPolytope_euclideanUnitCrosspolytope`).
- **Hanner face polytopes** (`Convex.IsHannerFacePolytope`): polytopes realized via injective
  affine maps onto $d$-faces of higher-dimensional Hanner polytopes; inclusion of Hanner polytopes,
  polytopality, full-dimensionality, affine-equivalence invariance, and inclusion of all
  full-dimensional simplices (`Convex.isHannerFacePolytope_fullSimplex`,
  `Convex.IsSimplex.isHannerFacePolytope`).
- **Low-dimensional characterizations and planar negative benchmark**: exact characterizations in
  dimensions $0$ and $1$ (`Convex.isHannerPolytope_fin_zero_iff`,
  `Convex.isHannerPolytope_fin_one_iff`, `Convex.isHannerFacePolytope_fin_zero_iff`,
  `Convex.isHannerFacePolytope_fin_one_iff`), vertex bound for planar Hanner polytopes, and the
  centrally symmetric planar difference-simplex hexagon `Convex.diffSimplexHexagon`, which is a
  full-dimensional origin-symmetric polytope that is not a Hanner polytope
  (`Convex.not_isHannerPolytope_diffSimplexHexagon`).

## Main declarations

- `Convex.euclideanFst`, `Convex.euclideanSnd`, `Convex.euclideanInl`, `Convex.euclideanInr`
- `Convex.euclideanLInfSum`, `Convex.euclideanLOneSum`,
  `Convex.oneSidedPolar_euclideanLOneSum`, `Convex.oneSidedPolar_euclideanLInfSum`
- `Convex.IsAxisHannerPolytope`, `Convex.IsHannerPolytope`,
  `Convex.IsHannerPolytope.isPolytope`, `Convex.IsHannerPolytope.isFullDimensional`,
  `Convex.IsHannerPolytope.neg_eq`, `Convex.IsHannerPolytope.zero_mem_interior`,
  `Convex.IsHannerPolytope.isConvexBody`, `Convex.IsHannerPolytope.image_linearEquiv`,
  `Convex.isHannerPolytope_image_linearEquiv_iff`, `Convex.IsHannerPolytope.oneSidedPolar`,
  `Convex.isHannerPolytope_symmUnitCube`, `Convex.isHannerPolytope_euclideanUnitCrosspolytope`
- `Convex.IsHannerFacePolytope`, `Convex.IsHannerPolytope.isHannerFacePolytope`,
  `Convex.IsHannerFacePolytope.isPolytope`, `Convex.IsHannerFacePolytope.isFullDimensional`,
  `Convex.IsHannerFacePolytope.isConvexBody`, `Convex.IsHannerFacePolytope.image_affineEquiv`,
  `Convex.isHannerFacePolytope_image_affineEquiv_iff`,
  `Convex.isHannerFacePolytope_fullSimplex`, `Convex.IsSimplex.isHannerFacePolytope`
- `Convex.isHannerPolytope_fin_zero_iff`, `Convex.isHannerPolytope_fin_one_iff`,
  `Convex.isHannerFacePolytope_fin_zero_iff`, `Convex.isHannerFacePolytope_fin_one_iff`
- `Convex.diffSimplexHexagon`, `Convex.isPolytope_diffSimplexHexagon`,
  `Convex.isFullDimensional_diffSimplexHexagon`, `Convex.neg_diffSimplexHexagon`,
  `Convex.IsHannerPolytope.ncard_extremePoints_le_four_fin_two`,
  `Convex.not_isHannerPolytope_diffSimplexHexagon`
-/

@[expose] public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Euclidean orthogonal block projections and inclusions -/

section BlockMaps

/-- Canonical orthogonal projection from `EuclideanSpace ℝ (Fin (d₁ + d₂))` onto the first `d₁`
coordinates `EuclideanSpace ℝ (Fin d₁)`. -/
noncomputable def euclideanFst {d₁ d₂ : ℕ} :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ] EuclideanSpace ℝ (Fin d₁) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin d₁ ↦ z (Fin.castAdd d₂ i))
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun r x ↦ by ext i; simp }

/-- Definitional unfolding of `Convex.euclideanFst` on vectors. -/
theorem euclideanFst_def {d₁ d₂ : ℕ} (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    (euclideanFst z : EuclideanSpace ℝ (Fin d₁)) =
      WithLp.toLp 2 (fun i : Fin d₁ ↦ z (Fin.castAdd d₂ i)) := rfl

@[simp, grind =]
theorem euclideanFst_apply {d₁ d₂ : ℕ} (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) (i : Fin d₁) :
    (euclideanFst z : EuclideanSpace ℝ (Fin d₁)) i = z (Fin.castAdd d₂ i) := rfl

/-- Canonical orthogonal projection from `EuclideanSpace ℝ (Fin (d₁ + d₂))` onto the last `d₂`
coordinates `EuclideanSpace ℝ (Fin d₂)`. -/
noncomputable def euclideanSnd {d₁ d₂ : ℕ} :
    EuclideanSpace ℝ (Fin (d₁ + d₂)) →L[ℝ] EuclideanSpace ℝ (Fin d₂) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun j : Fin d₂ ↦ z (Fin.natAdd d₁ j))
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun r x ↦ by ext j; simp }

/-- Definitional unfolding of `Convex.euclideanSnd` on vectors. -/
theorem euclideanSnd_def {d₁ d₂ : ℕ} (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    (euclideanSnd z : EuclideanSpace ℝ (Fin d₂)) =
      WithLp.toLp 2 (fun j : Fin d₂ ↦ z (Fin.natAdd d₁ j)) := rfl

@[simp, grind =]
theorem euclideanSnd_apply {d₁ d₂ : ℕ} (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) (j : Fin d₂) :
    (euclideanSnd z : EuclideanSpace ℝ (Fin d₂)) j = z (Fin.natAdd d₁ j) := rfl

/-- Canonical orthogonal inclusion of `EuclideanSpace ℝ (Fin d₁)` into the first `d₁` coordinates
of `EuclideanSpace ℝ (Fin (d₁ + d₂))`, padding the last `d₂` coordinates by `0`. -/
noncomputable def euclideanInl {d₁ d₂ : ℕ} :
    EuclideanSpace ℝ (Fin d₁) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun k : Fin (d₁ + d₂) ↦
        Sum.elim (fun i : Fin d₁ ↦ x i) (fun _ : Fin d₂ ↦ (0 : ℝ)) (finSumFinEquiv.symm k))
      map_add' := fun x y ↦ by ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp
      map_smul' := fun r x ↦ by ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp }

/-- Definitional unfolding of `Convex.euclideanInl` on vectors. -/
theorem euclideanInl_def {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁)) :
    (euclideanInl x : EuclideanSpace ℝ (Fin (d₁ + d₂))) =
      WithLp.toLp 2 (fun k : Fin (d₁ + d₂) ↦
        Sum.elim (fun i : Fin d₁ ↦ x i) (fun _ : Fin d₂ ↦ (0 : ℝ)) (finSumFinEquiv.symm k)) := rfl

@[simp, grind =]
theorem euclideanInl_castAdd {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁)) (i : Fin d₁) :
    (euclideanInl x : EuclideanSpace ℝ (Fin (d₁ + d₂))) (Fin.castAdd d₂ i) = x i := by
  change Sum.elim (fun i' : Fin d₁ ↦ x i') (fun _ : Fin d₂ ↦ (0 : ℝ))
    (finSumFinEquiv.symm (Fin.castAdd d₂ i)) = x i
  rw [← finSumFinEquiv_apply_left i, Equiv.symm_apply_apply]; rfl

@[simp, grind =]
theorem euclideanInl_natAdd {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁)) (j : Fin d₂) :
    (euclideanInl x : EuclideanSpace ℝ (Fin (d₁ + d₂))) (Fin.natAdd d₁ j) = 0 := by
  change Sum.elim (fun i' : Fin d₁ ↦ x i') (fun _ : Fin d₂ ↦ (0 : ℝ))
    (finSumFinEquiv.symm (Fin.natAdd d₁ j)) = 0
  rw [← finSumFinEquiv_apply_right j, Equiv.symm_apply_apply]; rfl

/-- Canonical orthogonal inclusion of `EuclideanSpace ℝ (Fin d₂)` into the last `d₂` coordinates
of `EuclideanSpace ℝ (Fin (d₁ + d₂))`, padding the first `d₁` coordinates by `0`. -/
noncomputable def euclideanInr {d₁ d₂ : ℕ} :
    EuclideanSpace ℝ (Fin d₂) →L[ℝ] EuclideanSpace ℝ (Fin (d₁ + d₂)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ WithLp.toLp 2 (fun k : Fin (d₁ + d₂) ↦
        Sum.elim (fun _ : Fin d₁ ↦ (0 : ℝ)) (fun j : Fin d₂ ↦ y j) (finSumFinEquiv.symm k))
      map_add' := fun x y ↦ by ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp
      map_smul' := fun r x ↦ by ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp }

/-- Definitional unfolding of `Convex.euclideanInr` on vectors. -/
theorem euclideanInr_def {d₁ d₂ : ℕ} (y : EuclideanSpace ℝ (Fin d₂)) :
    (euclideanInr y : EuclideanSpace ℝ (Fin (d₁ + d₂))) =
      WithLp.toLp 2 (fun k : Fin (d₁ + d₂) ↦
        Sum.elim (fun _ : Fin d₁ ↦ (0 : ℝ)) (fun j : Fin d₂ ↦ y j) (finSumFinEquiv.symm k)) := rfl

@[simp, grind =]
theorem euclideanInr_castAdd {d₁ d₂ : ℕ} (y : EuclideanSpace ℝ (Fin d₂)) (i : Fin d₁) :
    (euclideanInr y : EuclideanSpace ℝ (Fin (d₁ + d₂))) (Fin.castAdd d₂ i) = 0 := by
  change Sum.elim (fun _ : Fin d₁ ↦ (0 : ℝ)) (fun j' : Fin d₂ ↦ y j')
    (finSumFinEquiv.symm (Fin.castAdd d₂ i)) = 0
  rw [← finSumFinEquiv_apply_left i, Equiv.symm_apply_apply]; rfl

@[simp, grind =]
theorem euclideanInr_natAdd {d₁ d₂ : ℕ} (y : EuclideanSpace ℝ (Fin d₂)) (j : Fin d₂) :
    (euclideanInr y : EuclideanSpace ℝ (Fin (d₁ + d₂))) (Fin.natAdd d₁ j) = y j := by
  change Sum.elim (fun _ : Fin d₁ ↦ (0 : ℝ)) (fun j' : Fin d₂ ↦ y j')
    (finSumFinEquiv.symm (Fin.natAdd d₁ j)) = y j
  rw [← finSumFinEquiv_apply_right j, Equiv.symm_apply_apply]; rfl

@[simp, grind =]
theorem euclideanFst_euclideanInl {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁)) :
    euclideanFst (euclideanInl x : EuclideanSpace ℝ (Fin (d₁ + d₂))) = x := by ext i; simp

@[simp, grind =]
theorem euclideanSnd_euclideanInl {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁)) :
    euclideanSnd (euclideanInl x : EuclideanSpace ℝ (Fin (d₁ + d₂))) = 0 := by ext j; simp

@[simp, grind =]
theorem euclideanFst_euclideanInr {d₁ d₂ : ℕ} (y : EuclideanSpace ℝ (Fin d₂)) :
    euclideanFst (euclideanInr y : EuclideanSpace ℝ (Fin (d₁ + d₂))) = 0 := by ext i; simp

@[simp, grind =]
theorem euclideanSnd_euclideanInr {d₁ d₂ : ℕ} (y : EuclideanSpace ℝ (Fin d₂)) :
    euclideanSnd (euclideanInr y : EuclideanSpace ℝ (Fin (d₁ + d₂))) = y := by ext j; simp

/-- Every vector in `EuclideanSpace ℝ (Fin (d₁ + d₂))` decomposes orthogonally as the sum of its
left and right block projections. -/
@[simp, grind =]
theorem euclideanInl_euclideanFst_add_euclideanInr_euclideanSnd {d₁ d₂ : ℕ}
    (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    euclideanInl (euclideanFst z) + euclideanInr (euclideanSnd z) = z := by
  ext k; obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · simp [finSumFinEquiv_apply_left]
  · simp [finSumFinEquiv_apply_right]

/-- The Euclidean inner product on `Fin (d₁ + d₂)` splits as the sum of the inner products on the
first `d₁` and last `d₂` coordinates. -/
theorem inner_eq_inner_euclideanFst_add_inner_euclideanSnd {d₁ d₂ : ℕ}
    (z w : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    ⟪z, w⟫ = ⟪euclideanFst z, euclideanFst w⟫ + ⟪euclideanSnd z, euclideanSnd w⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, ← finSumFinEquiv.sum_comp,
    Fintype.sum_sum_type]
  simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]

@[simp, grind =]
theorem inner_euclideanInl_left {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    ⟪(euclideanInl x : EuclideanSpace ℝ (Fin (d₁ + d₂))), z⟫ = ⟪x, euclideanFst z⟫ := by
  rw [inner_eq_inner_euclideanFst_add_inner_euclideanSnd]; simp

@[simp, grind =]
theorem inner_euclideanInl_right {d₁ d₂ : ℕ} (z : EuclideanSpace ℝ (Fin (d₁ + d₂)))
    (x : EuclideanSpace ℝ (Fin d₁)) :
    ⟪z, (euclideanInl x : EuclideanSpace ℝ (Fin (d₁ + d₂)))⟫ = ⟪euclideanFst z, x⟫ := by
  rw [real_inner_comm, inner_euclideanInl_left, real_inner_comm]

@[simp, grind =]
theorem inner_euclideanInr_left {d₁ d₂ : ℕ} (y : EuclideanSpace ℝ (Fin d₂))
    (z : EuclideanSpace ℝ (Fin (d₁ + d₂))) :
    ⟪(euclideanInr y : EuclideanSpace ℝ (Fin (d₁ + d₂))), z⟫ = ⟪y, euclideanSnd z⟫ := by
  rw [inner_eq_inner_euclideanFst_add_inner_euclideanSnd]; simp

@[simp, grind =]
theorem inner_euclideanInr_right {d₁ d₂ : ℕ} (z : EuclideanSpace ℝ (Fin (d₁ + d₂)))
    (y : EuclideanSpace ℝ (Fin d₂)) :
    ⟪z, (euclideanInr y : EuclideanSpace ℝ (Fin (d₁ + d₂)))⟫ = ⟪euclideanSnd z, y⟫ := by
  rw [real_inner_comm, inner_euclideanInr_left, real_inner_comm]

/-- `euclideanInl` preserves Euclidean inner products. -/
theorem inner_euclideanInl_euclideanInl {d₁ d₂ : ℕ} (x₁ x₂ : EuclideanSpace ℝ (Fin d₁)) :
    ⟪(euclideanInl x₁ : EuclideanSpace ℝ (Fin (d₁ + d₂))), euclideanInl x₂⟫ = ⟪x₁, x₂⟫ := by simp

/-- `euclideanInr` preserves Euclidean inner products. -/
theorem inner_euclideanInr_euclideanInr {d₁ d₂ : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin d₂)) :
    ⟪(euclideanInr y₁ : EuclideanSpace ℝ (Fin (d₁ + d₂))), euclideanInr y₂⟫ = ⟪y₁, y₂⟫ := by simp

/-- Images of `euclideanInl` and `euclideanInr` are pairwise orthogonal. -/
theorem inner_euclideanInl_euclideanInr {d₁ d₂ : ℕ} (x : EuclideanSpace ℝ (Fin d₁))
    (y : EuclideanSpace ℝ (Fin d₂)) :
    ⟪(euclideanInl x : EuclideanSpace ℝ (Fin (d₁ + d₂))), euclideanInr y⟫ = 0 := by simp

/-- Images of `euclideanInr` and `euclideanInl` are pairwise orthogonal. -/
theorem inner_euclideanInr_euclideanInl {d₁ d₂ : ℕ} (y : EuclideanSpace ℝ (Fin d₂))
    (x : EuclideanSpace ℝ (Fin d₁)) :
    ⟪(euclideanInr y : EuclideanSpace ℝ (Fin (d₁ + d₂))), euclideanInl x⟫ = 0 := by simp

end BlockMaps

/-! ### 2. Orthogonal $\ell_\infty$-sums and $\ell_1$-sums and polar duality -/

section BlockSums

/-- The **orthogonal $\ell_\infty$-sum** (direct product) of $P_1 \subseteq \mathbb{R}^{d_1}$ and
$P_2 \subseteq \mathbb{R}^{d_2}$ in $\mathbb{R}^{d_1 + d_2}$. -/
noncomputable def euclideanLInfSum {d₁ d₂ : ℕ} (P₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (P₂ : Set (EuclideanSpace ℝ (Fin d₂))) : Set (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
  {z | euclideanFst z ∈ P₁ ∧ euclideanSnd z ∈ P₂}

/-- Definitional unfolding of `Convex.euclideanLInfSum`. -/
theorem euclideanLInfSum_def {d₁ d₂ : ℕ} (P₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (P₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    euclideanLInfSum P₁ P₂ = {z | euclideanFst z ∈ P₁ ∧ euclideanSnd z ∈ P₂} := rfl

@[simp, grind =]
theorem mem_euclideanLInfSum_iff {d₁ d₂ : ℕ} {P₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {P₂ : Set (EuclideanSpace ℝ (Fin d₂))} {z : EuclideanSpace ℝ (Fin (d₁ + d₂))} :
    z ∈ euclideanLInfSum P₁ P₂ ↔ euclideanFst z ∈ P₁ ∧ euclideanSnd z ∈ P₂ := Iff.rfl

/-- The **orthogonal $\ell_1$-sum** (free sum / convex join of orthogonal embeddings) of
$P_1 \subseteq \mathbb{R}^{d_1}$ and $P_2 \subseteq \mathbb{R}^{d_2}$ in
$\mathbb{R}^{d_1 + d_2}$. -/
noncomputable def euclideanLOneSum {d₁ d₂ : ℕ} (P₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (P₂ : Set (EuclideanSpace ℝ (Fin d₂))) : Set (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
  convexHull ℝ (euclideanInl '' P₁ ∪ euclideanInr '' P₂)

/-- Definitional unfolding of `Convex.euclideanLOneSum`. -/
theorem euclideanLOneSum_def {d₁ d₂ : ℕ} (P₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (P₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    euclideanLOneSum P₁ P₂ = convexHull ℝ (euclideanInl '' P₁ ∪ euclideanInr '' P₂) := rfl

private lemma isFullDimensional_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P : Set E} (hP : IsFullDimensional P) : P.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hle : affineSpan ℝ (∅ : Set E) ≤ ⊥ := affineSpan_le.mpr (empty_subset _)
  rw [hemp] at hP; rw [isFullDimensional_iff.mp hP] at hle
  exact AffineSubspace.notMem_bot ℝ E (0 : E) (hle (AffineSubspace.mem_top ℝ E (0 : E)))

/-- Every full-dimensional origin-symmetric convex set in a finite-dimensional real normed space
contains `0` in its interior. -/
theorem zero_mem_interior_of_convex_isFullDimensional_neg_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}
    (hconv : Convex ℝ P) (hfull : IsFullDimensional P) (hneg : -P = P) :
    (0 : E) ∈ interior P := by
  obtain ⟨p, hp⟩ := hconv.interior_nonempty_iff_affineSpan_eq_top.mpr
    (isFullDimensional_iff.mp hfull)
  have hnp : -p ∈ interior P := by
    have hmem : -p ∈ (Homeomorph.neg E) '' interior P := ⟨p, hp, rfl⟩
    have himg : (Homeomorph.neg E) '' P = P := Set.image_neg_eq_neg.trans hneg
    rwa [(Homeomorph.neg E).image_interior P, himg] at hmem
  simpa using hconv.interior hp hnp (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by positivity) (by positivity) (by norm_num)

/-- The orthogonal $\ell_\infty$-sum of two convex sets is convex. -/
theorem convex_euclideanLInfSum {d₁ d₂ : ℕ} {P₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {P₂ : Set (EuclideanSpace ℝ (Fin d₂))} (h₁ : Convex ℝ P₁) (h₂ : Convex ℝ P₂) :
    Convex ℝ (euclideanLInfSum P₁ P₂) :=
  (h₁.linear_preimage euclideanFst.toLinearMap).inter (h₂.linear_preimage euclideanSnd.toLinearMap)

/-- Every orthogonal $\ell_1$-sum is convex. -/
theorem convex_euclideanLOneSum {d₁ d₂ : ℕ} (P₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (P₂ : Set (EuclideanSpace ℝ (Fin d₂))) : Convex ℝ (euclideanLOneSum P₁ P₂) :=
  convex_convexHull ℝ _

@[simp, grind =]
theorem neg_euclideanLInfSum {d₁ d₂ : ℕ} (P₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (P₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    -euclideanLInfSum P₁ P₂ = euclideanLInfSum (-P₁) (-P₂) := by
  ext z; simp [mem_euclideanLInfSum_iff]

/-- Origin symmetry is preserved by `euclideanLInfSum`. -/
theorem neg_euclideanLInfSum_eq_of_neg_eq {d₁ d₂ : ℕ} {P₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {P₂ : Set (EuclideanSpace ℝ (Fin d₂))} (h₁ : -P₁ = P₁) (h₂ : -P₂ = P₂) :
    -euclideanLInfSum P₁ P₂ = euclideanLInfSum P₁ P₂ := by rw [neg_euclideanLInfSum, h₁, h₂]

@[simp, grind =]
theorem neg_euclideanLOneSum {d₁ d₂ : ℕ} (P₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (P₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    -euclideanLOneSum P₁ P₂ = euclideanLOneSum (-P₁) (-P₂) := by
  rw [euclideanLOneSum_def, euclideanLOneSum_def]
  have himg (S : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))) :
      -S = (-LinearMap.id : EuclideanSpace ℝ (Fin (d₁ + d₂)) →ₗ[ℝ] _) '' S := by ext z; simp
  rw [himg (convexHull ℝ _), LinearMap.image_convexHull, ← himg]
  congr 1; ext z; simp only [mem_neg, mem_union, mem_image]
  exact ⟨fun h ↦ h.elim
    (fun ⟨x, hx, hxz⟩ ↦ Or.inl ⟨-x, neg_mem_neg.mpr (by simpa using hx), by
      simpa [map_neg] using congrArg Neg.neg hxz⟩)
    (fun ⟨y, hy, hyz⟩ ↦ Or.inr ⟨-y, neg_mem_neg.mpr (by simpa using hy), by
      simpa [map_neg] using congrArg Neg.neg hyz⟩),
    fun h ↦ h.elim (fun ⟨x, hx, hxz⟩ ↦ Or.inl ⟨-x, mem_neg.mp hx, by rw [map_neg, hxz]⟩)
      (fun ⟨y, hy, hyz⟩ ↦ Or.inr ⟨-y, mem_neg.mp hy, by rw [map_neg, hyz]⟩)⟩

/-- Origin symmetry is preserved by `euclideanLOneSum`. -/
theorem neg_euclideanLOneSum_eq_of_neg_eq {d₁ d₂ : ℕ} {P₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {P₂ : Set (EuclideanSpace ℝ (Fin d₂))} (h₁ : -P₁ = P₁) (h₂ : -P₂ = P₂) :
    -euclideanLOneSum P₁ P₂ = euclideanLOneSum P₁ P₂ := by rw [neg_euclideanLOneSum, h₁, h₂]

private lemma euclideanLInfSum_convexHull_finset {d₁ d₂ : ℕ}
    (S₁ : Finset (EuclideanSpace ℝ (Fin d₁))) (S₂ : Finset (EuclideanSpace ℝ (Fin d₂)))
    (T : Finset (EuclideanSpace ℝ (Fin (d₁ + d₂))))
    (hT : (T : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))) =
      (fun p : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) ↦
        euclideanInl p.1 + euclideanInr p.2) ''
        ((S₁ : Set (EuclideanSpace ℝ (Fin d₁))) ×ˢ (S₂ : Set (EuclideanSpace ℝ (Fin d₂))))) :
    convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))) =
      euclideanLInfSum (convexHull ℝ (S₁ : Set (EuclideanSpace ℝ (Fin d₁))))
        (convexHull ℝ (S₂ : Set (EuclideanSpace ℝ (Fin d₂)))) := by
  let pairMap : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) →
      EuclideanSpace ℝ (Fin (d₁ + d₂)) := fun p ↦ euclideanInl p.1 + euclideanInr p.2
  refine Subset.antisymm ?_ ?_
  · refine convexHull_min ?_ (convex_euclideanLInfSum (convex_convexHull ℝ _)
      (convex_convexHull ℝ _))
    rw [hT]; rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    simp only [mem_euclideanLInfSum_iff, map_add, euclideanFst_euclideanInl,
      euclideanFst_euclideanInr, add_zero, euclideanSnd_euclideanInl, euclideanSnd_euclideanInr,
      zero_add]
    exact ⟨subset_convexHull ℝ _ hx, subset_convexHull ℝ _ hy⟩
  · intro z hz; classical
    obtain ⟨hz₁, hz₂⟩ := mem_euclideanLInfSum_iff.mp hz
    obtain ⟨w₁, hw₁_nn, hw₁_sum, hw₁_eq⟩ := Finset.mem_convexHull'.mp hz₁
    obtain ⟨w₂, hw₂_nn, hw₂_sum, hw₂_eq⟩ := Finset.mem_convexHull'.mp hz₂
    have hz_eq : z = ∑ p ∈ S₁ ×ˢ S₂, (w₁ p.1 * w₂ p.2) • pairMap p := by
      rw [Finset.sum_product]
      simp only [pairMap, smul_add, Finset.sum_add_distrib, ← smul_smul]
      have hleft : (∑ x ∈ S₁, ∑ y ∈ S₂, w₁ x • w₂ y •
          (euclideanInl x : EuclideanSpace ℝ (Fin (d₁ + d₂)))) = euclideanInl (euclideanFst z) := by
        calc ∑ x ∈ S₁, ∑ y ∈ S₂, w₁ x • w₂ y • (euclideanInl x : EuclideanSpace ℝ (Fin (d₁ + d₂)))
            = ∑ x ∈ S₁, w₁ x • ((∑ y ∈ S₂, w₂ y) •
                (euclideanInl x : EuclideanSpace ℝ (Fin (d₁ + d₂)))) :=
              Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_smul, Finset.smul_sum]
          _ = ∑ x ∈ S₁, w₁ x • (euclideanInl x : EuclideanSpace ℝ (Fin (d₁ + d₂))) := by
              simp [hw₂_sum]
          _ = euclideanInl (euclideanFst z) := by rw [← hw₁_eq, map_sum]; simp [map_smul]
      have hright : (∑ x ∈ S₁, ∑ y ∈ S₂, w₁ x • w₂ y •
          (euclideanInr y : EuclideanSpace ℝ (Fin (d₁ + d₂)))) = euclideanInr (euclideanSnd z) := by
        rw [Finset.sum_comm]
        calc ∑ y ∈ S₂, ∑ x ∈ S₁, w₁ x • w₂ y • (euclideanInr y : EuclideanSpace ℝ (Fin (d₁ + d₂)))
            = ∑ y ∈ S₂, (∑ x ∈ S₁, w₁ x) • (w₂ y •
                (euclideanInr y : EuclideanSpace ℝ (Fin (d₁ + d₂)))) :=
              Finset.sum_congr rfl fun y _ ↦ by rw [Finset.sum_smul]
          _ = ∑ y ∈ S₂, w₂ y • (euclideanInr y : EuclideanSpace ℝ (Fin (d₁ + d₂))) := by
              simp [hw₁_sum]
          _ = euclideanInr (euclideanSnd z) := by rw [← hw₂_eq, map_sum]; simp [map_smul]
      rw [hleft, hright, euclideanInl_euclideanFst_add_euclideanInr_euclideanSnd]
    rw [hz_eq]
    refine (convex_convexHull ℝ _).sum_mem
      (fun p hp ↦ mul_nonneg (hw₁_nn p.1 (Finset.mem_product.mp hp).1)
        (hw₂_nn p.2 (Finset.mem_product.mp hp).2))
      (by rw [Finset.sum_product]; simp_rw [← Finset.mul_sum, hw₂_sum, mul_one, hw₁_sum])
      fun p hp ↦ subset_convexHull ℝ _ <| hT ▸
        ⟨p, ⟨Finset.mem_coe.mpr (Finset.mem_product.mp hp).1,
          Finset.mem_coe.mpr (Finset.mem_product.mp hp).2⟩, rfl⟩

/-- The orthogonal $\ell_\infty$-sum of two convex polytopes is a convex polytope. -/
theorem IsPolytope.euclideanLInfSum {d₁ d₂ : ℕ} {P₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {P₂ : Set (EuclideanSpace ℝ (Fin d₂))} (h₁ : IsPolytope P₁) (h₂ : IsPolytope P₂) :
    IsPolytope (Convex.euclideanLInfSum P₁ P₂) := by
  classical
  obtain ⟨S₁, rfl⟩ := isPolytope_iff.mp h₁; obtain ⟨S₂, rfl⟩ := isPolytope_iff.mp h₂
  let pairMap : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) →
      EuclideanSpace ℝ (Fin (d₁ + d₂)) := fun p ↦ euclideanInl p.1 + euclideanInr p.2
  exact isPolytope_iff.mpr ⟨(S₁ ×ˢ S₂).image pairMap,
    euclideanLInfSum_convexHull_finset S₁ S₂ _ (by rw [Finset.coe_image, Finset.coe_product])⟩

private lemma euclideanLOneSum_convexHull_finset {d₁ d₂ : ℕ}
    (S₁ : Finset (EuclideanSpace ℝ (Fin d₁))) (S₂ : Finset (EuclideanSpace ℝ (Fin d₂)))
    (T : Finset (EuclideanSpace ℝ (Fin (d₁ + d₂))))
    (hT : (T : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))) =
      (euclideanInl : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin (d₁ + d₂))) ''
        (S₁ : Set (EuclideanSpace ℝ (Fin d₁))) ∪
      (euclideanInr : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin (d₁ + d₂))) ''
        (S₂ : Set (EuclideanSpace ℝ (Fin d₂)))) :
    convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))) =
      euclideanLOneSum (convexHull ℝ (S₁ : Set (EuclideanSpace ℝ (Fin d₁))))
        (convexHull ℝ (S₂ : Set (EuclideanSpace ℝ (Fin d₂)))) := by
  rw [euclideanLOneSum_def, hT,
    show (euclideanInl : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin (d₁ + d₂))) ''
      convexHull ℝ (S₁ : Set _) = convexHull ℝ (euclideanInl '' (S₁ : Set _)) from
      euclideanInl.toLinearMap.image_convexHull _,
    show (euclideanInr : EuclideanSpace ℝ (Fin d₂) → EuclideanSpace ℝ (Fin (d₁ + d₂))) ''
      convexHull ℝ (S₂ : Set _) = convexHull ℝ (euclideanInr '' (S₂ : Set _)) from
      euclideanInr.toLinearMap.image_convexHull _]
  exact Subset.antisymm
    (convexHull_mono (Set.union_subset_union (subset_convexHull ℝ _) (subset_convexHull ℝ _)))
    (convexHull_min (Set.union_subset
      (convexHull_mono Set.subset_union_left) (convexHull_mono Set.subset_union_right))
      (convex_convexHull ℝ _))

/-- The orthogonal $\ell_1$-sum of two convex polytopes is a convex polytope. -/
theorem IsPolytope.euclideanLOneSum {d₁ d₂ : ℕ} {P₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {P₂ : Set (EuclideanSpace ℝ (Fin d₂))} (h₁ : IsPolytope P₁) (h₂ : IsPolytope P₂) :
    IsPolytope (Convex.euclideanLOneSum P₁ P₂) := by
  classical
  obtain ⟨S₁, rfl⟩ := isPolytope_iff.mp h₁; obtain ⟨S₂, rfl⟩ := isPolytope_iff.mp h₂
  exact isPolytope_iff.mpr ⟨S₁.image euclideanInl ∪ S₂.image euclideanInr,
    euclideanLOneSum_convexHull_finset S₁ S₂ _
      (by rw [Finset.coe_union, Finset.coe_image, Finset.coe_image])⟩

private lemma isFullDimensional_of_block_diffs {d₁ d₂ : ℕ}
    {P₁ : Set (EuclideanSpace ℝ (Fin d₁))} {P₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    {S : Set (EuclideanSpace ℝ (Fin (d₁ + d₂)))}
    (h₁ : IsFullDimensional P₁) (h₂ : IsFullDimensional P₂) (hSne : S.Nonempty)
    (hleft : ∀ a ∈ P₁, ∀ b ∈ P₁,
      (euclideanInl (a - b) : EuclideanSpace ℝ (Fin (d₁ + d₂))) ∈ vectorSpan ℝ S)
    (hright : ∀ a ∈ P₂, ∀ b ∈ P₂,
      (euclideanInr (a - b) : EuclideanSpace ℝ (Fin (d₁ + d₂))) ∈ vectorSpan ℝ S) :
    IsFullDimensional S := by
  obtain ⟨p₀, hp₀⟩ := hSne
  have hv₁ : vectorSpan ℝ P₁ = ⊤ := by
    rw [← direction_affineSpan, isFullDimensional_iff.mp h₁, AffineSubspace.direction_top]
  have hv₂ : vectorSpan ℝ P₂ = ⊤ := by
    rw [← direction_affineSpan, isFullDimensional_iff.mp h₂, AffineSubspace.direction_top]
  have hspan {E : Type} [AddCommGroup E] [Module ℝ E] (L : E →ₗ[ℝ] _) {P : Set E}
      (hL : ∀ a ∈ P, ∀ b ∈ P, L (a - b) ∈ vectorSpan ℝ S) (v : E) (hv : v ∈ vectorSpan ℝ P) :
      L v ∈ vectorSpan ℝ S := by
    rw [vectorSpan_def] at hv
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact (vectorSpan ℝ S).add_mem hx hy)
      (fun r x _ hx ↦ by rw [map_smul]; exact (vectorSpan ℝ S).smul_mem r hx) hv
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simpa [vsub_eq_sub] using hL a ha b hb
  rw [isFullDimensional_iff, ← AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨p₀, subset_affineSpan ℝ _ hp₀⟩, direction_affineSpan, eq_top_iff]
  intro z _
  simpa using (vectorSpan ℝ S).add_mem
    (hspan euclideanInl.toLinearMap hleft (euclideanFst z) (hv₁ ▸ Submodule.mem_top))
    (hspan euclideanInr.toLinearMap hright (euclideanSnd z) (hv₂ ▸ Submodule.mem_top))

/-- The orthogonal $\ell_\infty$-sum of two full-dimensional sets is full-dimensional. -/
theorem IsFullDimensional.euclideanLInfSum {d₁ d₂ : ℕ} {P₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {P₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (h₁ : IsFullDimensional P₁) (h₂ : IsFullDimensional P₂) :
    IsFullDimensional (Convex.euclideanLInfSum P₁ P₂) := by
  obtain ⟨p₁, hp₁⟩ := isFullDimensional_nonempty h₁
  obtain ⟨p₂, hp₂⟩ := isFullDimensional_nonempty h₂
  exact isFullDimensional_of_block_diffs h₁ h₂
    ⟨euclideanInl p₁ + euclideanInr p₂, by simp [hp₁, hp₂]⟩
    (fun a ha b hb ↦ by
      have ha' : (euclideanInl a + euclideanInr p₂ : EuclideanSpace ℝ (Fin (d₁ + d₂))) ∈
          Convex.euclideanLInfSum P₁ P₂ := by simp [ha, hp₂]
      have hb' : (euclideanInl b + euclideanInr p₂ : EuclideanSpace ℝ (Fin (d₁ + d₂))) ∈
          Convex.euclideanLInfSum P₁ P₂ := by simp [hb, hp₂]
      simpa [map_sub] using vsub_mem_vectorSpan ℝ ha' hb')
    (fun a ha b hb ↦ by
      have ha' : (euclideanInl p₁ + euclideanInr a : EuclideanSpace ℝ (Fin (d₁ + d₂))) ∈
          Convex.euclideanLInfSum P₁ P₂ := by simp [hp₁, ha]
      have hb' : (euclideanInl p₁ + euclideanInr b : EuclideanSpace ℝ (Fin (d₁ + d₂))) ∈
          Convex.euclideanLInfSum P₁ P₂ := by simp [hp₁, hb]
      simpa [map_sub] using vsub_mem_vectorSpan ℝ ha' hb')

/-- The orthogonal $\ell_1$-sum of two full-dimensional sets is full-dimensional. -/
theorem IsFullDimensional.euclideanLOneSum {d₁ d₂ : ℕ} {P₁ : Set (EuclideanSpace ℝ (Fin d₁))}
    {P₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (h₁ : IsFullDimensional P₁) (h₂ : IsFullDimensional P₂) :
    IsFullDimensional (Convex.euclideanLOneSum P₁ P₂) := by
  obtain ⟨p₁, hp₁⟩ := isFullDimensional_nonempty h₁
  exact isFullDimensional_of_block_diffs h₁ h₂
    ⟨euclideanInl p₁, subset_convexHull ℝ _ (Or.inl ⟨p₁, hp₁, rfl⟩)⟩
    (fun a ha b hb ↦ by
      have ha' : (euclideanInl a : EuclideanSpace ℝ (Fin (d₁ + d₂))) ∈
          Convex.euclideanLOneSum P₁ P₂ := subset_convexHull ℝ _ (Or.inl ⟨a, ha, rfl⟩)
      have hb' : (euclideanInl b : EuclideanSpace ℝ (Fin (d₁ + d₂))) ∈
          Convex.euclideanLOneSum P₁ P₂ := subset_convexHull ℝ _ (Or.inl ⟨b, hb, rfl⟩)
      simpa [map_sub] using vsub_mem_vectorSpan ℝ ha' hb')
    (fun a ha b hb ↦ by
      have ha' : (euclideanInr a : EuclideanSpace ℝ (Fin (d₁ + d₂))) ∈
          Convex.euclideanLOneSum P₁ P₂ := subset_convexHull ℝ _ (Or.inr ⟨a, ha, rfl⟩)
      have hb' : (euclideanInr b : EuclideanSpace ℝ (Fin (d₁ + d₂))) ∈
          Convex.euclideanLOneSum P₁ P₂ := subset_convexHull ℝ _ (Or.inr ⟨b, hb, rfl⟩)
      simpa [map_sub] using vsub_mem_vectorSpan ℝ ha' hb')

/-- **Polarity of orthogonal $\ell_1$-sums**: the one-sided polar of an orthogonal $\ell_1$-sum is
the orthogonal $\ell_\infty$-sum of the one-sided polars. -/
@[simp, grind =]
theorem oneSidedPolar_euclideanLOneSum {d₁ d₂ : ℕ} (P₁ : Set (EuclideanSpace ℝ (Fin d₁)))
    (P₂ : Set (EuclideanSpace ℝ (Fin d₂))) :
    InnerProductSpace.oneSidedPolar (euclideanLOneSum P₁ P₂) =
      euclideanLInfSum (InnerProductSpace.oneSidedPolar P₁)
        (InnerProductSpace.oneSidedPolar P₂) := by
  ext z
  rw [euclideanLOneSum_def, InnerProductSpace.oneSidedPolar_eq_innerₗ,
    LinearMap.oneSidedPolar_convexHull, LinearMap.oneSidedPolar_union, mem_inter_iff,
    LinearMap.mem_oneSidedPolar, LinearMap.mem_oneSidedPolar, mem_euclideanLInfSum_iff,
    InnerProductSpace.mem_oneSidedPolar, InnerProductSpace.mem_oneSidedPolar]
  simp

private lemma isCompact_convexHull_union_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A B : Set E} (hAc : IsCompact A) (hAconv : Convex ℝ A) (hAne : A.Nonempty)
    (hBc : IsCompact B) (hBconv : Convex ℝ B) (hBne : B.Nonempty) :
    IsCompact (convexHull ℝ (A ∪ B)) := by
  rw [hAconv.convexHull_union hBconv hAne hBne]
  have heq : convexJoin ℝ A B =
      (fun p : ℝ × E × E ↦ (1 - p.1) • p.2.1 + p.1 • p.2.2) '' (Icc (0 : ℝ) 1 ×ˢ A ×ˢ B) := by
    ext z; simp only [mem_convexJoin, mem_image, Prod.exists, mem_prod]
    exact ⟨fun ⟨a, ha, b, hb, u, v, hu, hv, huv, h⟩ ↦
      ⟨v, a, b, ⟨⟨hv, by linarith⟩, ha, hb⟩, by rw [show 1 - v = u by linarith, h]⟩,
      fun ⟨t, a, b, ⟨⟨ht0, ht1⟩, ha, hb⟩, h⟩ ↦
        ⟨a, ha, b, hb, 1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, h⟩⟩
  rw [heq]
  exact (isCompact_Icc.prod (hAc.prod hBc)).image <|
    ((continuous_const.sub continuous_fst).smul (continuous_fst.comp continuous_snd)).add
      (continuous_fst.smul (continuous_snd.comp continuous_snd))

/-- **Polarity of orthogonal $\ell_\infty$-sums** for compact convex sets containing `0` in their
interiors: `(euclideanLInfSum P₁ P₂)° = euclideanLOneSum P₁° P₂°`. -/
theorem oneSidedPolar_euclideanLInfSum_of_zero_mem_interior {d₁ d₂ : ℕ}
    {P₁ : Set (EuclideanSpace ℝ (Fin d₁))} {P₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (h₁conv : Convex ℝ P₁) (h₁comp : IsCompact P₁) (h₁0 : (0 : _) ∈ interior P₁)
    (h₂conv : Convex ℝ P₂) (h₂comp : IsCompact P₂) (h₂0 : (0 : _) ∈ interior P₂) :
    InnerProductSpace.oneSidedPolar (euclideanLInfSum P₁ P₂) =
      euclideanLOneSum (InnerProductSpace.oneSidedPolar P₁)
        (InnerProductSpace.oneSidedPolar P₂) := by
  let K₁ : ConvexBody (EuclideanSpace ℝ (Fin d₁)) := ⟨P₁, h₁conv, h₁comp, ⟨0, interior_subset h₁0⟩⟩
  let K₂ : ConvexBody (EuclideanSpace ℝ (Fin d₂)) := ⟨P₂, h₂conv, h₂comp, ⟨0, interior_subset h₂0⟩⟩
  let Q := euclideanLOneSum (InnerProductSpace.oneSidedPolar P₁)
    (InnerProductSpace.oneSidedPolar P₂)
  have hQ_polar : InnerProductSpace.oneSidedPolar Q = euclideanLInfSum P₁ P₂ := by
    rw [oneSidedPolar_euclideanLOneSum,
      InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
        h₁comp.isClosed h₁conv (interior_subset h₁0),
      InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
        h₂comp.isClosed h₂conv (interior_subset h₂0)]
  have hQ_comp : IsCompact Q := isCompact_convexHull_union_of_isCompact
    ((K₁.isCompact_oneSidedPolar h₁0).image euclideanInl.continuous)
    ((InnerProductSpace.convex_oneSidedPolar P₁).linear_image euclideanInl.toLinearMap)
    ⟨0, 0, InnerProductSpace.zero_mem_oneSidedPolar P₁, map_zero _⟩
    ((K₂.isCompact_oneSidedPolar h₂0).image euclideanInr.continuous)
    ((InnerProductSpace.convex_oneSidedPolar P₂).linear_image euclideanInr.toLinearMap)
    ⟨0, 0, InnerProductSpace.zero_mem_oneSidedPolar P₂, map_zero _⟩
  have h0Q : (0 : EuclideanSpace ℝ (Fin (d₁ + d₂))) ∈ Q :=
    subset_convexHull ℝ _ (Or.inl ⟨0, InnerProductSpace.zero_mem_oneSidedPolar P₁, map_zero _⟩)
  rw [← hQ_polar, InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
    hQ_comp.isClosed (convex_euclideanLOneSum _ _) h0Q]

/-- **Polarity of orthogonal $\ell_\infty$-sums** for full-dimensional origin-symmetric convex
polytopes: `(euclideanLInfSum P₁ P₂)° = euclideanLOneSum P₁° P₂°`. -/
theorem oneSidedPolar_euclideanLInfSum {d₁ d₂ : ℕ}
    {P₁ : Set (EuclideanSpace ℝ (Fin d₁))} {P₂ : Set (EuclideanSpace ℝ (Fin d₂))}
    (h₁poly : IsPolytope P₁) (h₁full : IsFullDimensional P₁) (h₁neg : -P₁ = P₁)
    (h₂poly : IsPolytope P₂) (h₂full : IsFullDimensional P₂) (h₂neg : -P₂ = P₂) :
    InnerProductSpace.oneSidedPolar (euclideanLInfSum P₁ P₂) =
      euclideanLOneSum (InnerProductSpace.oneSidedPolar P₁)
        (InnerProductSpace.oneSidedPolar P₂) :=
  oneSidedPolar_euclideanLInfSum_of_zero_mem_interior
    h₁poly.convex h₁poly.isCompact
    (zero_mem_interior_of_convex_isFullDimensional_neg_eq h₁poly.convex h₁full h₁neg)
    h₂poly.convex h₂poly.isCompact
    (zero_mem_interior_of_convex_isFullDimensional_neg_eq h₂poly.convex h₂full h₂neg)

end BlockSums

/-! ### 3. Axis-aligned and general Hanner polytopes -/

section HannerPolytopes

/-- Inductive predicate for **axis-aligned Hanner polytopes** in `EuclideanSpace ℝ (Fin d)`:
generated from `symmUnitCube 0` and `symmUnitCube 1` via positive-dimensional orthogonal
$\ell_\infty$-sums and $\ell_1$-sums. -/
inductive IsAxisHannerPolytope : ∀ {d : ℕ}, Set (EuclideanSpace ℝ (Fin d)) → Prop
  /-- The $0$-dimensional symmetric unit cube `{0}` is an axis-aligned Hanner polytope. -/
  | zero : IsAxisHannerPolytope (symmUnitCube 0)
  /-- The $1$-dimensional symmetric unit interval `[-1, 1]` is an axis-aligned Hanner polytope. -/
  | one : IsAxisHannerPolytope (symmUnitCube 1)
  /-- The orthogonal $\ell_\infty$-sum of positive-dimensional axis-aligned Hanner polytopes is an
  axis-aligned Hanner polytope. -/
  | lInfSum : ∀ {d₁ d₂ : ℕ} {P₁ : Set (EuclideanSpace ℝ (Fin d₁))}
      {P₂ : Set (EuclideanSpace ℝ (Fin d₂))},
      0 < d₁ → 0 < d₂ → IsAxisHannerPolytope P₁ → IsAxisHannerPolytope P₂ →
      IsAxisHannerPolytope (euclideanLInfSum P₁ P₂)
  /-- The orthogonal $\ell_1$-sum of positive-dimensional axis-aligned Hanner polytopes is an
  axis-aligned Hanner polytope. -/
  | lOneSum : ∀ {d₁ d₂ : ℕ} {P₁ : Set (EuclideanSpace ℝ (Fin d₁))}
      {P₂ : Set (EuclideanSpace ℝ (Fin d₂))},
      0 < d₁ → 0 < d₂ → IsAxisHannerPolytope P₁ → IsAxisHannerPolytope P₂ →
      IsAxisHannerPolytope (euclideanLOneSum P₁ P₂)

/-- A subset `P` of `EuclideanSpace ℝ (Fin d)` is a **Hanner polytope** if it is the image of an
axis-aligned Hanner polytope under a linear equivalence of `EuclideanSpace ℝ (Fin d)`. -/
def IsHannerPolytope {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ Q : Set (EuclideanSpace ℝ (Fin d)), IsAxisHannerPolytope Q ∧
    ∃ e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d), P = e '' Q

/-- Definitional unfolding of `Convex.IsHannerPolytope`. -/
theorem isHannerPolytope_def {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    IsHannerPolytope P =
      (∃ Q : Set (EuclideanSpace ℝ (Fin d)), IsAxisHannerPolytope Q ∧
        ∃ e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d), P = e '' Q) := rfl

@[simp, grind =]
theorem isHannerPolytope_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} :
    IsHannerPolytope P ↔
      ∃ Q : Set (EuclideanSpace ℝ (Fin d)), IsAxisHannerPolytope Q ∧
        ∃ e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d), P = e '' Q := Iff.rfl

/-- Every axis-aligned Hanner polytope is a Hanner polytope. -/
theorem IsAxisHannerPolytope.isHannerPolytope {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsAxisHannerPolytope P) : IsHannerPolytope P :=
  ⟨P, hP, LinearEquiv.refl ℝ _, (Set.image_id P).symm⟩

private noncomputable def unitVecOne : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ (1 : ℝ))

@[simp] private lemma unitVecOne_apply (i : Fin 1) : unitVecOne i = 1 := rfl

private lemma symmUnitCube_zero_eq_singleton :
    symmUnitCube 0 = ({0} : Set (EuclideanSpace ℝ (Fin 0))) := by
  ext x
  exact ⟨fun _ ↦ mem_singleton_iff.mpr (Subsingleton.elim x 0),
    fun hx ↦ (mem_singleton_iff.mp hx) ▸ zero_mem_symmUnitCube 0⟩

private lemma symmUnitCube_one_eq_segment :
    symmUnitCube 1 = segment ℝ (-unitVecOne) unitVecOne := by
  ext x; rw [mem_symmUnitCube_iff]
  refine ⟨fun hx ↦ ?_, fun hx i ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := abs_le.mp (hx 0)
    refine ⟨(1 - x 0) / 2, (1 + x 0) / 2, by linarith, by linarith, by ring, ?_⟩
    ext i; rw [Fin.eq_zero i]; simp; ring
  · rw [Fin.eq_zero i]; obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, unitVecOne_apply, smul_eq_mul,
      mul_one, mul_neg]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma isFullDimensional_symmUnitCube (n : ℕ) : IsFullDimensional (symmUnitCube n) :=
  isFullDimensional_iff.mpr <|
    (isConvexBody_symmUnitCube n).convex.interior_nonempty_iff_affineSpan_eq_top.mp
      (isConvexBody_symmUnitCube n).nonempty_interior

/-- Every axis-aligned Hanner polytope is a convex polytope. -/
theorem IsAxisHannerPolytope.isPolytope {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsAxisHannerPolytope P) : IsPolytope P := by
  induction hP with
  | zero => rw [symmUnitCube_zero_eq_singleton]; exact isPolytope_singleton 0
  | one => rw [symmUnitCube_one_eq_segment]; exact isPolytope_segment _ _
  | lInfSum _ _ _ _ ih₁ ih₂ => exact ih₁.euclideanLInfSum ih₂
  | lOneSum _ _ _ _ ih₁ ih₂ => exact ih₁.euclideanLOneSum ih₂

/-- Every axis-aligned Hanner polytope is full-dimensional. -/
theorem IsAxisHannerPolytope.isFullDimensional {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsAxisHannerPolytope P) : IsFullDimensional P := by
  induction hP with
  | zero => exact isFullDimensional_symmUnitCube 0
  | one => exact isFullDimensional_symmUnitCube 1
  | lInfSum _ _ _ _ ih₁ ih₂ => exact ih₁.euclideanLInfSum ih₂
  | lOneSum _ _ _ _ ih₁ ih₂ => exact ih₁.euclideanLOneSum ih₂

/-- Every axis-aligned Hanner polytope is origin-symmetric (`-P = P`). -/
theorem IsAxisHannerPolytope.neg_eq {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsAxisHannerPolytope P) : -P = P := by
  induction hP with
  | zero => exact neg_symmUnitCube 0
  | one => exact neg_symmUnitCube 1
  | lInfSum _ _ _ _ ih₁ ih₂ => exact neg_euclideanLInfSum_eq_of_neg_eq ih₁ ih₂
  | lOneSum _ _ _ _ ih₁ ih₂ => exact neg_euclideanLOneSum_eq_of_neg_eq ih₁ ih₂

/-- Every axis-aligned Hanner polytope contains `0` in its interior. -/
theorem IsAxisHannerPolytope.zero_mem_interior {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsAxisHannerPolytope P) : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P :=
  zero_mem_interior_of_convex_isFullDimensional_neg_eq
    hP.isPolytope.convex hP.isFullDimensional hP.neg_eq

/-- Every axis-aligned Hanner polytope is a full-dimensional convex body. -/
theorem IsAxisHannerPolytope.isConvexBody {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsAxisHannerPolytope P) : IsConvexBody P :=
  isConvexBody_iff.mpr ⟨hP.isPolytope.convex, hP.isPolytope.isCompact, ⟨0, hP.zero_mem_interior⟩⟩

private lemma oneSidedPolar_symmUnitCube (n : ℕ) :
    InnerProductSpace.oneSidedPolar (symmUnitCube n) =
      (ConvexBody.euclideanUnitCrosspolytope n : Set (EuclideanSpace ℝ (Fin n))) := by
  have hcube : symmUnitCube n = (ConvexBody.euclideanUnitCube n : Set _) := by
    rw [ConvexBody.coe_euclideanUnitCube, symmUnitCube_def]
  rw [hcube, ← ConvexBody.coe_polarBody (ConvexBody.euclideanUnitCube n)
    (ConvexBody.zero_mem_interior_euclideanUnitCube n), ConvexBody.polarBody_euclideanUnitCube]

private lemma oneSidedPolar_symmUnitCube_zero :
    InnerProductSpace.oneSidedPolar (symmUnitCube 0) = symmUnitCube 0 := by
  rw [oneSidedPolar_symmUnitCube, ConvexBody.coe_euclideanUnitCrosspolytope, symmUnitCube_def]
  ext x; simp

private lemma oneSidedPolar_symmUnitCube_one :
    InnerProductSpace.oneSidedPolar (symmUnitCube 1) = symmUnitCube 1 := by
  rw [oneSidedPolar_symmUnitCube, ConvexBody.coe_euclideanUnitCrosspolytope, symmUnitCube_def]
  ext x; simp [Fin.forall_fin_one]

/-- The one-sided polar of an axis-aligned Hanner polytope is an axis-aligned Hanner polytope. -/
theorem IsAxisHannerPolytope.oneSidedPolar {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsAxisHannerPolytope P) : IsAxisHannerPolytope (InnerProductSpace.oneSidedPolar P) := by
  induction hP with
  | zero => rw [oneSidedPolar_symmUnitCube_zero]; exact .zero
  | one => rw [oneSidedPolar_symmUnitCube_one]; exact .one
  | lInfSum hd₁ hd₂ h₁ h₂ ih₁ ih₂ =>
    rw [oneSidedPolar_euclideanLInfSum h₁.isPolytope h₁.isFullDimensional h₁.neg_eq
      h₂.isPolytope h₂.isFullDimensional h₂.neg_eq]
    exact .lOneSum hd₁ hd₂ ih₁ ih₂
  | lOneSum hd₁ hd₂ _ _ ih₁ ih₂ =>
    rw [oneSidedPolar_euclideanLOneSum]
    exact .lInfSum hd₁ hd₂ ih₁ ih₂

/-- The image of a Hanner polytope under a linear equivalence is a Hanner polytope. -/
theorem IsHannerPolytope.image_linearEquiv {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsHannerPolytope P) (e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsHannerPolytope (e '' P) := by
  obtain ⟨Q, hQ, e', rfl⟩ := hP
  exact ⟨Q, hQ, e'.trans e, by rw [← Set.image_comp]; rfl⟩

/-- Linear equivalences preserve and reflect `IsHannerPolytope`. -/
theorem isHannerPolytope_image_linearEquiv_iff {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : Set (EuclideanSpace ℝ (Fin d))) :
    IsHannerPolytope (e '' P) ↔ IsHannerPolytope P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_linearEquiv e⟩
  have hinv : e.symm '' (e '' P) = P := by ext x; simp
  exact hinv ▸ h.image_linearEquiv e.symm

/-- Every Hanner polytope is a convex polytope. -/
theorem IsHannerPolytope.isPolytope {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsHannerPolytope P) : IsPolytope P := by
  obtain ⟨Q, hQ, e, rfl⟩ := hP; exact hQ.isPolytope.image_linearMap e.toLinearMap

/-- Every Hanner polytope is full-dimensional. -/
theorem IsHannerPolytope.isFullDimensional {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsHannerPolytope P) : IsFullDimensional P := by
  obtain ⟨Q, hQ, e, rfl⟩ := hP; rw [isFullDimensional_iff]
  have himg : (e '' Q) = e.toAffineEquiv.toAffineMap '' Q := rfl
  rw [himg, ← AffineSubspace.map_span, isFullDimensional_iff.mp hQ.isFullDimensional, eq_top_iff]
  rintro x _; exact ⟨e.symm x, trivial, by simp⟩

/-- Every Hanner polytope is origin-symmetric (`-P = P`). -/
theorem IsHannerPolytope.neg_eq {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsHannerPolytope P) : -P = P := by
  obtain ⟨Q, hQ, e, rfl⟩ := hP
  have hneg : -(e '' Q) = e '' (-Q) := by
    ext y; simp only [mem_neg, mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨-x, neg_mem_neg.mpr (by simpa using hx), by
      simpa [map_neg] using congrArg Neg.neg hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨-x, mem_neg.mp hx, by rw [map_neg, hxy]⟩⟩
  rw [hneg, hQ.neg_eq]

/-- Every Hanner polytope contains `0` in its interior. -/
theorem IsHannerPolytope.zero_mem_interior {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsHannerPolytope P) : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior P :=
  zero_mem_interior_of_convex_isFullDimensional_neg_eq
    hP.isPolytope.convex hP.isFullDimensional hP.neg_eq

/-- Every Hanner polytope is a full-dimensional convex body. -/
theorem IsHannerPolytope.isConvexBody {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsHannerPolytope P) : IsConvexBody P :=
  isConvexBody_iff.mpr ⟨hP.isPolytope.convex, hP.isPolytope.isCompact, ⟨0, hP.zero_mem_interior⟩⟩

private noncomputable def adjointInvLinearEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (e : E ≃ₗ[ℝ] E) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofLinearMap (LinearMap.adjoint e.symm.toLinearMap) (LinearMap.adjoint e.toLinearMap)
    (LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right,
        LinearMap.id_apply]; simp)
    (LinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right,
        LinearMap.id_apply]; simp)

private lemma oneSidedPolar_image_linearEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (e : E ≃ₗ[ℝ] E) (S : Set E) :
    InnerProductSpace.oneSidedPolar (e '' S) =
      adjointInvLinearEquiv e '' InnerProductSpace.oneSidedPolar S := by
  ext y; rw [InnerProductSpace.mem_oneSidedPolar, mem_image]
  refine ⟨fun hy ↦ ⟨(adjointInvLinearEquiv e).symm y,
    InnerProductSpace.mem_oneSidedPolar.mpr fun x hx ↦ ?_,
    (adjointInvLinearEquiv e).apply_symm_apply y⟩, ?_⟩
  · change ⟪x, LinearMap.adjoint e.toLinearMap y⟫ ≤ 1
    rw [LinearMap.adjoint_inner_right]; exact hy (e x) ⟨x, hx, rfl⟩
  · rintro ⟨w, hw, rfl⟩ _ ⟨x, hx, rfl⟩
    have h1 : ⟪e x, adjointInvLinearEquiv e w⟫ =
        ⟪x, (adjointInvLinearEquiv e).symm (adjointInvLinearEquiv e w)⟫ := by
      change ⟪e.toLinearMap x, adjointInvLinearEquiv e w⟫ =
        ⟪x, LinearMap.adjoint e.toLinearMap (adjointInvLinearEquiv e w)⟫
      rw [LinearMap.adjoint_inner_right]
    rw [h1, LinearEquiv.symm_apply_apply]; exact InnerProductSpace.mem_oneSidedPolar.mp hw x hx

/-- **Polar duality of Hanner polytopes**: if `P` is a Hanner polytope, then its polar body `P°`
is also a Hanner polytope. -/
theorem IsHannerPolytope.oneSidedPolar {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsHannerPolytope P) : IsHannerPolytope (InnerProductSpace.oneSidedPolar P) := by
  obtain ⟨Q, hQ, e, rfl⟩ := hP; rw [oneSidedPolar_image_linearEquiv]
  exact ⟨InnerProductSpace.oneSidedPolar Q, hQ.oneSidedPolar, adjointInvLinearEquiv e, rfl⟩

private lemma symmUnitCube_succ_eq_lInfSum (d : ℕ) :
    symmUnitCube (d + 1) = euclideanLInfSum (symmUnitCube d) (symmUnitCube 1) := by
  ext z
  rw [mem_symmUnitCube_iff, mem_euclideanLInfSum_iff, mem_symmUnitCube_iff, mem_symmUnitCube_iff]
  refine ⟨fun hz ↦ ⟨fun i ↦ hz (Fin.castAdd 1 i), fun j ↦ hz (Fin.natAdd d j)⟩,
    fun ⟨h₁, h₂⟩ k ↦ ?_⟩
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
  · simpa [finSumFinEquiv_apply_left] using h₁ i
  · simpa [finSumFinEquiv_apply_right] using h₂ j

/-- Every symmetric unit cube `symmUnitCube d` is an axis-aligned Hanner polytope. -/
theorem isAxisHannerPolytope_symmUnitCube (d : ℕ) : IsAxisHannerPolytope (symmUnitCube d) := by
  induction d with
  | zero => exact .zero
  | succ n ih =>
    rcases n with _ | m
    · exact .one
    · rw [symmUnitCube_succ_eq_lInfSum (m + 1)]
      exact .lInfSum (Nat.succ_pos m) zero_lt_one ih .one

/-- Every symmetric unit cube `symmUnitCube d` is a Hanner polytope. -/
theorem isHannerPolytope_symmUnitCube (d : ℕ) : IsHannerPolytope (symmUnitCube d) :=
  (isAxisHannerPolytope_symmUnitCube d).isHannerPolytope

/-- Every standard Euclidean cross-polytope `ConvexBody.euclideanUnitCrosspolytope d` is an
axis-aligned Hanner polytope. -/
theorem isAxisHannerPolytope_euclideanUnitCrosspolytope (d : ℕ) :
    IsAxisHannerPolytope
      (ConvexBody.euclideanUnitCrosspolytope d : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [← oneSidedPolar_symmUnitCube d]; exact (isAxisHannerPolytope_symmUnitCube d).oneSidedPolar

/-- Every standard Euclidean cross-polytope `ConvexBody.euclideanUnitCrosspolytope d` is a Hanner
polytope. -/
theorem isHannerPolytope_euclideanUnitCrosspolytope (d : ℕ) :
    IsHannerPolytope
      (ConvexBody.euclideanUnitCrosspolytope d : Set (EuclideanSpace ℝ (Fin d))) :=
  (isAxisHannerPolytope_euclideanUnitCrosspolytope d).isHannerPolytope

end HannerPolytopes

/-! ### 4. Hanner face polytopes and full-dimensional simplices -/

section HannerFacePolytopes

/-- A subset `P` of `EuclideanSpace ℝ (Fin d)` is a **Hanner face polytope** if there exist an
ambient dimension `N`, a Hanner polytope `H ⊆ ℝ^N`, a `d`-dimensional face `F` of `H`, and an
injective affine map `f : ℝ^d →ᵃ[ℝ] ℝ^N` mapping `P` onto `F`. -/
def IsHannerFacePolytope {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (N : ℕ) (H F : Set (EuclideanSpace ℝ (Fin N))),
    IsHannerPolytope H ∧ IsKFace H d F ∧
      ∃ f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N),
        Function.Injective f ∧ F = f '' P

/-- Definitional unfolding of `Convex.IsHannerFacePolytope`. -/
theorem isHannerFacePolytope_def {d : ℕ} (P : Set (EuclideanSpace ℝ (Fin d))) :
    IsHannerFacePolytope P =
      (∃ (N : ℕ) (H F : Set (EuclideanSpace ℝ (Fin N))),
        IsHannerPolytope H ∧ IsKFace H d F ∧
          ∃ f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N),
            Function.Injective f ∧ F = f '' P) := rfl

@[simp, grind =]
theorem isHannerFacePolytope_iff {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))} :
    IsHannerFacePolytope P ↔
      ∃ (N : ℕ) (H F : Set (EuclideanSpace ℝ (Fin N))),
        IsHannerPolytope H ∧ IsKFace H d F ∧
          ∃ f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin N),
            Function.Injective f ∧ F = f '' P := Iff.rfl

/-- Every Hanner polytope is a Hanner face polytope (as the improper `d`-face of itself). -/
theorem IsHannerPolytope.isHannerFacePolytope {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsHannerPolytope P) : IsHannerFacePolytope P := by
  refine ⟨d, P, P, hP, isKFace_iff.mpr ⟨isFace_self P, ⟨0, interior_subset hP.zero_mem_interior⟩,
    ?_⟩, AffineMap.id ℝ _, Function.injective_id, (Set.image_id P).symm⟩
  rw [affineDim_eq_finrank_direction_affineSpan, isFullDimensional_iff.mp hP.isFullDimensional,
    AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]

private lemma injective_linear_of_injective_affineMap {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {f : E₁ →ᵃ[ℝ] E₂} (hf : Function.Injective f) : Function.Injective f.linear := by
  intro v₁ v₂ hv
  have h1 : f (v₁ +ᵥ (0 : E₁)) = f (v₂ +ᵥ (0 : E₁)) := by rw [f.map_vadd, f.map_vadd, hv]
  simpa using hf h1

private lemma finrank_map_of_injective {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {L : E₁ →ₗ[ℝ] E₂} (hL : Function.Injective L)
    (W : Submodule ℝ E₁) : Module.finrank ℝ (W.map L) = Module.finrank ℝ W := by
  have hrng : W.map L = LinearMap.range (L.comp W.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hrng]; exact LinearMap.finrank_range_of_inj (hL.comp Subtype.val_injective)

private lemma exists_affine_leftInverse {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    (f : E₁ →ᵃ[ℝ] E₂) (hf : Function.Injective f) :
    ∃ g : E₂ →ᵃ[ℝ] E₁, ∀ x : E₁, g (f x) = x := by
  let L := f.linear
  have hLinj : Function.Injective L := injective_linear_of_injective_affineMap hf
  have hgram : Function.Injective ((LinearMap.adjoint L).comp L) := fun x y hxy ↦ by
    have hsub : ((LinearMap.adjoint L).comp L) (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have h0 : ⟪L (x - y), L (x - y)⟫ = 0 := by
      rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, hsub, inner_zero_left]
    exact sub_eq_zero.mp (hLinj (by rw [inner_self_eq_zero.mp h0, map_zero]))
  let eGram := LinearEquiv.ofInjectiveEndo ((LinearMap.adjoint L).comp L) hgram
  let gLin : E₂ →ₗ[ℝ] E₁ := eGram.symm.toLinearMap.comp (LinearMap.adjoint L)
  refine ⟨{ toFun := fun y ↦ gLin (y - f 0), linear := gLin,
            map_vadd' := fun p v ↦ by
              simp only [vadd_eq_add]; rw [show v + p - f 0 = v + (p - f 0) by abel, map_add] },
    fun x ↦ ?_⟩
  have hfx : f x - f 0 = L x := by
    have h := f.map_vadd 0 x; simp only [vadd_eq_add, add_zero] at h; rw [h, add_sub_cancel_right]
  change gLin (f x - f 0) = x; rw [hfx]; exact eGram.symm_apply_apply x

/-- Every Hanner face polytope is a convex polytope. -/
theorem IsHannerFacePolytope.isPolytope {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsHannerFacePolytope P) : IsPolytope P := by
  classical
  obtain ⟨N, H, F, hH, hF, f, hf, hFP⟩ := hP
  obtain ⟨hFace, -, -⟩ := isKFace_iff.mp hF
  obtain ⟨S, hS⟩ := isPolytope_iff.mp (hH.isPolytope.of_isFace hFace)
  obtain ⟨g, hg⟩ := exists_affine_leftInverse f hf
  have hPeq : P = g '' F := by rw [hFP, ← Set.image_comp]; ext x; simp [Function.comp_apply, hg]
  rw [hPeq, ← hS]
  exact isPolytope_iff.mpr ⟨S.image g, by rw [Finset.coe_image, g.image_convexHull]⟩

/-- Every Hanner face polytope is full-dimensional. -/
theorem IsHannerFacePolytope.isFullDimensional {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsHannerFacePolytope P) : IsFullDimensional P := by
  obtain ⟨N, H, F, -, hF, f, hf, hFP⟩ := hP
  obtain ⟨-, hFne, hFdim⟩ := isKFace_iff.mp hF
  obtain ⟨y, hy⟩ := hFne; rw [hFP] at hy; obtain ⟨x₀, hx₀, -⟩ := hy
  have hLinj : Function.Injective f.linear := injective_linear_of_injective_affineMap hf
  have hvspan : vectorSpan ℝ F = (vectorSpan ℝ P).map f.linear := by
    rw [hFP]; exact (f.map_vectorSpan (s := P)).symm
  have hrank : Module.finrank ℝ (vectorSpan ℝ P) = d := by
    rw [← finrank_map_of_injective hLinj, ← hvspan, ← affineDim_def, hFdim]
  have htop : vectorSpan ℝ P = ⊤ :=
    Submodule.eq_top_of_finrank_eq (hrank.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d)).symm)
  rw [isFullDimensional_iff, ← AffineSubspace.direction_eq_top_iff_of_nonempty
    ⟨x₀, subset_affineSpan ℝ _ hx₀⟩, direction_affineSpan]
  exact htop

/-- Every Hanner face polytope is a full-dimensional convex body. -/
theorem IsHannerFacePolytope.isConvexBody {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsHannerFacePolytope P) : IsConvexBody P :=
  isConvexBody_iff.mpr ⟨hP.isPolytope.convex, hP.isPolytope.isCompact,
    hP.isPolytope.convex.interior_nonempty_iff_affineSpan_eq_top.mpr
      (isFullDimensional_iff.mp hP.isFullDimensional)⟩

/-- The image of a Hanner face polytope under an affine equivalence is a Hanner face polytope. -/
theorem IsHannerFacePolytope.image_affineEquiv {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsHannerFacePolytope P) (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsHannerFacePolytope (e '' P) := by
  obtain ⟨N, H, F, hH, hF, f, hf, hFP⟩ := hP
  refine ⟨N, H, F, hH, hF, f.comp e.symm.toAffineMap, hf.comp e.symm.injective, ?_⟩
  have hinv : e.symm.toAffineMap '' (e '' P) = P := by ext x; simp
  rw [AffineMap.coe_comp, Set.image_comp, hinv, hFP]

/-- Affine equivalences preserve and reflect `IsHannerFacePolytope`. -/
theorem isHannerFacePolytope_image_affineEquiv_iff {d : ℕ}
    (e : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : Set (EuclideanSpace ℝ (Fin d))) :
    IsHannerFacePolytope (e '' P) ↔ IsHannerFacePolytope P := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineEquiv e⟩
  have hinv : e.symm '' (e '' P) = P := by ext x; simp
  exact hinv ▸ h.image_affineEquiv e.symm

private noncomputable def simplexCrossEmbed (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := by
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := fun x ↦ WithLp.toLp 2 (Fin.cons (-∑ i : Fin d, x i) (fun i : Fin d ↦ x i))
      map_add' := fun x y ↦ by
        ext k; refine Fin.cases (by simp [Finset.sum_add_distrib]; ring) (fun i ↦ by simp) k
      map_smul' := fun r x ↦ by
        ext k; refine Fin.cases (by simp [Finset.mul_sum]) (fun i ↦ by simp) k }
  exact { toFun := fun x ↦ EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ) + L x, linear := L,
          map_vadd' := fun p v ↦ by simp only [vadd_eq_add, map_add]; abel }

private lemma simplexCrossEmbed_zero_coord (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    simplexCrossEmbed d x 0 = 1 - ∑ i : Fin d, x i := by simp [simplexCrossEmbed, sub_eq_add_neg]

private lemma simplexCrossEmbed_succ_coord (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    simplexCrossEmbed d x i.succ = x i := by simp [simplexCrossEmbed]

private lemma simplexCrossEmbed_injective (d : ℕ) : Function.Injective (simplexCrossEmbed d) := by
  intro x y hxy; ext i
  simpa [simplexCrossEmbed_succ_coord] using
    congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z i.succ) hxy

/-- Every standard full-dimensional simplex `TauCeti.fullSimplex d` is a Hanner face polytope,
realized as a `d`-face of the `(d + 1)`-dimensional cross-polytope. -/
theorem isHannerFacePolytope_fullSimplex (d : ℕ) :
    IsHannerFacePolytope (TauCeti.fullSimplex d) := by
  let H : Set (EuclideanSpace ℝ (Fin (d + 1))) := ConvexBody.euclideanUnitCrosspolytope (d + 1)
  let u : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let F : Set (EuclideanSpace ℝ (Fin (d + 1))) := supportFaceSet H u
  have hu_inner (z : EuclideanSpace ℝ (Fin (d + 1))) : ⟪z, u⟫ = ∑ k : Fin (d + 1), z k := by
    simp [u, PiLp.inner_apply]
  have hF_eq : F = {y : EuclideanSpace ℝ (Fin (d + 1)) | (∀ k, 0 ≤ y k) ∧ ∑ k, y k = 1} := by
    ext y; rw [mem_supportFaceSet_iff]
    simp only [H, SetLike.mem_coe, ConvexBody.mem_euclideanUnitCrosspolytope, hu_inner,
      mem_ofPred_eq]
    refine ⟨fun ⟨hy_abs, hy_max⟩ ↦ ?_, fun ⟨hy_nn, hy_sum⟩ ↦ ?_⟩
    · have he₀ : ∑ k : Fin (d + 1), |(EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) k| ≤ 1 := by
        rw [Finset.sum_eq_single 0] <;> simp +contextual
      have hge1 : 1 ≤ ∑ k : Fin (d + 1), y k := by
        simpa [Finset.sum_eq_single (0 : Fin (d + 1))] using hy_max (EuclideanSpace.single 0 1) he₀
      have hle_abs : ∑ k : Fin (d + 1), y k ≤ ∑ k : Fin (d + 1), |y k| :=
        Finset.sum_le_sum fun k _ ↦ le_abs_self (y k)
      have hall_eq := (Finset.sum_eq_sum_iff_of_le (fun k _ ↦ le_abs_self (y k))).mp (by linarith)
      exact ⟨fun k ↦ by linarith [hall_eq k (Finset.mem_univ k), abs_nonneg (y k)], by linarith⟩
    · exact ⟨by rw [Finset.sum_congr rfl fun k _ ↦ abs_of_nonneg (hy_nn k), hy_sum],
        fun z hz ↦ hy_sum ▸ (Finset.sum_le_sum fun k _ ↦ le_abs_self (z k)).trans hz⟩
  have hFP : F = simplexCrossEmbed d '' TauCeti.fullSimplex d := by
    rw [hF_eq]; ext y; simp only [mem_ofPred_eq, mem_image, TauCeti.mem_fullSimplex_iff]
    refine ⟨fun ⟨hy_nn, hy_sum⟩ ↦ ?_, fun ⟨x, ⟨hx_nn, hx_sum⟩, hxy⟩ ↦ ?_⟩
    · let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ y i.succ)
      have hx_sum : ∑ i : Fin d, x i = 1 - y 0 := by
        rw [Fin.sum_univ_succ] at hy_sum; dsimp [x]; linarith
      refine ⟨x, ⟨fun i ↦ hy_nn i.succ, by linarith [hy_nn 0]⟩, ?_⟩
      ext k; refine Fin.cases ?_ (fun i ↦ simplexCrossEmbed_succ_coord d x i) k
      rw [simplexCrossEmbed_zero_coord, hx_sum, sub_sub_cancel]
    · subst hxy
      refine ⟨fun k ↦ Fin.cases (by rw [simplexCrossEmbed_zero_coord]; linarith)
        (fun i ↦ by rw [simplexCrossEmbed_succ_coord]; exact hx_nn i) k, ?_⟩
      rw [Fin.sum_univ_succ, simplexCrossEmbed_zero_coord]; simp [simplexCrossEmbed_succ_coord]
  have hinj := simplexCrossEmbed_injective d
  have hFne : F.Nonempty := hFP ▸ ⟨simplexCrossEmbed d 0, 0, TauCeti.zero_mem_fullSimplex d, rfl⟩
  have hFdim : affineDim F = d := by
    rw [affineDim_def, hFP, ← (simplexCrossEmbed d).map_vectorSpan,
      finrank_map_of_injective (injective_linear_of_injective_affineMap hinj),
      ← direction_affineSpan,
      (by simpa using isSimplex_stdEuclideanSimplex d :
        IsSimplex (TauCeti.fullSimplex d)).affineSpan_eq_top,
      AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  exact ⟨d + 1, H, F, isHannerPolytope_euclideanUnitCrosspolytope (d + 1),
    isKFace_iff.mpr ⟨isFace_supportFaceSet H u, hFne, hFdim⟩, simplexCrossEmbed d, hinj, hFP⟩

/-- Every full-dimensional simplex in `EuclideanSpace ℝ (Fin d)` is a Hanner face polytope. -/
theorem IsSimplex.isHannerFacePolytope {d : ℕ} {P : Set (EuclideanSpace ℝ (Fin d))}
    (hP : IsSimplex P) : IsHannerFacePolytope P := by
  obtain ⟨s, rfl⟩ := isSimplex_iff_of_finiteDimensional.mp hP
  have hrank : d + 1 = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) + 1 := by
    rw [finrank_euclideanSpace_fin]
  let s' : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d := s.reindex (finCongr hrank.symm)
  have hs'_eq : s'.closedSimplex = s.closedSimplex := by
    simp [s', Affine.Simplex.closedSimplex_def, Affine.Simplex.reindex_range_points]
  let eLin : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    LinearEquiv.ofInjectiveEndo s'.coordLinear s'.coordLinear_injective
  let eAff : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
    eLin.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (s'.points 0))
  have hcoe : (eAff : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = s'.coordMap :=
    funext fun x ↦ by simp [eAff, eLin, Affine.Simplex.coordMap_eq_add_coordLinear,
      vadd_eq_add, add_comm]
  rw [← hs'_eq, ← s'.image_coordMap_fullSimplex, ← hcoe, isHannerFacePolytope_image_affineEquiv_iff]
  exact isHannerFacePolytope_fullSimplex d

end HannerFacePolytopes

/-! ### 5. Low-dimensional exact characterizations ($d = 0, 1$) -/

section LowDim

/-- In dimension $0$, `P` is a Hanner polytope iff `P` is a full-dimensional origin-symmetric
convex polytope. -/
theorem isHannerPolytope_fin_zero_iff {P : Set (EuclideanSpace ℝ (Fin 0))} :
    IsHannerPolytope P ↔ IsPolytope P ∧ IsFullDimensional P ∧ -P = P := by
  refine ⟨fun h ↦ ⟨h.isPolytope, h.isFullDimensional, h.neg_eq⟩, fun ⟨_, hfull, _⟩ ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := isFullDimensional_nonempty hfull
  have hPeq : P = symmUnitCube 0 := by
    rw [symmUnitCube_zero_eq_singleton]; ext x
    exact ⟨fun _ ↦ mem_singleton_iff.mpr (Subsingleton.elim x 0),
      fun _ ↦ Subsingleton.elim x x₀ ▸ hx₀⟩
  rw [hPeq]; exact isHannerPolytope_symmUnitCube 0

/-- In dimension $0$, `P` is a Hanner face polytope iff `P` is a full-dimensional convex
polytope. -/
theorem isHannerFacePolytope_fin_zero_iff {P : Set (EuclideanSpace ℝ (Fin 0))} :
    IsHannerFacePolytope P ↔ IsPolytope P ∧ IsFullDimensional P := by
  refine ⟨fun h ↦ ⟨h.isPolytope, h.isFullDimensional⟩, fun ⟨_, hfull⟩ ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := isFullDimensional_nonempty hfull
  have hPeq : P = symmUnitCube 0 := by
    rw [symmUnitCube_zero_eq_singleton]; ext x
    exact ⟨fun _ ↦ mem_singleton_iff.mpr (Subsingleton.elim x 0),
      fun _ ↦ Subsingleton.elim x x₀ ▸ hx₀⟩
  rw [hPeq]; exact (isHannerPolytope_symmUnitCube 0).isHannerFacePolytope

private lemma eq_coord_smul_unitVecOne (x : EuclideanSpace ℝ (Fin 1)) :
    x = x 0 • unitVecOne := by ext i; rw [Fin.eq_zero i]; simp

private lemma eq_closedSegment_of_fin_one {P : Set (EuclideanSpace ℝ (Fin 1))}
    (hP : IsPolytope P) (hfull : IsFullDimensional P) :
    ∃ a b : ℝ, a < b ∧ P = {x : EuclideanSpace ℝ (Fin 1) | a ≤ x 0 ∧ x 0 ≤ b} := by
  have hne : P.Nonempty := isFullDimensional_nonempty hfull
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) P :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.continuousOn
  obtain ⟨xmin, hxminP, hmin⟩ := hP.isCompact.exists_isMinOn hne hcont
  obtain ⟨xmax, hxmaxP, hmax⟩ := hP.isCompact.exists_isMaxOn hne hcont
  have hlt : xmin 0 < xmax 0 := lt_of_le_of_ne (hmin hxmaxP) fun heq ↦ by
    have hsub : P ⊆ {xmin} := fun x hx ↦ by
      have hx0 : x 0 = xmin 0 := le_antisymm ((hmax hx).trans_eq heq.symm) (hmin hx)
      rw [mem_singleton_iff, eq_coord_smul_unitVecOne x, eq_coord_smul_unitVecOne xmin, hx0]
    have hspan := affineSpan_mono ℝ hsub
    rw [isFullDimensional_iff.mp hfull, top_le_iff] at hspan
    have hdir : vectorSpan ℝ ({xmin} : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ := by
      rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
    have hfin : Module.finrank ℝ (vectorSpan ℝ ({xmin} : Set (EuclideanSpace ℝ (Fin 1)))) = 1 := by
      rw [hdir, finrank_top, finrank_euclideanSpace_fin]
    rw [vectorSpan_singleton, finrank_bot] at hfin; omega
  refine ⟨xmin 0, xmax 0, hlt,
    Subset.antisymm (fun x hx ↦ ⟨hmin hx, hmax hx⟩) fun x ⟨hax, hxb⟩ ↦ ?_⟩
  have hpos : 0 < xmax 0 - xmin 0 := sub_pos.mpr hlt
  let u : ℝ := (xmax 0 - x 0) / (xmax 0 - xmin 0)
  let v : ℝ := (x 0 - xmin 0) / (xmax 0 - xmin 0)
  have hx_comb : u • xmin + v • xmax = x := by
    ext i; rw [Fin.eq_zero i]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u, v]; field_simp [hpos.ne']; ring
  rw [← hx_comb]
  exact hP.convex hxminP hxmaxP (div_nonneg (by linarith) hpos.le)
    (div_nonneg (by linarith) hpos.le) (by dsimp [u, v]; field_simp [hpos.ne']; ring)

/-- In dimension $1$, `P` is a Hanner polytope iff `P` is a full-dimensional origin-symmetric
convex polytope. -/
theorem isHannerPolytope_fin_one_iff {P : Set (EuclideanSpace ℝ (Fin 1))} :
    IsHannerPolytope P ↔ IsPolytope P ∧ IsFullDimensional P ∧ -P = P := by
  refine ⟨fun h ↦ ⟨h.isPolytope, h.isFullDimensional, h.neg_eq⟩, fun ⟨hP, hfull, hneg⟩ ↦ ?_⟩
  obtain ⟨a, b, hab, hPeq⟩ := eq_closedSegment_of_fin_one hP hfull
  have hab_symm : a = -b := by
    have hnb : -(b • unitVecOne) ∈ P := hneg ▸ neg_mem_neg.mpr (by rw [hPeq]; simp [hab.le])
    have hna : -(a • unitVecOne) ∈ P := hneg ▸ neg_mem_neg.mpr (by rw [hPeq]; simp [hab.le])
    rw [hPeq] at hnb hna
    simp only [mem_ofPred_eq, PiLp.neg_apply, PiLp.smul_apply, unitVecOne_apply, smul_eq_mul,
      mul_one] at hnb hna
    linarith
  have hb_pos : 0 < b := by linarith
  have hscale : P = (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) b hb_pos.ne') ''
      symmUnitCube 1 := by
    rw [hPeq, hab_symm]; ext x
    simp only [mem_ofPred_eq, mem_image, LinearEquiv.smulOfNeZero_apply, mem_symmUnitCube_iff]
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨b⁻¹ • x, fun i ↦ ?_, smul_inv_smul₀ hb_pos.ne' x⟩, ?_⟩
    · rw [Fin.eq_zero i, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hb_pos),
        inv_mul_le_iff₀ hb_pos, mul_one, abs_le]; exact ⟨hlo, hhi⟩
    · rintro ⟨y, hy, rfl⟩
      have hy0 := abs_le.mp (hy 0); simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith, by nlinarith⟩
  rw [hscale, isHannerPolytope_image_linearEquiv_iff]
  exact isHannerPolytope_symmUnitCube 1

/-- In dimension $1$, `P` is a Hanner face polytope iff `P` is a full-dimensional convex
polytope. -/
theorem isHannerFacePolytope_fin_one_iff {P : Set (EuclideanSpace ℝ (Fin 1))} :
    IsHannerFacePolytope P ↔ IsPolytope P ∧ IsFullDimensional P := by
  refine ⟨fun h ↦ ⟨h.isPolytope, h.isFullDimensional⟩, fun ⟨hP, hfull⟩ ↦ ?_⟩
  obtain ⟨a, b, hab, hPeq⟩ := eq_closedSegment_of_fin_one hP hfull
  let r : ℝ := (b - a) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  let c : EuclideanSpace ℝ (Fin 1) := ((a + b) / 2) • unitVecOne
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) r hr.ne').toAffineEquiv.trans
      (AffineEquiv.vaddConst ℝ c)
  have he : P = e '' symmUnitCube 1 := by
    rw [hPeq]; ext x
    simp only [mem_ofPred_eq, mem_image, e, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
      LinearEquiv.smulOfNeZero_apply, AffineEquiv.vaddConst_apply, vadd_eq_add,
      mem_symmUnitCube_iff]
    refine ⟨fun ⟨hlo, hhi⟩ ↦ ⟨r⁻¹ • (x - c), fun i ↦ ?_,
      by rw [smul_inv_smul₀ hr.ne', sub_add_cancel]⟩, ?_⟩
    · rw [Fin.eq_zero i]
      simp only [c, PiLp.smul_apply, PiLp.sub_apply, unitVecOne_apply, smul_eq_mul, mul_one,
        abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, abs_le]
      exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    · rintro ⟨y, hy, rfl⟩
      have hy0 := abs_le.mp (hy 0)
      simp only [c, PiLp.add_apply, PiLp.smul_apply, unitVecOne_apply, smul_eq_mul, mul_one]
      exact ⟨by dsimp [r] at *; nlinarith, by dsimp [r] at *; nlinarith⟩
  rw [he, isHannerFacePolytope_image_affineEquiv_iff]
  exact (isHannerPolytope_symmUnitCube 1).isHannerFacePolytope

end LowDim

/-! ### 6. Planar vertex bound and the difference-simplex hexagon -/

section PlanarHexagon

private lemma image_extremePoints_linearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ₗ[ℝ] F) (s : Set E) :
    (e '' s).extremePoints ℝ = e '' s.extremePoints ℝ := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  have hseg_eq (u v : E) : e '' openSegment ℝ u v = openSegment ℝ (e u) (e v) :=
    image_openSegment ℝ e.toLinearMap.toAffineMap u v
  simp only [mem_extremePoints, e.injective.mem_set_image]
  refine and_congr_right fun _ ↦ ⟨fun h a ha b hb hseg ↦ ?_, fun h a ha b hb hseg ↦ ?_⟩
  · have h1 : e x ∈ openSegment ℝ (e a) (e b) := by rw [← hseg_eq]; exact ⟨x, hseg, rfl⟩
    obtain ⟨ha', hb'⟩ := h (e a) (e.injective.mem_set_image.mpr ha)
      (e b) (e.injective.mem_set_image.mpr hb) h1
    exact ⟨e.injective ha', e.injective hb'⟩
  · obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb
    rw [← hseg_eq, e.injective.mem_set_image] at hseg
    obtain ⟨hax, hbx⟩ := h a' ha' b' hb' hseg
    exact ⟨congrArg e hax, congrArg e hbx⟩

private lemma exists_finset_card_le_two_of_isAxisHannerPolytope_one {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsAxisHannerPolytope Q) (hd : d = 1) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      S.card ≤ 2 ∧ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) = Q := by
  classical
  induction hQ with
  | zero => omega
  | one =>
    exact ⟨{-unitVecOne, unitVecOne}, Finset.card_le_two, by
      rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, symmUnitCube_one_eq_segment]⟩
  | lInfSum hd₁ hd₂ _ _ _ _ => omega
  | lOneSum hd₁ hd₂ _ _ _ _ => omega

private lemma ncard_extremePoints_le_four_of_isAxisHannerPolytope_two {d : ℕ}
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsAxisHannerPolytope Q) (hd : d = 2) :
    (Q.extremePoints ℝ).ncard ≤ 4 := by
  classical
  induction hQ with
  | zero => omega
  | one => omega
  | @lInfSum d₁ d₂ P₁ P₂ hd₁ hd₂ h₁ h₂ _ _ =>
    obtain ⟨S₁, hS₁_card, rfl⟩ :=
      exists_finset_card_le_two_of_isAxisHannerPolytope_one h₁ (by omega)
    obtain ⟨S₂, hS₂_card, rfl⟩ :=
      exists_finset_card_le_two_of_isAxisHannerPolytope_one h₂ (by omega)
    let pairMap : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) →
        EuclideanSpace ℝ (Fin (d₁ + d₂)) := fun p ↦ euclideanInl p.1 + euclideanInr p.2
    let T : Finset (EuclideanSpace ℝ (Fin (d₁ + d₂))) := (S₁ ×ˢ S₂).image pairMap
    let TS : Set (EuclideanSpace ℝ (Fin (d₁ + d₂))) := T
    have hT_eq := euclideanLInfSum_convexHull_finset S₁ S₂ T
      (by rw [Finset.coe_image, Finset.coe_product])
    rw [← hT_eq]
    have hsubT : (convexHull ℝ TS).extremePoints ℝ ⊆ TS := extremePoints_convexHull_subset
    have h1 : ((convexHull ℝ TS).extremePoints ℝ).ncard ≤ TS.ncard :=
      Set.ncard_le_ncard hsubT T.finite_toSet
    have h2 : TS.ncard = T.card := Set.ncard_coe_finset T
    have h3 : T.card ≤ S₁.card * S₂.card :=
      Finset.card_image_le.trans_eq (Finset.card_product S₁ S₂)
    have h4 : S₁.card * S₂.card ≤ 4 := Nat.mul_le_mul hS₁_card hS₂_card
    exact h1.trans (h2.trans_le (h3.trans h4))
  | @lOneSum d₁ d₂ P₁ P₂ hd₁ hd₂ h₁ h₂ _ _ =>
    obtain ⟨S₁, hS₁_card, rfl⟩ :=
      exists_finset_card_le_two_of_isAxisHannerPolytope_one h₁ (by omega)
    obtain ⟨S₂, hS₂_card, rfl⟩ :=
      exists_finset_card_le_two_of_isAxisHannerPolytope_one h₂ (by omega)
    let T : Finset (EuclideanSpace ℝ (Fin (d₁ + d₂))) :=
      S₁.image euclideanInl ∪ S₂.image euclideanInr
    let TS : Set (EuclideanSpace ℝ (Fin (d₁ + d₂))) := T
    have hT_eq := euclideanLOneSum_convexHull_finset S₁ S₂ T
      (by rw [Finset.coe_union, Finset.coe_image, Finset.coe_image])
    rw [← hT_eq]
    have hsubT : (convexHull ℝ TS).extremePoints ℝ ⊆ TS := extremePoints_convexHull_subset
    have h1 : ((convexHull ℝ TS).extremePoints ℝ).ncard ≤ TS.ncard :=
      Set.ncard_le_ncard hsubT T.finite_toSet
    have h2 : TS.ncard = T.card := Set.ncard_coe_finset T
    have h3 : T.card ≤ S₁.card + S₂.card :=
      (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
    exact h1.trans (h2.trans_le (h3.trans (add_le_add hS₁_card hS₂_card)))

/-- Every planar Hanner polytope `P ⊆ ℝ²` has at most `4` extreme points. -/
theorem IsHannerPolytope.ncard_extremePoints_le_four_fin_two {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : IsHannerPolytope P) : (P.extremePoints ℝ).ncard ≤ 4 := by
  obtain ⟨Q, hQ, e, rfl⟩ := hP
  rw [image_extremePoints_linearEquiv, Set.ncard_image_of_injective _ e.injective]
  exact ncard_extremePoints_le_four_of_isAxisHannerPolytope_two hQ rfl

/-- The **difference-simplex hexagon** `Δ₂ - Δ₂ ⊆ ℝ²`: the Minkowski difference body of the
standard $2$-simplex `TauCeti.fullSimplex 2`. -/
noncomputable def diffSimplexHexagon : Set (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.fullSimplex 2 - TauCeti.fullSimplex 2

/-- Definitional unfolding of `Convex.diffSimplexHexagon`. -/
theorem diffSimplexHexagon_def :
    diffSimplexHexagon = TauCeti.fullSimplex 2 - TauCeti.fullSimplex 2 := rfl

/-- `diffSimplexHexagon` is a convex polytope. -/
theorem isPolytope_diffSimplexHexagon : IsPolytope diffSimplexHexagon := by
  rw [diffSimplexHexagon_def, sub_eq_add_neg]
  have hpoly : IsPolytope (TauCeti.fullSimplex 2) :=
    IsSimplex.isPolytope (by simpa using isSimplex_stdEuclideanSimplex 2)
  have hneg : -TauCeti.fullSimplex 2 = (-LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) ''
      TauCeti.fullSimplex 2 := by ext x; simp
  rw [hneg]; exact hpoly.add (hpoly.image_linearMap _)

/-- `diffSimplexHexagon` is full-dimensional. -/
theorem isFullDimensional_diffSimplexHexagon : IsFullDimensional diffSimplexHexagon := by
  have hbody : IsConvexBody (TauCeti.fullSimplex 2) :=
    isConvexBody_iff.mpr ⟨TauCeti.convex_fullSimplex 2, TauCeti.isCompact_fullSimplex 2,
      TauCeti.nonempty_interior_fullSimplex 2⟩
  have hdiff : IsConvexBody diffSimplexHexagon := by
    rw [diffSimplexHexagon_def]; exact hbody.differenceBody
  exact isFullDimensional_iff.mpr
    (hdiff.convex.interior_nonempty_iff_affineSpan_eq_top.mp hdiff.nonempty_interior)

/-- `diffSimplexHexagon` is origin-symmetric (`-diffSimplexHexagon = diffSimplexHexagon`). -/
theorem neg_diffSimplexHexagon : -diffSimplexHexagon = diffSimplexHexagon := by
  rw [diffSimplexHexagon_def]; ext z; simp only [mem_neg, mem_sub]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨b, hb, a, ha, by simpa [neg_sub] using congrArg Neg.neg hab⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨b, hb, a, ha, by rw [← hab, neg_sub]⟩⟩

private lemma mem_extremePoints_of_unique_max {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} {v : E} (hv : v ∈ K) (ℓ : E →ₗ[ℝ] ℝ)
    (hmax : ∀ z ∈ K, ℓ z ≤ ℓ v) (huniq : ∀ z ∈ K, ℓ z = ℓ v → z = v) :
    v ∈ K.extremePoints ℝ := by
  refine mem_extremePoints.mpr ⟨hv, fun x hx y hy ⟨a, b, ha, hb, hab, hab_eq⟩ ↦ ?_⟩
  have hval : a * ℓ x + b * ℓ y = ℓ v := by
    simpa [map_add, map_smul, smul_eq_mul] using congrArg ℓ hab_eq
  have hdiff : a * (ℓ v - ℓ x) + b * (ℓ v - ℓ y) = 0 := by
    calc a * (ℓ v - ℓ x) + b * (ℓ v - ℓ y) = (a + b) * ℓ v - (a * ℓ x + b * ℓ y) := by ring
      _ = 0 := by rw [hab, one_mul, hval, sub_self]
  have hnn1 : 0 ≤ a * (ℓ v - ℓ x) := mul_nonneg ha.le (sub_nonneg.mpr (hmax x hx))
  have hnn2 : 0 ≤ b * (ℓ v - ℓ y) := mul_nonneg hb.le (sub_nonneg.mpr (hmax y hy))
  have hx0 := (mul_eq_zero.mp (by linarith : a * (ℓ v - ℓ x) = 0)).resolve_left ha.ne'
  have hy0 := (mul_eq_zero.mp (by linarith : b * (ℓ v - ℓ y) = 0)).resolve_left hb.ne'
  exact ⟨huniq x hx (by linarith), huniq y hy (by linarith)⟩

private noncomputable def planarVec (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀, x₁]

@[simp] private lemma planarVec_zero (x₀ x₁ : ℝ) : planarVec x₀ x₁ 0 = x₀ := rfl

@[simp] private lemma planarVec_one (x₀ x₁ : ℝ) : planarVec x₀ x₁ 1 = x₁ := rfl

private lemma planar_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext i; fin_cases i <;> assumption

private def planarLinear (c₀ c₁ : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun z := c₀ * z 0 + c₁ * z 1
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

private lemma six_le_ncard_extremePoints_diffSimplexHexagon :
    6 ≤ (diffSimplexHexagon.extremePoints ℝ).ncard := by
  classical
  have hmem_simp (s₀ s₁ : ℝ) (h0 : 0 ≤ s₀) (h1 : 0 ≤ s₁) (hs : s₀ + s₁ ≤ 1) :
      planarVec s₀ s₁ ∈ TauCeti.fullSimplex 2 := by
    rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two]
    exact ⟨fun i ↦ by fin_cases i <;> simp [h0, h1], by simpa using hs⟩
  have hext_of (v a b : EuclideanSpace ℝ (Fin 2)) (ha : a ∈ TauCeti.fullSimplex 2)
      (hb : b ∈ TauCeti.fullSimplex 2) (hv : a - b = v) (c₀ c₁ : ℝ)
      (hle : ∀ a₀ a₁ b₀ b₁ : ℝ, 0 ≤ a₀ → 0 ≤ a₁ → a₀ + a₁ ≤ 1 →
        0 ≤ b₀ → 0 ≤ b₁ → b₀ + b₁ ≤ 1 →
        c₀ * (a₀ - b₀) + c₁ * (a₁ - b₁) ≤ c₀ * v 0 + c₁ * v 1 ∧
          (c₀ * (a₀ - b₀) + c₁ * (a₁ - b₁) = c₀ * v 0 + c₁ * v 1 →
            a₀ - b₀ = v 0 ∧ a₁ - b₁ = v 1)) :
      v ∈ diffSimplexHexagon.extremePoints ℝ := by
    refine mem_extremePoints_of_unique_max
      (by rw [diffSimplexHexagon_def]; exact ⟨a, ha, b, hb, hv⟩) (planarLinear c₀ c₁)
      (fun z ⟨p, hp, q, hq, hpq⟩ ↦ ?_) (fun z ⟨p, hp, q, hq, hpq⟩ heq ↦ ?_)
    · subst hpq
      obtain ⟨hp0, hps⟩ := TauCeti.mem_fullSimplex_iff.mp hp
      obtain ⟨hq0, hqs⟩ := TauCeti.mem_fullSimplex_iff.mp hq
      rw [Fin.sum_univ_two] at hps hqs
      exact (hle (p 0) (p 1) (q 0) (q 1) (hp0 0) (hp0 1) hps (hq0 0) (hq0 1) hqs).1
    · subst hpq
      obtain ⟨hp0, hps⟩ := TauCeti.mem_fullSimplex_iff.mp hp
      obtain ⟨hq0, hqs⟩ := TauCeti.mem_fullSimplex_iff.mp hq
      rw [Fin.sum_univ_two] at hps hqs
      obtain ⟨h0, h1⟩ :=
        (hle (p 0) (p 1) (q 0) (q 1) (hp0 0) (hp0 1) hps (hq0 0) (hq0 1) hqs).2 heq
      exact planar_ext h0 h1
  have he₀ := hext_of (planarVec 1 0) (planarVec 1 0) (planarVec 0 0)
    (hmem_simp 1 0 zero_le_one le_rfl (by norm_num)) (hmem_simp 0 0 le_rfl le_rfl (by norm_num))
    (planar_ext (by simp) (by simp)) 2 1
    fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨by simp; linarith, fun h ↦ by simp at h ⊢; constructor <;> linarith⟩
  have he₁ := hext_of (planarVec 0 1) (planarVec 0 1) (planarVec 0 0)
    (hmem_simp 0 1 le_rfl zero_le_one (by norm_num)) (hmem_simp 0 0 le_rfl le_rfl (by norm_num))
    (planar_ext (by simp) (by simp)) 1 2
    fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨by simp; linarith, fun h ↦ by simp at h ⊢; constructor <;> linarith⟩
  have hd₀₁ := hext_of (planarVec 1 (-1)) (planarVec 1 0) (planarVec 0 1)
    (hmem_simp 1 0 zero_le_one le_rfl (by norm_num))
    (hmem_simp 0 1 le_rfl zero_le_one (by norm_num)) (planar_ext (by simp) (by simp)) 1 (-1)
    fun _ _ _ _ _ _ _ _ _ _ ↦ ⟨by simp; linarith, fun h ↦ by simp at h ⊢; constructor <;> linarith⟩
  have hneg_ext {v : EuclideanSpace ℝ (Fin 2)}
      (hv : v ∈ diffSimplexHexagon.extremePoints ℝ) : -v ∈ diffSimplexHexagon.extremePoints ℝ := by
    have himg : (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] _) '' diffSimplexHexagon =
        diffSimplexHexagon := Set.image_neg_eq_neg.trans neg_diffSimplexHexagon
    have hext := image_extremePoints_linearEquiv
      (LinearEquiv.neg ℝ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] _) diffSimplexHexagon
    rw [himg] at hext; rw [hext]; exact ⟨v, hv, rfl⟩
  let hexPts : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
    ![planarVec 1 0, -planarVec 1 0, planarVec 0 1, -planarVec 0 1,
      planarVec 1 (-1), -planarVec 1 (-1)]
  have hinj : Function.Injective hexPts := fun i j hij ↦ by
    have hboth : hexPts i 0 = hexPts j 0 ∧ hexPts i 1 = hexPts j 1 :=
      ⟨congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hij,
       congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hij⟩
    fin_cases i <;> fin_cases j <;> (try rfl) <;>
      norm_num [hexPts, planarVec_zero, planarVec_one, PiLp.neg_apply] at hboth
  have hsub : Set.range hexPts ⊆ diffSimplexHexagon.extremePoints ℝ := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact he₀
    · exact hneg_ext he₀
    · exact he₁
    · exact hneg_ext he₁
    · exact hd₀₁
    · exact hneg_ext hd₀₁
  calc 6 = (Set.range hexPts).ncard := by
          rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
    _ ≤ (diffSimplexHexagon.extremePoints ℝ).ncard :=
          Set.ncard_le_ncard hsub isPolytope_diffSimplexHexagon.extremePoints_finite

/-- **Planar negative benchmark**: the centrally symmetric difference-simplex hexagon
`diffSimplexHexagon = Δ₂ - Δ₂ ⊆ ℝ²` is not a Hanner polytope. -/
theorem not_isHannerPolytope_diffSimplexHexagon : ¬ IsHannerPolytope diffSimplexHexagon := by
  intro h
  have hle4 := h.ncard_extremePoints_le_four_fin_two
  have hge6 := six_le_ncard_extremePoints_diffSimplexHexagon
  omega

end PlanarHexagon

end Convex
