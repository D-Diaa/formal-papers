module

public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import PaperLib.Geometry.Convex.SupportFunction
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Homothetic Sets, Affine Simplices, and Schneider's Minkowski-Summand Theorem

This module develops the affine and convex-geometric theory of translation equivalence, positive
homothety, full-dimensional affine simplices, measure-cancellation rigidity, reflection asymmetry,
and Schneider's characterization of Minkowski summands of a simplex:

- **Translation, homothety, and affine simplices**:
  `PaperLib.Convex.IsTranslateSet`, `PaperLib.Convex.IsHomotheticSet`, and
  `PaperLib.Convex.IsSimplex` (requiring finite-dimensional ambient space), with
  equivalence-relation APIs, affine/linear equivariance, topological/convex/interior properties,
  identification of `(Affine.Simplex.stdEuclideanSimplex n).closedSimplex` and nontrivial closed
  intervals `[a, b] ⊂ ℝ` as simplices, and an infinite-dimensional non-simplex witness
  (`PaperLib.Convex.not_isSimplex_singleton_finsupp`).
- **Measure equality cancellation**:
  if $K \subseteq L$ with $K$ closed of nonempty interior and $L$ convex of finite measure
  satisfying $\mu(L) \le \mu(K)$ for an open-positive measure $\mu$, then $K = L$
  (`PaperLib.Convex.eq_of_subset_of_measure_le`,
  `PaperLib.Convex.eq_of_subset_of_volume_real_le`), together with a sharpness witness on
  $\mathbb{R}$ showing boundedness cannot be omitted in `volume.real`.
- **Extreme points and reflection asymmetry of simplices**:
  $\mathrm{ext}(\Delta(s)) = \mathrm{range}(s.\mathrm{points})$
  (`PaperLib.Convex.extremePoints_closedSimplex`), and in dimension $n \ge 2$ no $n$-simplex $K$ is
  positively homothetic (nor hence a translate) to $-K$
  (`PaperLib.Convex.not_isHomotheticSet_neg_of_isSimplex`,
  `PaperLib.Convex.not_isTranslateSet_neg_of_isSimplex`), contrasted with the 1-dimensional witness
  $[0, 1] \subset \mathbb{R}$ and the 2-dimensional counterexample
  `(Affine.Simplex.stdEuclideanSimplex 2).closedSimplex`.
- **Schneider's lemma on Minkowski summands of a simplex**:
  if $K, L \subset E$ are compact convex sets with nonempty interior in a finite-dimensional real
  normed space whose Minkowski sum $K + L$ is a simplex, then both $K$ and $L$ are simplices and
  $K$ and $L$ are positively homothetic
  (`PaperLib.Convex.isSimplex_and_isHomotheticSet_of_isSimplex_add`,
  `PaperLib.Convex.IsSimplex.left_of_add`, `PaperLib.Convex.IsSimplex.right_of_add`,
  `PaperLib.Convex.IsSimplex.homothetic_of_add`), yielding non-simpliciality of $K + (-K)$ for
  $n \ge 2$ (`PaperLib.Convex.not_isSimplex_add_neg_of_isSimplex`) and sharpness witnesses showing
  nonempty interior cannot be dropped.

## Main declarations

- `PaperLib.Convex.IsTranslateSet`, `PaperLib.Convex.IsHomotheticSet`,
  `PaperLib.Convex.IsSimplex`: canonical translation, positive homothety, and full-dimensional
  closed simplex predicates.
- `PaperLib.Convex.eq_of_subset_of_measure_le`,
  `PaperLib.Convex.eq_of_subset_of_volume_real_le`: measure-equality rigidity for convex supersets
  of closed sets with nonempty interior.
- `PaperLib.Convex.extremePoints_closedSimplex`,
  `PaperLib.Convex.not_isHomotheticSet_neg_of_isSimplex`,
  `PaperLib.Convex.not_isTranslateSet_neg_of_isSimplex`: vertex characterization of extreme
  points of a simplex and reflection asymmetry in dimension $\ge 2$.
- `PaperLib.Convex.isSimplex_and_isHomotheticSet_of_isSimplex_add`,
  `PaperLib.Convex.IsSimplex.left_of_add`, `PaperLib.Convex.IsSimplex.right_of_add`,
  `PaperLib.Convex.IsSimplex.homothetic_of_add`,
  `PaperLib.Convex.not_isSimplex_add_neg_of_isSimplex`: Schneider's lemma on Minkowski summands of
  a simplex and its consequences.
-/

public section

open Set Finset MeasureTheory
open scoped Pointwise Topology

namespace PaperLib.Convex

/-! ### Private affine and extreme-point helpers -/

private lemma affineIndependent_comp_affineEquiv {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) {p : ι → E}
    (hp : AffineIndependent ℝ p) : AffineIndependent ℝ (e ∘ p) := by
  intro s w hw hsum i hi
  have hlin : e.linear (s.weightedVSub p w) = 0 := by
    rw [s.weightedVSub_eq_linear_combination hw]
    rw [s.weightedVSub_eq_linear_combination hw] at hsum
    have he : ∀ j, e (p j) = e.linear (p j) + e 0 := fun j ↦ by
      simpa [vadd_eq_add] using e.map_vadd 0 (p j)
    calc e.linear (∑ i ∈ s, w i • p i)
        = ∑ i ∈ s, w i • e.linear (p i) + (∑ i ∈ s, w i) • e 0 := by
          rw [hw, zero_smul, add_zero, map_sum]
          simp [map_smul]
      _ = ∑ i ∈ s, w i • (e.linear (p i) + e 0) := by
          rw [Finset.sum_smul, ← Finset.sum_add_distrib]
          simp [smul_add]
      _ = ∑ i ∈ s, w i • (e ∘ p) i := Finset.sum_congr rfl fun j _ ↦ by simp [he j]
      _ = 0 := hsum
  exact hp s w hw (e.linear.injective (hlin.trans (map_zero e.linear).symm)) i hi

private lemma affineEquiv_image_extremePoints {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (s : Set E) :
    e '' s.extremePoints ℝ = (e '' s).extremePoints ℝ := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hseg : ∀ a b : E, e '' openSegment ℝ a b = openSegment ℝ (e a) (e b) :=
    fun a b ↦ image_openSegment ℝ e.toAffineMap a b
  simp only [mem_extremePoints, e.surjective.forall, e.injective.mem_set_image,
    e.injective.eq_iff, ← hseg]

private noncomputable def homothetyEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) {r : ℝ} (hr : r ≠ 0) : E ≃ᵃ[ℝ] E :=
  (LinearEquiv.smulOfNeZero ℝ E r hr).toAffineEquiv.trans (AffineEquiv.vaddConst ℝ v)

private lemma homothetyEquiv_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) {r : ℝ} (hr : r ≠ 0) (x : E) :
    homothetyEquiv v hr x = v +ᵥ r • x := by
  simp [homothetyEquiv, vadd_eq_add, add_comm]

private lemma homothetyEquiv_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : E) {r : ℝ} (hr : r ≠ 0) (A : Set E) :
    homothetyEquiv v hr '' A = v +ᵥ r • A := by
  ext y
  simp only [Set.mem_image, homothetyEquiv_apply, mem_vadd_set, mem_smul_set]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨r • x, ⟨x, hx, rfl⟩, hxy⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩

private noncomputable def homothetyHomeomorph {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (v : E) {r : ℝ} (hr : r ≠ 0) : E ≃ₜ E where
  toFun x := v +ᵥ r • x
  invFun y := r⁻¹ • (y - v)
  left_inv x := by simp [vadd_eq_add, smul_smul, inv_mul_cancel₀ hr]
  right_inv y := by simp [vadd_eq_add, smul_sub, smul_smul, mul_inv_cancel₀ hr]
  continuous_toFun := by
    simp only [vadd_eq_add]
    exact continuous_const.add (continuous_const.smul continuous_id)
  continuous_invFun := continuous_const.smul (continuous_id.sub continuous_const)

private lemma homothetyHomeomorph_image {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (v : E) {r : ℝ} (hr : r ≠ 0) (A : Set E) :
    homothetyHomeomorph v hr '' A = v +ᵥ r • A := by
  ext y
  simp only [Set.mem_image, mem_vadd_set, mem_smul_set]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨r • x, ⟨x, hx, rfl⟩, hxy⟩,
    fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩

/-! ### 1. Translation, homothety, and affine simplices -/

section TranslateSet

section AddCommGroup

variable {E : Type*} [AddCommGroup E]

/-- Two subsets $A, B \subseteq E$ are **translates** of one another if $B = v + A$ for some
translation vector $v \in E$. -/
@[expose]
def IsTranslateSet (A B : Set E) : Prop :=
  ∃ v : E, B = v +ᵥ A

/-- Characterization of `PaperLib.Convex.IsTranslateSet`. -/
theorem isTranslateSet_iff {A B : Set E} :
    IsTranslateSet A B ↔ ∃ v : E, B = v +ᵥ A :=
  Iff.rfl

/-- Every set is a translate of itself. -/
@[simp]
theorem isTranslateSet_refl (A : Set E) : IsTranslateSet A A :=
  ⟨0, by simp⟩

/-- Symmetry of `PaperLib.Convex.IsTranslateSet`. -/
@[symm]
theorem IsTranslateSet.symm {A B : Set E} (h : IsTranslateSet A B) : IsTranslateSet B A := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨-v, by simp [vadd_vadd]⟩

/-- Commutativity of `PaperLib.Convex.IsTranslateSet`. -/
theorem isTranslateSet_comm {A B : Set E} : IsTranslateSet A B ↔ IsTranslateSet B A :=
  ⟨IsTranslateSet.symm, IsTranslateSet.symm⟩

/-- Transitivity of `PaperLib.Convex.IsTranslateSet`. -/
@[trans]
theorem IsTranslateSet.trans {A B C : Set E} (hAB : IsTranslateSet A B)
    (hBC : IsTranslateSet B C) : IsTranslateSet A C := by
  obtain ⟨v, rfl⟩ := hAB
  obtain ⟨w, rfl⟩ := hBC
  exact ⟨w + v, by simp [vadd_vadd]⟩

/-- Every translate `v +ᵥ A` is a translate of `A`. -/
@[simp]
theorem isTranslateSet_vadd (A : Set E) (v : E) : IsTranslateSet A (v +ᵥ A) :=
  ⟨v, rfl⟩

/-- Translating on the left preserves `PaperLib.Convex.IsTranslateSet`. -/
@[simp]
theorem isTranslateSet_vadd_left (v : E) (A B : Set E) :
    IsTranslateSet (v +ᵥ A) B ↔ IsTranslateSet A B :=
  ⟨fun h ↦ (isTranslateSet_vadd A v).trans h, fun h ↦ (isTranslateSet_vadd A v).symm.trans h⟩

/-- Translating on the right preserves `PaperLib.Convex.IsTranslateSet`. -/
@[simp]
theorem isTranslateSet_vadd_right (v : E) (A B : Set E) :
    IsTranslateSet A (v +ᵥ B) ↔ IsTranslateSet A B :=
  ⟨fun h ↦ h.trans (isTranslateSet_vadd B v).symm, fun h ↦ h.trans (isTranslateSet_vadd B v)⟩

/-- Translating both sets by `v` preserves `PaperLib.Convex.IsTranslateSet`. -/
theorem IsTranslateSet.vadd {A B : Set E} (h : IsTranslateSet A B) (v : E) :
    IsTranslateSet (v +ᵥ A) (v +ᵥ B) :=
  (isTranslateSet_vadd_left v A _).mpr ((isTranslateSet_vadd_right v A B).mpr h)

/-- `PaperLib.Convex.IsTranslateSet` preserves nonemptiness. -/
theorem IsTranslateSet.nonempty {A B : Set E} (h : IsTranslateSet A B) (hA : A.Nonempty) :
    B.Nonempty := by
  obtain ⟨v, rfl⟩ := h
  exact hA.vadd_set

/-- `PaperLib.Convex.IsTranslateSet` is preserved under images of affine maps. -/
theorem IsTranslateSet.image_affineMap {R F : Type*} [Ring R] [Module R E] [AddCommGroup F]
    [Module R F] {A B : Set E} (h : IsTranslateSet A B) (f : E →ᵃ[R] F) :
    IsTranslateSet (f '' A) (f '' B) := by
  obtain ⟨v, rfl⟩ := h
  refine ⟨f.linear v, ?_⟩
  ext y
  simp only [Set.mem_image, mem_vadd_set]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, (f.map_vadd x v).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨v +ᵥ x, ⟨x, hx, rfl⟩, f.map_vadd x v⟩

/-- `PaperLib.Convex.IsTranslateSet` is invariant under affine equivalences. -/
theorem isTranslateSet_image_affineEquiv {R F : Type*} [Ring R] [Module R E] [AddCommGroup F]
    [Module R F] (e : E ≃ᵃ[R] F) (A B : Set E) :
    IsTranslateSet (e '' A) (e '' B) ↔ IsTranslateSet A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineMap e.toAffineMap⟩
  have hback := h.image_affineMap e.symm.toAffineMap
  have hA : e.symm.toAffineMap '' (e '' A) = A := by ext x; simp
  have hB : e.symm.toAffineMap '' (e '' B) = B := by ext x; simp
  rw [hA, hB] at hback
  exact hback

/-- `PaperLib.Convex.IsTranslateSet` is invariant under linear equivalences. -/
theorem isTranslateSet_image_linearEquiv {R F : Type*} [Ring R] [Module R E] [AddCommGroup F]
    [Module R F] (e : E ≃ₗ[R] F) (A B : Set E) :
    IsTranslateSet (e '' A) (e '' B) ↔ IsTranslateSet A B :=
  isTranslateSet_image_affineEquiv e.toAffineEquiv A B

end AddCommGroup

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Scalar multiplication preserves `PaperLib.Convex.IsTranslateSet`. -/
theorem IsTranslateSet.smul {A B : Set E} (h : IsTranslateSet A B) (r : ℝ) :
    IsTranslateSet (r • A) (r • B) := by
  obtain ⟨v, rfl⟩ := h
  refine ⟨r • v, ?_⟩
  ext y
  simp only [mem_smul_set, mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨r • x, ⟨x, hx, rfl⟩, (smul_add r v x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨v + x, ⟨x, hx, rfl⟩, smul_add r v x⟩

/-- `PaperLib.Convex.IsTranslateSet` preserves convexity. -/
theorem IsTranslateSet.convex {A B : Set E} (h : IsTranslateSet A B) (hA : Convex ℝ A) :
    Convex ℝ B := by
  obtain ⟨v, rfl⟩ := h
  exact hA.vadd v

/-- `PaperLib.Convex.IsTranslateSet` preserves affine span `⊤`. -/
theorem IsTranslateSet.affineSpan_eq_top {A B : Set E} (h : IsTranslateSet A B)
    (hA : affineSpan ℝ A = ⊤) : affineSpan ℝ B = ⊤ := by
  obtain ⟨v, rfl⟩ := h
  have hv : ((AffineEquiv.vaddConst ℝ v : E ≃ᵃ[ℝ] E) '' A) = v +ᵥ A := by
    ext y
    simp only [Set.mem_image, mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (add_comm v x).trans hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, (add_comm x v).trans hxy⟩⟩
  have himg : ((AffineEquiv.vaddConst ℝ v : E ≃ᵃ[ℝ] E) '' A) =
      (AffineEquiv.vaddConst ℝ v).toAffineMap '' A := rfl
  rw [← hv, himg, ← AffineSubspace.map_span, hA, eq_top_iff]
  rintro x _
  exact ⟨x - v, trivial, by simp [vadd_eq_add]⟩

end Module

section Topological

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E]

/-- `PaperLib.Convex.IsTranslateSet` preserves compactness. -/
theorem IsTranslateSet.isCompact [ContinuousVAdd E E] {A B : Set E} (h : IsTranslateSet A B)
    (hA : IsCompact A) : IsCompact B := by
  obtain ⟨v, rfl⟩ := h
  exact hA.vadd v

/-- `PaperLib.Convex.IsTranslateSet` preserves closedness. -/
theorem IsTranslateSet.isClosed [ContinuousVAdd E E] {A B : Set E} (h : IsTranslateSet A B)
    (hA : IsClosed A) : IsClosed B := by
  obtain ⟨v, rfl⟩ := h
  exact hA.vadd v

/-- `PaperLib.Convex.IsTranslateSet` preserves nonempty interior. -/
theorem IsTranslateSet.nonempty_interior [ContinuousVAdd E E] {A B : Set E}
    (h : IsTranslateSet A B) (hA : (interior A).Nonempty) : (interior B).Nonempty := by
  obtain ⟨v, rfl⟩ := h
  rw [interior_vadd]
  exact hA.vadd_set

end Topological

end TranslateSet

section HomotheticSet

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Two subsets $A, B \subseteq E$ are **positively homothetic** if $B = v + r A$ for some
translation vector $v \in E$ and positive dilation factor $r > 0$. -/
@[expose]
def IsHomotheticSet (A B : Set E) : Prop :=
  ∃ v : E, ∃ r : ℝ, 0 < r ∧ B = v +ᵥ r • A

/-- Characterization of `PaperLib.Convex.IsHomotheticSet`. -/
theorem isHomotheticSet_iff {A B : Set E} :
    IsHomotheticSet A B ↔ ∃ v : E, ∃ r : ℝ, 0 < r ∧ B = v +ᵥ r • A :=
  Iff.rfl

/-- Every set is positively homothetic to itself. -/
@[simp]
theorem isHomotheticSet_refl (A : Set E) : IsHomotheticSet A A :=
  ⟨0, 1, one_pos, by simp⟩

/-- Every translate relation implies positive homothety with dilation factor `1`. -/
theorem IsTranslateSet.isHomotheticSet {A B : Set E} (h : IsTranslateSet A B) :
    IsHomotheticSet A B := by
  obtain ⟨v, rfl⟩ := h
  exact ⟨v, 1, one_pos, by simp⟩

/-- Symmetry of `PaperLib.Convex.IsHomotheticSet`. -/
@[symm]
theorem IsHomotheticSet.symm {A B : Set E} (h : IsHomotheticSet A B) : IsHomotheticSet B A := by
  obtain ⟨v, r, hr, rfl⟩ := h
  refine ⟨-(r⁻¹ • v), r⁻¹, inv_pos.mpr hr, ?_⟩
  rw [← homothetyEquiv_image v hr.ne', ← homothetyEquiv_image (-(r⁻¹ • v)) (inv_pos.mpr hr).ne']
  ext x
  simp only [Set.mem_image, homothetyEquiv_apply, vadd_eq_add]
  refine ⟨fun hx ↦ ⟨v + r • x, ⟨x, hx, rfl⟩, ?_⟩, fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ ?_⟩
  · rw [smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    abel
  · have heq : y = x := by
      have h0 : -(r⁻¹ • v) + (r⁻¹ • v + y) = y := by abel
      rw [smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hyx
      exact h0.symm.trans hyx
    exact heq ▸ hy

/-- Commutativity of `PaperLib.Convex.IsHomotheticSet`. -/
theorem isHomotheticSet_comm {A B : Set E} : IsHomotheticSet A B ↔ IsHomotheticSet B A :=
  ⟨IsHomotheticSet.symm, IsHomotheticSet.symm⟩

/-- Transitivity of `PaperLib.Convex.IsHomotheticSet`. -/
@[trans]
theorem IsHomotheticSet.trans {A B C : Set E} (hAB : IsHomotheticSet A B)
    (hBC : IsHomotheticSet B C) : IsHomotheticSet A C := by
  obtain ⟨v, r, hr, rfl⟩ := hAB
  obtain ⟨w, s, hs, rfl⟩ := hBC
  refine ⟨w + s • v, s * r, mul_pos hs hr, ?_⟩
  rw [← homothetyEquiv_image v hr.ne', ← homothetyEquiv_image w hs.ne',
    ← homothetyEquiv_image (w + s • v) (mul_pos hs hr).ne', ← image_comp]
  ext z
  simp only [Set.mem_image, Function.comp_apply, homothetyEquiv_apply, vadd_eq_add, smul_add,
    smul_smul, add_assoc]

/-- Positive dilation produces a positively homothetic set. -/
theorem isHomotheticSet_smul_of_pos (A : Set E) {r : ℝ} (hr : 0 < r) :
    IsHomotheticSet A (r • A) :=
  ⟨0, r, hr, by simp⟩

/-- Translating on the left preserves `PaperLib.Convex.IsHomotheticSet`. -/
@[simp]
theorem isHomotheticSet_vadd_left (v : E) (A B : Set E) :
    IsHomotheticSet (v +ᵥ A) B ↔ IsHomotheticSet A B :=
  ⟨fun h ↦ (isTranslateSet_vadd A v).isHomotheticSet.trans h,
    fun h ↦ (isTranslateSet_vadd A v).isHomotheticSet.symm.trans h⟩

/-- Translating on the right preserves `PaperLib.Convex.IsHomotheticSet`. -/
@[simp]
theorem isHomotheticSet_vadd_right (v : E) (A B : Set E) :
    IsHomotheticSet A (v +ᵥ B) ↔ IsHomotheticSet A B :=
  ⟨fun h ↦ h.trans (isTranslateSet_vadd B v).isHomotheticSet.symm,
    fun h ↦ h.trans (isTranslateSet_vadd B v).isHomotheticSet⟩

/-- Positive dilation on the left preserves `PaperLib.Convex.IsHomotheticSet`. -/
theorem isHomotheticSet_smul_left_of_pos {r : ℝ} (hr : 0 < r) (A B : Set E) :
    IsHomotheticSet (r • A) B ↔ IsHomotheticSet A B :=
  ⟨fun h ↦ (isHomotheticSet_smul_of_pos A hr).trans h,
    fun h ↦ (isHomotheticSet_smul_of_pos A hr).symm.trans h⟩

/-- Positive dilation on the right preserves `PaperLib.Convex.IsHomotheticSet`. -/
theorem isHomotheticSet_smul_right_of_pos {r : ℝ} (hr : 0 < r) (A B : Set E) :
    IsHomotheticSet A (r • B) ↔ IsHomotheticSet A B :=
  ⟨fun h ↦ h.trans (isHomotheticSet_smul_of_pos B hr).symm,
    fun h ↦ h.trans (isHomotheticSet_smul_of_pos B hr)⟩

/-- Translating both sets by `v` preserves `PaperLib.Convex.IsHomotheticSet`. -/
theorem IsHomotheticSet.vadd {A B : Set E} (h : IsHomotheticSet A B) (v : E) :
    IsHomotheticSet (v +ᵥ A) (v +ᵥ B) :=
  (isHomotheticSet_vadd_left v A _).mpr ((isHomotheticSet_vadd_right v A B).mpr h)

/-- `PaperLib.Convex.IsHomotheticSet` preserves nonemptiness. -/
theorem IsHomotheticSet.nonempty {A B : Set E} (h : IsHomotheticSet A B) (hA : A.Nonempty) :
    B.Nonempty := by
  obtain ⟨v, r, _, rfl⟩ := h
  exact hA.smul_set.vadd_set

/-- `PaperLib.Convex.IsHomotheticSet` preserves convexity. -/
theorem IsHomotheticSet.convex {A B : Set E} (h : IsHomotheticSet A B) (hA : Convex ℝ A) :
    Convex ℝ B := by
  obtain ⟨v, r, _, rfl⟩ := h
  exact (hA.smul r).vadd v

/-- `PaperLib.Convex.IsHomotheticSet` is preserved under images of `ℝ`-affine maps. -/
theorem IsHomotheticSet.image_affineMap {F : Type*} [AddCommGroup F] [Module ℝ F]
    {A B : Set E} (h : IsHomotheticSet A B) (f : E →ᵃ[ℝ] F) :
    IsHomotheticSet (f '' A) (f '' B) := by
  obtain ⟨v, r, hr, rfl⟩ := h
  refine ⟨f v - r • f 0, r, hr, ?_⟩
  have hlin (z : E) : f z = f 0 + f.linear z := by
    have hz : f (z +ᵥ (0 : E)) = f.linear z +ᵥ f 0 := f.map_vadd 0 z
    simpa [vadd_eq_add, add_comm] using hz
  have hcomp (x : E) : f (v + r • x) = (f v - r • f 0) + r • f x := by
    rw [hlin (v + r • x), hlin v, hlin x, map_add, map_smul, smul_add]
    abel
  ext y
  simp only [Set.mem_image, mem_vadd_set, mem_smul_set, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨r • f x, ⟨f x, ⟨x, hx, rfl⟩, rfl⟩, (hcomp x).symm⟩
  · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨v + r • x, ⟨r • x, ⟨x, hx, rfl⟩, rfl⟩, hcomp x⟩

/-- Scalar multiplication by any real `c` preserves `PaperLib.Convex.IsHomotheticSet`. -/
theorem IsHomotheticSet.smul {A B : Set E} (h : IsHomotheticSet A B) (c : ℝ) :
    IsHomotheticSet (c • A) (c • B) := by
  have himg (S : Set E) : (c • LinearMap.id (R := ℝ) (M := E)).toAffineMap '' S = c • S := by
    ext x
    simp only [Set.mem_image, mem_smul_set, LinearMap.coe_toAffineMap, LinearMap.smul_apply,
      LinearMap.id_apply]
  rw [← himg A, ← himg B]
  exact h.image_affineMap _

/-- `PaperLib.Convex.IsHomotheticSet` is invariant under affine equivalences. -/
theorem isHomotheticSet_image_affineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) (A B : Set E) :
    IsHomotheticSet (e '' A) (e '' B) ↔ IsHomotheticSet A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineMap e.toAffineMap⟩
  have hback := h.image_affineMap e.symm.toAffineMap
  have hA : e.symm.toAffineMap '' (e '' A) = A := by ext x; simp
  have hB : e.symm.toAffineMap '' (e '' B) = B := by ext x; simp
  rw [hA, hB] at hback
  exact hback

/-- `PaperLib.Convex.IsHomotheticSet` is invariant under linear equivalences. -/
theorem isHomotheticSet_image_linearEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (A B : Set E) :
    IsHomotheticSet (e '' A) (e '' B) ↔ IsHomotheticSet A B :=
  isHomotheticSet_image_affineEquiv e.toAffineEquiv A B

/-- `PaperLib.Convex.IsHomotheticSet` preserves affine span `⊤`. -/
theorem IsHomotheticSet.affineSpan_eq_top {A B : Set E} (h : IsHomotheticSet A B)
    (hA : affineSpan ℝ A = ⊤) : affineSpan ℝ B = ⊤ := by
  obtain ⟨v, r, hr, rfl⟩ := h
  rw [← homothetyEquiv_image v hr.ne']
  have himg : ((homothetyEquiv v hr.ne' : E → E) '' A) =
      (homothetyEquiv v hr.ne').toAffineMap '' A := rfl
  rw [himg, ← AffineSubspace.map_span, hA, eq_top_iff]
  rintro x _
  exact ⟨(homothetyEquiv v hr.ne').symm x, trivial, by simp⟩

end Module

section Topological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- `PaperLib.Convex.IsHomotheticSet` preserves compactness. -/
theorem IsHomotheticSet.isCompact {A B : Set E} (h : IsHomotheticSet A B) (hA : IsCompact A) :
    IsCompact B := by
  obtain ⟨v, r, hr, rfl⟩ := h
  rw [← homothetyHomeomorph_image v hr.ne']
  exact hA.image (homothetyHomeomorph v hr.ne').continuous

/-- `PaperLib.Convex.IsHomotheticSet` preserves closedness. -/
theorem IsHomotheticSet.isClosed {A B : Set E} (h : IsHomotheticSet A B) (hA : IsClosed A) :
    IsClosed B := by
  obtain ⟨v, r, hr, rfl⟩ := h
  rw [← homothetyHomeomorph_image v hr.ne']
  exact (homothetyHomeomorph v hr.ne').isClosedMap A hA

/-- `PaperLib.Convex.IsHomotheticSet` preserves nonempty interior. -/
theorem IsHomotheticSet.nonempty_interior {A B : Set E} (h : IsHomotheticSet A B)
    (hA : (interior A).Nonempty) : (interior B).Nonempty := by
  obtain ⟨v, r, hr, rfl⟩ := h
  rw [← homothetyHomeomorph_image v hr.ne', ← (homothetyHomeomorph v hr.ne').image_interior]
  exact hA.image _

end Topological

end HomotheticSet

section SimplexPredicate

section Module

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset $K \subseteq E$ is a (full-dimensional) **simplex** if $E$ is finite-dimensional
over $\mathbb{R}$ and $K = \Delta(s)$ is the closed simplex hull of an $n$-simplex $s$ where
$n = \dim_{\mathbb{R}} E$. -/
@[expose]
def IsSimplex (K : Set E) : Prop :=
  FiniteDimensional ℝ E ∧
    ∃ s : Affine.Simplex ℝ E (Module.finrank ℝ E), K = s.closedSimplex

/-- Characterization of `PaperLib.Convex.IsSimplex`. -/
theorem isSimplex_iff {K : Set E} :
    IsSimplex K ↔
      FiniteDimensional ℝ E ∧
        ∃ s : Affine.Simplex ℝ E (Module.finrank ℝ E), K = s.closedSimplex :=
  Iff.rfl

/-- Every simplex has a finite-dimensional ambient real vector space. -/
theorem IsSimplex.finiteDimensional {K : Set E} (hK : IsSimplex K) :
    FiniteDimensional ℝ E :=
  hK.1

/-- Characterization of `PaperLib.Convex.IsSimplex` in a finite-dimensional real vector space. -/
theorem isSimplex_iff_of_finiteDimensional [FiniteDimensional ℝ E] {K : Set E} :
    IsSimplex K ↔ ∃ s : Affine.Simplex ℝ E (Module.finrank ℝ E), K = s.closedSimplex :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨‹_›, h⟩⟩

/-- Every simplex is convex. -/
theorem IsSimplex.convex {K : Set E} (hK : IsSimplex K) : Convex ℝ K := by
  obtain ⟨_, s, rfl⟩ := hK
  exact s.convex_closedSimplex

/-- Every simplex is nonempty. -/
theorem IsSimplex.nonempty {K : Set E} (hK : IsSimplex K) : K.Nonempty := by
  obtain ⟨_, s, rfl⟩ := hK
  exact s.closedSimplex_nonempty

/-- Every simplex has affine span equal to `⊤`. -/
theorem IsSimplex.affineSpan_eq_top {K : Set E} (hK : IsSimplex K) :
    affineSpan ℝ K = ⊤ := by
  obtain ⟨hfd, s, rfl⟩ := hK
  have := hfd
  rw [Affine.Simplex.closedSimplex_def, affineSpan_convexHull]
  exact s.affineSpan_eq_top rfl

/-- The image of a simplex under an affine self-equivalence is a simplex. -/
private theorem isSimplex_image_affineEquiv_self {K : Set E} (hK : IsSimplex K)
    (e : E ≃ᵃ[ℝ] E) : IsSimplex (e '' K) := by
  obtain ⟨hfd, s, rfl⟩ := hK
  refine ⟨hfd, ⟨e ∘ s.points, affineIndependent_comp_affineEquiv e s.independent⟩, ?_⟩
  have himg : (e : E → E) '' convexHull ℝ (Set.range s.points) =
      convexHull ℝ ((e : E → E) '' Set.range s.points) :=
    e.toAffineMap.image_convexHull _
  rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def,
    Set.range_comp, ← himg]

/-- Positive homothety preserves `PaperLib.Convex.IsSimplex`. -/
theorem isSimplex_of_isHomotheticSet {K L : Set E} (hK : IsSimplex K)
    (hKL : IsHomotheticSet K L) : IsSimplex L := by
  obtain ⟨v, r, hr, rfl⟩ := hKL
  rw [← homothetyEquiv_image v hr.ne']
  exact isSimplex_image_affineEquiv_self hK (homothetyEquiv v hr.ne')

/-- Translating by `v` preserves `PaperLib.Convex.IsSimplex`. -/
theorem IsSimplex.vadd {K : Set E} (hK : IsSimplex K) (v : E) : IsSimplex (v +ᵥ K) :=
  isSimplex_of_isHomotheticSet hK (isTranslateSet_vadd K v).isHomotheticSet

/-- Translation invariance of `PaperLib.Convex.IsSimplex`. -/
@[simp]
theorem isSimplex_vadd_iff (K : Set E) (v : E) : IsSimplex (v +ᵥ K) ↔ IsSimplex K :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-v), fun h ↦ h.vadd v⟩

/-- Nonzero scaling preserves `PaperLib.Convex.IsSimplex`. -/
theorem IsSimplex.smul_of_ne_zero {K : Set E} (hK : IsSimplex K) {r : ℝ} (hr : r ≠ 0) :
    IsSimplex (r • K) := by
  rw [← zero_vadd E (r • K), ← homothetyEquiv_image 0 hr]
  exact isSimplex_image_affineEquiv_self hK (homothetyEquiv 0 hr)

/-- Nonzero scaling invariance of `PaperLib.Convex.IsSimplex`. -/
theorem isSimplex_smul_iff_of_ne_zero (K : Set E) {r : ℝ} (hr : r ≠ 0) :
    IsSimplex (r • K) ↔ IsSimplex K :=
  ⟨fun h ↦ by simpa [smul_smul, inv_mul_cancel₀ hr] using h.smul_of_ne_zero (inv_ne_zero hr),
    fun h ↦ h.smul_of_ne_zero hr⟩

/-- Negation preserves `PaperLib.Convex.IsSimplex`. -/
theorem IsSimplex.neg {K : Set E} (hK : IsSimplex K) : IsSimplex (-K) := by
  simpa using hK.smul_of_ne_zero (r := -1) (by norm_num)

/-- Negation invariance of `PaperLib.Convex.IsSimplex`. -/
@[simp]
theorem isSimplex_neg_iff (K : Set E) : IsSimplex (-K) ↔ IsSimplex K :=
  ⟨fun h ↦ by simpa using h.neg, IsSimplex.neg⟩

/-- Affine equivalences preserve `PaperLib.Convex.IsSimplex`. -/
theorem IsSimplex.image_affineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    {K : Set E} (hK : IsSimplex K)
    (e : E ≃ᵃ[ℝ] F) : IsSimplex (e '' K) := by
  obtain ⟨hfd, s, rfl⟩ := hK
  have := hfd
  have hrank : Module.finrank ℝ F + 1 = Module.finrank ℝ E + 1 :=
    congrArg (· + 1) e.linear.finrank_eq.symm
  refine ⟨e.linear.finiteDimensional, ⟨fun i ↦ e (s.points (Fin.cast hrank i)), ?_⟩, ?_⟩
  · have hcomp : (fun i : Fin (Module.finrank ℝ F + 1) ↦ e (s.points (Fin.cast hrank i))) =
        (e ∘ s.points) ∘ (Fin.cast hrank) := rfl
    rw [hcomp]
    exact (affineIndependent_comp_affineEquiv e s.independent).comp_embedding
      (finCongr hrank).toEmbedding
  · have hrange : Set.range (fun i : Fin (Module.finrank ℝ F + 1) ↦
        e (s.points (Fin.cast hrank i))) = e '' Set.range s.points := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨s.points (Fin.cast hrank i), ⟨_, rfl⟩, hi⟩,
        fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨Fin.cast hrank.symm j, by simpa using hj⟩⟩
    have himg : (e : E → F) '' convexHull ℝ (Set.range s.points) =
        convexHull ℝ ((e : E → F) '' Set.range s.points) :=
      e.toAffineMap.image_convexHull _
    rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def, hrange, ← himg]

/-- Affine equivalences reflect and preserve `PaperLib.Convex.IsSimplex`. -/
theorem isSimplex_image_affineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) (K : Set E) :
    IsSimplex (e '' K) ↔ IsSimplex K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image_affineEquiv e⟩
  have hback := h.image_affineEquiv e.symm
  have hK : (e.symm : F → E) '' (e '' K) = K := by ext x; simp
  rw [hK] at hback
  exact hback

/-- Linear equivalences reflect and preserve `PaperLib.Convex.IsSimplex`. -/
theorem isSimplex_image_linearEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (K : Set E) :
    IsSimplex (e '' K) ↔ IsSimplex K :=
  isSimplex_image_affineEquiv e.toAffineEquiv K

end Module

section Topological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- Every simplex in a real topological vector group is compact. -/
theorem IsSimplex.isCompact {K : Set E} (hK : IsSimplex K) : IsCompact K := by
  obtain ⟨_, s, rfl⟩ := hK
  exact s.isCompact_closedSimplex

/-- Every simplex in a Hausdorff real topological vector group is closed. -/
theorem IsSimplex.isClosed [T2Space E] {K : Set E} (hK : IsSimplex K) : IsClosed K :=
  hK.isCompact.isClosed

/-- Every simplex in a Hausdorff real topological vector group with open sets measurable is
measurable. -/
theorem IsSimplex.measurableSet [T2Space E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {K : Set E} (hK : IsSimplex K) : MeasurableSet K :=
  hK.isClosed.measurableSet

end Topological

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every simplex in a real normed space has nonempty interior. -/
theorem IsSimplex.nonempty_interior {K : Set E} (hK : IsSimplex K) :
    (interior K).Nonempty := by
  obtain ⟨hfd, s, rfl⟩ := hK
  have := hfd
  rw [Affine.Simplex.closedSimplex_def, interior_convexHull_nonempty_iff_affineSpan_eq_top]
  exact s.affineSpan_eq_top rfl

end Normed

section ConcreteSimplices

/-- The closed simplex of the canonical Euclidean simplex `Affine.Simplex.stdEuclideanSimplex n`
satisfies `PaperLib.Convex.IsSimplex`. -/
theorem isSimplex_stdEuclideanSimplex (n : ℕ) :
    IsSimplex (Affine.Simplex.stdEuclideanSimplex n).closedSimplex := by
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) + 1 = n + 1 :=
    congrArg (· + 1) finrank_euclideanSpace_fin
  refine ⟨inferInstance,
    ⟨fun i ↦ (Affine.Simplex.stdEuclideanSimplex n).points (Fin.cast hrank i), ?_⟩, ?_⟩
  · exact (Affine.Simplex.stdEuclideanSimplex n).independent.comp_embedding
      (finCongr hrank).toEmbedding
  · rw [Affine.Simplex.closedSimplex_def, Affine.Simplex.closedSimplex_def]
    congr 1
    ext x
    simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.cast hrank.symm i, by simpa using hi⟩,
      fun ⟨i, hi⟩ ↦ ⟨Fin.cast hrank i, by simpa using hi⟩⟩

/-- Every nontrivial closed interval `[a, b] ⊂ ℝ` (`a < b`) is a `1`-simplex in `ℝ`. -/
theorem isSimplex_Icc {a b : ℝ} (hab : a < b) : IsSimplex (Icc a b) := by
  have hrank : Module.finrank ℝ ℝ + 1 = 1 + 1 := congrArg (· + 1) (Module.finrank_self ℝ)
  let p0 : Fin (1 + 1) → ℝ := fun i ↦ if i.val = 0 then a else b
  have hp0_lin : LinearIndependent ℝ (fun i : Fin 1 ↦ p0 i.succ - p0 0) := by
    have hfn : (fun i : Fin 1 ↦ p0 i.succ - p0 0) = fun _ ↦ b - a := by
      ext i; simp [p0]
    rw [hfn]
    exact linearIndependent_unique_iff.mpr (sub_ne_zero.mpr hab.ne')
  have hp0 : AffineIndependent ℝ p0 :=
    (affineIndependent_iff_linearIndependent_sub_zero p0).mpr hp0_lin
  let p : Fin (Module.finrank ℝ ℝ + 1) → ℝ := p0 ∘ Fin.cast hrank
  have hp : AffineIndependent ℝ p := hp0.comp_embedding (finCongr hrank).toEmbedding
  refine ⟨inferInstance, ⟨p, hp⟩, ?_⟩
  have hrange : Set.range p = {a, b} := by
    ext x
    simp only [p, p0, Set.mem_range, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      dsimp [p, p0]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨Fin.cast hrank.symm 0, by simp⟩
      · exact ⟨Fin.cast hrank.symm 1, by simp⟩
  rw [Affine.Simplex.closedSimplex_def, hrange, convexHull_pair, segment_eq_Icc hab.le]

/-- Positive witness in $\mathbb{R}^2$: `(Affine.Simplex.stdEuclideanSimplex 2).closedSimplex` is a
simplex. -/
theorem exists_isSimplex_euclidean_two :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsSimplex K :=
  ⟨(Affine.Simplex.stdEuclideanSimplex 2).closedSimplex, isSimplex_stdEuclideanSimplex 2⟩

/-- Negative witness in $\mathbb{R}^2$: `Set.univ` is unbounded and hence not a simplex. -/
theorem exists_not_isSimplex_euclidean_two :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)), ¬ IsSimplex K := by
  refine ⟨Set.univ, fun hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall
    (0 : EuclideanSpace ℝ (Fin 2))).mp hK.isCompact.isBounded
  have hmem := hR (mem_univ (EuclideanSpace.single 0 (max R 0 + 1)))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hle : max R 0 + 1 ≤ ‖EuclideanSpace.single (0 : Fin 2) (max R 0 + 1)‖ := by
    have h1 := PiLp.norm_apply_le (EuclideanSpace.single (0 : Fin 2) (max R 0 + 1)) 0
    have hval : (EuclideanSpace.single (0 : Fin 2) (max R 0 + 1)) 0 = max R 0 + 1 := by simp
    rw [hval, Real.norm_of_nonneg (by positivity)] at h1
    exact h1
  linarith [le_max_left R 0]

/-- Infinite-dimensional negative witness: `{0} ⊂ (ℕ →₀ ℝ)` is not a simplex, since `ℕ →₀ ℝ`
is infinite-dimensional over `ℝ`. -/
theorem not_isSimplex_singleton_finsupp : ¬ IsSimplex ({0} : Set (ℕ →₀ ℝ)) := by
  rintro ⟨hfd, _⟩
  have hli : LinearIndependent ℝ (fun n : ℕ ↦ Finsupp.single n (1 : ℝ)) :=
    Finsupp.linearIndependent_single_one ℝ ℕ
  have hle := (hli.comp (fun k : Fin (Module.finrank ℝ (ℕ →₀ ℝ) + 1) ↦ (k : ℕ))
    Fin.val_injective).fintype_card_le_finrank
  simp at hle

end ConcreteSimplices

end SimplexPredicate

/-! ### 2. Measure equality cancellation for closed and convex sets -/

section MeasureCancellation

/-- If $K \subseteq L$ where $K$ is closed with nonempty interior, $L$ is convex with finite
measure, and $\mu(L) \le \mu(K)$ for an open-positive measure $\mu$, then $K = L$. -/
theorem eq_of_subset_of_measure_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [μ.IsOpenPosMeasure]
    {K L : Set E} (hK_closed : IsClosed K) (hL_conv : Convex ℝ L)
    (hK_int : (interior K).Nonempty) (hKL : K ⊆ L) (hL_fin : μ L ≠ ⊤) (hμ : μ L ≤ μ K) :
    K = L := by
  refine Subset.antisymm hKL fun x hxL ↦ ?_
  by_contra hxK
  obtain ⟨y, hyK⟩ := hK_int
  have hyL : y ∈ interior L := interior_mono hKL hyK
  have hcont : Continuous fun t : ℝ ↦ x + t • (y - x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : x + (0 : ℝ) • (y - x) ∈ Kᶜ := by simpa using hxK
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp ((hcont.continuousAt.preimage_mem_nhds
      (hK_closed.isOpen_compl.mem_nhds h0)))
  let t : ℝ := min (δ / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hδ) one_pos
  have ht_le : t ≤ 1 := min_le_right _ _
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hpt_notK : x + t • (y - x) ∉ K := hball ht_ball
  have hpt_intL : x + t • (y - x) ∈ interior L :=
    hL_conv.add_smul_sub_mem_interior hxL hyL ⟨ht_pos, ht_le⟩
  have hU_open : IsOpen (interior L \ K) := isOpen_interior.sdiff hK_closed
  have hU_pos : 0 < μ (interior L \ K) := hU_open.measure_pos μ ⟨_, hpt_intL, hpt_notK⟩
  have hdisj : Disjoint K (interior L \ K) := disjoint_sdiff_self_right
  have hunion : K ∪ (interior L \ K) ⊆ L :=
    union_subset hKL (Set.sdiff_subset.trans interior_subset)
  have hsum : μ K + μ (interior L \ K) ≤ μ K := by
    calc μ K + μ (interior L \ K)
        = μ (K ∪ (interior L \ K)) :=
          (measure_union hdisj hU_open.measurableSet).symm
      _ ≤ μ L := measure_mono hunion
      _ ≤ μ K := hμ
  have hK_fin : μ K ≠ ⊤ := ne_top_of_le_ne_top hL_fin (measure_mono hKL)
  have hsum' : μ K + μ (interior L \ K) ≤ μ K + 0 := by simpa using hsum
  exact hU_pos.not_ge ((ENNReal.add_le_add_iff_left hK_fin).mp hsum')

/-- Real-valued volume cancellation in finite-dimensional real inner product spaces: if
$K \subseteq L$ with $K$ closed of nonempty interior and $L$ convex and bounded satisfying
$\mathrm{vol}_{\mathbb{R}}(L) \le \mathrm{vol}_{\mathbb{R}}(K)$, then $K = L$. -/
theorem eq_of_subset_of_volume_real_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K L : Set E} (hK_closed : IsClosed K) (hL_conv : Convex ℝ L)
    (hK_int : (interior K).Nonempty) (hKL : K ⊆ L) (hL_bdd : Bornology.IsBounded L)
    (hvol : volume.real L ≤ volume.real K) : K = L := by
  have hL_fin : volume L ≠ ⊤ := hL_bdd.measure_lt_top.ne
  have hK_fin : volume K ≠ ⊤ := ne_top_of_le_ne_top hL_fin (measure_mono hKL)
  exact eq_of_subset_of_measure_le hK_closed hL_conv hK_int hKL hL_fin
    ((ENNReal.toReal_le_toReal hL_fin hK_fin).mp hvol)

/-- Sharpness witness on $\mathbb{R}$: without boundedness of $L$, `volume.real Set.univ = 0`
totalizes to zero, so `[0, 1] ⊆ Set.univ` satisfies `volume.real Set.univ ≤ volume.real [0, 1]`
while `[0, 1] ≠ Set.univ`. -/
theorem exists_subset_volume_real_le_ne_of_unbounded :
    ∃ K L : Set ℝ, IsClosed K ∧ Convex ℝ L ∧ (interior K).Nonempty ∧ K ⊆ L ∧
      volume.real L ≤ volume.real K ∧ K ≠ L := by
  refine ⟨Icc 0 1, Set.univ, isClosed_Icc, convex_univ, ⟨1 / 2, by simp; norm_num⟩,
    subset_univ _, ?_, ?_⟩
  · simp [Measure.real]
  · intro h
    have : (2 : ℝ) ∈ Icc (0 : ℝ) 1 := h.symm ▸ mem_univ 2
    norm_num at this

end MeasureCancellation

/-! ### 3. Extreme points of closed simplices and reflection asymmetry -/

section ReflectionAsymmetry

/-- The extreme points of the closed simplex $\Delta(s)$ are precisely its vertices
$\mathrm{range}(s.\mathrm{points})$. -/
theorem extremePoints_closedSimplex {E : Type*} [AddCommGroup E] [Module ℝ E] {k : ℕ}
    (s : Affine.Simplex ℝ E k) : s.closedSimplex.extremePoints ℝ = Set.range s.points := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, rfl⟩
  rw [mem_extremePoints]
  refine ⟨s.point_mem_closedSimplex i, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨α, hα0, hα1, rfl⟩ := s.mem_closedSimplex_iff.mp hx
  obtain ⟨β, hβ0, hβ1, rfl⟩ := s.mem_closedSimplex_iff.mp hy
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxy
  let e : Fin (k + 1) → ℝ := fun j ↦ if j = i then 1 else 0
  have he1 : ∑ j : Fin (k + 1), e j = 1 := by simp [e]
  have hsum_ab : ∑ j : Fin (k + 1), (a * α j + b * β j) = 1 := by
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hα1, hβ1, mul_one, hab]
  have hpt : ∑ j : Fin (k + 1), (a * α j + b * β j) • s.points j =
      ∑ j : Fin (k + 1), e j • s.points j := by
    simp_rw [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    have he_pt : ∑ j : Fin (k + 1), e j • s.points j = s.points i := by simp [e, Finset.sum_ite_eq']
    rw [hcomb, he_pt]
  have hcoord := s.barycentric_coords_injective hsum_ab he1 hpt
  have hα_le : α i ≤ 1 := hα1 ▸ Finset.single_le_sum (fun j _ ↦ hα0 j) (Finset.mem_univ i)
  have hβ_le : β i ≤ 1 := hβ1 ▸ Finset.single_le_sum (fun j _ ↦ hβ0 j) (Finset.mem_univ i)
  have hi_eq := congrFun hcoord i; simp only [e, ite_true] at hi_eq
  have hαi : α i = 1 := by nlinarith
  have hβi : β i = 1 := by nlinarith
  have hzero : ∀ j : Fin (k + 1), j ≠ i → α j = 0 ∧ β j = 0 := fun j hji ↦ by
    have h0 := congrFun hcoord j; simp only [e, hji, ite_false] at h0
    exact ⟨by nlinarith [hα0 j, hβ0 j], by nlinarith [hα0 j, hβ0 j]⟩
  have hx_eq : ∑ j : Fin (k + 1), α j • s.points j = s.points i := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [(hzero j hji).1]) (by simp), hαi, one_smul]
  have hy_eq : ∑ j : Fin (k + 1), β j • s.points j = s.points i := by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [(hzero j hji).2]) (by simp), hβi, one_smul]
  exact ⟨hx_eq, hy_eq⟩

/-- In dimension $n \ge 2$, no $n$-simplex $K$ is positively homothetic to its reflection $-K$. -/
theorem not_isHomotheticSet_neg_of_isSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {K : Set E} (hK : IsSimplex K) :
    ¬ IsHomotheticSet K (-K) := by
  rintro ⟨v, r, hr, hneg⟩
  set n : ℕ := Module.finrank ℝ E
  obtain ⟨_, s, rfl⟩ := hK
  let T : E ≃ᵃ[ℝ] E := homothetyEquiv (-v) (neg_ne_zero.mpr hr.ne')
  have hT_apply (x : E) : T x = -(v + r • x) := by
    simp only [T, homothetyEquiv_apply, vadd_eq_add, neg_smul]
    abel
  have hT_image : T '' s.closedSimplex = s.closedSimplex := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxneg : v + r • x ∈ -s.closedSimplex := by
        rw [hneg]
        exact ⟨r • x, ⟨x, hx, rfl⟩, by simp [vadd_eq_add]⟩
      simpa [hT_apply] using hxneg
    · intro hy
      have hyneg : -y ∈ -s.closedSimplex := by simpa using hy
      rw [hneg] at hyneg
      obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := hyneg
      refine ⟨x, hx, ?_⟩
      rw [hT_apply]
      simpa [vadd_eq_add] using (congrArg Neg.neg hxy).trans (neg_neg y)
  have hT_ext : T '' (s.closedSimplex.extremePoints ℝ) = s.closedSimplex.extremePoints ℝ := by
    rw [affineEquiv_image_extremePoints, hT_image]
  have hT_range : T '' Set.range s.points = Set.range s.points := by
    simpa [extremePoints_closedSimplex] using hT_ext
  have hσ_exists : ∀ i : Fin (n + 1), ∃ j : Fin (n + 1), s.points j = T (s.points i) := by
    intro i
    have hmem : T (s.points i) ∈ Set.range s.points := by
      rw [← hT_range]
      exact ⟨s.points i, ⟨i, rfl⟩, rfl⟩
    exact hmem
  choose f hf using hσ_exists
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ s.independent.injective (T.injective ?_), fun j ↦ ?_⟩
    · rw [← hf i, ← hf j, hij]
    · have hmem : s.points j ∈ T '' Set.range s.points := by
        rw [hT_range]; exact ⟨j, rfl⟩
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hmem
      exact ⟨i, s.independent.injective ((hf i).trans hi)⟩
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective f hf_bij
  have hσ (i : Fin (n + 1)) : T (s.points i) = s.points (σ i) := (hf i).symm
  let c : E := s.centroid
  have hc_sum : c = (n + 1 : ℝ)⁻¹ • ∑ i : Fin (n + 1), s.points i :=
    s.centroid_eq_smul_sum
  have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hTc : T c = c := by
    have hsumT : ∑ i : Fin (n + 1), T (s.points i) = ∑ i : Fin (n + 1), s.points i := by
      calc ∑ i : Fin (n + 1), T (s.points i)
          = ∑ i : Fin (n + 1), s.points (σ i) := Finset.sum_congr rfl fun i _ ↦ hσ i
        _ = ∑ i : Fin (n + 1), s.points i := Fintype.sum_equiv σ _ _ fun _ ↦ rfl
    have hlin : ∑ i : Fin (n + 1), T (s.points i) =
        (n + 1 : ℝ) • (-v) + (-r) • ∑ i : Fin (n + 1), s.points i := by
      simp only [T, homothetyEquiv_apply, vadd_eq_add, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, neg_smul, smul_sum, Finset.sum_neg_distrib]
      congr 1
      rw [← Finset.card_fin (n + 1), ← Finset.sum_const]
      simp [← Nat.cast_smul_eq_nsmul ℝ]
    rw [hlin] at hsumT
    have hdiv := congrArg (fun x ↦ (n + 1 : ℝ)⁻¹ • x) hsumT
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul] at hdiv
    have hc_eq : T c = -v + (-r) • c := by simp [T, homothetyEquiv_apply, vadd_eq_add]
    rw [hc_eq, hc_sum]
    simpa [smul_smul, mul_comm] using hdiv
  have hT_sub (x : E) : T x - c = (-r) • (x - c) := by
    calc T x - c = T x - T c := by rw [hTc]
      _ = -(v + r • x) - -(v + r • c) := by rw [hT_apply, hT_apply]
      _ = r • c - r • x := by
        rw [sub_neg_eq_add, neg_add]
        abel
      _ = (-r) • (x - c) := by
        rw [neg_smul, smul_sub]
        abel
  have hiter_sub : ∀ (m : ℕ) (x : E), (T^[m]) x - c = (-r) ^ m • (x - c) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', hT_sub, ih, ← smul_assoc, smul_eq_mul, pow_succ']
  have hiter_pt : ∀ (m : ℕ) (i : Fin (n + 1)), (T^[m]) (s.points i) = s.points ((σ ^ m) i) := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [Function.iterate_succ_apply', ih, hσ, pow_succ', Equiv.Perm.mul_apply]
  have hpt_ne_c : ∀ i : Fin (n + 1), s.points i ≠ c := by
    intro i hi
    let α : Fin (n + 1) → ℝ := fun j ↦ if j = i then 1 else 0
    let β : Fin (n + 1) → ℝ := fun _ ↦ (n + 1 : ℝ)⁻¹
    have hα1 : ∑ j : Fin (n + 1), α j = 1 := by simp [α]
    have hβ1 : ∑ j : Fin (n + 1), β j = 1 := by
      simp [β, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne']
    have hsum : ∑ j : Fin (n + 1), α j • s.points j = ∑ j : Fin (n + 1), β j • s.points j := by
      have hL : ∑ j : Fin (n + 1), α j • s.points j = s.points i := by
        simp [α, Finset.sum_ite_eq']
      have hR : ∑ j : Fin (n + 1), β j • s.points j = c := by
        rw [hc_sum, ← Finset.smul_sum]
      rw [hL, hR, hi]
    have hcoef := congrFun (s.barycentric_coords_injective hα1 hβ1 hsum) i
    simp only [α, ite_true, β] at hcoef
    have hge : (3 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 1)
    have hinv : (n + 1 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  let m : ℕ := 2 * orderOf σ
  have hm_pos : 0 < m := Nat.mul_pos (by decide) (orderOf_pos σ)
  have hm_pow : σ ^ m = 1 := by
    dsimp [m]
    rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hr1 : r = 1 := by
    have h0 := hiter_sub m (s.points 0)
    rw [hiter_pt m 0, hm_pow, Equiv.Perm.one_apply] at h0
    have heven : (-r) ^ m = r ^ m := by
      dsimp [m]
      rw [pow_mul, neg_sq, ← pow_mul]
    rw [heven] at h0
    have hdiff : (1 - r ^ m) • (s.points 0 - c) = 0 := by
      rw [sub_smul, one_smul]
      exact sub_eq_zero.mpr h0
    rcases smul_eq_zero.mp hdiff with hrpow | hc0
    · have hrpow1 : r ^ m = 1 := (sub_eq_zero.mp hrpow).symm
      rcases lt_trichotomy r 1 with hlt | rfl | hgt
      · exact False.elim ((pow_lt_one₀ hr.le hlt hm_pos.ne').ne hrpow1)
      · rfl
      · exact False.elim ((one_lt_pow₀ hgt hm_pos.ne').ne' hrpow1)
    · exact False.elim (hpt_ne_c 0 (sub_eq_zero.mp hc0))
  have hT_simp (x : E) : T x - c = -(x - c) := by
    simpa [hr1] using hT_sub x
  have hpair (i : Fin (n + 1)) : s.points i + s.points (σ i) = 2 • c := by
    have h1 := hT_simp (s.points i)
    rw [hσ i] at h1
    have h2 : s.points i + s.points (σ i) = (s.points i - c) + (s.points (σ i) - c) + 2 • c := by
      rw [two_smul]; abel
    rw [h2, h1, add_neg_cancel, zero_add]
  have h_inv (i : Fin (n + 1)) : σ (σ i) = i := by
    apply s.independent.injective
    have h1 := hT_simp (T (s.points i))
    have h2 := hT_simp (s.points i)
    rw [h2, neg_neg, sub_left_inj] at h1
    simpa [hσ] using h1
  have h_nofix (i : Fin (n + 1)) : σ i ≠ i := by
    intro hi
    have hp2 := hpair i
    rw [hi] at hp2
    have hp2' : (2 : ℝ) • s.points i = (2 : ℝ) • c := by
      rw [two_smul ℝ, two_smul ℝ]
      simpa [two_smul] using hp2
    exact hpt_ne_c i (smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0) hp2')
  have hcard_lt : #({0, σ 0} : Finset (Fin (n + 1))) < Fintype.card (Fin (n + 1)) := by
    calc #({0, σ 0} : Finset (Fin (n + 1))) ≤ 2 := Finset.card_le_two
      _ < n + 1 := by omega
      _ = Fintype.card (Fin (n + 1)) := (Fintype.card_fin (n + 1)).symm
  obtain ⟨j, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({0, σ 0} : Finset (Fin (n + 1)))) (t := Finset.univ) (by simpa using hcard_lt)
  have hj0 : j ≠ 0 := fun h ↦ hj.2 (by simp [h])
  have hjσ0 : j ≠ σ 0 := fun h ↦ hj.2 (by simp [h])
  have hσj0 : σ j ≠ 0 := fun h ↦ hjσ0 (by rw [← h_inv j, h])
  let α : Fin (n + 1) → ℝ := fun k ↦ if k = 0 ∨ k = σ 0 then (1 / 2 : ℝ) else 0
  let β : Fin (n + 1) → ℝ := fun k ↦ if k = j ∨ k = σ j then (1 / 2 : ℝ) else 0
  have hα_sum : ∑ k : Fin (n + 1), α k = 1 := by
    have hsep : ∀ k : Fin (n + 1), α k = (if k = 0 then (1 / 2 : ℝ) else 0) +
        if k = σ 0 then (1 / 2 : ℝ) else 0 := by
      intro k
      by_cases h0 : k = 0 <;> by_cases h1 : k = σ 0
      · exact False.elim ((h_nofix 0).symm (h0.symm.trans h1))
      · subst h0; simp [α, h1]
      · subst h1; simp [α, h0]
      · simp [α, h0, h1]
    simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  have hβ_sum : ∑ k : Fin (n + 1), β k = 1 := by
    have hsep : ∀ k : Fin (n + 1), β k = (if k = j then (1 / 2 : ℝ) else 0) +
        if k = σ j then (1 / 2 : ℝ) else 0 := by
      intro k
      by_cases h0 : k = j <;> by_cases h1 : k = σ j
      · exact False.elim ((h_nofix j).symm (h0.symm.trans h1))
      · subst h0; simp [β, h1]
      · subst h1; simp [β, h0]
      · simp [β, h0, h1]
    simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
  have h2c : (2 : ℕ) • c = (2 : ℝ) • c := by rw [two_smul, two_smul ℝ]
  have hα_pt : ∑ k : Fin (n + 1), α k • s.points k = c := by
    have hsep : ∀ k : Fin (n + 1), α k • s.points k =
        (if k = 0 then (1 / 2 : ℝ) • s.points 0 else 0) +
          if k = σ 0 then (1 / 2 : ℝ) • s.points (σ 0) else 0 := by
      intro k
      by_cases h0 : k = 0 <;> by_cases h1 : k = σ 0
      · exact False.elim ((h_nofix 0).symm (h0.symm.trans h1))
      · subst h0; simp [α, h1]
      · subst h1; simp [α, h0]
      · simp [α, h0, h1]
    simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← smul_add, hpair 0, h2c, ← smul_assoc, smul_eq_mul]
    norm_num
  have hβ_pt : ∑ k : Fin (n + 1), β k • s.points k = c := by
    have hsep : ∀ k : Fin (n + 1), β k • s.points k =
        (if k = j then (1 / 2 : ℝ) • s.points j else 0) +
          if k = σ j then (1 / 2 : ℝ) • s.points (σ j) else 0 := by
      intro k
      by_cases h0 : k = j <;> by_cases h1 : k = σ j
      · exact False.elim ((h_nofix j).symm (h0.symm.trans h1))
      · subst h0; simp [β, h1]
      · subst h1; simp [β, h0]
      · simp [β, h0, h1]
    simp_rw [hsep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← smul_add, hpair j, h2c, ← smul_assoc, smul_eq_mul]
    norm_num
  have hcoef := congrFun (s.barycentric_coords_injective hα_sum hβ_sum (hα_pt.trans hβ_pt.symm)) 0
  simp only [α, β, ite_true, true_or, hj0.symm, hσj0.symm, or_self, ite_false] at hcoef
  norm_num at hcoef

/-- In dimension $n \ge 2$, no $n$-simplex $K$ is a translate of $-K$. -/
theorem not_isTranslateSet_neg_of_isSimplex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {K : Set E} (hK : IsSimplex K) :
    ¬ IsTranslateSet K (-K) :=
  fun h ↦ not_isHomotheticSet_neg_of_isSimplex hdim hK h.isHomotheticSet

/-- Positive 1-dimensional witness: `[0, 1] ⊂ ℝ` is a `1`-simplex that is a translate (hence
positively homothetic) to `-[0, 1]`. -/
theorem isSimplex_and_isHomotheticSet_neg_Icc_zero_one :
    IsSimplex (Icc (0 : ℝ) 1) ∧ IsHomotheticSet (Icc (0 : ℝ) 1) (-Icc (0 : ℝ) 1) := by
  refine ⟨isSimplex_Icc zero_lt_one, IsTranslateSet.isHomotheticSet ⟨-1, ?_⟩⟩
  ext x
  simp only [Set.mem_neg, mem_vadd_set, vadd_eq_add]
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨x + 1, ⟨by linarith, by linarith⟩, by ring⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    constructor <;> linarith

/-- Negative 2-dimensional witness: `(Affine.Simplex.stdEuclideanSimplex 2).closedSimplex` is not
positively homothetic to `-(Affine.Simplex.stdEuclideanSimplex 2).closedSimplex`. -/
theorem not_isHomotheticSet_neg_stdEuclideanSimplex_two :
    ¬ IsHomotheticSet (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex
      (-(Affine.Simplex.stdEuclideanSimplex 2).closedSimplex) :=
  not_isHomotheticSet_neg_of_isSimplex (by simp) (isSimplex_stdEuclideanSimplex 2)

end ReflectionAsymmetry

/-! ### 4. Schneider's lemma on Minkowski summands of a simplex -/

section SchneiderLemma

/-- **Schneider's lemma on Minkowski summands of a simplex**: if $K, L$ are compact convex sets with
nonempty interior in a finite-dimensional real normed space $E$ such that $K + L$ is a simplex,
then $K$ and $L$ are themselves simplices and $K$ is positively homothetic to $L$. -/
theorem isSimplex_and_isHomotheticSet_of_isSimplex_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K L : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    (hL_comp : IsCompact L) (hL_conv : Convex ℝ L) (hL_int : (interior L).Nonempty)
    (hKL : IsSimplex (K + L)) :
    IsSimplex K ∧ IsSimplex L ∧ IsHomotheticSet K L := by
  set n : ℕ := Module.finrank ℝ E
  obtain ⟨s, hs⟩ := isSimplex_iff_of_finiteDimensional.mp hKL
  let w : Fin (n + 1) → E := s.points
  have hw_mem : ∀ i : Fin (n + 1), w i ∈ K + L := fun i ↦ by
    rw [hs]; exact s.point_mem_closedSimplex i
  have huv_ex : ∀ i : Fin (n + 1), ∃ u ∈ K, ∃ v ∈ L, u + v = w i := by
    intro i
    simpa [Set.mem_add] using hw_mem i
  choose u hu v hv huv using huv_ex
  let KB : ConvexBody E := ⟨K, hK_conv, hK_comp, hK_int.mono interior_subset⟩
  let LB : ConvexBody E := ⟨L, hL_conv, hL_comp, hL_int.mono interior_subset⟩
  let UK : ConvexBody E :=
    ⟨convexHull ℝ (Set.range u), convex_convexHull ℝ _,
      (Set.finite_range u).isCompact_convexHull ℝ,
      ⟨u 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩⟩
  let VL : ConvexBody E :=
    ⟨convexHull ℝ (Set.range v), convex_convexHull ℝ _,
      (Set.finite_range v).isCompact_convexHull ℝ,
      ⟨v 0, subset_convexHull ℝ _ (Set.mem_range_self 0)⟩⟩
  have hUK_le : UK ≤ KB :=
    convexHull_min (Set.range_subset_iff.mpr hu) hK_conv
  have hVL_le : VL ≤ LB :=
    convexHull_min (Set.range_subset_iff.mpr hv) hL_conv
  have hKL_le_UV : KB + LB ≤ UK + VL := by
    intro x hx
    have hx_s : x ∈ s.closedSimplex := hs ▸ hx
    rw [Affine.Simplex.closedSimplex_def] at hx_s
    refine convexHull_min ?_ (UK + VL).convex hx_s
    rintro _ ⟨i, rfl⟩
    exact ⟨u i, subset_convexHull ℝ _ (Set.mem_range_self i),
      v i, subset_convexHull ℝ _ (Set.mem_range_self i), huv i⟩
  have hUK_eq : UK = KB := by
    refine ConvexBody.eq_iff_supportFun_eq.mpr (funext fun f ↦ le_antisymm
      (ConvexBody.le_iff_forall_supportFun_le.mp hUK_le f) ?_)
    have h1 := ConvexBody.le_iff_forall_supportFun_le.mp hKL_le_UV f
    rw [ConvexBody.supportFun_add, ConvexBody.supportFun_add] at h1
    have h2 := ConvexBody.le_iff_forall_supportFun_le.mp hVL_le f
    linarith
  have hVL_eq : VL = LB := by
    refine ConvexBody.eq_iff_supportFun_eq.mpr (funext fun f ↦ le_antisymm
      (ConvexBody.le_iff_forall_supportFun_le.mp hVL_le f) ?_)
    have h1 := ConvexBody.le_iff_forall_supportFun_le.mp hKL_le_UV f
    rw [ConvexBody.supportFun_add, ConvexBody.supportFun_add] at h1
    have h2 := ConvexBody.le_iff_forall_supportFun_le.mp hUK_le f
    linarith
  have hK_eq_hull : K = convexHull ℝ (Set.range u) :=
    (congrArg (fun B : ConvexBody E ↦ (B : Set E)) hUK_eq).symm
  have hL_eq_hull : L = convexHull ℝ (Set.range v) :=
    (congrArg (fun B : ConvexBody E ↦ (B : Set E)) hVL_eq).symm
  have hspan_u : affineSpan ℝ (Set.range u) = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mp (hK_eq_hull ▸ hK_int)
  have hspan_v : affineSpan ℝ (Set.range v) = ⊤ :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mp (hL_eq_hull ▸ hL_int)
  have hu_indep : AffineIndependent ℝ u := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ u (Fintype.card_fin (n + 1)),
      ← direction_affineSpan, hspan_u, AffineSubspace.direction_top, finrank_top]
  have hv_indep : AffineIndependent ℝ v := by
    rw [affineIndependent_iff_finrank_vectorSpan_eq ℝ v (Fintype.card_fin (n + 1)),
      ← direction_affineSpan, hspan_v, AffineSubspace.direction_top, finrank_top]
  let su : Affine.Simplex ℝ E n := ⟨u, hu_indep⟩
  let sv : Affine.Simplex ℝ E n := ⟨v, hv_indep⟩
  have hK_simp : IsSimplex K := ⟨inferInstance, su, hK_eq_hull⟩
  have hL_simp : IsSimplex L := ⟨inferInstance, sv, hL_eq_hull⟩
  refine ⟨hK_simp, hL_simp, ?_⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
  · have : Subsingleton E := Module.finrank_zero_iff.mp hn0
    obtain ⟨xK, hxK⟩ := hK_int
    obtain ⟨xL, hxL⟩ := hL_int
    have hxK' : (0 : E) ∈ K := Subsingleton.elim (0 : E) xK ▸ interior_subset hxK
    have hxL' : (0 : E) ∈ L := Subsingleton.elim (0 : E) xL ▸ interior_subset hxL
    have hK0 : K = {0} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hxK', fun _ _ ↦ Subsingleton.elim _ _⟩
    have hL0 : L = {0} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hxL', fun _ _ ↦ Subsingleton.elim _ _⟩
    rw [hK0, hL0]
    exact isHomotheticSet_refl _
  · let ew : Fin n → E := fun i ↦ w i.succ - w 0
    have hew_li : LinearIndependent ℝ ew := s.linearIndependent_points_succ_sub_zero
    have hew_span : Submodule.span ℝ (Set.range ew) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hew_li, Fintype.card_fin])
    let b : Module.Basis (Fin n) ℝ E := Module.Basis.mk hew_li hew_span.ge
    let φ : Fin (n + 1) → StrongDual ℝ E := Fin.cases
      (∑ i : Fin n, (b.coord i).toContinuousLinearMap)
      (fun i ↦ -(b.coord i).toContinuousLinearMap)
    let c₀ : Fin (n + 1) → ℝ := Fin.cases (φ 0 (w 0) + 1) (fun i ↦ φ i.succ (w 0))
    have hφ_w : ∀ k j : Fin (n + 1), φ k (w j) = if j = k then c₀ k - 1 else c₀ k := by
      refine Fin.cases (Fin.cases ?_ ?_) (fun i ↦ Fin.cases ?_ ?_)
      · simp [c₀]
      · intro m
        have hstep : φ 0 (w m.succ) - φ 0 (w 0) = φ 0 (ew m) := by simp [ew, map_sub]
        have heval : φ 0 (ew m) = 1 := by
          have hbm : b m = ew m := Module.Basis.mk_apply hew_li hew_span.ge m
          simp only [φ, Fin.cases_zero, FunLike.coe_sum, Finset.sum_apply,
            LinearMap.coe_toContinuousLinearMap']
          rw [← hbm]
          simp [b.coord_apply, Finsupp.single_apply]
        have hm0 : m.succ ≠ (0 : Fin (n + 1)) := Fin.succ_ne_zero m
        simp only [hm0, ite_false, c₀, Fin.cases_zero]
        linarith
      · simp [c₀, (Fin.succ_ne_zero i).symm]
      · intro m
        have hstep : φ i.succ (w m.succ) - φ i.succ (w 0) = φ i.succ (ew m) := by
          simp [ew, map_sub]
        have heval : φ i.succ (ew m) = if m = i then -1 else 0 := by
          have hbm : b m = ew m := Module.Basis.mk_apply hew_li hew_span.ge m
          simp only [φ, Fin.cases_succ, neg_apply, LinearMap.coe_toContinuousLinearMap']
          rw [← hbm]
          simp only [b.coord_apply]
          by_cases h : m = i
          · subst h; simp
          · simp [h, Finsupp.single_eq_of_ne (Ne.symm h)]
        simp only [c₀, Fin.cases_succ]
        by_cases hmi : m = i
        · subst hmi
          simp only [ite_true] at heval ⊢
          linarith
        · have hne : m.succ ≠ i.succ := fun h ↦ hmi (Fin.succ_injective _ h)
          simp only [hmi, hne, ite_false] at heval ⊢
          linarith
    have hφ_w_self : ∀ k : Fin (n + 1), φ k (w k) = c₀ k - 1 := fun k ↦ by simp [hφ_w]
    have hφ_w_ne : ∀ {k j : Fin (n + 1)}, j ≠ k → φ k (w j) = c₀ k := fun h ↦ by simp [hφ_w, h]
    have hKL_sup : ∀ k : Fin (n + 1), (KB + LB).supportFun (φ k) = c₀ k := by
      intro k
      refine le_antisymm ((KB + LB).supportFun_le_iff.mpr fun x hx ↦ ?_) ?_
      · have hx_s : x ∈ convexHull ℝ (Set.range w) := by
          have hx' : x ∈ K + L := hx
          rwa [hs, Affine.Simplex.closedSimplex_def] at hx'
        have hmem_half : x ∈ {y : E | φ k y ≤ c₀ k} := by
          refine convexHull_min ?_
            ((convex_Iic (c₀ k)).linear_preimage (φ k).toLinearMap) hx_s
          rintro _ ⟨j, rfl⟩
          have hj_le : φ k (w j) ≤ c₀ k := by rw [hφ_w]; split_ifs <;> linarith
          exact hj_le
        exact hmem_half
      · obtain ⟨j, hjk⟩ : ∃ j : Fin (n + 1), j ≠ k := by
          by_cases hk0 : k = 0
          · exact ⟨⟨1, by omega⟩, by simp [hk0, Fin.ext_iff]⟩
          · exact ⟨0, Ne.symm hk0⟩
        have hwj : w j ∈ KB + LB := hw_mem j
        have hval := (KB + LB).apply_le_supportFun (φ k) hwj
        rwa [hφ_w_ne hjk] at hval
    have h_att_ne : ∀ k j : Fin (n + 1), j ≠ k →
        φ k (u j) = KB.supportFun (φ k) ∧ φ k (v j) = LB.supportFun (φ k) := by
      intro k j hjk
      have hu_le : φ k (u j) ≤ KB.supportFun (φ k) := KB.apply_le_supportFun (φ k) (hu j)
      have hv_le : φ k (v j) ≤ LB.supportFun (φ k) := LB.apply_le_supportFun (φ k) (hv j)
      have hsum : φ k (u j) + φ k (v j) = KB.supportFun (φ k) + LB.supportFun (φ k) := by
        rw [← map_add, huv j, hφ_w_ne hjk, ← hKL_sup k, ConvexBody.supportFun_add]
      exact ⟨by linarith, by linarith⟩
    have hδ_pos_aux : ∀ (B : ConvexBody E) (q : Fin (n + 1) → E),
        (∀ k, q k ∈ B) → affineSpan ℝ (Set.range q) = ⊤ →
        (∀ k j, j ≠ k → φ k (q j) = B.supportFun (φ k)) →
        ∀ k, 0 < B.supportFun (φ k) - φ k (q k) := by
      intro B q hq hspanq hatt k
      refine sub_pos.mpr (lt_of_le_of_ne (B.apply_le_supportFun (φ k) (hq k)) fun heq ↦ ?_)
      have hconst : ∀ j : Fin (n + 1), φ k (q j) = B.supportFun (φ k) := fun j ↦
        if hjk : j = k then hjk ▸ heq else hatt k j hjk
      have hker : vectorSpan ℝ (Set.range q) ≤ LinearMap.ker (φ k : E →ₗ[ℝ] ℝ) := by
        rw [vectorSpan_def]; refine Submodule.span_le.mpr ?_
        rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
        simp [LinearMap.mem_ker, vsub_eq_sub, hconst a, hconst b]
      have htop : vectorSpan ℝ (Set.range q) = ⊤ := by
        rw [← direction_affineSpan, hspanq, AffineSubspace.direction_top]
      rw [htop, top_le_iff] at hker
      obtain ⟨j, hjk⟩ : ∃ j : Fin (n + 1), j ≠ k :=
        if hk0 : k = 0 then ⟨⟨1, by omega⟩, by simp [hk0, Fin.ext_iff]⟩ else ⟨0, Ne.symm hk0⟩
      have h0 : φ k (w j - w k) = 0 := LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top)
      rw [map_sub, hφ_w_ne hjk, hφ_w_self] at h0; linarith
    have hδK_pos : ∀ k : Fin (n + 1), 0 < KB.supportFun (φ k) - φ k (u k) :=
      hδ_pos_aux KB u hu hspan_u fun k j hjk ↦ (h_att_ne k j hjk).1
    have hδL_pos : ∀ k : Fin (n + 1), 0 < LB.supportFun (φ k) - φ k (v k) :=
      hδ_pos_aux LB v hv hspan_v fun k j hjk ↦ (h_att_ne k j hjk).2
    have hdual_zero : ∀ z : E, (∀ i : Fin n, φ i.succ z = 0) → z = 0 := fun z hz ↦ by
      refine b.ext_elem fun i ↦ ?_
      have hzi := hz i
      simp only [φ, Fin.cases_succ, neg_apply, LinearMap.coe_toContinuousLinearMap'] at hzi
      simpa [b.repr_self, map_zero] using neg_eq_zero.mp hzi
    let δK : Fin (n + 1) → ℝ := fun k ↦ KB.supportFun (φ k) - φ k (u k)
    let δL : Fin (n + 1) → ℝ := fun k ↦ LB.supportFun (φ k) - φ k (v k)
    have hu_edge : ∀ i : Fin n, u i.succ - u 0 = δK 0 • (w i.succ - w 0) := by
      intro i
      have hstep : u i.succ - u 0 = δK i.succ • (w i.succ - w 0) := by
        refine sub_eq_zero.mp (hdual_zero _ fun j ↦ ?_)
        rw [map_sub, map_sub, map_smul, smul_eq_mul, map_sub, hφ_w_ne (Fin.succ_ne_zero j).symm]
        by_cases hij : j = i
        · subst hij
          rw [hφ_w_self, (h_att_ne j.succ 0 (Fin.succ_ne_zero j).symm).1]
          dsimp [δK]; ring
        · have hsne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h).symm
          rw [hφ_w_ne hsne, (h_att_ne j.succ i.succ hsne).1,
            (h_att_ne j.succ 0 (Fin.succ_ne_zero j).symm).1]
          ring
      have h0 : δK 0 = δK i.succ := by
        have hval := congrArg (φ 0) hstep
        rw [map_sub, (h_att_ne 0 i.succ (Fin.succ_ne_zero i)).1, map_smul, smul_eq_mul,
          map_sub, hφ_w_ne (Fin.succ_ne_zero i), hφ_w_self] at hval
        dsimp [δK] at hval ⊢
        linarith
      rw [hstep, h0]
    have hv_edge : ∀ i : Fin n, v i.succ - v 0 = δL 0 • (w i.succ - w 0) := by
      intro i
      have hstep : v i.succ - v 0 = δL i.succ • (w i.succ - w 0) := by
        refine sub_eq_zero.mp (hdual_zero _ fun j ↦ ?_)
        rw [map_sub, map_sub, map_smul, smul_eq_mul, map_sub, hφ_w_ne (Fin.succ_ne_zero j).symm]
        by_cases hij : j = i
        · subst hij
          rw [hφ_w_self, (h_att_ne j.succ 0 (Fin.succ_ne_zero j).symm).2]
          dsimp [δL]; ring
        · have hsne : i.succ ≠ j.succ := fun h ↦ hij (Fin.succ_injective _ h).symm
          rw [hφ_w_ne hsne, (h_att_ne j.succ i.succ hsne).2,
            (h_att_ne j.succ 0 (Fin.succ_ne_zero j).symm).2]
          ring
      have h0 : δL 0 = δL i.succ := by
        have hval := congrArg (φ 0) hstep
        rw [map_sub, (h_att_ne 0 i.succ (Fin.succ_ne_zero i)).2, map_smul, smul_eq_mul,
          map_sub, hφ_w_ne (Fin.succ_ne_zero i), hφ_w_self] at hval
        dsimp [δL] at hval ⊢
        linarith
      rw [hstep, h0]
    let r : ℝ := δL 0 / δK 0
    have hr : 0 < r := div_pos (hδL_pos 0) (hδK_pos 0)
    have hv_rel : ∀ k : Fin (n + 1), v k = (v 0 - r • u 0) +ᵥ r • u k := by
      refine Fin.cases ?_ (fun i ↦ ?_)
      · simp [vadd_eq_add]
      · have h1 := hv_edge i
        have h2 := hu_edge i
        have hscaled : r • (u i.succ - u 0) = v i.succ - v 0 := by
          rw [h2, h1, ← smul_assoc, smul_eq_mul, div_mul_cancel₀ _ (hδK_pos 0).ne']
        rw [smul_sub] at hscaled
        simp only [vadd_eq_add]
        exact sub_left_inj.mp (by rw [← hscaled]; abel)
    refine ⟨v 0 - r • u 0, r, hr, ?_⟩
    have hrange_v : Set.range v = (v 0 - r • u 0) +ᵥ r • Set.range u := by
      ext y
      simp only [Set.mem_range, mem_vadd_set, mem_smul_set, vadd_eq_add]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨r • u k, ⟨u k, ⟨k, rfl⟩, rfl⟩, (hv_rel k).symm⟩
      · rintro ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
        exact ⟨k, hv_rel k⟩
    rw [hL_eq_hull, hK_eq_hull, hrange_v, convexHull_vadd, convexHull_smul]

/-- Left summand projection of Schneider's lemma. -/
theorem IsSimplex.left_of_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K L : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    (hL_comp : IsCompact L) (hL_conv : Convex ℝ L) (hL_int : (interior L).Nonempty)
    (hKL : IsSimplex (K + L)) : IsSimplex K :=
  (isSimplex_and_isHomotheticSet_of_isSimplex_add
    hK_comp hK_conv hK_int hL_comp hL_conv hL_int hKL).1

/-- Right summand projection of Schneider's lemma. -/
theorem IsSimplex.right_of_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K L : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    (hL_comp : IsCompact L) (hL_conv : Convex ℝ L) (hL_int : (interior L).Nonempty)
    (hKL : IsSimplex (K + L)) : IsSimplex L :=
  (isSimplex_and_isHomotheticSet_of_isSimplex_add
    hK_comp hK_conv hK_int hL_comp hL_conv hL_int hKL).2.1

/-- Homothety projection of Schneider's lemma. -/
theorem IsSimplex.homothetic_of_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K L : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    (hL_comp : IsCompact L) (hL_conv : Convex ℝ L) (hL_int : (interior L).Nonempty)
    (hKL : IsSimplex (K + L)) : IsHomotheticSet K L :=
  (isSimplex_and_isHomotheticSet_of_isSimplex_add
    hK_comp hK_conv hK_int hL_comp hL_conv hL_int hKL).2.2

/-- In dimension $n \ge 2$, the difference body $K + (-K)$ of a simplex $K$ is never a simplex. -/
theorem not_isSimplex_add_neg_of_isSimplex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {K : Set E} (hK : IsSimplex K) : ¬ IsSimplex (K + (-K)) := by
  intro hadd
  have hhom := IsSimplex.homothetic_of_add
    hK.isCompact hK.convex hK.nonempty_interior
    hK.neg.isCompact hK.neg.convex hK.neg.nonempty_interior hadd
  exact not_isHomotheticSet_neg_of_isSimplex hdim hK hhom

/-- Positive 2-dimensional witness for Schneider's lemma:
`(Affine.Simplex.stdEuclideanSimplex 2).closedSimplex` and its dilate
`(2 : ℝ) • (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex` sum to
`(3 : ℝ) • (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex`, which is a simplex, and both
summands are simplices homothetic to each other. -/
theorem exists_schneider_positive_euclidean_two :
    ∃ K L : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
      IsCompact L ∧ Convex ℝ L ∧ (interior L).Nonempty ∧
      IsSimplex (K + L) ∧ IsSimplex K ∧ IsSimplex L ∧ IsHomotheticSet K L := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex
  let L : Set (EuclideanSpace ℝ (Fin 2)) :=
    (2 : ℝ) • (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex
  have hK : IsSimplex K := isSimplex_stdEuclideanSimplex 2
  have hL : IsSimplex L := hK.smul_of_ne_zero (by norm_num)
  have hsum : K + L = (3 : ℝ) • K := by
    have hconv := hK.convex.add_smul (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 2)
    have h12 : (1 : ℝ) + 2 = 3 := by norm_num
    rw [one_smul, h12] at hconv
    exact hconv.symm
  have hKL : IsSimplex (K + L) := by
    rw [hsum]
    exact hK.smul_of_ne_zero (by norm_num)
  exact ⟨K, L, hK.isCompact, hK.convex, hK.nonempty_interior,
    hL.isCompact, hL.convex, hL.nonempty_interior,
    hKL, hK, hL, isHomotheticSet_smul_of_pos K (by norm_num)⟩

/-- Negative 2-dimensional witness:
`(Affine.Simplex.stdEuclideanSimplex 2).closedSimplex +
(-(Affine.Simplex.stdEuclideanSimplex 2).closedSimplex)` is not a simplex. -/
theorem not_isSimplex_stdEuclideanSimplex_two_add_neg :
    ¬ IsSimplex ((Affine.Simplex.stdEuclideanSimplex 2).closedSimplex +
      (-(Affine.Simplex.stdEuclideanSimplex 2).closedSimplex)) :=
  not_isSimplex_add_neg_of_isSimplex (by simp) (isSimplex_stdEuclideanSimplex 2)

/-- Sharpness witness in $\mathbb{R}^2$: the nonempty-interior assumption in Schneider's lemma
cannot be dropped, because `{0} + (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex` is a
simplex while `{0}` is neither a simplex nor homothetic to
`(Affine.Simplex.stdEuclideanSimplex 2).closedSimplex`. -/
theorem exists_schneider_sharpness_empty_interior :
    ∃ K L : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact K ∧ Convex ℝ K ∧ ¬ (interior K).Nonempty ∧
      IsCompact L ∧ Convex ℝ L ∧ (interior L).Nonempty ∧
      IsSimplex (K + L) ∧ ¬ IsSimplex K ∧ ¬ IsHomotheticSet K L := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {0}
  let L : Set (EuclideanSpace ℝ (Fin 2)) := (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex
  have hL : IsSimplex L := isSimplex_stdEuclideanSimplex 2
  have hK_not_int : ¬ (interior K).Nonempty := by
    intro hne
    have htop := (isOpen_interior.affineSpan_eq_top hne)
    have hsub : affineSpan ℝ (interior K) ≤ affineSpan ℝ K := affineSpan_mono ℝ interior_subset
    rw [htop, top_le_iff] at hsub
    have hpt : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈ affineSpan ℝ K :=
      hsub ▸ (trivial : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈
        (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    rw [AffineSubspace.mem_affineSpan_singleton] at hpt
    have h0 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = (0 : ℝ) := by
      rw [hpt]; rfl
    norm_num at h0
  refine ⟨K, L, isCompact_singleton, convex_singleton 0, hK_not_int,
    hL.isCompact, hL.convex, hL.nonempty_interior, ?_, ?_, ?_⟩
  · simpa [K] using hL
  · intro hKs
    exact hK_not_int hKs.nonempty_interior
  · intro hhom
    exact hK_not_int (hhom.symm.nonempty_interior hL.nonempty_interior)

end SchneiderLemma

end PaperLib.Convex
