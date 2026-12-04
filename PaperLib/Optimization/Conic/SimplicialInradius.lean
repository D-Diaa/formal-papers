module

public import PaperLib.Analysis.Matrix.GramCondition
public import PaperLib.Geometry.Sphere.Circumradius
public import PaperLib.Optimization.Conic.SimplexLinearProgramming
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Simplicial Cone Inradius, Polar Circumradius Duality, and the PolyCenter Construction

In a real inner product space, we formalize dual cones, polyhedral polar cones, and simplicial
cones, prove exact spherical circumradius--inradius duality between a polyhedral polar cone and
its dual simplicial cone, derive Gram-eigenvalue and sequential orthogonal-residual lower bounds
on the simplicial inradius, construct the `PolyCenter` circumcenter via minimum-norm convex
combinations of normalized dual rays, and certify concrete `Fin 2` non-vacuity witnesses.

## Main declarations

* Cones & duality: `Optimization.dualCone`, `Optimization.polyhedralPolarCone`,
  `Optimization.simplicialCone`, `Optimization.dualRayVec`,
  `Optimization.dualCone_simplicialCone`, `Optimization.dualCone_polyhedralPolarCone`,
  `Optimization.isWeaklyGeodesicallyConvex_sphere_inter_polyhedralPolarCone`.
* Inradius & duality: `Optimization.coneInradius`,
  `Optimization.le_cos_sphericalCircumradius_of_closedBall_subset_dualCone`,
  `Optimization.coneInradius_simplicialCone_eq_cos_sphericalCircumradius`,
  `Optimization.sin_sq_sphericalCircumradius_add_sq_coneInradius_dualCone`.
* Spectral & sequential bounds: `Optimization.closedBall_subset_simplicialCone`,
  `Optimization.simplicialCone_inradius_ge`, `Optimization.simplicialCone_inradius_ge_phi_div`,
  `Optimization.polyhedralPolarCone_circumradius_le_of_sequential`,
  `Optimization.polyhedralPolarCone_circumradius_fin_one`.
* `PolyCenter` & witnesses: `Optimization.polyCenterInteriorDir`,
  `Optimization.polyCenterSystemSol`, `Optimization.polyCenterRay`,
  `Optimization.polyCenterSimplexImage`, `Optimization.polyCenterMinNormVec`,
  `Optimization.polyCenterPoint`, `Optimization.isSphericalCircumcenter_polyCenterPoint`,
  `Optimization.isSphericalCircumcenter_sphere_inter_polyhedralPolarCone_polyCenterPoint`,
  `Optimization.eq_polyCenterPoint_of_isSphericalCircumcenter`,
  `Optimization.simplicialInradius_fin_two_witness`,
  `Optimization.simplicialInradius_sequential_fin_two_witness`.
-/

public section

open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Optimization

section Helpers

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnx.le), inv_mul_cancel₀ hnx.ne']

private lemma coe_sphere_ne_zero {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : (u : E) ≠ 0 := fun h0 ↦ by
  have hn := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at hn; exact zero_ne_one hn

private lemma inner_inv_smul_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : E} (hc : c ≠ 0) (u : Metric.sphere (0 : E) 1) :
    ⟪‖c‖⁻¹ • c, (u : E)⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le]
  simpa [norm_inv_smul_eq_one hc, norm_eq_of_mem_sphere u] using
    abs_real_inner_le_norm (‖c‖⁻¹ • c) (u : E)

private noncomputable def linIndepBasis {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) : Module.Basis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
  basisOfLinearIndependentOfCardEqFinrank' g hg (by simp)

private lemma coe_linIndepBasis {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) : ⇑(linIndepBasis g hg) = g :=
  coe_basisOfLinearIndependentOfCardEqFinrank' g hg (by simp)

end Helpers

/-! ### 1. Cones and Duality -/

section ConeDuality

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dual cone `{y | ∀ x ∈ K, 0 ≤ ⟪x, y⟫_ℝ}` of a set `K : Set E`. -/
def dualCone (K : Set E) : Set E := {y | ∀ x ∈ K, 0 ≤ ⟪x, y⟫_ℝ}

/-- Definitional unfolding of `Optimization.dualCone`. -/
theorem dualCone_def (K : Set E) : dualCone K = {y | ∀ x ∈ K, 0 ≤ ⟪x, y⟫_ℝ} := (rfl)

/-- Membership characterization for `Optimization.dualCone`. -/
@[simp, grind =]
theorem mem_dualCone_iff {K : Set E} {y : E} : y ∈ dualCone K ↔ ∀ x ∈ K, 0 ≤ ⟪x, y⟫_ℝ := Iff.rfl

/-- `0` belongs to `dualCone K`. -/
theorem zero_mem_dualCone (K : Set E) : (0 : E) ∈ dualCone K := fun _ _ ↦ by simp

/-- `dualCone K` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_dualCone {K : Set E} {a : ℝ} (ha : 0 ≤ a) {y : E} (hy : y ∈ dualCone K) :
    a • y ∈ dualCone K := fun x hx ↦ by rw [real_inner_smul_right]; exact mul_nonneg ha (hy x hx)

/-- `dualCone K` is closed under addition. -/
theorem add_mem_dualCone {K : Set E} {y z : E} (hy : y ∈ dualCone K) (hz : z ∈ dualCone K) :
    y + z ∈ dualCone K := fun x hx ↦ by rw [inner_add_right]; exact add_nonneg (hy x hx) (hz x hx)

/-- `dualCone K` is closed in `E`. -/
theorem isClosed_dualCone (K : Set E) : IsClosed (dualCone K) := by
  rw [show dualCone K = ⋂ x ∈ K, {y : E | 0 ≤ ⟪x, y⟫_ℝ} by ext y; simp]
  exact isClosed_biInter fun _ _ ↦
    isClosed_le continuous_const (continuous_const.inner continuous_id)

/-- `dualCone K` is convex. -/
theorem convex_dualCone (K : Set E) : Convex ℝ (dualCone K) := fun _ hy _ hz _ _ ha hb _ ↦
  add_mem_dualCone (smul_mem_dualCone ha hy) (smul_mem_dualCone hb hz)

/-- `dualCone` is antitone with respect to set inclusion. -/
theorem dualCone_antitone {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) : dualCone K₂ ⊆ dualCone K₁ :=
  fun _ hy x hx ↦ hy x (h hx)

/-- The polyhedral polar cone `{c | ∀ i, 0 ≤ ⟪g i, c⟫_ℝ}` generated by `g : ι → E`. -/
def polyhedralPolarCone (g : ι → E) : Set E := {c | ∀ i, 0 ≤ ⟪g i, c⟫_ℝ}

/-- Definitional unfolding of `Optimization.polyhedralPolarCone`. -/
theorem polyhedralPolarCone_def (g : ι → E) :
    polyhedralPolarCone g = {c | ∀ i, 0 ≤ ⟪g i, c⟫_ℝ} := (rfl)

/-- Membership characterization for `Optimization.polyhedralPolarCone`. -/
@[simp, grind =]
theorem mem_polyhedralPolarCone_iff (g : ι → E) {c : E} :
    c ∈ polyhedralPolarCone g ↔ ∀ i, 0 ≤ ⟪g i, c⟫_ℝ := Iff.rfl

/-- `polyhedralPolarCone g` equals `dualCone (Set.range g)`. -/
theorem polyhedralPolarCone_eq_dualCone_range (g : ι → E) :
    polyhedralPolarCone g = dualCone (Set.range g) := by ext c; simp

/-- `polyhedralPolarCone g` is closed in `E`. -/
theorem isClosed_polyhedralPolarCone (g : ι → E) : IsClosed (polyhedralPolarCone g) :=
  polyhedralPolarCone_eq_dualCone_range g ▸ isClosed_dualCone _

/-- `polyhedralPolarCone g` is convex. -/
theorem convex_polyhedralPolarCone (g : ι → E) : Convex ℝ (polyhedralPolarCone g) :=
  polyhedralPolarCone_eq_dualCone_range g ▸ convex_dualCone _

/-- `polyhedralPolarCone g` is closed under nonnegative scaling. -/
theorem smul_mem_polyhedralPolarCone {g : ι → E} {a : ℝ} (ha : 0 ≤ a) {c : E}
    (hc : c ∈ polyhedralPolarCone g) : a • c ∈ polyhedralPolarCone g := by
  rw [polyhedralPolarCone_eq_dualCone_range] at hc ⊢; exact smul_mem_dualCone ha hc

/-- When `g : ι → E` spans `E`, the unit-sphere section of `polyhedralPolarCone g` is weakly
geodesically convex. -/
theorem isWeaklyGeodesicallyConvex_sphere_inter_polyhedralPolarCone (g : ι → E)
    (hspan : Submodule.span ℝ (Set.range g) = ⊤) : InnerProductGeometry.IsWeaklyGeodesicallyConvex
      {c : Metric.sphere (0 : E) 1 | (c : E) ∈ polyhedralPolarCone g} := by
  rw [show {c : Metric.sphere (0 : E) 1 | (c : E) ∈ polyhedralPolarCone g} =
    {c : Metric.sphere (0 : E) 1 | ∀ a ∈ Set.range g, 0 ≤ ⟪a, (c : E)⟫_ℝ} by ext c; simp]
  refine InnerProductGeometry.isWeaklyGeodesicallyConvex_iInter_closedHalfspace (Set.range g) ?_
  intro u hu hnu
  have hmem : ∀ x ∈ Submodule.span ℝ (Set.range g), ⟪x, (u : E)⟫_ℝ = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      have h1 := hu y hy; have h2 := hnu y hy; rw [inner_neg_right] at h2; linarith
    | zero => exact inner_zero_left _
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [real_inner_smul_left, hx, mul_zero]
  exact coe_sphere_ne_zero u (inner_self_eq_zero.1 (hmem _ (by rw [hspan]; trivial)))

/-- The simplicial cone `{∑ i, α i • g i | ∀ i, 0 ≤ α i}` generated by `g : ι → E`. -/
def simplicialCone [Fintype ι] (g : ι → E) : Set E :=
  {x | ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ x = ∑ i, α i • g i}

/-- Definitional unfolding of `Optimization.simplicialCone`. -/
theorem simplicialCone_def [Fintype ι] (g : ι → E) :
    simplicialCone g = {x | ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ x = ∑ i, α i • g i} := (rfl)

/-- Membership characterization for `Optimization.simplicialCone`. -/
@[simp, grind =]
theorem mem_simplicialCone_iff [Fintype ι] (g : ι → E) {x : E} :
    x ∈ simplicialCone g ↔ ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ x = ∑ i, α i • g i := Iff.rfl

/-- `0` belongs to `simplicialCone g`. -/
theorem zero_mem_simplicialCone [Fintype ι] (g : ι → E) : (0 : E) ∈ simplicialCone g :=
  ⟨0, fun _ ↦ le_rfl, by simp⟩

/-- Any nonnegative linear combination of `g` lies in `simplicialCone g`. -/
theorem mem_simplicialCone_of_nonneg [Fintype ι] (g : ι → E) {α : ι → ℝ} (hα : ∀ i, 0 ≤ α i) :
    (∑ i, α i • g i) ∈ simplicialCone g := ⟨α, hα, rfl⟩

/-- Each generator `g i` belongs to `simplicialCone g`. -/
theorem mem_simplicialCone_self [Fintype ι] (g : ι → E) (i : ι) : g i ∈ simplicialCone g := by
  classical
  exact ⟨Pi.single i 1, fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩

/-- `simplicialCone g` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_simplicialCone [Fintype ι] {g : ι → E} {a : ℝ} (ha : 0 ≤ a) {x : E}
    (hx : x ∈ simplicialCone g) : a • x ∈ simplicialCone g := by
  rcases hx with ⟨α, hα, rfl⟩
  exact ⟨fun i ↦ a * α i, fun i ↦ mul_nonneg ha (hα i), by simp [Finset.smul_sum, smul_smul]⟩

/-- `simplicialCone g` is closed under addition. -/
theorem add_mem_simplicialCone [Fintype ι] {g : ι → E} {x y : E} (hx : x ∈ simplicialCone g)
    (hy : y ∈ simplicialCone g) : x + y ∈ simplicialCone g := by
  rcases hx with ⟨α, hα, rfl⟩; rcases hy with ⟨β, hβ, rfl⟩
  exact ⟨fun i ↦ α i + β i, fun i ↦ add_nonneg (hα i) (hβ i), by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm⟩

/-- Any finite sum of elements of `simplicialCone g` belongs to `simplicialCone g`. -/
theorem sum_mem_simplicialCone [Fintype ι] {κ : Type*} (g : ι → E) (s : Finset κ) {x : κ → E}
    (hx : ∀ k ∈ s, x k ∈ simplicialCone g) : (∑ k ∈ s, x k) ∈ simplicialCone g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_simplicialCone g
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact add_mem_simplicialCone (hx a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hx k (Finset.mem_insert_of_mem hk))

/-- `simplicialCone g` is convex. -/
theorem convex_simplicialCone [Fintype ι] (g : ι → E) : Convex ℝ (simplicialCone g) :=
  fun _ hx _ hy _ _ ha hb _ ↦ add_mem_simplicialCone (smul_mem_simplicialCone ha hx)
    (smul_mem_simplicialCone hb hy)

/-- The dual cone of a simplicial cone equals the corresponding polyhedral polar cone. -/
theorem dualCone_simplicialCone [Fintype ι] (g : ι → E) :
    dualCone (simplicialCone g) = polyhedralPolarCone g := by
  ext y; rw [mem_dualCone_iff, mem_polyhedralPolarCone_iff]
  refine ⟨fun hy i ↦ hy (g i) (mem_simplicialCone_self g i), fun hy x ⟨α, hα, hx⟩ ↦ ?_⟩
  rw [hx, sum_inner]
  exact Finset.sum_nonneg fun i _ ↦ by rw [real_inner_smul_left]; exact mul_nonneg (hα i) (hy i)

end ConeDuality

/-! ### 2. Biorthogonal Dual Rays and Simplicial Bipolarity -/

section BiorthogonalDual

/-- The unique dual ray `dualRayVec g hg k` biorthogonal to `g`, satisfying
`⟪g i, dualRayVec g hg k⟫_ℝ = if i = k then 1 else 0`. -/
noncomputable def dualRayVec {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) (k : Fin p) : EuclideanSpace ℝ (Fin p) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm
    ((linIndepBasis g hg).coord k).toContinuousLinearMap

/-- Biorthogonality of `dualRayVec g hg k`:
`⟪g i, dualRayVec g hg k⟫_ℝ = if i = k then 1 else 0`. -/
theorem inner_dualRayVec {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) (i k : Fin p) :
    ⟪g i, dualRayVec g hg k⟫_ℝ = if i = k then 1 else 0 := by
  rw [real_inner_comm]
  change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm
    ((linIndepBasis g hg).coord k).toContinuousLinearMap, g i⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap',
    show g i = linIndepBasis g hg i by rw [coe_linIndepBasis], (linIndepBasis g hg).coord_apply,
    (linIndepBasis g hg).repr_self, Finsupp.single_apply, eq_comm]

/-- Every `dualRayVec g hg k` is nonzero. -/
theorem dualRayVec_ne_zero {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) (k : Fin p) : dualRayVec g hg k ≠ 0 := fun h0 ↦ by
  have h := inner_dualRayVec g hg k k; simp [h0] at h

/-- Every `dualRayVec g hg k` belongs to `polyhedralPolarCone g`. -/
theorem dualRayVec_mem_polyhedralPolarCone {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) (k : Fin p) : dualRayVec g hg k ∈ polyhedralPolarCone g := by
  intro i; rw [inner_dualRayVec]; split_ifs <;> norm_num

/-- Uniqueness of `dualRayVec g hg k` from its biorthogonal inner products with `g`. -/
theorem eq_dualRayVec_of_inner {p : ℕ} {g : Fin p → EuclideanSpace ℝ (Fin p)}
    (hg : LinearIndependent ℝ g) {k : Fin p} {v : EuclideanSpace ℝ (Fin p)}
    (hv : ∀ i, ⟪g i, v⟫_ℝ = if i = k then 1 else 0) : v = dualRayVec g hg k := by
  refine InnerProductSpace.ext_inner_left_basis (linIndepBasis g hg) fun i ↦ ?_
  rw [coe_linIndepBasis, hv i, inner_dualRayVec]

/-- Dual-basis expansion of `x` in terms of `dualRayVec g hg k`. -/
theorem eq_sum_inner_smul_dualRayVec {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) (x : EuclideanSpace ℝ (Fin p)) :
    x = ∑ k, ⟪g k, x⟫_ℝ • dualRayVec g hg k := by
  refine InnerProductSpace.ext_inner_left_basis (linIndepBasis g hg) fun i ↦ ?_
  rw [coe_linIndepBasis, inner_sum]; simp_rw [real_inner_smul_right, inner_dualRayVec]; simp

/-- Primal-basis expansion of `x` with coefficients `⟪dualRayVec g hg k, x⟫_ℝ`. -/
theorem eq_sum_dualRayVec_inner_smul {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) (x : EuclideanSpace ℝ (Fin p)) :
    x = ∑ k, ⟪dualRayVec g hg k, x⟫_ℝ • g k := by
  let b := linIndepBasis g hg
  calc x = ∑ k, b.repr x k • b k := (b.sum_repr x).symm
    _ = ∑ k, ⟪dualRayVec g hg k, x⟫_ℝ • g k := Finset.sum_congr rfl fun k _ ↦ by
        have hcoef : ⟪dualRayVec g hg k, x⟫_ℝ = b.repr x k := by
          change ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin p))).symm
            (b.coord k).toContinuousLinearMap, x⟫_ℝ = b.repr x k
          rw [InnerProductSpace.toDual_symm_apply, LinearMap.coe_toContinuousLinearMap',
            b.coord_apply]
        rw [hcoef, coe_linIndepBasis]

/-- Bipolarity for simplicial cones: `dualCone (polyhedralPolarCone g) = simplicialCone g`. -/
theorem dualCone_polyhedralPolarCone {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) : dualCone (polyhedralPolarCone g) = simplicialCone g := by
  ext x; rw [mem_dualCone_iff, mem_simplicialCone_iff]
  refine ⟨fun hx ↦ ⟨fun k ↦ ⟪dualRayVec g hg k, x⟫_ℝ,
    fun k ↦ hx _ (dualRayVec_mem_polyhedralPolarCone g hg k),
    eq_sum_dualRayVec_inner_smul g hg x⟩, fun ⟨α, hα, hx⟩ c hc ↦ ?_⟩
  rw [hx, inner_sum]; exact Finset.sum_nonneg fun i _ ↦ by
    rw [real_inner_smul_right, real_inner_comm]; exact mul_nonneg (hα i) (hc i)

/-- A simplicial cone generated by a linearly independent basis is closed. -/
theorem isClosed_simplicialCone {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) : IsClosed (simplicialCone g) :=
  dualCone_polyhedralPolarCone g hg ▸ isClosed_dualCone _

/-- For `1 ≤ p` and linearly independent `g`, `simplicialCone g ≠ Set.univ`. -/
theorem simplicialCone_ne_univ {p : ℕ} (hp : 1 ≤ p) (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) : simplicialCone g ≠ Set.univ := fun huniv ↦ by
  let i₀ : Fin p := ⟨0, by omega⟩
  have hmem : -g i₀ ∈ simplicialCone g := huniv ▸ trivial
  rw [← dualCone_polyhedralPolarCone g hg, mem_dualCone_iff] at hmem
  have hnn := hmem (dualRayVec g hg i₀) (dualRayVec_mem_polyhedralPolarCone g hg i₀)
  rw [inner_neg_right, real_inner_comm, inner_dualRayVec] at hnn; simp at hnn; linarith

end BiorthogonalDual

/-! ### 3. Cone Inradius and Circumradius--Inradius Duality -/

section ConeInradius

variable {E : Type*} [NormedAddCommGroup E]

/-- The spherical inradius of `K : Set E`: supremum of `r ≥ 0` such that some unit vector
`x ∈ K` satisfies `Metric.closedBall x r ⊆ K`. -/
noncomputable def coneInradius (K : Set E) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ x : Metric.sphere (0 : E) 1,
    (x : E) ∈ K ∧ Metric.closedBall (x : E) r ⊆ K}

/-- Definitional unfolding of `Optimization.coneInradius`. -/
theorem coneInradius_def (K : Set E) : coneInradius K = sSup {r : ℝ | 0 ≤ r ∧
    ∃ x : Metric.sphere (0 : E) 1, (x : E) ∈ K ∧ Metric.closedBall (x : E) r ⊆ K} := (rfl)

/-- `coneInradius K` is always nonnegative. -/
theorem coneInradius_nonneg (K : Set E) : 0 ≤ coneInradius K :=
  Real.sSup_nonneg fun _ hr ↦ hr.1

/-- Lower bound on `coneInradius K` from an explicit closed ball contained in `K`. -/
theorem le_coneInradius_of_closedBall_subset {K : Set E}
    (hbdd : BddAbove {r : ℝ | 0 ≤ r ∧ ∃ x : Metric.sphere (0 : E) 1,
      (x : E) ∈ K ∧ Metric.closedBall (x : E) r ⊆ K})
    {x : Metric.sphere (0 : E) 1} {r : ℝ} (hr : 0 ≤ r) (hx : (x : E) ∈ K)
    (hball : Metric.closedBall (x : E) r ⊆ K) : r ≤ coneInradius K :=
  coneInradius_def K ▸ le_csSup hbdd ⟨hr, x, hx, hball⟩

section Scaled

variable [NormedSpace ℝ E]

private lemma closedBall_radius_le_one_of_cone_ne_univ {K : Set E}
    (hsmul : ∀ ⦃a : ℝ⦄, 0 < a → ∀ ⦃z : E⦄, z ∈ K → a • z ∈ K) (hK : K ≠ Set.univ)
    {r : ℝ} (hr : 0 ≤ r ∧ ∃ x : Metric.sphere (0 : E) 1,
      (x : E) ∈ K ∧ Metric.closedBall (x : E) r ⊆ K) : r ≤ 1 := by
  rcases hr with ⟨_, x, _, hball⟩; by_contra hr1; push Not at hr1; apply hK; ext y
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  let t : ℝ := (r - 1) / (‖y‖ + 1); have ht : 0 < t := div_pos (sub_pos.2 hr1) (by positivity)
  have hnorm_ty : ‖t • y‖ ≤ r - 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [sub_nonneg.2 hr1.le, norm_nonneg y]
  have hdist : dist (t • y) (x : E) ≤ r := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hnorm_ty, norm_eq_of_mem_sphere x])
  rw [← (by rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] : t⁻¹ • (t • y) = y)]
  exact hsmul (inv_pos.2 ht) (hball (Metric.mem_closedBall.2 hdist))

/-- For any cone `K ≠ Set.univ` closed under positive scaling, the defining radius set of
`coneInradius K` is bounded above by `1`. -/
theorem coneInradius_bddAbove_of_cone_ne_univ {K : Set E}
    (hsmul : ∀ ⦃a : ℝ⦄, 0 < a → ∀ ⦃z : E⦄, z ∈ K → a • z ∈ K) (hK : K ≠ Set.univ) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∃ x : Metric.sphere (0 : E) 1,
      (x : E) ∈ K ∧ Metric.closedBall (x : E) r ⊆ K} :=
  ⟨1, fun _ hr ↦ closedBall_radius_le_one_of_cone_ne_univ hsmul hK hr⟩

/-- If `K ≠ Set.univ` is closed under positive scaling, then `coneInradius K ≤ 1`. -/
theorem coneInradius_le_one_of_cone_ne_univ {K : Set E}
    (hsmul : ∀ ⦃a : ℝ⦄, 0 < a → ∀ ⦃z : E⦄, z ∈ K → a • z ∈ K) (hK : K ≠ Set.univ) :
    coneInradius K ≤ 1 :=
  coneInradius_def K ▸
    Real.sSup_le (fun _ hr ↦ closedBall_radius_le_one_of_cone_ne_univ hsmul hK hr) zero_le_one

/-- Lower bound on `coneInradius K` for a cone `K ≠ Set.univ` containing a closed ball. -/
theorem le_coneInradius_of_cone_closedBall_subset {K : Set E}
    (hsmul : ∀ ⦃a : ℝ⦄, 0 < a → ∀ ⦃z : E⦄, z ∈ K → a • z ∈ K) (hK : K ≠ Set.univ)
    {x : Metric.sphere (0 : E) 1} {r : ℝ} (hr : 0 ≤ r)
    (hball : Metric.closedBall (x : E) r ⊆ K) : r ≤ coneInradius K :=
  le_coneInradius_of_closedBall_subset (coneInradius_bddAbove_of_cone_ne_univ hsmul hK) hr
    (hball (Metric.mem_closedBall_self hr)) hball

end Scaled

end ConeInradius

section DualConeCircumradius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `closedBall x₀ r ⊆ dualCone K` (`r > 0`), then `r ≤ ⟪‖c‖⁻¹ • c, x₀⟫_ℝ` for all
`c ∈ K \ {0}`. -/
theorem le_inner_of_closedBall_subset_dualCone {K : Set E} {x₀ : Metric.sphere (0 : E) 1}
    {r : ℝ} (hr : 0 < r) (hball : Metric.closedBall (x₀ : E) r ⊆ dualCone K) :
    ∀ c ∈ K \ {(0 : E)}, r ≤ ⟪‖c‖⁻¹ • c, (x₀ : E)⟫_ℝ := by
  intro c hc; have hcHat_norm : ‖‖c‖⁻¹ • c‖ = 1 := norm_inv_smul_eq_one hc.2
  have hy_mem : (x₀ : E) - r • (‖c‖⁻¹ • c) ∈ Metric.closedBall (x₀ : E) r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr.le, hcHat_norm, mul_one]
  have hinner : 0 ≤ ⟪‖c‖⁻¹ • c, (x₀ : E) - r • (‖c‖⁻¹ • c)⟫_ℝ := by
    rw [real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.2 (norm_nonneg c)) (hball hy_mem c hc.1)
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hcHat_norm, one_pow,
    mul_one] at hinner; linarith

/-- If `closedBall x₀ r ⊆ dualCone K` (`r > 0`) and `(K \ {0}).Nonempty`, then
`sphericalCircumradius K ≤ Real.arccos r`. -/
theorem sphericalCircumradius_le_arccos_of_closedBall_subset_dualCone {K : Set E}
    (hK0 : (K \ {(0 : E)}).Nonempty) {x₀ : Metric.sphere (0 : E) 1} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (x₀ : E) r ⊆ dualCone K) :
    InnerProductGeometry.sphericalCircumradius K ≤ Real.arccos r := by
  refine InnerProductGeometry.sphericalCircumradius_le_of_mem_sphere
    (hK0.mono Set.sdiff_subset) x₀ fun c hc ↦ ?_
  by_cases hc0 : c = 0
  · subst hc0; simp [Real.arccos_nonneg]
  · rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner hc0 (norm_eq_of_mem_sphere x₀)]
    exact Real.arccos_le_arccos (le_inner_of_closedBall_subset_dualCone hr hball c ⟨hc, hc0⟩)

/-- If `closedBall x₀ r ⊆ dualCone K` (`r > 0`) and `(K \ {0}).Nonempty`, then
`sphericalCircumradius K < π / 2`. -/
theorem sphericalCircumradius_lt_pi_div_two_of_closedBall_subset_dualCone {K : Set E}
    (hK0 : (K \ {(0 : E)}).Nonempty) {x₀ : Metric.sphere (0 : E) 1} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (x₀ : E) r ⊆ dualCone K) :
    InnerProductGeometry.sphericalCircumradius K < Real.pi / 2 :=
  (sphericalCircumradius_le_arccos_of_closedBall_subset_dualCone hK0 hr hball).trans_lt
    (Real.arccos_lt_pi_div_two.2 hr)

/-- If `closedBall x₀ r ⊆ dualCone K` (`r > 0`) and `(K \ {0}).Nonempty`, then
`r ≤ Real.cos (sphericalCircumradius K)`. -/
theorem le_cos_sphericalCircumradius_of_closedBall_subset_dualCone {K : Set E}
    (hK0 : (K \ {(0 : E)}).Nonempty) {x₀ : Metric.sphere (0 : E) 1} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (x₀ : E) r ⊆ dualCone K) :
    r ≤ Real.cos (InnerProductGeometry.sphericalCircumradius K) := by
  have ⟨c₀, hc₀⟩ := hK0
  have hr_le_one : r ≤ 1 := (le_inner_of_closedBall_subset_dualCone hr hball c₀ hc₀).trans
    (inner_inv_smul_mem_Icc hc₀.2 x₀).2
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (InnerProductGeometry.sphericalCircumradius_nonneg K) (Real.arccos_le_pi r)
    (sphericalCircumradius_le_arccos_of_closedBall_subset_dualCone hK0 hr hball)
  rwa [Real.cos_arccos (by linarith) hr_le_one] at hcos

/-- If `closedBall x₀ r ⊆ dualCone K` (`r > 0`) and `(K \ {0}).Nonempty`, then
`sin (sphericalCircumradius K) ^ 2 + r ^ 2 ≤ 1`. -/
theorem sin_sq_sphericalCircumradius_add_sq_le_one_of_closedBall_subset_dualCone {K : Set E}
    (hK0 : (K \ {(0 : E)}).Nonempty) {x₀ : Metric.sphere (0 : E) 1} {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (x₀ : E) r ⊆ dualCone K) :
    Real.sin (InnerProductGeometry.sphericalCircumradius K) ^ 2 + r ^ 2 ≤ 1 := by
  have hsq := pow_le_pow_left₀ hr.le
    (le_cos_sphericalCircumradius_of_closedBall_subset_dualCone hK0 hr hball) 2
  linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.sphericalCircumradius K)]

end DualConeCircumradius

section SimplicialCircumradiusDuality

private lemma sum_generators_ne_zero {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) : ∑ i, g i ≠ 0 :=
  fun h0 ↦ one_ne_zero ((Fintype.linearIndependent_iff.1 hg) (fun _ ↦ (1 : ℝ))
    (by simpa using h0) ⟨0, by omega⟩)

/-- For `1 ≤ p` and linearly independent `g`, `(polyhedralPolarCone g \ {0}).Nonempty`. -/
theorem polyhedralPolarCone_sdiff_zero_nonempty {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    (polyhedralPolarCone g \ {(0 : EuclideanSpace ℝ (Fin p))}).Nonempty :=
  ⟨dualRayVec g hg ⟨0, by omega⟩, dualRayVec_mem_polyhedralPolarCone g hg _,
    dualRayVec_ne_zero g hg _⟩

/-- For `1 ≤ p` and linearly independent `g`,
`sphericalCircumradius (polyhedralPolarCone g) < π / 2`. -/
theorem sphericalCircumradius_polyhedralPolarCone_lt_pi_div_two {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    InnerProductGeometry.sphericalCircumradius (polyhedralPolarCone g) < Real.pi / 2 := by
  let S : EuclideanSpace ℝ (Fin p) := ∑ i, g i
  have hS_ne : S ≠ 0 := sum_generators_ne_zero hp g hg
  have hS_pos : 0 < ‖S‖ := norm_pos_iff.2 hS_ne
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
    ⟨‖S‖⁻¹ • S, mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one hS_ne)⟩
  let M : ℝ := ∑ i, ‖dualRayVec g hg i‖
  have hM_pos : 0 < M := lt_of_lt_of_le (norm_pos_iff.2 (dualRayVec_ne_zero g hg ⟨0, by omega⟩))
    (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _))
  refine InnerProductGeometry.sphericalCircumradius_lt_pi_div_two_of_exists_pos_inner
    ((polyhedralPolarCone_sdiff_zero_nonempty hp g hg).mono Set.sdiff_subset) (u := u)
    (inv_pos.2 (mul_pos hM_pos hS_pos)) fun c hc ↦ ?_
  have hc_cone := (mem_polyhedralPolarCone_iff g).1 hc.1
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc.2
  have hnorm_c_le : ‖c‖ ≤ ⟪c, S⟫_ℝ * M := calc
    ‖c‖ = ‖∑ i, ⟪g i, c⟫_ℝ • dualRayVec g hg i‖ :=
        congrArg norm (eq_sum_inner_smul_dualRayVec g hg c)
    _ ≤ ∑ i, ‖⟪g i, c⟫_ℝ • dualRayVec g hg i‖ := norm_sum_le _ _
    _ = ∑ i, ⟪g i, c⟫_ℝ * ‖dualRayVec g hg i‖ := Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hc_cone i)]
    _ ≤ ∑ i, (∑ j, ⟪g j, c⟫_ℝ) * ‖dualRayVec g hg i‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ hc_cone j) (Finset.mem_univ i)) (norm_nonneg _)
    _ = ⟪c, S⟫_ℝ * M := by rw [← Finset.mul_sum, ← sum_inner, real_inner_comm]
  change (M * ‖S‖)⁻¹ ≤ ⟪‖c‖⁻¹ • c, ‖S‖⁻¹ • S⟫_ℝ
  rw [real_inner_smul_left, real_inner_smul_right]
  have hmul : 1 ≤ (‖c‖⁻¹ * (‖S‖⁻¹ * ⟪c, S⟫_ℝ)) * (M * ‖S‖) :=
    (inv_mul_cancel₀ hc_pos.ne').symm.trans_le ((mul_le_mul_of_nonneg_left hnorm_c_le
      (inv_nonneg.2 hc_pos.le)).trans_eq (by field_simp [hS_pos.ne']))
  exact one_div (M * ‖S‖) ▸ (div_le_iff₀ (mul_pos hM_pos hS_pos)).2 hmul

/-- Exact equality `coneInradius (simplicialCone g) = cos (sphericalCircumradius
(polyhedralPolarCone g))` for `1 ≤ p` and linearly independent `g`. -/
theorem coneInradius_simplicialCone_eq_cos_sphericalCircumradius {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    coneInradius (simplicialCone g) =
      Real.cos (InnerProductGeometry.sphericalCircumradius (polyhedralPolarCone g)) := by
  let K := polyhedralPolarCone g; let α := InnerProductGeometry.sphericalCircumradius K
  have hK0 := polyhedralPolarCone_sdiff_zero_nonempty hp g hg
  have hα_lt := sphericalCircumradius_polyhedralPolarCone_lt_pi_div_two hp g hg
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, InnerProductGeometry.sphericalCircumradius_nonneg K], hα_lt⟩
  have hsmul : ∀ ⦃a : ℝ⦄, 0 < a → ∀ ⦃z : EuclideanSpace ℝ (Fin p)⦄,
      z ∈ simplicialCone g → a • z ∈ simplicialCone g :=
    fun _ ha _ hz ↦ smul_mem_simplicialCone ha.le hz
  refine le_antisymm ?_ ?_
  · rw [coneInradius_def]; refine Real.sSup_le ?_ hcos_pos.le
    rintro r ⟨hr, _, _, hball⟩
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact hcos_pos.le
    · exact le_cos_sphericalCircumradius_of_closedBall_subset_dualCone hK0 hr_pos
        ((dualCone_polyhedralPolarCone g hg).symm ▸ hball)
  · have : Nontrivial (EuclideanSpace ℝ (Fin p)) :=
      ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, 0, fun h ↦ by
        have := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp) h) ⟨0, by omega⟩
        simp at this⟩⟩
    obtain ⟨u, hu⟩ :=
      InnerProductGeometry.exists_isSphericalCircumcenter (hK0.mono Set.sdiff_subset)
    have hinner_ge : ∀ c ∈ K \ {(0 : EuclideanSpace ℝ (Fin p))},
        Real.cos α ≤ ⟪‖c‖⁻¹ • c, (u : EuclideanSpace ℝ (Fin p))⟫_ℝ := fun c hc ↦ by
      have hle : Real.arccos ⟪‖c‖⁻¹ • c, (u : EuclideanSpace ℝ (Fin p))⟫_ℝ ≤ α := by
        rw [← InnerProductGeometry.sphericalRayAngle_eq_arccos_inner hc.2
          (norm_eq_of_mem_sphere u)]
        exact (InnerProductGeometry.le_sphericalCapRadius_of_mem hc.1 u).trans_eq
          (InnerProductGeometry.isSphericalCircumcenter_iff.1 hu)
      have hcIcc := inner_inv_smul_mem_Icc hc.2 u
      exact (Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
        (hα_lt.le.trans (by linarith [Real.pi_pos])) hle).trans_eq
          (Real.cos_arccos hcIcc.1 hcIcc.2)
    have hball : Metric.closedBall (u : EuclideanSpace ℝ (Fin p)) (Real.cos α) ⊆
        simplicialCone g := by
      rw [← dualCone_polyhedralPolarCone g hg]; intro y hy c hc
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      by_cases hc0 : c = 0
      · subst hc0; simp
      · have hnc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc0
        have habs := abs_real_inner_le_norm (‖c‖⁻¹ • c) (y - (u : EuclideanSpace ℝ (Fin p)))
        rw [norm_inv_smul_eq_one hc0, one_mul, abs_le] at habs
        have h3 : 0 ≤ ⟪‖c‖⁻¹ • c, y⟫_ℝ := by
          have hadd := add_le_add (hinner_ge c ⟨hc, hc0⟩) (by linarith [habs.1] :
            -Real.cos α ≤ ⟪‖c‖⁻¹ • c, y - (u : EuclideanSpace ℝ (Fin p))⟫_ℝ)
          rwa [← inner_add_right, add_sub_cancel, add_neg_cancel] at hadd
        have h4 : 0 ≤ ‖c‖ * ⟪‖c‖⁻¹ • c, y⟫_ℝ := mul_nonneg hnc_pos.le h3
        rwa [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hnc_pos.ne', one_mul] at h4
    exact le_coneInradius_of_cone_closedBall_subset hsmul (simplicialCone_ne_univ hp g hg)
      hcos_pos.le hball

/-- Exact Pythagorean circumradius--inradius duality:
`sin (sphericalCircumradius (polyhedralPolarCone g)) ^ 2 +`
`coneInradius (simplicialCone g) ^ 2 = 1`. -/
theorem sin_sq_sphericalCircumradius_add_sq_coneInradius_dualCone {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    Real.sin (InnerProductGeometry.sphericalCircumradius (polyhedralPolarCone g)) ^ 2 +
      coneInradius (simplicialCone g) ^ 2 = 1 :=
  coneInradius_simplicialCone_eq_cos_sphericalCircumradius hp g hg ▸ Real.sin_sq_add_cos_sq _

end SimplicialCircumradiusDuality

/-! ### 4. Simplicial Cone Inradius and Sequential Residual Bounds -/

section SpectralAndSequentialBounds

private lemma inner_sum_generators_sq_le {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    let hG : (Matrix.gram ℝ g).IsHermitian :=
      (Matrix.posDef_gram_iff_linearIndependent.mpr hg).isHermitian
    ‖∑ i, g i‖ ^ 2 ≤ (p : ℝ) * hG.eigenvaluesInc
      ⟨p - 1, by simpa using Nat.sub_lt (by omega) Nat.one_pos⟩ := by
  dsimp only; have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  let ones : Fin p → ℝ := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, by omega⟩)
  let hG := (Matrix.posDef_gram_iff_linearIndependent.mpr hg).isHermitian
  have hgram : ‖∑ i, g i‖ ^ 2 = ones ⬝ᵥ (Matrix.gram ℝ g) *ᵥ ones := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [ones] using (Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) g ones ones).symm
  have hray := (Matrix.rayleighQuotient_le_iff hones_ne).1
    (hG.rayleighQuotient_le_eigenvaluesInc_last hones_ne)
  calc ‖∑ i, g i‖ ^ 2 = ones ⬝ᵥ (Matrix.gram ℝ g) *ᵥ ones := hgram
    _ ≤ hG.eigenvaluesInc ⟨Fintype.card (Fin p) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ *
          (ones ⬝ᵥ ones) := hray
    _ = (p : ℝ) * hG.eigenvaluesInc
          ⟨p - 1, by simpa using Nat.sub_lt (by omega) Nat.one_pos⟩ := by
        rw [show ones ⬝ᵥ ones = (p : ℝ) by simp [ones, dotProduct], mul_comm]
        congr 2; exact Fin.ext (by simp)

/-- Explicit closed ball inside `simplicialCone g` around `‖∑ i, g i‖⁻¹ • ∑ i, g i` with radius
`(√p)⁻¹ * √(λ_min(G) / λ_max(G))`. -/
theorem closedBall_subset_simplicialCone {p : ℕ} (hp : 2 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    let hG : (Matrix.gram ℝ g).IsHermitian :=
      (Matrix.posDef_gram_iff_linearIndependent.mpr hg).isHermitian
    let r₀ : ℝ := (Real.sqrt p)⁻¹ * Real.sqrt
      (hG.eigenvaluesInc ⟨0, by simpa using Nat.pos_of_ne_zero (by omega)⟩ /
        hG.eigenvaluesInc ⟨p - 1, by simpa using Nat.sub_lt (by omega) Nat.one_pos⟩)
    Metric.closedBall (‖∑ i, g i‖⁻¹ • ∑ i, g i) r₀ ⊆ simplicialCone g := by
  dsimp only; have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  let hG := (Matrix.posDef_gram_iff_linearIndependent.mpr hg).isHermitian
  let lmin : ℝ := hG.eigenvaluesInc ⟨0, by simpa using Nat.pos_of_ne_zero (by omega)⟩
  let lmax : ℝ := hG.eigenvaluesInc ⟨p - 1, by simpa using Nat.sub_lt (by omega) Nat.one_pos⟩
  let r₀ : ℝ := (Real.sqrt p)⁻¹ * Real.sqrt (lmin / lmax)
  have hlmin_pos : 0 < lmin := Matrix.gram_eigenvaluesInc_pos g hg _
  have hlmax_pos : 0 < lmax := Matrix.gram_eigenvaluesInc_pos g hg _
  let S : EuclideanSpace ℝ (Fin p) := ∑ i, g i
  have hS_pos : 0 < ‖S‖ := norm_pos_iff.2 (sum_generators_ne_zero (by omega) g hg)
  have hS_sq : ‖S‖ ^ 2 ≤ (p : ℝ) * lmax := inner_sum_generators_sq_le (by omega) g hg
  have hr₀_sq : r₀ ^ 2 = ((p : ℝ) * lmax)⁻¹ * lmin := by
    dsimp only [r₀]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (div_nonneg hlmin_pos.le hlmax_pos.le)]; field_simp
  intro z hz; rw [Metric.mem_closedBall, dist_eq_norm] at hz
  let b := linIndepBasis g hg; let u : EuclideanSpace ℝ (Fin p) := z - ‖S‖⁻¹ • S
  let y : Fin p → ℝ := fun i ↦ b.repr u i
  have hu_exp : u = ∑ i, y i • g i :=
    (b.sum_repr u).symm.trans (Finset.sum_congr rfl fun i _ ↦ by rw [coe_linIndepBasis])
  have hz_exp : z = ∑ i, (‖S‖⁻¹ + y i) • g i := by
    rw [show z = ‖S‖⁻¹ • S + u by simp [u], Finset.smul_sum, hu_exp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (add_smul _ _ _).symm
  refine ⟨fun i ↦ ‖S‖⁻¹ + y i, fun i ↦ ?_, hz_exp⟩
  by_cases hy0 : y = 0
  · rw [hy0]; simp [inv_nonneg.2 hS_pos.le]
  · have hu_sq : ‖u‖ ^ 2 = y ⬝ᵥ (Matrix.gram ℝ g) *ᵥ y := by
      rw [← real_inner_self_eq_norm_sq, hu_exp]
      simpa using (Matrix.star_dotProduct_gram_mulVec (𝕜 := ℝ) g y y).symm
    have hdot_le : lmin * (y ⬝ᵥ y) ≤ r₀ ^ 2 := calc
      lmin * (y ⬝ᵥ y) = hG.eigenvaluesInc ⟨0, Fintype.card_pos⟩ * (y ⬝ᵥ y) := by
          rw [congrArg hG.eigenvaluesInc (Fin.ext rfl)]
      _ ≤ y ⬝ᵥ (Matrix.gram ℝ g) *ᵥ y :=
          (Matrix.le_rayleighQuotient_iff hy0).1 (hG.eigenvaluesInc_zero_le_rayleighQuotient hy0)
      _ = ‖u‖ ^ 2 := hu_sq.symm
      _ ≤ r₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have hsq_bound : y i ^ 2 ≤ (‖S‖⁻¹) ^ 2 := calc
      y i ^ 2 ≤ y ⬝ᵥ y := by
          rw [dotProduct, sq]
          exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (y j)) (Finset.mem_univ i)
      _ ≤ r₀ ^ 2 / lmin := (le_div_iff₀' hlmin_pos).2 hdot_le
      _ = ((p : ℝ) * lmax)⁻¹ := by rw [hr₀_sq, mul_div_cancel_right₀ _ hlmin_pos.ne']
      _ ≤ (‖S‖ ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hS_pos) hS_sq
      _ = (‖S‖⁻¹) ^ 2 := (inv_pow ‖S‖ 2).symm
    linarith [(abs_le_of_sq_le_sq' hsq_bound (inv_nonneg.2 hS_pos.le)).1]

/-- Spectral lower bound on the simplicial cone inradius for `2 ≤ p`. -/
theorem simplicialCone_inradius_ge {p : ℕ} (hp : 2 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    let hG : (Matrix.gram ℝ g).IsHermitian :=
      (Matrix.posDef_gram_iff_linearIndependent.mpr hg).isHermitian
    (Real.sqrt p)⁻¹ * Real.sqrt
        (hG.eigenvaluesInc ⟨0, by simpa using Nat.pos_of_ne_zero (by omega)⟩ /
          hG.eigenvaluesInc ⟨p - 1, by simpa using Nat.sub_lt (by omega) Nat.one_pos⟩) ≤
      coneInradius (simplicialCone g) := by
  dsimp only
  let x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
    ⟨‖∑ i, g i‖⁻¹ • ∑ i, g i, mem_sphere_zero_iff_norm.2
      (norm_inv_smul_eq_one (sum_generators_ne_zero (by omega) g hg))⟩
  have hball := closedBall_subset_simplicialCone hp g hg; dsimp only at hball
  exact le_coneInradius_of_cone_closedBall_subset
    (fun _ ha _ hz ↦ smul_mem_simplicialCone ha.le hz)
    (simplicialCone_ne_univ (by omega) g hg) (x := x₀) (by positivity) hball

/-- Leave-one-out residual lower bound on the simplicial cone inradius for unit generators
(`2 ≤ p`): `φ / (p √p) ≤ coneInradius (simplicialCone g)`. -/
theorem simplicialCone_inradius_ge_phi_div {p : ℕ} (hp : 2 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hunit : ∀ i, ‖g i‖ = 1)
    (hg : LinearIndependent ℝ g) :
    let φ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i ↦ ‖Matrix.orthoProjResidual g (Finset.univ.erase i) (g i)‖)
    φ / ((p : ℝ) * Real.sqrt p) ≤ coneInradius (simplicialCone g) := by
  dsimp only; have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  let hG := (Matrix.posDef_gram_iff_linearIndependent.mpr hg).isHermitian
  let φ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun i ↦ ‖Matrix.orthoProjResidual g (Finset.univ.erase i) (g i)‖)
  have hcond := Matrix.gram_condition_le_sq_div hp g hunit hg; dsimp only at hcond
  have hratio_ge : (φ / (p : ℝ)) ^ 2 ≤
      hG.eigenvaluesInc ⟨0, by simpa using Nat.pos_of_ne_zero (by omega)⟩ /
        hG.eigenvaluesInc ⟨p - 1, by simpa using Nat.sub_lt (by omega) Nat.one_pos⟩ := by
    have hinv := inv_anti₀ (div_pos (Matrix.gram_eigenvaluesInc_pos g hg _)
      (Matrix.gram_eigenvaluesInc_pos g hg _)) hcond
    rwa [inv_div, ← inv_pow, inv_div] at hinv
  have hmul := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hratio_ge)
    (inv_nonneg.2 (Real.sqrt_nonneg p))
  rw [show (Real.sqrt p)⁻¹ * (φ / (p : ℝ)) = φ / ((p : ℝ) * Real.sqrt p) by ring] at hmul
  exact hmul.trans (simplicialCone_inradius_ge hp g hg)

/-- Sequential positive orthogonal-residual lower bounds imply linear independence. -/
theorem linearIndependent_of_sequential_orthoProjResidual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} (g : Fin p → E) (hunit : ∀ i, ‖g i‖ = 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hseq : ∀ i : Fin p, 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual g (Finset.univ.filter (· < i)) (g i)‖ ^ 2) :
    LinearIndependent ℝ g := by
  rw [Fintype.linearIndependent_iff]; intro c hc i; by_contra hci
  have hpow : 0 < ‖Matrix.orthoProjResidual g (Finset.univ.erase i) (g i)‖ :=
    lt_of_lt_of_le (pow_pos hη0 (p - 1))
      (Matrix.orthoProjResidual_ge_pow_of_sequential g hunit hη0.le hη1 hseq i)
  have hmem : g i ∈ Submodule.span ℝ (g '' (Finset.univ.erase i : Set (Fin p))) := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ c j • g j) (Finset.mem_univ i)
    rw [hc] at hsplit
    have hgi : g i = ∑ j ∈ Finset.univ.erase i, (-(c i)⁻¹ * c j) • g j := by
      calc g i = (c i)⁻¹ • (-∑ j ∈ Finset.univ.erase i, c j • g j) := by
            rw [← eq_neg_of_add_eq_zero_left hsplit, smul_smul, inv_mul_cancel₀ hci, one_smul]
        _ = ∑ j ∈ Finset.univ.erase i, (-(c i)⁻¹ * c j) • g j := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_smul, neg_mul, neg_smul]
    exact hgi ▸ Submodule.sum_mem _ fun j hj ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_coe.2 hj, rfl⟩)
  have hzero := Matrix.orthoProjResidual_eq_zero_of_mem g (Finset.univ.erase i) hmem
  rw [hzero, norm_zero] at hpow; exact lt_irrefl 0 hpow

/-- Under sequential orthogonal-residual lower bounds `η > 0`, `η^(p-1) / (p √p) ≤
cos (sphericalCircumradius (polyhedralPolarCone g))`. -/
theorem le_cos_sphericalCircumradius_polyhedralPolarCone_of_sequential {p : ℕ} (hp : 2 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hunit : ∀ i, ‖g i‖ = 1) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hseq : ∀ i : Fin p, 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual g (Finset.univ.filter (· < i)) (g i)‖ ^ 2) :
    η ^ (p - 1) / ((p : ℝ) * Real.sqrt p) ≤
      Real.cos (InnerProductGeometry.sphericalCircumradius (polyhedralPolarCone g)) := by
  have hli := linearIndependent_of_sequential_orthoProjResidual g hunit hη0 hη1 hseq
  have hle_phi : η ^ (p - 1) ≤ Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i ↦ ‖Matrix.orthoProjResidual g (Finset.univ.erase i) (g i)‖) :=
    Finset.le_inf' _ _ fun i _ ↦
      Matrix.orthoProjResidual_ge_pow_of_sequential g hunit hη0.le hη1 hseq i
  exact (div_le_div_of_nonneg_right hle_phi (by positivity)).trans
    ((simplicialCone_inradius_ge_phi_div hp g hunit hli).trans_eq
      (coneInradius_simplicialCone_eq_cos_sphericalCircumradius (by omega) g hli))

/-- Under sequential orthogonal-residual lower bounds `η > 0`,
`sphericalCircumradius (polyhedralPolarCone g) ≤ arccos (η^(p-1) / (p √p))`. -/
theorem polyhedralPolarCone_circumradius_le_of_sequential {p : ℕ} (hp : 2 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hunit : ∀ i, ‖g i‖ = 1) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1)
    (hseq : ∀ i : Fin p, 0 < i.1 →
      η ^ 2 ≤ ‖Matrix.orthoProjResidual g (Finset.univ.filter (· < i)) (g i)‖ ^ 2) :
    InnerProductGeometry.sphericalCircumradius (polyhedralPolarCone g) ≤
      Real.arccos (η ^ (p - 1) / ((p : ℝ) * Real.sqrt p)) := by
  have harc := Real.arccos_le_arccos
    (le_cos_sphericalCircumradius_polyhedralPolarCone_of_sequential hp g hunit hη0 hη1 hseq)
  rwa [Real.arccos_cos (InnerProductGeometry.sphericalCircumradius_nonneg _)
    (InnerProductGeometry.sphericalCircumradius_le_pi _)] at harc

/-- One-dimensional base case: for a unit vector `g : Fin 1 → EuclideanSpace ℝ (Fin 1)`,
`sphericalCircumradius (polyhedralPolarCone g) = 0`. -/
theorem polyhedralPolarCone_circumradius_fin_one (g : Fin 1 → EuclideanSpace ℝ (Fin 1))
    (hg : ‖g 0‖ = 1) :
    InnerProductGeometry.sphericalCircumradius (polyhedralPolarCone g) = 0 := by
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := ⟨g 0, mem_sphere_zero_iff_norm.2 hg⟩
  have hg_sq : (g 0 0) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hg; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hu_mem : g 0 ∈ polyhedralPolarCone g := fun i ↦ by
    rw [Fin.eq_zero i, real_inner_self_eq_norm_sq, hg, one_pow]; exact zero_le_one
  refine le_antisymm (InnerProductGeometry.sphericalCircumradius_le_of_mem_sphere ⟨g 0, hu_mem⟩ u
    fun c hc ↦ ?_) (InnerProductGeometry.sphericalCircumradius_nonneg _)
  by_cases hc0 : c = 0
  · subst hc0; simp
  · have hc_eq : c = ⟪g 0, c⟫_ℝ • g 0 := by
      ext i; rw [Fin.eq_zero i]
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one,
        RCLike.inner_apply, conj_trivial]
      calc c 0 = (g 0 0) ^ 2 * c 0 := by rw [hg_sq, one_mul]
        _ = c 0 * g 0 0 * g 0 0 := by ring
    have hc_pos : 0 < ⟪g 0, c⟫_ℝ := lt_of_le_of_ne ((mem_polyhedralPolarCone_iff g).1 hc 0)
      fun h0 ↦ hc0 (by rw [hc_eq, ← h0, zero_smul])
    rw [hc_eq, InnerProductGeometry.sphericalRayAngle_smul_left hc_pos]
    exact (InnerProductGeometry.sphericalRayAngle_self (u : EuclideanSpace ℝ (Fin 1))).le

end SpectralAndSequentialBounds

/-! ### 5. The `PolyCenter` Circumcenter Construction -/

section PolyCenter

/-- The normalized generator sum `z = ‖∑ i, g i‖⁻¹ • ∑ i, g i`. -/
noncomputable def polyCenterInteriorDir {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) := ‖∑ i, g i‖⁻¹ • ∑ i, g i

/-- Definitional unfolding of `Optimization.polyCenterInteriorDir`. -/
theorem polyCenterInteriorDir_def {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p)) :
    polyCenterInteriorDir g = ‖∑ i, g i‖⁻¹ • ∑ i, g i := (rfl)

/-- For `1 ≤ p` and linearly independent `g`, `‖polyCenterInteriorDir g‖ = 1`. -/
theorem polyCenterInteriorDir_norm_eq_one {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    ‖polyCenterInteriorDir g‖ = 1 :=
  polyCenterInteriorDir_def g ▸ norm_inv_smul_eq_one (sum_generators_ne_zero hp g hg)

/-- The `k`-th `PolyCenter` system solution `‖∑ i, g i‖ • dualRayVec g hg k`. -/
noncomputable def polyCenterSystemSol {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) (k : Fin p) : EuclideanSpace ℝ (Fin p) :=
  ‖∑ i, g i‖ • dualRayVec g hg k

/-- Definitional unfolding of `Optimization.polyCenterSystemSol`. -/
theorem polyCenterSystemSol_def {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) (k : Fin p) :
    polyCenterSystemSol g hg k = ‖∑ i, g i‖ • dualRayVec g hg k := (rfl)

/-- Normalization equation `⟪polyCenterInteriorDir g, polyCenterSystemSol g hg k⟫_ℝ = 1`. -/
theorem inner_polyCenterInteriorDir_polyCenterSystemSol {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) (k : Fin p) :
    ⟪polyCenterInteriorDir g, polyCenterSystemSol g hg k⟫_ℝ = 1 := by
  have hS_pos : 0 < ‖∑ i, g i‖ := norm_pos_iff.2 (sum_generators_ne_zero hp g hg)
  rw [polyCenterInteriorDir_def, polyCenterSystemSol_def, real_inner_smul_left,
    real_inner_smul_right, sum_inner]
  simp_rw [inner_dualRayVec]; simp [inv_mul_cancel₀ hS_pos.ne']

/-- Orthogonality of `polyCenterSystemSol g hg k` to `g i` for `i ≠ k`. -/
theorem inner_polyCenterSystemSol_of_ne {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) {i k : Fin p} (hik : i ≠ k) :
    ⟪g i, polyCenterSystemSol g hg k⟫_ℝ = 0 := by
  rw [polyCenterSystemSol_def, real_inner_smul_right, inner_dualRayVec]; simp [hik]

/-- Uniqueness of the `PolyCenter` linear system solution. -/
theorem eq_polyCenterSystemSol_of_inner {p : ℕ} (hp : 1 ≤ p)
    {g : Fin p → EuclideanSpace ℝ (Fin p)} (hg : LinearIndependent ℝ g) {k : Fin p}
    {v : EuclideanSpace ℝ (Fin p)} (hz : ⟪polyCenterInteriorDir g, v⟫_ℝ = 1)
    (horth : ∀ i ≠ k, ⟪g i, v⟫_ℝ = 0) : v = polyCenterSystemSol g hg k := by
  have hS_pos : 0 < ‖∑ i, g i‖ := norm_pos_iff.2 (sum_generators_ne_zero hp g hg)
  rw [polyCenterInteriorDir_def, real_inner_smul_left] at hz
  have hsum : ⟪∑ i, g i, v⟫_ℝ = ‖∑ i, g i‖ := ((inv_mul_eq_one₀ hS_pos.ne').1 hz).symm
  rw [sum_inner, Finset.sum_eq_single k (fun i _ hik ↦ horth i hik)
    (fun hk ↦ absurd (Finset.mem_univ k) hk)] at hsum
  refine InnerProductSpace.ext_inner_left_basis (linIndepBasis g hg) fun i ↦ ?_
  rw [coe_linIndepBasis]
  by_cases hik : i = k
  · subst hik; rw [hsum, polyCenterSystemSol_def, real_inner_smul_right, inner_dualRayVec]; simp
  · rw [horth i hik, inner_polyCenterSystemSol_of_ne g hg hik]

/-- The `k`-th normalized extreme ray `‖dualRayVec g hg k‖⁻¹ • dualRayVec g hg k`. -/
noncomputable def polyCenterRay {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) (k : Fin p) : EuclideanSpace ℝ (Fin p) :=
  ‖dualRayVec g hg k‖⁻¹ • dualRayVec g hg k

/-- Definitional unfolding of `Optimization.polyCenterRay`. -/
theorem polyCenterRay_def {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) (k : Fin p) :
    polyCenterRay g hg k = ‖dualRayVec g hg k‖⁻¹ • dualRayVec g hg k := (rfl)

/-- `polyCenterRay g hg k` equals the normalized `polyCenterSystemSol g hg k`. -/
theorem polyCenterRay_eq_normalize_polyCenterSystemSol {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) (k : Fin p) :
    polyCenterRay g hg k = ‖polyCenterSystemSol g hg k‖⁻¹ • polyCenterSystemSol g hg k := by
  have hS_pos : 0 < ‖∑ i, g i‖ := norm_pos_iff.2 (sum_generators_ne_zero hp g hg)
  rw [polyCenterRay_def, polyCenterSystemSol_def, norm_smul, Real.norm_of_nonneg hS_pos.le,
    smul_smul]; congr 1; field_simp [hS_pos.ne']

/-- Every `polyCenterRay g hg k` has unit norm. -/
theorem norm_polyCenterRay {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) (k : Fin p) : ‖polyCenterRay g hg k‖ = 1 :=
  polyCenterRay_def g hg k ▸ norm_inv_smul_eq_one (dualRayVec_ne_zero g hg k)

/-- Every `polyCenterRay g hg k` belongs to `polyhedralPolarCone g`. -/
theorem polyCenterRay_mem_polyhedralPolarCone {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) (k : Fin p) : polyCenterRay g hg k ∈ polyhedralPolarCone g :=
  polyCenterRay_def g hg k ▸ smul_mem_polyhedralPolarCone (inv_nonneg.2 (norm_nonneg _))
    (dualRayVec_mem_polyhedralPolarCone g hg k)

/-- The simplex image `∑ k, γ k • polyCenterRay g hg k` over `γ ∈ probSimplex p`. -/
noncomputable def polyCenterSimplexImage {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) : Set (EuclideanSpace ℝ (Fin p)) :=
  (fun γ : Fin p → ℝ ↦ ∑ k, γ k • polyCenterRay g hg k) '' probSimplex p

/-- Definitional unfolding of `Optimization.polyCenterSimplexImage`. -/
theorem polyCenterSimplexImage_def {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) : polyCenterSimplexImage g hg =
      (fun γ : Fin p → ℝ ↦ ∑ k, γ k • polyCenterRay g hg k) '' probSimplex p := (rfl)

/-- Membership characterization for `Optimization.polyCenterSimplexImage`. -/
@[simp, grind =]
theorem mem_polyCenterSimplexImage_iff {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) {c : EuclideanSpace ℝ (Fin p)} :
    c ∈ polyCenterSimplexImage g hg ↔
      ∃ γ ∈ probSimplex p, ∑ k, γ k • polyCenterRay g hg k = c := Iff.rfl

private noncomputable def polyCenterComboMap {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) : (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) where
  toFun γ := ∑ k, γ k • polyCenterRay g hg k
  map_add' _ _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- `polyCenterSimplexImage g hg` is compact. -/
theorem isCompact_polyCenterSimplexImage {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) : IsCompact (polyCenterSimplexImage g hg) :=
  polyCenterSimplexImage_def g hg ▸ (isCompact_probSimplex p).image
    (LinearMap.continuous_of_finiteDimensional (polyCenterComboMap g hg))

/-- `polyCenterSimplexImage g hg` is convex. -/
theorem convex_polyCenterSimplexImage {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) : Convex ℝ (polyCenterSimplexImage g hg) :=
  polyCenterSimplexImage_def g hg ▸
    (convex_probSimplex p).linear_image (polyCenterComboMap g hg)

/-- `polyCenterSimplexImage g hg` equals `convexHull ℝ (Set.range (polyCenterRay g hg))`. -/
theorem polyCenterSimplexImage_eq_convexHull {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hg : LinearIndependent ℝ g) :
    polyCenterSimplexImage g hg = convexHull ℝ (Set.range (polyCenterRay g hg)) := by
  refine le_antisymm ?_ (convexHull_min ?_ (convex_polyCenterSimplexImage g hg))
  · rintro _ ⟨γ, hγ, rfl⟩; rw [mem_probSimplex_iff] at hγ
    exact (convex_convexHull ℝ (Set.range (polyCenterRay g hg))).sum_mem
      (fun k _ ↦ hγ.1 k) hγ.2 fun k _ ↦ subset_convexHull ℝ _ ⟨k, rfl⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨Pi.single k 1, single_mem_probSimplex k, by classical simp [Pi.single_apply, ite_smul]⟩

/-- For `1 ≤ p`, `polyCenterSimplexImage g hg` is nonempty. -/
theorem polyCenterSimplexImage_nonempty {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    (polyCenterSimplexImage g hg).Nonempty := (probSimplex_nonempty (by omega)).image _

/-- Every vector in `polyCenterSimplexImage g hg` belongs to `polyhedralPolarCone g`. -/
theorem polyCenterSimplexImage_subset_polyhedralPolarCone {p : ℕ}
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    polyCenterSimplexImage g hg ⊆ polyhedralPolarCone g := by
  rintro _ ⟨γ, hγ, rfl⟩; rw [mem_polyhedralPolarCone_iff]; intro i; dsimp only; rw [inner_sum]
  exact Finset.sum_nonneg fun k _ ↦ by
    rw [real_inner_smul_right]; exact mul_nonneg (hγ.1 k)
      ((mem_polyhedralPolarCone_iff g).1 (polyCenterRay_mem_polyhedralPolarCone g hg k) i)

/-- Every `c ∈ polyCenterSimplexImage g hg` has positive inner product with
`polyCenterInteriorDir g` (for `1 ≤ p`). -/
theorem inner_polyCenterInteriorDir_pos_of_mem_polyCenterSimplexImage {p : ℕ} (hp : 1 ≤ p)
    {g : Fin p → EuclideanSpace ℝ (Fin p)} (hg : LinearIndependent ℝ g)
    {c : EuclideanSpace ℝ (Fin p)} (hc : c ∈ polyCenterSimplexImage g hg) :
    0 < ⟪polyCenterInteriorDir g, c⟫_ℝ := by
  rcases hc with ⟨γ, hγ, rfl⟩; rw [mem_probSimplex_iff] at hγ
  have hS_pos : 0 < ‖∑ i, g i‖ := norm_pos_iff.2 (sum_generators_ne_zero hp g hg)
  have hray_pos : ∀ k, 0 < ⟪polyCenterInteriorDir g, polyCenterRay g hg k⟫_ℝ := fun k ↦ by
    rw [polyCenterInteriorDir_def, polyCenterRay_def, real_inner_smul_left,
      real_inner_smul_right, sum_inner]; simp_rw [inner_dualRayVec]
    simp [mul_pos (inv_pos.2 hS_pos) (inv_pos.2 (norm_pos_iff.2 (dualRayVec_ne_zero g hg k)))]
  have hex : ∃ k : Fin p, 0 < γ k := by
    by_contra hnone; push Not at hnone
    have : ∑ k, γ k = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm (hnone k) (hγ.1 k)
    linarith [hγ.2]
  obtain ⟨k₀, hk₀⟩ := hex; dsimp only; rw [inner_sum]; simp_rw [real_inner_smul_right]
  exact lt_of_lt_of_le (mul_pos hk₀ (hray_pos k₀))
    (Finset.single_le_sum (fun k _ ↦ mul_nonneg (hγ.1 k) (hray_pos k).le) (Finset.mem_univ k₀))

/-- A minimum-norm vector in `polyCenterSimplexImage g hg`. -/
noncomputable def polyCenterMinNormVec {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hp : 1 ≤ p) (hg : LinearIndependent ℝ g) : EuclideanSpace ℝ (Fin p) :=
  Classical.choose ((isCompact_polyCenterSimplexImage g hg).exists_isMinOn
    (polyCenterSimplexImage_nonempty hp g hg) continuous_norm.continuousOn)

/-- `polyCenterMinNormVec g hp hg` belongs to `polyCenterSimplexImage g hg`. -/
theorem polyCenterMinNormVec_mem {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p)) (hp : 1 ≤ p)
    (hg : LinearIndependent ℝ g) :
    polyCenterMinNormVec g hp hg ∈ polyCenterSimplexImage g hg :=
  (Classical.choose_spec ((isCompact_polyCenterSimplexImage g hg).exists_isMinOn
    (polyCenterSimplexImage_nonempty hp g hg) continuous_norm.continuousOn)).1

/-- `polyCenterMinNormVec g hp hg` minimizes `norm` on `polyCenterSimplexImage g hg`. -/
theorem isMinOn_norm_polyCenterMinNormVec {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hp : 1 ≤ p) (hg : LinearIndependent ℝ g) :
    IsMinOn norm (polyCenterSimplexImage g hg) (polyCenterMinNormVec g hp hg) :=
  (Classical.choose_spec ((isCompact_polyCenterSimplexImage g hg).exists_isMinOn
    (polyCenterSimplexImage_nonempty hp g hg) continuous_norm.continuousOn)).2

/-- `polyCenterMinNormVec g hp hg` has strictly positive norm. -/
theorem norm_polyCenterMinNormVec_pos {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p)) (hp : 1 ≤ p)
    (hg : LinearIndependent ℝ g) : 0 < ‖polyCenterMinNormVec g hp hg‖ := by
  have hpos := inner_polyCenterInteriorDir_pos_of_mem_polyCenterSimplexImage hp hg
    (polyCenterMinNormVec_mem g hp hg)
  exact norm_pos_iff.2 fun h0 ↦ by rw [h0, inner_zero_right] at hpos; exact lt_irrefl 0 hpos

/-- `polyCenterMinNormVec g hp hg` has norm at most `1`. -/
theorem norm_polyCenterMinNormVec_le_one {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hp : 1 ≤ p) (hg : LinearIndependent ℝ g) : ‖polyCenterMinNormVec g hp hg‖ ≤ 1 := by
  let k₀ : Fin p := ⟨0, by omega⟩
  have hmem : polyCenterRay g hg k₀ ∈ polyCenterSimplexImage g hg := by
    rw [polyCenterSimplexImage_eq_convexHull]; exact subset_convexHull ℝ _ ⟨k₀, rfl⟩
  exact (isMinOn_norm_polyCenterMinNormVec g hp hg hmem).trans_eq (norm_polyCenterRay g hg k₀)

/-- Unit vector returned by the `PolyCenter` construction. -/
noncomputable def polyCenterPoint {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p)) (hp : 1 ≤ p)
    (hg : LinearIndependent ℝ g) : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1 :=
  ⟨‖polyCenterMinNormVec g hp hg‖⁻¹ • polyCenterMinNormVec g hp hg,
    mem_sphere_zero_iff_norm.2 (norm_inv_smul_eq_one
      (norm_pos_iff.1 (norm_polyCenterMinNormVec_pos g hp hg)))⟩

/-- Underlying vector formula for `Optimization.polyCenterPoint`. -/
theorem coe_polyCenterPoint {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p)) (hp : 1 ≤ p)
    (hg : LinearIndependent ℝ g) : (polyCenterPoint g hp hg : EuclideanSpace ℝ (Fin p)) =
      ‖polyCenterMinNormVec g hp hg‖⁻¹ • polyCenterMinNormVec g hp hg := (rfl)

/-- The `PolyCenter` point belongs to `polyhedralPolarCone g`. -/
theorem polyCenterPoint_mem_polyhedralPolarCone {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hp : 1 ≤ p) (hg : LinearIndependent ℝ g) :
    (polyCenterPoint g hp hg : EuclideanSpace ℝ (Fin p)) ∈ polyhedralPolarCone g :=
  coe_polyCenterPoint g hp hg ▸ smul_mem_polyhedralPolarCone (inv_nonneg.2 (norm_nonneg _))
    (polyCenterSimplexImage_subset_polyhedralPolarCone g hg (polyCenterMinNormVec_mem g hp hg))

private lemma norm_le_inner_polyCenterPoint {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hp : 1 ≤ p) (hg : LinearIndependent ℝ g) {c : EuclideanSpace ℝ (Fin p)}
    (hc : c ∈ polyCenterSimplexImage g hg) : ‖polyCenterMinNormVec g hp hg‖ ≤
      ⟪(polyCenterPoint g hp hg : EuclideanSpace ℝ (Fin p)), c⟫_ℝ := by
  set c₀ := polyCenterMinNormVec g hp hg
  have hc₀_pos : 0 < ‖c₀‖ := norm_polyCenterMinNormVec_pos g hp hg
  have hvar : 0 ≤ ⟪c₀, c - c₀⟫_ℝ := by
    by_contra hneg; push Not at hneg
    let t : ℝ := min 1 (-⟪c₀, c - c₀⟫_ℝ / (‖c - c₀‖ ^ 2 + 1))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.2 hneg) (by positivity))
    have ht_mem : (1 - t) • c₀ + t • c ∈ polyCenterSimplexImage g hg :=
      convex_polyCenterSimplexImage g hg (polyCenterMinNormVec_mem g hp hg) hc
        (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (by ring)
    have hmin_sq := pow_le_pow_left₀ (norm_nonneg _)
      (isMinOn_norm_polyCenterMinNormVec g hp hg ht_mem) 2
    rw [show (1 - t) • c₀ + t • c = c₀ + t • (c - c₀) by module, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg ht_pos.le, real_inner_smul_right, mul_pow] at hmin_sq
    have : 0 ≤ 2 * ⟪c₀, c - c₀⟫_ℝ + t * ‖c - c₀‖ ^ 2 :=
      (mul_nonneg_iff_of_pos_left ht_pos).1 (by linarith)
    have : t * (‖c - c₀‖ ^ 2 + 1) ≤ -⟪c₀, c - c₀⟫_ℝ := (le_div_iff₀ (by positivity)).1
      (min_le_right _ _)
    linarith
  rw [inner_sub_right, real_inner_self_eq_norm_sq] at hvar
  rw [coe_polyCenterPoint, real_inner_smul_left]
  calc ‖c₀‖ = ‖c₀‖⁻¹ * ‖c₀‖ ^ 2 := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]
    _ ≤ ‖c₀‖⁻¹ * ⟪c₀, c⟫_ℝ := mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hc₀_pos.le)

private lemma capRadius_polyCenterPoint_le {p : ℕ} (g : Fin p → EuclideanSpace ℝ (Fin p))
    (hp : 1 ≤ p) (hg : LinearIndependent ℝ g) :
    InnerProductGeometry.sphericalCapRadius (polyhedralPolarCone g) (polyCenterPoint g hp hg) ≤
      Real.arccos ‖polyCenterMinNormVec g hp hg‖ := by
  set c₀ := polyCenterMinNormVec g hp hg
  have hc₀_pos : 0 < ‖c₀‖ := norm_polyCenterMinNormVec_pos g hp hg
  refine (InnerProductGeometry.sphericalCapRadius_le_iff
    ((polyhedralPolarCone_sdiff_zero_nonempty hp g hg).mono Set.sdiff_subset)
    (polyCenterPoint g hp hg)).2 fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0; simp [Real.arccos_nonneg]
  · have hnx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    let β : Fin p → ℝ := fun k ↦ ⟪g k, x⟫_ℝ * ‖dualRayVec g hg k‖
    have hβ_nn : ∀ k, 0 ≤ β k := fun k ↦
      mul_nonneg ((mem_polyhedralPolarCone_iff g).1 hx k) (norm_nonneg _)
    have hx_exp : x = ∑ k, β k • polyCenterRay g hg k :=
      (eq_sum_inner_smul_dualRayVec g hg x).trans (Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [β]; rw [polyCenterRay_def, smul_smul, mul_assoc,
          mul_inv_cancel₀ (norm_pos_iff.2 (dualRayVec_ne_zero g hg k)).ne', mul_one])
    have hnx_le : ‖x‖ ≤ ∑ k, β k := (congrArg norm hx_exp ▸ norm_sum_le _ _).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hβ_nn k), norm_polyCenterRay, mul_one])
    have hray_ge : ∀ k, ‖c₀‖ ≤ ⟪(polyCenterPoint g hp hg : EuclideanSpace ℝ (Fin p)),
        polyCenterRay g hg k⟫_ℝ := fun k ↦ norm_le_inner_polyCenterPoint g hp hg
      (by rw [polyCenterSimplexImage_eq_convexHull]; exact subset_convexHull ℝ _ ⟨k, rfl⟩)
    have hx_inner : ‖x‖ * ‖c₀‖ ≤ ⟪(polyCenterPoint g hp hg : EuclideanSpace ℝ (Fin p)), x⟫_ℝ :=
      calc ‖x‖ * ‖c₀‖ ≤ ∑ k, β k * ‖c₀‖ :=
            (mul_le_mul_of_nonneg_right hnx_le hc₀_pos.le).trans_eq (Finset.sum_mul _ _ _)
        _ ≤ ∑ k, β k * ⟪(polyCenterPoint g hp hg : EuclideanSpace ℝ (Fin p)),
            polyCenterRay g hg k⟫_ℝ :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hray_ge k) (hβ_nn k)
        _ = ⟪(polyCenterPoint g hp hg : EuclideanSpace ℝ (Fin p)), x⟫_ℝ := by
            conv_rhs => rw [hx_exp, inner_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_right]
    have hinner_ge :
        ‖c₀‖ ≤ ⟪‖x‖⁻¹ • x, (polyCenterPoint g hp hg : EuclideanSpace ℝ (Fin p))⟫_ℝ := by
      rw [real_inner_comm, real_inner_smul_right]
      exact (by rw [← mul_assoc, inv_mul_cancel₀ hnx_pos.ne', one_mul] :
        ‖c₀‖ = ‖x‖⁻¹ * (‖x‖ * ‖c₀‖)) ▸
          mul_le_mul_of_nonneg_left hx_inner (inv_nonneg.2 hnx_pos.le)
    rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner hx0
      (norm_eq_of_mem_sphere (polyCenterPoint g hp hg))]
    exact Real.arccos_le_arccos hinner_ge

private lemma arccos_norm_le_capRadius_sphere_inter {p : ℕ}
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hp : 1 ≤ p) (hg : LinearIndependent ℝ g)
    (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1) :
    Real.arccos ‖polyCenterMinNormVec g hp hg‖ ≤ InnerProductGeometry.sphericalCapRadius
      {c : EuclideanSpace ℝ (Fin p) | ‖c‖ = 1 ∧ c ∈ polyhedralPolarCone g} w := by
  obtain ⟨γ, hγ, hγ_eq⟩ :=
    (mem_polyCenterSimplexImage_iff g hg).1 (polyCenterMinNormVec_mem g hp hg)
  rw [mem_probSimplex_iff] at hγ
  have havg : ∑ k, γ k * ⟪polyCenterRay g hg k, (w : EuclideanSpace ℝ (Fin p))⟫_ℝ ≤
      ‖polyCenterMinNormVec g hp hg‖ := by
    rw [show ∑ k, γ k * ⟪polyCenterRay g hg k, (w : EuclideanSpace ℝ (Fin p))⟫_ℝ =
      ⟪polyCenterMinNormVec g hp hg, (w : EuclideanSpace ℝ (Fin p))⟫_ℝ by
        rw [← hγ_eq, sum_inner]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left]]
    simpa [norm_eq_of_mem_sphere w] using
      real_inner_le_norm (polyCenterMinNormVec g hp hg) (w : EuclideanSpace ℝ (Fin p))
  have hex : ∃ k : Fin p, ⟪polyCenterRay g hg k, (w : EuclideanSpace ℝ (Fin p))⟫_ℝ ≤
      ‖polyCenterMinNormVec g hp hg‖ := by
    by_contra hnone; push Not at hnone
    have hex_pos : ∃ k₀ : Fin p, 0 < γ k₀ := by
      by_contra hz; push Not at hz
      have : ∑ k, γ k = 0 := Finset.sum_eq_zero fun k _ ↦ le_antisymm (hz k) (hγ.1 k)
      linarith [hγ.2]
    obtain ⟨k₀, hk₀⟩ := hex_pos
    have hlt_sum := Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hnone k).le (hγ.1 k))
      ⟨k₀, Finset.mem_univ k₀, mul_lt_mul_of_pos_left (hnone k₀) hk₀⟩
    rw [← Finset.sum_mul, hγ.2, one_mul] at hlt_sum; linarith
  obtain ⟨k₀, hk₀_le⟩ := hex
  have hle_cap := InnerProductGeometry.le_sphericalCapRadius_of_mem
    (C := {c : EuclideanSpace ℝ (Fin p) | ‖c‖ = 1 ∧ c ∈ polyhedralPolarCone g})
    ⟨norm_polyCenterRay g hg k₀, polyCenterRay_mem_polyhedralPolarCone g hg k₀⟩ w
  have hne0 : polyCenterRay g hg k₀ ≠ 0 :=
    norm_pos_iff.1 ((norm_polyCenterRay g hg k₀).symm ▸ zero_lt_one)
  rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner hne0 (norm_eq_of_mem_sphere w),
    norm_polyCenterRay, inv_one, one_smul] at hle_cap
  exact (Real.arccos_le_arccos hk₀_le).trans hle_cap

/-- Exact circumradius identity `sphericalCircumradius (polyhedralPolarCone g) =
Real.arccos ‖polyCenterMinNormVec g hp hg‖`. -/
theorem sphericalCircumradius_polyhedralPolarCone_eq_arccos_norm {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    InnerProductGeometry.sphericalCircumradius (polyhedralPolarCone g) =
      Real.arccos ‖polyCenterMinNormVec g hp hg‖ := by
  refine le_antisymm ((InnerProductGeometry.sphericalCircumradius_le_sphericalCapRadius
    (polyCenterPoint g hp hg)).trans (capRadius_polyCenterPoint_le g hp hg)) ?_
  rw [InnerProductGeometry.sphericalCircumradius_def]
  refine le_csInf ⟨_, polyCenterPoint g hp hg, rfl⟩ ?_
  rintro _ ⟨w, rfl⟩
  exact (arccos_norm_le_capRadius_sphere_inter g hp hg w).trans
    (InnerProductGeometry.sphericalCapRadius_mono
      (C₁ := {c : EuclideanSpace ℝ (Fin p) | ‖c‖ = 1 ∧ c ∈ polyhedralPolarCone g})
      (fun _ hc ↦ hc.2) w)

/-- `polyCenterPoint g hp hg` is a spherical circumcenter of `polyhedralPolarCone g`. -/
theorem isSphericalCircumcenter_polyCenterPoint {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    InnerProductGeometry.IsSphericalCircumcenter (polyhedralPolarCone g)
      (polyCenterPoint g hp hg) := by
  rw [InnerProductGeometry.isSphericalCircumcenter_iff_le,
    sphericalCircumradius_polyhedralPolarCone_eq_arccos_norm hp g hg]
  exact capRadius_polyCenterPoint_le g hp hg

/-- `polyCenterPoint g hp hg` is also a spherical circumcenter of the unit-sphere section
`{c : EuclideanSpace ℝ (Fin p) | ‖c‖ = 1 ∧ c ∈ polyhedralPolarCone g}`. -/
theorem isSphericalCircumcenter_sphere_inter_polyhedralPolarCone_polyCenterPoint {p : ℕ}
    (hp : 1 ≤ p) (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    InnerProductGeometry.IsSphericalCircumcenter
      {c : EuclideanSpace ℝ (Fin p) | ‖c‖ = 1 ∧ c ∈ polyhedralPolarCone g}
      (polyCenterPoint g hp hg) := by
  let S : Set (EuclideanSpace ℝ (Fin p)) :=
    {c : EuclideanSpace ℝ (Fin p) | ‖c‖ = 1 ∧ c ∈ polyhedralPolarCone g}
  have hcap_le : InnerProductGeometry.sphericalCapRadius S (polyCenterPoint g hp hg) ≤
      Real.arccos ‖polyCenterMinNormVec g hp hg‖ :=
    (InnerProductGeometry.sphericalCapRadius_mono (C₁ := S) (fun _ hc ↦ hc.2)
      (polyCenterPoint g hp hg)).trans (capRadius_polyCenterPoint_le g hp hg)
  have harccos_le : Real.arccos ‖polyCenterMinNormVec g hp hg‖ ≤
      InnerProductGeometry.sphericalCircumradius S := by
    rw [InnerProductGeometry.sphericalCircumradius_def]
    refine le_csInf ⟨_, polyCenterPoint g hp hg, rfl⟩ ?_
    rintro _ ⟨w, rfl⟩; exact arccos_norm_le_capRadius_sphere_inter g hp hg w
  rw [InnerProductGeometry.isSphericalCircumcenter_iff_le]; exact hcap_le.trans harccos_le

/-- Uniqueness of the `PolyCenter` point: any spherical circumcenter of `polyhedralPolarCone g`
equals `polyCenterPoint g hp hg`. -/
theorem eq_polyCenterPoint_of_isSphericalCircumcenter {p : ℕ} (hp : 1 ≤ p)
    {g : Fin p → EuclideanSpace ℝ (Fin p)} (hg : LinearIndependent ℝ g)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin p)) 1}
    (hu : InnerProductGeometry.IsSphericalCircumcenter (polyhedralPolarCone g) u) :
    u = polyCenterPoint g hp hg :=
  InnerProductGeometry.IsSphericalCircumcenter.unique
    (polyhedralPolarCone_sdiff_zero_nonempty hp g hg)
    (sphericalCircumradius_polyhedralPolarCone_lt_pi_div_two hp g hg)
    hu (isSphericalCircumcenter_polyCenterPoint hp g hg)

/-- The simplicial cone inradius equals `‖polyCenterMinNormVec g hp hg‖`. -/
theorem coneInradius_simplicialCone_eq_norm_polyCenterMinNormVec {p : ℕ} (hp : 1 ≤ p)
    (g : Fin p → EuclideanSpace ℝ (Fin p)) (hg : LinearIndependent ℝ g) :
    coneInradius (simplicialCone g) = ‖polyCenterMinNormVec g hp hg‖ := by
  rw [coneInradius_simplicialCone_eq_cos_sphericalCircumradius hp g hg,
    sphericalCircumradius_polyhedralPolarCone_eq_arccos_norm hp g hg,
    Real.cos_arccos (by linarith [norm_nonneg (polyCenterMinNormVec g hp hg)])
      (norm_polyCenterMinNormVec_le_one g hp hg)]

end PolyCenter

/-! ### 6. Two-Dimensional Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness on `EuclideanSpace.basisFun (Fin 2) ℝ`:
`coneInradius (simplicialCone b) = 1 / √2`,
`sphericalCircumradius (polyhedralPolarCone b) = π / 4`,
and `polyCenterPoint` equals `(1 / √2, 1 / √2)`. -/
theorem simplicialInradius_fin_two_witness :
    let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
    let hb : LinearIndependent ℝ b :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
    coneInradius (simplicialCone b) = 1 / Real.sqrt 2 ∧
      InnerProductGeometry.sphericalCircumradius (polyhedralPolarCone b) = Real.pi / 4 ∧
      (polyCenterPoint b (by decide) hb : EuclideanSpace ℝ (Fin 2)) =
        !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2] := by
  dsimp only; let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb : LinearIndependent ℝ b :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcos_eq : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]; have : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    field_simp; linarith
  have hu_mem : (!₂[1 / Real.sqrt 2, 1 / Real.sqrt 2] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    rw [show (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 by field_simp; linarith,
      Real.sqrt_one]
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨!₂[1 / Real.sqrt 2, 1 / Real.sqrt 2], hu_mem⟩
  have hbi : ∀ i : Fin 2, b i ∈ polyhedralPolarCone b := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hbi_ne : ∀ i : Fin 2, b i ≠ 0 := fun i h0 ↦ by
    have := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i; simp [b, h0] at this
  have hcap_le : InnerProductGeometry.sphericalCapRadius (polyhedralPolarCone b) u ≤
      Real.pi / 4 := by
    rw [InnerProductGeometry.sphericalCapRadius_le_iff ⟨b 0, hbi 0⟩ u]; intro c hc
    by_cases hc0 : c = 0
    · subst hc0; simp only [InnerProductGeometry.sphericalRayAngle_zero_left]; positivity
    · have hmem := (mem_polyhedralPolarCone_iff b).1 hc
      have hc0_ge : 0 ≤ c 0 := by
        simpa [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using hmem 0
      have hc1_ge : 0 ≤ c 1 := by
        simpa [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using hmem 1
      have hc_sq : c 0 ^ 2 + c 1 ^ 2 = ‖c‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hsum_ge : ‖c‖ ≤ c 0 + c 1 := nonneg_le_nonneg_of_sq_le_sq (by linarith)
        (by simpa only [sq] using (show ‖c‖ ^ 2 ≤ (c 0 + c 1) ^ 2 by nlinarith))
      have hnc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc0
      have hinner : Real.cos (Real.pi / 4) ≤ ⟪‖c‖⁻¹ • c, (u : EuclideanSpace ℝ (Fin 2))⟫_ℝ := by
        rw [hcos_eq, real_inner_smul_left]
        change 1 / Real.sqrt 2 ≤ ‖c‖⁻¹ * ⟪c, !₂[1 / Real.sqrt 2, 1 / Real.sqrt 2]⟫_ℝ
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show 1 / Real.sqrt 2 * c 0 + 1 / Real.sqrt 2 * c 1 =
          (c 0 + c 1) * (1 / Real.sqrt 2) by ring, ← mul_assoc]
        exact le_trans (by rw [inv_mul_cancel₀ hnc_pos.ne', one_mul])
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.2 hnc_pos.le)) (by positivity))
      rw [InnerProductGeometry.sphericalRayAngle_eq_arccos_inner hc0 (norm_eq_of_mem_sphere u),
        ← Real.arccos_cos (by positivity : 0 ≤ Real.pi / 4) (by linarith [Real.pi_pos])]
      exact Real.arccos_le_arccos hinner
  have hpi4_le :
      Real.pi / 4 ≤ InnerProductGeometry.sphericalCircumradius (polyhedralPolarCone b) := by
    rw [InnerProductGeometry.sphericalCircumradius_def]; refine le_csInf ⟨_, u, rfl⟩ ?_
    rintro _ ⟨w, rfl⟩
    have h01 : InnerProductGeometry.angle (b 0) (b 1) = Real.pi / 2 := by
      rw [InnerProductGeometry.angle, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0,
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1, mul_one, div_one,
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.2 (by decide), Real.arccos_zero]
    have h0w : InnerProductGeometry.angle (b 0) (w : EuclideanSpace ℝ (Fin 2)) ≤
        InnerProductGeometry.sphericalCapRadius (polyhedralPolarCone b) w :=
      (InnerProductGeometry.sphericalRayAngle_eq_angle (hbi_ne 0) (coe_sphere_ne_zero w)) ▸
        InnerProductGeometry.le_sphericalCapRadius_of_mem (hbi 0) w
    have h1w : InnerProductGeometry.angle (w : EuclideanSpace ℝ (Fin 2)) (b 1) ≤
        InnerProductGeometry.sphericalCapRadius (polyhedralPolarCone b) w := by
      rw [InnerProductGeometry.angle_comm,
        ← InnerProductGeometry.sphericalRayAngle_eq_angle (hbi_ne 1) (coe_sphere_ne_zero w)]
      exact InnerProductGeometry.le_sphericalCapRadius_of_mem (hbi 1) w
    linarith [InnerProductGeometry.angle_le_angle_add_angle (b 0) (w : EuclideanSpace ℝ (Fin 2))
      (b 1)]
  have hrad : InnerProductGeometry.sphericalCircumradius (polyhedralPolarCone b) = Real.pi / 4 :=
    le_antisymm
      ((InnerProductGeometry.sphericalCircumradius_le_sphericalCapRadius u).trans hcap_le) hpi4_le
  have hpc := (eq_polyCenterPoint_of_isSphericalCircumcenter (by decide) hb
    (InnerProductGeometry.isSphericalCircumcenter_iff_le.2 (hcap_le.trans_eq hrad.symm))).symm
  exact ⟨by rw [coneInradius_simplicialCone_eq_cos_sphericalCircumradius (by decide) b hb, hrad,
    hcos_eq], hrad, by rw [hpc]⟩

/-- Concrete non-orthogonal `Fin 2` witness for
`polyhedralPolarCone_circumradius_le_of_sequential`. -/
theorem simplicialInradius_sequential_fin_two_witness :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then !₂[1, 0] else !₂[(3 : ℝ) / 5, (4 : ℝ) / 5]
    (∀ i, ‖g i‖ = 1) ∧ LinearIndependent ℝ g ∧
      ((4 : ℝ) / 5) / ((2 : ℝ) * Real.sqrt 2) ≤
        Real.cos (InnerProductGeometry.sphericalCircumradius (polyhedralPolarCone g)) ∧
      InnerProductGeometry.sphericalCircumradius (polyhedralPolarCone g) ≤
        Real.arccos (((4 : ℝ) / 5) / ((2 : ℝ) * Real.sqrt 2)) := by
  dsimp only; let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then !₂[1, 0] else !₂[(3 : ℝ) / 5, (4 : ℝ) / 5]
  have hunit : ∀ i, ‖g i‖ = 1 := fun i ↦ by
    fin_cases i <;>
      (simp only [g, Fin.isValue, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num)
  have hseq : ∀ i : Fin 2, 0 < i.1 → ((4 : ℝ) / 5) ^ 2 ≤
      ‖Matrix.orthoProjResidual g (Finset.univ.filter (· < i)) (g i)‖ ^ 2 := fun i hi ↦ by
    obtain rfl : i = 1 := by omega
    rw [show Finset.univ.filter (· < (1 : Fin 2)) = insert (0 : Fin 2) ∅ by decide,
      Matrix.norm_orthoProjResidual_insert_sq, Matrix.orthoProjResidual_empty,
      Matrix.orthoProjResidual_empty, hunit 1, hunit 0,
      show ⟪g 1, g 0⟫_ℝ = (3 : ℝ) / 5 by
        change ⟪!₂[(3 : ℝ) / 5, (4 : ℝ) / 5], !₂[(1 : ℝ), 0]⟫_ℝ = (3 : ℝ) / 5
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]]
    norm_num
  have hli :=
    linearIndependent_of_sequential_orthoProjResidual g hunit (by norm_num) (by norm_num) hseq
  have hcos := le_cos_sphericalCircumradius_polyhedralPolarCone_of_sequential (by decide : 2 ≤ 2)
    g hunit (by norm_num) (by norm_num) hseq
  have harc := polyhedralPolarCone_circumradius_le_of_sequential (by decide : 2 ≤ 2)
    g hunit (by norm_num) (by norm_num) hseq
  rw [show (2 - 1 : ℕ) = 1 by rfl, pow_one, Nat.cast_ofNat] at hcos harc
  exact ⟨hunit, hli, hcos, harc⟩

end Witnesses

end Optimization
