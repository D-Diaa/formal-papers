module

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import TauCeti.Algebra.Module.ZLattice.Dual

/-!
# Lattice-Relative Reflexive Polytopes and Centrally Symmetric Cube Zonotopes

Convex-geometric and arithmetic duality theory of polytopes relative to a full discrete
$\mathbb{Z}$-lattice $L \subseteq E$ in a finite-dimensional real inner product space $E$,
alongside the facial symmetry theory of centrally symmetric $[-1, 1]$-cube zonotopes:

- **$L$-lattice and $L$-reflexive polytopes** (`Convex.IsLatticePolytopeIn`,
  `Convex.IsReflexivePolytopeIn`): extreme-point characterization, polar involutivity over
  `ZLattice.dual L`, uniqueness of `0` as the sole interior lattice point, and equivalence on
  `EuclideanSpace ℝ (Fin n)` relative to `Convex.stdEuclideanZLattice n` with
  `AlgebraicGeometry.IsReflexivePolytope`.
- **Dual-generator half-space polar formulas and reflexivity criteria**: explicit convex-hull
  polars for `{x | ∀ i, ⟪x, v i⟫ ≤ 1}` and `{x | ∀ i, |⟪x, v i⟫| ≤ 1}` over finite index types,
  yielding direct reflexivity criteria when `v i ∈ ZLattice.dual L`.
- **Facet–dual-vertex correspondence and opposite-facet bijection**
  (`Convex.polarExtremePointsEquivFacets`, `Convex.signPairEquivOppositeFacets`): canonical
  equivalence between extreme points of `P°` and facets of `P`, and canonical choice-free
  bijection between sign pairs `{v i, -v i}` and opposite-facet pairs `{F, -F}`.
- **Centrally symmetric $[-1, 1]$-cube zonotopes and exposed-face symmetry**
  (`Convex.symmZonotope`, `Convex.IsSymmZonotope`): translation bridges to `Convex.zonotope`,
  linear cube-projection identity, central symmetry of nonempty exposed faces, simplex/triangle
  obstruction, and concrete witnesses ($2\mathbb{Z} \subset \mathbb{R}$, asymmetric interval,
  planar del Pezzo reflexive hexagon zonotope, and spatial regular octahedron non-zonotope).

## Main declarations

- `Convex.IsLatticePolytopeIn`, `Convex.isLatticePolytopeIn_iff_isPolytope_and_extremePoints_subset`
- `Convex.IsReflexivePolytopeIn`, `Convex.IsReflexivePolytopeIn.oneSidedPolar`,
  `Convex.IsReflexivePolytopeIn.interior_inter_eq_singleton_zero`, `Convex.stdEuclideanZLattice`,
  `Convex.isLatticePolytopeIn_stdEuclideanZLattice_iff`,
  `Convex.isReflexivePolytopeIn_stdEuclideanZLattice_iff`
- `Convex.oneSidedPolar_setOf_inner_le_one`, `Convex.oneSidedPolar_setOf_abs_inner_le_one`,
  `Convex.isReflexivePolytopeIn_of_eq_setOf_inner_le_one`,
  `Convex.isReflexivePolytopeIn_of_eq_setOf_abs_inner_le_one`,
  `Convex.isFacet_inter_inner_eq_one_iff_mem_extremePoints_polar`,
  `Convex.polarExtremePointsEquivFacets`, `Convex.signPairEquivOppositeFacets`
- `Convex.symmZonotope`, `Convex.IsSymmZonotope`, `Convex.symmZonotope_eq_translate_zonotope`,
  `Convex.translate_zonotope_eq_symmZonotope`, `Convex.image_linearMap_cube_eq_symmZonotope`,
  `Convex.exists_center_mem_of_isExposed_symmZonotope`,
  `Convex.IsSymmZonotope.exists_center_mem_of_isExposed`,
  `Convex.not_isExposed_triangle_of_isSymmZonotope`,
  `Convex.not_isSymmZonotope_euclideanCrossPolytope_three`, `Convex.delPezzoHexagon`,
  `Convex.isSymmZonotope_delPezzoHexagon`, `Convex.isReflexivePolytopeIn_delPezzoHexagon`
-/

@[expose] public section

open Set Finset
open scoped Pointwise RealInnerProductSpace Topology

namespace Convex
open _root_.PaperLib.Convex

/-! ### 1. Submodule-relative lattice polytopes -/

section LatticePolytopeModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset `P` of a real vector space `E` is a **lattice polytope** relative to a
`ℤ`-submodule `L : Submodule ℤ E` if `P` is the convex hull of a finite subset `S ⊆ L`. -/
def IsLatticePolytopeIn (L : Submodule ℤ E) (P : Set E) : Prop :=
  ∃ S : Finset E, (S : Set E) ⊆ (L : Set E) ∧ convexHull ℝ (S : Set E) = P

/-- Definitional unfolding of `Convex.IsLatticePolytopeIn`. -/
theorem isLatticePolytopeIn_def (L : Submodule ℤ E) (P : Set E) :
    IsLatticePolytopeIn L P =
      (∃ S : Finset E, (S : Set E) ⊆ (L : Set E) ∧ convexHull ℝ (S : Set E) = P) := rfl

@[grind =]
theorem isLatticePolytopeIn_iff {L : Submodule ℤ E} {P : Set E} :
    IsLatticePolytopeIn L P ↔
      ∃ S : Finset E, (S : Set E) ⊆ (L : Set E) ∧ convexHull ℝ (S : Set E) = P := Iff.rfl

/-- The empty set is a lattice polytope in every `ℤ`-submodule `L`. -/
@[simp]
theorem isLatticePolytopeIn_empty (L : Submodule ℤ E) : IsLatticePolytopeIn L (∅ : Set E) :=
  ⟨∅, by simp, by simp⟩

/-- A singleton `{x}` is a lattice polytope in `L` if and only if `x ∈ L`. -/
@[simp, grind =]
theorem isLatticePolytopeIn_singleton_iff {L : Submodule ℤ E} {x : E} :
    IsLatticePolytopeIn L ({x} : Set E) ↔ x ∈ L := by
  refine ⟨fun ⟨S, hSL, hconv⟩ ↦ ?_, fun hx ↦ ⟨{x}, by simpa using hx, by simp⟩⟩
  obtain ⟨y, hyS⟩ : S.Nonempty := by
    by_contra h
    exact absurd (hconv ▸ mem_singleton x) (by simp [Finset.not_nonempty_iff_eq_empty.mp h])
  exact mem_singleton_iff.mp (hconv ▸ subset_convexHull ℝ (S : Set E) hyS) ▸ hSL hyS

/-- Every `L`-lattice polytope is a convex polytope. -/
theorem IsLatticePolytopeIn.isPolytope {L : Submodule ℤ E} {P : Set E}
    (hP : IsLatticePolytopeIn L P) : IsPolytope P := let ⟨S, _, hS⟩ := hP; ⟨S, hS⟩

/-- Every `L`-lattice polytope is convex over `ℝ`. -/
theorem IsLatticePolytopeIn.convex {L : Submodule ℤ E} {P : Set E}
    (hP : IsLatticePolytopeIn L P) : Convex ℝ P := hP.isPolytope.convex

/-- Every extreme point of an `L`-lattice polytope belongs to `L`. -/
theorem IsLatticePolytopeIn.extremePoints_subset {L : Submodule ℤ E} {P : Set E}
    (hP : IsLatticePolytopeIn L P) : P.extremePoints ℝ ⊆ (L : Set E) := by
  obtain ⟨S, hSL, rfl⟩ := hP; exact extremePoints_convexHull_subset.trans hSL

/-- Monotonicity of `IsLatticePolytopeIn` with respect to `ℤ`-submodule inclusion. -/
theorem IsLatticePolytopeIn.mono {L M : Submodule ℤ E} {P : Set E} (hLM : L ≤ M)
    (hP : IsLatticePolytopeIn L P) : IsLatticePolytopeIn M P :=
  let ⟨S, hSL, hS⟩ := hP; ⟨S, hSL.trans hLM, hS⟩

/-- Negation preserves `IsLatticePolytopeIn`. -/
theorem IsLatticePolytopeIn.neg {L : Submodule ℤ E} {P : Set E}
    (hP : IsLatticePolytopeIn L P) : IsLatticePolytopeIn L (-P) := by
  classical
  obtain ⟨S, hSL, rfl⟩ := hP
  refine ⟨S.image Neg.neg, ?_, ?_⟩
  · rw [Finset.coe_image]; rintro _ ⟨x, hx, rfl⟩; exact L.neg_mem (hSL hx)
  · have himg : Neg.neg '' (S : Set E) = (-LinearMap.id : E →ₗ[ℝ] E) '' (S : Set E) := by
      ext; simp
    rw [Finset.coe_image, himg, ← LinearMap.image_convexHull]; ext; simp [Set.mem_neg]

@[simp, grind =]
theorem isLatticePolytopeIn_neg_iff {L : Submodule ℤ E} {P : Set E} :
    IsLatticePolytopeIn L (-P) ↔ IsLatticePolytopeIn L P :=
  ⟨fun h ↦ neg_neg P ▸ h.neg, IsLatticePolytopeIn.neg⟩

/-- Minkowski addition preserves `IsLatticePolytopeIn`. -/
theorem IsLatticePolytopeIn.add {L : Submodule ℤ E} {P Q : Set E}
    (hP : IsLatticePolytopeIn L P) (hQ : IsLatticePolytopeIn L Q) :
    IsLatticePolytopeIn L (P + Q) := by
  classical
  obtain ⟨S, hSL, rfl⟩ := hP; obtain ⟨T, hTL, rfl⟩ := hQ
  refine ⟨S + T, ?_, by rw [Finset.coe_add, convexHull_add]⟩
  rw [Finset.coe_add]; rintro _ ⟨x, hx, y, hy, rfl⟩; exact L.add_mem (hSL hx) (hTL hy)

end LatticePolytopeModule

section LatticePolytopeNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every `L`-lattice polytope in a real normed space is closed. -/
theorem IsLatticePolytopeIn.isClosed {L : Submodule ℤ E} {P : Set E}
    (hP : IsLatticePolytopeIn L P) : IsClosed P := hP.isPolytope.isCompact.isClosed

/-- Every `L`-lattice polytope in a real normed space is bounded. -/
theorem IsLatticePolytopeIn.isBounded {L : Submodule ℤ E} {P : Set E}
    (hP : IsLatticePolytopeIn L P) : Bornology.IsBounded P := hP.isPolytope.isBounded

/-- **Extreme-point characterization of `L`-lattice polytopes**: in a real normed space, `P` is an
`L`-lattice polytope if and only if `P` is a convex polytope whose extreme points lie in `L`. -/
theorem isLatticePolytopeIn_iff_isPolytope_and_extremePoints_subset
    {L : Submodule ℤ E} {P : Set E} :
    IsLatticePolytopeIn L P ↔ IsPolytope P ∧ P.extremePoints ℝ ⊆ (L : Set E) := by
  refine ⟨fun hP ↦ ⟨hP.isPolytope, hP.extremePoints_subset⟩, fun ⟨hP, hext⟩ ↦ ?_⟩
  have hfin : (P.extremePoints ℝ).Finite := hP.extremePoints_finite
  exact ⟨hfin.toFinset, hfin.coe_toFinset.symm ▸ hext,
    hfin.coe_toFinset.symm ▸ hP.convexHull_extremePoints.symm⟩

end LatticePolytopeNormed

/-! ### 2. `ZLattice`-relative reflexive polytopes, involutivity, and interior lattice point -/

section ReflexivePolytopeBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `P` of a real inner product space `E` is a **reflexive polytope** relative to a
`ℤ`-submodule `L : Submodule ℤ E` if `P` is an `L`-lattice polytope containing `0` in its
interior and its one-sided polar `InnerProductSpace.oneSidedPolar P` is a lattice polytope in the
dual submodule `ZLattice.dual L`. -/
def IsReflexivePolytopeIn (L : Submodule ℤ E) (P : Set E) : Prop :=
  IsLatticePolytopeIn L P ∧ (0 : E) ∈ interior P ∧
    IsLatticePolytopeIn (ZLattice.dual L) (InnerProductSpace.oneSidedPolar P)

/-- Definitional unfolding of `Convex.IsReflexivePolytopeIn`. -/
theorem isReflexivePolytopeIn_def (L : Submodule ℤ E) (P : Set E) :
    IsReflexivePolytopeIn L P = (IsLatticePolytopeIn L P ∧ (0 : E) ∈ interior P ∧
      IsLatticePolytopeIn (ZLattice.dual L) (InnerProductSpace.oneSidedPolar P)) := rfl

/-- Equivalence unfolding `Convex.IsReflexivePolytopeIn`. -/
@[grind =]
theorem isReflexivePolytopeIn_iff {L : Submodule ℤ E} {P : Set E} :
    IsReflexivePolytopeIn L P ↔ IsLatticePolytopeIn L P ∧ (0 : E) ∈ interior P ∧
      IsLatticePolytopeIn (ZLattice.dual L) (InnerProductSpace.oneSidedPolar P) := Iff.rfl

/-- Every `L`-reflexive polytope is an `L`-lattice polytope. -/
theorem IsReflexivePolytopeIn.isLatticePolytopeIn {L : Submodule ℤ E} {P : Set E}
    (hP : IsReflexivePolytopeIn L P) : IsLatticePolytopeIn L P := hP.1

/-- Every `L`-reflexive polytope contains `0` in its interior. -/
theorem IsReflexivePolytopeIn.zero_mem_interior {L : Submodule ℤ E} {P : Set E}
    (hP : IsReflexivePolytopeIn L P) : (0 : E) ∈ interior P := hP.2.1

/-- Every `L`-reflexive polytope contains `0`. -/
theorem IsReflexivePolytopeIn.zero_mem {L : Submodule ℤ E} {P : Set E}
    (hP : IsReflexivePolytopeIn L P) : (0 : E) ∈ P := interior_subset hP.zero_mem_interior

/-- The one-sided polar of an `L`-reflexive polytope is a `ZLattice.dual L`-lattice polytope. -/
theorem IsReflexivePolytopeIn.isLatticePolytopeIn_oneSidedPolar {L : Submodule ℤ E} {P : Set E}
    (hP : IsReflexivePolytopeIn L P) :
    IsLatticePolytopeIn (ZLattice.dual L) (InnerProductSpace.oneSidedPolar P) := hP.2.2

/-- Every `L`-reflexive polytope is a convex polytope. -/
theorem IsReflexivePolytopeIn.isPolytope {L : Submodule ℤ E} {P : Set E}
    (hP : IsReflexivePolytopeIn L P) : IsPolytope P := hP.isLatticePolytopeIn.isPolytope

/-- Every `L`-reflexive polytope is convex. -/
theorem IsReflexivePolytopeIn.convex {L : Submodule ℤ E} {P : Set E}
    (hP : IsReflexivePolytopeIn L P) : Convex ℝ P := hP.isLatticePolytopeIn.convex

private lemma oneSidedPolar_neg_eq_neg_oneSidedPolar (S : Set E) :
    InnerProductSpace.oneSidedPolar (-S) = -InnerProductSpace.oneSidedPolar S := by
  rw [← AlgebraicGeometry.batyrevPolar_eq_oneSidedPolar_neg,
    AlgebraicGeometry.batyrevPolar_eq_neg_oneSidedPolar]

/-- Negation preserves `IsReflexivePolytopeIn`. -/
theorem IsReflexivePolytopeIn.neg {L : Submodule ℤ E} {P : Set E}
    (hP : IsReflexivePolytopeIn L P) : IsReflexivePolytopeIn L (-P) := by
  refine ⟨hP.isLatticePolytopeIn.neg, ?_, ?_⟩
  · have hmem : -(0 : E) ∈ (Homeomorph.neg E) '' interior P := ⟨0, hP.zero_mem_interior, rfl⟩
    have himg : ⇑(Homeomorph.neg E) '' P = -P := Set.image_neg_eq_neg
    rwa [neg_zero, (Homeomorph.neg E).image_interior, himg] at hmem
  · rw [oneSidedPolar_neg_eq_neg_oneSidedPolar]; exact hP.isLatticePolytopeIn_oneSidedPolar.neg

@[simp, grind =]
theorem isReflexivePolytopeIn_neg_iff {L : Submodule ℤ E} {P : Set E} :
    IsReflexivePolytopeIn L (-P) ↔ IsReflexivePolytopeIn L P :=
  ⟨fun h ↦ neg_neg P ▸ h.neg, IsReflexivePolytopeIn.neg⟩

end ReflexivePolytopeBasic

section ReflexivePolytopeComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Unique interior lattice point**: for any `L`-reflexive polytope `P` in a complete real inner
product space `E`, a vector `x : E` lies in both `interior P` and `L` if and only if `x = 0`. -/
theorem IsReflexivePolytopeIn.mem_interior_and_mem_iff_eq_zero {L : Submodule ℤ E} {P : Set E}
    (hP : IsReflexivePolytopeIn L P) {x : E} :
    (x ∈ interior P ∧ x ∈ L) ↔ x = 0 := by
  refine ⟨fun ⟨hx_int, hxL⟩ ↦ ?_, fun hx0 ↦ hx0 ▸ ⟨hP.zero_mem_interior, L.zero_mem⟩⟩
  by_contra hx_ne
  obtain ⟨T, hTL, hT_eq⟩ := hP.isLatticePolytopeIn_oneSidedPolar
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hbipolar : InnerProductSpace.oneSidedPolar (InnerProductSpace.oneSidedPolar P) = P :=
    InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
      hP.isLatticePolytopeIn.isClosed hP.convex hP.zero_mem
  obtain ⟨w, hwT, hxw_pos⟩ : ∃ w ∈ T, 0 < ⟪x, w⟫ := by
    by_contra hnone; push Not at hnone
    obtain ⟨M, _, hP_le⟩ := hP.isLatticePolytopeIn.isBounded.exists_pos_norm_le
    let t₀ : ℝ := (M + 1) / ‖x‖
    have ht₀ : 0 ≤ t₀ := div_nonneg (by positivity) hxnorm.le
    have ht₀_mem : t₀ • x ∈ P := by
      rw [← hbipolar, ← hT_eq, InnerProductSpace.oneSidedPolar_convexHull,
        InnerProductSpace.mem_oneSidedPolar]
      intro w hwT; rw [real_inner_smul_right, real_inner_comm]
      exact (mul_nonpos_of_nonneg_of_nonpos ht₀ (hnone w hwT)).trans zero_le_one
    have hle := hP_le (t₀ • x) ht₀_mem
    rw [norm_smul, Real.norm_of_nonneg ht₀, div_mul_cancel₀ _ hxnorm.ne'] at hle; linarith
  obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp (hTL hwT) x hxL
  rw [real_inner_comm] at hm
  have hm_pos : 0 < m := by exact_mod_cast (hm ▸ hxw_pos : (0 : ℝ) < (m : ℝ))
  have hxw_ge : (1 : ℝ) ≤ ⟪x, w⟫ := hm ▸ by exact_mod_cast Int.add_one_le_iff.mpr hm_pos
  have hw_polar : w ∈ InnerProductSpace.oneSidedPolar P :=
    hT_eq ▸ subset_convexHull ℝ (T : Set E) hwT
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  let ε : ℝ := r / (2 * ‖x‖)
  have hε_pos : 0 < ε := div_pos hr_pos (mul_pos zero_lt_two hxnorm)
  have hscaled_mem : (1 + ε) • x ∈ P := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hε_pos.le]
    exact (show ε * ‖x‖ = r / 2 by dsimp [ε]; field_simp [hxnorm.ne']) ▸ half_lt_self hr_pos
  have hpair := InnerProductSpace.mem_oneSidedPolar.mp hw_polar ((1 + ε) • x) hscaled_mem
  rw [real_inner_smul_left] at hpair
  linarith [mul_le_mul_of_nonneg_left hxw_ge (by linarith : 0 ≤ 1 + ε)]

/-- **Set-theoretic uniqueness of the interior lattice point**: for any `L`-reflexive polytope `P`
in a complete real inner product space `E`, `interior P ∩ L = {0}`. -/
theorem IsReflexivePolytopeIn.interior_inter_eq_singleton_zero {L : Submodule ℤ E} {P : Set E}
    (hP : IsReflexivePolytopeIn L P) :
    interior P ∩ (L : Set E) = {0} := by ext x; exact hP.mem_interior_and_mem_iff_eq_zero

end ReflexivePolytopeComplete

section ReflexivePolytopeZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Polar duality involutivity of `L`-reflexivity**: if `L` is a discrete `ℤ`-submodule in a
finite-dimensional real inner product space `E` and `P` is `L`-reflexive, then its one-sided polar
`InnerProductSpace.oneSidedPolar P` is `ZLattice.dual L`-reflexive. -/
theorem IsReflexivePolytopeIn.oneSidedPolar {L : Submodule ℤ E} [DiscreteTopology L]
    {P : Set E} (hP : IsReflexivePolytopeIn L P) :
    IsReflexivePolytopeIn (ZLattice.dual L) (InnerProductSpace.oneSidedPolar P) := by
  obtain ⟨-, h0', hbidual⟩ :=
    isPolytope_oneSidedPolar_of_zero_mem_interior hP.isPolytope hP.zero_mem_interior
  exact ⟨hP.isLatticePolytopeIn_oneSidedPolar, h0',
    by rw [ZLattice.dual_dual L, hbidual]; exact hP.isLatticePolytopeIn⟩

end ReflexivePolytopeZLattice

/-! ### 3. Equivalence with `AlgebraicGeometry.IsReflexivePolytope` on `EuclideanSpace ℝ (Fin n)` -/

section StandardEuclideanZLattice

private lemma euclidean_sum_apply {α : Type*} {n : ℕ} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∑ a ∈ s, f a) j = ∑ a ∈ s, f a j := by
  classical induction s using Finset.induction_on <;> simp_all

/-- The standard coordinate `ℤ`-lattice `ℤ^n ⊆ EuclideanSpace ℝ (Fin n)`, defined as the `ℤ`-span
of the standard orthonormal basis `EuclideanSpace.basisFun (Fin n) ℝ`. -/
noncomputable def stdEuclideanZLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))

/-- Definitional unfolding of `Convex.stdEuclideanZLattice`. -/
theorem stdEuclideanZLattice_def (n : ℕ) :
    stdEuclideanZLattice n = Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) := rfl

/-- `stdEuclideanZLattice n` is discrete in `EuclideanSpace ℝ (Fin n)`. -/
instance instDiscreteTopologyStdEuclideanZLattice (n : ℕ) :
    DiscreteTopology (stdEuclideanZLattice n) :=
  ZLattice.instDiscreteTopologySpanOrthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- `stdEuclideanZLattice n` is a full `ℤ`-lattice in `EuclideanSpace ℝ (Fin n)`. -/
instance instIsZLatticeStdEuclideanZLattice (n : ℕ) :
    IsZLattice ℝ (stdEuclideanZLattice n) where
  span_top := by rw [stdEuclideanZLattice_def]; exact IsZLattice.span_top

/-- Identification of `stdEuclideanZLattice n` with the `ℤ`-span of standard coordinate unit
vectors `EuclideanSpace.single i 1`. -/
theorem stdEuclideanZLattice_eq_span_single (n : ℕ) :
    stdEuclideanZLattice n =
      Submodule.span ℤ (Set.range fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
  rw [stdEuclideanZLattice_def,
    show ⇑(EuclideanSpace.basisFun (Fin n) ℝ) = fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ) from
      funext (EuclideanSpace.basisFun_apply (Fin n) ℝ)]

/-- The underlying set of `stdEuclideanZLattice n` coincides with the image of
`AlgebraicGeometry.intToEuclidean n`. -/
@[simp]
theorem coe_stdEuclideanZLattice (n : ℕ) :
    (stdEuclideanZLattice n : Set (EuclideanSpace ℝ (Fin n))) =
      Set.range (AlgebraicGeometry.intToEuclidean n) := by
  ext x; simp only [SetLike.mem_coe, Set.mem_range]
  let b := ZLattice.basisSpanOrthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)
  constructor
  · intro hx
    let x' : Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ)) := ⟨x, hx⟩
    refine ⟨b.repr x', ?_⟩
    have hsum := congrArg Subtype.val (b.sum_repr x')
    rw [Submodule.coe_sum] at hsum
    change (∑ i : Fin n, ((b.repr x' i • b i : _) : EuclideanSpace ℝ (Fin n))) = x at hsum
    ext j; rw [← hsum, AlgebraicGeometry.intToEuclidean_apply, euclidean_sum_apply]
    simp [b, EuclideanSpace.basisFun_apply]
  · rintro ⟨z, rfl⟩
    rw [stdEuclideanZLattice_eq_span_single, show AlgebraicGeometry.intToEuclidean n z =
        ∑ i : Fin n, z i • EuclideanSpace.single i (1 : ℝ) by
      ext j; rw [AlgebraicGeometry.intToEuclidean_apply, euclidean_sum_apply]; simp [zsmul_eq_mul]]
    exact Submodule.sum_mem _ fun i _ ↦
      (Submodule.span ℤ _).smul_mem (z i) (Submodule.subset_span ⟨i, rfl⟩)

@[grind =]
theorem mem_stdEuclideanZLattice_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ stdEuclideanZLattice n ↔ ∃ z : Fin n → ℤ, AlgebraicGeometry.intToEuclidean n z = x := by
  rw [← SetLike.mem_coe, coe_stdEuclideanZLattice, Set.mem_range]

/-- Self-duality of `stdEuclideanZLattice n`. -/
@[simp]
theorem dual_stdEuclideanZLattice (n : ℕ) :
    ZLattice.dual (stdEuclideanZLattice n) = stdEuclideanZLattice n := by
  rw [stdEuclideanZLattice_def, ZLattice.dual_span_orthonormalBasis]

/-- Equivalence between `Convex.IsLatticePolytopeIn (stdEuclideanZLattice n)` and
`AlgebraicGeometry.IsLatticePolytope` on `EuclideanSpace ℝ (Fin n)`. -/
@[simp, grind =]
theorem isLatticePolytopeIn_stdEuclideanZLattice_iff {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsLatticePolytopeIn (stdEuclideanZLattice n) P ↔ AlgebraicGeometry.IsLatticePolytope P := by
  classical
  constructor
  · rintro ⟨S, hSL, rfl⟩
    rw [coe_stdEuclideanZLattice] at hSL
    have hfin : (AlgebraicGeometry.intToEuclidean n ⁻¹' (S : Set _)).Finite :=
      S.finite_toSet.preimage (AlgebraicGeometry.intToEuclidean_injective n).injOn
    exact ⟨hfin.toFinset, by rw [AlgebraicGeometry.latticePolytope_def, hfin.coe_toFinset,
      Set.image_preimage_eq_iff.mpr hSL]⟩
  · rintro ⟨T, rfl⟩
    exact ⟨T.image (AlgebraicGeometry.intToEuclidean n),
      by rw [Finset.coe_image, coe_stdEuclideanZLattice]; exact Set.image_subset_range _ _,
      by rw [Finset.coe_image, AlgebraicGeometry.latticePolytope_def]⟩

/-- **Equivalence with Batyrev coordinate reflexivity**: on `EuclideanSpace ℝ (Fin n)`, a subset
`P` satisfies `Convex.IsReflexivePolytopeIn (stdEuclideanZLattice n) P` if and only if it satisfies
`AlgebraicGeometry.IsReflexivePolytope P`. -/
@[simp, grind =]
theorem isReflexivePolytopeIn_stdEuclideanZLattice_iff {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} :
    IsReflexivePolytopeIn (stdEuclideanZLattice n) P ↔ AlgebraicGeometry.IsReflexivePolytope P := by
  rw [isReflexivePolytopeIn_iff, AlgebraicGeometry.isReflexivePolytope_iff,
    dual_stdEuclideanZLattice, isLatticePolytopeIn_stdEuclideanZLattice_iff,
    ← isLatticePolytopeIn_stdEuclideanZLattice_iff (P := AlgebraicGeometry.batyrevPolar P),
    AlgebraicGeometry.batyrevPolar_eq_neg_oneSidedPolar, isLatticePolytopeIn_neg_iff]

end StandardEuclideanZLattice

/-! ### 4. Dual-generator half-space polar formulas and reflexivity criteria -/

section DualGeneratorHalfspace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a finite family `v : ι → E`, `0` lies in `interior {x : E | ∀ i : ι, ⟪x, v i⟫ ≤ 1}`. -/
theorem zero_mem_interior_setOf_inner_le_one [Finite ι] (v : ι → E) :
    (0 : E) ∈ interior {x : E | ∀ i : ι, ⟪x, v i⟫ ≤ 1} :=
  mem_interior.mpr ⟨⋂ i : ι, {x : E | ⟪x, v i⟫ < 1}, fun _ hx i ↦ (mem_iInter.mp hx i).le,
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_id.inner continuous_const)
      continuous_const, mem_iInter.mpr fun _ ↦ by simp⟩

/-- For a finite family `v : ι → E`, `0` lies in `interior {x : E | ∀ i : ι, |⟪x, v i⟫| ≤ 1}`. -/
theorem zero_mem_interior_setOf_abs_inner_le_one [Finite ι] (v : ι → E) :
    (0 : E) ∈ interior {x : E | ∀ i : ι, |⟪x, v i⟫| ≤ 1} :=
  mem_interior.mpr ⟨⋂ i : ι, {x : E | |⟪x, v i⟫| < 1}, fun _ hx i ↦ (mem_iInter.mp hx i).le,
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (continuous_id.inner continuous_const).abs
      continuous_const, mem_iInter.mpr fun _ ↦ by simp⟩

section CompleteSpace

variable [CompleteSpace E]

/-- **One-sided half-space polar formula**: for any finite family `v : ι → E` in a complete real
inner product space `E`,
`oneSidedPolar {x | ∀ i, ⟪x, v i⟫ ≤ 1} = convexHull ℝ (insert 0 (range v))`. -/
theorem oneSidedPolar_setOf_inner_le_one [Finite ι] (v : ι → E) :
    InnerProductSpace.oneSidedPolar {x : E | ∀ i : ι, ⟪x, v i⟫ ≤ 1} =
      convexHull ℝ (insert (0 : E) (Set.range v)) := by
  let Q : Set E := convexHull ℝ (insert (0 : E) (Set.range v))
  have hQ_closed : IsClosed Q :=
    (((Set.finite_range v).insert (0 : E)).isCompact_convexHull ℝ).isClosed
  have h0Q : (0 : E) ∈ Q := subset_convexHull ℝ _ (Set.mem_insert (0 : E) _)
  have hpolarQ : InnerProductSpace.oneSidedPolar Q = {x : E | ∀ i : ι, ⟪x, v i⟫ ≤ 1} := by
    dsimp [Q]
    rw [InnerProductSpace.oneSidedPolar_convexHull, InnerProductSpace.oneSidedPolar_insert_zero]
    ext x; simp only [InnerProductSpace.mem_oneSidedPolar, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, Set.mem_ofPred_eq, real_inner_comm]
  rw [← hpolarQ, InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex hQ_closed
    (convex_convexHull ℝ _) h0Q]

/-- **Symmetric slab polar formula**: for any finite family `v : ι → E` in a complete real inner
product space `E`, `oneSidedPolar {x | ∀ i, |⟪x, v i⟫| ≤ 1}` equals
`convexHull ℝ (insert 0 (Set.range v ∪ -Set.range v))`. -/
theorem oneSidedPolar_setOf_abs_inner_le_one [Finite ι] (v : ι → E) :
    InnerProductSpace.oneSidedPolar {x : E | ∀ i : ι, |⟪x, v i⟫| ≤ 1} =
      convexHull ℝ (insert (0 : E) (Set.range v ∪ -Set.range v)) := by
  let w : ι ⊕ ι → E := Sum.elim v (-v)
  have hset : {x : E | ∀ i : ι, |⟪x, v i⟫| ≤ 1} = {x : E | ∀ j : ι ⊕ ι, ⟪x, w j⟫ ≤ 1} := by
    ext x; simp only [Set.mem_ofPred_eq, Sum.forall, w, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      inner_neg_right, abs_le]
    exact ⟨fun hx ↦ ⟨fun i ↦ (hx i).2, fun i ↦ by linarith [(hx i).1]⟩,
      fun ⟨hpos, hneg⟩ i ↦ ⟨by linarith [hneg i], hpos i⟩⟩
  have hrange : Set.range w = Set.range v ∪ -Set.range v := by
    ext y; simp only [Set.mem_range, Sum.exists, w, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      Set.mem_union, Set.mem_neg]
    exact or_congr_right (exists_congr fun _ ↦ neg_eq_iff_eq_neg)
  rw [hset, oneSidedPolar_setOf_inner_le_one w, hrange]

/-- When `ι` is nonempty, `oneSidedPolar {x | ∀ i, |⟪x, v i⟫| ≤ 1}` equals
`convexHull ℝ (Set.range v ∪ -Set.range v)`. -/
theorem oneSidedPolar_setOf_abs_inner_le_one_of_nonempty [Finite ι] [Nonempty ι] (v : ι → E) :
    InnerProductSpace.oneSidedPolar {x : E | ∀ i : ι, |⟪x, v i⟫| ≤ 1} =
      convexHull ℝ (Set.range v ∪ -Set.range v) := by
  rw [oneSidedPolar_setOf_abs_inner_le_one]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h0 : (0 : E) ∈ convexHull ℝ (Set.range v ∪ -Set.range v) := by
    simpa [← smul_add] using (convex_convexHull ℝ (Set.range v ∪ -Set.range v))
      (subset_convexHull ℝ _ (Or.inl ⟨i₀, rfl⟩))
      (subset_convexHull ℝ _ (Or.inr (Set.neg_mem_neg.mpr ⟨i₀, rfl⟩)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  exact Subset.antisymm (convexHull_min (Set.insert_subset h0 (subset_convexHull ℝ _))
    (convex_convexHull ℝ _)) (convexHull_mono (Set.subset_insert _ _))

/-- **One-sided dual-generator reflexivity criterion**: if an `L`-lattice polytope `P` in a
complete real inner product space `E` is cut out by finitely many inequalities `⟪x, v i⟫ ≤ 1` with
`v i ∈ ZLattice.dual L`, then `P` is `L`-reflexive. -/
theorem isReflexivePolytopeIn_of_eq_setOf_inner_le_one [Finite ι] {L : Submodule ℤ E}
    {P : Set E} {v : ι → E} (hP_lat : IsLatticePolytopeIn L P)
    (hv : ∀ i : ι, v i ∈ ZLattice.dual L) (hP_eq : P = {x : E | ∀ i : ι, ⟪x, v i⟫ ≤ 1}) :
    IsReflexivePolytopeIn L P := by
  classical
  cases nonempty_fintype ι
  refine ⟨hP_lat, hP_eq ▸ zero_mem_interior_setOf_inner_le_one v,
    insert 0 (Finset.univ.image v), ?_, ?_⟩
  · rw [Finset.coe_insert, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rintro _ (rfl | ⟨i, rfl⟩); exacts [(ZLattice.dual L).zero_mem, hv i]
  · rw [hP_eq, oneSidedPolar_setOf_inner_le_one, Finset.coe_insert, Finset.coe_image,
      Finset.coe_univ, Set.image_univ]

/-- **Symmetric dual-generator reflexivity criterion**: if an `L`-lattice polytope `P` in a
complete real inner product space `E` is cut out by finitely many symmetric slab inequalities
`|⟪x, v i⟫| ≤ 1` with `v i ∈ ZLattice.dual L`, then `P` is `L`-reflexive. -/
theorem isReflexivePolytopeIn_of_eq_setOf_abs_inner_le_one [Finite ι] {L : Submodule ℤ E}
    {P : Set E} {v : ι → E} (hP_lat : IsLatticePolytopeIn L P)
    (hv : ∀ i : ι, v i ∈ ZLattice.dual L) (hP_eq : P = {x : E | ∀ i : ι, |⟪x, v i⟫| ≤ 1}) :
    IsReflexivePolytopeIn L P := by
  refine isReflexivePolytopeIn_of_eq_setOf_inner_le_one (v := Sum.elim v (-v)) hP_lat
    (Sum.rec hv fun i ↦ (ZLattice.dual L).neg_mem (hv i)) (hP_eq.trans ?_)
  ext x; simp only [Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
    inner_neg_right, abs_le]
  exact ⟨fun hx ↦ ⟨fun i ↦ (hx i).2, fun i ↦ by linarith [(hx i).1]⟩,
    fun ⟨hpos, hneg⟩ i ↦ ⟨by linarith [hneg i], hpos i⟩⟩

end CompleteSpace

end DualGeneratorHalfspace

/-! ### 5. Facet–dual-vertex correspondence and opposite-facet bijection -/

section FacetDualVertexHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma dualFace_singleton_eq_inter {P : Set E} (y : E) :
    dualFace P {y} = P ∩ {x : E | ⟪x, y⟫ = 1} := by
  ext x; simp [mem_dualFace_iff, real_inner_comm]

private lemma mem_oneSidedPolar_of_isFace_inter_inner_eq_one {P : Set E}
    (hconv : Convex ℝ P) (h0 : (0 : E) ∈ P) {u : E}
    (hface : IsFace P (P ∩ {x : E | ⟪x, u⟫ = 1})) :
    u ∈ InnerProductSpace.oneSidedPolar P := by
  rw [InnerProductSpace.mem_oneSidedPolar]; intro z hz; by_contra hnot
  have hgt : 1 < ⟪z, u⟫ := not_le.mp hnot
  have hpos : 0 < ⟪z, u⟫ := zero_lt_one.trans hgt
  let t : ℝ := (⟪z, u⟫)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hpos
  have ht_lt : t < 1 := inv_lt_one_of_one_lt₀ hgt
  have hxP : t • z ∈ P := by
    simpa using hconv h0 hz (sub_nonneg.mpr ht_lt.le) ht_pos.le (sub_add_cancel 1 t)
  have hxF : t • z ∈ P ∩ {w : E | ⟪w, u⟫ = 1} :=
    ⟨hxP, by dsimp [t]; rw [real_inner_smul_left, inv_mul_cancel₀ hpos.ne']⟩
  have h01 : ⟪(0 : E), u⟫ = 1 := (hface.isExtreme.left_mem_of_mem_openSegment h0 hz hxF
    ⟨1 - t, t, sub_pos.mpr ht_lt, ht_pos, sub_add_cancel 1 t, by simp⟩).2
  simp at h01

private lemma zero_notMem_extremePoints_of_zero_mem_interior [Nontrivial E] {Q : Set E}
    (h0 : (0 : E) ∈ interior Q) : (0 : E) ∉ Q.extremePoints ℝ := by
  intro h0_ext
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : E) h0
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let t : ℝ := r / (2 * (‖w‖ + 1))
  have ht : 0 < t := div_pos hr (by positivity)
  have hw1 : t • w ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖w‖ + 1))]
    nlinarith [norm_nonneg w]
  have hw2 : -(t • w) ∈ Metric.ball (0 : E) r := by
    rwa [Metric.mem_ball, dist_zero_right, norm_neg, ← dist_zero_right, ← Metric.mem_ball]
  have heq0 : t • w = 0 := h0_ext.2 (interior_subset (hball hw1)) (interior_subset (hball hw2))
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  exact hw ((smul_eq_zero.mp heq0).resolve_left ht.ne')

private lemma neg_inter_inner_eq_one_of_neg_eq {P : Set E} (hsymm : -P = P) (u : E) :
    -(P ∩ {x : E | ⟪x, u⟫ = 1}) = P ∩ {x : E | ⟪x, -u⟫ = 1} := by
  ext x; simp only [Set.mem_neg, Set.mem_inter_iff, Set.mem_ofPred_eq]
  exact and_congr (by rw [← Set.mem_neg, hsymm]) (by rw [inner_neg_left, inner_neg_right])

private lemma isFacet_neg_of_neg_eq {P F : Set E} (hsymm : -P = P) (hF : IsFacet P F) :
    IsFacet P (-F) := by
  have himg :=
    (isFacet_image_linearIsometryEquiv (LinearIsometryEquiv.neg ℝ (E := E)) P F).mpr hF
  simpa [Set.image_neg_eq_neg, hsymm] using himg

end FacetDualVertexHelpers

section FacetDualVertex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma mem_extremePoints_polar_of_isFacet_inter_inner_eq_one {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) {u : E}
    (hfac : IsFacet P (P ∩ {x : E | ⟪x, u⟫ = 1})) :
    u ∈ (InnerProductSpace.oneSidedPolar P).extremePoints ℝ := by
  have huP' : u ∈ InnerProductSpace.oneSidedPolar P :=
    mem_oneSidedPolar_of_isFace_inter_inner_eq_one hP.convex (interior_subset h0) hfac.isFace
  obtain ⟨y, hy_ext, hy_df⟩ :=
    exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hfac
  have hu_df : u ∈ dualFace (InnerProductSpace.oneSidedPolar P) (P ∩ {x : E | ⟪x, u⟫ = 1}) :=
    ⟨huP', fun _ hx ↦ hx.2⟩
  rw [hy_df, mem_singleton_iff] at hu_df
  exact hu_df ▸ hy_ext

/-- **Facet–dual-vertex characterization**: for a convex polytope `P` with `0 ∈ interior P` in a
nontrivial finite-dimensional real inner product space `E`, `P ∩ {x | ⟪x, u⟫ = 1}` is a facet of
`P` if and only if `u` is an extreme point of `InnerProductSpace.oneSidedPolar P`. -/
theorem isFacet_inter_inner_eq_one_iff_mem_extremePoints_polar [Nontrivial E] {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) {u : E} :
    IsFacet P (P ∩ {x : E | ⟪x, u⟫ = 1}) ↔
      u ∈ (InnerProductSpace.oneSidedPolar P).extremePoints ℝ := by
  refine ⟨mem_extremePoints_polar_of_isFacet_inter_inner_eq_one hP h0, fun hu_ext ↦ ?_⟩
  obtain ⟨hP'_poly, h0', hbidual⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  have h := isFacet_dualFace_singleton_of_mem_extremePoints hP'_poly h0' hu_ext
  rwa [hbidual, dualFace_singleton_eq_inter] at h

/-- Every facet `F` of a convex polytope `P` with `0 ∈ interior P` is cut out as
`F = P ∩ {x | ⟪x, y⟫ = 1}` by a unique extreme point `y` of `InnerProductSpace.oneSidedPolar P`. -/
theorem existsUnique_mem_extremePoints_polar_of_isFacet {P F : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (hF : IsFacet P F) :
    ∃! y : E, y ∈ (InnerProductSpace.oneSidedPolar P).extremePoints ℝ ∧
      F = P ∩ {x : E | ⟪x, y⟫ = 1} := by
  obtain ⟨y, hy_ext, hy_df⟩ :=
    exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hF
  have hF_eq : F = P ∩ {x : E | ⟪x, y⟫ = 1} := by
    rw [← dualFace_singleton_eq_inter, ← hy_df,
      dualFace_dualFace_of_zero_mem_interior hP h0 hF.isFace]
  refine ⟨y, ⟨hy_ext, hF_eq⟩, fun z ⟨hz_ext, hz_eq⟩ ↦ ?_⟩
  have hz_df : z ∈ dualFace (InnerProductSpace.oneSidedPolar P) F :=
    ⟨hz_ext.1, fun x hx ↦ (hz_eq ▸ hx).2⟩
  rwa [hy_df, mem_singleton_iff] at hz_df

/-- **Canonical equivalence between polar extreme points and facets**: for a convex polytope `P`
with `0 ∈ interior P` in a nontrivial finite-dimensional real inner product space `E`, sending
`y ∈ (InnerProductSpace.oneSidedPolar P).extremePoints ℝ` to `P ∩ {x | ⟪x, y⟫ = 1}` is a bijection
onto the facets of `P`. -/
noncomputable def polarExtremePointsEquivFacets [Nontrivial E] {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    (InnerProductSpace.oneSidedPolar P).extremePoints ℝ ≃ {F : Set E // IsFacet P F} where
  toFun y := ⟨P ∩ {x : E | ⟪x, (y : E)⟫ = 1},
    (isFacet_inter_inner_eq_one_iff_mem_extremePoints_polar hP h0).mpr y.2⟩
  invFun F := ⟨(existsUnique_mem_extremePoints_polar_of_isFacet hP h0 F.2).choose,
    (existsUnique_mem_extremePoints_polar_of_isFacet hP h0 F.2).choose_spec.1.1⟩
  left_inv y := Subtype.ext <|
    ((existsUnique_mem_extremePoints_polar_of_isFacet hP h0
      ((isFacet_inter_inner_eq_one_iff_mem_extremePoints_polar hP h0).mpr y.2)).choose_spec.2
      (y : E) ⟨y.2, rfl⟩).symm
  right_inv F := Subtype.ext
    (existsUnique_mem_extremePoints_polar_of_isFacet hP h0 F.2).choose_spec.1.2.symm

@[simp]
theorem polarExtremePointsEquivFacets_apply [Nontrivial E] {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P)
    (y : (InnerProductSpace.oneSidedPolar P).extremePoints ℝ) :
    (polarExtremePointsEquivFacets hP h0 y : Set E) = P ∩ {x : E | ⟪x, (y : E)⟫ = 1} := rfl

private lemma dualFace_eq_singleton_of_isFacet_inter {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) {u : E}
    (hfac : IsFacet P (P ∩ {x : E | ⟪x, u⟫ = 1})) :
    dualFace (InnerProductSpace.oneSidedPolar P) (P ∩ {x : E | ⟪x, u⟫ = 1}) = {u} := by
  have huP' : u ∈ InnerProductSpace.oneSidedPolar P :=
    mem_oneSidedPolar_of_isFace_inter_inner_eq_one hP.convex (interior_subset h0) hfac.isFace
  obtain ⟨y', -, hy'_df⟩ := exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hP h0 hfac
  have hu_mem : u ∈ dualFace (InnerProductSpace.oneSidedPolar P) (P ∩ {x : E | ⟪x, u⟫ = 1}) :=
    ⟨huP', fun _ hx ↦ hx.2⟩
  rw [hy'_df] at hu_mem ⊢; rw [mem_singleton_iff.mp hu_mem]

/-- The dual face of the facet corresponding to a polar vertex `F` is the singleton `{y}`. -/
theorem dualFace_polarExtremePointsEquivFacets_symm [Nontrivial E] {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (F : {F : Set E // IsFacet P F}) :
    dualFace (InnerProductSpace.oneSidedPolar P) (F : Set E) =
      {((polarExtremePointsEquivFacets hP h0).symm F : E)} := by
  let y := (polarExtremePointsEquivFacets hP h0).symm F
  have hFeq : (F : Set E) = P ∩ {x : E | ⟪x, (y : E)⟫ = 1} :=
    (congrArg Subtype.val ((polarExtremePointsEquivFacets hP h0).apply_symm_apply F)).symm
  rw [hFeq]; exact dualFace_eq_singleton_of_isFacet_inter hP h0 (hFeq ▸ F.2)

/-- Cardinality equality between facets of `P` and extreme points of `P°`. -/
theorem ncard_isFacet_eq_ncard_extremePoints_oneSidedPolar [Nontrivial E] {P : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) :
    {F : Set E | IsFacet P F}.ncard =
      ((InnerProductSpace.oneSidedPolar P).extremePoints ℝ).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (polarExtremePointsEquivFacets hP h0).symm

/-- When a polytope `P = {x | ∀ i, |⟪x, v i⟫| ≤ 1}` in a nontrivial space has non-redundant
defining inequalities (each `P ∩ {x | ⟪x, v i⟫ = 1}` is a facet of `P`), the extreme points of
`InnerProductSpace.oneSidedPolar P` are precisely `Set.range v ∪ -Set.range v`. -/
theorem extremePoints_oneSidedPolar_eq_range_union_neg {ι : Type*} [Finite ι] [Nontrivial E]
    {P : Set E} {v : ι → E} (hP : IsPolytope P)
    (hP_eq : P = {x : E | ∀ i : ι, |⟪x, v i⟫| ≤ 1})
    (hfac : ∀ i : ι, IsFacet P (P ∩ {x : E | ⟪x, v i⟫ = 1})) :
    (InnerProductSpace.oneSidedPolar P).extremePoints ℝ = Set.range v ∪ -Set.range v := by
  have h0 : (0 : E) ∈ interior P := hP_eq ▸ zero_mem_interior_setOf_abs_inner_le_one v
  obtain ⟨-, h0', -⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hP h0
  have hsymm : -P = P := by rw [hP_eq]; ext x; simp [inner_neg_left]
  refine Subset.antisymm (fun y hy ↦ ?_) ?_
  · have hy_sub : y ∈ insert (0 : E) (Set.range v ∪ -Set.range v) :=
      extremePoints_convexHull_subset
        (by rwa [← oneSidedPolar_setOf_abs_inner_le_one v, ← hP_eq] : y ∈ _)
    exact hy_sub.resolve_left fun h0y ↦
      zero_notMem_extremePoints_of_zero_mem_interior h0' (h0y ▸ hy)
  · rintro y (⟨i, rfl⟩ | hy_neg)
    · exact (isFacet_inter_inner_eq_one_iff_mem_extremePoints_polar hP h0).mp (hfac i)
    · obtain ⟨i, hi⟩ := Set.mem_neg.mp hy_neg
      rw [neg_eq_iff_eq_neg.mp hi.symm]
      refine (isFacet_inter_inner_eq_one_iff_mem_extremePoints_polar hP h0).mp ?_
      rw [← neg_inter_inner_eq_one_of_neg_eq hsymm]; exact isFacet_neg_of_neg_eq hsymm (hfac i)

private lemma exists_extremePoint_and_biUnion_dualFace_pair {P F : Set E}
    (hP : IsPolytope P) (h0 : (0 : E) ∈ interior P) (hsymm : -P = P) (hF : IsFacet P F) :
    ∃ y ∈ (InnerProductSpace.oneSidedPolar P).extremePoints ℝ,
      F = P ∩ {x : E | ⟪x, y⟫ = 1} ∧ -F = P ∩ {x : E | ⟪x, -y⟫ = 1} ∧
        (⋃ G ∈ ({F, -F} : Set (Set E)), dualFace (InnerProductSpace.oneSidedPolar P) G) =
          {y, -y} := by
  obtain ⟨y, ⟨hy_ext, hF_eq⟩, -⟩ := existsUnique_mem_extremePoints_polar_of_isFacet hP h0 hF
  have hF_neg : -F = P ∩ {x : E | ⟪x, -y⟫ = 1} := by
    rw [hF_eq, neg_inter_inner_eq_one_of_neg_eq hsymm]
  have h_pos := hF_eq ▸ dualFace_eq_singleton_of_isFacet_inter hP h0 (hF_eq ▸ hF)
  have h_neg := hF_neg ▸ dualFace_eq_singleton_of_isFacet_inter hP h0
    (hF_neg ▸ isFacet_neg_of_neg_eq hsymm hF)
  exact ⟨y, hy_ext, hF_eq, hF_neg, by rw [Set.biUnion_pair, h_pos, h_neg, Set.singleton_union]⟩

/-- **Canonical choice-free bijection between sign pairs `{v i, -v i}` and opposite-facet pairs
`{F, -F}`**: if `P = {x | ∀ i, |⟪x, v i⟫| ≤ 1}` is a convex polytope whose defining inequalities
cut out facets `P ∩ {x | ⟪x, v i⟫ = 1}`, then `pair ↦ (fun u ↦ P ∩ {x | ⟪x, u⟫ = 1}) '' pair` is a
bijection from `{pair : Set E // ∃ i, pair = {v i, -v i}}` onto
`{pair : Set (Set E) // ∃ F, IsFacet P F ∧ pair = {F, -F}}`, with explicit inverse
`fpair ↦ ⋃ F ∈ fpair, dualFace (InnerProductSpace.oneSidedPolar P) F`. -/
noncomputable def signPairEquivOppositeFacets {ι : Type*} [Finite ι]
    {P : Set E} {v : ι → E} (hP : IsPolytope P)
    (hP_eq : P = {x : E | ∀ i : ι, |⟪x, v i⟫| ≤ 1})
    (hfac : ∀ i : ι, IsFacet P (P ∩ {x : E | ⟪x, v i⟫ = 1})) :
    {pair : Set E // ∃ i : ι, pair = {v i, -v i}} ≃
      {pair : Set (Set E) // ∃ F : Set E, IsFacet P F ∧ pair = {F, -F}} where
  toFun p := ⟨(fun u : E ↦ P ∩ {x : E | ⟪x, u⟫ = 1}) '' p.1, by
    obtain ⟨i, hp⟩ := p.2
    have hsymm : -P = P := by rw [hP_eq]; ext x; simp [inner_neg_left]
    exact ⟨P ∩ {x : E | ⟪x, v i⟫ = 1}, hfac i,
      by rw [hp, Set.image_pair, neg_inter_inner_eq_one_of_neg_eq hsymm]⟩⟩
  invFun q := ⟨⋃ F ∈ q.1, dualFace (InnerProductSpace.oneSidedPolar P) F, by
    obtain ⟨F, hF, hq⟩ := q.2
    have hN : Nontrivial E := by
      by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
      have hdim := hF.finrank_vectorSpan
      have h0P : Module.finrank ℝ (vectorSpan ℝ P) = 0 := Submodule.finrank_eq_zero.mpr (by
        rw [eq_bot_iff]; intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
      omega
    have h0 : (0 : E) ∈ interior P := hP_eq ▸ zero_mem_interior_setOf_abs_inner_le_one v
    have hsymm : -P = P := by rw [hP_eq]; ext x; simp [inner_neg_left]
    obtain ⟨y, hy_ext, -, -, h_u⟩ := exists_extremePoint_and_biUnion_dualFace_pair hP h0 hsymm hF
    rw [hq, h_u]
    have hy_range : y ∈ Set.range v ∪ -Set.range v := by
      rwa [← extremePoints_oneSidedPolar_eq_range_union_neg hP hP_eq hfac]
    rcases hy_range with ⟨i, rfl⟩ | hy_neg
    · exact ⟨i, rfl⟩
    · obtain ⟨i, hi⟩ := Set.mem_neg.mp hy_neg
      exact ⟨i, by rw [neg_eq_iff_eq_neg.mp hi.symm, neg_neg, Set.pair_comm]⟩⟩
  left_inv p := by
    apply Subtype.ext; obtain ⟨i, hp⟩ := p.2
    have h0 : (0 : E) ∈ interior P := hP_eq ▸ zero_mem_interior_setOf_abs_inner_le_one v
    have hsymm : -P = P := by rw [hP_eq]; ext x; simp [inner_neg_left]
    have hfac_neg : IsFacet P (P ∩ {x : E | ⟪x, -v i⟫ = 1}) := by
      rw [← neg_inter_inner_eq_one_of_neg_eq hsymm]; exact isFacet_neg_of_neg_eq hsymm (hfac i)
    dsimp only; rw [hp, Set.image_pair, Set.biUnion_pair,
      dualFace_eq_singleton_of_isFacet_inter hP h0 (hfac i),
      dualFace_eq_singleton_of_isFacet_inter hP h0 hfac_neg, Set.singleton_union]
  right_inv q := by
    apply Subtype.ext; obtain ⟨F, hF, hq⟩ := q.2
    have h0 : (0 : E) ∈ interior P := hP_eq ▸ zero_mem_interior_setOf_abs_inner_le_one v
    have hsymm : -P = P := by rw [hP_eq]; ext x; simp [inner_neg_left]
    obtain ⟨y, -, hF_eq, hF_neg, h_u⟩ :=
      exists_extremePoint_and_biUnion_dualFace_pair hP h0 hsymm hF
    dsimp only; rw [hq, h_u, Set.image_pair, ← hF_eq, ← hF_neg]

@[simp]
theorem signPairEquivOppositeFacets_apply {ι : Type*} [Finite ι]
    {P : Set E} {v : ι → E} (hP : IsPolytope P)
    (hP_eq : P = {x : E | ∀ i : ι, |⟪x, v i⟫| ≤ 1})
    (hfac : ∀ i : ι, IsFacet P (P ∩ {x : E | ⟪x, v i⟫ = 1}))
    (p : {pair : Set E // ∃ i : ι, pair = {v i, -v i}}) :
    (signPairEquivOppositeFacets hP hP_eq hfac p : Set (Set E)) =
      (fun u : E ↦ P ∩ {x : E | ⟪x, u⟫ = 1}) '' p.1 := rfl

@[simp]
theorem signPairEquivOppositeFacets_symm_apply {ι : Type*} [Finite ι]
    {P : Set E} {v : ι → E} (hP : IsPolytope P)
    (hP_eq : P = {x : E | ∀ i : ι, |⟪x, v i⟫| ≤ 1})
    (hfac : ∀ i : ι, IsFacet P (P ∩ {x : E | ⟪x, v i⟫ = 1}))
    (q : {pair : Set (Set E) // ∃ F : Set E, IsFacet P F ∧ pair = {F, -F}}) :
    ((signPairEquivOppositeFacets hP hP_eq hfac).symm q : Set E) =
      ⋃ F ∈ q.1, dualFace (InnerProductSpace.oneSidedPolar P) F := rfl

/-- Exact equality between the number of unordered opposite-facet pairs `{F, -F}` of `P` and the
number of sign-equivalence pairs `{v i, -v i}`. -/
theorem ncard_oppositeFacets_eq_ncard_signPairs {ι : Type*} [Finite ι]
    {P : Set E} {v : ι → E} (hP : IsPolytope P)
    (hP_eq : P = {x : E | ∀ i : ι, |⟪x, v i⟫| ≤ 1})
    (hfac : ∀ i : ι, IsFacet P (P ∩ {x : E | ⟪x, v i⟫ = 1})) :
    {pair : Set (Set E) | ∃ F : Set E, IsFacet P F ∧ pair = {F, -F}}.ncard =
      {pair : Set E | ∃ i : ι, pair = {v i, -v i}}.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (signPairEquivOppositeFacets hP hP_eq hfac).symm

end FacetDualVertex

/-! ### 6. Centrally symmetric `[-1, 1]`-cube zonotopes and exposed-face central symmetry -/

private lemma image_sub_eq_neg_vadd {E : Type*} [AddCommGroup E] (a : E) (A : Set E) :
    (fun x : E ↦ x - a) '' A = (-a) +ᵥ A := by
  ext x; simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by rw [← hyx, sub_eq_add_neg, add_comm]⟩,
    fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, by rw [← hyx, sub_eq_add_neg, add_comm]⟩⟩

section SymmZonotopeModule

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **centrally symmetric zonotope**
`symmZonotope s v = {∑ i ∈ s, c i • v i | ∀ i ∈ s, c i ∈ [-1, 1]}` generated by `v : ι → E`
over `s : Finset ι`. -/
def symmZonotope (s : Finset ι) (v : ι → E) : Set E :=
  {x : E | ∃ c : ι → ℝ, (∀ i ∈ s, c i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∑ i ∈ s, c i • v i = x}

/-- Definitional unfolding of `Convex.symmZonotope`. -/
theorem symmZonotope_def (s : Finset ι) (v : ι → E) :
    symmZonotope s v =
      {x : E | ∃ c : ι → ℝ, (∀ i ∈ s, c i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∑ i ∈ s, c i • v i = x} := rfl

@[grind =]
theorem mem_symmZonotope_iff {s : Finset ι} {v : ι → E} {x : E} :
    x ∈ symmZonotope s v ↔
      ∃ c : ι → ℝ, (∀ i ∈ s, c i ∈ Set.Icc (-1 : ℝ) 1) ∧ ∑ i ∈ s, c i • v i = x := Iff.rfl

/-- A subset `Z ⊆ E` is a **symmetric zonotope** if `Z = symmZonotope Finset.univ v` for some
finite tuple `v : Fin k → E` (equivalently, `Z` is a linear projection of a standard cube
`[-1, 1]^k`). -/
def IsSymmZonotope (Z : Set E) : Prop :=
  ∃ (k : ℕ) (v : Fin k → E), symmZonotope Finset.univ v = Z

/-- Definitional unfolding of `Convex.IsSymmZonotope`. -/
theorem isSymmZonotope_def (Z : Set E) :
    IsSymmZonotope Z = ∃ (k : ℕ) (v : Fin k → E), symmZonotope Finset.univ v = Z := rfl

@[grind =]
theorem isSymmZonotope_iff {Z : Set E} :
    IsSymmZonotope Z ↔ ∃ (k : ℕ) (v : Fin k → E), symmZonotope Finset.univ v = Z := Iff.rfl

/-- The origin `0` belongs to every symmetric zonotope `symmZonotope s v`. -/
theorem zero_mem_symmZonotope (s : Finset ι) (v : ι → E) : (0 : E) ∈ symmZonotope s v :=
  ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, by simp⟩

/-- Negation invariance of `symmZonotope s v`: `-x ∈ symmZonotope s v ↔ x ∈ symmZonotope s v`. -/
@[simp, grind =]
theorem neg_mem_symmZonotope_iff {s : Finset ι} {v : ι → E} {x : E} :
    -x ∈ symmZonotope s v ↔ x ∈ symmZonotope s v := by
  have haux {y : E} (hy : y ∈ symmZonotope s v) : -y ∈ symmZonotope s v := by
    obtain ⟨c, hc, rfl⟩ := hy
    refine ⟨-c, fun i hi ↦ ?_, by simp [neg_smul, Finset.sum_neg_distrib]⟩
    obtain ⟨h1, h2⟩ := hc i hi; exact ⟨by simp; linarith, by simp; linarith⟩
  exact ⟨fun h ↦ neg_neg x ▸ haux h, haux⟩

/-- Set-level origin symmetry `-symmZonotope s v = symmZonotope s v`. -/
@[simp]
theorem neg_symmZonotope (s : Finset ι) (v : ι → E) : -symmZonotope s v = symmZonotope s v := by
  ext x; exact neg_mem_symmZonotope_iff

/-- **Translation bridge from `[0, 1]`-zonotopes to `[-1, 1]`-zonotopes**: `symmZonotope s v` is
the translate of `zonotope s (fun i ↦ 2 • v i)` by `-∑ i ∈ s, v i`. -/
theorem symmZonotope_eq_translate_zonotope (s : Finset ι) (v : ι → E) :
    symmZonotope s v = (fun x ↦ x - ∑ i ∈ s, v i) '' zonotope s (fun i ↦ (2 : ℝ) • v i) := by
  ext x; simp only [mem_symmZonotope_iff, Set.mem_image, mem_zonotope_iff, Set.mem_Icc]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨∑ i ∈ s, ((c i + 1) / 2) • ((2 : ℝ) • v i),
      ⟨fun i ↦ (c i + 1) / 2, fun i hi ↦ ⟨by linarith [(hc i hi).1], by linarith [(hc i hi).2]⟩,
        rfl⟩, ?_⟩
    rw [show ∑ i ∈ s, ((c i + 1) / 2) • ((2 : ℝ) • v i) =
        (∑ i ∈ s, c i • v i) + ∑ i ∈ s, v i by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_smul, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), add_smul, one_smul],
      add_sub_cancel_right]
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨fun i ↦ 2 * t i - 1,
      fun i hi ↦ ⟨by linarith [(ht i hi).1], by linarith [(ht i hi).2]⟩, ?_⟩
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_smul, one_smul, smul_smul, mul_comm (t i) 2]

/-- **Converse translation bridge**: translating `zonotope s u` by `-(1 / 2) • ∑ i ∈ s, u i` yields
`symmZonotope s (fun i ↦ (1 / 2) • u i)`. -/
theorem translate_zonotope_eq_symmZonotope (s : Finset ι) (u : ι → E) :
    (fun x ↦ x - (1 / 2 : ℝ) • ∑ i ∈ s, u i) '' zonotope s u =
      symmZonotope s (fun i ↦ (1 / 2 : ℝ) • u i) := by
  rw [symmZonotope_eq_translate_zonotope, ← Finset.smul_sum,
    show (fun i : ι ↦ (2 : ℝ) • ((1 / 2 : ℝ) • u i)) = u from by ext i; rw [smul_smul]; norm_num]

/-- Expressing `zonotope s u` as a translate of `symmZonotope s (fun i ↦ (1 / 2) • u i)`. -/
theorem zonotope_eq_translate_symmZonotope (s : Finset ι) (u : ι → E) :
    zonotope s u =
      (fun x ↦ x + (1 / 2 : ℝ) • ∑ i ∈ s, u i) '' symmZonotope s (fun i ↦ (1 / 2 : ℝ) • u i) := by
  rw [← translate_zonotope_eq_symmZonotope]; ext x; simp only [Set.mem_image]
  exact ⟨fun hx ↦ ⟨x - (1 / 2 : ℝ) • ∑ i ∈ s, u i, ⟨x, hx, rfl⟩, sub_add_cancel _ _⟩,
    fun ⟨_, ⟨y, hy, rfl⟩, hxy⟩ ↦ by rw [sub_add_cancel] at hxy; exact hxy ▸ hy⟩

/-- Every symmetric zonotope `symmZonotope s v` is a convex polytope. -/
theorem isPolytope_symmZonotope (s : Finset ι) (v : ι → E) : IsPolytope (symmZonotope s v) := by
  rw [symmZonotope_eq_translate_zonotope,
    show (fun x : E ↦ x - ∑ i ∈ s, v i) = fun x ↦ x + -∑ i ∈ s, v i from
      funext fun x ↦ sub_eq_add_neg x _]
  exact (isPolytope_zonotope s (fun i ↦ (2 : ℝ) • v i)).translate (-∑ i ∈ s, v i)

/-- Every symmetric zonotope `symmZonotope s v` is convex over `ℝ`. -/
theorem convex_symmZonotope (s : Finset ι) (v : ι → E) : Convex ℝ (symmZonotope s v) :=
  (isPolytope_symmZonotope s v).convex

/-- Covariance of `symmZonotope` under `ℝ`-linear maps. -/
theorem image_linearMap_symmZonotope {F : Type*} [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F)
    (s : Finset ι) (v : ι → E) :
    f '' symmZonotope s v = symmZonotope s (f ∘ v) := by
  ext y; simp only [Set.mem_image, mem_symmZonotope_iff, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, by rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (f.map_smul _ _).symm⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨∑ i ∈ s, c i • v i, ⟨c, hc, rfl⟩,
      by rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ f.map_smul _ _⟩

/-- **Linear cube-projection identity**: the image of `{x : ι → ℝ | ∀ i, |x i| ≤ 1}` under any
`ℝ`-linear map `f : (ι → ℝ) →ₗ[ℝ] E` equals
`symmZonotope Finset.univ (fun i ↦ f (Pi.single i 1))`. -/
theorem image_linearMap_cube_eq_symmZonotope [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →ₗ[ℝ] E) :
    f '' {x : ι → ℝ | ∀ i : ι, |x i| ≤ 1} =
      symmZonotope Finset.univ (fun i : ι ↦ f (Pi.single i 1)) := by
  ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, mem_symmZonotope_iff, Finset.mem_univ,
    forall_true_left, Set.mem_Icc, abs_le]
  have hc_sum (c : ι → ℝ) : f c = ∑ i : ι, c i • f (Pi.single i 1) := by
    conv_lhs => rw [show c = ∑ i : ι, c i • Pi.single i (1 : ℝ) from by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ f.map_smul (c i) (Pi.single i 1)
  exact ⟨fun ⟨c, hc, hy⟩ ↦ ⟨c, hc, (hc_sum c).symm.trans hy⟩,
    fun ⟨c, hc, hy⟩ ↦ ⟨c, hc, (hc_sum c).trans hy⟩⟩

/-- Every `symmZonotope s v` satisfies `IsSymmZonotope`. -/
theorem isSymmZonotope_symmZonotope (s : Finset ι) (v : ι → E) :
    IsSymmZonotope (symmZonotope s v) := by
  classical
  let e : s ≃ Fin s.card := s.equivFin
  refine ⟨s.card, fun j ↦ v (e.symm j).1, ?_⟩
  ext x; simp only [mem_symmZonotope_iff, Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun i ↦ if hi : i ∈ s then c (e ⟨i, hi⟩) else 0,
      fun i hi ↦ by simp [hi, hc (e ⟨i, hi⟩)], ?_⟩
    have hsum : (∑ j : Fin s.card, c j • v (e.symm j).1) = ∑ a : s, c (e a) • v a.1 :=
      (e.sum_comp fun j ↦ c j • v (e.symm j).1).symm.trans (Finset.sum_congr rfl fun a _ ↦ by simp)
    rw [hsum, Finset.univ_eq_attach, ← Finset.sum_attach s (fun i ↦
      (if hi : i ∈ s then c (e ⟨i, hi⟩) else 0) • v i)]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [a.2]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun j ↦ c (e.symm j).1, fun j ↦ hc (e.symm j).1 (e.symm j).2, ?_⟩
    have hsum : (∑ j : Fin s.card, c (e.symm j).1 • v (e.symm j).1) = ∑ a : s, c a.1 • v a.1 :=
      (e.sum_comp fun j ↦ c (e.symm j).1 • v (e.symm j).1).symm.trans
        (Finset.sum_congr rfl fun a _ ↦ by simp)
    rw [hsum, Finset.univ_eq_attach, Finset.sum_attach s (fun i ↦ c i • v i)]

/-- Every symmetric zonotope is a convex polytope. -/
theorem IsSymmZonotope.isPolytope {Z : Set E} (hZ : IsSymmZonotope Z) : IsPolytope Z :=
  let ⟨_, v, h⟩ := hZ; h ▸ isPolytope_symmZonotope Finset.univ v

end SymmZonotopeModule

section ExposedFaceSymmetry

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- **Central symmetry of every nonempty exposed face of a `[0, 1]`-zonotope**: for any nonempty
exposed subset `F` of `zonotope s u`, there exists `c_F ∈ F` such that
`x ∈ F ↔ 2 • c_F - x ∈ F` for all `x : E`. -/
theorem exists_center_mem_of_isExposed_zonotope {s : Finset ι} {u : ι → E} {F : Set E}
    (hF : IsExposed ℝ (zonotope s u) F) (hne : F.Nonempty) :
    ∃ c_F ∈ F, ∀ x : E, x ∈ F ↔ 2 • c_F - x ∈ F := by
  obtain ⟨φ, rfl⟩ := exists_eq_translate_zonotope_of_isExposed hF hne
  let s₀ := zonotopeZeroIndices s u φ
  let b : E := ∑ i ∈ zonotopePosIndices s u φ, u i
  let c₀ : E := (1 / 2 : ℝ) • ∑ i ∈ s₀, u i
  have hc₀_mem : c₀ ∈ zonotope s₀ u :=
    ⟨fun _ ↦ (1 / 2 : ℝ), fun _ _ ↦ ⟨by norm_num, by norm_num⟩, Finset.smul_sum.symm⟩
  have h2c₀ : 2 • c₀ = ∑ i ∈ s₀, u i := by
    rw [← Nat.cast_smul_eq_nsmul ℝ 2 c₀]; dsimp [c₀]; rw [smul_smul]; norm_num
  refine ⟨c₀ + b, ⟨c₀, hc₀_mem, rfl⟩, fun x ↦ ?_⟩
  have hmem_iff (z : E) : z ∈ (fun p ↦ p + b) '' zonotope s₀ u ↔ z - b ∈ zonotope s₀ u :=
    ⟨fun ⟨p, hp, hpz⟩ ↦ by simpa [← hpz] using hp, fun hz ↦ ⟨z - b, hz, sub_add_cancel z b⟩⟩
  rw [hmem_iff x, hmem_iff (2 • (c₀ + b) - x),
    show 2 • (c₀ + b) - x - b = (∑ i ∈ s₀, u i) - (x - b) by rw [← h2c₀, two_smul, two_smul]; abel,
    sub_mem_zonotope_iff]

/-- Every nonempty exposed face of a translate of `zonotope s u` is centrally symmetric. -/
theorem exists_center_mem_of_isTranslateSet_zonotope {s : Finset ι} {u : ι → E} {Z F : Set E}
    (hZ : IsTranslateSet (zonotope s u) Z) (hF : IsExposed ℝ Z F) (hne : F.Nonempty) :
    ∃ c_F ∈ F, ∀ x : E, x ∈ F ↔ 2 • c_F - x ∈ F := by
  obtain ⟨a, rfl⟩ := hZ; obtain ⟨l, hl⟩ := hF hne
  let G : Set E := l.toExposed (zonotope s u)
  have hFG : F = a +ᵥ G := by
    rw [hl]; ext z
    change (z ∈ a +ᵥ zonotope s u ∧ ∀ w ∈ a +ᵥ zonotope s u, l w ≤ l z) ↔ z ∈ a +ᵥ G
    simp only [Set.mem_vadd_set, vadd_eq_add, G, ContinuousLinearMap.toExposed, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hmax⟩
      refine ⟨x, ⟨hx, fun y hy ↦ ?_⟩, rfl⟩
      have h := hmax (a + y) ⟨y, hy, rfl⟩; rw [map_add, map_add] at h; linarith
    · rintro ⟨x, ⟨hx, hmax⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩; rw [map_add, map_add]; linarith [hmax y hy]
  obtain ⟨z, hz⟩ := hne; rw [hFG] at hz; obtain ⟨x₀, hx₀, -⟩ := hz
  obtain ⟨c_G, hc_G, hsymm⟩ :=
    exists_center_mem_of_isExposed_zonotope ContinuousLinearMap.toExposed.isExposed ⟨x₀, hx₀⟩
  refine ⟨a + c_G, by rw [hFG]; exact ⟨c_G, hc_G, rfl⟩, fun x ↦ ?_⟩
  have hmem (z : E) : z ∈ a +ᵥ G ↔ z - a ∈ G := by
    simp only [Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨p, hp, hpz⟩ ↦ by rw [← hpz, add_sub_cancel_left]; exact hp,
      fun hz ↦ ⟨z - a, hz, add_sub_cancel a z⟩⟩
  rw [hFG, hmem x, hmem (2 • (a + c_G) - x),
    show 2 • (a + c_G) - x - a = 2 • c_G - (x - a) by rw [two_smul, two_smul]; abel]
  exact hsymm (x - a)

/-- **Central symmetry of every nonempty exposed face of `symmZonotope s v`**: for any nonempty
exposed subset `F` of `symmZonotope s v`, there exists `c_F ∈ F` such that
`x ∈ F ↔ 2 • c_F - x ∈ F` for all `x : E`. -/
theorem exists_center_mem_of_isExposed_symmZonotope {s : Finset ι} {v : ι → E} {F : Set E}
    (hF : IsExposed ℝ (symmZonotope s v) F) (hne : F.Nonempty) :
    ∃ c_F ∈ F, ∀ x : E, x ∈ F ↔ 2 • c_F - x ∈ F :=
  exists_center_mem_of_isTranslateSet_zonotope
    ⟨-∑ i ∈ s, v i, (symmZonotope_eq_translate_zonotope s v).trans (image_sub_eq_neg_vadd _ _)⟩
    hF hne

/-- Every nonempty exposed face of a symmetric zonotope (`IsSymmZonotope Z`) is centrally
symmetric. -/
theorem IsSymmZonotope.exists_center_mem_of_isExposed {Z F : Set E}
    (hZ : IsSymmZonotope Z) (hF : IsExposed ℝ Z F) (hne : F.Nonempty) :
    ∃ c_F ∈ F, ∀ x : E, x ∈ F ↔ 2 • c_F - x ∈ F := by
  obtain ⟨k, v, rfl⟩ := hZ; exact exists_center_mem_of_isExposed_symmZonotope hF hne

end ExposedFaceSymmetry

section SimplexObstruction

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **No $k$-simplex ($k \ge 2$) is centrally symmetric**: for any `s : Affine.Simplex ℝ E k` with
`2 ≤ k`, there is no `c : E` satisfying `∀ x, x ∈ s.closedSimplex ↔ 2 • c - x ∈ s.closedSimplex`. -/
theorem not_exists_center_closedSimplex_of_two_le {k : ℕ} (hk : 2 ≤ k)
    (s : Affine.Simplex ℝ E k) :
    ¬ ∃ c : E, ∀ x : E, x ∈ s.closedSimplex ↔ 2 • c - x ∈ s.closedSimplex := by
  classical
  rintro ⟨c, hc⟩
  have hrefl_ext {p : E} (hp : p ∈ s.closedSimplex.extremePoints ℝ) :
      2 • c - p ∈ s.closedSimplex.extremePoints ℝ := by
    obtain ⟨hp_mem, hp_ext⟩ := mem_extremePoints.mp hp
    refine mem_extremePoints.mpr ⟨(hc p).mp hp_mem, fun x hx y hy ⟨a, b, ha, hb, hab, hab_eq⟩ ↦ ?_⟩
    have hx' : 2 • c - x ∈ s.closedSimplex := (hc _).mpr (by simpa [sub_sub_cancel] using hx)
    have hy' : 2 • c - y ∈ s.closedSimplex := (hc _).mpr (by simpa [sub_sub_cancel] using hy)
    have hp_seg : p ∈ openSegment ℝ (2 • c - x) (2 • c - y) := ⟨a, b, ha, hb, hab, by
      rw [show a • (2 • c - x) + b • (2 • c - y) = (a + b) • (2 • c) - (a • x + b • y) by
        rw [smul_sub, smul_sub, add_smul]; abel, hab, one_smul, hab_eq, sub_sub_cancel]⟩
    obtain ⟨h1, h2⟩ := hp_ext (2 • c - x) hx' (2 • c - y) hy' hp_seg
    exact ⟨by rw [← h1, sub_sub_cancel], by rw [← h2, sub_sub_cancel]⟩
  choose g hg using fun j : Fin (k + 1) ↦ by
    simpa [extremePoints_closedSimplex] using
      hrefl_ext (by rw [extremePoints_closedSimplex]; exact ⟨j, rfl⟩)
  have hsum_eq (j : Fin (k + 1)) : s.points j + s.points (g j) = 2 • c := by
    rw [hg j, add_sub_cancel]
  let i₁ : Fin (k + 1) := ⟨1, by omega⟩
  let i₂ : Fin (k + 1) := ⟨2, by omega⟩
  let i : Fin (k + 1) := if g 0 = i₁ then i₂ else i₁
  have hi0 : i ≠ 0 := by dsimp [i]; split_ifs <;> simp [Fin.ext_iff, i₁, i₂]
  have hig0 : i ≠ g 0 := by
    dsimp [i]; split_ifs with h1
    · rw [h1]; simp [Fin.ext_iff, i₁, i₂]
    · exact Ne.symm h1
  have hgi0 : g i ≠ 0 := fun h0 ↦ hig0 <| s.independent.injective <| add_left_cancel
    ((add_comm (s.points 0) _).trans ((h0 ▸ hsum_eq i).trans (hsum_eq 0).symm))
  let v : {x : Fin (k + 1) // x ≠ 0} → E := fun j ↦ s.points j.1 - s.points 0
  have hlin : LinearIndependent ℝ v :=
    (affineIndependent_iff_linearIndependent_vsub ℝ s.points 0).mp s.independent
  let idx_i : {x : Fin (k + 1) // x ≠ 0} := ⟨i, hi0⟩
  let idx_gi : {x : Fin (k + 1) // x ≠ 0} := ⟨g i, hgi0⟩
  let w : {x : Fin (k + 1) // x ≠ 0} →₀ ℝ :=
    Finsupp.single idx_i 1 + Finsupp.single idx_gi 1 -
      if h : g 0 = 0 then 0 else Finsupp.single ⟨g 0, h⟩ 1
  have hw0 : w = 0 := linearIndependent_iff.mp hlin w <| by
    dsimp [w]
    rw [map_sub, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      one_smul, one_smul]
    have hrel : s.points i + s.points (g i) = s.points 0 + s.points (g 0) :=
      (hsum_eq i).trans (hsum_eq 0).symm
    split_ifs with hg00
    · rw [map_zero, sub_zero]; dsimp [v, idx_i, idx_gi]; rw [hg00] at hrel
      rw [show s.points i - s.points 0 + (s.points (g i) - s.points 0) =
        (s.points i + s.points (g i)) - (s.points 0 + s.points 0) by abel, hrel, sub_self]
    · rw [Finsupp.linearCombination_single, one_smul]; dsimp [v, idx_i, idx_gi]
      rw [show s.points i - s.points 0 + (s.points (g i) - s.points 0) -
          (s.points (g 0) - s.points 0) =
        (s.points i + s.points (g i)) - (s.points 0 + s.points (g 0)) by abel, hrel, sub_self]
  have hwi : w idx_i = 0 := by rw [hw0]; rfl
  have hwi_pos : 0 < w idx_i := by
    have hval : w idx_i = (Finsupp.single idx_i (1 : ℝ)) idx_i +
        (Finsupp.single idx_gi (1 : ℝ)) idx_i -
        (if h : g 0 = 0 then (0 : {x : Fin (k + 1) // x ≠ 0} →₀ ℝ)
          else Finsupp.single ⟨g 0, h⟩ 1) idx_i := by simp [w]
    have hthird : (if h : g 0 = 0 then (0 : {x : Fin (k + 1) // x ≠ 0} →₀ ℝ)
        else Finsupp.single ⟨g 0, h⟩ 1) idx_i = 0 := by
      split_ifs with hg00
      · rfl
      · exact Finsupp.single_eq_of_ne (fun heq ↦ hig0 (congrArg Subtype.val heq))
    rw [hval, Finsupp.single_eq_same, hthird, sub_zero]
    by_cases hgi : idx_gi = idx_i
    · rw [hgi, Finsupp.single_eq_same]; norm_num
    · rw [Finsupp.single_eq_of_ne (Ne.symm hgi)]; norm_num
  linarith

/-- **No $2$-dimensional triangle is centrally symmetric**: for any affinely independent triple
`![a, b, c]` in `E`, `convexHull ℝ {a, b, c}` has no center of symmetry. -/
theorem not_exists_center_convexHull_triple {a b c : E}
    (hind : AffineIndependent ℝ ![a, b, c]) :
    ¬ ∃ center : E, ∀ x : E,
      x ∈ convexHull ℝ ({a, b, c} : Set E) ↔ 2 • center - x ∈ convexHull ℝ ({a, b, c} : Set E) := by
  let s : Affine.Simplex ℝ E 2 := ⟨![a, b, c], hind⟩
  have hclosed : s.closedSimplex = convexHull ℝ ({a, b, c} : Set E) := by
    rw [Affine.Simplex.closedSimplex_def]; congr 1; ext x
    simp only [s, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi], ?_⟩
    rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  rw [← hclosed]; exact not_exists_center_closedSimplex_of_two_le le_rfl s

section Topological

variable [TopologicalSpace E]

/-- No $k$-simplex ($k \ge 2$) can be an exposed face of a symmetric zonotope. -/
theorem not_isExposed_closedSimplex_of_isSymmZonotope {k : ℕ} (hk : 2 ≤ k)
    (s : Affine.Simplex ℝ E k) {Z : Set E} (hZ : IsSymmZonotope Z) :
    ¬ IsExposed ℝ Z s.closedSimplex := fun hexp ↦
  let ⟨c_F, _, hsymm⟩ := hZ.exists_center_mem_of_isExposed hexp
    ⟨s.points 0, subset_convexHull ℝ _ ⟨0, rfl⟩⟩
  not_exists_center_closedSimplex_of_two_le hk s ⟨c_F, hsymm⟩

/-- **Triangle obstruction for `symmZonotope`**: no $2$-dimensional triangle
`convexHull ℝ {a, b, c}` with affinely independent vertices `![a, b, c]` can be an exposed face of
`symmZonotope s v`. -/
theorem not_isExposed_triangle_symmZonotope {ι : Type*} {s : Finset ι} {v : ι → E}
    {a b c : E} (hind : AffineIndependent ℝ ![a, b, c]) :
    ¬ IsExposed ℝ (symmZonotope s v) (convexHull ℝ ({a, b, c} : Set E)) := fun hexp ↦
  let ⟨c_F, _, hsymm⟩ := exists_center_mem_of_isExposed_symmZonotope hexp
    ⟨a, subset_convexHull ℝ _ (by simp)⟩
  not_exists_center_convexHull_triple hind ⟨c_F, hsymm⟩

/-- **Triangle obstruction for `IsSymmZonotope`**: no $2$-dimensional triangle
`convexHull ℝ {a, b, c}` with affinely independent vertices `![a, b, c]` can be an exposed face of
any symmetric zonotope `Z`. -/
theorem not_isExposed_triangle_of_isSymmZonotope {Z : Set E} (hZ : IsSymmZonotope Z)
    {a b c : E} (hind : AffineIndependent ℝ ![a, b, c]) :
    ¬ IsExposed ℝ Z (convexHull ℝ ({a, b, c} : Set E)) :=
  let ⟨_, _, h⟩ := hZ; h ▸ not_isExposed_triangle_symmZonotope hind

/-- **Triangle obstruction for translates of `[0, 1]`-zonotopes**: no $2$-dimensional triangle
`convexHull ℝ {a, b, c}` with affinely independent vertices `![a, b, c]` can be an exposed face of
any translate of `zonotope s u`. -/
theorem not_isExposed_triangle_of_isTranslateSet_zonotope {ι : Type*} {s : Finset ι}
    {u : ι → E} {Z : Set E} (hZ : IsTranslateSet (zonotope s u) Z)
    {a b c : E} (hind : AffineIndependent ℝ ![a, b, c]) :
    ¬ IsExposed ℝ Z (convexHull ℝ ({a, b, c} : Set E)) := fun hexp ↦
  let ⟨c_F, _, hsymm⟩ := exists_center_mem_of_isTranslateSet_zonotope hZ hexp
    ⟨a, subset_convexHull ℝ _ (by simp)⟩
  not_exists_center_convexHull_triple hind ⟨c_F, hsymm⟩

end Topological

end SimplexObstruction

/-! ### 7. Concrete positive and negative witnesses -/

section ConcreteWitnesses

/-- Positive non-self-dual lattice witness in `ℝ`: `[-2, 2]` is reflexive relative to
`2ℤ = Submodule.span ℤ {(2 : ℝ)}` (whose dual lattice is `(1 / 2)ℤ ≠ 2ℤ`). -/
theorem isReflexivePolytopeIn_twoZ_Icc_neg_two_two :
    IsReflexivePolytopeIn (Submodule.span ℤ {(2 : ℝ)} : Submodule ℤ ℝ) (Set.Icc (-2 : ℝ) 2) := by
  have hlat : IsLatticePolytopeIn (Submodule.span ℤ {(2 : ℝ)} : Submodule ℤ ℝ)
      (Set.Icc (-2 : ℝ) 2) := by
    refine ⟨{-2, 2}, ?_, by rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
      segment_eq_Icc (by norm_num : (-2 : ℝ) ≤ 2)]⟩
    rw [Finset.coe_insert, Finset.coe_singleton]; rintro x (rfl | rfl)
    exacts [Submodule.mem_span_singleton.mpr ⟨-1, by norm_num⟩,
      Submodule.mem_span_singleton.mpr ⟨1, by norm_num⟩]
  refine isReflexivePolytopeIn_of_eq_setOf_abs_inner_le_one hlat
    (v := fun _ : Unit ↦ (2⁻¹ : ℝ)) (fun _ ↦ ?_) ?_
  · rw [ZLattice.dual_span_singleton (by norm_num : (2 : ℝ) ≠ 0)]
    exact Submodule.mem_span_singleton_self (2⁻¹ : ℝ)
  · ext x; simp only [Set.mem_Icc, Set.mem_ofPred_eq, Unique.forall_iff, RCLike.inner_apply,
      conj_trivial, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    rw [show 2⁻¹ * |x| ≤ 1 ↔ |x| ≤ 2 from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, abs_le]

/-- Negative lattice-dependence witness in `ℝ`: `[-2, 2]` is NOT reflexive relative to `ℤ`. -/
theorem not_isReflexivePolytopeIn_oneZ_Icc_neg_two_two :
    ¬ IsReflexivePolytopeIn (Submodule.span ℤ {(1 : ℝ)} : Submodule ℤ ℝ) (Set.Icc (-2 : ℝ) 2) :=
  fun hrefl ↦ one_ne_zero <| hrefl.mem_interior_and_mem_iff_eq_zero.mp
    ⟨by rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩, Submodule.mem_span_singleton_self 1⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 1)`: `AlgebraicGeometry.asymmetricIntervalPolytope`
(`[-1, 2]`) is a `stdEuclideanZLattice 1`-lattice polytope containing `0` in its interior that is
not `stdEuclideanZLattice 1`-reflexive. -/
theorem not_isReflexivePolytopeIn_asymmetricIntervalPolytope :
    IsLatticePolytopeIn (stdEuclideanZLattice 1) AlgebraicGeometry.asymmetricIntervalPolytope ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ interior AlgebraicGeometry.asymmetricIntervalPolytope ∧
      ¬ IsReflexivePolytopeIn (stdEuclideanZLattice 1)
          AlgebraicGeometry.asymmetricIntervalPolytope := by
  rw [isLatticePolytopeIn_stdEuclideanZLattice_iff, isReflexivePolytopeIn_stdEuclideanZLattice_iff]
  exact ⟨AlgebraicGeometry.isLatticePolytope_latticePolytope _,
    AlgebraicGeometry.zero_mem_interior_asymmetricIntervalPolytope,
    AlgebraicGeometry.not_isReflexivePolytope_asymmetricIntervalPolytope⟩

/-- The unit cube `{x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1}` equals the symmetric zonotope
generated by the standard coordinate unit vectors `EuclideanSpace.single i 1`. -/
theorem symmZonotope_euclideanSingle_eq_cube (n : ℕ) :
    symmZonotope Finset.univ (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} := by
  ext x; simp only [mem_symmZonotope_iff, Finset.mem_univ, forall_true_left, Set.mem_Icc,
    Set.mem_ofPred_eq, abs_le]
  exact ⟨fun ⟨c, hc, hx⟩ i ↦ by rw [← hx, euclidean_sum_apply]; simpa [Pi.single_apply] using hc i,
    fun hx ↦ ⟨fun i ↦ x i, hx, by ext i; rw [euclidean_sum_apply]; simp⟩⟩

/-- For every `n : ℕ`, `{x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1}` is a symmetric zonotope. -/
theorem isSymmZonotope_euclideanCube (n : ℕ) :
    IsSymmZonotope {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ 1} :=
  ⟨n, fun i ↦ EuclideanSpace.single i (1 : ℝ), symmZonotope_euclideanSingle_eq_cube n⟩

/-- The **del Pezzo hexagon**
`{x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 - x 1| ≤ 1}`
in `EuclideanSpace ℝ (Fin 2)`. -/
def delPezzoHexagon : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 - x 1| ≤ 1}

/-- Definitional unfolding of `Convex.delPezzoHexagon`. -/
theorem delPezzoHexagon_def :
    delPezzoHexagon =
      {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 - x 1| ≤ 1} := rfl

@[simp, grind =]
theorem mem_delPezzoHexagon_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ delPezzoHexagon ↔ |x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 0 - x 1| ≤ 1 := Iff.rfl

private noncomputable def delPezzoGen : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![0, 1 / 2], WithLp.toLp 2 ![1 / 2, 1 / 2]]

private lemma symmZonotope_delPezzoGen_eq :
    symmZonotope Finset.univ delPezzoGen = delPezzoHexagon := by
  ext x; simp only [mem_symmZonotope_iff, Finset.mem_univ, forall_true_left, Set.mem_Icc,
    mem_delPezzoHexagon_iff, abs_le]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have hx0 : (∑ i : Fin 3, c i • delPezzoGen i) 0 = (c 0 + c 2) / 2 := by
      rw [Fin.sum_univ_three]; simp [delPezzoGen]; ring
    have hx1 : (∑ i : Fin 3, c i • delPezzoGen i) 1 = (c 1 + c 2) / 2 := by
      rw [Fin.sum_univ_three]; simp [delPezzoGen]; ring
    rw [hx0, hx1]
    exact ⟨⟨by linarith [(hc 0).1, (hc 2).1], by linarith [(hc 0).2, (hc 2).2]⟩,
      ⟨by linarith [(hc 1).1, (hc 2).1], by linarith [(hc 1).2, (hc 2).2]⟩,
      ⟨by linarith [(hc 0).1, (hc 1).2], by linarith [(hc 0).2, (hc 1).1]⟩⟩
  · rintro ⟨⟨hx0_lo, hx0_hi⟩, ⟨hx1_lo, hx1_hi⟩, ⟨hd_lo, hd_hi⟩⟩
    let c₂ : ℝ := max (-1) (max (2 * x 0 - 1) (2 * x 1 - 1))
    have hc₂_ge2 : 2 * x 0 - 1 ≤ c₂ := (le_max_left _ _).trans (le_max_right _ _)
    have hc₂_ge3 : 2 * x 1 - 1 ≤ c₂ := (le_max_right _ _).trans (le_max_right _ _)
    have hc₂_le2 : c₂ ≤ 2 * x 0 + 1 := max_le (by linarith) (max_le (by linarith) (by linarith))
    have hc₂_le3 : c₂ ≤ 2 * x 1 + 1 := max_le (by linarith) (max_le (by linarith) (by linarith))
    refine ⟨![2 * x 0 - c₂, 2 * x 1 - c₂, c₂], fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact ⟨by change -1 ≤ 2 * x 0 - c₂; linarith, by change 2 * x 0 - c₂ ≤ 1; linarith⟩
      · exact ⟨by change -1 ≤ 2 * x 1 - c₂; linarith, by change 2 * x 1 - c₂ ≤ 1; linarith⟩
      · exact ⟨le_max_left _ _, max_le (by norm_num) (max_le (by linarith) (by linarith))⟩
    · ext j; rw [Fin.sum_univ_three]; fin_cases j <;> (simp [delPezzoGen]; ring)

/-- **Positive planar hexagon witness**: `Convex.delPezzoHexagon` is a symmetric zonotope. -/
theorem isSymmZonotope_delPezzoHexagon : IsSymmZonotope delPezzoHexagon :=
  ⟨3, delPezzoGen, symmZonotope_delPezzoGen_eq⟩

/-- **Positive planar reflexive zonotope witness**: `Convex.delPezzoHexagon` is reflexive relative
to `stdEuclideanZLattice 2` (proved via the symmetric dual-generator criterion). -/
theorem isReflexivePolytopeIn_delPezzoHexagon :
    IsReflexivePolytopeIn (stdEuclideanZLattice 2) delPezzoHexagon := by
  classical
  have hlat : IsLatticePolytopeIn (stdEuclideanZLattice 2) delPezzoHexagon := by
    rw [← symmZonotope_delPezzoGen_eq, symmZonotope_eq_translate_zonotope,
      zonotope_eq_convexHull_subsetSums, subsetSums_eq_image_powerset]
    let g : Finset (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun t ↦ ∑ i ∈ t, (2 : ℝ) • delPezzoGen i
    let tr : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (AffineEquiv.vaddConst ℝ (-∑ i : Fin 3, delPezzoGen i)).toAffineMap
    refine ⟨(Finset.univ : Finset (Fin 3)).powerset.image (tr ∘ g), ?_, ?_⟩
    · rw [Finset.coe_image]; rintro _ ⟨t, -, rfl⟩
      have h2gen (i : Fin 3) : (2 : ℝ) • delPezzoGen i ∈ stdEuclideanZLattice 2 := by
        rw [mem_stdEuclideanZLattice_iff]
        fin_cases i <;> [refine ⟨![1, 0], ?_⟩; refine ⟨![0, 1], ?_⟩; refine ⟨![1, 1], ?_⟩] <;>
          (ext j; fin_cases j <;> norm_num [delPezzoGen])
      have hsum_gen : (∑ i : Fin 3, delPezzoGen i) ∈ stdEuclideanZLattice 2 := by
        rw [mem_stdEuclideanZLattice_iff]; refine ⟨![1, 1], ?_⟩
        ext j; rw [Fin.sum_univ_three]; fin_cases j <;> norm_num [delPezzoGen]
      rw [show (tr ∘ g) t = (∑ i ∈ t, (2 : ℝ) • delPezzoGen i) - ∑ i : Fin 3, delPezzoGen i by
        ext j; simp [tr, g, vadd_eq_add, sub_eq_add_neg, add_comm]]
      exact (stdEuclideanZLattice 2).sub_mem (Submodule.sum_mem _ fun i _ ↦ h2gen i) hsum_gen
    · rw [Finset.coe_image, Set.image_comp, ← tr.image_convexHull,
        show (tr : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
          fun x ↦ x - ∑ i : Fin 3, delPezzoGen i by ext x j; simp [tr, vadd_eq_add, sub_eq_add_neg]]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![AlgebraicGeometry.intToEuclidean 2 ![1, 0],
      AlgebraicGeometry.intToEuclidean 2 ![0, 1],
      AlgebraicGeometry.intToEuclidean 2 ![1, -1]]
  refine isReflexivePolytopeIn_of_eq_setOf_abs_inner_le_one hlat (v := v) (fun i ↦ ?_) ?_
  · rw [dual_stdEuclideanZLattice, mem_stdEuclideanZLattice_iff]
    fin_cases i; exacts [⟨![1, 0], rfl⟩, ⟨![0, 1], rfl⟩, ⟨![1, -1], rfl⟩]
  · ext x
    have hv0 : ⟪x, v 0⟫ = x 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v]
    have hv1 : ⟪x, v 1⟫ = x 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v]
    have hv2 : ⟪x, v 2⟫ = x 0 - x 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [v]; ring
    simp only [mem_delPezzoHexagon_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨h0, h1, h2⟩ i ↦ ?_, fun h ↦ ⟨hv0 ▸ h 0, hv1 ▸ h 1, hv2 ▸ h 2⟩⟩
    fin_cases i <;> dsimp only
    exacts [hv0.symm ▸ h0, hv1.symm ▸ h1, hv2.symm ▸ h2]

private lemma isExposed_octahedron_triangle :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    AffineIndependent ℝ ![e₀, e₁, e₂] ∧
      IsExposed ℝ {x : EuclideanSpace ℝ (Fin 3) | ∑ i : Fin 3, |x i| ≤ 1}
        (convexHull ℝ ({e₀, e₁, e₂} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  intro e₀ e₁ e₂
  have hfn : ![e₀, e₁, e₂] = ⇑(EuclideanSpace.basisFun (Fin 3) ℝ) := by
    ext i j; fin_cases i <;> simp [e₀, e₁, e₂, EuclideanSpace.basisFun_apply]
  refine ⟨hfn ▸ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.linearIndependent.affineIndependent,
    fun _ ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  refine ⟨innerSL ℝ u, ?_⟩
  let C₃ : Set (EuclideanSpace ℝ (Fin 3)) := {x | ∑ i : Fin 3, |x i| ≤ 1}
  have hu_apply (x : EuclideanSpace ℝ (Fin 3)) : (innerSL ℝ u) x = x 0 + x 1 + x 2 := by
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_three]; simp [u]
  have he₀_mem : e₀ ∈ C₃ := by change ∑ i : Fin 3, |e₀ i| ≤ 1; rw [Fin.sum_univ_three]; simp [e₀]
  have hface_eq : {x ∈ C₃ | ∀ y ∈ C₃, (innerSL ℝ u) y ≤ (innerSL ℝ u) x} =
      {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1} := by
    ext x
    change (x ∈ C₃ ∧ ∀ y ∈ C₃, (innerSL ℝ u) y ≤ (innerSL ℝ u) x) ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1
    constructor
    · rintro ⟨hx_abs, hmax⟩
      have hx_sum : |x 0| + |x 1| + |x 2| ≤ 1 := by simpa [C₃, Fin.sum_univ_three] using hx_abs
      have hge1 : 1 ≤ x 0 + x 1 + x 2 := by
        have h := hmax e₀ he₀_mem; rw [hu_apply, hu_apply] at h; simpa [e₀] using h
      have hle0 := le_abs_self (x 0); have hle1 := le_abs_self (x 1); have hle2 := le_abs_self (x 2)
      exact ⟨(by linarith : |x 0| = x 0) ▸ abs_nonneg (x 0),
        (by linarith : |x 1| = x 1) ▸ abs_nonneg (x 1),
        (by linarith : |x 2| = x 2) ▸ abs_nonneg (x 2), by linarith⟩
    · rintro ⟨h0, h1, h2, hsum⟩
      refine ⟨?_, fun y hy ↦ ?_⟩
      · change ∑ i : Fin 3, |x i| ≤ 1
        rw [Fin.sum_univ_three, abs_of_nonneg h0, abs_of_nonneg h1, abs_of_nonneg h2, hsum]
      · have hy_sum : |y 0| + |y 1| + |y 2| ≤ 1 := by simpa [C₃, Fin.sum_univ_three] using hy
        rw [hu_apply, hu_apply]; linarith [le_abs_self (y 0), le_abs_self (y 1), le_abs_self (y 2)]
  rw [eq_comm, hface_eq]
  have he₀_ch : e₀ ∈ convexHull ℝ ({e₀, e₁, e₂} : Set _) := subset_convexHull ℝ _ (by simp)
  have he₁_ch : e₁ ∈ convexHull ℝ ({e₀, e₁, e₂} : Set _) := subset_convexHull ℝ _ (by simp)
  have he₂_ch : e₂ ∈ convexHull ℝ ({e₀, e₁, e₂} : Set _) := subset_convexHull ℝ _ (by simp)
  refine Subset.antisymm (fun x ⟨h0, h1, h2, hsum⟩ ↦ ?_) (convexHull_min ?_ ?_)
  · by_cases hx0 : x 0 = 1
    · exact (show x = e₀ by ext j; fin_cases j <;> simp [e₀] <;> linarith) ▸ he₀_ch
    · have h1x0 : 0 < 1 - x 0 := sub_pos.mpr (lt_of_le_of_ne (by linarith) hx0)
      let y : EuclideanSpace ℝ (Fin 3) :=
        ((x 1 / (1 - x 0)) • e₁) + ((x 2 / (1 - x 0)) • e₂)
      have hy_ch : y ∈ convexHull ℝ ({e₀, e₁, e₂} : Set _) :=
        (convex_convexHull ℝ _) he₁_ch he₂_ch (div_nonneg h1 h1x0.le) (div_nonneg h2 h1x0.le)
          (by rw [← add_div, div_eq_one_iff_eq h1x0.ne']; linarith)
      have hx_eq : x 0 • e₀ + (1 - x 0) • y = x := by
        ext j; dsimp [y]; fin_cases j <;> simp [e₀, e₁, e₂, mul_div_cancel₀ _ h1x0.ne']
      exact hx_eq ▸ (convex_convexHull ℝ _) he₀_ch hy_ch h0 h1x0.le (by ring)
  · rintro x (rfl | rfl | rfl) <;> simp [e₀, e₁, e₂]
  · rintro x ⟨hx0, hx1, hx2, hxs⟩ y ⟨hy0, hy1, hy2, hys⟩ a b ha hb hab
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by positivity, by positivity, by positivity, by nlinarith⟩

/-- **Spatial regular octahedron non-zonotope theorem**: the $3$-dimensional unit cross-polytope
`{x : EuclideanSpace ℝ (Fin 3) | ∑ i, |x i| ≤ 1}` is NOT a symmetric zonotope. -/
theorem not_isSymmZonotope_euclideanCrossPolytope_three :
    ¬ IsSymmZonotope {x : EuclideanSpace ℝ (Fin 3) | ∑ i : Fin 3, |x i| ≤ 1} := fun hZ ↦
  let ⟨hind, hexp⟩ := isExposed_octahedron_triangle
  not_isExposed_triangle_of_isSymmZonotope hZ hind hexp

/-- Furthermore, the $3$-dimensional unit cross-polytope is not a translate of any `[0, 1]`-zonotope
`zonotope s u`. -/
theorem not_isTranslateSet_zonotope_euclideanCrossPolytope_three {ι : Type*}
    (s : Finset ι) (u : ι → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsTranslateSet (zonotope s u) {x : EuclideanSpace ℝ (Fin 3) | ∑ i : Fin 3, |x i| ≤ 1} :=
  fun hZ ↦
    let ⟨hind, hexp⟩ := isExposed_octahedron_triangle
    not_isExposed_triangle_of_isTranslateSet_zonotope hZ hind hexp

/-- `AlgebraicGeometry.crossPolytope 3` is reflexive in `stdEuclideanZLattice 3`. -/
theorem isReflexivePolytopeIn_crossPolytope_three :
    IsReflexivePolytopeIn (stdEuclideanZLattice 3) (AlgebraicGeometry.crossPolytope 3) := by
  rw [isReflexivePolytopeIn_stdEuclideanZLattice_iff]
  exact AlgebraicGeometry.isReflexivePolytope_crossPolytope (by decide)

/-- `AlgebraicGeometry.crossPolytope 3` is NOT a symmetric zonotope (giving a centrally symmetric
$3$-dimensional reflexive polytope that is not a zonotope). -/
theorem not_isSymmZonotope_crossPolytope_three :
    ¬ IsSymmZonotope (AlgebraicGeometry.crossPolytope 3) := by
  suffices AlgebraicGeometry.crossPolytope 3 =
      {x : EuclideanSpace ℝ (Fin 3) | ∑ i : Fin 3, |x i| ≤ 1} by
    rw [this]; exact not_isSymmZonotope_euclideanCrossPolytope_three
  rw [← AlgebraicGeometry.batyrevPolar_hypercubePolytope (by decide)]
  ext y; constructor
  · intro hy
    let σ : Fin 3 → ℤ := fun i ↦ if y i < 0 then 1 else -1
    have hσ : σ ∈ AlgebraicGeometry.hypercubeVertices 3 := by
      rw [AlgebraicGeometry.mem_hypercubeVertices_iff]; intro i; dsimp [σ]; split_ifs <;> simp
    have hpair := (AlgebraicGeometry.mem_batyrevPolar_latticePolytope_iff.mp hy) σ hσ
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hpair
    simp only [AlgebraicGeometry.intToEuclidean_apply, RCLike.inner_apply, conj_trivial] at hpair
    have hterm (i : Fin 3) : y i * (σ i : ℝ) = -|y i| := by
      dsimp [σ]; split_ifs with hlt
      · rw [Int.cast_one, mul_one, abs_of_neg hlt, neg_neg]
      · rw [Int.cast_neg, Int.cast_one, mul_neg_one, abs_of_nonneg (not_lt.mp hlt)]
    change ∑ i : Fin 3, |y i| ≤ 1; rw [Fin.sum_univ_three]; linarith [hterm 0, hterm 1, hterm 2]
  · intro hy
    have hy' : ∑ i : Fin 3, |y i| ≤ 1 := hy
    rw [AlgebraicGeometry.hypercubePolytope_def,
      AlgebraicGeometry.mem_batyrevPolar_latticePolytope_iff]
    intro v hv; rw [AlgebraicGeometry.mem_hypercubeVertices_iff] at hv; rw [PiLp.inner_apply]
    have hle : ∑ i : Fin 3, -|y i| ≤
        ∑ i : Fin 3, inner ℝ ((AlgebraicGeometry.intToEuclidean 3 v) i) (y i) :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [AlgebraicGeometry.intToEuclidean_apply, RCLike.inner_apply, conj_trivial]
        rcases hv i with h1 | h1 <;> rw [h1]
        · simp; linarith [le_abs_self (y i)]
        · simp; linarith [neg_abs_le (y i)]
    rw [Finset.sum_neg_distrib] at hle; linarith

end ConcreteWitnesses

end Convex
