module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Convex.AffineOn
public import TauCeti.Analysis.Convex.Body
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import PaperLib.Geometry.Convex.AffineDiameter
public import PaperLib.Geometry.Convex.ApproxCaratheodory
public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Symmetrization.Basic

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Support Functions, Hausdorff Distance, Mean Width, Affine Diameters, and Maurey Bounds

This module bridges the convex-body, affine-function, and spherical-measure infrastructure of
`Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms:

1. **Support-function Minkowski linearity, sublinearity, affinity, and functoriality**:
   - Minkowski linearity of `ConvexBody.supportFun` and `ConvexBody.innerSupportFun` under
     nonnegative linear combinations (`supportFunction_minkowskiAdd_smul`,
     `innerSupportFunction_minkowskiAdd_smul`).
   - Subadditivity, convexity, and sublinearity of `ConvexBody.innerSupportFun`
     (`innerSupportFun_add_le`, `convexOn_innerSupportFun`, `innerSupportFun_sublinear`).
   - Characterization of everywhere-affine support functions (`ConvexOn ∧ ConcaveOn` on
     `Set.univ`) as singleton convex bodies (`supportFun_convexOn_and_concaveOn_iff_singleton`,
     `innerSupportFun_affineOn_iff_singleton`), plus local affinity on any convex cone or set
     sharing a common maximizer (`supportFun_affineOn_of_common_maximizer`).
   - Algebraic, order, adjoint, directional-width, and metric-diameter laws for `ConvexBody.map`
     (`map_add`, `map_smul`, `map_mono`, `innerSupportFun_map_adjoint`, `width_map`,
     `diam_map_le`).

2. **Hausdorff distance via unit-sphere support functions**:
   - Exact equality between `Metric.hausdorffDist (K : Set V) (L : Set V)` and the uniform
     distance between support functions on the unit sphere of `StrongDual ℝ V`
     (`hausdorffDist_eq_sup_strongDual_sphere`) and on the unit sphere of a Hilbert space `E`
     (`hausdorffDist_eq_sup_supportFunction`), covering both nontrivial and subsingleton spaces.
   - Support-function uniqueness (`hausdorffDist_eq_zero_iff_innerSupportFun_eq`), operator-norm
     Lipschitz continuity (`hausdorffDist_map_le`), Minkowski subadditivity
     (`hausdorffDist_add_le`), and homogeneity (`hausdorffDist_smul`).

3. **Mean width via support-function differences**:
   - Definition of `meanWidth` as the spherical integral of directional inner width
     `H_K(u) + H_K(-u)` against `TauCeti.Probability.uniformSphereMeasure E`, identification with
     `2 * K.meanRadius` (`meanWidth_eq_two_mul_meanRadius`) and the mean radius of the difference
     body `K + (-1 : ℝ) • K` (`meanWidth_eq_meanRadius_diffBody`), difference-integral formula
     (`meanWidth_via_supportFunction_diff`), Lipschitz-2 stability in Hausdorff distance
     (`abs_meanWidth_sub_le_two_mul_hausdorffDist`), and full algebraic, monotonicity, ball, and
     diameter bounds.

4. **Directional width vs. affine diameter**:
   - Inner-support-function characterization of `Convex.IsAffineDiameter`
     (`isAffineDiameter_iff_innerSupportFun`), comparison between directional width and chord length
     for supporting faces (`supportWidth_le_dist_of_mem_supportFace`,
     `affineDiameter_ge_supportWidth`), diametral pairs as affine diameters
     (`isAffineDiameter_of_dist_eq_diam`, `exists_isAffineDiameter_dist_eq_diam`), and equality of
     `maxAffineDiameterLength K` with `Metric.diam (K : Set E)`
     (`maxAffineDiameterLength_eq_diam`).

5. **Approximate Carathéodory bounded by affine diameter**:
   - Maurey $O(\mathrm{diam}(K)^2 / k)$ empirical convex-hull approximation controlled by
     `maxAffineDiameterLength K` (`approxCaratheodory_bounded_by_affineDiameter`), joint realization
     with an affine diameter (`exists_isAffineDiameter_and_approxCaratheodory`), and Hausdorff
     approximation rate `maxAffineDiameterLength K / √(2k)` for $k$-term convex hulls
     (`hausdorffDist_boundedConvexHull_le_affineDiameter`).

6. **Non-vacuity and sharpness witnesses**:
   - Refutation of global concavity for the support function of the Euclidean unit disk
     (`not_affineOn_supportFun_unitBall_fin_two`) and a concrete non-degenerate planar witness
     (`exists_nondegenerate_supportHausdorffCaratheodory_witness`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace ConvexGeometry.BodyQuermassInterop

/-! ### Section 1: Support-Function Minkowski Linearity, Sublinearity, Affinity, & `map` -/

section SupportLinearityAndAffinity

/-- Minkowski linearity of `ConvexBody.supportFun` under nonnegative linear combinations
`a • K + b • L` in a topological vector space with continuous addition and scalar multiplication. -/
theorem supportFunction_minkowskiAdd_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V]
    (K L : ConvexBody V) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (f : StrongDual ℝ V) :
    ((a • K) + (b • L)).supportFun f = a * K.supportFun f + b * L.supportFun f := by
  rw [ConvexBody.supportFun_add, ConvexBody.supportFun_smul_eq_mul_of_nonneg ha,
    ConvexBody.supportFun_smul_eq_mul_of_nonneg hb]

private lemma innerSupportFun_add_bodies {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K L : ConvexBody E) (u : E) :
    (K + L).innerSupportFun u = K.innerSupportFun u + L.innerSupportFun u := by
  refine le_antisymm ((K + L).innerSupportFun_le_iff.mpr ?_) ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [inner_add_left]
    exact add_le_add (K.inner_le_innerSupportFun u hx) (L.inner_le_innerSupportFun u hy)
  · obtain ⟨x₀, hx₀, hux₀⟩ := K.exists_mem_inner_eq_innerSupportFun u
    obtain ⟨y₀, hy₀, huy₀⟩ := L.exists_mem_inner_eq_innerSupportFun u
    have heq : K.innerSupportFun u + L.innerSupportFun u = ⟪x₀ + y₀, u⟫ := by
      rw [inner_add_left, hux₀, huy₀]
    exact heq.trans_le ((K + L).inner_le_innerSupportFun u (Set.add_mem_add hx₀ hy₀))

private lemma innerSupportFun_smul_body_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E) (u : E) :
    (c • K).innerSupportFun u = c * K.innerSupportFun u := by
  have hleft : (c • K).innerSupportFun u = K.innerSupportFun (c • u) := by
    rw [ConvexBody.innerSupportFun_def, ConvexBody.innerSupportFun_def, ConvexBody.coe_smul]
    congr 1
    ext r
    simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by rw [real_inner_smul_left, real_inner_smul_right]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c • x, ⟨x, hx, rfl⟩, by rw [real_inner_smul_left, real_inner_smul_right]⟩
  rw [hleft, K.innerSupportFun_smul_of_nonneg u hc]

/-- Minkowski linearity of `ConvexBody.innerSupportFun` under nonnegative linear combinations
`a • K + b • L` in a real inner product space. -/
theorem innerSupportFunction_minkowskiAdd_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K L : ConvexBody E) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (u : E) :
    ((a • K) + (b • L)).innerSupportFun u =
      a * K.innerSupportFun u + b * L.innerSupportFun u := by
  rw [innerSupportFun_add_bodies, innerSupportFun_smul_body_of_nonneg ha,
    innerSupportFun_smul_body_of_nonneg hb]

/-- Subadditivity of the inner-product support function:
`H_K(u + v) ≤ H_K(u) + H_K(v)`. -/
theorem innerSupportFun_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (u v : E) :
    K.innerSupportFun (u + v) ≤ K.innerSupportFun u + K.innerSupportFun v := by
  refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
  rw [inner_add_right]
  exact add_le_add (K.inner_le_innerSupportFun u hx) (K.inner_le_innerSupportFun v hx)

/-- Convexity of the inner-product support function `K.innerSupportFun` on the entire space. -/
theorem convexOn_innerSupportFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) :
    ConvexOn ℝ Set.univ K.innerSupportFun := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
  calc K.innerSupportFun (a • u + b • v)
      ≤ K.innerSupportFun (a • u) + K.innerSupportFun (b • v) :=
        innerSupportFun_add_le K (a • u) (b • v)
    _ = a * K.innerSupportFun u + b * K.innerSupportFun v := by
        rw [K.innerSupportFun_smul_of_nonneg u ha, K.innerSupportFun_smul_of_nonneg v hb]

/-- Sublinearity of `K.innerSupportFun`: vanishing at `0`, positive homogeneity, and
subadditivity. -/
theorem innerSupportFun_sublinear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) :
    K.innerSupportFun 0 = 0 ∧
      (∀ (u : E) {c : ℝ}, 0 ≤ c → K.innerSupportFun (c • u) = c * K.innerSupportFun u) ∧
      (∀ u v : E, K.innerSupportFun (u + v) ≤ K.innerSupportFun u + K.innerSupportFun v) :=
  ⟨K.innerSupportFun_zero, fun u _ hc ↦ K.innerSupportFun_smul_of_nonneg u hc,
    innerSupportFun_add_le K⟩

/-- A convex body in a real normed space has an everywhere-affine support function
(`ConvexOn ∧ ConcaveOn` on `Set.univ`) if and only if it is a singleton `{x₀}`. -/
theorem supportFun_convexOn_and_concaveOn_iff_singleton {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (K : ConvexBody V) :
    ConvexOn ℝ Set.univ K.supportFun ∧ ConcaveOn ℝ Set.univ K.supportFun ↔
      ∃ x₀ : V, (K : Set V) = {x₀} := by
  rw [Convex.convexOn_and_concaveOn_iff convex_univ]
  constructor
  · intro haff
    have hwidth : ∀ f : StrongDual ℝ V, K.width f = 0 := by
      intro f
      have hmid := haff f trivial (-f) trivial (1 / 2 : ℝ) (1 / 2 : ℝ)
        (by norm_num) (by norm_num) (by norm_num)
      have hzero : (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • (-f) = 0 := by
        rw [smul_neg, add_neg_cancel]
      rw [hzero, K.supportFun_zero_right, smul_eq_mul, smul_eq_mul] at hmid
      rw [K.width_def]
      linarith
    have hdiam : Metric.diam (K : Set V) = 0 := by
      rw [K.diam_coe_eq_sSup_closedBall_width]
      have himg : K.width '' Metric.closedBall (0 : StrongDual ℝ V) 1 = {0} := by
        ext r
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨f, _, rfl⟩
          exact hwidth f
        · rintro rfl
          exact ⟨0, Metric.mem_closedBall_self zero_le_one, hwidth 0⟩
      rw [himg, csSup_singleton]
    have hsub : (K : Set V).Subsingleton := fun x hx y hy ↦
      dist_eq_zero.mp (le_antisymm
        ((Metric.dist_le_diam_of_mem K.isBounded hx hy).trans_eq hdiam) dist_nonneg)
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    exact ⟨x₀, hsub.eq_singleton_of_mem hx₀⟩
  · rintro ⟨x₀, hK⟩ f _ g _ a b _ _ _
    have hval : ∀ h : StrongDual ℝ V, K.supportFun h = h x₀ := by
      intro h
      rw [K.supportFun_def, hK, Set.image_singleton, csSup_singleton]
    rw [hval (a • f + b • g), hval f, hval g]
    simp [smul_eq_mul]

/-- A convex body in a real Hilbert space has an everywhere-affine inner support function
(`ConvexOn ∧ ConcaveOn` on `Set.univ`) if and only if it is a singleton `{x₀}`. -/
theorem innerSupportFun_affineOn_iff_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ConvexBody E) :
    ConvexOn ℝ Set.univ K.innerSupportFun ∧ ConcaveOn ℝ Set.univ K.innerSupportFun ↔
      ∃ x₀ : E, (K : Set E) = {x₀} := by
  rw [← supportFun_convexOn_and_concaveOn_iff_singleton K]
  rw [Convex.convexOn_and_concaveOn_iff convex_univ,
    Convex.convexOn_and_concaveOn_iff convex_univ]
  constructor
  · intro hinner f _ g _ a b ha hb hab
    obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
    obtain ⟨v, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective g
    have hlin :
        a • InnerProductSpace.toDual ℝ E u + b • InnerProductSpace.toDual ℝ E v =
          InnerProductSpace.toDual ℝ E (a • u + b • v) := by
      rw [map_add, map_smul, map_smul]
    rw [hlin, ← K.innerSupportFun_eq_supportFun_toDual (a • u + b • v),
      ← K.innerSupportFun_eq_supportFun_toDual u, ← K.innerSupportFun_eq_supportFun_toDual v]
    exact hinner u trivial v trivial a b ha hb hab
  · intro hsup u _ v _ a b ha hb hab
    rw [K.innerSupportFun_eq_supportFun_toDual (a • u + b • v),
      K.innerSupportFun_eq_supportFun_toDual u, K.innerSupportFun_eq_supportFun_toDual v,
      map_add, map_smul, map_smul]
    exact hsup (InnerProductSpace.toDual ℝ E u) trivial (InnerProductSpace.toDual ℝ E v)
      trivial a b ha hb hab

/-- On any convex set or cone `S : Set (StrongDual ℝ V)` whose functionals attain their support
values at a common point `x₀ ∈ K`, `K.supportFun` is both convex and concave on `S`. -/
theorem supportFun_affineOn_of_common_maximizer {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {K : ConvexBody V} {S : Set (StrongDual ℝ V)} (hS : Convex ℝ S)
    (hmax : ∃ x₀ ∈ K, ∀ f ∈ S, f x₀ = K.supportFun f) :
    ConvexOn ℝ S K.supportFun ∧ ConcaveOn ℝ S K.supportFun := by
  obtain ⟨x₀, _, hx₀⟩ := hmax
  rw [Convex.convexOn_and_concaveOn_iff hS]
  intro f hf g hg a b ha hb hab
  have hcomb : a • f + b • g ∈ S := hS hf hg ha hb hab
  rw [← hx₀ (a • f + b • g) hcomb, ← hx₀ f hf, ← hx₀ g hg]
  simp [smul_eq_mul]

end SupportLinearityAndAffinity

section ConvexBodyMapInterop

/-- Continuous linear maps preserve Minkowski addition of convex bodies:
`(K + L).map T = K.map T + L.map T`. -/
theorem map_add {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousAdd W]
    (T : V →L[ℝ] W) (K L : ConvexBody V) :
    (K + L).map T = K.map T + L.map T := by
  apply ConvexBody.ext
  ext y
  simp only [ConvexBody.coe_map, ConvexBody.coe_add, Set.mem_image, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨x, hx, z, hz, rfl⟩, rfl⟩
    exact ⟨T x, ⟨x, hx, rfl⟩, T z, ⟨z, hz, rfl⟩, (T.map_add x z).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨x + z, ⟨x, hx, z, hz, rfl⟩, T.map_add x z⟩

/-- Continuous linear maps commute with real scalar dilation of convex bodies:
`(c • K).map T = c • K.map T`. -/
theorem map_smul {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousSMul ℝ V] [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [ContinuousSMul ℝ W]
    (T : V →L[ℝ] W) (c : ℝ) (K : ConvexBody V) :
    (c • K).map T = c • K.map T := by
  apply ConvexBody.ext
  ext y
  simp only [ConvexBody.coe_map, ConvexBody.coe_smul, Set.mem_image, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨T x, ⟨x, hx, rfl⟩, (T.map_smul c x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨c • x, ⟨x, hx, rfl⟩, T.map_smul c x⟩

/-- Monotonicity of `ConvexBody.map` under convex-body inclusion. -/
theorem map_mono {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (T : V →L[ℝ] W) {K L : ConvexBody V} (hKL : K ≤ L) :
    K.map T ≤ L.map T := by
  rw [← SetLike.coe_subset_coe, ConvexBody.coe_map, ConvexBody.coe_map]
  exact Set.image_mono hKL

/-- Adjoint duality for the inner support function under a continuous linear map between Hilbert
spaces: `(K.map T).innerSupportFun v = K.innerSupportFun (T† v)`. -/
theorem innerSupportFun_map_adjoint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (T : E →L[ℝ] F) (K : ConvexBody E) (v : F) :
    (K.map T).innerSupportFun v = K.innerSupportFun (ContinuousLinearMap.adjoint T v) := by
  rw [ConvexBody.innerSupportFun_def, ConvexBody.innerSupportFun_def, ConvexBody.coe_map]
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, ContinuousLinearMap.adjoint_inner_right T x v⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨T x, ⟨x, hx, rfl⟩, (ContinuousLinearMap.adjoint_inner_right T x v).symm⟩

/-- Directional width under a continuous linear map pulls back via dual composition:
`(K.map T).width g = K.width (g.comp T)`. -/
theorem width_map {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (T : V →L[ℝ] W) (K : ConvexBody V) (g : StrongDual ℝ W) :
    (K.map T).width g = K.width (g.comp T) := by
  rw [ConvexBody.width_def, ConvexBody.width_def, ConvexBody.supportFun_map,
    ConvexBody.supportFun_map, ContinuousLinearMap.neg_comp]

/-- Metric diameter bound under a continuous linear map:
`Metric.diam ((K.map T : ConvexBody F) : Set F) ≤ ‖T‖ * Metric.diam (K : Set E)`. -/
theorem diam_map_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (K : ConvexBody E) :
    Metric.diam ((K.map T : ConvexBody F) : Set F) ≤ ‖T‖ * Metric.diam (K : Set E) := by
  rw [ConvexBody.coe_map]
  simpa [coe_nnNorm] using T.lipschitzWith.diam_image_le (K : Set E) K.isBounded

end ConvexBodyMapInterop

/-! ### Section 2: Hausdorff Distance via Unit-Sphere Support Functions -/

section HausdorffSupportBridge

private lemma bddAbove_strongDual_closedBall_abs_supportFun_sub {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K L : ConvexBody V) :
    BddAbove ((fun f : StrongDual ℝ V ↦ |K.supportFun f - L.supportFun f|) ''
      Metric.closedBall (0 : StrongDual ℝ V) 1) := by
  refine ⟨sSup ((‖·‖) '' (K : Set V)) + sSup ((‖·‖) '' (L : Set V)) + 2, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  dsimp only
  rw [mem_closedBall_zero_iff] at hg
  have hKg1 : |K.supportFun g| ≤ sSup ((‖·‖) '' (K : Set V)) * ‖g‖ := by
    simpa [K.supportFun_zero_right] using K.abs_supportFun_sub_le g 0
  have hKg : |K.supportFun g| ≤ sSup ((‖·‖) '' (K : Set V)) :=
    hKg1.trans (mul_le_of_le_one_right K.sSup_norm_image_nonneg hg)
  have hLg1 : |L.supportFun g| ≤ sSup ((‖·‖) '' (L : Set V)) * ‖g‖ := by
    simpa [L.supportFun_zero_right] using L.abs_supportFun_sub_le g 0
  have hLg : |L.supportFun g| ≤ sSup ((‖·‖) '' (L : Set V)) :=
    hLg1.trans (mul_le_of_le_one_right L.sSup_norm_image_nonneg hg)
  calc |K.supportFun g - L.supportFun g|
      ≤ |K.supportFun g| + |L.supportFun g| := abs_sub _ _
    _ ≤ sSup ((‖·‖) '' (K : Set V)) + sSup ((‖·‖) '' (L : Set V)) := add_le_add hKg hLg
    _ ≤ sSup ((‖·‖) '' (K : Set V)) + sSup ((‖·‖) '' (L : Set V)) + 2 :=
      le_add_of_nonneg_right zero_le_two

private lemma bddAbove_strongDual_sphere_abs_supportFun_sub {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (K L : ConvexBody V) :
    BddAbove ((fun f : StrongDual ℝ V ↦ |K.supportFun f - L.supportFun f|) ''
      Metric.sphere (0 : StrongDual ℝ V) 1) :=
  (bddAbove_strongDual_closedBall_abs_supportFun_sub K L).mono
    (Set.image_mono Metric.sphere_subset_closedBall)

/-- The Hausdorff distance between convex bodies in any real normed space equals the supremum of
`|K.supportFun f - L.supportFun f|` over the unit sphere of `StrongDual ℝ V`. -/
theorem hausdorffDist_eq_sup_strongDual_sphere {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (K L : ConvexBody V) :
    Metric.hausdorffDist (K : Set V) (L : Set V) =
      sSup ((fun f : StrongDual ℝ V ↦ |K.supportFun f - L.supportFun f|) ''
        Metric.sphere (0 : StrongDual ℝ V) 1) := by
  by_cases hnt : Nontrivial V
  · obtain ⟨v, _, _⟩ := hnt.exists_pair_ne
    obtain ⟨f₀, hf₀, _⟩ := exists_dual_vector' (𝕜 := ℝ) v
    have hsph_ne :
        ((fun f : StrongDual ℝ V ↦ |K.supportFun f - L.supportFun f|) ''
          Metric.sphere (0 : StrongDual ℝ V) 1).Nonempty :=
      ⟨_, ⟨f₀, mem_sphere_zero_iff_norm.mpr hf₀, rfl⟩⟩
    have hbdd := bddAbove_strongDual_sphere_abs_supportFun_sub K L
    rw [ConvexBody.hausdorffDist_coe, K.dist_eq_sSup_closedBall_abs_supportFun_sub L]
    refine le_antisymm ?_
      (csSup_le_csSup (bddAbove_strongDual_closedBall_abs_supportFun_sub K L) hsph_ne
        (Set.image_mono Metric.sphere_subset_closedBall))
    have hball_ne :
        ((fun f : StrongDual ℝ V ↦ |K.supportFun f - L.supportFun f|) ''
          Metric.closedBall (0 : StrongDual ℝ V) 1).Nonempty :=
      ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [ConvexBody.supportFun_zero_right]⟩⟩
    refine csSup_le hball_ne ?_
    rintro _ ⟨f, hf, rfl⟩
    dsimp only
    by_cases hf0 : f = 0
    · subst hf0
      simp only [ConvexBody.supportFun_zero_right, sub_zero, abs_zero]
      obtain ⟨_, ⟨g, hg, rfl⟩⟩ := hsph_ne
      exact (abs_nonneg _).trans (le_csSup hbdd ⟨g, hg, rfl⟩)
    · have hfn_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf0
      rw [mem_closedBall_zero_iff] at hf
      let g : StrongDual ℝ V := ‖f‖⁻¹ • f
      have hg_norm : ‖g‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hfn_pos.le),
          inv_mul_cancel₀ hfn_pos.ne']
      have hfg : f = ‖f‖ • g := by
        rw [smul_smul, mul_inv_cancel₀ hfn_pos.ne', one_smul]
      have habs :
          |K.supportFun f - L.supportFun f| = ‖f‖ * |K.supportFun g - L.supportFun g| := by
        conv_lhs => rw [hfg]
        rw [K.supportFun_smul_of_nonneg g hfn_pos.le,
          L.supportFun_smul_of_nonneg g hfn_pos.le, ← mul_sub, abs_mul,
          abs_of_nonneg hfn_pos.le]
      rw [habs]
      calc ‖f‖ * |K.supportFun g - L.supportFun g|
          ≤ 1 * |K.supportFun g - L.supportFun g| :=
            mul_le_mul_of_nonneg_right hf (abs_nonneg _)
        _ = |K.supportFun g - L.supportFun g| := one_mul _
        _ ≤ sSup ((fun h : StrongDual ℝ V ↦ |K.supportFun h - L.supportFun h|) ''
              Metric.sphere (0 : StrongDual ℝ V) 1) :=
            le_csSup hbdd ⟨g, mem_sphere_zero_iff_norm.mpr hg_norm, rfl⟩
  · have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
    have hKL : K = L := by
      apply ConvexBody.ext
      ext x
      constructor
      · intro _
        obtain ⟨y, hy⟩ := L.nonempty
        rwa [@Subsingleton.elim V hsub x y]
      · intro _
        obtain ⟨y, hy⟩ := K.nonempty
        rwa [@Subsingleton.elim V hsub x y]
    have hsph_empty : Metric.sphere (0 : StrongDual ℝ V) 1 = ∅ := by
      ext f
      simp only [mem_sphere_zero_iff_norm, Set.mem_empty_iff_false, iff_false]
      have hf0 : f = 0 := by
        ext x
        rw [@Subsingleton.elim V hsub x 0, map_zero, zero_apply]
      rw [hf0, norm_zero]
      exact zero_ne_one
    rw [hKL, ConvexBody.hausdorffDist_coe, dist_self, hsph_empty, Set.image_empty,
      Real.sSup_empty]

/-- The Hausdorff distance between convex bodies in a real Hilbert space equals the supremum of
`|K.innerSupportFun u - L.innerSupportFun u|` over the unit sphere of `E`. -/
theorem hausdorffDist_eq_sup_supportFunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K L : ConvexBody E) :
    Metric.hausdorffDist (K : Set E) (L : Set E) =
      sSup ((fun u : E ↦ |K.innerSupportFun u - L.innerSupportFun u|) ''
        Metric.sphere (0 : E) 1) := by
  rw [hausdorffDist_eq_sup_strongDual_sphere K L]
  congr 1
  ext r
  simp only [Set.mem_image, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
    refine ⟨u, ?_, ?_⟩
    · simpa only [LinearIsometryEquiv.norm_map] using hf
    · rw [K.innerSupportFun_eq_supportFun_toDual u, L.innerSupportFun_eq_supportFun_toDual u]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨InnerProductSpace.toDual ℝ E u, ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map]
      exact hu
    · rw [K.innerSupportFun_eq_supportFun_toDual u, L.innerSupportFun_eq_supportFun_toDual u]

/-- Pointwise unit-sphere support-function difference bound by Hausdorff distance:
for `‖u‖ = 1`, `|K.innerSupportFun u - L.innerSupportFun u| ≤
  Metric.hausdorffDist (K : Set E) L`. -/
theorem abs_innerSupportFun_sub_le_hausdorffDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K L : ConvexBody E) {u : E} (hu : ‖u‖ = 1) :
    |K.innerSupportFun u - L.innerSupportFun u| ≤
      Metric.hausdorffDist (K : Set E) (L : Set E) := by
  rw [hausdorffDist_eq_sup_supportFunction K L]
  have hbdd :
      BddAbove ((fun v : E ↦ |K.innerSupportFun v - L.innerSupportFun v|) ''
        Metric.sphere (0 : E) 1) := by
    refine ⟨K.circumradius + L.circumradius, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have hKv : |K.innerSupportFun v| ≤ K.circumradius := by
      simpa [K.innerSupportFun_zero, sub_zero, hv1, mul_one] using
        K.abs_innerSupportFun_sub_le_circumradius_mul_norm v 0
    have hLv : |L.innerSupportFun v| ≤ L.circumradius := by
      simpa [L.innerSupportFun_zero, sub_zero, hv1, mul_one] using
        L.abs_innerSupportFun_sub_le_circumradius_mul_norm v 0
    calc |K.innerSupportFun v - L.innerSupportFun v|
        ≤ |K.innerSupportFun v| + |L.innerSupportFun v| := abs_sub _ _
      _ ≤ K.circumradius + L.circumradius := add_le_add hKv hLv
  exact le_csSup hbdd ⟨u, mem_sphere_zero_iff_norm.mpr hu, rfl⟩

/-- Two convex bodies in a real Hilbert space have zero Hausdorff distance if and only if their
inner support functions coincide everywhere. -/
theorem hausdorffDist_eq_zero_iff_innerSupportFun_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K L : ConvexBody E) :
    Metric.hausdorffDist (K : Set E) (L : Set E) = 0 ↔
      K.innerSupportFun = L.innerSupportFun := by
  rw [ConvexBody.hausdorffDist_coe, dist_eq_zero, ConvexBody.eq_iff_supportFun_eq]
  constructor
  · intro h
    ext u
    rw [K.innerSupportFun_eq_supportFun_toDual u, L.innerSupportFun_eq_supportFun_toDual u, h]
  · intro h
    ext f
    obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
    rw [← K.innerSupportFun_eq_supportFun_toDual u, ← L.innerSupportFun_eq_supportFun_toDual u, h]

/-- Operator-norm Lipschitz bound for Hausdorff distance under `ConvexBody.map`:
`Metric.hausdorffDist (K.map T) (L.map T) ≤ ‖T‖ * Metric.hausdorffDist K L`. -/
theorem hausdorffDist_map_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) (K L : ConvexBody E) :
    Metric.hausdorffDist ((K.map T : ConvexBody F) : Set F)
      ((L.map T : ConvexBody F) : Set F) ≤
        ‖T‖ * Metric.hausdorffDist (K : Set E) (L : Set E) := by
  rw [ConvexBody.hausdorffDist_coe, ConvexBody.hausdorffDist_coe,
    (K.map T).dist_eq_sSup_closedBall_abs_supportFun_sub (L.map T)]
  have hne :
      ((fun g : StrongDual ℝ F ↦ |(K.map T).supportFun g - (L.map T).supportFun g|) ''
        Metric.closedBall (0 : StrongDual ℝ F) 1).Nonempty :=
    ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [ConvexBody.supportFun_zero_right]⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨g, hg, rfl⟩
  dsimp only
  rw [ConvexBody.supportFun_map T K g, ConvexBody.supportFun_map T L g]
  by_cases hT0 : ‖T‖ = 0
  · have hgT0 : g.comp T = 0 := by
      rw [← norm_eq_zero]
      have hle : ‖g.comp T‖ ≤ ‖g‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le g T
      rw [hT0, mul_zero] at hle
      exact le_antisymm hle (norm_nonneg _)
    rw [hgT0, K.supportFun_zero_right, L.supportFun_zero_right, sub_zero, abs_zero, hT0, zero_mul]
  · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
    rw [mem_closedBall_zero_iff] at hg
    let f : StrongDual ℝ E := ‖T‖⁻¹ • (g.comp T)
    have hf_mem : f ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTpos.le)]
      calc ‖T‖⁻¹ * ‖g.comp T‖
          ≤ ‖T‖⁻¹ * (‖g‖ * ‖T‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le g T)
              (inv_nonneg.mpr hTpos.le)
        _ ≤ ‖T‖⁻¹ * (1 * ‖T‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg hTpos.le)
              (inv_nonneg.mpr hTpos.le)
        _ = 1 := by rw [one_mul, inv_mul_cancel₀ hTpos.ne']
    have hcomp : g.comp T = ‖T‖ • f := by
      rw [smul_smul, mul_inv_cancel₀ hTpos.ne', one_smul]
    rw [hcomp, K.supportFun_smul_of_nonneg f hTpos.le, L.supportFun_smul_of_nonneg f hTpos.le,
      ← mul_sub, abs_mul, abs_of_nonneg hTpos.le]
    refine mul_le_mul_of_nonneg_left ?_ hTpos.le
    rw [K.dist_eq_sSup_closedBall_abs_supportFun_sub L]
    exact le_csSup (bddAbove_strongDual_closedBall_abs_supportFun_sub K L) ⟨f, hf_mem, rfl⟩

/-- Minkowski subadditivity of Hausdorff distance on convex bodies via support functions:
`Metric.hausdorffDist (K₁ + K₂) (L₁ + L₂) ≤
  Metric.hausdorffDist K₁ L₁ + Metric.hausdorffDist K₂ L₂`. -/
theorem hausdorffDist_add_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K₁ K₂ L₁ L₂ : ConvexBody V) :
    Metric.hausdorffDist ((K₁ + K₂ : ConvexBody V) : Set V)
      ((L₁ + L₂ : ConvexBody V) : Set V) ≤
        Metric.hausdorffDist (K₁ : Set V) (L₁ : Set V) +
          Metric.hausdorffDist (K₂ : Set V) (L₂ : Set V) := by
  rw [ConvexBody.hausdorffDist_coe, ConvexBody.hausdorffDist_coe, ConvexBody.hausdorffDist_coe]
  exact ConvexBody.dist_add_add_le K₁ K₂ L₁ L₂

/-- Homogeneity of Hausdorff distance under real scalar dilation of convex bodies:
`Metric.hausdorffDist (c • K) (c • L) = |c| * Metric.hausdorffDist K L`. -/
theorem hausdorffDist_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ℝ) (K L : ConvexBody V) :
    Metric.hausdorffDist ((c • K : ConvexBody V) : Set V) ((c • L : ConvexBody V) : Set V) =
      |c| * Metric.hausdorffDist (K : Set V) (L : Set V) := by
  rw [ConvexBody.hausdorffDist_coe, ConvexBody.hausdorffDist_coe]
  exact ConvexBody.dist_smul c K L

end HausdorffSupportBridge

/-! ### Section 3: Mean Width via Support-Function Difference -/

section MeanWidthSection

/-- The mean width of a convex body `K` in a finite-dimensional real inner product space `E`,
defined as the spherical integral of the directional width `H_K(u) + H_K(-u)` with respect to
`TauCeti.Probability.uniformSphereMeasure E`. -/
@[expose] noncomputable def meanWidth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) : ℝ :=
  ∫ u : Metric.sphere (0 : E) 1, (K.innerSupportFun u.1 + K.innerSupportFun (-u.1))
    ∂TauCeti.Probability.uniformSphereMeasure E

/-- Definitional unfolding of `meanWidth`. -/
theorem meanWidth_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : ConvexBody E) :
    meanWidth K =
      ∫ u : Metric.sphere (0 : E) 1, (K.innerSupportFun u.1 + K.innerSupportFun (-u.1))
        ∂TauCeti.Probability.uniformSphereMeasure E :=
  rfl

private lemma integrable_neg_innerSupportFun_uniformSphereMeasure {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : ConvexBody E) :
    Integrable (fun u : Metric.sphere (0 : E) 1 ↦ K.innerSupportFun (-u.1))
      (TauCeti.Probability.uniformSphereMeasure E) :=
  ((K.continuous_innerSupportFun.comp continuous_neg).comp
    continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_neg_innerSupportFun_eq_meanRadius {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : ConvexBody E) :
    (∫ u : Metric.sphere (0 : E) 1, K.innerSupportFun (-u.1)
      ∂TauCeti.Probability.uniformSphereMeasure E) = K.meanRadius := by
  rw [ConvexBody.meanRadius_def]
  let g : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map (LinearIsometryEquiv.neg ℝ) fun x hx ↦ by simpa using hx
  have hg : Measurable g :=
    (LinearIsometryEquiv.neg ℝ).continuous.measurable.subtype_map _
  have hmap := integral_map (μ := TauCeti.Probability.uniformSphereMeasure E)
    (φ := g) hg.aemeasurable K.continuous_innerSupportFun_on_sphere.aestronglyMeasurable
  rw [(LinearIsometryEquiv.neg ℝ).map_uniformSphereMeasure] at hmap
  rw [hmap]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Identity relating mean width and mean radius: `meanWidth K = 2 * K.meanRadius`. -/
theorem meanWidth_eq_two_mul_meanRadius {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) :
    meanWidth K = 2 * K.meanRadius := by
  rw [meanWidth_def, integral_add K.integrable_innerSupportFun_uniformSphereMeasure
    (integrable_neg_innerSupportFun_uniformSphereMeasure K),
    ← ConvexBody.meanRadius_def, integral_neg_innerSupportFun_eq_meanRadius, two_mul]

/-- The mean width of `K` equals the mean radius of the central difference body
`K + (-1 : ℝ) • K`. -/
theorem meanWidth_eq_meanRadius_diffBody {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ConvexBody E) :
    meanWidth K = (K + (-1 : ℝ) • K).meanRadius := by
  have hneg : (-1 : ℝ) • K =
      K.map (LinearIsometryEquiv.neg ℝ).toLinearIsometry.toContinuousLinearMap := by
    apply ConvexBody.ext
    ext x
    simp only [ConvexBody.coe_smul, ConvexBody.coe_map, Set.mem_smul_set, Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by simp⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, by simp⟩
  rw [ConvexBody.meanRadius_add, hneg, ConvexBody.meanRadius_map_linearIsometryEquiv,
    ← two_mul, meanWidth_eq_two_mul_meanRadius]

/-- Difference-integral representation of mean width:
`meanWidth K - meanWidth L = 2 * ∫ u, (K.innerSupportFun u - L.innerSupportFun u) ∂σ`. -/
theorem meanWidth_via_supportFunction_diff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K L : ConvexBody E) :
    meanWidth K - meanWidth L =
      2 * ∫ u : Metric.sphere (0 : E) 1, (K.innerSupportFun u.1 - L.innerSupportFun u.1)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [meanWidth_eq_two_mul_meanRadius, meanWidth_eq_two_mul_meanRadius, ← mul_sub,
    ConvexBody.meanRadius_def, ConvexBody.meanRadius_def,
    ← integral_sub K.integrable_innerSupportFun_uniformSphereMeasure
      L.integrable_innerSupportFun_uniformSphereMeasure]

/-- Global Lipschitz-2 stability of mean width with respect to Hausdorff distance:
`|meanWidth K - meanWidth L| ≤ 2 * Metric.hausdorffDist (K : Set E) (L : Set E)`. -/
theorem abs_meanWidth_sub_le_two_mul_hausdorffDist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K L : ConvexBody E) :
    |meanWidth K - meanWidth L| ≤ 2 * Metric.hausdorffDist (K : Set E) (L : Set E) := by
  by_cases hnt : Nontrivial E
  · have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure E) :=
      TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
    rw [meanWidth_via_supportFunction_diff, abs_mul, abs_of_nonneg zero_le_two]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hnorm :
        |∫ u : Metric.sphere (0 : E) 1, (K.innerSupportFun u.1 - L.innerSupportFun u.1)
          ∂TauCeti.Probability.uniformSphereMeasure E| ≤
        ∫ u : Metric.sphere (0 : E) 1, |K.innerSupportFun u.1 - L.innerSupportFun u.1|
          ∂TauCeti.Probability.uniformSphereMeasure E := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun u : Metric.sphere (0 : E) 1 ↦ K.innerSupportFun u.1 - L.innerSupportFun u.1)
    have hint_abs :
        Integrable (fun u : Metric.sphere (0 : E) 1 ↦
          |K.innerSupportFun u.1 - L.innerSupportFun u.1|)
          (TauCeti.Probability.uniformSphereMeasure E) :=
      (K.integrable_innerSupportFun_uniformSphereMeasure.sub
        L.integrable_innerSupportFun_uniformSphereMeasure).norm
    have hle :
        (∫ u : Metric.sphere (0 : E) 1, |K.innerSupportFun u.1 - L.innerSupportFun u.1|
          ∂TauCeti.Probability.uniformSphereMeasure E) ≤
        Metric.hausdorffDist (K : Set E) (L : Set E) := by
      have hmono := integral_mono hint_abs
        (integrable_const (Metric.hausdorffDist (K : Set E) (L : Set E)))
        (fun u ↦ abs_innerSupportFun_sub_le_hausdorffDist K L (mem_sphere_zero_iff_norm.mp u.2))
      simpa only [integral_const, probReal_univ, one_smul] using hmono
    exact hnorm.trans hle
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    have hempty : IsEmpty (Metric.sphere (0 : E) 1) :=
      ⟨fun ⟨u, hu⟩ ↦ by
        rw [@Subsingleton.elim E hsub u 0, mem_sphere_zero_iff_norm, norm_zero] at hu
        exact one_ne_zero hu.symm⟩
    rw [meanWidth_def, meanWidth_def, integral_of_isEmpty, integral_of_isEmpty, sub_zero,
      abs_zero]
    exact mul_nonneg zero_le_two Metric.hausdorffDist_nonneg

/-- Nonnegativity of mean width: `0 ≤ meanWidth K`. -/
theorem meanWidth_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : ConvexBody E) :
    0 ≤ meanWidth K := by
  rw [meanWidth_def]
  refine integral_nonneg fun u ↦ ?_
  change (0 : ℝ) ≤ K.innerSupportFun u.1 + K.innerSupportFun (-u.1)
  obtain ⟨x, hx⟩ := K.nonempty
  have h1 : ⟪x, u.1⟫ ≤ K.innerSupportFun u.1 := K.inner_le_innerSupportFun u.1 hx
  have h2 : -⟪x, u.1⟫ ≤ K.innerSupportFun (-u.1) := by
    simpa [inner_neg_right] using K.inner_le_innerSupportFun (-u.1) hx
  linarith

/-- Additivity of mean width under Minkowski addition:
`meanWidth (K + L) = meanWidth K + meanWidth L`. -/
theorem meanWidth_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K L : ConvexBody E) :
    meanWidth (K + L) = meanWidth K + meanWidth L := by
  rw [meanWidth_eq_two_mul_meanRadius, meanWidth_eq_two_mul_meanRadius,
    meanWidth_eq_two_mul_meanRadius, ConvexBody.meanRadius_add, mul_add]

/-- Positive homogeneity of mean width under nonnegative scalar dilation:
`meanWidth (c • K) = c * meanWidth K` for `0 ≤ c`. -/
theorem meanWidth_smul_of_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : 0 ≤ c)
    (K : ConvexBody E) :
    meanWidth (c • K) = c * meanWidth K := by
  rw [meanWidth_eq_two_mul_meanRadius, meanWidth_eq_two_mul_meanRadius,
    ConvexBody.meanRadius_smul_of_nonneg hc]
  ring

/-- Translation invariance of mean width under Minkowski addition with a singleton `{v}`:
`meanWidth (ConvexBody.singleton v + K) = meanWidth K`. -/
theorem meanWidth_vadd_singleton {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) (K : ConvexBody E) :
    meanWidth (ConvexBody.singleton v + K) = meanWidth K := by
  have hsing : meanWidth (ConvexBody.singleton v) = 0 := by
    rw [meanWidth_def]
    have hval : ∀ w : E, (ConvexBody.singleton v).innerSupportFun w = ⟪v, w⟫ := by
      intro w
      rw [ConvexBody.innerSupportFun_def, ConvexBody.coe_singleton, Set.image_singleton,
        csSup_singleton]
    have hfn :
        (fun u : Metric.sphere (0 : E) 1 ↦
          (ConvexBody.singleton v).innerSupportFun u.1 +
            (ConvexBody.singleton v).innerSupportFun (-u.1)) =
          fun _ ↦ (0 : ℝ) := by
      ext u
      simp only [hval, inner_neg_right, add_neg_cancel]
    rw [hfn, integral_zero]
  rw [meanWidth_add, hsing, zero_add]

/-- Orthogonal/isometric invariance of mean width under linear isometry equivalences. -/
theorem meanWidth_map_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E ≃ₗᵢ[ℝ] E) (K : ConvexBody E) :
    meanWidth (K.map f.toLinearIsometry.toContinuousLinearMap) = meanWidth K := by
  rw [meanWidth_eq_two_mul_meanRadius, meanWidth_eq_two_mul_meanRadius,
    ConvexBody.meanRadius_map_linearIsometryEquiv]

/-- Monotonicity of mean width under convex-body inclusion: `K ≤ L → meanWidth K ≤ meanWidth L`. -/
theorem meanWidth_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K L : ConvexBody E} (hKL : K ≤ L) :
    meanWidth K ≤ meanWidth L := by
  rw [meanWidth_eq_two_mul_meanRadius, meanWidth_eq_two_mul_meanRadius]
  exact mul_le_mul_of_nonneg_left (ConvexBody.meanRadius_le_of_le hKL) zero_le_two

/-- Mean width of a closed ball `ConvexBody.closedBall x₀ hr` equals `2 * r`. -/
@[simp, grind =]
theorem meanWidth_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (x₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    meanWidth (ConvexBody.closedBall x₀ _ hr) = 2 * r := by
  have hdecomp : ConvexBody.closedBall x₀ _ hr =
      ConvexBody.singleton x₀ + ConvexBody.closedBall (0 : E) _ hr := by
    apply ConvexBody.ext
    ext x
    simp only [ConvexBody.coe_closedBall, ConvexBody.coe_add, ConvexBody.coe_singleton,
      Set.mem_add, Set.mem_singleton_iff, exists_eq_left, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      refine ⟨x - x₀, ?_, add_sub_cancel x₀ x⟩
      rwa [← dist_eq_norm]
    · rintro ⟨z, hz, rfl⟩
      simpa [dist_eq_norm] using hz
  rw [hdecomp, meanWidth_vadd_singleton, meanWidth_eq_two_mul_meanRadius,
    ConvexBody.meanRadius_closedBall hr]

/-- Mean width of a convex body never exceeds its metric diameter:
`meanWidth K ≤ Metric.diam (K : Set E)`. -/
theorem meanWidth_le_diam {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : ConvexBody E) :
    meanWidth K ≤ Metric.diam (K : Set E) := by
  by_cases hnt : Nontrivial E
  · have hprob : IsProbabilityMeasure (TauCeti.Probability.uniformSphereMeasure E) :=
      TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
    rw [meanWidth_def]
    have hint :
        Integrable (fun u : Metric.sphere (0 : E) 1 ↦
          K.innerSupportFun u.1 + K.innerSupportFun (-u.1))
          (TauCeti.Probability.uniformSphereMeasure E) :=
      K.integrable_innerSupportFun_uniformSphereMeasure.add
        (integrable_neg_innerSupportFun_uniformSphereMeasure K)
    have hpt :
        ∀ u : Metric.sphere (0 : E) 1,
          K.innerSupportFun u.1 + K.innerSupportFun (-u.1) ≤ Metric.diam (K : Set E) := by
      intro u
      obtain ⟨x, hx, hux⟩ := K.exists_mem_inner_eq_innerSupportFun u.1
      obtain ⟨y, hy, huy⟩ := K.exists_mem_inner_eq_innerSupportFun (-u.1)
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have h1 : K.innerSupportFun u.1 + K.innerSupportFun (-u.1) = ⟪x - y, u.1⟫ := by
        rw [← hux, ← huy, inner_neg_right, inner_sub_left, sub_eq_add_neg]
      have h2 : ⟪x - y, u.1⟫ ≤ dist x y := by
        simpa [hu1, dist_eq_norm] using real_inner_le_norm (x - y) u.1
      exact h1.trans_le (h2.trans (Metric.dist_le_diam_of_mem K.isBounded hx hy))
    have hmono := integral_mono hint (integrable_const (Metric.diam (K : Set E))) hpt
    simpa only [integral_const, probReal_univ, one_smul] using hmono
  · have hsub : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    have hempty : IsEmpty (Metric.sphere (0 : E) 1) :=
      ⟨fun ⟨u, hu⟩ ↦ by
        rw [@Subsingleton.elim E hsub u 0, mem_sphere_zero_iff_norm, norm_zero] at hu
        exact one_ne_zero hu.symm⟩
    rw [meanWidth_def, integral_of_isEmpty]
    exact Metric.diam_nonneg

end MeanWidthSection

/-! ### Section 4: Directional Width vs. Affine Diameter -/

section AffineDiameterSupportBridge

/-- Characterization of `Convex.IsAffineDiameter (K : Set E) a b` in terms of unit normal
vectors and `ConvexBody.innerSupportFun`. -/
theorem isAffineDiameter_iff_innerSupportFun {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (a b : E) :
    Convex.IsAffineDiameter (K : Set E) a b ↔
      a ∈ K ∧ b ∈ K ∧ ∃ u : E, ‖u‖ = 1 ∧
        ⟪b, u⟫ = K.innerSupportFun u ∧
        ⟪a, -u⟫ = K.innerSupportFun (-u) ∧
        0 < K.innerSupportFun u + K.innerSupportFun (-u) := by
  rw [Convex.isAffineDiameter_iff]
  constructor
  · rintro ⟨ha, hb, w, hw0, hmax, hmin, hlt⟩
    have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : E := ‖w‖⁻¹ • w
    have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hw0
    have hbu : ⟪b, u⟫ = K.innerSupportFun u := by
      refine le_antisymm (K.inner_le_innerSupportFun u hb) ?_
      refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
      simp only [u, real_inner_smul_right]
      exact mul_le_mul_of_nonneg_left (hmax x hx) (inv_nonneg.mpr hwn_pos.le)
    have hau : ⟪a, -u⟫ = K.innerSupportFun (-u) := by
      refine le_antisymm (K.inner_le_innerSupportFun (-u) ha) ?_
      refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
      simp only [u, inner_neg_right, real_inner_smul_right]
      exact neg_le_neg (mul_le_mul_of_nonneg_left (hmin x hx) (inv_nonneg.mpr hwn_pos.le))
    refine ⟨ha, hb, u, hu1, hbu, hau, ?_⟩
    rw [← hbu, ← hau]
    simp only [u, inner_neg_right, real_inner_smul_right]
    have hpos : 0 < ‖w‖⁻¹ * (⟪b, w⟫ - ⟪a, w⟫) :=
      mul_pos (inv_pos.mpr hwn_pos) (sub_pos.mpr hlt)
    linarith
  · rintro ⟨ha, hb, u, hu1, hbu, hau, hpos⟩
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu1
      exact zero_ne_one hu1
    refine ⟨ha, hb, u, hu0, ?_, ?_, ?_⟩
    · intro x hx
      rw [hbu]
      exact K.inner_le_innerSupportFun u hx
    · intro x hx
      have hneg : ⟪x, -u⟫ ≤ K.innerSupportFun (-u) := K.inner_le_innerSupportFun (-u) hx
      rw [← hau, inner_neg_right, inner_neg_right] at hneg
      linarith
    · rw [← hbu, ← hau, inner_neg_right] at hpos
      linarith

/-- If `a` and `b` lie in the opposite supporting faces of `K` along unit vector `u`, then the
directional width of `K` along `u` is bounded above by `dist a b`. -/
theorem supportWidth_le_dist_of_mem_supportFace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ConvexBody E} {u a b : E} (hu : ‖u‖ = 1)
    (ha : a ∈ K.supportFace (-InnerProductSpace.toDual ℝ E u))
    (hb : b ∈ K.supportFace (InnerProductSpace.toDual ℝ E u)) :
    K.width (InnerProductSpace.toDual ℝ E u) ≤ dist a b := by
  rw [ConvexBody.mem_supportFace, neg_apply] at ha
  rw [ConvexBody.mem_supportFace] at hb
  rw [ConvexBody.width_def]
  have h1 : K.supportFun (InnerProductSpace.toDual ℝ E u) = ⟪b, u⟫ := by
    rw [← hb.2, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have h2 : K.supportFun (-InnerProductSpace.toDual ℝ E u) = -⟪a, u⟫ := by
    rw [← ha.2, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  calc K.supportFun (InnerProductSpace.toDual ℝ E u) +
        K.supportFun (-InnerProductSpace.toDual ℝ E u)
      = ⟪b, u⟫ + -⟪a, u⟫ := by rw [h1, h2]
    _ = ⟪b - a, u⟫ := by rw [inner_sub_left, sub_eq_add_neg]
    _ ≤ ‖b - a‖ * ‖u‖ := real_inner_le_norm (b - a) u
    _ = dist a b := by rw [hu, mul_one, dist_comm, dist_eq_norm]

/-- Every affine diameter `(a, b)` of `K` admits a unit normal `u` placing `a` and `b` on opposite
supporting faces with strictly positive directional width bounded above by `dist a b`. -/
theorem affineDiameter_ge_supportWidth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : ConvexBody E) (a b : E)
    (h : Convex.IsAffineDiameter (K : Set E) a b) :
    ∃ u : E, ‖u‖ = 1 ∧
      a ∈ K.supportFace (-InnerProductSpace.toDual ℝ E u) ∧
      b ∈ K.supportFace (InnerProductSpace.toDual ℝ E u) ∧
      0 < K.width (InnerProductSpace.toDual ℝ E u) ∧
      K.width (InnerProductSpace.toDual ℝ E u) ≤ dist a b := by
  obtain ⟨haK, hbK, u, hu1, hbu, hau, hpos⟩ :=
    (isAffineDiameter_iff_innerSupportFun K a b).mp h
  have ha_face : a ∈ K.supportFace (-InnerProductSpace.toDual ℝ E u) := by
    rw [ConvexBody.mem_supportFace]
    refine ⟨haK, ?_⟩
    rw [← map_neg (InnerProductSpace.toDual ℝ E) u, ← K.innerSupportFun_eq_supportFun_toDual (-u),
      ← hau, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hb_face : b ∈ K.supportFace (InnerProductSpace.toDual ℝ E u) := by
    rw [ConvexBody.mem_supportFace]
    refine ⟨hbK, ?_⟩
    rw [← K.innerSupportFun_eq_supportFun_toDual u, ← hbu, InnerProductSpace.toDual_apply_apply,
      real_inner_comm]
  have hwidth_pos : 0 < K.width (InnerProductSpace.toDual ℝ E u) := by
    rw [ConvexBody.width_def, ← map_neg (InnerProductSpace.toDual ℝ E) u,
      ← K.innerSupportFun_eq_supportFun_toDual u, ← K.innerSupportFun_eq_supportFun_toDual (-u)]
    exact hpos
  exact ⟨u, hu1, ha_face, hb_face, hwidth_pos,
    supportWidth_le_dist_of_mem_supportFace hu1 ha_face hb_face⟩

/-- Every diametral pair `(a, b)` of a convex body `K` with `0 < Metric.diam (K : Set E)` is an
affine diameter of `K`. -/
theorem isAffineDiameter_of_dist_eq_diam {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} {a b : E} (ha : a ∈ K) (hb : b ∈ K)
    (hdist : dist a b = Metric.diam (K : Set E)) (hdiam : 0 < Metric.diam (K : Set E)) :
    Convex.IsAffineDiameter (K : Set E) a b := by
  have hba_pos : 0 < ‖b - a‖ := by
    rw [← dist_eq_norm, dist_comm, hdist]
    exact hdiam
  have hba_ne : b - a ≠ 0 := norm_pos_iff.mp hba_pos
  have hba_norm : ‖b - a‖ = dist a b := by rw [← dist_eq_norm, dist_comm]
  refine ⟨ha, hb, b - a, hba_ne, ?_, ?_, ?_⟩
  · intro x hx
    have hxa : ‖x - a‖ ≤ ‖b - a‖ := by
      rw [← dist_eq_norm, hba_norm, hdist]
      exact Metric.dist_le_diam_of_mem K.isBounded hx ha
    have hcs : ⟪x - a, b - a⟫ ≤ ‖b - a‖ ^ 2 := by
      calc ⟪x - a, b - a⟫ ≤ ‖x - a‖ * ‖b - a‖ := real_inner_le_norm (x - a) (b - a)
        _ ≤ ‖b - a‖ * ‖b - a‖ := mul_le_mul_of_nonneg_right hxa hba_pos.le
        _ = ‖b - a‖ ^ 2 := (sq _).symm
    have hid : ⟪x - a, b - a⟫ = ⟪x, b - a⟫ - ⟪a, b - a⟫ := inner_sub_left x a (b - a)
    have hsq : ‖b - a‖ ^ 2 = ⟪b, b - a⟫ - ⟪a, b - a⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    linarith
  · intro x hx
    have hbx : ‖b - x‖ ≤ ‖b - a‖ := by
      rw [← dist_eq_norm, hba_norm, hdist]
      exact Metric.dist_le_diam_of_mem K.isBounded hb hx
    have hcs : ⟪b - x, b - a⟫ ≤ ‖b - a‖ ^ 2 := by
      calc ⟪b - x, b - a⟫ ≤ ‖b - x‖ * ‖b - a‖ := real_inner_le_norm (b - x) (b - a)
        _ ≤ ‖b - a‖ * ‖b - a‖ := mul_le_mul_of_nonneg_right hbx hba_pos.le
        _ = ‖b - a‖ ^ 2 := (sq _).symm
    have hid : ⟪b - x, b - a⟫ = ⟪b, b - a⟫ - ⟪x, b - a⟫ := inner_sub_left b x (b - a)
    have hsq : ‖b - a‖ ^ 2 = ⟪b, b - a⟫ - ⟪a, b - a⟫ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    linarith
  · have hsq : ⟪b, b - a⟫ - ⟪a, b - a⟫ = ‖b - a‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    have hpos : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos hba_pos
    linarith

/-- For any diametral pair `(a, b)` of `K` with `0 < Metric.diam (K : Set E)`, the directional width
of `K` along the unit chord direction `‖b - a‖⁻¹ • (b - a)` equals `dist a b`. -/
theorem width_of_dist_eq_diam {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {K : ConvexBody E} {a b : E} (ha : a ∈ K) (hb : b ∈ K)
    (hdist : dist a b = Metric.diam (K : Set E)) (hdiam : 0 < Metric.diam (K : Set E)) :
    K.width (InnerProductSpace.toDual ℝ E (‖b - a‖⁻¹ • (b - a))) = dist a b := by
  have hba_pos : 0 < ‖b - a‖ := by
    rw [← dist_eq_norm, dist_comm, hdist]
    exact hdiam
  let u : E := ‖b - a‖⁻¹ • (b - a)
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hba_pos)
  have hbu : ⟪b, u⟫ = K.innerSupportFun u := by
    refine le_antisymm (K.inner_le_innerSupportFun u hb) ?_
    refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    have hxa : ‖x - a‖ ≤ ‖b - a‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm b a, hdist]
      exact Metric.dist_le_diam_of_mem K.isBounded hx ha
    have hcs : ⟪x - a, b - a⟫ ≤ ‖b - a‖ ^ 2 := by
      calc ⟪x - a, b - a⟫ ≤ ‖x - a‖ * ‖b - a‖ := real_inner_le_norm (x - a) (b - a)
        _ ≤ ‖b - a‖ * ‖b - a‖ := mul_le_mul_of_nonneg_right hxa hba_pos.le
        _ = ‖b - a‖ ^ 2 := (sq _).symm
    have hxb : ⟪x, b - a⟫ ≤ ⟪b, b - a⟫ := by
      have hid : ⟪x - a, b - a⟫ = ⟪x, b - a⟫ - ⟪a, b - a⟫ := inner_sub_left x a (b - a)
      have hsq : ‖b - a‖ ^ 2 = ⟪b, b - a⟫ - ⟪a, b - a⟫ := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left]
      linarith
    simp only [u, real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left hxb (inv_nonneg.mpr hba_pos.le)
  have hau : ⟪a, -u⟫ = K.innerSupportFun (-u) := by
    refine le_antisymm (K.inner_le_innerSupportFun (-u) ha) ?_
    refine K.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    have hbx : ‖b - x‖ ≤ ‖b - a‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm b a, hdist]
      exact Metric.dist_le_diam_of_mem K.isBounded hb hx
    have hcs : ⟪b - x, b - a⟫ ≤ ‖b - a‖ ^ 2 := by
      calc ⟪b - x, b - a⟫ ≤ ‖b - x‖ * ‖b - a‖ := real_inner_le_norm (b - x) (b - a)
        _ ≤ ‖b - a‖ * ‖b - a‖ := mul_le_mul_of_nonneg_right hbx hba_pos.le
        _ = ‖b - a‖ ^ 2 := (sq _).symm
    have hax : ⟪a, b - a⟫ ≤ ⟪x, b - a⟫ := by
      have hid : ⟪b - x, b - a⟫ = ⟪b, b - a⟫ - ⟪x, b - a⟫ := inner_sub_left b x (b - a)
      have hsq : ‖b - a‖ ^ 2 = ⟪b, b - a⟫ - ⟪a, b - a⟫ := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left]
      linarith
    simp only [u, inner_neg_right, real_inner_smul_right]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hax (inv_nonneg.mpr hba_pos.le))
  have ha_face : a ∈ K.supportFace (-InnerProductSpace.toDual ℝ E u) := by
    rw [ConvexBody.mem_supportFace]
    refine ⟨ha, ?_⟩
    rw [← map_neg (InnerProductSpace.toDual ℝ E) u, ← K.innerSupportFun_eq_supportFun_toDual (-u),
      ← hau, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  have hb_face : b ∈ K.supportFace (InnerProductSpace.toDual ℝ E u) := by
    rw [ConvexBody.mem_supportFace]
    refine ⟨hb, ?_⟩
    rw [← K.innerSupportFun_eq_supportFun_toDual u, ← hbu, InnerProductSpace.toDual_apply_apply,
      real_inner_comm]
  refine le_antisymm (supportWidth_le_dist_of_mem_supportFace hu1 ha_face hb_face) ?_
  rw [ConvexBody.width_def, ← map_neg (InnerProductSpace.toDual ℝ E) u,
    ← K.innerSupportFun_eq_supportFun_toDual u, ← K.innerSupportFun_eq_supportFun_toDual (-u),
    ← hbu, ← hau]
  simp only [u, inner_neg_right, real_inner_smul_right]
  have hcalc : ‖b - a‖⁻¹ * ⟪b, b - a⟫ + -(‖b - a‖⁻¹ * ⟪a, b - a⟫) = dist a b := by
    rw [← sub_eq_add_neg, ← mul_sub, ← inner_sub_left,
      real_inner_self_eq_norm_sq, sq, ← mul_assoc, inv_mul_cancel₀ hba_pos.ne', one_mul,
      ← dist_eq_norm, dist_comm]
  exact hcalc.ge

/-- Every convex body `K` of strictly positive diameter admits an affine diameter `(a, b)`
attaining `dist a b = Metric.diam (K : Set E)`. -/
theorem exists_isAffineDiameter_dist_eq_diam {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (hdiam : 0 < Metric.diam (K : Set E)) :
    ∃ a b : E, Convex.IsAffineDiameter (K : Set E) a b ∧
      dist a b = Metric.diam (K : Set E) := by
  have hprod_cpt : IsCompact ((K : Set E) ×ˢ (K : Set E)) := K.isCompact.prod K.isCompact
  have hprod_ne : ((K : Set E) ×ˢ (K : Set E)).Nonempty := K.nonempty.prod K.nonempty
  obtain ⟨⟨a, b⟩, hab_mem, hab_max⟩ :=
    hprod_cpt.exists_isMaxOn hprod_ne continuous_dist.continuousOn
  have ha : a ∈ K := hab_mem.1
  have hb : b ∈ K := hab_mem.2
  have hdist : dist a b = Metric.diam (K : Set E) := by
    refine le_antisymm (Metric.dist_le_diam_of_mem K.isBounded ha hb) ?_
    refine Metric.diam_le_of_forall_dist_le dist_nonneg fun x hx y hy ↦ ?_
    exact hab_max (show (x, y) ∈ (K : Set E) ×ˢ (K : Set E) from ⟨hx, hy⟩)
  exact ⟨a, b, isAffineDiameter_of_dist_eq_diam ha hb hdist hdiam, hdist⟩

/-- The supremum of Euclidean lengths `dist a b` over all affine diameters `(a, b)` of `K`
(taking the value `0` when `K` is a singleton and admits no affine diameters). -/
@[expose] noncomputable def maxAffineDiameterLength {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) : ℝ :=
  sSup {d : ℝ | ∃ a b : E, Convex.IsAffineDiameter (K : Set E) a b ∧ d = dist a b}

/-- Definitional unfolding of `maxAffineDiameterLength`. -/
theorem maxAffineDiameterLength_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) :
    maxAffineDiameterLength K =
      sSup {d : ℝ | ∃ a b : E, Convex.IsAffineDiameter (K : Set E) a b ∧ d = dist a b} :=
  rfl

/-- For every convex body `K`, `maxAffineDiameterLength K = Metric.diam (K : Set E)`. -/
@[simp, grind =]
theorem maxAffineDiameterLength_eq_diam {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) :
    maxAffineDiameterLength K = Metric.diam (K : Set E) := by
  rw [maxAffineDiameterLength_def]
  rcases eq_or_lt_of_le (Metric.diam_nonneg (s := (K : Set E))) with h0 | hpos
  · have hsub : (K : Set E).Subsingleton := fun x hx y hy ↦
      dist_eq_zero.mp (le_antisymm
        ((Metric.dist_le_diam_of_mem K.isBounded hx hy).trans_eq h0.symm) dist_nonneg)
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    have hK_sing : (K : Set E) = {x₀} := hsub.eq_singleton_of_mem hx₀
    have hempty :
        {d : ℝ | ∃ a b : E, Convex.IsAffineDiameter (K : Set E) a b ∧ d = dist a b} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro a b had _
      rw [hK_sing] at had
      exact Convex.not_isAffineDiameter_singleton x₀ a b had
    rw [hempty, Real.sSup_empty, ← h0]
  · obtain ⟨a₀, b₀, had₀, hdist₀⟩ := exists_isAffineDiameter_dist_eq_diam K hpos
    have hbdd :
        BddAbove {d : ℝ | ∃ a b : E, Convex.IsAffineDiameter (K : Set E) a b ∧ d = dist a b} := by
      refine ⟨Metric.diam (K : Set E), ?_⟩
      rintro d ⟨a, b, had, rfl⟩
      exact Metric.dist_le_diam_of_mem K.isBounded had.mem_left had.mem_right
    refine le_antisymm ?_ (le_csSup hbdd ⟨a₀, b₀, had₀, hdist₀.symm⟩)
    refine csSup_le ⟨Metric.diam (K : Set E), ⟨a₀, b₀, had₀, hdist₀.symm⟩⟩ ?_
    rintro d ⟨a, b, had, rfl⟩
    exact Metric.dist_le_diam_of_mem K.isBounded had.mem_left had.mem_right

end AffineDiameterSupportBridge

/-! ### Section 5: Approximate Carathéodory Bounded by Affine Diameter -/

section ApproxCaratheodoryAffineDiameter

/-- **Affine-Diameter Maurey Approximate Carathéodory Inequality**: for any subset
`P ⊆ (K : Set E)` of a convex body `K` in a real inner product space `E`, any `k ≥ 1`, and any
`a ∈ convexHull ℝ P`, there exist `k` points `x₁, ..., xₖ ∈ P` whose unweighted average lies in
`Convex.boundedConvexHull ℝ k P` and satisfies
`‖a - (k : ℝ)⁻¹ • ∑ j, x j‖ ^ 2 ≤ maxAffineDiameterLength K ^ 2 / (2 * k)`. -/
theorem approxCaratheodory_bounded_by_affineDiameter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) {P : Set E} (hP : P ⊆ (K : Set E))
    {k : ℕ} (hk : 1 ≤ k) {a : E} (ha : a ∈ convexHull ℝ P) :
    ∃ x : Fin k → E,
      (∀ j, x j ∈ P) ∧
      (k : ℝ)⁻¹ • ∑ j, x j ∈ Convex.boundedConvexHull ℝ k P ∧
      ‖a - (k : ℝ)⁻¹ • ∑ j, x j‖ ^ 2 ≤ maxAffineDiameterLength K ^ 2 / (2 * k) := by
  have hbdd : Bornology.IsBounded P := K.isBounded.subset hP
  obtain ⟨x, hxP, hsq⟩ := Convex.exists_fin_empirical_norm_sub_sq_le hk hbdd ha
  refine ⟨x, hxP, Convex.inv_natCast_smul_sum_mem_boundedConvexHull hk hxP, ?_⟩
  have hdiam_le : Metric.diam P ≤ maxAffineDiameterLength K := by
    rw [maxAffineDiameterLength_eq_diam]
    exact Metric.diam_mono hP K.isBounded
  have hsq_le : Metric.diam P ^ 2 ≤ maxAffineDiameterLength K ^ 2 := by
    nlinarith [Metric.diam_nonneg (s := P)]
  exact hsq.trans (div_le_div_of_nonneg_right hsq_le (by positivity))

/-- Joint realization of an affine diameter `(p, q)` of `K` and Maurey $k$-term empirical
approximation error bounded by `dist p q ^ 2 / (2 * k)`. -/
theorem exists_isAffineDiameter_and_approxCaratheodory {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (hdiam : 0 < Metric.diam (K : Set E)) :
    ∃ p q : E, Convex.IsAffineDiameter (K : Set E) p q ∧
      ∀ {P : Set E}, P ⊆ (K : Set E) → ∀ {k : ℕ}, 1 ≤ k → ∀ {a : E},
        a ∈ convexHull ℝ P →
        ∃ b ∈ Convex.boundedConvexHull ℝ k P, ‖a - b‖ ^ 2 ≤ dist p q ^ 2 / (2 * k) := by
  obtain ⟨p, q, hpq, hdist⟩ := exists_isAffineDiameter_dist_eq_diam K hdiam
  refine ⟨p, q, hpq, fun {P} hP {k} hk {a} ha ↦ ?_⟩
  obtain ⟨x, _, hb_mem, hsq⟩ := approxCaratheodory_bounded_by_affineDiameter K hP hk ha
  rw [maxAffineDiameterLength_eq_diam, ← hdist] at hsq
  exact ⟨(k : ℝ)⁻¹ • ∑ j, x j, hb_mem, hsq⟩

/-- Hausdorff distance bound for $k$-term convex hulls generating a convex body `K`:
`Metric.hausdorffDist (K : Set E) (Convex.boundedConvexHull ℝ k P) ≤`
`maxAffineDiameterLength K / √(2k)`. -/
theorem hausdorffDist_boundedConvexHull_le_affineDiameter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) {P : Set E} (hP : P ⊆ (K : Set E))
    (hconv : convexHull ℝ P = (K : Set E)) {k : ℕ} (hk : 1 ≤ k) :
    Metric.hausdorffDist (K : Set E) (Convex.boundedConvexHull ℝ k P) ≤
      maxAffineDiameterLength K / Real.sqrt (2 * k) := by
  have hr_nonneg : 0 ≤ maxAffineDiameterLength K / Real.sqrt (2 * k) := by
    have hdiam_nonneg : 0 ≤ maxAffineDiameterLength K := by
      rw [maxAffineDiameterLength_eq_diam]
      exact Metric.diam_nonneg
    positivity
  refine Metric.hausdorffDist_le_of_infDist hr_nonneg (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · have ha_conv : a ∈ convexHull ℝ P := hconv ▸ ha
    obtain ⟨x, _, hb_mem, hsq⟩ := approxCaratheodory_bounded_by_affineDiameter K hP hk ha_conv
    have h2k_pos : (0 : ℝ) < 2 * k := by positivity
    have hdist_sq :
        dist a ((k : ℝ)⁻¹ • ∑ j, x j) ^ 2 ≤
          (maxAffineDiameterLength K / Real.sqrt (2 * k)) ^ 2 := by
      rw [dist_eq_norm, div_pow, Real.sq_sqrt h2k_pos.le]
      exact hsq
    have hdist_le :
        dist a ((k : ℝ)⁻¹ • ∑ j, x j) ≤ maxAffineDiameterLength K / Real.sqrt (2 * k) := by
      have h1 : Real.sqrt (dist a ((k : ℝ)⁻¹ • ∑ j, x j) ^ 2) ≤
          Real.sqrt ((maxAffineDiameterLength K / Real.sqrt (2 * k)) ^ 2) :=
        Real.sqrt_le_sqrt hdist_sq
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hr_nonneg] at h1
    exact (Metric.infDist_le_dist_of_mem hb_mem).trans hdist_le
  · have hbK : b ∈ (K : Set E) := hconv ▸ Convex.boundedConvexHull_subset_convexHull hb
    rw [Metric.infDist_zero_of_mem hbK]
    exact hr_nonneg

end ApproxCaratheodoryAffineDiameter

/-! ### Section 6: Non-Vacuity & Sharpness Witnesses -/

section PlanarWitnesses

/-- Negative sharpness witness: the support function of the closed unit disk in
`EuclideanSpace ℝ (Fin 2)` is convex on `Set.univ` and therefore fails to be concave on
`Set.univ`. -/
theorem not_affineOn_supportFun_unitBall_fin_two :
    ¬ ConcaveOn ℝ Set.univ
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).supportFun := by
  intro hconc
  let B := ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one
  obtain ⟨x₀, hx₀⟩ :=
    (supportFun_convexOn_and_concaveOn_iff_singleton B).mp ⟨B.convexOn_supportFun, hconc⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp [B]
  have he0 :
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ (B : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp [B]
  rw [hx₀, Set.mem_singleton_iff] at h0 he0
  have hne : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro h
    have h0' := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp at h0'
  exact hne (he0.trans h0.symm)

/-- Concrete non-degenerate planar witness on `EuclideanSpace ℝ (Fin 2)` exhibiting the closed
unit disk `K` and radius-`2` disk `L` with `meanWidth K = 2`, `meanWidth L = 4`,
`Metric.hausdorffDist K L = 1`, explicit affine diameter `(-e₀, e₀)` of length `2`, and
`maxAffineDiameterLength K = 2`. -/
theorem exists_nondegenerate_supportHausdorffCaratheodory_witness :
    ∃ (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
      (a b : EuclideanSpace ℝ (Fin 2)),
      meanWidth K = 2 ∧
      meanWidth L = 4 ∧
      Metric.hausdorffDist (K : Set (EuclideanSpace ℝ (Fin 2)))
        (L : Set (EuclideanSpace ℝ (Fin 2))) = 1 ∧
      Convex.IsAffineDiameter (K : Set (EuclideanSpace ℝ (Fin 2))) a b ∧
      dist a b = 2 ∧
      maxAffineDiameterLength K = 2 := by
  let E := EuclideanSpace ℝ (Fin 2)
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  let K : ConvexBody E := ConvexBody.closedBall (0 : E) 1 zero_le_one
  let L : ConvexBody E := ConvexBody.closedBall (0 : E) _ h2
  let e₀ : E := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [PiLp.norm_single]
    simp
  have hmwK : meanWidth K = 2 := by
    rw [meanWidth_closedBall (0 : E) zero_le_one, mul_one]
  have hmwL : meanWidth L = 4 := by
    rw [meanWidth_closedBall (0 : E) h2]
    norm_num
  have hhaus : Metric.hausdorffDist (K : Set E) (L : Set E) = 1 := by
    rw [hausdorffDist_eq_sup_supportFunction K L]
    have himg :
        ((fun u : E ↦ |K.innerSupportFun u - L.innerSupportFun u|) ''
          Metric.sphere (0 : E) 1) = {1} := by
      ext r
      simp only [Set.mem_image, mem_sphere_zero_iff_norm, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [ConvexBody.innerSupportFun_closedBall zero_le_one u,
          ConvexBody.innerSupportFun_closedBall h2 u, hu, one_mul, mul_one]
        norm_num
      · rintro rfl
        refine ⟨e₀, he₀_norm, ?_⟩
        rw [ConvexBody.innerSupportFun_closedBall zero_le_one e₀,
          ConvexBody.innerSupportFun_closedBall h2 e₀, he₀_norm, one_mul, mul_one]
        norm_num
    rw [himg, csSup_singleton]
  have had : Convex.IsAffineDiameter (K : Set E) (-e₀) e₀ := by
    rw [isAffineDiameter_iff_innerSupportFun K (-e₀) e₀]
    refine ⟨?_, ?_, e₀, he₀_norm, ?_, ?_, ?_⟩
    · simp [K, he₀_norm]
    · simp [K, he₀_norm]
    · rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow,
        ConvexBody.innerSupportFun_closedBall zero_le_one e₀, he₀_norm, one_mul]
    · rw [real_inner_self_eq_norm_sq, norm_neg, he₀_norm, one_pow,
        ConvexBody.innerSupportFun_closedBall zero_le_one (-e₀), norm_neg, he₀_norm, one_mul]
    · rw [ConvexBody.innerSupportFun_closedBall zero_le_one e₀,
        ConvexBody.innerSupportFun_closedBall zero_le_one (-e₀), norm_neg, he₀_norm]
      norm_num
  have hdist : dist (-e₀) e₀ = 2 := by
    rw [dist_eq_norm, show (-e₀ : E) - e₀ = (-2 : ℝ) • e₀ by module, norm_smul, he₀_norm,
      mul_one]
    norm_num
  have hmax_diam : maxAffineDiameterLength K = 2 := by
    rw [maxAffineDiameterLength_eq_diam, ConvexBody.coe_closedBall,
      Metric.diam_closedBall_eq (0 : E) zero_le_one, mul_one]
  exact ⟨K, L, -e₀, e₀, hmwK, hmwL, hhaus, had, hdist, hmax_diam⟩

end PlanarWitnesses

end ConvexGeometry.BodyQuermassInterop
