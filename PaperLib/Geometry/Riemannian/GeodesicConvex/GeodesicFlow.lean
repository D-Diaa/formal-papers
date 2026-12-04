module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Topology.PartitionOfUnity
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Flow.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Uniform

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.EMetricSpace.Paracompact
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Uniqueness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Geodesic Convexity Hierarchy, Radii, and Global Geodesic Flow

This module defines the intrinsic hierarchy of geodesic convexity notions on Riemannian manifolds,
together with the normal radius, geodesic convexity radius, local geodesic convexity, geodesically
convex functions, and the global smooth geodesic-flow and normal-bundle diffeomorphism machinery:

1. **Geodesic convexity hierarchy, radii, and convex functions**:
   `IsMinimalGeodesicFromTo`, `IsWeaklyGeodesicConvex`, `IsGeodesicConvex`,
   `IsStronglyGeodesicConvex`, `EveryGeodesicInIsMinimal`, `normalRadius`, `convexityRadius`,
   `IsLocallyGeodesicConvex`, `IsGeodesicConvexFunOn`, `IsGeodesicConvexFun`, and their
   characterizations on finite-dimensional real inner-product spaces.
2. **Sequential continuity in the Riemannian tangent bundle**:
   `tendsto_proj_of_tendsto_tangentBundle`, `continuous_inner_tangentBundlePair`,
   `tendsto_inner_of_tendsto_totalSpace`.
3. **Global open starlike domain `geodesicExpDomainBundle` ($\mathscr{U} \subset TM$) and
   diagonal pair domain `geodesicLogDomainPair` ($\mathscr{V} \subset M \times M$)**:
   global $C^\infty$ diffeomorphism $\pi \times \exp : \mathscr{U} \simeqₘ^\infty \mathscr{V}$
   (`bundleExpDiffeomorph`) with smooth inverse $\Phi$ (`bundleLog`).
4. **Geodesic flow $\Omega : \mathscr{W} \to TM$ (`geodesicFlow`)**: defined and smooth on the open
   domain `geodesicFlowDomain` ($\mathscr{W}$).

## Main declarations

* `GeodesicConvex.IsMinimalGeodesicFromTo`, `GeodesicConvex.IsWeaklyGeodesicConvex`,
  `GeodesicConvex.IsGeodesicConvex`, `GeodesicConvex.IsStronglyGeodesicConvex`,
  `GeodesicConvex.EveryGeodesicInIsMinimal`, `GeodesicConvex.normalRadius`,
  `GeodesicConvex.convexityRadius`, `GeodesicConvex.IsLocallyGeodesicConvex`,
  `GeodesicConvex.IsGeodesicConvexFunOn`, `GeodesicConvex.IsGeodesicConvexFun`
* `GeodesicConvex.tendsto_proj_of_tendsto_tangentBundle`,
  `GeodesicConvex.continuous_inner_tangentBundlePair`,
  `GeodesicConvex.tendsto_inner_of_tendsto_totalSpace`
* `GeodesicConvex.geodesicNormalRadius`, `GeodesicConvex.geodesicExpDomainBundle`,
  `GeodesicConvex.bundleExpPartialDiffeomorph`, `GeodesicConvex.geodesicLogDomainPair`,
  `GeodesicConvex.bundleLog`, `GeodesicConvex.bundleExpDiffeomorph`,
  `GeodesicConvex.contMDiffOn_norm_sq_bundleLog`,
  `GeodesicConvex.tendsto_bundleLog_of_mem_geodesicLogDomainPair`
* `GeodesicConvex.geodesicFlowDomain`, `GeodesicConvex.geodesicFlow`,
  `GeodesicConvex.contMDiffOn_geodesicFlow`
-/

@[expose] public section

open Bundle Filter Function Manifold Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

noncomputable section

namespace GeodesicConvex

/-! ### 1. Geodesic convexity hierarchy, radii, and convex functions -/

section Definitions

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A curve `γ : ℝ → M` is a **minimal geodesic on `[0, 1]` from `x` to `y`** if `γ` is a geodesic
on `Icc 0 1` with `γ 0 = x`, `γ 1 = y`, and `pathELength I γ 0 1 = edist x y`. -/
def IsMinimalGeodesicFromTo (γ : ℝ → M) (x y : M) : Prop :=
  IsGeodesicCurveOn I γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧ pathELength I γ 0 1 = edist x y

@[simp, grind =]
theorem isMinimalGeodesicFromTo_iff {γ : ℝ → M} {x y : M} :
    IsMinimalGeodesicFromTo I γ x y ↔
      IsGeodesicCurveOn I γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = y ∧ pathELength I γ 0 1 = edist x y :=
  Iff.rfl

variable (I) in
/-- A subset `C ⊆ M` is **weakly geodesically convex** if every pair of points `x, y ∈ C` is
joined by at least one minimal geodesic on `[0, 1]` whose image lies in `C`. -/
def IsWeaklyGeodesicConvex (C : Set M) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
    ∃ γ : ℝ → M, IsMinimalGeodesicFromTo I γ x y ∧ MapsTo γ (Icc 0 1) C

theorem isWeaklyGeodesicConvex_iff {C : Set M} :
    IsWeaklyGeodesicConvex I C ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C →
        ∃ γ : ℝ → M, IsMinimalGeodesicFromTo I γ x y ∧ MapsTo γ (Icc 0 1) C := Iff.rfl

variable (I) in
/-- A subset `C ⊆ M` is **geodesically convex** if it is weakly geodesically convex and the minimal
geodesic on `[0, 1]` joining any `x, y ∈ C` within `C` is unique on `[0, 1]`. -/
def IsGeodesicConvex (C : Set M) : Prop :=
  IsWeaklyGeodesicConvex I C ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃γ₁ γ₂ : ℝ → M⦄,
      IsMinimalGeodesicFromTo I γ₁ x y → MapsTo γ₁ (Icc 0 1) C →
      IsMinimalGeodesicFromTo I γ₂ x y → MapsTo γ₂ (Icc 0 1) C →
      EqOn γ₁ γ₂ (Icc 0 1)

theorem isGeodesicConvex_iff {C : Set M} :
    IsGeodesicConvex I C ↔
      IsWeaklyGeodesicConvex I C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃γ₁ γ₂ : ℝ → M⦄,
          IsMinimalGeodesicFromTo I γ₁ x y → MapsTo γ₁ (Icc 0 1) C →
          IsMinimalGeodesicFromTo I γ₂ x y → MapsTo γ₂ (Icc 0 1) C →
          EqOn γ₁ γ₂ (Icc 0 1) := Iff.rfl

variable (I) in
/-- A subset `C ⊆ M` is **strongly geodesically convex** if for any `x, y ∈ C`, there is a minimal
geodesic in `M` on `[0, 1]` from `x` to `y` lying in `C`, and any two minimal geodesics in `M` on
`[0, 1]` from `x` to `y` coincide on `[0, 1]`. -/
def IsStronglyGeodesicConvex (C : Set M) : Prop :=
  IsWeaklyGeodesicConvex I C ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃γ₁ γ₂ : ℝ → M⦄,
      IsMinimalGeodesicFromTo I γ₁ x y → IsMinimalGeodesicFromTo I γ₂ x y →
      EqOn γ₁ γ₂ (Icc 0 1)

theorem isStronglyGeodesicConvex_iff {C : Set M} :
    IsStronglyGeodesicConvex I C ↔
      IsWeaklyGeodesicConvex I C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃γ₁ γ₂ : ℝ → M⦄,
          IsMinimalGeodesicFromTo I γ₁ x y → IsMinimalGeodesicFromTo I γ₂ x y →
          EqOn γ₁ γ₂ (Icc 0 1) := Iff.rfl

/-- Every strongly geodesically convex set is geodesically convex. -/
theorem IsStronglyGeodesicConvex.isGeodesicConvex {C : Set M}
    (hC : IsStronglyGeodesicConvex I C) : IsGeodesicConvex I C :=
  ⟨hC.1, fun _ hx _ hy _ _ h1 _ h2 _ ↦ hC.2 hx hy h1 h2⟩

/-- Every geodesically convex set is weakly geodesically convex. -/
theorem IsGeodesicConvex.isWeaklyGeodesicConvex {C : Set M}
    (hC : IsGeodesicConvex I C) : IsWeaklyGeodesicConvex I C := hC.1

/-- On a strongly geodesically convex set `C`, every minimal geodesic in `M` on `[0, 1]` between
two points of `C` lies inside `C`. -/
theorem IsStronglyGeodesicConvex.mapsTo_of_isMinimalGeodesicFromTo {C : Set M}
    (hC : IsStronglyGeodesicConvex I C) {x y : M} (hx : x ∈ C) (hy : y ∈ C) {γ : ℝ → M}
    (hγ : IsMinimalGeodesicFromTo I γ x y) : MapsTo γ (Icc 0 1) C := by
  obtain ⟨η, hη, hηC⟩ := hC.1 hx hy
  have heq := hC.2 hx hy hγ hη
  intro t ht
  rw [heq ht]
  exact hηC ht

/-- The intersection of two strongly geodesically convex sets is strongly geodesically convex. -/
theorem IsStronglyGeodesicConvex.inter {C D : Set M}
    (hC : IsStronglyGeodesicConvex I C) (hD : IsStronglyGeodesicConvex I D) :
    IsStronglyGeodesicConvex I (C ∩ D) := by
  refine ⟨fun x hx y hy ↦ ?_, fun x hx _ hy _ _ h1 h2 ↦ hC.2 hx.1 hy.1 h1 h2⟩
  obtain ⟨γ, hγ, hγC⟩ := hC.1 hx.1 hy.1
  exact ⟨γ, hγ, fun t ht ↦ ⟨hγC ht, hD.mapsTo_of_isMinimalGeodesicFromTo hx.2 hy.2 hγ ht⟩⟩

variable (I) in
/-- Every geodesic segment `γ : [a, b] → M` (`a ≤ b`) contained in `B` is minimal:
`pathELength I γ a b = edist (γ a) (γ b)`. -/
def EveryGeodesicInIsMinimal (B : Set M) : Prop :=
  ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → M⦄,
    IsGeodesicCurveOn I γ (Icc a b) → MapsTo γ (Icc a b) B →
    pathELength I γ a b = edist (γ a) (γ b)

theorem everyGeodesicInIsMinimal_iff {B : Set M} :
    EveryGeodesicInIsMinimal I B ↔
      ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → M⦄,
        IsGeodesicCurveOn I γ (Icc a b) → MapsTo γ (Icc a b) B →
        pathELength I γ a b = edist (γ a) (γ b) := Iff.rfl

variable (I M) in
/-- The **normal radius** $d(p) \in \mathbb{R}_{\ge 0}^\infty$ at `p : M`: supremum of `r > 0`
such that `Metric.ball 0 r` is a normal domain at `p`. -/
def normalRadius (p : M) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∀ s : ℝ, 0 < s → ENNReal.ofReal s ≤ r →
    IsNormalDomain I M p (Metric.ball 0 s)}

variable (I M) in
/-- The **geodesic convexity radius** $r(p) \in \mathbb{R}_{\ge 0}^\infty$ at `p : M`: supremum
of `r > 0` such that for every `0 < s` with `ENNReal.ofReal s ≤ r`, `Metric.ball 0 s` is a normal
domain at `p`, `Metric.ball p s` is strongly geodesically convex, and every geodesic in
`Metric.ball p s` is minimal. -/
def convexityRadius (p : M) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∀ s : ℝ, 0 < s → ENNReal.ofReal s ≤ r →
    IsNormalDomain I M p (Metric.ball 0 s) ∧
    IsStronglyGeodesicConvex I (Metric.ball p s) ∧
    EveryGeodesicInIsMinimal I (Metric.ball p s)}

/-- The geodesic convexity radius never exceeds the normal radius. -/
theorem convexityRadius_le_normalRadius (p : M) :
    convexityRadius I M p ≤ normalRadius I M p :=
  sSup_le_sSup fun _ hr s hs hsr ↦ (hr s hs hsr).1

/-- For any `0 < r` with `ENNReal.ofReal r < normalRadius I M p`, `Metric.ball 0 r` is a normal
domain at `p`. -/
theorem isNormalDomain_of_lt_normalRadius {p : M} {r : ℝ} (hr : 0 < r)
    (hlt : ENNReal.ofReal r < normalRadius I M p) :
    IsNormalDomain I M p (Metric.ball 0 r) := by
  obtain ⟨b, hb_mem, hrb⟩ := lt_sSup_iff.mp hlt
  exact hb_mem r hr hrb.le

/-- For any `0 < r` with `ENNReal.ofReal r < convexityRadius I M p`, `Metric.ball 0 r` is a normal
domain at `p`, `Metric.ball p r` is strongly geodesically convex, and every geodesic in
`Metric.ball p r` is minimal. -/
theorem mem_convexityRadius_of_lt {p : M} {r : ℝ} (hr : 0 < r)
    (hlt : ENNReal.ofReal r < convexityRadius I M p) :
    IsNormalDomain I M p (Metric.ball 0 r) ∧
      IsStronglyGeodesicConvex I (Metric.ball p r) ∧
      EveryGeodesicInIsMinimal I (Metric.ball p r) := by
  obtain ⟨b, hb_mem, hrb⟩ := lt_sSup_iff.mp hlt
  exact hb_mem r hr hrb.le

/-- Normal-domain projection from `ENNReal.ofReal r < convexityRadius I M p`. -/
theorem isNormalDomain_of_lt_convexityRadius {p : M} {r : ℝ} (hr : 0 < r)
    (hlt : ENNReal.ofReal r < convexityRadius I M p) :
    IsNormalDomain I M p (Metric.ball 0 r) :=
  (mem_convexityRadius_of_lt hr hlt).1

/-- Strong geodesic convexity of `Metric.ball p r` for `0 < r` below `convexityRadius I M p`. -/
theorem isStronglyGeodesicConvex_ball_of_lt_convexityRadius {p : M} {r : ℝ}
    (hr : 0 < r) (hlt : ENNReal.ofReal r < convexityRadius I M p) :
    IsStronglyGeodesicConvex I (Metric.ball p r) :=
  (mem_convexityRadius_of_lt hr hlt).2.1

/-- Minimality of every geodesic in `Metric.ball p r` for `0 < r` below
`convexityRadius I M p`. -/
theorem everyGeodesicInIsMinimal_ball_of_lt_convexityRadius {p : M} {r : ℝ}
    (hr : 0 < r) (hlt : ENNReal.ofReal r < convexityRadius I M p) :
    EveryGeodesicInIsMinimal I (Metric.ball p r) :=
  (mem_convexityRadius_of_lt hr hlt).2.2

variable (I) in
/-- A subset `C ⊆ M` is **locally geodesically convex** if for every `p ∈ closure C` there exists
`0 < ε` with `ENNReal.ofReal ε < convexityRadius I M p` such that `C ∩ Metric.ball p ε` is strongly
geodesically convex. -/
def IsLocallyGeodesicConvex (C : Set M) : Prop :=
  ∀ p ∈ closure C, ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < convexityRadius I M p ∧
    IsStronglyGeodesicConvex I (C ∩ Metric.ball p ε)

theorem isLocallyGeodesicConvex_iff {C : Set M} :
    IsLocallyGeodesicConvex I C ↔
      ∀ p ∈ closure C, ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < convexityRadius I M p ∧
        IsStronglyGeodesicConvex I (C ∩ Metric.ball p ε) := Iff.rfl

variable (I) in
/-- A function `f : M → ℝ` is **geodesically convex on `C`** if `f ∘ γ` is convex on `[a, b]`
along every geodesic `γ : [a, b] → M` (`a ≤ b`) contained in `C`. -/
def IsGeodesicConvexFunOn (C : Set M) (f : M → ℝ) : Prop :=
  ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → M⦄,
    IsGeodesicCurveOn I γ (Icc a b) → MapsTo γ (Icc a b) C →
    ConvexOn ℝ (Icc a b) (f ∘ γ)

theorem isGeodesicConvexFunOn_iff {C : Set M} {f : M → ℝ} :
    IsGeodesicConvexFunOn I C f ↔
      ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → M⦄,
        IsGeodesicCurveOn I γ (Icc a b) → MapsTo γ (Icc a b) C →
        ConvexOn ℝ (Icc a b) (f ∘ γ) := Iff.rfl

variable (I) in
/-- A function `f : M → ℝ` is **globally geodesically convex** if `f ∘ γ` is convex on `[a, b]`
along every geodesic segment `γ : [a, b] → M` (`a ≤ b`). -/
def IsGeodesicConvexFun (f : M → ℝ) : Prop :=
  IsGeodesicConvexFunOn I univ f

theorem isGeodesicConvexFun_iff {f : M → ℝ} :
    IsGeodesicConvexFun I f ↔
      ∀ ⦃a b : ℝ⦄, a ≤ b → ∀ ⦃γ : ℝ → M⦄,
        IsGeodesicCurveOn I γ (Icc a b) → ConvexOn ℝ (Icc a b) (f ∘ γ) := by
  simp [IsGeodesicConvexFun, IsGeodesicConvexFunOn, mapsTo_univ]

end Definitions

/-! ### 2. Geodesic convexity on finite-dimensional real inner-product spaces -/

section ModelSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- On a finite-dimensional real inner-product space `F`, the minimal geodesics on `[0, 1]` from
`x` to `y` are precisely the curves agreeing on `[0, 1]` with the affine segment
`t ↦ (1 - t) • x + t • y`. -/
theorem isMinimalGeodesicFromTo_iff_eqOn_lineMap_model_space {γ : ℝ → F} {x y : F} :
    IsMinimalGeodesicFromTo 𝓘(ℝ, F) γ x y ↔
      EqOn γ (fun t : ℝ ↦ (1 - t) • x + t • y) (Icc 0 1) := by
  constructor
  · intro h
    rcases isGeodesicCurveOn_iff_exists_eqOn_add_smul (uniqueDiffOn_Icc zero_lt_one)
        isPreconnected_Icc |>.mp h.1 with ⟨p₀, v₀, heq⟩
    have hp₀ : p₀ = x := by
      have h0 := heq ⟨le_rfl, zero_le_one⟩
      simpa [h.2.1] using h0.symm
    have hv₀ : v₀ = y - x := by
      have h1 := heq ⟨zero_le_one, le_rfl⟩
      dsimp only at h1
      rw [h.2.2.1, hp₀, one_smul] at h1
      exact eq_sub_of_add_eq' h1.symm
    intro t ht
    rw [heq ht, hp₀, hv₀]
    module
  · intro heq
    let σ : ℝ → F := fun t ↦ x + t • (y - x)
    have hσ_eq : EqOn γ σ (Icc 0 1) := fun t ht ↦ (heq ht).trans (by dsimp [σ]; module)
    have hσ_geo : IsGeodesicCurveOn 𝓘(ℝ, F) σ (Icc 0 1) := by
      have hall := isGeodesicCurve_add_smul x (y - x)
      rw [← isGeodesicCurveOn_univ] at hall
      exact hall.mono (uniqueDiffOn_Icc zero_lt_one) (subset_univ _)
    have hγ_geo : IsGeodesicCurveOn 𝓘(ℝ, F) γ (Icc 0 1) := hσ_geo.congr hσ_eq
    have h0 : γ 0 = x := by simpa using heq ⟨le_rfl, zero_le_one⟩
    have h1 : γ 1 = y := by simpa using heq ⟨zero_le_one, le_rfl⟩
    have hline : EqOn γ (ContinuousAffineMap.lineMap x y) (Icc 0 1) := fun t ht ↦ by
      rw [heq ht, ContinuousAffineMap.coe_lineMap_eq, AffineMap.lineMap_apply_module]
    have hlen : pathELength 𝓘(ℝ, F) γ 0 1 = edist x y := by
      rw [pathELength_congr hline, pathELength_lineMap, eDist_eq_eNorm_sub, eNorm_sub_rev]
    exact ⟨hγ_geo, h0, h1, hlen⟩

/-- On a finite-dimensional real inner-product space `F`, every geodesic segment on `[a, b]` is
minimal. -/
theorem everyGeodesicInIsMinimal_model_space (B : Set F) :
    EveryGeodesicInIsMinimal 𝓘(ℝ, F) B := by
  intro a b hab γ hγ _
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  rcases isGeodesicCurveOn_iff_exists_eqOn_add_smul (uniqueDiffOn_Icc hab_lt)
      isPreconnected_Icc |>.mp hγ with ⟨q₀, w, heq⟩
  let φ : ℝ → ℝ := fun t ↦ (b - a) * t + a
  have hφ_mono : MonotoneOn φ (Icc 0 1) := fun t₁ _ t₂ _ ht ↦ by
    dsimp only [φ]; nlinarith [sub_nonneg.mpr hab]
  have hφ_diff : DifferentiableOn ℝ φ (Icc 0 1) := by fun_prop
  have hcomp : pathELength 𝓘(ℝ, F) (γ ∘ φ) 0 1 = pathELength 𝓘(ℝ, F) γ a b := by
    have h := Manifold.pathELength_comp_of_monotoneOn (I := 𝓘(ℝ, F))
      (γ := γ) zero_le_one hφ_mono hφ_diff (by simpa [φ] using hγ.mdifferentiableOn)
    simpa [φ] using h
  have hline : EqOn (γ ∘ φ) (ContinuousAffineMap.lineMap (γ a) (γ b)) (Icc 0 1) := by
    intro t ht
    have hφt : φ t ∈ Icc a b :=
      ⟨by dsimp [φ]; nlinarith [ht.1], by dsimp [φ]; nlinarith [ht.2]⟩
    have ha_eq := heq ⟨le_rfl, hab⟩
    have hb_eq := heq ⟨hab, le_rfl⟩
    dsimp only [Function.comp_apply, φ] at *
    rw [heq hφt, ha_eq, hb_eq, ContinuousAffineMap.coe_lineMap_eq,
      AffineMap.lineMap_apply_module]
    module
  rw [← hcomp, pathELength_congr hline, pathELength_lineMap, eDist_eq_eNorm_sub, eNorm_sub_rev]

/-- On a finite-dimensional real inner-product space `F`, weak geodesic convexity, geodesic
convexity, strong geodesic convexity, and affine convexity `Convex ℝ C` all coincide. -/
theorem isStronglyGeodesicConvex_iff_convex_model_space {C : Set F} :
    IsStronglyGeodesicConvex 𝓘(ℝ, F) C ↔ Convex ℝ C := by
  constructor
  · intro hC x hx y hy a b ha hb hab
    obtain ⟨γ, hγ_min, hγC⟩ := hC.1 hx hy
    have heq := isMinimalGeodesicFromTo_iff_eqOn_lineMap_model_space.mp hγ_min
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have hmem := hγC hb_mem
    rw [heq hb_mem] at hmem
    dsimp only at hmem
    rwa [show 1 - b = a by linarith] at hmem
  · intro hconv
    refine ⟨fun x hx y hy ↦ ?_, fun x _ y _ γ₁ γ₂ h1 h2 ↦ ?_⟩
    · refine ⟨fun t ↦ (1 - t) • x + t • y,
        isMinimalGeodesicFromTo_iff_eqOn_lineMap_model_space.mpr (eqOn_refl _ _),
        fun t ht ↦ hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)⟩
    · exact (isMinimalGeodesicFromTo_iff_eqOn_lineMap_model_space.mp h1).trans
        (isMinimalGeodesicFromTo_iff_eqOn_lineMap_model_space.mp h2).symm

/-- On a finite-dimensional real inner-product space `F`, weak geodesic convexity is equivalent to
affine convexity `Convex ℝ C`. -/
theorem isWeaklyGeodesicConvex_iff_convex_model_space {C : Set F} :
    IsWeaklyGeodesicConvex 𝓘(ℝ, F) C ↔ Convex ℝ C := by
  refine ⟨fun hC x hx y hy a b ha hb hab ↦ ?_,
    fun hC ↦ (isStronglyGeodesicConvex_iff_convex_model_space.mpr hC).1⟩
  obtain ⟨γ, hγ_min, hγC⟩ := hC hx hy
  have heq := isMinimalGeodesicFromTo_iff_eqOn_lineMap_model_space.mp hγ_min
  have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hmem := hγC hb_mem
  rw [heq hb_mem] at hmem
  dsimp only at hmem
  rwa [show 1 - b = a by linarith] at hmem

/-- On a finite-dimensional real inner-product space `F`, the geodesic convexity radius at every
point `p : F` is `⊤`. -/
@[simp]
theorem convexityRadius_model_space (p : F) :
    convexityRadius 𝓘(ℝ, F) F p = ⊤ := by
  refine eq_top_iff.mpr (le_sSup ?_)
  intro s hs_pos _
  exact ⟨isNormalDomain_ball_model_space p hs_pos,
    isStronglyGeodesicConvex_iff_convex_model_space.mpr (convex_ball p s),
    everyGeodesicInIsMinimal_model_space (Metric.ball p s)⟩

/-- On a finite-dimensional real inner-product space `F`, the normal radius at every point `p : F`
is `⊤`. -/
@[simp]
theorem normalRadius_model_space (p : F) :
    normalRadius 𝓘(ℝ, F) F p = ⊤ :=
  eq_top_iff.mpr ((convexityRadius_model_space p).symm.le.trans (convexityRadius_le_normalRadius p))

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)`: the convexity radius is `⊤`, the open unit ball
is strongly geodesically convex, and a disconnected two-point set `{0, (2, 0)}` is locally
geodesically convex without being weakly geodesically convex. -/
theorem geodesicConvex_euclidean2_defs_witness :
    convexityRadius 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (0 : EuclideanSpace ℝ (Fin 2)) = ⊤ ∧
    IsStronglyGeodesicConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    ¬ IsWeaklyGeodesicConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ({(0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 (2 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsLocallyGeodesicConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      ({(0 : EuclideanSpace ℝ (Fin 2)), EuclideanSpace.single 0 (2 : ℝ)} :
        Set (EuclideanSpace ℝ (Fin 2))) := by
  let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 : ℝ)
  have hnorm_q : dist (0 : EuclideanSpace ℝ (Fin 2)) q = 2 := by
    rw [dist_zero_left]; dsimp [q]; rw [PiLp.norm_single]; norm_num
  refine ⟨convexityRadius_model_space 0,
    isStronglyGeodesicConvex_iff_convex_model_space.mpr (convex_ball 0 1), ?_, ?_⟩
  · rw [isWeaklyGeodesicConvex_iff_convex_model_space]
    intro hconv
    have hmid := hconv (Or.inl rfl) (Or.inr rfl)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_zero, zero_add] at hmid
    rcases hmid with h0 | hq
    · have h1 : ‖(1 / 2 : ℝ) • q‖ = 0 := by rw [h0, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_zero_left, hnorm_q] at h1
      norm_num at h1
    · have hq' : (1 / 2 : ℝ) • q = q := hq
      have h1 : ‖(1 / 2 : ℝ) • q‖ = ‖q‖ := congrArg norm hq'
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_zero_left, hnorm_q] at h1
      norm_num at h1
  · intro p hp_cl
    have hp_mem : p ∈ ({(0 : EuclideanSpace ℝ (Fin 2)), q} : Set (EuclideanSpace ℝ (Fin 2))) := by
      have hcl :=
        ((Set.finite_singleton q).insert (0 : EuclideanSpace ℝ (Fin 2))).isClosed.closure_eq
      rwa [hcl] at hp_cl
    refine ⟨1, one_pos, by simp [convexityRadius_model_space], ?_⟩
    rw [isStronglyGeodesicConvex_iff_convex_model_space]
    rcases hp_mem with rfl | hpq
    · have hinter : ({(0 : EuclideanSpace ℝ (Fin 2)), q} ∩ Metric.ball 0 1) = {0} := by
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        refine ⟨fun ⟨hz, hzb⟩ ↦ ?_, fun h ↦ ⟨Or.inl h, by simp [h]⟩⟩
        rcases hz with rfl | rfl
        · rfl
        · exfalso; rw [Metric.mem_ball, dist_comm, hnorm_q] at hzb; norm_num at hzb
      rw [hinter]; exact convex_singleton 0
    · have hpq' : p = q := hpq
      subst hpq'
      have hinter : ({(0 : EuclideanSpace ℝ (Fin 2)), q} ∩ Metric.ball q 1) = {q} := by
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        refine ⟨fun ⟨hz, hzb⟩ ↦ ?_, fun h ↦ ⟨Or.inr h, by simp [h]⟩⟩
        rcases hz with rfl | rfl
        · exfalso; rw [Metric.mem_ball, hnorm_q] at hzb; norm_num at hzb
        · rfl
      rw [hinter]; exact convex_singleton q

end ModelSpace

/-! ### 1. Continuity of projections and inner products in `TangentBundle I M` -/

section TangentBundleContinuity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- If a filter of tangent vectors `u a ∈ T_{x a} M` converges in `TM` to `u₀` while the base
points `x a` converge to `x₀` in a Hausdorff manifold `M`, then `u₀` lies in `T_{x₀} M`. -/
theorem tendsto_proj_of_tendsto_tangentBundle [T2Space M] {α : Type*} {l : Filter α}
    [l.NeBot] {x : α → M} {x₀ : M} {u : α → TangentBundle I M} {u₀ : TangentBundle I M}
    (hproj : ∀ a, (u a).proj = x a) (hx : Tendsto x l (𝓝 x₀))
    (hu : Tendsto u l (𝓝 u₀)) : u₀.proj = x₀ := by
  have hp : Tendsto (fun a ↦ (u a).proj) l (𝓝 u₀.proj) :=
    (FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.tendsto.comp hu
  have hp' : Tendsto (fun a ↦ (u a).proj) l (𝓝 x₀) := hx.congr fun a ↦ (hproj a).symm
  exact tendsto_nhds_unique hp hp'

/-- Same-base inner product on the fibered product `{(u, v) ∈ TM × TM | u.proj = v.proj}` is
continuous when the Riemannian metric is continuous. -/
theorem continuous_inner_tangentBundlePair
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    Continuous (fun p : {q : TangentBundle I M × TangentBundle I M // q.1.proj = q.2.proj} ↦
      inner ℝ p.1.1.2 (p.2.symm ▸ p.1.2.2)) := by
  have h1 : Continuous
      (fun p : {q : TangentBundle I M × TangentBundle I M // q.1.proj = q.2.proj} ↦
        (TotalSpace.mk' E p.1.1.proj p.1.1.2 : TangentBundle I M)) :=
    (continuous_fst.comp continuous_subtype_val).congr fun p ↦ (TotalSpace.eta p.1.1).symm
  have h2 : Continuous
      (fun p : {q : TangentBundle I M × TangentBundle I M // q.1.proj = q.2.proj} ↦
        (TotalSpace.mk' E p.1.1.proj (p.2.symm ▸ p.1.2.2) : TangentBundle I M)) := by
    refine (continuous_snd.comp continuous_subtype_val).congr ?_
    rintro ⟨⟨⟨x₁, v₁⟩, ⟨x₂, v₂⟩⟩, h⟩
    dsimp only at h ⊢
    cases h
    rfl
  exact h1.inner_bundle h2

/-- If sequences `u a, v a ∈ T_{x a} M` converge in `TM` to `u₀, v₀ ∈ T_{x₀} M`, then their
Riemannian inner products `⟪u a, v a⟫` converge to `⟪u₀, v₀⟫`. -/
theorem tendsto_inner_of_tendsto_totalSpace
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {α : Type*} {l : Filter α} {x : α → M} {x₀ : M}
    {u v : ∀ a, TangentSpace I (x a)} {u₀ v₀ : TangentSpace I x₀}
    (hu : Tendsto (fun a ↦ (⟨x a, u a⟩ : TangentBundle I M)) l (𝓝 ⟨x₀, u₀⟩))
    (hv : Tendsto (fun a ↦ (⟨x a, v a⟩ : TangentBundle I M)) l (𝓝 ⟨x₀, v₀⟩)) :
    Tendsto (fun a ↦ inner ℝ (u a) (v a)) l (𝓝 (inner ℝ u₀ v₀)) := by
  let g : α → {q : TangentBundle I M × TangentBundle I M // q.1.proj = q.2.proj} :=
    fun a ↦ ⟨(⟨x a, u a⟩, ⟨x a, v a⟩), rfl⟩
  let g₀ : {q : TangentBundle I M × TangentBundle I M // q.1.proj = q.2.proj} :=
    ⟨(⟨x₀, u₀⟩, ⟨x₀, v₀⟩), rfl⟩
  have hg : Tendsto g l (𝓝 g₀) := tendsto_subtype_rng.mpr (hu.prodMk_nhds hv)
  exact (continuous_inner_tangentBundlePair (I := I)).continuousAt.tendsto.comp hg

end TangentBundleContinuity

/-! ### 2. Local diffeomorphism of `(x, v) ↦ (x, exp_x v)` on normal domains -/

section VariableBaseNormal

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- At any tangent vector `v` in a normal domain `U` at `q`, the variable-base exponential map
`(x, w) ↦ (x, exp_x w)` is a `C^∞` local diffeomorphism at `⟨q, v⟩`. -/
theorem isLocalDiffeomorphAt_prodMk_proj_riemannianExp_of_isNormalDomain {q : M}
    {U : Set (TangentSpace I q)} (hU : IsNormalDomain I M q U) {v : TangentSpace I q}
    (hv : v ∈ U) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) ∞
      (fun z : TangentBundle I M ↦ (z.proj, riemannianExp I M z.proj z.2)) ⟨q, v⟩ := by
  set F : TangentBundle I M → M × M := fun z ↦ (z.proj, riemannianExp I M z.proj z.2)
  let D : Set (TangentBundle I M) := {z | z.2 ∈ expDomain I M z.proj}
  have hzD : (⟨q, v⟩ : TangentBundle I M) ∈ D := hU.subset_expDomain hv
  have hFd : MDifferentiableAt I.tangent (I.prod I) F ⟨q, v⟩ :=
    ((contMDiffOn_prodMk_proj_riemannianExp ⟨q, v⟩ hzD).contMDiffAt
      (isOpen_setOfPred_mem_expDomain.mem_nhds hzD)).mdifferentiableAt (by simp)
  let projMap : TangentBundle I M → M := TotalSpace.proj
  have hproj_d : MDifferentiableAt I.tangent I projMap ⟨q, v⟩ :=
    (Bundle.contMDiff_proj (TangentSpace I) (n := 1)).mdifferentiableAt one_ne_zero
  -- Local constant-coordinate section through `⟨q, v⟩` shows `dπ` is surjective.
  let e := trivializationAt E (TangentSpace I) q
  have hqe : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) q
  let s : M → TangentBundle I M := fun x ↦ TotalSpace.mk' E x (e.symm x (e ⟨q, v⟩).2)
  have hsq : s q = ⟨q, v⟩ := TotalSpace.ext rfl (by
    change HEq (e.symm q (e ⟨q, v⟩).2) v
    rw [e.symm_apply_apply_mk hqe])
  have hs_sm : ContMDiffOn I I.tangent ∞ s e.baseSet :=
    e.contMDiffOn_section_symm e.open_baseSet Subset.rfl contMDiffOn_const
  have hs_d : MDifferentiableAt I I.tangent s q :=
    (hs_sm.contMDiffAt (e.open_baseSet.mem_nhds hqe)).mdifferentiableAt (by simp)
  have hproj_s : projMap ∘ s = id := funext fun _ ↦ rfl
  have hsurj : Function.Surjective (mfderiv I.tangent I projMap ⟨q, v⟩) := by
    intro w
    refine ⟨mfderiv I I.tangent s q w, ?_⟩
    have hproj_sq : MDifferentiableAt I.tangent I projMap (s q) := by
      rw [hsq]; exact hproj_d
    have hcomp := DFunLike.congr_fun (mfderiv_comp q hproj_sq hs_d) w
    rw [ContinuousLinearMap.comp_apply, hproj_s, mfderiv_id,
      ContinuousLinearMap.id_apply] at hcomp
    calc mfderiv I.tangent I projMap ⟨q, v⟩ (mfderiv I I.tangent s q w)
        = mfderiv I.tangent I projMap (s q) (mfderiv I I.tangent s q w) := by rw [hsq]
      _ = w := hcomp.symm
  have hrange_proj : LinearMap.range (mfderiv I.tangent I projMap ⟨q, v⟩).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  -- Rank-nullity gives `finrank (ker dπ) = finrank E`.
  have hker_dim : Module.finrank ℝ
      (LinearMap.ker (mfderiv I.tangent I projMap ⟨q, v⟩).toLinearMap) =
      Module.finrank ℝ E := by
    have hrk := LinearMap.finrank_range_add_finrank_ker
      (mfderiv I.tangent I projMap ⟨q, v⟩).toLinearMap
    rw [hrange_proj, finrank_top] at hrk
    have hdimT : Module.finrank ℝ (TangentSpace I.tangent (⟨q, v⟩ : TangentBundle I M)) =
        Module.finrank ℝ E + Module.finrank ℝ E := by
      change Module.finrank ℝ (E × E) = Module.finrank ℝ E + Module.finrank ℝ E
      exact Module.finrank_prod
    have hdimq : Module.finrank ℝ (TangentSpace I (projMap ⟨q, v⟩)) = Module.finrank ℝ E := rfl
    omega
  -- Fiber inclusion `TotalSpace.mk q` has range equal to `ker dπ`.
  let ι : TangentSpace I q → TangentBundle I M := TotalSpace.mk q
  have hι_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I q) I.tangent ι v :=
    ((contMDiff_totalSpaceMk (n := 1) q).mdifferentiable one_ne_zero) v
  have hι_inj : Function.Injective (mfderiv 𝓘(ℝ, TangentSpace I q) I.tangent ι v) :=
    injective_mfderiv_totalSpaceMk q v
  have hle : LinearMap.range (mfderiv 𝓘(ℝ, TangentSpace I q) I.tangent ι v).toLinearMap ≤
      LinearMap.ker (mfderiv I.tangent I projMap ⟨q, v⟩).toLinearMap := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker]
    change mfderiv I.tangent I projMap (ι v)
      (mfderiv 𝓘(ℝ, TangentSpace I q) I.tangent ι v w) = 0
    rw [← mfderiv_comp_apply v hproj_d hι_d w]
    have hconst : (projMap ∘ ι : TangentSpace I q → M) = fun _ ↦ q := funext fun _ ↦ rfl
    rw [hconst, mfderiv_const]
    rfl
  have hrange_ι_dim : Module.finrank ℝ
      (LinearMap.range (mfderiv 𝓘(ℝ, TangentSpace I q) I.tangent ι v).toLinearMap) =
      Module.finrank ℝ E := by
    rw [LinearMap.finrank_range_of_inj hι_inj]
    rfl
  have hker_eq : LinearMap.range (mfderiv 𝓘(ℝ, TangentSpace I q) I.tangent ι v).toLinearMap =
      LinearMap.ker (mfderiv I.tangent I projMap ⟨q, v⟩).toLinearMap :=
    Submodule.eq_of_le_of_finrank_eq hle (hrange_ι_dim.trans hker_dim.symm)
  -- Check injectivity of `mfderiv F ⟨q, v⟩`.
  have hinj : Function.Injective (mfderiv I.tangent (I.prod I) F ⟨q, v⟩) := by
    refine (injective_iff_map_eq_zero _).mpr fun ξ hξ ↦ ?_
    have hprojξ : mfderiv I.tangent I projMap ⟨q, v⟩ ξ = 0 := by
      have hfst := mfderiv_comp_apply (⟨q, v⟩ : TangentBundle I M)
        (mdifferentiableAt_fst (I := I) (I' := I) (x := F ⟨q, v⟩)) hFd ξ
      change mfderiv I.tangent I (Prod.fst ∘ F) ⟨q, v⟩ ξ = _ at hfst
      have hfstF : (Prod.fst ∘ F : TangentBundle I M → M) = projMap := rfl
      rw [hfstF] at hfst
      rw [hfst, hξ, ContinuousLinearMap.map_zero]
    have hmem : ξ ∈ LinearMap.range (mfderiv 𝓘(ℝ, TangentSpace I q) I.tangent ι v).toLinearMap :=
      hker_eq ▸ hprojξ
    obtain ⟨w, rfl⟩ := hmem
    have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) v :=
      (contMDiffAt_riemannianExp (hU.subset_expDomain hv)).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp_apply v hFd hι_d w
    have hFι : F ∘ ι = fun u ↦ (q, riemannianExp I M q u) := rfl
    rw [hFι, mfderiv_prodMk mdifferentiableAt_const hexp_d, mfderiv_const] at hcomp
    have hsnd : mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) v w = 0 := by
      have hξ' : mfderiv I.tangent (I.prod I) F (ι v)
          (mfderiv 𝓘(ℝ, TangentSpace I q) I.tangent ι v w) = 0 := hξ
      have h0 := hcomp.trans hξ'
      have hprod : (0 : TangentSpace I q →L[ℝ] TangentSpace I q).prod
          (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) v) w =
          (0, mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) v w) :=
        ContinuousLinearMap.prod_apply _ _ w
      exact congrArg Prod.snd (hprod.symm.trans h0)
    have hw0 : w = 0 := hU.injective_mfderiv_riemannianExp hv (hsnd.trans (map_zero _).symm)
    rw [hw0, map_zero]
  exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv contMDiffOn_prodMk_proj_riemannianExp
    isOpen_setOfPred_mem_expDomain hzD BoundarylessManifold.isInteriorPoint (by simp) hinj rfl

end VariableBaseNormal

/-!
### 3. Global normal neighborhood $\mathscr{U} \subset TM$,
diffeomorphism $\mathscr{U} \simeqₘ^∞ \mathscr{V}$, and geodesic flow $\Omega$
-/

section GlobalGeodesicFlow

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Existence of a continuous strictly positive radius function `ρ : M → ℝ` such that at every
`x : M`, `Metric.ball 0 (ρ x)` is a normal domain. Built via a continuous partition of unity
subordinate to uniformly normal neighborhoods. -/
theorem exists_continuous_pos_isNormalDomain_ball :
    ∃ ρ : M → ℝ, Continuous ρ ∧ (∀ x, 0 < ρ x) ∧
      ∀ x, IsNormalDomain I M x (Metric.ball 0 (ρ x)) := by
  choose! R hR W hW hRW using exists_mem_nhds_forall_isNormalDomain_ball (I := I) (M := M)
  let U : M → Set M := fun p ↦ interior (W p)
  have hUo : ∀ p, IsOpen (U p) := fun _ ↦ isOpen_interior
  have hUcov : Set.univ ⊆ ⋃ p, U p := fun p _ ↦
    mem_iUnion.mpr ⟨p, mem_interior_iff_mem_nhds.mpr (hW p)⟩
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo hUcov
  let ρ : M → ℝ := fun x ↦ ∑ᶠ p : M, φ p x * R p
  refine ⟨ρ, ?_, ?_, ?_⟩
  · refine continuous_finsum (fun p ↦ (φ p).continuous.mul continuous_const) fun x ↦ ?_
    obtain ⟨V, hVx, hfin⟩ := φ.locallyFinite x
    refine ⟨V, hVx, hfin.subset fun p hp ↦ ?_⟩
    obtain ⟨y, hy, hyV⟩ := hp
    refine ⟨y, ?_, hyV⟩
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hy ⊢
    exact hy.1
  · intro x
    obtain ⟨p₀, hp₀⟩ := φ.exists_pos (mem_univ x)
    have hnonneg : ∀ p, 0 ≤ φ p x * R p := fun p ↦ mul_nonneg (φ.nonneg p x) (hR p).le
    have hpos : 0 < φ p₀ x * R p₀ := mul_pos hp₀ (hR p₀)
    have hfin := φ.locallyFinite.point_finite x
    have hsupp : (Function.support fun p ↦ φ p x * R p).Finite :=
      hfin.subset fun p hp ↦ by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp ⊢
        exact hp.1
    exact hpos.trans_le (single_le_finsum p₀ hsupp hnonneg)
  · intro x
    let S := φ.finsupport x
    have hS : S.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := φ.exists_pos (mem_univ x)
      exact ⟨p₀, (φ.mem_finsupport x).mpr hp₀.ne'⟩
    obtain ⟨pmax, hpmaxS, hpmax⟩ := S.exists_max_image R hS
    have hρ_le : ρ x ≤ R pmax := by
      have hsum_eq : ∑ p ∈ S, φ p x = 1 := φ.sum_finsupport (mem_univ x)
      have hρ_sum : ρ x = ∑ p ∈ S, φ p x * R p := by
        refine finsum_eq_sum_of_support_subset _ fun p hp ↦ ?_
        rw [Finset.mem_coe, φ.mem_finsupport]
        simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
        exact hp.1
      calc ρ x = ∑ p ∈ S, φ p x * R p := hρ_sum
        _ ≤ ∑ p ∈ S, φ p x * R pmax := Finset.sum_le_sum fun p hp ↦
            mul_le_mul_of_nonneg_left (hpmax p hp) (φ.nonneg p x)
        _ = (∑ p ∈ S, φ p x) * R pmax := (Finset.sum_mul S _ _).symm
        _ = R pmax := by rw [hsum_eq, one_mul]
    have hxW : x ∈ W pmax :=
      interior_subset ((hφ pmax) (subset_closure ((φ.mem_finsupport x).mp hpmaxS)))
    have hpos : 0 < ρ x := by
      obtain ⟨p₀, hp₀⟩ := φ.exists_pos (mem_univ x)
      have hsupp : (Function.support fun p ↦ φ p x * R p).Finite :=
        (φ.locallyFinite.point_finite x).subset fun p hp ↦ by
          simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp ⊢
          exact hp.1
      exact (mul_pos hp₀ (hR p₀)).trans_le (single_le_finsum p₀ hsupp fun p ↦
        mul_nonneg (φ.nonneg p x) (hR p).le)
    exact (hRW pmax x hxW).1.ball (Metric.ball_subset_ball hρ_le) hpos

variable (I M) in
/-- Continuous strictly positive radius function `ρ : M → ℝ` whose tangent ball `ball 0 (ρ x)` is
a normal domain at every `x : M`. -/
def geodesicNormalRadius (x : M) : ℝ :=
  (exists_continuous_pos_isNormalDomain_ball (I := I) (M := M)).choose x

/-- Continuity of `geodesicNormalRadius`. -/
theorem continuous_geodesicNormalRadius :
    Continuous (geodesicNormalRadius I M) :=
  (exists_continuous_pos_isNormalDomain_ball (I := I) (M := M)).choose_spec.1

/-- Positivity of `geodesicNormalRadius`. -/
theorem geodesicNormalRadius_pos (x : M) : 0 < geodesicNormalRadius I M x :=
  (exists_continuous_pos_isNormalDomain_ball (I := I) (M := M)).choose_spec.2.1 x

/-- Every ball of radius `geodesicNormalRadius I M x` is a normal domain at `x`. -/
theorem isNormalDomain_ball_geodesicNormalRadius (x : M) :
    IsNormalDomain I M x (Metric.ball 0 (geodesicNormalRadius I M x)) :=
  (exists_continuous_pos_isNormalDomain_ball (I := I) (M := M)).choose_spec.2.2 x

variable (I M) in
/-- Open starlike neighborhood $\mathscr{U} \subset TM$ of the zero section consisting of vectors
`z` with `‖z.2‖ < geodesicNormalRadius I M z.proj`. -/
def geodesicExpDomainBundle : TopologicalSpace.Opens (TangentBundle I M) where
  carrier := {z : TangentBundle I M | ‖z.2‖ < geodesicNormalRadius I M z.proj}
  is_open' := by
    have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
    exact isOpen_lt (TauCeti.continuous_norm_bundle E (TangentSpace I))
      ((continuous_geodesicNormalRadius (I := I) (M := M)).comp
        (FiberBundle.continuous_proj E (TangentSpace I)))

/-- Membership characterization for `geodesicExpDomainBundle`. -/
@[simp, grind =]
theorem mem_geodesicExpDomainBundle_iff {z : TangentBundle I M} :
    z ∈ geodesicExpDomainBundle I M ↔ ‖z.2‖ < geodesicNormalRadius I M z.proj :=
  Iff.rfl

/-- Every zero vector belongs to `geodesicExpDomainBundle`. -/
theorem zeroSection_mem_geodesicExpDomainBundle (x : M) :
    zeroSection E (TangentSpace I) x ∈ geodesicExpDomainBundle I M := by
  simpa [zeroSection] using geodesicNormalRadius_pos (I := I) x

/-- `geodesicExpDomainBundle` is fiberwise starlike at the zero section. -/
theorem smul_mem_geodesicExpDomainBundle {z : TangentBundle I M}
    (hz : z ∈ geodesicExpDomainBundle I M) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    TotalSpace.mk' E z.proj (t • z.2) ∈ geodesicExpDomainBundle I M := by
  rw [mem_geodesicExpDomainBundle_iff] at hz ⊢
  calc ‖t • z.2‖ = |t| * ‖z.2‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = t * ‖z.2‖ := by rw [abs_of_nonneg ht₀]
    _ ≤ 1 * ‖z.2‖ := mul_le_mul_of_nonneg_right ht₁ (norm_nonneg _)
    _ < geodesicNormalRadius I M z.proj := by simpa using hz

/-- Every vector in `geodesicExpDomainBundle` lies in `expDomain` at its base point. -/
theorem mem_expDomain_of_mem_geodesicExpDomainBundle {z : TangentBundle I M}
    (hz : z ∈ geodesicExpDomainBundle I M) : z.2 ∈ expDomain I M z.proj :=
  (isNormalDomain_ball_geodesicNormalRadius (I := I) z.proj).subset_expDomain
    (mem_ball_zero_iff.mpr hz)

variable (I M) in
/-- The variable-base exponential map `(x, v) ↦ (x, exp_x v)` from `TM` to `M × M`. -/
def bundleProdExp (z : TangentBundle I M) : M × M :=
  (z.proj, riemannianExp I M z.proj z.2)

omit [I.Boundaryless] in
/-- Unfolding identity for `bundleProdExp`. -/
theorem bundleProdExp_def (z : TangentBundle I M) :
    bundleProdExp I M z = (z.proj, riemannianExp I M z.proj z.2) := rfl

/-- Injectivity of `π × exp` on `geodesicExpDomainBundle`. -/
theorem injOn_bundleProdExp_geodesicExpDomainBundle :
    InjOn (bundleProdExp I M) (geodesicExpDomainBundle I M : Set (TangentBundle I M)) := by
  rintro ⟨x₁, v₁⟩ hv₁ ⟨x₂, v₂⟩ hv₂ h
  simp only [bundleProdExp, Prod.mk.injEq] at h
  obtain ⟨rfl, hexp⟩ := h
  have h1 : v₁ ∈ Metric.ball (0 : TangentSpace I x₁) (geodesicNormalRadius I M x₁) :=
    mem_ball_zero_iff.mpr hv₁
  have h2 : v₂ ∈ Metric.ball (0 : TangentSpace I x₁) (geodesicNormalRadius I M x₁) :=
    mem_ball_zero_iff.mpr hv₂
  exact TotalSpace.ext rfl
    (heq_of_eq ((isNormalDomain_ball_geodesicNormalRadius x₁).injOn h1 h2 hexp))

/-- `π × exp` is a `C^∞` local diffeomorphism on `geodesicExpDomainBundle`. -/
theorem isLocalDiffeomorphOn_bundleProdExp_geodesicExpDomainBundle :
    IsLocalDiffeomorphOn I.tangent (I.prod I) ∞ (bundleProdExp I M)
      (geodesicExpDomainBundle I M : Set (TangentBundle I M)) := by
  rintro ⟨⟨x, v⟩, hv⟩
  exact isLocalDiffeomorphAt_prodMk_proj_riemannianExp_of_isNormalDomain
    (isNormalDomain_ball_geodesicNormalRadius x) (mem_ball_zero_iff.mpr hv)

/-- For any `Nonempty M`, `(π × exp)` restricts to a `C^∞` partial diffeomorphism from
`geodesicExpDomainBundle` onto its open image in `M × M`. -/
def bundleExpPartialDiffeomorph [Nonempty M] :
    PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞ :=
  have : Nonempty (TangentBundle I M) :=
    ⟨zeroSection E (TangentSpace I) (Classical.arbitrary M)⟩
  (isLocalDiffeomorphOn_bundleProdExp_geodesicExpDomainBundle (I := I) (M := M)
    ).partialDiffeomorphOfInjOn (geodesicExpDomainBundle I M).isOpen
    (injOn_bundleProdExp_geodesicExpDomainBundle (I := I))

variable (I M) in
/-- Open neighborhood $\mathscr{V} \subset M \times M$ of the diagonal given by the image of
`geodesicExpDomainBundle` under `π × exp`. -/
def geodesicLogDomainPair : TopologicalSpace.Opens (M × M) where
  carrier := bundleProdExp I M '' (geodesicExpDomainBundle I M : Set (TangentBundle I M))
  is_open' := by
    rcases isEmpty_or_nonempty M with hE | _
    · rw [eq_empty_of_isEmpty (bundleProdExp I M '' _)]; exact isOpen_empty
    · exact (isLocalDiffeomorphOn_bundleProdExp_geodesicExpDomainBundle (I := I) (M := M)
        ).isLocalHomeomorphOn.isOpen_image (geodesicExpDomainBundle I M).isOpen

/-- Membership characterization for `geodesicLogDomainPair`. -/
@[simp, grind =]
theorem mem_geodesicLogDomainPair_iff {p : M × M} :
    p ∈ geodesicLogDomainPair I M ↔
      ∃ v : TangentSpace I p.1,
        ‖v‖ < geodesicNormalRadius I M p.1 ∧ riemannianExp I M p.1 v = p.2 := by
  constructor
  · rintro ⟨⟨x, v⟩, hv, h⟩
    simp only [bundleProdExp] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨⟨p.1, v⟩, hv, Prod.ext rfl h⟩

/-- Every diagonal pair `(p, p)` lies in `geodesicLogDomainPair`. -/
theorem self_mem_geodesicLogDomainPair (p : M) : (p, p) ∈ geodesicLogDomainPair I M :=
  mem_geodesicLogDomainPair_iff.mpr
    ⟨0, by simpa using geodesicNormalRadius_pos p, riemannianExp_zero p⟩

variable (I M) in
/-- The smooth inverse $\Phi : \mathscr{V} \to \mathscr{U}$ of $\pi \times \exp$, returning the
initial tangent vector in $T_p M$ of the unique minimal geodesic from `p` to `q` for
`(p, q) ∈ geodesicLogDomainPair I M` (totalized by `invFunOn`). -/
def bundleLog (pq : M × M) : TangentBundle I M :=
  have : Nonempty (TangentBundle I M) := ⟨zeroSection E (TangentSpace I) pq.1⟩
  invFunOn (bundleProdExp I M) (geodesicExpDomainBundle I M : Set (TangentBundle I M)) pq

/-- Unfolding identity for `bundleLog`. -/
theorem bundleLog_def (pq : M × M) :
    bundleLog I M pq =
      have : Nonempty (TangentBundle I M) := ⟨zeroSection E (TangentSpace I) pq.1⟩
      invFunOn (bundleProdExp I M)
        (geodesicExpDomainBundle I M : Set (TangentBundle I M)) pq := rfl

section BundleLogAPI

variable [Nonempty M]

@[simp]
theorem bundleExpPartialDiffeomorph_source :
    (bundleExpPartialDiffeomorph (I := I) (M := M)).source =
      (geodesicExpDomainBundle I M : Set (TangentBundle I M)) := by
  have : Nonempty (TangentBundle I M) :=
    ⟨zeroSection E (TangentSpace I) (Classical.arbitrary M)⟩
  exact IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source _ _ _

@[simp]
theorem bundleExpPartialDiffeomorph_target :
    (bundleExpPartialDiffeomorph (I := I) (M := M)).target =
      (geodesicLogDomainPair I M : Set (M × M)) := by
  have : Nonempty (TangentBundle I M) :=
    ⟨zeroSection E (TangentSpace I) (Classical.arbitrary M)⟩
  exact IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_target _ _ _

@[simp]
theorem coe_bundleExpPartialDiffeomorph :
    ⇑(bundleExpPartialDiffeomorph (I := I) (M := M)) = bundleProdExp I M := by
  have : Nonempty (TangentBundle I M) :=
    ⟨zeroSection E (TangentSpace I) (Classical.arbitrary M)⟩
  exact IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _

@[simp]
theorem bundleExpPartialDiffeomorph_symm_apply (pq : M × M) :
    (bundleExpPartialDiffeomorph (I := I) (M := M)).toPartialEquiv.symm pq =
      bundleLog I M pq := by
  have : Nonempty (TangentBundle I M) :=
    ⟨zeroSection E (TangentSpace I) (Classical.arbitrary M)⟩
  exact IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_symm_apply _ _ _ pq

/-- The `C^∞` diffeomorphism $\pi \times \exp : \mathscr{U} \simeqₘ^∞ \mathscr{V}$ between the
open starlike bundle domain and the open neighborhood of the diagonal in $M \times M$. -/
def bundleExpDiffeomorph :
    geodesicExpDomainBundle I M ≃ₘ^∞⟮I.tangent, I.prod I⟯ geodesicLogDomainPair I M where
  toEquiv :=
    { toFun := fun z ↦ ⟨bundleProdExp I M z.1, mem_image_of_mem _ z.2⟩
      invFun := fun pq ↦
        ⟨bundleLog I M pq.1, by
          have : Nonempty (TangentBundle I M) := ⟨zeroSection E (TangentSpace I) pq.1.1⟩
          exact invFunOn_mem pq.2⟩
      left_inv := fun z ↦ Subtype.ext
        (by
          have : Nonempty (TangentBundle I M) := ⟨z.1⟩
          exact (injOn_bundleProdExp_geodesicExpDomainBundle (I := I) (M := M)).leftInvOn_invFunOn
            z.2)
      right_inv := fun pq ↦ Subtype.ext
        (by
          have : Nonempty (TangentBundle I M) := ⟨zeroSection E (TangentSpace I) pq.1.1⟩
          exact invFunOn_eq pq.2) }
  contMDiff_toFun := by
    have hcont : ContMDiffOn I.tangent (I.prod I) ∞ (bundleProdExp I M)
        (geodesicExpDomainBundle I M : Set (TangentBundle I M)) :=
      (isLocalDiffeomorphOn_bundleProdExp_geodesicExpDomainBundle (I := I) (M := M)).contMDiffOn
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 fun z ↦
      ((hcont z.1 z.2).contMDiffAt
        ((geodesicExpDomainBundle I M).isOpen.mem_nhds z.2)).comp z
        contMDiff_subtype_val.contMDiffAt
  contMDiff_invFun := by
    have h := (bundleExpPartialDiffeomorph (I := I) (M := M)).symm.contMDiffOn
    change ContMDiffOn (I.prod I) I.tangent ∞
      (fun y ↦ (bundleExpPartialDiffeomorph (I := I) (M := M)).toPartialEquiv.symm y)
      (bundleExpPartialDiffeomorph (I := I) (M := M)).target at h
    have hcont : ContMDiffOn (I.prod I) I.tangent ∞ (bundleLog I M)
        (geodesicLogDomainPair I M : Set (M × M)) := by
      simpa only [bundleExpPartialDiffeomorph_target, bundleExpPartialDiffeomorph_symm_apply]
        using h
    exact (TauCeti.ContMDiff.subtypeVal_comp_iff _ _).1 fun pq ↦
      ((hcont pq.1 pq.2).contMDiffAt
        ((geodesicLogDomainPair I M).isOpen.mem_nhds pq.2)).comp pq
        contMDiff_subtype_val.contMDiffAt

end BundleLogAPI

/-- For `(p, q) ∈ geodesicLogDomainPair I M`, `bundleLog I M (p, q)` lies in
`geodesicExpDomainBundle I M`. -/
theorem bundleLog_mem {pq : M × M} (hpq : pq ∈ geodesicLogDomainPair I M) :
    bundleLog I M pq ∈ geodesicExpDomainBundle I M := by
  have : Nonempty (TangentBundle I M) := ⟨zeroSection E (TangentSpace I) pq.1⟩
  exact invFunOn_mem hpq

/-- For `(p, q) ∈ geodesicLogDomainPair I M`, the base projection of `bundleLog I M (p, q)` is
`p`. -/
@[simp]
theorem bundleLog_proj {p q : M} (hpq : (p, q) ∈ geodesicLogDomainPair I M) :
    (bundleLog I M (p, q)).proj = p := by
  have : Nonempty (TangentBundle I M) := ⟨zeroSection E (TangentSpace I) p⟩
  exact congrArg Prod.fst (invFunOn_eq hpq)

/-- For `(p, q) ∈ geodesicLogDomainPair I M`, exponentiating `bundleLog I M (p, q)` gives `q`. -/
@[simp]
theorem riemannianExp_bundleLog {p q : M} (hpq : (p, q) ∈ geodesicLogDomainPair I M) :
    riemannianExp I M (bundleLog I M (p, q)).proj (bundleLog I M (p, q)).2 = q := by
  have : Nonempty (TangentBundle I M) := ⟨zeroSection E (TangentSpace I) p⟩
  exact congrArg Prod.snd (invFunOn_eq hpq)

/-- Left inverse identity: `bundleLog I M (bundleProdExp I M z) = z` on
`geodesicExpDomainBundle`. -/
@[simp]
theorem bundleLog_bundleProdExp {z : TangentBundle I M}
    (hz : z ∈ geodesicExpDomainBundle I M) :
    bundleLog I M (bundleProdExp I M z) = z := by
  have : Nonempty (TangentBundle I M) := ⟨z⟩
  exact injOn_bundleProdExp_geodesicExpDomainBundle.leftInvOn_invFunOn hz

/-- Smoothness of `bundleLog` on `geodesicLogDomainPair`. -/
theorem contMDiffOn_bundleLog :
    ContMDiffOn (I.prod I) I.tangent ∞ (bundleLog I M)
      (geodesicLogDomainPair I M : Set (M × M)) := by
  rcases isEmpty_or_nonempty M with hE | _
  · intro x _
    exact (hE.false x.1).elim
  · have h := (bundleExpPartialDiffeomorph (I := I) (M := M)).symm.contMDiffOn
    change ContMDiffOn (I.prod I) I.tangent ∞
      (fun y ↦ (bundleExpPartialDiffeomorph (I := I) (M := M)).toPartialEquiv.symm y)
      (bundleExpPartialDiffeomorph (I := I) (M := M)).target at h
    simpa only [bundleExpPartialDiffeomorph_target, bundleExpPartialDiffeomorph_symm_apply] using h

/-- Smoothness of `(p, q) ↦ ‖(bundleLog I M (p, q)).2‖ ^ 2` on `geodesicLogDomainPair`. -/
theorem contMDiffOn_norm_sq_bundleLog :
    ContMDiffOn (I.prod I) 𝓘(ℝ) ∞
      (fun pq : M × M ↦ ‖(bundleLog I M pq).2‖ ^ 2)
      (geodesicLogDomainPair I M : Set (M × M)) := by
  rcases isEmpty_or_nonempty M with hE | _
  · intro x _
    exact (hE.false x.1).elim
  · have hlog : ContMDiffOn (I.prod I) I.tangent ∞ (bundleLog I M)
        (geodesicLogDomainPair I M : Set (M × M)) := contMDiffOn_bundleLog
    intro pq hpq
    have hlog_at := hlog.contMDiffAt ((geodesicLogDomainPair I M).isOpen.mem_nhds hpq)
    have hinner := ContMDiffAt.inner_bundle (IM := I.prod I) (IB := I) (F := E)
      (E := fun x : M ↦ TangentSpace I x) (b := fun x ↦ (bundleLog I M x).proj)
      (v := fun x ↦ (bundleLog I M x).2) (w := fun x ↦ (bundleLog I M x).2)
      hlog_at hlog_at
    refine hinner.contMDiffWithinAt.congr (fun x _ ↦ ?_) ?_
    · exact (real_inner_self_eq_norm_sq _).symm
    · exact (real_inner_self_eq_norm_sq _).symm

/-- **Sequential continuity of `bundleLog` (repaired local Lemma 2.1(i))**: if `(xₙ, yₙ) → (x₀, y₀)`
in `M × M` with `(x₀, y₀) ∈ geodesicLogDomainPair I M`, then `Φ(xₙ, yₙ) → Φ(x₀, y₀)` in `TM`. -/
theorem tendsto_bundleLog_of_mem_geodesicLogDomainPair {α : Type*} {l : Filter α}
    {x y : α → M} {x₀ y₀ : M}
    (h0 : (x₀, y₀) ∈ geodesicLogDomainPair I M)
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun a ↦ bundleLog I M (x a, y a)) l (𝓝 (bundleLog I M (x₀, y₀))) := by
  have hcont : ContinuousAt (bundleLog I M) (x₀, y₀) :=
    ((contMDiffOn_bundleLog (I := I) (M := M)).contMDiffAt
      ((geodesicLogDomainPair I M).isOpen.mem_nhds h0)).continuousAt
  exact hcont.tendsto.comp (hx.prodMk_nhds hy)

section MetricProperties

variable [IsRiemannianManifold I M]

/-- For `z ∈ geodesicExpDomainBundle I M`, the radial distance equals `‖z.2‖`. -/
theorem dist_riemannianExp_eq_norm_of_mem_geodesicExpDomainBundle {z : TangentBundle I M}
    (hz : z ∈ geodesicExpDomainBundle I M) :
    dist z.proj (riemannianExp I M z.proj z.2) = ‖z.2‖ :=
  (isNormalDomain_ball_geodesicNormalRadius z.proj).dist_riemannianExp_eq_of_mem_ball
    Subset.rfl (mem_ball_zero_iff.mpr hz)

/-- For `(p, q) ∈ geodesicLogDomainPair I M`, `‖(bundleLog I M (p, q)).2‖ = dist p q`. -/
theorem norm_bundleLog_eq_dist {p q : M} (hpq : (p, q) ∈ geodesicLogDomainPair I M) :
    ‖(bundleLog I M (p, q)).2‖ = dist p q := by
  have hmem := bundleLog_mem hpq
  have hdist := dist_riemannianExp_eq_norm_of_mem_geodesicExpDomainBundle hmem
  calc ‖(bundleLog I M (p, q)).2‖
      = dist (bundleLog I M (p, q)).proj
          (riemannianExp I M (bundleLog I M (p, q)).proj (bundleLog I M (p, q)).2) := hdist.symm
    _ = dist p q := by rw [riemannianExp_bundleLog hpq, bundleLog_proj hpq]

/-- For `z ∈ geodesicExpDomainBundle I M`, the radial curve `t ↦ exp_{z.proj}(t • z.2)` on
`[0, 1]` is the unique minimal geodesic from `z.proj` to `exp_{z.proj}(z.2)`. -/
theorem eqOn_riemannianExp_smul_of_mem_geodesicExpDomainBundle {z : TangentBundle I M}
    (hz : z ∈ geodesicExpDomainBundle I M) {γ : ℝ → M} (hγ : IsGeodesicCurveOn I γ (Icc 0 1))
    (hγ0 : γ 0 = z.proj) (hγ1 : γ 1 = riemannianExp I M z.proj z.2)
    (hlen : pathELength I γ 0 1 = edist z.proj (riemannianExp I M z.proj z.2)) :
    EqOn γ (fun t : ℝ ↦ riemannianExp I M z.proj (t • z.2)) (Icc 0 1) := by
  have hU := isNormalDomain_ball_geodesicNormalRadius (I := I) z.proj
  have hzball : z.2 ∈ Metric.ball (0 : TangentSpace I z.proj) (geodesicNormalRadius I M z.proj) :=
    mem_ball_zero_iff.mpr hz
  have hmaps : MapsTo γ (Icc 0 1)
      (riemannianExp I M z.proj '' Metric.ball 0 (geodesicNormalRadius I M z.proj)) := by
    intro t ht
    rw [hU.image_riemannianExp_ball Subset.rfl, Metric.mem_eball', ← hγ0]
    calc edist (γ 0) (γ t) ≤ pathELength I γ 0 t :=
          TauCeti.IsRiemannianManifold.edist_le_pathELength
            (hγ.contMDiffOn.of_le (by simp) |>.mono (Icc_subset_Icc le_rfl ht.2)) ht.1
      _ ≤ pathELength I γ 0 1 := by
          rw [← pathELength_add ht.1 ht.2]
          exact le_self_add
      _ = ‖z.2‖ₑ := by
          rw [hlen, edist_dist, dist_riemannianExp_eq_norm_of_mem_geodesicExpDomainBundle hz,
            ofReal_norm]
      _ < ENNReal.ofReal (geodesicNormalRadius I M (γ 0)) := by
          rw [← ofReal_norm, hγ0]
          exact (ENNReal.ofReal_lt_ofReal_iff (geodesicNormalRadius_pos z.proj)).mpr hz
  have hlen' : pathELength I γ 0 1 ≤
      pathELength I (fun t : ℝ ↦ riemannianExp I M z.proj (t • z.2)) 0 1 := by
    rw [hlen, hU.pathELength_riemannianExp_smul_eq_edist_of_mem_ball Subset.rfl hzball]
  exact hU.eqOn_riemannianExp_smul_of_geodesic_pathELength_le hzball hγ hmaps hγ0 hγ1 hlen'

end MetricProperties

/-! ### 4. The geodesic flow $\Omega : \mathscr{W} \to TM$ -/

variable (I M) in
/-- Open domain $\mathscr{W} = \{(u, t) \in TM \times \mathbb{R} \mid t u \in \mathscr{U}\}$
of the geodesic flow $\Omega$. -/
def geodesicFlowDomain : TopologicalSpace.Opens (TangentBundle I M × ℝ) where
  carrier := {q : TangentBundle I M × ℝ |
    TotalSpace.mk' E q.1.proj (q.2 • q.1.2) ∈ geodesicExpDomainBundle I M}
  is_open' := by
    have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
      (V := fun x : M ↦ TangentSpace I x)
    have hnorm : Continuous (fun q : TangentBundle I M × ℝ ↦ |q.2| * ‖q.1.2‖) :=
      (continuous_abs.comp continuous_snd).mul
        ((TauCeti.continuous_norm_bundle E (TangentSpace I)).comp continuous_fst)
    have hrad : Continuous (fun q : TangentBundle I M × ℝ ↦ geodesicNormalRadius I M q.1.proj) :=
      (continuous_geodesicNormalRadius (I := I) (M := M)).comp
        ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_fst)
    have heq : {q : TangentBundle I M × ℝ |
        TotalSpace.mk' E q.1.proj (q.2 • q.1.2) ∈ geodesicExpDomainBundle I M} =
        {q : TangentBundle I M × ℝ | |q.2| * ‖q.1.2‖ < geodesicNormalRadius I M q.1.proj} := by
      ext ⟨u, t⟩
      simp [norm_smul, Real.norm_eq_abs]
    rw [heq]
    exact isOpen_lt hnorm hrad

/-- Membership characterization for `geodesicFlowDomain`. -/
@[simp, grind =]
theorem mem_geodesicFlowDomain_iff {u : TangentBundle I M} {t : ℝ} :
    (u, t) ∈ geodesicFlowDomain I M ↔
      TotalSpace.mk' E u.proj (t • u.2) ∈ geodesicExpDomainBundle I M := Iff.rfl

/-- `TM × {0}` is contained in `geodesicFlowDomain`. -/
theorem mk_zero_mem_geodesicFlowDomain (u : TangentBundle I M) :
    (u, (0 : ℝ)) ∈ geodesicFlowDomain I M := by
  rw [mem_geodesicFlowDomain_iff, mem_geodesicExpDomainBundle_iff]
  simpa [zero_smul] using geodesicNormalRadius_pos (I := I) u.proj

/-- Every `(u, t) ∈ geodesicFlowDomain I M` satisfies `t ∈ geodesicInterval I M u.proj u.2`. -/
theorem mem_geodesicInterval_of_mem_geodesicFlowDomain {u : TangentBundle I M} {t : ℝ}
    (hut : (u, t) ∈ geodesicFlowDomain I M) :
    t ∈ geodesicInterval I M u.proj u.2 :=
  mem_geodesicInterval_iff_smul_mem_expDomain.mpr
    (mem_expDomain_of_mem_geodesicExpDomainBundle (I := I) (mem_geodesicFlowDomain_iff.mp hut))

variable (I M) in
/-- The **geodesic flow** $\Omega(u, t) = \partial_t (\exp_{\pi(u)}(t u))$ as a map
`TM × ℝ → TM`, totalized via the maximal integral curve of the geodesic spray. -/
def geodesicFlow (q : TangentBundle I M × ℝ) : TangentBundle I M :=
  maximalIntegralCurve (geodesicSpray I M) q.1 q.2

omit [I.Boundaryless] in
/-- Unfolding identity for `geodesicFlow`. -/
theorem geodesicFlow_def (q : TangentBundle I M × ℝ) :
    geodesicFlow I M q = maximalIntegralCurve (geodesicSpray I M) q.1 q.2 := rfl

/-- On `geodesicFlowDomain`, the base projection of `geodesicFlow (u, t)` is
`exp_{u.proj}(t u.2)`. -/
@[simp]
theorem geodesicFlow_proj {u : TangentBundle I M} {t : ℝ}
    (hut : (u, t) ∈ geodesicFlowDomain I M) :
    (geodesicFlow I M (u, t)).proj = riemannianExp I M u.proj (t • u.2) := by
  have ht := mem_geodesicInterval_of_mem_geodesicFlowDomain hut
  rw [geodesicFlow_def, maximalIntegralCurve_geodesicSpray ht, riemannianExp_smul]

/-- On `geodesicFlowDomain`, `geodesicFlow (u, t)` equals the velocity lift of
`s ↦ exp_{u.proj}(s • u.2)` at time `t`. -/
theorem geodesicFlow_eq_curveVelocityLift {u : TangentBundle I M} {t : ℝ}
    (hut : (u, t) ∈ geodesicFlowDomain I M) :
    geodesicFlow I M (u, t) =
      curveVelocityLift I (fun s : ℝ ↦ riemannianExp I M u.proj (s • u.2)) t := by
  have ht := mem_geodesicInterval_of_mem_geodesicFlowDomain hut
  have hcurve :
      (fun s : ℝ ↦ riemannianExp I M u.proj (s • u.2)) = maximalGeodesic I M u.proj u.2 :=
    funext (riemannianExp_smul u.proj u.2)
  rw [geodesicFlow_def, maximalIntegralCurve_geodesicSpray ht, hcurve,
    curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds ht), curveVelocityLift_apply]

/-- Smoothness of the geodesic flow $\Omega$ on `geodesicFlowDomain`. -/
theorem contMDiffOn_geodesicFlow :
    ContMDiffOn (I.tangent.prod 𝓘(ℝ, ℝ)) I.tangent ∞ (geodesicFlow I M)
      (geodesicFlowDomain I M : Set (TangentBundle I M × ℝ)) := by
  refine (contMDiffOn_maximalIntegralCurve_geodesicSpray (I := I) (M := M)).mono ?_
  rintro ⟨u, t⟩ hut
  exact mem_geodesicInterval_of_mem_geodesicFlowDomain hut

end GlobalGeodesicFlow

/-! ### 5. Non-vacuity and non-tautology witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness on `ℝ²`: `geodesicExpDomainBundle` separates zero vectors from sufficiently
large vectors, and diagonal points lie in `geodesicLogDomainPair`. -/
theorem exists_mem_geodesicLogDomainPair_and_not_mem_geodesicExpDomainBundle_euclidean2 :
    (∃ z₁ z₂ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
      z₁ ∈ geodesicExpDomainBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ∧
      z₂ ∉ geodesicExpDomainBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) ∧
    ((0 : EuclideanSpace ℝ (Fin 2)), (0 : EuclideanSpace ℝ (Fin 2))) ∈
      geodesicLogDomainPair 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let r₀ : ℝ := geodesicNormalRadius 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2))
  let v₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
    (r₀ + 1) • e₀
  refine ⟨⟨zeroSection (EuclideanSpace ℝ (Fin 2))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 0,
    ⟨0, v₀⟩,
    zeroSection_mem_geodesicExpDomainBundle 0, ?_⟩, self_mem_geodesicLogDomainPair 0⟩
  rw [mem_geodesicExpDomainBundle_iff, not_lt]
  have hpos : 0 < r₀ := geodesicNormalRadius_pos
    (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (M := EuclideanSpace ℝ (Fin 2))
    (0 : EuclideanSpace ℝ (Fin 2))
  have hunit : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [PiLp.norm_single]
    simp
  have hnorm_v₀ : ‖v₀‖ = r₀ + 1 := by
    rw [norm_tangentSpace_vectorSpace]
    change ‖(r₀ + 1) • e₀‖ = r₀ + 1
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hunit, mul_one]
  change r₀ ≤ ‖v₀‖
  rw [hnorm_v₀]
  linarith

end Witnesses

end GeodesicConvex

end
