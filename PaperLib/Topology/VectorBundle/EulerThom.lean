module

public import PaperLib.AlgebraicTopology.Duality.PoincareDuality
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Topology.VectorBundle.Complement
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.AlgebraicTopology.Disk
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Sphere.Connected
import TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# Odd-Rank Euler Torsion, Relative Thom–Euler Restrictions, and Even-Sphere Euler Numbers

This module develops three foundational results on Euler classes, Thom classes, and local section
indices of oriented real vector bundles:

1. **Odd-rank Euler-class torsion vanishing**: any oriented rank-`(2 * m + 1)` real vector bundle
   has vanishing Euler class whenever `H^{2m+1}(B; ULift ℤ)` has no nontrivial `2`-torsion, and in
   particular over every path-connected `(2 * m + 1)`-dimensional integral Poincaré duality space.
2. **Relative Thom–Euler restrictions and Poincaré duality**: for a continuous section `s` nonzero
   outside `S` and any `A ⊆ Sᶜ`, `TauCeti.VectorBundleOrientation.thomRestriction` pulls back the
   Thom class to `H^{n+1}(B, A; ℤ)`, recovers `o.eulerClass hF` in absolute cohomology, agrees with
   local section indices on isolating meridional neighborhoods, and evaluates on the relative
   fundamental class of a compact oriented `(n + 1)`-manifold with finite zero locus as
   `∑ z, o.sectionIndex hF oM hs z`.
3. **Even-sphere Euler numbers and complement non-invariance**: for every positive even-dimensional
   sphere `S^{n+1}` (`Odd n`), the height gradient `x ↦ e₀ - ⟪x, e₀⟫ x` has index `+1` at `±e₀` in
   stereographic coordinates, giving tangent Euler number `+2` (outward) and `±2` (arbitrary), and
   likewise for `(ℝ ∙ x)ᗮ`. Over `S²`, `(ℝ ∙ e₀)ᗮ` and `(ℝ ∙ x)ᗮ` have Euler classes `0` vs `≠ 0`.

## Main declarations

- **Odd-rank torsion**: `TauCeti.VectorBundleOrientation.eulerClass_eq_zero_of_no_two_torsion`,
  `eulerClass_eq_zero_of_isPoincareDualitySpace`, `eulerClass_sphere_odd_eq_zero`.
- **Relative Thom–Euler**: `TauCeti.VectorBundleOrientation.thomRestriction`, `thomRestriction_def`,
  `thomRestriction_comp_singularCohomologyπ`, `thomRestriction_mono`, `thomRestriction_empty`,
  `singularKronecker_thomPullback_localOrientationAlong`,
  `singularKronecker_thomRestriction_localOrientationAlong`,
  `singularKronecker_thomRestriction_homologyπ_fundamentalClass`,
  `singularKronecker_thomRestriction_fundamentalClassOn`.
- **Even-sphere Euler numbers & complement witnesses**: `TauCeti.finrank_sphereComplementModel`,
  `TauCeti.evalFundamentalClass_eulerClass_tangent_sphere_of_odd`,
  `TauCeti.evalFundamentalClass_eulerClass_tangent_sphere_eq_two_or_neg_two`,
  `TauCeti.eulerClass_tangent_sphere_ne_zero`, `TauCeti.sphereRadialInclusion`,
  `TauCeti.sphereRadialInclusion_apply`, `TauCeti.continuous_sphereRadialInclusion`,
  `TauCeti.injective_sphereRadialInclusion`,
  `TauCeti.range_bundleComplementProjection_sphereRadialInclusion`,
  `TauCeti.evalFundamentalClass_eulerClass_sphereRadialComplement_eq_two_or_neg_two`,
  `TauCeti.sphereFirstCoordInclusion`, `TauCeti.sphereFirstCoordInclusion_def`,
  `TauCeti.sphereFirstCoordInclusion_apply`, `TauCeti.continuous_sphereFirstCoordInclusion`,
  `TauCeti.injective_sphereFirstCoordInclusion`,
  `TauCeti.exists_two_rankOne_complement_different_eulerClass`.
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Filter Limits Metric Module Set Topology
open ContinuousLinearMap (inCoordinates)
open scoped InnerProductSpace Manifold

universe w

/-! ### 1. Odd-rank Euler-class torsion vanishing -/

namespace TauCeti.VectorBundleOrientation

section OddRankTorsion

/-- **Odd-rank Euler class vanishes modulo 2-torsion**: if `E → B` is an oriented bundle of odd
rank `2 * m + 1` and `H^{2m+1}(B; ULift ℤ)` has no nontrivial 2-torsion, then `e(E, o) = 0`. -/
theorem eulerClass_eq_zero_of_no_two_torsion {B : Type w} [TopologicalSpace B] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type w} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {m : ℕ}
    (o : VectorBundleOrientation F E (Fin (2 * m + 1))) (hF : finrank ℝ F = 2 * m + 1)
    (h2 : ∀ x : (TopCat.of B).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{w} ℤ)) (2 * m + 1), 2 • x = 0 → x = 0) :
    o.eulerClass hF = 0 :=
  h2 _ (o.two_smul_eulerClass hF (even_two_mul m))

/-- **Odd-rank Euler class vanishes over a path-connected integral Poincaré duality space**:
over a path-connected `ℤ`-oriented Poincaré duality space `B` of dimension `2 * m + 1`,
`H^{2m+1}(B; ℤ) ≃ₗ[ℤ] H_0(B; ℤ) ≃ₗ[ℤ] ℤ` is torsion-free, forcing `e(E, o) = 0`. -/
theorem eulerClass_eq_zero_of_isPoincareDualitySpace {B : Type} [TopologicalSpace B]
    [PathConnectedSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type}
    [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E] {m : ℕ}
    [TopologicalSpace.IsPoincareDualitySpace ℤ (2 * m + 1) B]
    (o : VectorBundleOrientation F E (Fin (2 * m + 1))) (hF : finrank ℝ F = 2 * m + 1) :
    o.eulerClass hF = 0 := by
  refine o.eulerClass_eq_zero_of_no_two_torsion hF fun x hx ↦ ?_
  let eULift : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
    LinearEquiv.toModuleIso (ULift.moduleEquiv (R := ℤ) (M := ℤ))
  let C0 := (TopCat.toSSet.obj (TopCat.of B)).chainComplex (ModuleCat.of ℤ ℤ)
  let eCoh₁ := ((TopCat.of B).singularCohomologyChainCoefficientIso ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) eULift (2 * m + 1)).symm.toLinearEquiv.toAddEquiv
  let eCoh₂ := ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) _ (2 * m + 1)).mapIso
    ((C0.linearYonedaObjFunctor ℤ).mapIso eULift)).toLinearEquiv.toAddEquiv
  let ePD := TopologicalSpace.poincareCapEquiv ℤ (2 * m + 1) B (add_zero (2 * m + 1))
  let f := (eCoh₁.trans eCoh₂).trans ePD.toAddEquiv
  let y := f x
  have hy2 : 2 • y = 0 := by dsimp only [y]; rw [← map_nsmul f 2 x, hx, map_zero]
  have hy_span := TauCeti.singularHomology₀_eq_smul_singularHomology₀Section
    (k := ℤ) (X := TopCat.of B) (Classical.arbitrary B) y
  have hε0 :
      (ConcreteCategory.hom ((TopCat.of B).singularHomology₀ε (ModuleCat.of ℤ ℤ))) y = 0 := by
    have hε : 2 • ((TopCat.of B).singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom y = 0 := by
      rw [← map_nsmul, hy2, map_zero]
    change 2 * ((TopCat.of B).singularHomology₀ε (ModuleCat.of ℤ ℤ)).hom y = 0 at hε
    exact (mul_eq_zero.mp hε).resolve_left two_ne_zero
  have hy0 : y = 0 := by
    rw [hy_span, hε0]
    have hadd := add_smul (0 : ModuleCat.of ℤ ℤ) 0
      ((TauCeti.singularHomology₀Section (X := TopCat.of B) (ModuleCat.of ℤ ℤ)
        (Classical.arbitrary B)).hom 1)
    rw [zero_add] at hadd
    exact (left_eq_add.mp hadd)
  exact f.injective (hy0.trans (map_zero f).symm)

/-- Witness on the nontrivial odd-dimensional sphere `S^{2m+1}`: every oriented rank-`(2 * m + 1)`
vector bundle over `TopCat.sphere (2 * m + 1)` has vanishing Euler class. -/
theorem eulerClass_sphere_odd_eq_zero {m : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : TopCat.sphere.{0} (2 * m + 1) → Type} [TopologicalSpace (TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    (o : VectorBundleOrientation F E (Fin (2 * m + 1))) (hF : finrank ℝ F = 2 * m + 1) :
    o.eulerClass hF = 0 :=
  o.eulerClass_eq_zero_of_isPoincareDualitySpace hF

end OddRankTorsion

/-! ### 2. Relative Thom–Euler restriction and meridional Kronecker comparison -/

section ThomRestriction

variable {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
  {n : ℕ} (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)

/-- For a continuous section `s` nonzero outside `S` and any subset `A ⊆ Sᶜ`, the **relative
Thom restriction** of `o` to `(B, A)` is the pullback of the Thom class along
`(B, A) ⟶ (B, Sᶜ) ⟶ (E, E₀)`. -/
def thomRestriction {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b))
    {S : Set B} (hS : ∀ b ∉ S, s b ≠ 0) {A : Set B} (hA : Set.MapsTo (𝟙 (TopCat.of B)) A Sᶜ) :
    (TopPair.ofSubset (X := TopCat.of B) A).singularCohomology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1) :=
  TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of B)) hA) (n + 1)
    (TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hS) (n + 1) (o.thomClass hF))

/-- Definitional expansion of `TauCeti.VectorBundleOrientation.thomRestriction`. -/
theorem thomRestriction_def {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b))
    {S : Set B} (hS : ∀ b ∉ S, s b ≠ 0) {A : Set B} (hA : Set.MapsTo (𝟙 (TopCat.of B)) A Sᶜ) :
    o.thomRestriction hF hs hS hA =
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of B)) hA) (n + 1)
        (TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hS) (n + 1)
          (o.thomClass hF)) := rfl

/-- Mapping the relative Thom restriction in `H^{n+1}(B, A; ℤ)` to absolute cohomology
`H^{n+1}(B; ℤ)` recovers the Euler class `o.eulerClass hF`. -/
theorem thomRestriction_comp_singularCohomologyπ {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) {S : Set B} (hS : ∀ b ∉ S, s b ≠ 0)
    {A : Set B} (hA : Set.MapsTo (𝟙 (TopCat.of B)) A Sᶜ) :
    (TopPair.ofSubset (X := TopCat.of B) A).singularCohomologyπ
        (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1)
        (o.thomRestriction hF hs hS hA) = o.eulerClass hF := by
  rw [thomRestriction_def, ← ConcreteCategory.comp_apply,
    TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ, eulerClass_def,
    TauCeti.eulerClass_eq_singularCohomologyMap_thomPairMapOfNeZero F E hs hS (n + 1)]; rfl

/-- Compatibility of relative Thom restrictions under nested subsets `A₁ ⊆ A₂ ⊆ Sᶜ`. -/
theorem thomRestriction_mono {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b))
    {S : Set B} (hS : ∀ b ∉ S, s b ≠ 0) {A₁ A₂ : Set B}
    (hA₁ : Set.MapsTo (𝟙 (TopCat.of B)) A₁ Sᶜ) (hA₂ : Set.MapsTo (𝟙 (TopCat.of B)) A₂ Sᶜ)
    (hA₁₂ : Set.MapsTo (𝟙 (TopCat.of B)) A₁ A₂) :
    TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of B)) hA₁₂) (n + 1)
        (o.thomRestriction hF hs hS hA₂) = o.thomRestriction hF hs hS hA₁ := by
  rw [thomRestriction_def, thomRestriction_def, ← TopPair.singularCohomologyMap_comp_apply,
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq hA₁₂ hA₂ hA₁ (Category.id_comp _)]

/-- Taking `A = ∅` gives the absolute Euler class under `H^{n+1}(B, ∅; ℤ) → H^{n+1}(B; ℤ)`. -/
theorem thomRestriction_empty {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b))
    {S : Set B} (hS : ∀ b ∉ S, s b ≠ 0) :
    (TopPair.ofSubset (X := TopCat.of B) (∅ : Set B)).singularCohomologyπ
        (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) (n + 1)
        (o.thomRestriction hF hs hS (Set.mapsTo_empty _ _)) = o.eulerClass hF :=
  o.thomRestriction_comp_singularCohomologyπ hF hs hS (Set.mapsTo_empty _ _)

end ThomRestriction

section RelativePoincareDual

variable {M E' : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' M] {n : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : M → Type}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
  (oM : HomologicalOrientation M E' (n + 1)) {s : ∀ x, E x}
  (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))

/-- **Local meridional Kronecker pairing of the Thom pullback**: at a point `z` isolated in `S`
inside an open neighborhood `U` (`U ∩ S ⊆ {z}`), pairing `s^* u_E ∈ H^{n+1}(M, M \ S; ℤ)` with
`oM.localOrientationAlong` equals `o.sectionIndex hF oM hs z`. -/
theorem singularKronecker_thomPullback_localOrientationAlong {S : Set M} (hS : ∀ x ∉ S, s x ≠ 0)
    {z : M} {U : Set M} (hU : IsOpen U) (hz : z ∈ U) (hUS : ∀ x ∈ U, x ∈ S → x = z) :
    (((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularKronecker ℤ (n + 1)
      (TopPair.singularCohomologyMap (thomPairMapOfNeZero ⟨_, hs⟩ hS) (n + 1)
        (o.thomClass hF))).hom (oM.localOrientationAlong hU hz hUS)).down =
      o.sectionIndex hF oM hs z := by
  have hUz : ∀ x ∈ U, s x = 0 → x = z := fun x hx h0 ↦ hUS x hx (by_contra fun hxS ↦ hS x hxS h0)
  rw [o.sectionIndex_eq hF oM hs hU hz hUz, HomologicalOrientation.localOrientationAlong_def,
    localHomologyMap_def (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨Subtype.val, continuous_subtype_val⟩
      (S := {(⟨z, hz⟩ : U)}) (T := S) (fun x hx ↦ Subtype.ext (hUS x.1 x.2 hx)),
    ← ModuleCat.comp_apply, ← TopPair.singularKronecker_naturality,
    ← TopPair.singularCohomologyMap_comp_apply,
    ofSubsetMap_comp_thomPairMapOfNeZero_of_comp_eq (hf := rfl)]; rfl

/-- **Local meridional Kronecker pairing of the relative Thom restriction**: for any `K ⊇ S` (so
`Kᶜ ⊆ Sᶜ`) and open `U ∋ z` with `U ∩ K ⊆ {z}`, pairing `o.thomRestriction hF hs hS hK` with
`oM.localOrientationAlong` equals `o.sectionIndex hF oM hs z`. -/
theorem singularKronecker_thomRestriction_localOrientationAlong {S : Set M} (hS : ∀ x ∉ S, s x ≠ 0)
    {K : Set M} (hK : Set.MapsTo (𝟙 (TopCat.of M)) Kᶜ Sᶜ) {z : M} {U : Set M}
    (hU : IsOpen U) (hz : z ∈ U) (hUK : ∀ x ∈ U, x ∈ K → x = z) :
    (((TopPair.ofSubset (X := TopCat.of M) Kᶜ).singularKronecker ℤ (n + 1)
      (o.thomRestriction hF hs hS hK)).hom (oM.localOrientationAlong hU hz hUK)).down =
      o.sectionIndex hF oM hs z := by
  have hUS : ∀ x ∈ U, x ∈ S → x = z := fun x hxU hxS ↦ hUK x hxU (by_contra fun hxK ↦ hK hxK hxS)
  rw [thomRestriction_def, TopPair.singularKronecker_naturality]
  have hpush : TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) hK)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1) (oM.localOrientationAlong hU hz hUK) =
      oM.localOrientationAlong hU hz hUS := by
    rw [HomologicalOrientation.localOrientationAlong_def,
      HomologicalOrientation.localOrientationAlong_def,
      localHomologyMap_def (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨Subtype.val, continuous_subtype_val⟩
        (S := {(⟨z, hz⟩ : U)}) (T := K) (fun x hx ↦ Subtype.ext (hUK x.1 x.2 hx)),
      localHomologyMap_def (ModuleCat.of ℤ (ULift.{0} ℤ)) ⟨Subtype.val, continuous_subtype_val⟩
        (S := {(⟨z, hz⟩ : U)}) (T := S) (fun x hx ↦ Subtype.ext (hUS x.1 x.2 hx)),
      ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp,
      TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hpush]
  exact o.singularKronecker_thomPullback_localOrientationAlong hF oM hs hS hU hz hUS

/-- **Global Kronecker pairing of the relative Thom restriction on a compact oriented manifold**:
for every `A ⊆ Sᶜ`, pairing `o.thomRestriction hF hs hS hA` against the image of `[M]` in
`H_{n+1}(M, A; ℤ)` equals `∑ z ∈ hZ.toFinset, o.sectionIndex hF oM hs z`. -/
theorem singularKronecker_thomRestriction_homologyπ_fundamentalClass [CompactSpace M]
    (hE : finrank ℝ E' = n + 1) (hZ : {x | s x = 0}.Finite) {S : Set M} (hS : ∀ x ∉ S, s x ≠ 0)
    {A : Set M} (hA : Set.MapsTo (𝟙 (TopCat.of M)) A Sᶜ) :
    (((TopPair.ofSubset (X := TopCat.of M) A).singularKronecker ℤ (n + 1)
      (o.thomRestriction hF hs hS hA)).hom
        (((TopPair.ofSubset (X := TopCat.of M) A).singularHomologyπ
          (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1)).hom
          (oM.fundamentalClass hE))).down =
      ∑ z ∈ hZ.toFinset, o.sectionIndex hF oM hs z := by
  have hpair : ((TopCat.of M).singularKronecker ℤ (n + 1)
      ((TopPair.ofSubset (X := TopCat.of M) A).singularCohomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1)
        (o.thomRestriction hF hs hS hA))).hom (oM.fundamentalClass hE) =
      ((TopPair.ofSubset (X := TopCat.of M) A).singularKronecker ℤ (n + 1)
        (o.thomRestriction hF hs hS hA)).hom
          (((TopPair.ofSubset (X := TopCat.of M) A).singularHomologyπ
            (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) (n + 1)).hom
            (oM.fundamentalClass hE)) :=
    (ConcreteCategory.congr_hom (TopPair.singularKronecker_singularCohomologyπ
      (TopPair.ofSubset (X := TopCat.of M) A) ℤ (n + 1) (o.thomRestriction hF hs hS hA))
      (oM.fundamentalClass hE)).trans (ConcreteCategory.comp_apply _ _ _)
  rw [o.thomRestriction_comp_singularCohomologyπ hF hs hS hA] at hpair
  rw [← congrArg ULift.down hpair, ← oM.mapFundamentalClass_id hE,
    ← oM.evalFundamentalClass_apply hE _ (ContinuousMap.id M)]
  exact o.evalFundamentalClass_eulerClass_eq_sum_sectionIndex hF oM hs hE hZ

/-- **Relative Poincaré dual comparison for `thomRestriction`**: for any compact `K ⊇ S` (for
example `K = {x | s x = 0}`), pairing `o.thomRestriction hF hs hS hK` in `H^{n+1}(M, Kᶜ; ℤ)`
with `oM.fundamentalClassOn hE hKc` equals `∑ z ∈ hZ.toFinset, o.sectionIndex hF oM hs z`. -/
theorem singularKronecker_thomRestriction_fundamentalClassOn [CompactSpace M]
    (hE : finrank ℝ E' = n + 1) (hZ : {x | s x = 0}.Finite) {S : Set M} (hS : ∀ x ∉ S, s x ≠ 0)
    {K : Set M} (hK : Set.MapsTo (𝟙 (TopCat.of M)) Kᶜ Sᶜ) (hKc : IsCompact K) :
    (((TopPair.ofSubset (X := TopCat.of M) Kᶜ).singularKronecker ℤ (n + 1)
      (o.thomRestriction hF hs hS hK)).hom (oM.fundamentalClassOn hE hKc)).down =
      ∑ z ∈ hZ.toFinset, o.sectionIndex hF oM hs z := by
  rw [← oM.singularHomologyπ_fundamentalClass hE hKc]
  exact o.singularKronecker_thomRestriction_homologyπ_fundamentalClass hF oM hs hE hZ hS hK

end RelativePoincareDual

end TauCeti.VectorBundleOrientation

/-! ### 3. Even-sphere Euler numbers and rank-1 complement non-invariance witnesses -/

namespace TauCeti

section FiberwiseTransport

private def mapOrientationOfFiberwiseEquiv {B : Type w} [TopologicalSpace B]
    {F₁ F₂ : Type w} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {E₁ : B → Type w} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommMonoid (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    {E₂ : B → Type w} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommMonoid (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {n : ℕ} (o₁ : VectorBundleOrientation F₁ E₁ (Fin (n + 1)))
    (hF₁ : finrank ℝ F₁ = n + 1) (hF₂ : finrank ℝ F₂ = n + 1) {ψ : ∀ b, E₁ b ≃L[ℝ] E₂ b}
    (hψ : Continuous fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ v.proj (ψ v.proj v.2)) :
    VectorBundleOrientation F₂ E₂ (Fin (n + 1)) where
  toFun x := Orientation.map (Fin (n + 1)) (ψ x).toLinearEquiv (o₁ x)
  eventually_mapOrientation_eq' x₀ := by
    have := FiniteDimensional.of_finrank_eq_succ hF₁
    have := FiniteDimensional.of_finrank_eq_succ hF₂
    let eT := trivializationAt F₁ E₁ x₀
    let eE := trivializationAt F₂ E₂ x₀
    have hx₀T := FiberBundle.mem_baseSet_trivializationAt' (F := F₁) (E := E₁) x₀
    have hx₀E := FiberBundle.mem_baseSet_trivializationAt' (F := F₂) (E := E₂) x₀
    let L : B → F₁ →L[ℝ] F₂ := fun x ↦ inCoordinates F₁ E₁ F₂ E₂ x₀ x x₀ x (ψ x)
    have hL_cont : ContinuousAt L x₀ := by
      refine continuousAt_clm_apply.2 fun v ↦ ?_
      have hs : ContinuousAt (fun y ↦ TotalSpace.mk' F₁ y (eT.symm y v)) x₀ :=
        (eT.continuousOn_symm.continuousAt
          ((eT.open_baseSet.prod isOpen_univ).mem_nhds ⟨hx₀T, Set.mem_univ v⟩)).comp
            (continuousAt_id.prodMk continuousAt_const)
      refine ((eE.continuousAt (eE.mem_source.2 hx₀E)).comp
        (hψ.continuousAt.comp hs)).snd.congr_of_eventuallyEq ?_
      filter_upwards [eT.open_baseSet.mem_nhds hx₀T, eE.open_baseSet.mem_nhds hx₀E] with y hyT hyE
      simp only [L, inCoordinates, ContinuousLinearMap.comp_apply]
      rw [eT.symmL_apply hyT, Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hyE]; rfl
    let eM : F₂ ≃L[ℝ] F₁ := ContinuousLinearEquiv.ofFinrankEq (hF₂.trans hF₁.symm)
    let d : B → ℝ := fun x ↦ (eM.toContinuousLinearMap.comp (L x)).det
    have hd_cont : ContinuousAt d x₀ := ContinuousLinearMap.continuous_det.continuousAt.comp
      ((continuousAt_const (y := eM.toContinuousLinearMap)).clm_comp hL_cont)
    let equivAt (y : B) (hyT : y ∈ eT.baseSet) (hyE : y ∈ eE.baseSet) : F₁ ≃L[ℝ] F₁ :=
      (eT.continuousLinearEquivAt ℝ y hyT).symm.trans
        ((ψ y).trans ((eE.continuousLinearEquivAt ℝ y hyE).trans eM))
    have hLx₀ : eM.toContinuousLinearMap.comp (L x₀) = equivAt x₀ hx₀T hx₀E := by
      ext v; dsimp only [L]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inCoordinates_eq hx₀T hx₀E]
      dsimp only [equivAt, eT, eE]; simp [Trivialization.continuousLinearEquivAt_apply]
    have hd_ne : d x₀ ≠ 0 := by
      dsimp only [d]; rw [hLx₀]
      change LinearMap.det ((equivAt x₀ hx₀T hx₀E).toLinearEquiv : F₁ →ₗ[ℝ] F₁) ≠ 0
      rw [← LinearEquiv.coe_det]; exact Units.ne_zero _
    have hd_pos : ∀ᶠ x in 𝓝 x₀, 0 < d x * d x₀ :=
      (hd_cont.mul continuousAt_const).eventually (lt_mem_nhds (mul_self_pos.2 hd_ne))
    filter_upwards [o₁.eventually_mapOrientation_eq' x₀,
      (eT.open_baseSet.inter eE.open_baseSet).mem_nhds ⟨hx₀T, hx₀E⟩, hd_pos] with
      x hxo hxU hdx hxE
    have hmap_eq (y : B) (hyT : y ∈ eT.baseSet) (hyE : y ∈ eE.baseSet) :
        Orientation.map (Fin (n + 1)) eM.toLinearEquiv (eE.mapOrientation (Fin (n + 1)) hyE
          (Orientation.map (Fin (n + 1)) (ψ y).toLinearEquiv (o₁ y))) =
          Orientation.map (Fin (n + 1)) (equivAt y hyT hyE).toLinearEquiv
            (eT.mapOrientation (Fin (n + 1)) hyT (o₁ y)) := by
      rw [Trivialization.mapOrientation_apply, Trivialization.mapOrientation_apply,
        ← Orientation.map_trans, ← Orientation.map_trans, ← Orientation.map_trans]
      have hlin : (ψ y).toLinearEquiv.trans ((eE.linearEquivAt ℝ y hyE).trans eM.toLinearEquiv) =
          (eT.linearEquivAt ℝ y hyT).trans (equivAt y hyT hyE).toLinearEquiv := by
        ext v; simp [equivAt, Trivialization.linearEquivAt_apply,
          Trivialization.continuousLinearEquivAt_apply, eT.symm_apply_apply_mk hyT]
      rw [hlin]
    apply (Orientation.map (Fin (n + 1)) eM.toLinearEquiv).injective
    have hxT : x ∈ eT.baseSet := hxU.1
    rw [hmap_eq x hxT hxE, hmap_eq x₀ hx₀T hx₀E]; dsimp only [eT] at hxT ⊢
    have hxo' : (trivializationAt F₁ E₁ x₀).mapOrientation (Fin (n + 1)) hxT (o₁ x) =
        (trivializationAt F₁ E₁ x₀).mapOrientation (Fin (n + 1)) hx₀T (o₁ x₀) := hxo hxT
    rw [hxo', Orientation.map_eq_map_iff_det_mul_pos _ _ _ (by rw [Fintype.card_fin, hF₁])]
    have hdet_eq (y : B) (hyT : y ∈ eT.baseSet) (hyE : y ∈ eE.baseSet) :
        LinearMap.det ((equivAt y hyT hyE).toLinearEquiv : F₁ →ₗ[ℝ] F₁) = d y := by
      dsimp only [d, L, eT, eE]; rw [ContinuousLinearMap.inCoordinates_eq hyT hyE]; congr 1
    rwa [hdet_eq x hxT hxE, hdet_eq x₀ hx₀T hx₀E]

private theorem eulerClass_mapOrientationOfFiberwiseEquiv {B : Type w} [TopologicalSpace B]
    {F₁ F₂ : Type w} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {E₁ : B → Type w} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommMonoid (E₁ b)]
    [∀ b, Module ℝ (E₁ b)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
    {E₂ : B → Type w} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommMonoid (E₂ b)]
    [∀ b, Module ℝ (E₂ b)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
    {n : ℕ} (o₁ : VectorBundleOrientation F₁ E₁ (Fin (n + 1)))
    (hF₁ : finrank ℝ F₁ = n + 1) (hF₂ : finrank ℝ F₂ = n + 1) {ψ : ∀ b, E₁ b ≃L[ℝ] E₂ b}
    (hψ : Continuous fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ v.proj (ψ v.proj v.2)) :
    (mapOrientationOfFiberwiseEquiv o₁ hF₁ hF₂ hψ).eulerClass hF₂ = o₁.eulerClass hF₁ := by
  have := FiniteDimensional.of_finrank_eq_succ hF₁
  have := FiniteDimensional.of_finrank_eq_succ hF₂
  let o₂ := mapOrientationOfFiberwiseEquiv o₁ hF₁ hF₂ hψ
  have hthom : TopPair.singularCohomologyMap
      (thomPairMapOfFiberwise (g := ContinuousMap.id B) hψ) (n + 1) (o₂.thomClass hF₂) =
      o₁.thomClass hF₁ := by
    refine (VectorBundleOrientation.eq_thomClass_iff o₁ hF₁ _).2 fun e' _ x hx₁ ↦ ?_
    have hx₂ := FiberBundle.mem_baseSet_trivializationAt' (F := F₂) (E := E₂) x
    let e₂ := FiberBundle.trivializationAt' (F := F₂) (E := E₂) x
    let eM : F₂ ≃L[ℝ] F₁ := ContinuousLinearEquiv.ofFinrankEq (hF₂.trans hF₁.symm)
    let f₂ : E₁ x ≃L[ℝ] F₂ := (ψ x).trans (e₂.continuousLinearEquivAt ℝ x hx₂)
    let f₁ : E₁ x ≃L[ℝ] F₁ := f₂.trans eM
    have hf₂_eq : f₂ = f₁.trans eM.symm := by ext v; simp [f₁]
    rw [← TopPair.singularCohomologyMap_comp_apply,
      fiberThomPairMap_comp_thomPairMapOfFiberwise (g := ContinuousMap.id B) hψ x]
    change TopPair.singularCohomologyMap ((ψ x).complZeroPairIso.hom ≫
      fiberThomPairMap F₂ E₂ x) (n + 1) (o₂.thomClass hF₂) = _
    rw [TopPair.singularCohomologyMap_comp_apply,
      o₂.singularCohomologyMap_fiberThomPairMap_thomClass hF₂ _ hx₂,
      ← TopPair.singularCohomologyMap_comp_apply, ← Iso.trans_hom,
      ← ContinuousLinearEquiv.complZeroPairIso_trans]
    have ho₂ : e₂.mapOrientation (Fin (n + 1)) hx₂ (o₂ x) =
        Orientation.map (Fin (n + 1)) f₂.toLinearEquiv (o₁ x) := by
      rw [Trivialization.mapOrientation_apply]
      change Orientation.map (Fin (n + 1)) (e₂.linearEquivAt ℝ x hx₂)
        (Orientation.map (Fin (n + 1)) (ψ x).toLinearEquiv (o₁ x)) = _
      rw [← Orientation.map_trans (ψ x).toLinearEquiv (e₂.linearEquivAt ℝ x hx₂) (o₁ x)]; rfl
    change TopPair.singularCohomologyMap f₂.complZeroPairIso.hom (n + 1)
      ((e₂.mapOrientation (Fin (n + 1)) hx₂ (o₂ x)).localCohomologyClass hF₂) = _
    rw [ho₂, Trivialization.mapOrientation_apply]
    have hlhs : TopPair.singularCohomologyMap f₂.complZeroPairIso.hom (n + 1)
        ((Orientation.map (Fin (n + 1)) f₂.toLinearEquiv (o₁ x)).localCohomologyClass hF₂) =
        TopPair.singularCohomologyMap f₁.complZeroPairIso.hom (n + 1)
          ((Orientation.map (Fin (n + 1)) f₁.toLinearEquiv (o₁ x)).localCohomologyClass hF₁) := by
      rw [hf₂_eq, ContinuousLinearEquiv.complZeroPairIso_trans, Iso.trans_hom,
        TopPair.singularCohomologyMap_comp_apply]
      change TopPair.singularCohomologyMap f₁.complZeroPairIso.hom (n + 1)
        (TopPair.singularCohomologyMap eM.symm.complZeroPairIso.hom (n + 1)
          ((Orientation.map (Fin (n + 1)) (f₁.toLinearEquiv.trans eM.symm.toLinearEquiv)
            (o₁ x)).localCohomologyClass hF₂)) = _
      rw [Orientation.map_trans f₁.toLinearEquiv eM.symm.toLinearEquiv (o₁ x),
        Orientation.singularCohomologyMap_localCohomologyClass eM.symm _ hF₁ hF₂]
    exact hlhs.trans (Orientation.singularCohomologyMap_localCohomologyClass_map_eq
      (o₁ x) f₁ (e'.continuousLinearEquivAt ℝ x hx₁) hF₁ hF₁)
  rw [VectorBundleOrientation.eulerClass_def, VectorBundleOrientation.eulerClass_def, ← hthom]
  exact (ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise_id hψ (n + 1))
    (o₂.thomClass hF₂)).symm

end FiberwiseTransport

section EvenSphereTangent

private theorem localOrientation_euclideanSpace_fin {n : ℕ}
    (ω : Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1))) :
    (ω.localOrientation (finrank_euclideanSpace_fin (𝕜 := ℝ))).val =
      ((OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
        (by rw [OpenPartialHomeomorph.refl_source]; exact Set.mem_univ _) ω
        (finrank_euclideanSpace_fin (𝕜 := ℝ))).val := by
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let L : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin (n + 1))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift.symm
  let ω' := ω.map (Fin (n + 1)) L.toLinearEquiv
  have hE' : finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))) = n + 1 :=
    finrank_euclideanSpace_ulift_fin (n + 1)
  have hval : (ω.localOrientation (finrank_euclideanSpace_fin (𝕜 := ℝ))).val =
      (TopPair.singularHomologyMap L.toContinuousLinearEquiv.complZeroPairIso.inv R (n + 1)).hom
        (((OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
          (by rw [OpenPartialHomeomorph.refl_source]; exact Set.mem_univ _) ω' hE').val) := by
    have hsymm : ω.localOrientation (finrank_euclideanSpace_fin (𝕜 := ℝ)) =
        (ω'.localOrientation hE').map L.toContinuousLinearEquiv.complZeroPairIso.symm := by
      have hmap := Orientation.localOrientation_map L.toContinuousLinearEquiv ω
        (finrank_euclideanSpace_fin (𝕜 := ℝ)) hE'
      have hω' : ω' = ω.map (Fin (n + 1)) (L.toContinuousLinearEquiv :
          EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))) := rfl
      rw [hω', hmap, ← LocalOrientation.map_trans, Iso.self_symm_id, LocalOrientation.map_refl]
    rw [hsymm, Orientation.localOrientation_euclideanSpace ω' hE',
      LocalOrientation.coe_map, Iso.symm_hom]
  rw [hval, OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
    OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
  let e₀ := singularHomologyComplSingletonIsoOfOrientation R
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (n + 1))))
    (by rw [OpenPartialHomeomorph.refl_source]; exact Set.mem_univ 0) ω
    (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let e₁ := singularHomologyComplSingletonIsoOfOrientation R
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (ULift.{0} (Fin (n + 1)))))
    (by rw [OpenPartialHomeomorph.refl_source]; exact Set.mem_univ 0) ω' hE'
  apply (ConcreteCategory.bijective_of_isIso e₀.hom).1; rw [e₀.inv_hom_id_apply]
  have hcomm : TopPair.singularHomologyMap L.toContinuousLinearEquiv.complZeroPairIso.inv R
      (n + 1) ≫ e₀.hom = e₁.hom := by
    rw [← cancel_epi (TopPair.singularHomologyMap L.toContinuousLinearEquiv.complZeroPairIso.hom R
      (n + 1)), ← Category.assoc, ← TopPair.singularHomologyMap_comp, Iso.hom_inv_id,
      TopPair.singularHomologyMap_id, Category.id_comp]
    simp only [e₀, e₁, singularHomologyComplSingletonIsoOfOrientation_refl_hom]
    rw [← TopPair.reducedSingularHomologyδ_naturality_assoc]
    have hsnd : TopPair.Hom.snd L.toContinuousLinearEquiv.complZeroPairIso.hom ≫
        TopCat.ofHom (complSingletonHomotopyEquivSphere
          (0 : EuclideanSpace ℝ (ULift.{0} _))).toFun =
        TopCat.ofHom (complSingletonHomotopyEquivSphere
          (0 : EuclideanSpace ℝ (Fin (n + 1)))).toFun ≫
          TopCat.ofHom ⟨L.toLinearIsometry.unitSphereMap,
            L.toLinearIsometry.continuous_unitSphereMap⟩ := by
      refine TopCat.ext fun z ↦ Subtype.ext ?_
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      have hz_sph : ((complSingletonHomotopyEquivSphere
          (0 : EuclideanSpace ℝ (Fin (n + 1)))).toFun ⟨z.1, z.2⟩ :
            EuclideanSpace ℝ (Fin (n + 1))) =
          ‖(z.1 : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (z.1 : EuclideanSpace ℝ (Fin (n + 1))) := by
        erw [coe_complSingletonHomotopyEquivSphere_apply]; simp
      erw [LinearIsometry.coe_unitSphereMap_apply, hz_sph,
        coe_complSingletonHomotopyEquivSphere_apply 0,
        ContinuousLinearEquiv.complZeroPairIso_hom, TopPair.ofSubsetMap_snd_apply]
      simp [map_smul, L.norm_map]
    erw [← Functor.map_comp_assoc, hsnd, Functor.map_comp_assoc,
      reducedSingularHomologySphereIsoOfOrientation_hom_naturality R ω ω' L rfl
        (finrank_euclideanSpace_fin (𝕜 := ℝ))]
  rw [← ConcreteCategory.comp_apply, hcomm]; exact e₁.inv_hom_id_apply 1

private theorem localHomologyMap_chartAt_target {M : Type} [TopologicalSpace M] [T2Space M]
    (d : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M]
    {z : M} (ω : Orientation ℝ (EuclideanSpace ℝ (Fin (d + 1))) (Fin (d + 1)))
    {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : chartAt (EuclideanSpace ℝ (Fin (d + 1))) z z = p) :
    let φ := chartAt (EuclideanSpace ℝ (Fin (d + 1))) z
    let hzU : z ∈ φ.source := mem_chart_source _ z
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨φ.source.domRestrict φ, φ.continuousOn.domRestrict⟩ :
          C(φ.source, EuclideanSpace ℝ (Fin (d + 1))))
        (S := {⟨z, hzU⟩}) (T := {p})
        (fun x hx ↦ Set.mem_singleton_iff.2 (Subtype.ext (φ.injOn x.2 hzU (hx.trans hp.symm))))
        (d + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzU⟩ (d + 1)).symm
          (φ.localOrientationOfOrientedChart hzU ω (finrank_euclideanSpace_fin (𝕜 := ℝ)))).val =
      ((OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
        (by rw [OpenPartialHomeomorph.refl_source]; exact Set.mem_univ p) ω
        (finrank_euclideanSpace_fin (𝕜 := ℝ))).val := by
  subst hp; dsimp only
  set R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let φ := chartAt (EuclideanSpace ℝ (Fin (d + 1))) z
  have hzU : z ∈ φ.source := mem_chart_source _ z
  let w := ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzU⟩ (d + 1)).symm
    (φ.localOrientationOfOrientedChart hzU ω (finrank_euclideanSpace_fin (𝕜 := ℝ)))).val
  let w' : ((TopPair.interPair (X := TopCat.of M) φ.source ({z}ᶜ : Set M)).singularHomology
      (C := ModuleCat.{0} ℤ) R (d + 1) : Type) :=
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of φ.source))
      (B := ({⟨z, hzU⟩}ᶜ : Set (TopCat.of φ.source))) (B' := Subtype.val ⁻¹' ({z}ᶜ : Set M))
      fun y hy (h' : y.1 = z) ↦ hy (Subtype.ext h')) R (d + 1) w
  have hw_exc : TopPair.singularHomologyMap
      (TopPair.excisionMap (X := TopCat.of M) φ.source {z}ᶜ) R (d + 1) w' =
      (φ.localOrientationOfOrientedChart hzU ω (finrank_euclideanSpace_fin (𝕜 := ℝ))).val := by
    refine Eq.trans ?_
      (φ.open_source.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
        ⟨z, hzU⟩ (φ.localOrientationOfOrientedChart hzU ω (finrank_euclideanSpace_fin (𝕜 := ℝ)))
        (fun x hx ↦ Subtype.ext hx))
    dsimp only [w']; rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
    erw [localHomologyMap_def]
    refine congrArg (fun g ↦ TopPair.singularHomologyMap g R (d + 1) w) ?_
    apply TopPair.hom_ext_of_fst; ext x
    erw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopPair.excisionMap_fst_apply,
      TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply]; rfl
  let fφ : C(φ.source, EuclideanSpace ℝ (Fin (d + 1))) :=
    ⟨φ.source.domRestrict φ, φ.continuousOn.domRestrict⟩
  have hmap_chart : localHomologyMap R fφ (S := {⟨z, hzU⟩}) (T := {φ z})
      (fun x hx ↦ Set.mem_singleton_iff.2 (Subtype.ext (φ.injOn x.2 hzU hx))) (d + 1) w =
      (singularHomologyComplSingletonIsoOfChart R φ hzU (d + 1)).hom
        ((φ.localOrientationOfOrientedChart hzU ω (finrank_euclideanSpace_fin (𝕜 := ℝ))).val) := by
    rw [← hw_exc, ← ConcreteCategory.comp_apply,
      singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom
        R φ hzU (d + 1), ← TopPair.singularHomologyMap_comp]
    dsimp only [w']; rw [← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp]
    erw [localHomologyMap_def]
    refine congrArg (fun g ↦ TopPair.singularHomologyMap g R (d + 1) w) ?_
    apply TopPair.hom_ext_of_fst; ext x; rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, TopPair.excisionMap_fst_apply,
      TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply,
      TopPair.ofSubsetMap_fst_apply]; rfl
  change localHomologyMap R fφ (S := {⟨z, hzU⟩}) (T := {φ z}) _ (d + 1) w = _
  rw [hmap_chart, OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
  erw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
  let e₀ := singularHomologyComplSingletonIsoOfOrientation R
    (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin (d + 1))))
    (by rw [OpenPartialHomeomorph.refl_source]; exact Set.mem_univ (φ z))
    ω (finrank_euclideanSpace_fin (𝕜 := ℝ))
  apply (ConcreteCategory.bijective_of_isIso e₀.hom).1
  rw [e₀.inv_hom_id_apply, ← ConcreteCategory.comp_apply,
    ← singularHomologyComplSingletonIsoOfOrientation_hom_eq R φ hzU
      (by rw [OpenPartialHomeomorph.refl_source]; exact Set.mem_univ (φ z))
      ω (finrank_euclideanSpace_fin (𝕜 := ℝ))]
  exact (singularHomologyComplSingletonIsoOfOrientation R φ hzU ω
    (finrank_euclideanSpace_fin (𝕜 := ℝ))).inv_hom_id_apply 1

private theorem localHomologyMap_chartAt_eq_zero {M : Type} [TopologicalSpace M] [T2Space M]
    (d : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) M] [IsManifold (𝓡 (d + 1)) 1 M]
    {z : M} (oM : Manifold.Orientation (𝓡 (d + 1)) M (Fin (d + 1)))
    (hφz0 : chartAt (EuclideanSpace ℝ (Fin (d + 1))) z z = 0) :
    let φ := chartAt (EuclideanSpace ℝ (Fin (d + 1))) z
    let hzU : z ∈ φ.source := mem_chart_source _ z
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
          C(φ.source, EuclideanSpace ℝ (Fin (d + 1))))
        (S := {⟨z, hzU⟩}) (T := {0})
        (fun x hx ↦ Set.mem_singleton_iff.2 (@Subtype.ext M (· ∈ φ.source) x ⟨z, hzU⟩
          (φ.injOn x.2 hzU (sub_eq_zero.mp (show φ x - φ z = 0 from hx))))) (d + 1)
        ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv ⟨z, hzU⟩ (d + 1)).symm
          (oM.toHomologicalOrientation (finrank_euclideanSpace_fin (𝕜 := ℝ)) z)).val =
      ((oM.orientationAt z).localOrientation (finrank_euclideanSpace_fin (𝕜 := ℝ))).val := by
  let φ := chartAt (EuclideanSpace ℝ (Fin (d + 1))) z
  have hzU : z ∈ φ.source := mem_chart_source _ z
  let ω : Orientation ℝ (EuclideanSpace ℝ (Fin (d + 1))) (Fin (d + 1)) :=
    (oM.orientationAt z).map (Fin (d + 1)) (tangentSpaceCastModel (𝓡 (d + 1)) z).toLinearEquiv
  have hω : ω = oM.orientationAt z := by
    dsimp only [ω]
    exact Equiv.congr_fun
      (_root_.Orientation.map_refl (R := ℝ) (M := EuclideanSpace ℝ (Fin (d + 1))) (Fin (d + 1))) _
  have hoMz : oM.toHomologicalOrientation (finrank_euclideanSpace_fin (𝕜 := ℝ)) z =
      φ.localOrientationOfOrientedChart hzU ω (finrank_euclideanSpace_fin (𝕜 := ℝ)) := by
    rw [Manifold.Orientation.toHomologicalOrientation_apply,
      localOrientationOfManifoldOrientation_eq]
    congr 1; exact hω.symm
  rw [hoMz, ← hω, localOrientation_euclideanSpace_fin ω]
  refine Eq.trans ?_ (localHomologyMap_chartAt_target d ω hφz0)
  exact ConcreteCategory.congr_hom (localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ContinuousMap.ext fun x ↦ by change φ x - φ z = φ x; rw [hφz0, sub_zero]) _ (d + 1)) _

private theorem heightGradient_stereographic_coord (d : ℕ)
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = (d + 1) + 1)]
    {z : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1} {c : ℝ}
    (hz : (z : EuclideanSpace ℝ (Fin (d + 2))) = c • EuclideanSpace.single 0 1) (hc : c ^ 2 = 1)
    (y : EuclideanSpace ℝ (Fin (d + 1))) :
    let φ := chartAt (EuclideanSpace ℝ (Fin (d + 1))) z
    let e := trivializationAt (EuclideanSpace ℝ (Fin (d + 1))) (TangentSpace (𝓡 (d + 1))) z
    let s : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1, TangentSpace (𝓡 (d + 1)) q :=
      Manifold.mgradient (𝓡 (d + 1))
        (fun q ↦ ⟪EuclideanSpace.single 0 (1 : ℝ), (q : EuclideanSpace ℝ (Fin (d + 2)))⟫_ℝ)
    (e (TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) (φ.symm y) (s (φ.symm y)))).2 =
      (-c) • y := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
  let e₀ : EuclideanSpace ℝ (Fin (d + 2)) := EuclideanSpace.single 0 1
  let φ := chartAt (EuclideanSpace ℝ (Fin (d + 1))) z
  let e := trivializationAt (EuclideanSpace ℝ (Fin (d + 1))) (TangentSpace (𝓡 (d + 1))) z
  let h : S → ℝ := fun q ↦ ⟪e₀, (q : EuclideanSpace ℝ (Fin (d + 2)))⟫_ℝ
  let s : ∀ q : S, TangentSpace (𝓡 (d + 1)) q := Manifold.mgradient (𝓡 (d + 1)) h
  have hy_src : φ.symm y ∈ φ.source := φ.map_target (by simp [φ, chartAt_sphere])
  have htriv : (e (TotalSpace.mk' (EuclideanSpace ℝ (Fin (d + 1))) (φ.symm y)
      (s (φ.symm y)))).2 = mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) φ (φ.symm y) (s (φ.symm y)) := by
    rw [← e.continuousLinearMapAt_apply_of_mem (R := ℝ)
      (by simpa [e, TangentBundle.trivializationAt_baseSet] using hy_src) (s (φ.symm y)),
      TangentBundle.continuousLinearMapAt_trivializationAt hy_src]; rfl
  dsimp only; rw [htriv]; apply ext_inner_right ℝ; intro b
  apply mul_left_cancel₀ (by positivity : (4 / (‖y‖ ^ 2 + 4)) ^ 2 ≠ 0)
  have hconf := inner_mfderiv_stereographic'_symm (n := d + 1) (-z) y
    (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) φ (φ.symm y) (s (φ.symm y))) b
  have hcomp_id : (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) (stereographic' (d + 1) (-z)).symm y)
      (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) φ (φ.symm y) (s (φ.symm y))) = s (φ.symm y) := by
    have hmd : φ.MDifferentiable (𝓡 (d + 1)) (𝓡 (d + 1)) := mdifferentiable_chart z
    have hs_inv := hmd.symm_comp_deriv (x := φ.symm y) hy_src
    rw [φ.right_inv (by simp [φ, chartAt_sphere])] at hs_inv
    exact DFunLike.congr_fun hs_inv (s (φ.symm y))
  rw [hcomp_id, Manifold.inner_mgradient] at hconf
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (d + 1)
    (ne_zero_of_mem_unit_sphere (-z))).repr
  have hnegz : ((-z : S) : EuclideanSpace ℝ (Fin (d + 2))) = (-c) • e₀ := by
    rw [coe_neg_sphere, hz, neg_smul]
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, show ⟪e₀, e₀⟫_ℝ = 1 by simp [e₀], Real.sqrt_one]
  have north (w : EuclideanSpace ℝ (Fin (d + 1))) :
      ⟪e₀, (U.symm w : EuclideanSpace ℝ (Fin (d + 2)))⟫_ℝ = 0 := by
    have hw := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (U.symm w).2
    have hw' := (congrArg (fun v ↦ ⟪v, (U.symm w : EuclideanSpace ℝ (Fin (d + 2)))⟫_ℝ)
      hnegz).symm.trans hw
    rw [real_inner_smul_left] at hw'
    exact (mul_eq_zero.mp hw').resolve_left fun h0 ↦ by
      rw [neg_eq_zero.mp h0, zero_pow two_ne_zero] at hc; norm_num at hc
  have hval (w : EuclideanSpace ℝ (Fin (d + 1))) :
      h ((stereographic' (d + 1) (-z)).symm w) = c * (8 / (‖w‖ ^ 2 + 4) - 1) := by
    have hcoe := congrFun (coe_comp_stereographic'_symm (-z)) w
    change (((stereographic' (d + 1) (-z)).symm w : S) : EuclideanSpace ℝ (Fin (d + 2))) =
      stereoInvFunAux ((-z : S) : EuclideanSpace ℝ (Fin (d + 2))) (U.symm w) at hcoe
    change ⟪e₀, (((stereographic' (d + 1) (-z)).symm w : S) : EuclideanSpace ℝ (Fin (d + 2)))⟫_ℝ = _
    rw [hcoe, stereoInvFunAux, inner_smul_right, inner_add_right, inner_smul_right, north w,
      mul_zero, zero_add, inner_smul_right, congrArg (fun v ↦ ⟪e₀, v⟫_ℝ) hnegz, inner_smul_right,
      real_inner_self_eq_norm_sq, he₀, one_pow, mul_one, Submodule.norm_coe,
      LinearIsometryEquiv.norm_map]
    have hden : ‖w‖ ^ 2 + 4 ≠ 0 := by positivity
    field_simp; ring
  have hsymm_diff : MDifferentiableAt (𝓡 (d + 1)) (𝓡 (d + 1))
      (stereographic' (d + 1) (-z)).symm y :=
    mdifferentiableAt_atlas_symm (e := stereographic' (d + 1) (-z)) (chart_mem_atlas _ z) (by simp)
  have hh_diff : MDifferentiableAt (𝓡 (d + 1)) 𝓘(ℝ) h ((stereographic' (d + 1) (-z)).symm y) :=
    ((innerSL ℝ e₀).contDiff.contMDiff.comp (contMDiff_coe_sphere (n := d + 1))).mdifferentiableAt
      one_ne_zero
  let b' : TangentSpace (𝓡 (d + 1)) y := b
  have hchain : (mvfderiv (𝓡 (d + 1)) h ((stereographic' (d + 1) (-z)).symm y))
      (mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) (stereographic' (d + 1) (-z)).symm y b') =
      fderiv ℝ (h ∘ (stereographic' (d + 1) (-z)).symm) y b := by
    rw [← mvfderiv_comp_apply y hh_diff hsymm_diff b', mvfderiv_eq_fderiv]; rfl
  have hfderiv : HasFDerivAt (h ∘ (stereographic' (d + 1) (-z)).symm)
      ((c * (-16 / (‖y‖ ^ 2 + 4) ^ 2)) • (innerSL ℝ y)) y := by
    rw [show h ∘ (stereographic' (d + 1) (-z)).symm =
        fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦ c * (8 * (‖w‖ ^ 2 + 4)⁻¹ - 1) from
      funext fun w ↦ by simpa [div_eq_mul_inv] using hval w]
    have hinv := (hasDerivAt_inv (by positivity : ‖y‖ ^ 2 + 4 ≠ 0)).comp_hasFDerivAt y
      ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const 4)
    refine (((hinv.const_mul 8).sub_const 1).const_mul c).congr_fderiv ?_
    ext w; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  change (mvfderiv (𝓡 (d + 1)) h ((stereographic' (d + 1) (-z)).symm y))
    ((mfderiv (𝓡 (d + 1)) (𝓡 (d + 1)) (stereographic' (d + 1) (-z)).symm y) b') = _ at hconf
  rw [← hconf, hchain, hfderiv.fderiv, smul_apply, innerSL_apply_apply,
    inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  have hden : ‖y‖ ^ 2 + 4 ≠ 0 := by positivity
  field_simp; ring

/-- **Tangent Euler number of a positive even-dimensional sphere (outward orientation)**: for every
odd `n : ℕ` (so `n + 1` is positive and even), evaluating the Euler class of the outward-oriented
tangent bundle of `S^{n+1}` on the outward fundamental class equals `2`. -/
theorem evalFundamentalClass_eulerClass_tangent_sphere_of_odd {n : ℕ} (hn : Odd n) :
    let _ : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1) :=
      finrank_euclideanSpace_fin_succ_fact (n + 1)
    let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let oS : Manifold.Orientation (𝓡 (n + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
        (Fin (n + 1)) :=
      (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).toBasis.orientation.sphereOrientation
    let oM := oS.toHomologicalOrientation (finrank_euclideanSpace_fin (𝕜 := ℝ))
    (oM.evalFundamentalClass (finrank_euclideanSpace_fin (𝕜 := ℝ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.id _)
      (oS.toVectorBundleOrientation.eulerClass (finrank_euclideanSpace_fin (𝕜 := ℝ)))).down =
      2 := by
  let _ := finrank_euclideanSpace_fin_succ_fact (n + 1)
  let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1
  let oS : Manifold.Orientation (𝓡 (n + 1)) S (Fin (n + 1)) :=
    (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).toBasis.orientation.sphereOrientation
  let oS_vb := oS.toVectorBundleOrientation
  let oM := oS.toHomologicalOrientation (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let e₀ : EuclideanSpace ℝ (Fin (n + 2)) := EuclideanSpace.single 0 1
  let h : S → ℝ := fun q ↦ ⟪e₀, (q : EuclideanSpace ℝ (Fin (n + 2)))⟫_ℝ
  let s : ∀ q : S, TangentSpace (𝓡 (n + 1)) q := Manifold.mgradient (𝓡 (n + 1)) h
  have hs : Continuous fun q : S ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) q (s q) :=
    (Manifold.contMDiff_mgradient (n := 1)
      ((innerSL ℝ e₀).contDiff.contMDiff.comp (contMDiff_coe_sphere (n := n + 1)))).continuous
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, show ⟪e₀, e₀⟫_ℝ = 1 by simp [e₀], Real.sqrt_one]
  let nPole : S := ⟨e₀, by simp [S, he₀]⟩
  let sPole : S := -nPole
  have hpoles_ne : nPole ≠ sPole := fun hEq ↦ by
    dsimp only [sPole, nPole] at hEq; rw [Subtype.ext_iff, coe_neg_sphere] at hEq
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 2)) ↦ v 0) hEq
    simp [e₀] at h0'; linarith
  have hs_zero_iff (q : S) : s q = 0 ↔ q = nPole ∨ q = sPole := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, TauCeti.norm_mgradient_inner_coe_sphere_sq e₀ q,
      he₀, one_pow, sub_eq_zero, eq_comm, sq_eq_one_iff]
    refine ⟨?_, ?_⟩
    · rintro (hq | hq)
      · left; apply Subtype.ext; apply sub_eq_zero.mp; dsimp [nPole]
        have hq' : ⟪(q : EuclideanSpace ℝ (Fin (n + 2))), e₀⟫_ℝ = 1 := by
          rw [real_inner_comm]; exact hq
        rw [← inner_self_eq_zero (𝕜 := ℝ), inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q,
          he₀, one_pow, hq, hq']; ring
      · right; apply Subtype.ext; apply eq_neg_of_add_eq_zero_left; dsimp [nPole]
        have hq' : ⟪(q : EuclideanSpace ℝ (Fin (n + 2))), e₀⟫_ℝ = -1 := by
          rw [real_inner_comm]; exact hq
        rw [← inner_self_eq_zero (𝕜 := ℝ), inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q,
          he₀, one_pow, hq, hq']; ring
    · rintro (rfl | rfl)
      · left; simp [nPole, e₀]
      · right; change ⟪e₀, ((-nPole : S) : EuclideanSpace ℝ (Fin (n + 2)))⟫_ℝ = -1
        rw [coe_neg_sphere, inner_neg_right, show (nPole : EuclideanSpace ℝ (Fin (n + 2))) = e₀
          from rfl, real_inner_self_eq_norm_sq, he₀, one_pow]
  have hZ : {q : S | s q = 0} = {nPole, sPole} := by ext q; simp [hs_zero_iff]
  have hZfin : {q : S | s q = 0}.Finite := hZ ▸ Set.toFinite _
  have hsum := oS_vb.evalFundamentalClass_eulerClass_eq_sum_sectionIndex
    (finrank_euclideanSpace_fin (𝕜 := ℝ)) oM hs (finrank_euclideanSpace_fin (𝕜 := ℝ)) hZfin
  rw [show hZfin.toFinset = {nPole, sPole} by ext q; simp [hZ], Finset.sum_pair hpoles_ne] at hsum
  have hind_pole (z : S) (c : ℝ) (hc : c ^ 2 = 1)
      (hz_coe : (z : EuclideanSpace ℝ (Fin (n + 2))) = c • e₀) (hz : z = nPole ∨ z = sPole) :
      oS_vb.sectionIndex (finrank_euclideanSpace_fin (𝕜 := ℝ)) oM hs z = 1 := by
    let φ := chartAt (EuclideanSpace ℝ (Fin (n + 1))) z
    let e := trivializationAt (EuclideanSpace ℝ (Fin (n + 1))) (TangentSpace (𝓡 (n + 1))) z
    have hzU : z ∈ φ.source := mem_chart_source _ z
    have hφ_src : φ.source = ({-z}ᶜ : Set S) := stereographic'_source (-z)
    have hUz : ∀ x ∈ φ.source, s x = 0 → x = z := fun x hx h0x ↦ by
      have hxne : x ≠ -z := by simpa [hφ_src] using hx
      rcases (hs_zero_iff x).1 h0x with rfl | rfl <;> rcases hz with rfl | rfl <;>
        first | rfl | exact False.elim (hxne (by simp [sPole]))
    have hUe : φ.source ⊆ e.baseSet := fun x hx ↦ by
      simpa [e, φ, TangentBundle.trivializationAt_baseSet] using hx
    have hUconn : PreconnectedSpace φ.source := by
      have hcU : ConnectedSpace (⟨{-z}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens S) :=
        (stereographicDiffeomorph (n := n + 1) (-z)).toHomeomorph.connectedSpace_iff.mpr
          inferInstance
      rw [hφ_src]; exact hcU.toPreconnectedSpace
    have ho : ∀ x (hx : x ∈ φ.source),
        e.mapOrientation (Fin (n + 1)) (hUe hx) (oS_vb x) = oS.orientationAt z := by
      let fU : φ.source → Orientation ℝ (EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1)) :=
        fun x ↦ e.mapOrientation (Fin (n + 1)) (hUe x.2) (oS_vb x.1)
      have hfU_lc : IsLocallyConstant fU := by
        rw [IsLocallyConstant.iff_eventually_eq]; intro a
        filter_upwards [continuous_subtype_val.continuousAt.eventually
          (oS_vb.eventually_mapOrientation_eq (by simp) e (hUe a.2))] with x hx
        exact hx (hUe x.2)
      have hz_eq : fU ⟨z, hzU⟩ = oS.orientationAt z := by
        dsimp only [fU, oS_vb]
        rw [Trivialization.mapOrientation_apply,
          Manifold.Orientation.toVectorBundleOrientation_apply]
        let c := (tangentSpaceCastModel (𝓡 (n + 1)) z).toLinearEquiv
        have hc : Orientation.map (Fin (n + 1)) c (oS.orientationAt z) = oS.orientationAt z :=
          Equiv.congr_fun
            (Orientation.map_refl (R := ℝ) (M := EuclideanSpace ℝ (Fin (n + 1))) _) _
        have hlin : c.symm.trans (e.linearEquivAt ℝ z (hUe hzU)) =
            LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
          apply LinearEquiv.toLinearMap_injective; apply LinearMap.ext; intro v; dsimp only [c, e]
          erw [LinearEquiv.trans_apply, Trivialization.linearEquivAt_apply,
            ← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (hUe hzU)]
          exact Manifold.continuousLinearMapAt_trivializationAt_self z v
        have htr := Orientation.map_trans c.symm (e.linearEquivAt ℝ z (hUe hzU))
          (Orientation.map (Fin (n + 1)) c (oS.orientationAt z))
        rw [← Orientation.map_trans c c.symm (oS.orientationAt z),
          LinearEquiv.self_trans_symm] at htr
        have hrefl1 :
            Orientation.map (Fin (n + 1)) (LinearEquiv.refl ℝ (TangentSpace (𝓡 (n + 1)) z))
              (oS.orientationAt z) = oS.orientationAt z :=
          Equiv.congr_fun (Orientation.map_refl (R := ℝ) (M := TangentSpace (𝓡 (n + 1)) z) _) _
        rw [hrefl1, hlin] at htr; rw [← htr, hc]
        exact Equiv.congr_fun
          (Orientation.map_refl (R := ℝ) (M := EuclideanSpace ℝ (Fin (n + 1))) (Fin (n + 1))) _
      exact fun x hx ↦ (hfU_lc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨z, hzU⟩).trans hz_eq
    let A : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
      (-c) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1)))
    have hA : HasFDerivAt
        (fun y ↦ (e (TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) (φ.symm y)
          (s (φ.symm y)))).2) A (φ z) := by
      have hfun : (fun y ↦ (e (TotalSpace.mk' (EuclideanSpace ℝ (Fin (n + 1))) (φ.symm y)
          (s (φ.symm y)))).2) = A := by
        ext y i; exact congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v i)
          (heightGradient_stereographic_coord n hz_coe hc y)
      rw [hfun]; exact A.hasFDerivAt
    have hdet : A.det = 1 := by
      change LinearMap.det ((-c) • LinearMap.id) = 1
      rw [LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id, mul_one]
      rcases sq_eq_one_iff.mp hc with rfl | rfl <;> [exact hn.add_one.neg_one_pow; simp]
    have hφz0 : φ z = 0 := by simpa [φ, extChartAt_coe] using extChartAt_sphere_apply_self z
    rw [oS_vb.sectionIndex_eq_sign_det_of_hasFDerivAt (finrank_euclideanSpace_fin (𝕜 := ℝ))
      oM hs e φ φ.open_source hzU hUz ((hs_zero_iff z).2 hz) hUe subset_rfl ho
      (localHomologyMap_chartAt_eq_zero n oS hφz0) hA (by rw [hdet]; exact one_ne_zero), hdet]
    simp
  change ((oM.evalFundamentalClass (finrank_euclideanSpace_fin (𝕜 := ℝ))
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id S)
    (oS_vb.eulerClass (finrank_euclideanSpace_fin (𝕜 := ℝ)))).down) = 2
  rw [hsum, hind_pole nPole 1 (by norm_num) (by simp [nPole, e₀]) (.inl rfl),
    hind_pole sPole (-1) (by norm_num) (by rw [coe_neg_sphere]; simp [nPole, e₀]) (.inr rfl)]
  norm_num

/-- **Tangent Euler number of a positive even-dimensional sphere for arbitrary orientations**: for
any odd `n : ℕ`, any bundle orientation `oT` of `TS^{n+1}`, and any homological orientation `oS` of
`S^{n+1}`, the Euler number `⟨e(TS^{n+1}, oT), [S^{n+1}]_{oS}⟩` equals `2` or `-2`. -/
theorem evalFundamentalClass_eulerClass_tangent_sphere_eq_two_or_neg_two {n : ℕ} (hn : Odd n)
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1)]
    [CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)]
    (oT : VectorBundleOrientation (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡 (n + 1)) : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → Type)
      (Fin (n + 1)))
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)) :
    (oS.evalFundamentalClass (finrank_euclideanSpace_fin (𝕜 := ℝ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.id _) (oT.eulerClass (finrank_euclideanSpace_fin (𝕜 := ℝ)))).down = 2 ∨
    (oS.evalFundamentalClass (finrank_euclideanSpace_fin (𝕜 := ℝ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
      (ContinuousMap.id _) (oT.eulerClass (finrank_euclideanSpace_fin (𝕜 := ℝ)))).down = -2 := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    connectedSpace_sphere (n + 1)
  let oStd : Manifold.Orientation (𝓡 (n + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (Fin (n + 1)) :=
    (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).toBasis.orientation.sphereOrientation
  have h2 := evalFundamentalClass_eulerClass_tangent_sphere_of_odd hn
  rcases VectorBundleOrientation.eq_or_eq_neg
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]) oT oStd.toVectorBundleOrientation with
    rfl | rfl <;>
  rcases HomologicalOrientation.eq_or_eq_neg (finrank_euclideanSpace_fin (𝕜 := ℝ))
      (oStd.toHomologicalOrientation (finrank_euclideanSpace_fin (𝕜 := ℝ))) oS with
    rfl | rfl
  · left; exact h2
  · right; simp only [HomologicalOrientation.evalFundamentalClass_neg, LinearMap.neg_apply,
      ULift.neg_down]; linarith
  · right; simp only [VectorBundleOrientation.eulerClass_neg, map_neg, ULift.neg_down]; linarith
  · left; simp only [HomologicalOrientation.evalFundamentalClass_neg, LinearMap.neg_apply,
      VectorBundleOrientation.eulerClass_neg, map_neg, neg_neg]; exact h2

/-- Every oriented tangent bundle of a positive even-dimensional sphere `S^{n+1}` (`Odd n`) has
nonzero Euler class. -/
theorem eulerClass_tangent_sphere_ne_zero {n : ℕ} (hn : Odd n)
    [Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1)]
    (oT : VectorBundleOrientation (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡 (n + 1)) : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → Type)
      (Fin (n + 1))) :
    oT.eulerClass (finrank_euclideanSpace_fin (𝕜 := ℝ)) ≠ 0 := by
  let _ : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let oStd : Manifold.Orientation (𝓡 (n + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (Fin (n + 1)) :=
    (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).toBasis.orientation.sphereOrientation
  intro h0
  have h2 := evalFundamentalClass_eulerClass_tangent_sphere_eq_two_or_neg_two hn oT
    (oStd.toHomologicalOrientation (finrank_euclideanSpace_fin (𝕜 := ℝ)))
  rw [h0, map_zero, ULift.zero_down] at h2; omega

end EvenSphereTangent

section SphereComplementWitness

/-- Model fiber dimension for the orthogonal complement of a rank-`1` subbundle in `ℝ^{k+2}`. -/
theorem finrank_sphereComplementModel (k : ℕ) :
    finrank ℝ (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (k + 2))) -
      finrank ℝ (EuclideanSpace ℝ (Fin 1))) → ℝ) = k + 1 := by simp

/-- The radial rank-`1` bundle inclusion on `S^{n+1}` sending `v ∈ ℝ¹` over `x` to `v₀ • x` in
`ℝ^{n+2}`. Its orthogonal complement fiber is `(ℝ ∙ x)ᗮ ≅ T_x S^{n+1}`. -/
def sphereRadialInclusion (n : ℕ) (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    Bundle.Trivial (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (EuclideanSpace ℝ (Fin 1)) x →L[ℝ] EuclideanSpace ℝ (Fin (n + 2)) :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight
    (x : EuclideanSpace ℝ (Fin (n + 2)))

@[simp, grind =]
theorem sphereRadialInclusion_apply (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) (v : EuclideanSpace ℝ (Fin 1)) :
    sphereRadialInclusion n x v = v 0 • (x : EuclideanSpace ℝ (Fin (n + 2))) := rfl

/-- `TauCeti.sphereRadialInclusion` varies continuously over the total space. -/
theorem continuous_sphereRadialInclusion (n : ℕ) :
    Continuous (fun p : TotalSpace (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
          (EuclideanSpace ℝ (Fin 1))) ↦ sphereRadialInclusion n p.proj p.2) :=
  ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    (continuous_snd.comp (Bundle.Trivial.homeomorphProd _ _).continuous)).smul
      (continuous_subtype_val.comp (FiberBundle.continuous_proj _ _))

/-- `TauCeti.sphereRadialInclusion` is injective on every fiber. -/
theorem injective_sphereRadialInclusion (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    Function.Injective (sphereRadialInclusion n x) := fun u v huv ↦ by
  have h0 : u 0 = v 0 := smul_left_injective ℝ (ne_zero_of_mem_unit_sphere x) huv
  ext i; fin_cases i; exact h0

/-- The orthogonal complement projection of `TauCeti.sphereRadialInclusion` has range `(ℝ ∙ x)ᗮ`. -/
theorem range_bundleComplementProjection_sphereRadialInclusion (n : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :
    (bundleComplementProjection (F := EuclideanSpace ℝ (Fin 1))
      (sphereRadialInclusion n) x).range = (ℝ ∙ (x : EuclideanSpace ℝ (Fin (n + 2))))ᗮ := by
  rw [range_bundleComplementProjection]; congr 1; ext y
  refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl), fun hy ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy; exact ⟨EuclideanSpace.single 0 c, by simp⟩

/-- **Euler number of the radial orthogonal complement on `S^{n+1}` (`Odd n`)**: for every
orientation `oT` of `x ↦ (ℝ ∙ x)ᗮ` over `S^{n+1}` and homological orientation `oS` of `S^{n+1}`,
`⟨e((ℝ ∙ x)ᗮ, oT), [S^{n+1}]_{oS}⟩` equals `2` or `-2`. -/
theorem evalFundamentalClass_eulerClass_sphereRadialComplement_eq_two_or_neg_two {n : ℕ}
    (hn : Odd n) [Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) = (n + 1) + 1)]
    [CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)]
    (oS : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)
      (EuclideanSpace ℝ (Fin (n + 1))) (n + 1)) :
    let _ := bundleComplementFiberBundle (F := EuclideanSpace ℝ (Fin 1))
      (sphereRadialInclusion n) (continuous_sphereRadialInclusion n)
      (injective_sphereRadialInclusion n)
    let _ := bundleComplementVectorBundle (F := EuclideanSpace ℝ (Fin 1))
      (sphereRadialInclusion n) (continuous_sphereRadialInclusion n)
      (injective_sphereRadialInclusion n)
    ∀ oT : VectorBundleOrientation
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) -
        finrank ℝ (EuclideanSpace ℝ (Fin 1))) → ℝ)
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        (bundleComplementProjection (F := EuclideanSpace ℝ (Fin 1))
          (sphereRadialInclusion n) x).range) (Fin (n + 1)),
      (oS.evalFundamentalClass (finrank_euclideanSpace_fin (𝕜 := ℝ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id _) (oT.eulerClass (finrank_sphereComplementModel n))).down = 2 ∨
      (oS.evalFundamentalClass (finrank_euclideanSpace_fin (𝕜 := ℝ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id _) (oT.eulerClass (finrank_sphereComplementModel n))).down = -2 := by
  intro _ _ oT
  let S := sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1
  have : ConnectedSpace S := connectedSpace_sphere (n + 1)
  let oStd : Manifold.Orientation (𝓡 (n + 1)) S (Fin (n + 1)) :=
    (EuclideanSpace.basisFun (Fin (n + 2)) ℝ).toBasis.orientation.sphereOrientation
  let G := Fin (finrank ℝ (EuclideanSpace ℝ (Fin (n + 2))) -
    finrank ℝ (EuclideanSpace ℝ (Fin 1))) → ℝ
  let E₂ : S → Type := fun x ↦
    (bundleComplementProjection (F := EuclideanSpace ℝ (Fin 1)) (sphereRadialInclusion n) x).range
  let ψ : ∀ x : S, TangentSpace (𝓡 (n + 1)) x ≃L[ℝ] E₂ x := fun x ↦
    (sphereTangentEquiv x).toContinuousLinearEquiv.trans
      (LinearEquiv.ofEq _ _
        (range_bundleComplementProjection_sphereRadialInclusion n x).symm).toContinuousLinearEquiv
  have hψ : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡 (n + 1))) ↦ TotalSpace.mk' G (E := E₂) p.proj (ψ p.proj p.2) := by
    refine (isEmbedding_totalSpace_range G (bundleComplementProjection
      (F := EuclideanSpace ℝ (Fin 1)) (sphereRadialInclusion n))).continuous_iff.2 ?_
    refine (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin (n + 1)))
      (TangentSpace (𝓡 (n + 1)))).prodMk ?_
    let E := EuclideanSpace ℝ (Fin (n + 2))
    let t := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (0 : E)
    have ht_src (q : E) : q ∈ t.baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, chartAt_self_eq]; exact Set.mem_univ q
    have htan : Continuous (tangentMap (𝓡 (n + 1)) 𝓘(ℝ, E) ((↑) : S → E)) :=
      ((contMDiff_coe_sphere (E := E) (n := n + 1) (m := 1)).contMDiff_tangentMap
        (m := 0) (by simp)).continuous
    have hcomp : Continuous fun p : TangentBundle (𝓡 (n + 1)) S ↦
        (t (tangentMap (𝓡 (n + 1)) 𝓘(ℝ, E) ((↑) : S → E) p)).2 :=
      continuous_snd.comp (t.continuousOn.comp_continuous htan fun p ↦ t.mem_source.2 (ht_src _))
    refine hcomp.congr fun (p : TangentBundle (𝓡 (n + 1)) S) ↦ ?_
    change (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (0 : E)
      (⟨(p.proj : E), mfderiv (𝓡 (n + 1)) 𝓘(ℝ, E) ((↑) : S → E) p.proj p.2⟩ :
        TangentBundle 𝓘(ℝ, E) E)).2 = _
    rw [trivializationAt_model_space_apply]; exact (coe_sphereTangentEquiv_apply p.proj p.2).symm
  let o₂ := mapOrientationOfFiberwiseEquiv oStd.toVectorBundleOrientation
    (finrank_euclideanSpace_fin (𝕜 := ℝ)) (finrank_sphereComplementModel n) hψ
  have heuler := eulerClass_mapOrientationOfFiberwiseEquiv oStd.toVectorBundleOrientation
    (finrank_euclideanSpace_fin (𝕜 := ℝ)) (finrank_sphereComplementModel n) hψ
  have h2 := evalFundamentalClass_eulerClass_tangent_sphere_eq_two_or_neg_two hn
    oStd.toVectorBundleOrientation oS
  rcases VectorBundleOrientation.eq_or_eq_neg
      (by rw [Fintype.card_fin, finrank_sphereComplementModel]) oT o₂ with rfl | rfl
  · rwa [heuler]
  · simp only [VectorBundleOrientation.eulerClass_neg, map_neg, ULift.neg_down]
    rw [heuler]; rcases h2 with h2 | h2 <;> [right; left] <;> linarith

/-- The constant first-coordinate rank-`1` bundle inclusion on `S²` sending `v ∈ ℝ¹` over `x`
to `v₀ • e₀` in `ℝ³`. Its orthogonal complement fiber is `(ℝ ∙ e₀)ᗮ`. -/
def sphereFirstCoordInclusion (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Bundle.Trivial (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (EuclideanSpace ℝ (Fin 1)) x →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight
    (EuclideanSpace.single 0 (1 : ℝ))

/-- Definitional expansion of `TauCeti.sphereFirstCoordInclusion`. -/
theorem sphereFirstCoordInclusion_def (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereFirstCoordInclusion x =
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.single 0 (1 : ℝ)) := rfl

/-- Evaluation formula for `TauCeti.sphereFirstCoordInclusion`. -/
@[simp, grind =]
theorem sphereFirstCoordInclusion_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 1)) :
    sphereFirstCoordInclusion x v = v 0 • EuclideanSpace.single 0 (1 : ℝ) := rfl

/-- `TauCeti.sphereFirstCoordInclusion` varies continuously over the total space. -/
theorem continuous_sphereFirstCoordInclusion :
    Continuous (fun p : TotalSpace (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (EuclideanSpace ℝ (Fin 1))) ↦
      sphereFirstCoordInclusion p.proj p.2) :=
  ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    (continuous_snd.comp (Bundle.Trivial.homeomorphProd _ _).continuous)).smul continuous_const

/-- `TauCeti.sphereFirstCoordInclusion` is injective on every fiber. -/
theorem injective_sphereFirstCoordInclusion (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Function.Injective (sphereFirstCoordInclusion x) := fun u v huv ↦ by
  have he₀ : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h0; simp at this
  have h0 : u 0 = v 0 := smul_left_injective ℝ he₀ huv; ext i; fin_cases i; exact h0

/-- **Non-invariance of orthogonal-complement bundles (`rem:perp_depends_on_frame`)**: over `S²`,
the two continuous rank-`1` bundle embeddings `sphereFirstCoordInclusion` (with complement
`(ℝ ∙ e₀)ᗮ`) and `sphereRadialInclusion 1` (with complement `(ℝ ∙ x)ᗮ`) into `S² × ℝ³` produce
rank-`2` complement bundles whose Euler classes differ: every orientation of `(ℝ ∙ e₀)ᗮ` has
vanishing Euler class, whereas every orientation of `(ℝ ∙ x)ᗮ` has nonzero Euler class. -/
theorem exists_two_rankOne_complement_different_eulerClass :
    let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let G := Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)) -
      finrank ℝ (EuclideanSpace ℝ (Fin 1))) → ℝ
    let _ := bundleComplementFiberBundle (F := EuclideanSpace ℝ (Fin 1)) sphereFirstCoordInclusion
      continuous_sphereFirstCoordInclusion injective_sphereFirstCoordInclusion
    let _ := bundleComplementVectorBundle (F := EuclideanSpace ℝ (Fin 1)) sphereFirstCoordInclusion
      continuous_sphereFirstCoordInclusion injective_sphereFirstCoordInclusion
    let _ := bundleComplementFiberBundle (F := EuclideanSpace ℝ (Fin 1)) (sphereRadialInclusion 1)
      (continuous_sphereRadialInclusion 1) (injective_sphereRadialInclusion 1)
    let _ := bundleComplementVectorBundle (F := EuclideanSpace ℝ (Fin 1)) (sphereRadialInclusion 1)
      (continuous_sphereRadialInclusion 1) (injective_sphereRadialInclusion 1)
    (∀ o₁ : VectorBundleOrientation G
        (fun x : S2 ↦ (bundleComplementProjection (F := EuclideanSpace ℝ (Fin 1))
          sphereFirstCoordInclusion x).range) (Fin 2),
      o₁.eulerClass (finrank_sphereComplementModel 1) = 0) ∧
    (∀ o₂ : VectorBundleOrientation G
        (fun x : S2 ↦ (bundleComplementProjection (F := EuclideanSpace ℝ (Fin 1))
          (sphereRadialInclusion 1) x).range) (Fin 2),
      o₂.eulerClass (finrank_sphereComplementModel 1) ≠ 0) := by
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let G := Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)) -
    finrank ℝ (EuclideanSpace ℝ (Fin 1))) → ℝ
  let _ := bundleComplementFiberBundle (F := EuclideanSpace ℝ (Fin 1)) sphereFirstCoordInclusion
    continuous_sphereFirstCoordInclusion injective_sphereFirstCoordInclusion
  let _ := bundleComplementVectorBundle (F := EuclideanSpace ℝ (Fin 1)) sphereFirstCoordInclusion
    continuous_sphereFirstCoordInclusion injective_sphereFirstCoordInclusion
  let _ := bundleComplementFiberBundle (F := EuclideanSpace ℝ (Fin 1)) (sphereRadialInclusion 1)
    (continuous_sphereRadialInclusion 1) (injective_sphereRadialInclusion 1)
  let _ := bundleComplementVectorBundle (F := EuclideanSpace ℝ (Fin 1)) (sphereRadialInclusion 1)
    (continuous_sphereRadialInclusion 1) (injective_sphereRadialInclusion 1)
  refine ⟨fun o₁ ↦ ?_, fun o₂ h0 ↦ ?_⟩
  · let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    have he₁_mem (x : S2) : e₁ ∈ (bundleComplementProjection (F := EuclideanSpace ℝ (Fin 1))
        sphereFirstCoordInclusion x).range := by
      rw [range_bundleComplementProjection, Submodule.mem_orthogonal]
      rintro _ ⟨v, rfl⟩; simp [e₁, EuclideanSpace.inner_single_right]
    let sec : ∀ x : S2, (bundleComplementProjection (F := EuclideanSpace ℝ (Fin 1))
        sphereFirstCoordInclusion x).range := fun x ↦ ⟨e₁, he₁_mem x⟩
    have hsec_cont : Continuous fun x : S2 ↦ TotalSpace.mk' G
        (E := fun y ↦ (bundleComplementProjection (F := EuclideanSpace ℝ (Fin 1))
          sphereFirstCoordInclusion y).range) x (sec x) :=
      (isEmbedding_totalSpace_range G (bundleComplementProjection
        (F := EuclideanSpace ℝ (Fin 1)) sphereFirstCoordInclusion)).continuous_iff.2
        (continuous_id.prodMk continuous_const)
    have hsec_ne (x : S2) : sec x ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) (congrArg Subtype.val h0)
      simp [sec, e₁] at h1
    exact o₁.eulerClass_eq_zero_of_forall_ne_zero
      (finrank_sphereComplementModel 1) hsec_cont hsec_ne
  · let _ := finrank_euclideanSpace_fin_succ_fact 2
    let _ : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    let oStd : Manifold.Orientation (𝓡 2) S2 (Fin 2) :=
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.sphereOrientation
    have h2 := evalFundamentalClass_eulerClass_sphereRadialComplement_eq_two_or_neg_two
      (n := 1) odd_one (oStd.toHomologicalOrientation (finrank_euclideanSpace_fin (𝕜 := ℝ))) o₂
    rw [h0, map_zero, ULift.zero_down] at h2; omega

end SphereComplementWitness

end TauCeti

end
