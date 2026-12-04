module

public import PaperLib.Geometry.Integral.GeodesicXRayTransform.EuclideanDomain
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

import Mathlib.Topology.Covering.FundamentalGroupCircle
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Euclidean.Circle
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Conjugate.ConstantCurvature
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

/-!
# Second-Derivative Maximum Principle, Boundary Grazing, and Curvature/Topological Obstructions

Intrinsic differential-geometric and topological obstructions for geodesic X-ray transforms on
smooth finite-dimensional Riemannian manifolds:
1. Second-derivative maximum principle along geodesics (`IsLocalMaxOn` and ambient `IsLocalMax`),
   pointwise gradient vanishing and covariant Hessian nonpositivity at local maxima on boundaryless
   Riemannian manifolds, and the impossibility of global strictly convex foliations (or $C^2$
   functions with everywhere positive definite Hessian) on nonempty compact boundaryless manifolds
   of dimension $\ge 1$.
2. Absence of interior tangential boundary grazing on smooth Riemannian domains with strictly
   convex boundary: any unit-speed geodesic segment contained in `D.closureSet` lies strictly inside
   `D.interiorSet` at every interior parameter `t₀ ∈ Ioo a b`.
3. Curvature, trapping, and foliation obstructions on round unit $2$-sphere super-hemisphere caps
   `TauCeti.Manifold.sphereCapSet`: every cap `sphereCapSet ε` (`0 ≤ ε`) traps the equatorial
   great circle `TauCeti.Manifold.sphere2Equator`, has antipodal conjugate parameters `0 < π` along
   `sphere2Equator` on `Icc 0 π`, and `S²` admits no global smooth strictly convex foliation.
4. Boundary-concavity and topological obstructions on the planar punctured annulus
   `TauCeti.Manifold.planarAnnulusDomain` in `EuclideanSpace ℝ (Fin 2)`: the quartic defining
   function `TauCeti.Manifold.planarAnnulusDefiningFun` has strictly negative tangential covariant
   Hessian `-6` at the inner boundary point `e₁ = (1, 0)` in direction `e₂ = (0, 1)`, the compact
   closed annulus is not simply connected, and `planarAnnulusDomain` is not a simple Riemannian
   domain (in contrast to the simple unit disk `euclideanBallDomain 0 1`).

## Main declarations

* `TauCeti.Manifold.inner_mgradient_eq_zero_and_hessian_nonpos_along_geodesic_of_isLocalMaxOn`,
  `TauCeti.Manifold.inner_mgradient_eq_zero_and_hessian_nonpos_along_geodesic_of_isLocalMax`,
  `TauCeti.Manifold.inner_mgradient_eq_zero_and_hessian_nonpos_of_isLocalMax`
* `TauCeti.Manifold.not_exists_hessian_pos_of_compactSpace`,
  `TauCeti.Manifold.not_isStrictConvexFoliationOn_univ_of_compactSpace`
* `TauCeti.Manifold.IsStrictConvexBoundaryDomain.geodesic_notMem_boundarySet_of_mem_Ioo`,
  `TauCeti.Manifold.IsStrictConvexBoundaryDomain.geodesic_mem_interiorSet_of_mem_Ioo`
* `TauCeti.Manifold.sphereCapSet`, `TauCeti.Manifold.sphere2Equator`,
  `TauCeti.Manifold.not_isNonTrappingSet_sphereCapSet`,
  `TauCeti.Manifold.isConjugateOn_equator_zero_pi`,
  `TauCeti.Manifold.not_isConjugateFreeOn_sphereCapSet`,
  `TauCeti.Manifold.not_exists_isStrictConvexFoliationOn_sphere2`,
  `TauCeti.Manifold.sphere2_cap_obstructions`
* `TauCeti.Manifold.planarAnnulusDefiningFun`, `TauCeti.Manifold.planarAnnulusDomain`,
  `TauCeti.Manifold.planarAnnulusDomain_interiorSet_eq_lt_zero`,
  `TauCeti.Manifold.planarAnnulusDomain_closureSet_eq`,
  `TauCeti.Manifold.isCompact_planarAnnulusDomain_closureSet`,
  `TauCeti.Manifold.planarAnnulusDomain_boundarySet_eq`,
  `TauCeti.Manifold.mvfderiv_and_hessian_planarAnnulusDefiningFun_east`,
  `TauCeti.Manifold.not_isStrictConvexBoundaryDomain_planarAnnulusDomain`,
  `TauCeti.Manifold.not_simplyConnectedSpace_planarAnnulusClosure`,
  `TauCeti.Manifold.not_isSimpleRiemannianDomain_planarAnnulusDomain`,
  `TauCeti.Manifold.planarAnnulus_obstructions`
-/

@[expose] public noncomputable section

open Bundle CovariantDerivative Filter Metric PaperLib.Geometry.Integral.GeodesicXRayTransform Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti.Manifold

/-! ### Second-Derivative Maximum Principle, Compact Foliation Obstruction, and Boundary Grazing -/

section MaximumPrincipleAndGrazing

section GeodesicLocalMax
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Second-derivative test along an open-interval geodesic (`IsLocalMaxOn` form).** If `ψ` is
$C^2$ along a geodesic `γ` on `Ioo a b` and `ψ ∘ γ` attains a local maximum on `Ioo a b` at
`t₀ ∈ Ioo a b`, then `⟪mgradient I ψ (γ t₀), curveVelocityWithin I γ (Ioo a b) t₀⟫_ℝ = 0` and
`hessian I ψ (γ t₀) v v ≤ 0` for `v = curveVelocityWithin I γ (Ioo a b) t₀`. -/
theorem inner_mgradient_eq_zero_and_hessian_nonpos_along_geodesic_of_isLocalMaxOn
    {ψ : M → ℝ} {γ : ℝ → M} {a b t₀ : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b)
    (hψ : ∀ r ∈ Ioo a b, ContMDiffAt I 𝓘(ℝ, ℝ) 2 ψ (γ r))
    (hmax : IsLocalMaxOn (ψ ∘ γ) (Ioo a b) t₀) :
    ⟪mgradient I ψ (γ t₀), curveVelocityWithin I γ (Ioo a b) t₀⟫_ℝ = 0 ∧
      hessian I ψ (γ t₀) (curveVelocityWithin I γ (Ioo a b) t₀)
        (curveVelocityWithin I γ (Ioo a b) t₀) ≤ 0 := by
  have hmem : Ioo a b ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have hloc : IsLocalMax (ψ ∘ γ) t₀ := hmax.isLocalMax hmem
  have hγ_cont : ContinuousAt γ t₀ :=
    (hγ.contMDiffOn.continuousOn.continuousWithinAt ht₀).continuousAt hmem
  have hcomp_cont : ContinuousAt (ψ ∘ γ) t₀ :=
    (hψ t₀ ht₀).continuousAt.comp hγ_cont
  have hderiv_eq : deriv (ψ ∘ γ) =ᶠ[𝓝 t₀] derivWithin (ψ ∘ γ) (Ioo a b) := by
    filter_upwards [hmem] with r hr
    exact (derivWithin_of_isOpen isOpen_Ioo hr).symm
  have hd1 : ⟪mgradient I ψ (γ t₀), curveVelocityWithin I γ (Ioo a b) t₀⟫_ℝ = 0 := by
    rw [← derivWithin_comp_geodesic hγ ((hψ t₀ ht₀).mdifferentiableAt two_ne_zero) ht₀,
      derivWithin_of_isOpen isOpen_Ioo ht₀]
    exact hloc.deriv_eq_zero
  have hd2_at : HasDerivAt (derivWithin (ψ ∘ γ) (Ioo a b))
      (hessian I ψ (γ t₀) (curveVelocityWithin I γ (Ioo a b) t₀)
        (curveVelocityWithin I γ (Ioo a b) t₀)) t₀ :=
    (hasDerivWithinAt_derivWithin_comp_geodesic hγ hψ ht₀).hasDerivAt hmem
  have hd2 : hessian I ψ (γ t₀) (curveVelocityWithin I γ (Ioo a b) t₀)
      (curveVelocityWithin I γ (Ioo a b) t₀) ≤ 0 := by
    rw [← hd2_at.deriv, ← hderiv_eq.deriv_eq]
    exact TauCeti.deriv_deriv_nonpos_of_isLocalMax hcomp_cont hloc
  exact ⟨hd1, hd2⟩

/-- **Second-derivative test along an open-interval geodesic (`IsLocalMax` form).** If `ψ` is $C^2$
along a geodesic `γ` on `Ioo a b` and has a local maximum on `M` at `γ t₀` (`t₀ ∈ Ioo a b`), then
its Riemannian gradient is orthogonal to `γ'(t₀)` and its covariant Hessian along `γ'(t₀)` is
nonpositive. -/
theorem inner_mgradient_eq_zero_and_hessian_nonpos_along_geodesic_of_isLocalMax
    {ψ : M → ℝ} {γ : ℝ → M} {a b t₀ : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b)
    (hψ : ∀ r ∈ Ioo a b, ContMDiffAt I 𝓘(ℝ, ℝ) 2 ψ (γ r))
    (hmax : IsLocalMax ψ (γ t₀)) :
    ⟪mgradient I ψ (γ t₀), curveVelocityWithin I γ (Ioo a b) t₀⟫_ℝ = 0 ∧
      hessian I ψ (γ t₀) (curveVelocityWithin I γ (Ioo a b) t₀)
        (curveVelocityWithin I γ (Ioo a b) t₀) ≤ 0 := by
  have hmem : Ioo a b ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
  have hγ_cont : ContinuousAt γ t₀ :=
    (hγ.contMDiffOn.continuousOn.continuousWithinAt ht₀).continuousAt hmem
  exact inner_mgradient_eq_zero_and_hessian_nonpos_along_geodesic_of_isLocalMaxOn I hγ ht₀ hψ
    ((hmax.comp_continuous hγ_cont).isLocalMaxOn (Ioo a b))

end GeodesicLocalMax

section BoundarylessLocalMax
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Pointwise gradient vanishing and Hessian nonpositivity at a local maximum.** On a
boundaryless Riemannian manifold, if `ψ` is $C^2$ at a local maximum `x₀`, then
`⟪mgradient I ψ x₀, v⟫_ℝ = 0` and `hessian I ψ x₀ v v ≤ 0` for every tangent vector
`v : TangentSpace I x₀`. -/
theorem inner_mgradient_eq_zero_and_hessian_nonpos_of_isLocalMax
    {ψ : M → ℝ} {x₀ : M} (hψ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 ψ x₀) (hmax : IsLocalMax ψ x₀)
    (v : TangentSpace I x₀) :
    ⟪mgradient I ψ x₀, v⟫_ℝ = 0 ∧ hessian I ψ x₀ v v ≤ 0 := by
  have hcrit : mvfderiv I ψ x₀ = 0 :=
    TauCeti.mem_criticalPoints.mp (hmax.mem_criticalPoints (I := I))
  refine ⟨?_, hessian_self_nonpos_of_isLocalMax hψ hmax v⟩
  rw [inner_mgradient, hcrit, zero_apply]

/-- **No $C^2$ function with everywhere strictly positive definite Hessian on a nonempty compact
boundaryless Riemannian manifold of dimension $\ge 1$.** -/
theorem not_exists_hessian_pos_of_compactSpace [CompactSpace M] [Nonempty M]
    (hdim : 1 ≤ Module.finrank ℝ E) :
    ¬ ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 2 ψ ∧
      ∀ x : M, ∀ v : TangentSpace I x, v ≠ 0 → 0 < hessian I ψ x v v := by
  rintro ⟨ψ, hψ, hpos⟩
  obtain ⟨y₀⟩ := ‹Nonempty M›
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨y₀, mem_univ y₀⟩ hψ.continuous.continuousOn
  have hmax : IsLocalMax ψ x₀ := hx₀.isLocalMax univ_mem
  have hdim_x₀ : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
    rw [TauCeti.finrank_tangentSpace (I := I) x₀]
    exact hdim
  have : Nontrivial (TangentSpace I x₀) := Module.nontrivial_of_finrank_pos hdim_x₀
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x₀)
  have hle := (inner_mgradient_eq_zero_and_hessian_nonpos_of_isLocalMax I hψ.contMDiffAt hmax v).2
  linarith [hpos x₀ v hv]

end BoundarylessLocalMax

section BoundarylessFoliationAndGrazing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- **No global strictly convex foliation on a nonempty compact boundaryless Riemannian manifold of
dimension $\ge 1$.** -/
theorem not_isStrictConvexFoliationOn_univ_of_compactSpace [I.Boundaryless]
    [CompactSpace M] [Nonempty M] (hdim : 1 ≤ Module.finrank ℝ E) (ψ : M → ℝ) :
    ¬ IsStrictConvexFoliationOn I univ ψ := by
  intro hψ
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  exact not_exists_hessian_pos_of_compactSpace (M := M) I hdim
    ⟨ψ, hψ.contMDiff.of_le (by simp), fun x v hv ↦ hψ.hessian_pos (mem_univ x) hv⟩

section Grazing
variable {I} {D : RiemannianBoundaryDomain M}

/-- **Absence of interior tangential boundary grazing (`∉ D.boundarySet` form).** On a smooth
Riemannian domain `D` with strictly convex boundary, if `γ` is a unit-speed geodesic on `Icc a b`
with `γ(Icc a b) ⊆ D.closureSet`, then `γ t₀ ∉ D.boundarySet` for every interior parameter
`t₀ ∈ Ioo a b` (which in particular ensures `a < b`). -/
theorem IsStrictConvexBoundaryDomain.geodesic_notMem_boundarySet_of_mem_Ioo
    (hD : IsStrictConvexBoundaryDomain I D) {γ : ℝ → M} {a b t₀ : ℝ}
    (hγ : IsUnitSpeedGeodesicOn I γ (Icc a b)) (hmem : ∀ t ∈ Icc a b, γ t ∈ D.closureSet)
    (ht₀ : t₀ ∈ Ioo a b) :
    γ t₀ ∉ D.boundarySet := by
  intro hbd
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hγ_oo : IsUnitSpeedGeodesicOn I γ (Ioo a b) :=
    hγ.mono (uniqueDiffOn_Ioo a b) Ioo_subset_Icc_self
  have hρ0 : D.definingFun (γ t₀) = 0 := by
    have hbd' := hbd
    rwa [hD.boundarySet_eq_zero, mem_ofPred_eq] at hbd'
  have hle : ∀ t ∈ Ioo a b, D.definingFun (γ t) ≤ 0 := by
    intro t ht
    have hcl := hmem t (Ioo_subset_Icc_self ht)
    rwa [hD.closureSet_eq_le_zero, mem_ofPred_eq] at hcl
  have hmax : IsLocalMaxOn (D.definingFun ∘ γ) (Ioo a b) t₀ := by
    rw [IsLocalMaxOn, IsMaxFilter]
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Function.comp_apply, hρ0]
    exact hle t ht
  have hρ_smooth : ∀ r ∈ Ioo a b, ContMDiffAt I 𝓘(ℝ, ℝ) 2 D.definingFun (γ r) :=
    fun r _ ↦ (hD.contMDiff_definingFun.of_le (by simp)).contMDiffAt
  obtain ⟨hd1, hd2⟩ :=
    inner_mgradient_eq_zero_and_hessian_nonpos_along_geodesic_of_isLocalMaxOn I
      hγ_oo.isGeodesicCurveOn ht₀ hρ_smooth hmax
  have htan : mvfderiv I D.definingFun (γ t₀) (curveVelocityWithin I γ (Ioo a b) t₀) = 0 := by
    rwa [← inner_mgradient]
  have hpos := hD.hessian_definingFun_pos hbd (hγ_oo.curveVelocityWithin_ne_zero ht₀) htan
  linarith

/-- **Absence of interior tangential boundary grazing (`∈ D.interiorSet` form).** On a smooth
Riemannian domain `D` with strictly convex boundary, every unit-speed geodesic segment contained in
`D.closureSet` lies strictly inside `D.interiorSet` at all interior parameters `t₀ ∈ Ioo a b`. -/
theorem IsStrictConvexBoundaryDomain.geodesic_mem_interiorSet_of_mem_Ioo
    (hD : IsStrictConvexBoundaryDomain I D) {γ : ℝ → M} {a b t₀ : ℝ}
    (hγ : IsUnitSpeedGeodesicOn I γ (Icc a b)) (hmem : ∀ t ∈ Icc a b, γ t ∈ D.closureSet)
    (ht₀ : t₀ ∈ Ioo a b) :
    γ t₀ ∈ D.interiorSet := by
  have hnot_bd :=
    IsStrictConvexBoundaryDomain.geodesic_notMem_boundarySet_of_mem_Ioo hD hγ hmem ht₀
  have hcl := hmem t₀ (Ioo_subset_Icc_self ht₀)
  rw [hD.closureSet_eq_le_zero, mem_ofPred_eq] at hcl
  rw [hD.boundarySet_eq_zero, mem_ofPred_eq] at hnot_bd
  rw [hD.interiorSet_eq_lt_zero, mem_ofPred_eq]
  exact lt_of_le_of_ne hcl hnot_bd

end Grazing
end BoundarylessFoliationAndGrazing
end MaximumPrincipleAndGrazing

/-! ### Round Unit `2`-Sphere Caps: Trapping, Conjugate Points, and No Global Foliation -/

section Sphere2Obstructions

/-- The three-dimensional Euclidean model space has `finrank ℝ = 2 + 1`. -/
local instance instFactFinrankEuclidean3 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  Fact.mk (by simp)

/-- Smooth manifold structure on the round unit $2$-sphere $S^2 \subset \mathbb{R}^3$. -/
local instance instIsManifoldSphere2Top :
    IsManifold (𝓡 2) ∞ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  IsManifold.of_le (n := ω) le_top

/-- $C^2$ manifold structure on the round unit $2$-sphere $S^2 \subset \mathbb{R}^3$. -/
local instance instIsManifoldSphere2Two :
    IsManifold (𝓡 2) 2 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  IsManifold.of_le (n := ω) (by simp)

/-- Smooth ($C^\infty$) Riemannian tangent bundle structure on $S^2 \subset \mathbb{R}^3$. -/
local instance instIsContMDiffRiemannianBundleSphere2Top :
    IsContMDiffRiemannianBundle (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) le_top

/-- $C^1$ Riemannian tangent bundle structure on $S^2 \subset \mathbb{R}^3$. -/
local instance instIsContMDiffRiemannianBundleSphere2One :
    IsContMDiffRiemannianBundle (𝓡 2) 1 (EuclideanSpace ℝ (Fin 2))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)

/-- The closed super-hemisphere cap `{p ∈ S² | -ε ≤ p₂}` on the round unit `2`-sphere in
`EuclideanSpace ℝ (Fin 3)`. -/
def sphereCapSet (ε : ℝ) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {p | -ε ≤ (p : EuclideanSpace ℝ (Fin 3)) 2}

/-- Definitional formula for `sphereCapSet`. -/
theorem sphereCapSet_def (ε : ℝ) :
    sphereCapSet ε =
      {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        -ε ≤ (p : EuclideanSpace ℝ (Fin 3)) 2} := rfl

@[simp, grind =]
theorem mem_sphereCapSet_iff {ε : ℝ}
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    p ∈ sphereCapSet ε ↔ -ε ≤ (p : EuclideanSpace ℝ (Fin 3)) 2 := Iff.rfl

/-- Monotonicity of `sphereCapSet ε` with respect to the cap parameter `ε`. -/
theorem sphereCapSet_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    sphereCapSet ε₁ ⊆ sphereCapSet ε₂ :=
  fun _ hp ↦ (neg_le_neg hε).trans hp

/-- The unit vector `e₁ = (1, 0, 0)` on the unit `2`-sphere in `EuclideanSpace ℝ (Fin 3)`. -/
def sphere2East : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩

/-- Definitional formula for `sphere2East`. -/
theorem sphere2East_def :
    sphere2East = ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp⟩ := rfl

@[simp, grind =]
theorem coe_sphere2East :
    (sphere2East : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single (0 : Fin 3) 1 := rfl

/-- The unit vector `e₂ = (0, 1, 0)` on the unit `2`-sphere in `EuclideanSpace ℝ (Fin 3)`. -/
def sphere2Second : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨EuclideanSpace.single (1 : Fin 3) 1, by simp⟩

/-- Definitional formula for `sphere2Second`. -/
theorem sphere2Second_def :
    sphere2Second = ⟨EuclideanSpace.single (1 : Fin 3) 1, by simp⟩ := rfl

@[simp, grind =]
theorem coe_sphere2Second :
    (sphere2Second : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single (1 : Fin 3) 1 := rfl

/-- Orthogonality of `sphere2East` and `sphere2Second` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem inner_sphere2East_sphere2Second :
    ⟪(sphere2East : EuclideanSpace ℝ (Fin 3)),
      (sphere2Second : EuclideanSpace ℝ (Fin 3))⟫_ℝ = 0 := by
  simp [EuclideanSpace.inner_single_left]

/-- The equatorial unit-speed great circle `t ↦ (cos t, sin t, 0)` on the unit `2`-sphere. -/
def sphere2Equator (t : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  TauCeti.sphereGreatCircle sphere2East sphere2Second inner_sphere2East_sphere2Second t

/-- Definitional formula for `sphere2Equator`. -/
theorem sphere2Equator_def (t : ℝ) :
    sphere2Equator t =
      TauCeti.sphereGreatCircle sphere2East sphere2Second inner_sphere2East_sphere2Second t :=
  rfl

/-- Function-level equality between `sphere2Equator` and `sphereGreatCircle`. -/
theorem sphere2Equator_eq_sphereGreatCircle :
    sphere2Equator =
      TauCeti.sphereGreatCircle sphere2East sphere2Second inner_sphere2East_sphere2Second :=
  rfl

@[simp, grind =]
theorem coe_sphere2Equator (t : ℝ) :
    (sphere2Equator t : EuclideanSpace ℝ (Fin 3)) =
      Real.cos t • EuclideanSpace.single (0 : Fin 3) 1 +
        Real.sin t • EuclideanSpace.single (1 : Fin 3) 1 := by
  simp [sphere2Equator_def]

/-- The third coordinate (`Fin 3` index `2`) of `sphere2Equator t` vanishes identically. -/
theorem coe_sphere2Equator_apply_two (t : ℝ) :
    (sphere2Equator t : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
  simp [coe_sphere2Equator]

/-- For `0 ≤ ε`, every point of `sphere2Equator` lies in `sphereCapSet ε`. -/
theorem sphere2Equator_mem_sphereCapSet {ε : ℝ} (hε : 0 ≤ ε) (t : ℝ) :
    sphere2Equator t ∈ sphereCapSet ε := by
  rw [mem_sphereCapSet_iff, coe_sphere2Equator_apply_two]
  linarith

/-- `sphere2Equator` is an all-time unit-speed geodesic for the round metric on `S²`. -/
theorem isUnitSpeedGeodesicOn_sphere2Equator_univ :
    IsUnitSpeedGeodesicOn (𝓡 2) sphere2Equator univ := by
  rw [isUnitSpeedGeodesicOn_iff, sphere2Equator_eq_sphereGreatCircle]
  refine ⟨(isGeodesicCurveOn_univ (I := 𝓡 2)).mpr
      (TauCeti.isGeodesicCurve_sphereGreatCircle (n := 2) sphere2East sphere2Second
        inner_sphere2East_sphere2Second),
    fun t _ ↦ ?_⟩
  rw [curveVelocityWithin_univ]
  exact TauCeti.norm_curveVelocity_sphereGreatCircle (n := 2) sphere2East sphere2Second
    inner_sphere2East_sphere2Second t

/-- For `a < b`, `sphere2Equator` is a unit-speed geodesic on `Icc a b`. -/
theorem isUnitSpeedGeodesicOn_sphere2Equator_Icc {a b : ℝ} (hab : a < b) :
    IsUnitSpeedGeodesicOn (𝓡 2) sphere2Equator (Icc a b) :=
  isUnitSpeedGeodesicOn_sphere2Equator_univ.mono (uniqueDiffOn_Icc hab) (subset_univ _)

/-- For every `0 ≤ ε`, `sphereCapSet ε` traps the equatorial great circle and fails
`IsNonTrappingSet`. -/
theorem not_isNonTrappingSet_sphereCapSet {ε : ℝ} (hε : 0 ≤ ε) :
    ¬ IsNonTrappingSet (𝓡 2) (sphereCapSet ε) := by
  rintro ⟨L, hL, hbound⟩
  have hpos : (0 : ℝ) < L + 1 := by linarith
  have hle := hbound sphere2Equator 0 (L + 1) hpos
    (isUnitSpeedGeodesicOn_sphere2Equator_Icc hpos)
    (fun t _ ↦ sphere2Equator_mem_sphereCapSet hε t)
  linarith

/-- Antipodal parameters `0 < π` are conjugate along `sphere2Equator` on `Icc 0 π`. -/
theorem isConjugateOn_equator_zero_pi :
    IsConjugateOn (𝓡 2) sphere2Equator (Icc 0 Real.pi) 0 Real.pi := by
  let qSub : (ℝ ∙ (sphere2East : EuclideanSpace ℝ (Fin 3)))ᗮ :=
    ⟨(sphere2Second : EuclideanSpace ℝ (Fin 3)),
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        inner_sphere2East_sphere2Second⟩
  let v₀ : TangentSpace (𝓡 2) sphere2East :=
    (TauCeti.sphereTangentEquiv (n := 2) sphere2East).symm qSub
  have hv₀ : mvfderiv (𝓡 2)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      sphere2East v₀ = (sphere2Second : EuclideanSpace ℝ (Fin 3)) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply]
    dsimp only [v₀]
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hexp : (fun t : ℝ ↦
      riemannianExp (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        sphere2East (t • v₀)) = sphere2Equator := by
    ext1 t
    exact (TauCeti.riemannianExp_smul_eq_sphereGreatCircle (n := 2)
      sphere2East sphere2Second inner_sphere2East_sphere2Second v₀ hv₀ t).trans
      (sphere2Equator_def t).symm
  have hunit := isUnitSpeedGeodesicOn_sphere2Equator_Icc Real.pi_pos
  have hγ : IsGeodesicCurveOn (𝓡 2)
      (fun t : ℝ ↦ riemannianExp (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        sphere2East (t • v₀)) (Icc 0 Real.pi) := by
    rw [hexp]
    exact hunit.isGeodesicCurveOn
  have hsub : Icc (0 : ℝ) Real.pi ⊆
      geodesicInterval (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        sphere2East v₀ := by
    rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_compactSpace, preimage_univ]
    exact subset_univ _
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) Real.pi := left_mem_Icc.mpr Real.pi_pos.le
  have hpi : Real.pi ∈ Icc (0 : ℝ) Real.pi := right_mem_Icc.mpr Real.pi_pos.le
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have hκ : ∀ t ∈ Icc (0 : ℝ) Real.pi,
      (leviCivitaConnection (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
        |>.HasSectionalCurvatureAt (isMetricCompatible_leviCivitaConnection (𝓡 2))
          (riemannianExp (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
            sphere2East (t • v₀)) 1 :=
    fun _ _ ↦ (TauCeti.hasConstantSectionalCurvature_sphere (n := 2)).hasSectionalCurvatureAt _
  have hspd :=
    (congrArg (fun c ↦ ‖curveVelocityWithin (𝓡 2) c (Icc 0 Real.pi) 0‖) hexp).trans
      (hunit.norm_curveVelocityWithin h0)
  have hconj : IsConjugateOn (𝓡 2)
      (fun t : ℝ ↦ riemannianExp (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        sphere2East (t • v₀)) (Icc 0 Real.pi) 0 Real.pi := by
    rw [isConjugateOn_iff_exists_int_mul_pi_div_sqrt hγ isPreconnected_Icc hsub h0 hpi
      Real.pi_ne_zero hdim zero_lt_one hκ]
    refine ⟨1, ?_⟩
    rw [hspd]
    simp
  rwa [hexp] at hconj

/-- For every `0 ≤ ε`, `sphereCapSet ε` has antipodal conjugate points along the equator and is not
conjugate-free. -/
theorem not_isConjugateFreeOn_sphereCapSet {ε : ℝ} (hε : 0 ≤ ε) :
    ¬ IsConjugateFreeOn (𝓡 2) (sphereCapSet ε) := by
  intro hfree
  exact hfree sphere2Equator 0 Real.pi Real.pi_pos
    (isUnitSpeedGeodesicOn_sphere2Equator_Icc Real.pi_pos)
    (fun t _ ↦ sphere2Equator_mem_sphereCapSet hε t)
    isConjugateOn_equator_zero_pi

/-- The round unit `2`-sphere admits no smooth strictly convex foliation function on `univ`. -/
theorem not_exists_isStrictConvexFoliationOn_sphere2 :
    ¬ ∃ ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ,
      IsStrictConvexFoliationOn (𝓡 2) univ ψ := by
  rintro ⟨ψ, hψ⟩
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨sphere2East⟩
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  exact not_isStrictConvexFoliationOn_univ_of_compactSpace (𝓡 2) hdim ψ hψ

/-- Combined curvature, trapping, conjugate-point, and foliation obstructions on round unit
`2`-sphere caps `sphereCapSet ε` (`0 ≤ ε`). -/
theorem sphere2_cap_obstructions {ε : ℝ} (hε : 0 ≤ ε) :
    ¬ IsNonTrappingSet (𝓡 2) (sphereCapSet ε) ∧
      IsConjugateOn (𝓡 2) sphere2Equator (Icc 0 Real.pi) 0 Real.pi ∧
      ¬ IsConjugateFreeOn (𝓡 2) (sphereCapSet ε) ∧
      ¬ ∃ ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ,
        IsStrictConvexFoliationOn (𝓡 2) univ ψ :=
  ⟨not_isNonTrappingSet_sphereCapSet hε,
    isConjugateOn_equator_zero_pi,
    not_isConjugateFreeOn_sphereCapSet hε,
    not_exists_isStrictConvexFoliationOn_sphere2⟩

end Sphere2Obstructions

/-! ### Planar Punctured Annulus: Concave Inner Boundary and Nontrivial Fundamental Group -/

section PlanarAnnulusObstructions

/-- Smooth quartic boundary-defining function `ρ(x) = (‖x‖ ^ 2 - 1) * (‖x‖ ^ 2 - 4)` of the
open planar annulus `1 < ‖x‖ < 2` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarAnnulusDefiningFun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖x‖ ^ 2 - 1) * (‖x‖ ^ 2 - 4)

/-- Evaluation formula for `planarAnnulusDefiningFun`. -/
@[simp, grind =]
theorem planarAnnulusDefiningFun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarAnnulusDefiningFun x = (‖x‖ ^ 2 - 1) * (‖x‖ ^ 2 - 4) := rfl

/-- `planarAnnulusDefiningFun` is `C^∞`-smooth on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_planarAnnulusDefiningFun :
    ContDiff ℝ ∞ planarAnnulusDefiningFun :=
  ((contDiff_norm_sq ℝ).sub contDiff_const).mul ((contDiff_norm_sq ℝ).sub contDiff_const)

/-- Manifold smoothness `ContMDiff` of `planarAnnulusDefiningFun`. -/
theorem contMDiff_planarAnnulusDefiningFun :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ planarAnnulusDefiningFun :=
  contDiff_planarAnnulusDefiningFun.contMDiff

/-- The **planar punctured annulus domain** `A_{1, 2} = {x ∈ ℝ² | 1 < ‖x‖ < 2}` equipped with
`planarAnnulusDefiningFun`. -/
def planarAnnulusDomain : RiemannianBoundaryDomain (EuclideanSpace ℝ (Fin 2)) :=
  ⟨{x | 1 < ‖x‖ ∧ ‖x‖ < 2}, planarAnnulusDefiningFun⟩

/-- Definitional formula for `planarAnnulusDomain`. -/
theorem planarAnnulusDomain_def :
    planarAnnulusDomain = ⟨{x | 1 < ‖x‖ ∧ ‖x‖ < 2}, planarAnnulusDefiningFun⟩ := rfl

@[simp, grind =]
theorem planarAnnulusDomain_interiorSet :
    planarAnnulusDomain.interiorSet = {x : EuclideanSpace ℝ (Fin 2) | 1 < ‖x‖ ∧ ‖x‖ < 2} := rfl

@[simp, grind =]
theorem planarAnnulusDomain_definingFun :
    planarAnnulusDomain.definingFun = planarAnnulusDefiningFun := rfl

/-- Openness of the planar annulus interior `{x | 1 < ‖x‖ ∧ ‖x‖ < 2}`. -/
theorem isOpen_planarAnnulusDomain_interiorSet :
    IsOpen planarAnnulusDomain.interiorSet :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Strict sublevel presentation
`planarAnnulusDomain.interiorSet = {x | planarAnnulusDefiningFun x < 0}`. -/
theorem planarAnnulusDomain_interiorSet_eq_lt_zero :
    planarAnnulusDomain.interiorSet = {x | planarAnnulusDefiningFun x < 0} := by
  ext x
  simp only [planarAnnulusDomain_interiorSet, planarAnnulusDefiningFun_apply, mem_ofPred_eq,
    mul_neg_iff]
  have hn : 0 ≤ ‖x‖ := norm_nonneg x
  constructor
  · rintro ⟨h1, h2⟩
    left
    have hsq1 : 1 < ‖x‖ ^ 2 := by nlinarith
    have hsq2 : ‖x‖ ^ 2 < 4 := by nlinarith
    exact ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨?_, ?_⟩ <;> nlinarith
    · linarith

/-- The topological closure of `planarAnnulusDomain` is `{x ∈ ℝ² | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2}`. -/
theorem planarAnnulusDomain_closureSet_eq :
    planarAnnulusDomain.closureSet =
      {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2} := by
  rw [RiemannianBoundaryDomain.closureSet_def, planarAnnulusDomain_interiorSet]
  apply Subset.antisymm
  · exact closure_minimal (fun x hx ↦ ⟨hx.1.le, hx.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  · intro x ⟨hx1, hx2⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (1 / 2 : ℝ) ε
    have ht_pos : 0 < t := lt_min (by norm_num) hε
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_le_ε : t ≤ ε := min_le_right _ _
    let r : ℝ := (1 - t) * ‖x‖ + t * (3 / 2)
    have hr1 : 1 < r := by dsimp only [r]; nlinarith
    have hr2 : r < 2 := by dsimp only [r]; nlinarith
    have hx_pos : 0 < ‖x‖ := by linarith
    refine ⟨(r / ‖x‖) • x, ?_, ?_⟩
    · have hnorm : ‖(r / ‖x‖) • x‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hx_pos),
          div_mul_cancel₀ _ hx_pos.ne']
      exact ⟨by linarith, by linarith⟩
    · have hsub : x - (r / ‖x‖) • x = ((‖x‖ - r) / ‖x‖) • x := by
        rw [sub_div, div_self hx_pos.ne']
        module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hx_pos,
        div_mul_cancel₀ _ hx_pos.ne']
      have hdiff : ‖x‖ - r = t * (‖x‖ - 3 / 2) := by dsimp only [r]; ring
      rw [hdiff, abs_mul, abs_of_pos ht_pos]
      have habs : |‖x‖ - 3 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith

/-- Compactness of `planarAnnulusDomain.closureSet`. -/
theorem isCompact_planarAnnulusDomain_closureSet :
    IsCompact planarAnnulusDomain.closureSet := by
  rw [planarAnnulusDomain_closureSet_eq]
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hx.2

/-- The topological boundary of `planarAnnulusDomain` is `{x ∈ ℝ² | ‖x‖ = 1 ∨ ‖x‖ = 2}`. -/
theorem planarAnnulusDomain_boundarySet_eq :
    planarAnnulusDomain.boundarySet =
      {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ = 1 ∨ ‖x‖ = 2} := by
  rw [RiemannianBoundaryDomain.boundarySet_def, frontier,
    isOpen_planarAnnulusDomain_interiorSet.interior_eq,
    ← RiemannianBoundaryDomain.closureSet_def, planarAnnulusDomain_closureSet_eq,
    planarAnnulusDomain_interiorSet]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    rcases eq_or_lt_of_le h1 with heq1 | hlt1
    · exact Or.inl heq1.symm
    · rcases eq_or_lt_of_le h2 with heq2 | hlt2
      · exact Or.inr heq2
      · exact False.elim (hnot ⟨hlt1, hlt2⟩)
  · rintro (h1 | h2)
    · exact ⟨⟨h1.ge, by linarith⟩, fun ⟨hlt, _⟩ ↦ hlt.ne' h1⟩
    · exact ⟨⟨by linarith, h2.le⟩, fun ⟨_, hlt⟩ ↦ hlt.ne h2⟩

/-- Along the tangent straight-line geodesic `t ↦ e₁ + t • e₂` at `e₁ = (1, 0)`,
`planarAnnulusDefiningFun` evaluates to `-3 * t ^ 2 + t ^ 4`. -/
private lemma planarAnnulusDefiningFun_line_east (t : ℝ) :
    planarAnnulusDefiningFun
      (EuclideanSpace.single (0 : Fin 2) 1 + t • EuclideanSpace.single (1 : Fin 2) 1) =
      -3 * t ^ 2 + t ^ 4 := by
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 + t ^ 2 := by
    rw [norm_add_sq_real]
    simp [EuclideanSpace.inner_single_left, norm_smul]
  rw [planarAnnulusDefiningFun_apply, hnorm]
  ring

private lemma mvfderiv_and_hessian_along_add_smul_zero
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : V → ℝ} (hρ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) 2 ρ) (x u : V) {c₁ c₂ : ℝ}
    (hd1 : deriv (fun t : ℝ ↦ ρ (x + t • u)) 0 = c₁)
    (hd2 : deriv (deriv (fun t : ℝ ↦ ρ (x + t • u))) 0 = c₂) :
    mvfderiv 𝓘(ℝ, V) ρ x ((NormedSpace.fromTangentSpace x).symm u) = c₁ ∧
      hessian 𝓘(ℝ, V) ρ x ((NormedSpace.fromTangentSpace x).symm u)
        ((NormedSpace.fromTangentSpace x).symm u) = c₂ := by
  let α : ℝ → V := fun t ↦ x + t • u
  have hα : IsGeodesicCurve 𝓘(ℝ, V) α := isGeodesicCurve_add_smul x u
  have hfirst := deriv_comp_geodesic (I := 𝓘(ℝ, V)) hα
    (t := 0) (hρ.contMDiffAt.mdifferentiableAt two_ne_zero)
  have hsecond := deriv_deriv_comp_geodesic (I := 𝓘(ℝ, V)) hα
    (fun _ ↦ hρ.contMDiffAt) 0
  have hcomp : ρ ∘ α = fun t : ℝ ↦ ρ (x + t • u) := rfl
  rw [hcomp, hd1, inner_mgradient] at hfirst
  rw [hcomp, hd2] at hsecond
  have hvel : (NormedSpace.fromTangentSpace (α 0)).symm u = curveVelocity 𝓘(ℝ, V) α 0 := by
    apply (NormedSpace.fromTangentSpace (α 0)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, fromTangentSpace_curveVelocity_add_smul]
  have hx0 : x = α 0 := by simp [α]
  generalize hpt : α 0 = y at hfirst hsecond hvel hx0
  subst hx0
  rw [hvel]
  exact ⟨hfirst.symm, hsecond.symm⟩

/-- Membership characterization for `planarAnnulusDomain.closureSet`. -/
theorem mem_planarAnnulusDomain_closureSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ planarAnnulusDomain.closureSet ↔ 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 := by
  rw [planarAnnulusDomain_closureSet_eq, mem_ofPred_eq]

/-- At the inner boundary point `e₁ = (1, 0) ∈ ∂A_{1, 2}` and unit tangent vector `e₂ = (0, 1)`,
`planarAnnulusDefiningFun` is tangent (`mvfderiv = 0`) and has strictly negative covariant Hessian
`-6`. -/
theorem mvfderiv_and_hessian_planarAnnulusDefiningFun_east :
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e₁ :=
      (NormedSpace.fromTangentSpace e₁).symm e₂
    e₁ ∈ planarAnnulusDomain.boundarySet ∧ w ≠ 0 ∧
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarAnnulusDefiningFun e₁ w = 0 ∧
      hessian 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarAnnulusDefiningFun e₁ w w = -6 := by
  intro e₁ e₂ w
  have he₁_bd : e₁ ∈ planarAnnulusDomain.boundarySet := by
    rw [planarAnnulusDomain_boundarySet_eq, mem_ofPred_eq]
    left
    simp [e₁]
  have he₂_ne : e₂ ≠ 0 := by simp [e₂]
  have hw_ne : w ≠ 0 :=
    (NormedSpace.fromTangentSpace e₁).symm.map_ne_zero_iff.mpr he₂_ne
  have hcomp : (fun t : ℝ ↦ planarAnnulusDefiningFun (e₁ + t • e₂)) =
      fun t : ℝ ↦ -3 * t ^ 2 + t ^ 4 :=
    funext planarAnnulusDefiningFun_line_east
  have hd1_fun : deriv (fun t : ℝ ↦ -3 * t ^ 2 + t ^ 4) =
      fun t : ℝ ↦ (-6 : ℝ) * t + 4 * t ^ 3 := by
    ext t
    refine (((hasDerivAt_pow 2 t).const_mul (-3)).add (hasDerivAt_pow 4 t)).deriv.trans ?_
    ring
  have hd1 : deriv (fun t : ℝ ↦ planarAnnulusDefiningFun (e₁ + t • e₂)) 0 = 0 := by
    rw [hcomp, hd1_fun]
    norm_num
  have hd2 : deriv (deriv (fun t : ℝ ↦ planarAnnulusDefiningFun (e₁ + t • e₂))) 0 = -6 := by
    rw [hcomp, hd1_fun]
    have h := ((hasDerivAt_id (0 : ℝ)).const_mul (-6 : ℝ)).add
      ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 : ℝ))
    exact h.deriv.trans (by norm_num)
  obtain ⟨hmvf, hhes⟩ := mvfderiv_and_hessian_along_add_smul_zero
    (contMDiff_planarAnnulusDefiningFun.of_le (by simp)) e₁ e₂ hd1 hd2
  exact ⟨he₁_bd, hw_ne, hmvf, hhes⟩

/-- `planarAnnulusDomain` is not a smooth strictly convex boundary domain in `ℝ²`. -/
theorem not_isStrictConvexBoundaryDomain_planarAnnulusDomain :
    ¬ IsStrictConvexBoundaryDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarAnnulusDomain := by
  intro hD
  obtain ⟨he₁, hw, hmvf, hhes⟩ := mvfderiv_and_hessian_planarAnnulusDefiningFun_east
  have hpos := hD.hessian_definingFun_pos he₁ hw hmvf
  rw [planarAnnulusDomain_definingFun] at hpos
  linarith

private lemma sphere1_mem_planarAnnulusClosure
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (q : EuclideanSpace ℝ (Fin 2)) ∈ planarAnnulusDomain.closureSet := by
  rw [mem_planarAnnulusDomain_closureSet_iff]
  have hn : ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [hn]
  exact ⟨le_rfl, by norm_num⟩

private def planarAnnulusCircleRetraction :
    C(↥planarAnnulusDomain.closureSet, AddCircle (2 * Real.pi)) where
  toFun x := TauCeti.circleSphereHomeomorph.symm
    ⟨‖(x : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (x : EuclideanSpace ℝ (Fin 2)), by
      have hx : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖ :=
        (mem_planarAnnulusDomain_closureSet_iff.mp x.2).1
      have hne : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ≠ 0 := by linarith
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hne]⟩
  continuous_toFun := by
    refine TauCeti.circleSphereHomeomorph.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    refine Continuous.smul (f := fun x : ↥planarAnnulusDomain.closureSet ↦
        ‖(x : EuclideanSpace ℝ (Fin 2))‖⁻¹) ?_ continuous_subtype_val
    refine Continuous.inv₀ (continuous_norm.comp continuous_subtype_val) ?_
    intro x
    have hx : 1 ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖ :=
      (mem_planarAnnulusDomain_closureSet_iff.mp x.2).1
    linarith

private def planarAnnulusEast : ↥planarAnnulusDomain.closureSet :=
  ⟨EuclideanSpace.single 0 1, by
    rw [mem_planarAnnulusDomain_closureSet_iff]
    simp⟩

private lemma planarAnnulusCircleRetraction_circleSphereHomeomorph (θ : ℝ) :
    planarAnnulusCircleRetraction
      ⟨(TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) :
          EuclideanSpace ℝ (Fin 2)),
        sphere1_mem_planarAnnulusClosure _⟩ = (θ : AddCircle (2 * Real.pi)) := by
  dsimp only [planarAnnulusCircleRetraction, ContinuousMap.coe_mk]
  set q := TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi))
  have hn : ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hunit : (⟨‖(q : EuclideanSpace ℝ (Fin 2))‖⁻¹ • (q : EuclideanSpace ℝ (Fin 2)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, hn]
      simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = q := by
    ext1
    simp [hn]
  exact (congrArg TauCeti.circleSphereHomeomorph.symm hunit).trans
    (TauCeti.circleSphereHomeomorph.symm_apply_apply _)

private lemma circleSphereHomeomorph_zero_eq_single :
    (TauCeti.circleSphereHomeomorph ((0 : ℝ) : AddCircle (2 * Real.pi)) :
      EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 := by
  rw [TauCeti.circleSphereHomeomorph_coe]
  ext i
  fin_cases i <;> simp

private def planarAnnulusFundamentalLoop : Path planarAnnulusEast planarAnnulusEast where
  toFun t :=
    ⟨(TauCeti.circleSphereHomeomorph
        (((t : ℝ) * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2)),
      sphere1_mem_planarAnnulusClosure _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_subtype_val.comp (TauCeti.circleSphereHomeomorph.continuous.comp ?_)
    exact (AddCircle.continuous_mk' (2 * Real.pi)).comp
      (continuous_subtype_val.mul continuous_const)
  source' := by
    ext1
    dsimp only [planarAnnulusEast]
    rw [Icc.coe_zero, zero_mul]
    exact circleSphereHomeomorph_zero_eq_single
  target' := by
    ext1
    dsimp only [planarAnnulusEast]
    rw [Icc.coe_one, one_mul, AddCircle.coe_period, ← AddCircle.coe_zero]
    exact circleSphereHomeomorph_zero_eq_single

/-- The compact closed annulus `planarAnnulusDomain.closureSet` is not simply connected. -/
theorem not_simplyConnectedSpace_planarAnnulusClosure :
    ¬ SimplyConnectedSpace ↥planarAnnulusDomain.closureSet := by
  intro hsc
  let _ : Fact (0 < 2 * Real.pi) := Fact.mk Real.two_pi_pos
  have hhom : Path.Homotopic planarAnnulusFundamentalLoop (Path.refl planarAnnulusEast) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hmap : Path.Homotopic
      (planarAnnulusFundamentalLoop.map planarAnnulusCircleRetraction.continuous)
      ((Path.refl planarAnnulusEast).map planarAnnulusCircleRetraction.continuous) :=
    hhom.map planarAnnulusCircleRetraction
  have hbase : planarAnnulusCircleRetraction planarAnnulusEast =
      ((0 : ℝ) : AddCircle (2 * Real.pi)) := by
    have h0 := planarAnnulusCircleRetraction_circleSphereHomeomorph 0
    have heast : (⟨(TauCeti.circleSphereHomeomorph ((0 : ℝ) : AddCircle (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2)), sphere1_mem_planarAnnulusClosure _⟩ :
        ↥planarAnnulusDomain.closureSet) = planarAnnulusEast := by
      ext1
      exact circleSphereHomeomorph_zero_eq_single
    rwa [heast] at h0
  have hloop1 : (planarAnnulusFundamentalLoop.map planarAnnulusCircleRetraction.continuous).cast
      hbase.symm hbase.symm = AddCircle.zsmulLoop (2 * Real.pi) 0 1 := by
    apply Path.ext
    funext t
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply, AddCircle.zsmulLoop_apply,
      one_zsmul, QuotientAddGroup.mk_zero, add_zero]
    exact planarAnnulusCircleRetraction_circleSphereHomeomorph ((t : ℝ) * (2 * Real.pi))
  have hloop0 : ((Path.refl planarAnnulusEast).map planarAnnulusCircleRetraction.continuous).cast
      hbase.symm hbase.symm = AddCircle.zsmulLoop (2 * Real.pi) 0 0 := by
    apply Path.ext
    funext t
    rw [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.refl_apply,
      AddCircle.zsmulLoop_apply, zero_zsmul, zero_add]
    exact hbase
  have hquot : (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop (2 * Real.pi) 0 1)) =
      Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop (2 * Real.pi) 0 0) := by
    rw [← hloop1, ← hloop0, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast]
    exact congrArg (fun q ↦ Path.Homotopic.Quotient.cast q hbase.symm hbase.symm)
      (Quotient.sound hmap)
  have hw := congrArg
    (fun q ↦ AddCircle.windingNumber
      (CategoryTheory.End.of q :
        FundamentalGroup (AddCircle (2 * Real.pi)) ((0 : ℝ) : AddCircle (2 * Real.pi)))) hquot
  rw [AddCircle.windingNumber_zsmulLoop, AddCircle.windingNumber_zsmulLoop] at hw
  exact one_ne_zero hw

/-- `planarAnnulusDomain` is not a simple Riemannian domain in `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isSimpleRiemannianDomain_planarAnnulusDomain :
    ¬ IsSimpleRiemannianDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarAnnulusDomain :=
  fun h ↦ not_isStrictConvexBoundaryDomain_planarAnnulusDomain h.isStrictConvexBoundaryDomain

/-- Combined boundary-concavity, topological, and non-simplicity obstructions for
`planarAnnulusDomain`, contrasted with the simple unit disk `euclideanBallDomain 0 1` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem planarAnnulus_obstructions :
    planarAnnulusDomain.interiorSet = {x | planarAnnulusDefiningFun x < 0} ∧
      IsCompact planarAnnulusDomain.closureSet ∧
      ¬ IsStrictConvexBoundaryDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarAnnulusDomain ∧
      ¬ SimplyConnectedSpace ↥planarAnnulusDomain.closureSet ∧
      ¬ IsSimpleRiemannianDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) planarAnnulusDomain ∧
      IsSimpleRiemannianDomain 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (euclideanBallDomain (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  exact ⟨planarAnnulusDomain_interiorSet_eq_lt_zero,
    isCompact_planarAnnulusDomain_closureSet,
    not_isStrictConvexBoundaryDomain_planarAnnulusDomain,
    not_simplyConnectedSpace_planarAnnulusClosure,
    not_isSimpleRiemannianDomain_planarAnnulusDomain,
    isSimpleRiemannianDomain_euclideanBallDomain hdim 0 zero_lt_one⟩

end PlanarAnnulusObstructions

end TauCeti.Manifold
