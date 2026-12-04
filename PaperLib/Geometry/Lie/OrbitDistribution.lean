module

public import PaperLib.Geometry.Lie.EquivariantTangent
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.Geometry.Manifold.Distribution
public import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Basic

import PaperLib.Geometry.Lie.QuotientManifold
import Mathlib.Geometry.Manifold.Algebra.Monoid
import TauCeti.Geometry.Lie.Exponential.Smoothness
import TauCeti.Geometry.Lie.Subgroup.Stabilizer
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Distribution.IntegralManifold.Existence
import TauCeti.Geometry.Manifold.Distribution.Levi
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Orbit Distributions and Equivariant Rank for Lie Group Actions

This module develops the equivariant constant-rank theory, orbit tangent distributions,
Frobenius integrability, and local tangent orbit immersions for smooth Lie group actions under
standard Lean axioms:

1. **Equivariant Rank Theorem (Lee Proposition 7.26)**:
   - `MulAction.finrank_range_mfderiv_smul`: equivariance preserves the rank of differentials
     along group orbits.
   - `MulAction.equivariant_constant_rank_of_transitive`: an equivariant map out of a
     manifold with a transitive smooth action has constant rank everywhere.
   - `MulAction.isImmersion_of_equivariant_transitive_injective`: if `f` is `C^n` (`1 ≤ n`),
     equivariant, `G` acts transitively on the domain, and `df_{x₀}` is injective at one point,
     then `f` is a `C^n` immersion everywhere.
2. **Induced Orbit Distribution**:
   - `MulAction.orbitDistribution`: the tangent distribution `x ↦ range (ξ ↦ ξ_M(x))` on `M`.
   - `MulAction.map_mfderiv_smul_orbitDistribution` and `MulAction.finrank_orbitDistribution_smul`:
     equivariant invariance `d(g • ·)_x (orbitDistribution x) = orbitDistribution (g • x)` and
     rank invariance along orbits without assuming freeness.
   - `MulAction.finrank_orbitDistribution_add_finrank_isotropy`: rank-nullity relation
     `dim (orbitDistribution x) + dim 𝔤_x = dim E`.
   - `MulAction.range_mfderiv_smul_const_eq_orbitDistribution` and
     `MulAction.constant_finrank_mfderiv_smul_const`: the differential range of the orbit map
     `h ↦ h • x` at every `g : G` equals `orbitDistribution (g • x)` and has constant dimension.
   - `MulAction.orbitDistribution_subspace_fixed`: at any fixed point, `orbitDistribution x = ⊥`
     with dimension `0`.
3. **Regularity, Involutivity, Frobenius Integrability, and Non-Free Tangent Submanifolds**:
   - `MulAction.finrank_orbitDistribution_eq_of_stabilizer_eq_bot`,
     `MulAction.isDistributionFrameOn_orbitDistribution_of_free`, and
     `MulAction.isContMDiffDistribution_orbitDistribution_of_free`: for a free smooth action of a
     finite-dimensional Lie group, fundamental vector fields of any Lie algebra basis form a
     global `C^∞` distribution frame, making `orbitDistribution` a smooth constant-rank
     distribution of rank `dim E`.
   - `MulAction.mlieBracket_fundamentalVectorField_mem_orbitDistribution` and
     `MulAction.isInvolutiveDistribution_orbitDistribution_of_free`: Lie brackets of fundamental
     vector fields always remain tangent to `orbitDistribution`; for free actions, vanishing of
     the Levi form proves involutivity.
   - `MulAction.exists_integralManifold_orbitDistribution_of_free`: Frobenius integrability via
     `TauCeti.IsInvolutiveDistribution.exists_isIntegralManifold`.
   - `MulAction.isIntegralManifold_orbit_of_free_proper` and
     `MulAction.exists_integralManifold_orbit_of_free_proper`: for free proper actions, every
     embedded orbit is an integral manifold of `orbitDistribution`.
   - `MulAction.exists_immersedSubmanifold_tangent_to_orbitDistribution`: for any smooth action
     (not necessarily free) and any `x : M`, exponentiating a complement to the isotropy algebra
     gives a local `C^∞` immersed submanifold through `x` contained in `orbit G x` and tangent
     to `orbitDistribution x` at `x`.

## Main declarations

- `MulAction.finrank_range_mfderiv_smul`, `MulAction.equivariant_constant_rank_of_transitive`,
  `MulAction.isImmersion_of_equivariant_transitive_injective`
- `MulAction.orbitDistribution`, `MulAction.orbitDistribution_def`,
  `MulAction.orbitDistribution_apply`, `MulAction.mem_orbitDistribution_iff`,
  `MulAction.orbitDistribution_eq_orbitTangent`
- `MulAction.map_mfderiv_smul_orbitDistribution`, `MulAction.finrank_orbitDistribution_smul`,
  `MulAction.finrank_orbitDistribution_add_finrank_isotropy`,
  `MulAction.range_mfderiv_smul_const_eq_orbitDistribution`,
  `MulAction.constant_finrank_mfderiv_smul_const`, `MulAction.orbitDistribution_subspace_fixed`
- `MulAction.finrank_orbitDistribution_eq_of_stabilizer_eq_bot`,
  `MulAction.isDistributionFrameOn_orbitDistribution_of_free`,
  `MulAction.isContMDiffDistribution_orbitDistribution_of_free`,
  `MulAction.mlieBracket_fundamentalVectorField_mem_orbitDistribution`,
  `MulAction.isInvolutiveDistribution_orbitDistribution_of_free`,
  `MulAction.exists_integralManifold_orbitDistribution_of_free`,
  `MulAction.isIntegralManifold_orbit_of_free_proper`,
  `MulAction.exists_integralManifold_orbit_of_free_proper`,
  `MulAction.exists_immersedSubmanifold_tangent_to_orbitDistribution`
-/

public section

noncomputable section

open Bundle Function Manifold Set Topology
open scoped ContDiff Manifold

namespace MulAction

/-! ### 1. Equivariant Rank Theorem -/

section EquivariantRank

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  [ContMDiffSMul I I' 1 G M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners 𝕜 F' K'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace K' N] [MulAction G N]
  [ContMDiffSMul I J' 1 G N]

include I in
/-- **Equivariant rank invariance along orbits.** For a `G`-equivariant map `f : M → N` between
manifolds with `C^1` actions of `G`, the differential `mfderiv I' J' f` has the same rank at
`g • x` and `x`. -/
theorem finrank_range_mfderiv_smul {f : M → N}
    (hf : ∀ (g : G) (y : M), f (g • y) = g • f y) (g : G) (x : M) :
    Module.finrank 𝕜 (LinearMap.range (mfderiv I' J' f (g • x)).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range (mfderiv I' J' f x).toLinearMap) := by
  let L_M : M ≃ₘ^1⟮I', I'⟯ M := Diffeomorph.smul I I' 1 g
  let L_N : N ≃ₘ^1⟮J', J'⟯ N := Diffeomorph.smul I J' 1 g
  have hcomp : f ∘ L_M = L_N ∘ f := funext fun y ↦ hf g y
  have hL : LinearMap.range (mfderiv I' J' (f ∘ L_M) x).toLinearMap =
      LinearMap.range (mfderiv I' J' f (g • x)).toLinearMap :=
    Diffeomorph.range_mfderiv_comp_diffeomorph L_M one_ne_zero f x
  have hR : LinearMap.range (mfderiv I' J' (L_N ∘ f) x).toLinearMap =
      (LinearMap.range (mfderiv I' J' f x).toLinearMap).map
        (L_N.mfderivToContinuousLinearEquiv one_ne_zero (f x)).toLinearEquiv.toLinearMap :=
    Diffeomorph.range_mfderiv_diffeomorph_comp L_N one_ne_zero f x
  rw [hcomp] at hL
  rw [← hL, hR]
  exact LinearEquiv.finrank_map_eq
    (L_N.mfderivToContinuousLinearEquiv one_ne_zero (f x)).toLinearEquiv _

include I in
/-- **Equivariant Rank Theorem (Lee Proposition 7.26).** If `G` acts smoothly and transitively on
`M` and smoothly on `N`, then any `G`-equivariant map `f : M → N` has constant rank everywhere on
`M`. -/
theorem equivariant_constant_rank_of_transitive [MulAction.IsPretransitive G M] {f : M → N}
    (hf : ∀ (g : G) (y : M), f (g • y) = g • f y) (x y : M) :
    Module.finrank 𝕜 (LinearMap.range (mfderiv I' J' f x).toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range (mfderiv I' J' f y).toLinearMap) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G y x
  exact finrank_range_mfderiv_smul (I := I) hf g y

end EquivariantRank

section EquivariantImmersion

/-- **Equivariant immersion criterion.** If `G` acts smoothly and transitively on `M` and smoothly
on `N`, and `f : M → N` is a `C^n` (`1 ≤ n`) `G`-equivariant map whose differential is injective
at a single point `x₀ : M`, then `f` is a `C^n` immersion everywhere. -/
theorem isImmersion_of_equivariant_transitive_injective {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [I'.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
    [ContMDiffSMul I I' 1 G M] [MulAction.IsPretransitive G M]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [FiniteDimensional 𝕜 F']
    {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners 𝕜 F' K'} [J'.Boundaryless]
    {N : Type*} [TopologicalSpace N] [ChartedSpace K' N] [MulAction G N]
    [ContMDiffSMul I J' 1 G N]
    {n : ℕ∞ω} [IsManifold I' n M] [IsManifold J' n N]
    {f : M → N} (hf_smooth : ContMDiff I' J' n f) (hn : 1 ≤ n)
    (hf_eq : ∀ (g : G) (y : M), f (g • y) = g • f y)
    {x₀ : M} (hx₀ : Function.Injective (mfderiv I' J' f x₀)) :
    Manifold.IsImmersion I' J' n f := by
  refine hf_smooth.isImmersion_of_injective_mfderiv hn fun x ↦ ?_
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
  let L_M : M ≃ₘ^1⟮I', I'⟯ M := Diffeomorph.smul I I' 1 g
  let L_N : N ≃ₘ^1⟮J', J'⟯ N := Diffeomorph.smul I J' 1 g
  have hcomp : f ∘ L_M = L_N ∘ f := funext fun y ↦ hf_eq g y
  have h1 := L_M.mfderiv_comp_diffeomorph (K := J') one_ne_zero f x₀
  have h2 := L_N.mfderiv_diffeomorph_comp (K := I') one_ne_zero f x₀
  rw [hcomp] at h1
  have hm := h1.symm.trans h2
  have hL_inj : Function.Injective (mfderiv J' J' L_N (f x₀)) :=
    (L_N.isInvertible_mfderiv one_ne_zero).injective
  have hR_surj : Function.Surjective (mfderiv I' I' L_M x₀) :=
    (L_M.isInvertible_mfderiv one_ne_zero).surjective
  have hcomp_inj :
      Function.Injective ((mfderiv I' J' f (g • x₀)).comp (mfderiv I' I' L_M x₀)) := by
    change Function.Injective ((mfderiv I' J' f (L_M x₀)).comp (mfderiv I' I' L_M x₀))
    rw [hm]
    exact hL_inj.comp hx₀
  intro u v huv
  obtain ⟨u', rfl⟩ := hR_surj u
  obtain ⟨v', rfl⟩ := hR_surj v
  exact congrArg (mfderiv I' I' L_M x₀) (hcomp_inj huv)

end EquivariantImmersion

/-! ### 2. Induced Orbit Distribution -/

section OrbitDistributionDefs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
  (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]

/-- The **orbit tangent distribution** induced by an action of `G` on `M`: at each `x : M`, the
subspace of `TangentSpace I' x` spanned by the values at `x` of all fundamental vector fields
`ξ_M(x)`. -/
def orbitDistribution (x : M) : Submodule 𝕜 (TangentSpace I' x) :=
  LinearMap.range (TauCeti.orbitInfinitesimalLinearMap I I' (G := G) x)

/-- Defining formula for `MulAction.orbitDistribution`. -/
theorem orbitDistribution_def :
    orbitDistribution I I' G (M := M) =
      fun x ↦ LinearMap.range (TauCeti.orbitInfinitesimalLinearMap I I' (G := G) x) := by
  rfl

/-- Pointwise evaluation of `MulAction.orbitDistribution` as the range of
`TauCeti.orbitInfinitesimalLinearMap`. -/
theorem orbitDistribution_apply (x : M) :
    orbitDistribution I I' G x =
      LinearMap.range (TauCeti.orbitInfinitesimalLinearMap I I' (G := G) x) := by
  rfl

/-- A tangent vector at `x` lies in `MulAction.orbitDistribution` iff it is the value at `x` of
the fundamental vector field of some `ξ : GroupLieAlgebra I G`. -/
@[simp]
theorem mem_orbitDistribution_iff {x : M} {v : TangentSpace I' x} :
    v ∈ orbitDistribution I I' G x ↔
      ∃ ξ : GroupLieAlgebra I G, TauCeti.fundamentalVectorField (I := I) I' ξ x = v :=
  LinearMap.mem_range

/-- Every fundamental vector field takes values in `MulAction.orbitDistribution`. -/
theorem fundamentalVectorField_mem_orbitDistribution (ξ : GroupLieAlgebra I G) (x : M) :
    TauCeti.fundamentalVectorField (I := I) I' ξ x ∈ orbitDistribution I I' G x :=
  (mem_orbitDistribution_iff I I' G).mpr ⟨ξ, rfl⟩

/-- At any fixed point of the whole group `G`, `MulAction.orbitDistribution` is trivial (`⊥`) and
has dimension `0`. -/
theorem orbitDistribution_subspace_fixed {x : M} (hx : ∀ g : G, g • x = x) :
    orbitDistribution I I' G x = ⊥ ∧ Module.finrank 𝕜 (orbitDistribution I I' G x) = 0 := by
  have h0 : orbitDistribution I I' G x = ⊥ := by
    rw [orbitDistribution_apply,
      TauCeti.orbitInfinitesimalLinearMap_eq_zero_of_forall_smul_eq I I' hx,
      LinearMap.range_zero]
  exact ⟨h0, by rw [h0, finrank_bot]⟩

end OrbitDistributionDefs

section OrbitDistributionReal

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]

/-- Under a smooth Lie group action, `MulAction.orbitDistribution` agrees with the orbit tangent
space of `TauCeti.InfinitesimalAction.fundamental`. -/
theorem orbitDistribution_eq_orbitTangent [CompleteSpace E] [LieGroup I ∞ G] [CompleteSpace E']
    [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M] (x : M) :
    orbitDistribution I I' G x =
      (TauCeti.InfinitesimalAction.fundamental I G I' M).orbitTangent x := by
  ext v
  simp [mem_orbitDistribution_iff]

/-- **Equivariant invariance of the orbit distribution.** Without assuming freeness, the
differential of `y ↦ g • y` maps `orbitDistribution I I' G x` onto
`orbitDistribution I I' G (g • x)`. -/
theorem map_mfderiv_smul_orbitDistribution [LieGroup I 1 G] [ContMDiffSMul I I' 1 G M]
    (g : G) (x : M) :
    (orbitDistribution I I' G x).map (mfderiv I' I' (fun y : M ↦ g • y) x).toLinearMap =
      orbitDistribution I I' G (g • x) := by
  ext v
  simp only [Submodule.mem_map, mem_orbitDistribution_iff]
  constructor
  · rintro ⟨_, ⟨ξ, rfl⟩, rfl⟩
    exact ⟨TauCeti.Lie.adjointContinuousLinearMap g ξ,
      (TauCeti.mfderiv_smul_fundamentalVectorField g ξ x).symm⟩
  · rintro ⟨η, rfl⟩
    refine ⟨TauCeti.fundamentalVectorField I' (TauCeti.Lie.adjointContinuousLinearMap g⁻¹ η) x,
      ⟨_, rfl⟩, ?_⟩
    have hm := TauCeti.mfderiv_smul_fundamentalVectorField (I := I) (I' := I') g
      (TauCeti.Lie.adjointContinuousLinearMap g⁻¹ η) x
    rw [← ContinuousLinearMap.comp_apply, ← TauCeti.Lie.adjointContinuousLinearMap_mul,
      mul_inv_cancel, TauCeti.Lie.adjointContinuousLinearMap_one,
      ContinuousLinearMap.id_apply] at hm
    exact hm

/-- The dimension of `MulAction.orbitDistribution` is constant along each `G`-orbit. -/
theorem finrank_orbitDistribution_smul [LieGroup I 1 G] [ContMDiffSMul I I' 1 G M]
    (g : G) (x : M) :
    Module.finrank ℝ (orbitDistribution I I' G (g • x)) =
      Module.finrank ℝ (orbitDistribution I I' G x) := by
  let L : M ≃ₘ^1⟮I', I'⟯ M := Diffeomorph.smul I I' 1 g
  have heq : (mfderiv I' I' (fun y : M ↦ g • y) x).toLinearMap =
      (L.mfderivToContinuousLinearEquiv one_ne_zero x).toLinearEquiv.toLinearMap := by
    ext v
    exact (DFunLike.congr_fun (L.mfderivToContinuousLinearEquiv_coe one_ne_zero (x := x)) v).symm
  rw [← map_mfderiv_smul_orbitDistribution g x, heq]
  exact LinearEquiv.finrank_map_eq (L.mfderivToContinuousLinearEquiv one_ne_zero x).toLinearEquiv _

/-- **Rank-nullity for the orbit distribution.** At every `x : M`,
`dim (orbitDistribution x) + dim (isotropy x) = dim E`. -/
theorem finrank_orbitDistribution_add_finrank_isotropy [CompleteSpace E] [FiniteDimensional ℝ E]
    [LieGroup I ∞ G] [CompleteSpace E'] [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M] (x : M) :
    Module.finrank ℝ (orbitDistribution I I' G x) +
        Module.finrank ℝ
          ((TauCeti.InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule =
      Module.finrank ℝ E := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
    (tangentSpaceCastModel I (1 : G)).symm.toLinearEquiv.finiteDimensional
  rw [orbitDistribution_eq_orbitTangent]
  have h1 :=
    (TauCeti.InfinitesimalAction.fundamental I G I' M).finrank_orbitTangent_add_finrank_isotropy x
  let eIso : (TauCeti.InfinitesimalAction.fundamental I G I' M).isotropy x ≃ₗ[ℝ]
      ((TauCeti.InfinitesimalAction.fundamental I G I' M).isotropy x).toSubmodule :=
    { toFun := fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hξ⟩
      invFun := fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hξ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h2 : Module.finrank ℝ (GroupLieAlgebra I G) = Module.finrank ℝ E :=
    (tangentSpaceCastModel I (1 : G)).toLinearEquiv.finrank_eq
  rw [← eIso.finrank_eq, h1, h2]

end OrbitDistributionReal

section OrbitMapRange

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [ContMDiffMul I 1 G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  [ContMDiffSMul I I' 1 G M]

private def mulRightDiffeomorph (g : G) : G ≃ₘ^1⟮I, I⟯ G where
  toEquiv := Equiv.mulRight g
  contMDiff_toFun := contMDiff_mul_right
  contMDiff_invFun := contMDiff_mul_right

omit [ContMDiffSMul I I' 1 G M] in
/-- For every `g : G` and `x : M`, the range of the differential of `h ↦ h • x` at `g` equals
`MulAction.orbitDistribution I I' G (g • x)`. -/
theorem range_mfderiv_smul_const_eq_orbitDistribution (g : G) (x : M) :
    LinearMap.range (mfderiv I I' (fun h : G ↦ h • x) g).toLinearMap =
      orbitDistribution I I' G (g • x) := by
  let R : G ≃ₘ^1⟮I, I⟯ G := mulRightDiffeomorph g⁻¹
  have hcomp : (fun h : G ↦ h • x) = (fun k : G ↦ k • (g • x)) ∘ R := by
    ext h
    change h • x = (h * g⁻¹) • (g • x)
    rw [mul_smul, inv_smul_smul]
  have hRg : R g = 1 := mul_inv_cancel g
  have hR_rng := Diffeomorph.range_mfderiv_comp_diffeomorph (K := I') R one_ne_zero
    (fun k : G ↦ k • (g • x)) g
  have hmem (v : E') :
      v ∈ LinearMap.range (mfderiv I I' (fun h : G ↦ h • x) g).toLinearMap ↔
        v ∈ LinearMap.range (mfderiv I I' (fun k : G ↦ k • (g • x)) 1).toLinearMap := by
    have h1 : ∀ (f₁ f₂ : G → M), f₁ = f₂ →
        (v ∈ LinearMap.range (mfderiv I I' f₁ g).toLinearMap ↔
          v ∈ LinearMap.range (mfderiv I I' f₂ g).toLinearMap) := by
      rintro _ _ rfl
      rfl
    have h2 : ∀ (k₁ k₂ : G), k₁ = k₂ →
        (v ∈ LinearMap.range (mfderiv I I' (fun k : G ↦ k • (g • x)) k₁).toLinearMap ↔
          v ∈ LinearMap.range (mfderiv I I' (fun k : G ↦ k • (g • x)) k₂).toLinearMap) := by
      rintro _ _ rfl
      rfl
    have hmid :
        v ∈ LinearMap.range (mfderiv I I' ((fun k : G ↦ k • (g • x)) ∘ R) g).toLinearMap ↔
          v ∈ LinearMap.range (mfderiv I I' (fun k : G ↦ k • (g • x)) (R g)).toLinearMap := by
      rw [hR_rng]
    exact (h1 _ _ hcomp).trans (hmid.trans (h2 _ _ hRg))
  ext v
  refine (hmem v).trans ?_
  simp only [mem_orbitDistribution_iff, TauCeti.fundamentalVectorField_apply]
  exact ⟨fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hξ⟩, fun ⟨ξ, hξ⟩ ↦ ⟨ξ, hξ⟩⟩

/-- Applying the equivariant rank theorem to the orbit map `g ↦ g • x₀` shows that the rank of
`mfderiv I I' (fun g : G ↦ g • x₀) g` is independent of `g : G` and equals
`Module.finrank 𝕜 (orbitDistribution I I' G x₀)`. -/
theorem constant_finrank_mfderiv_smul_const (x₀ : M) (g : G) :
    Module.finrank 𝕜 (LinearMap.range (mfderiv I I' (fun h : G ↦ h • x₀) g).toLinearMap) =
      Module.finrank 𝕜 (orbitDistribution I I' G x₀) := by
  have heq : ∀ (k h : G), (k • h) • x₀ = k • (h • x₀) := fun k h ↦ mul_smul k h x₀
  have hrank := finrank_range_mfderiv_smul (I := I) (I' := I) (J' := I') (M := G) (N := M)
    (f := fun h : G ↦ h • x₀) heq g 1
  rw [smul_eq_mul, mul_one] at hrank
  have h1 := congrArg (fun S : Submodule 𝕜 (TangentSpace I' ((1 : G) • x₀)) ↦ Module.finrank 𝕜 S)
    (range_mfderiv_smul_const_eq_orbitDistribution (I := I) (I' := I') (G := G) (1 : G) x₀)
  have h2 := congrArg (fun y : M ↦ Module.finrank 𝕜 (orbitDistribution I I' G y)) (one_smul G x₀)
  exact hrank.trans (h1.trans h2)

end OrbitMapRange

/-! ### 3. Regularity, Involutivity, Frobenius Integrability, and Tangent Immersions -/

section FreeDistribution

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [T2Space M]

omit [I.Boundaryless] in
private theorem injective_orbitInfinitesimalLinearMap_of_stabilizer_eq_bot {x : M}
    (hx : stabilizer G x = ⊥) :
    Function.Injective (TauCeti.orbitInfinitesimalLinearMap I I' (G := G) x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : DiscreteTopology (stabilizer G x) := by
    have : Subsingleton (stabilizer G x) := by
      rw [hx]
      infer_instance
    exact Subsingleton.discreteTopology
  have hiso : (TauCeti.InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥ :=
    (TauCeti.Lie.discreteTopology_stabilizer_iff_isotropy_eq_bot (I := I) (I' := I')
      (G := G) (M := M) (x := x)).mp inferInstance
  exact (TauCeti.orbitInfinitesimalLinearMap_injective_iff_isotropy_eq_bot I I' (G := G) x).mpr hiso

omit [I.Boundaryless] in
/-- At a point with trivial stabilizer, `MulAction.orbitDistribution` has full dimension
`Module.finrank ℝ E`. -/
theorem finrank_orbitDistribution_eq_of_stabilizer_eq_bot {x : M} (hx : stabilizer G x = ⊥) :
    Module.finrank ℝ (orbitDistribution I I' G x) = Module.finrank ℝ E := by
  rw [orbitDistribution_apply,
    LinearMap.finrank_range_of_inj (injective_orbitInfinitesimalLinearMap_of_stabilizer_eq_bot hx)]
  exact (tangentSpaceCastModel I (1 : G)).toLinearEquiv.finrank_eq

omit [I.Boundaryless] in
/-- For a free smooth Lie group action, the fundamental vector fields of any basis `b` of
`GroupLieAlgebra I G` form a global `C^∞` frame for `MulAction.orbitDistribution`. -/
theorem isDistributionFrameOn_orbitDistribution_of_free
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) {ι : Type*}
    (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) :
    TauCeti.IsDistributionFrameOn I' ∞ (orbitDistribution I I' G (M := M))
      (fun i ↦ TauCeti.fundamentalVectorField (I := I) (M := M) I' (b i)) Set.univ := by
  have : IsManifold I 1 G := .of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  refine ⟨fun i ↦ ?_, fun {x} _ ↦ ?_, fun {x} _ ↦ ?_⟩
  · exact (TauCeti.contMDiff_fundamentalVectorField (I := I) (I' := I') (M := M)
      (m := ∞) (n := ∞) (by simp) (b i)).contMDiffOn
  · have hx : stabilizer G x = ⊥ :=
      (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ hfree g x (mem_stabilizer_iff.mp hg)
    have hinj := injective_orbitInfinitesimalLinearMap_of_stabilizer_eq_bot (I := I) (I' := I') hx
    have hcomp : (fun i ↦ TauCeti.fundamentalVectorField (I := I) (M := M) I' (b i) x) =
        (TauCeti.orbitInfinitesimalLinearMap I I' (G := G) x) ∘ b := rfl
    rw [hcomp]
    exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj)
  · have hrange :
        (Set.range fun i ↦ TauCeti.fundamentalVectorField (I := I) (M := M) I' (b i) x) =
          TauCeti.orbitInfinitesimalLinearMap I I' (G := G) x '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [hrange, Submodule.span_image, b.span_eq, Submodule.map_top, orbitDistribution_apply]

omit [I.Boundaryless] in
/-- For a free smooth Lie group action, `MulAction.orbitDistribution` is a `C^∞` distribution of
constant rank `Module.finrank ℝ E`. -/
theorem isContMDiffDistribution_orbitDistribution_of_free
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) :
    TauCeti.IsContMDiffDistribution I' ∞ (Module.finrank ℝ E)
      (orbitDistribution I I' G (M := M)) := by
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (GroupLieAlgebra I G) :=
    (Module.finBasis ℝ E).map (tangentSpaceCastModel I (1 : G)).symm.toLinearEquiv
  exact (isDistributionFrameOn_orbitDistribution_of_free (M := M) hfree b).isContMDiffDistribution

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [I.Boundaryless] [I'.Boundaryless]
  [T2Space M] in
/-- **Closure under Lie bracket for all actions.** For any smooth Lie group action (without
assuming freeness), the Lie bracket of two fundamental vector fields is tangent to
`MulAction.orbitDistribution` everywhere. -/
theorem mlieBracket_fundamentalVectorField_mem_orbitDistribution
    [CompleteSpace E] [CompleteSpace E'] (ξ η : GroupLieAlgebra I G) (x : M) :
    VectorField.mlieBracket I' (TauCeti.fundamentalVectorField (I := I) (M := M) I' ξ)
        (TauCeti.fundamentalVectorField (I := I) (M := M) I' η) x ∈
      orbitDistribution I I' G x := by
  have h2 : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I' (minSmoothness ℝ 2) M := .of_le h2
  have : ContMDiffSMul I I' (minSmoothness ℝ 2) G M := ContMDiffSMul.of_le (M := M) h2
  rw [TauCeti.mlieBracket_fundamentalVectorField (I := I) (I' := I') (M := M) ξ η, Pi.neg_apply]
  exact (orbitDistribution I I' G x).neg_mem
    (fundamentalVectorField_mem_orbitDistribution I I' G ⁅ξ, η⁆ x)

omit [I.Boundaryless] in
/-- **Involutivity of the orbit distribution of a free action.** Under a free smooth Lie group
action, `MulAction.orbitDistribution` is an involutive distribution, proved via vanishing of its
Levi form (`TauCeti.isInvolutiveDistribution_iff_distributionLeviForm_eq_zero`). -/
theorem isInvolutiveDistribution_orbitDistribution_of_free
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) :
    TauCeti.IsInvolutiveDistribution I' (orbitDistribution I I' G (M := M)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : IsManifold I' 2 M := .of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have : IsManifold I' 1 M := .of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have : IsManifold I 1 G := .of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hD := isContMDiffDistribution_orbitDistribution_of_free (I := I) (I' := I') (G := G)
    (M := M) hfree
  refine (TauCeti.isInvolutiveDistribution_iff_distributionLeviForm_eq_zero hD (by simp)).mpr
    fun x ↦ ?_
  ext u v
  obtain ⟨ξ, hξ⟩ := (mem_orbitDistribution_iff I I' G).mp u.2
  obtain ⟨η, hη⟩ := (mem_orbitDistribution_iff I I' G).mp v.2
  let V : Π y : M, TangentSpace I' y := TauCeti.fundamentalVectorField (I := I) (M := M) I' ξ
  let W : Π y : M, TangentSpace I' y := TauCeti.fundamentalVectorField (I := I) (M := M) I' η
  have hV : MDiffAt (T% V) x :=
    (TauCeti.contMDiff_fundamentalVectorField (I := I) (I' := I') (M := M) (m := ∞) (n := ∞)
      (by simp) ξ x).mdifferentiableAt (by simp)
  have hW : MDiffAt (T% W) x :=
    (TauCeti.contMDiff_fundamentalVectorField (I := I) (I' := I') (M := M) (m := ∞) (n := ∞)
      (by simp) η x).mdifferentiableAt (by simp)
  have hVD : ∀ᶠ y in 𝓝 x, V y ∈ orbitDistribution I I' G y :=
    Filter.Eventually.of_forall fun y ↦ fundamentalVectorField_mem_orbitDistribution I I' G ξ y
  have hWD : ∀ᶠ y in 𝓝 x, W y ∈ orbitDistribution I I' G y :=
    Filter.Eventually.of_forall fun y ↦ fundamentalVectorField_mem_orbitDistribution I I' G η y
  have hzero := (TauCeti.distributionLeviForm_apply_eq_zero_iff hD (by simp) hV hW hVD hWD).mpr
    (mlieBracket_fundamentalVectorField_mem_orbitDistribution ξ η x)
  have hu : (⟨V x, hVD.self_of_nhds⟩ : orbitDistribution I I' G x) = u := Subtype.ext hξ
  have hv : (⟨W x, hWD.self_of_nhds⟩ : orbitDistribution I I' G x) = v := Subtype.ext hη
  rw [hu, hv] at hzero
  simpa only [LinearMap.zero_apply] using hzero

omit [I.Boundaryless] in
/-- **Frobenius integrability of the orbit distribution.** For a free smooth action of a
finite-dimensional real Lie group on a boundaryless Hausdorff manifold, every point `x : M` lies on
a `(Module.finrank ℝ E)`-dimensional `C^∞` integral manifold of `MulAction.orbitDistribution`. -/
theorem exists_integralManifold_orbitDistribution_of_free
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) (x : M) :
    ∃ N : TauCeti.IntegralManifold (I := I') ∞ (orbitDistribution I I' G) (Module.finrank ℝ E),
      ∃ y : N.carrier, N.map y = x := by
  have : IsManifold I' 1 M := .of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hinv := isInvolutiveDistribution_orbitDistribution_of_free (I := I) (I' := I') (G := G)
    (M := M) hfree
  have hD := isContMDiffDistribution_orbitDistribution_of_free (I := I) (I' := I') (G := G)
    (M := M) hfree
  obtain ⟨W, _, U, u, f, hW, -, -, hfu, -, -, -, hf⟩ :=
    hinv.exists_isIntegralManifold (m := ⊤) le_top (r := ∞) (by simp) hD x
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =
      Module.finrank ℝ W := by
    rw [finrank_euclideanSpace_fin, hW]
  let eW : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] W :=
    (LinearEquiv.ofFinrankEq _ _ hdim).toContinuousLinearEquiv
  let V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    ⟨eW ⁻¹' (U : Set W), U.isOpen.preimage eW.continuous⟩
  have hembU := Manifold.IsSmoothEmbedding.of_opens (I := 𝓘(ℝ, W)) (n := ∞) U
  have hembV := Manifold.IsSmoothEmbedding.of_opens
    (I := 𝓡 (Module.finrank ℝ E)) (n := ∞) V
  let Φ : V ≃ₘ^∞⟮𝓡 (Module.finrank ℝ E), 𝓘(ℝ, W)⟯ U :=
    { toFun := fun v ↦ ⟨eW v.1, v.2⟩
      invFun := fun w ↦ ⟨eW.symm w.1, by simp [V]⟩
      left_inv := fun v ↦ Subtype.ext (eW.symm_apply_apply v.1)
      right_inv := fun w ↦ Subtype.ext (eW.apply_symm_apply w.1)
      contMDiff_toFun := hembU.contMDiff_iff_comp.mpr
        (eW.contDiff.contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := hembV.contMDiff_iff_comp.mpr
        (eW.symm.contDiff.contMDiff.comp contMDiff_subtype_val) }
  let eU : ULift V ≃ₜ V := Homeomorph.ulift
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (ULift V) :=
    eU.pullbackChartedSpace (H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  have _ : IsManifold (𝓡 (Module.finrank ℝ E)) ∞ (ULift V) :=
    eU.pullback_isManifold (𝓡 (Module.finrank ℝ E)) ∞
  let Ψ : ULift V ≃ₘ^∞⟮𝓡 (Module.finrank ℝ E), 𝓘(ℝ, W)⟯ U :=
    (eU.pullbackDiffeomorph (𝓡 (Module.finrank ℝ E)) ∞).trans Φ
  let _ : Nonempty (ULift V) := ⟨ULift.up (Φ.symm u)⟩
  have hf_imm : Manifold.IsImmersion 𝓘(ℝ, W) I' ∞ f := hf.isImmersion
  have himm_comp : Manifold.IsImmersion (𝓡 (Module.finrank ℝ E)) I' ∞ (f ∘ Ψ) := by
    refine (hf.contMDiff.comp Ψ.contMDiff).isImmersion_of_injective_mfderiv (by simp) fun y ↦ ?_
    rw [Ψ.mfderiv_comp_diffeomorph (by simp) f y]
    exact (hf_imm.mfderiv_injective (by simp) (Ψ y)).comp
      (Ψ.isInvertible_mfderiv (by simp)).injective
  let N : TauCeti.IntegralManifold (I := I') ∞ (orbitDistribution I I' G) (Module.finrank ℝ E) :=
    { carrier := ULift V
      map := f ∘ Ψ
      isImmersion := himm_comp
      range_mfderiv := fun y ↦ by
        rw [Diffeomorph.range_mfderiv_comp_diffeomorph Ψ (by simp) f y]
        exact hf.range_mfderiv (Ψ y) }
  refine ⟨N, ULift.up (Φ.symm u), ?_⟩
  change f (Φ ((eU.pullbackDiffeomorph (𝓡 (Module.finrank ℝ E)) ∞) (ULift.up (Φ.symm u)))) = x
  rw [Homeomorph.coe_pullbackDiffeomorph]
  change f (Φ (Φ.symm u)) = x
  rw [Φ.apply_symm_apply, hfu]

end FreeDistribution

section EmbeddedOrbitIntegral

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M] [ProperSMul G M]

/-- **Embedded orbits are integral manifolds of the orbit distribution.** For a smooth, free,
proper action of `G` on `M`, the embedded orbit `orbit G x` (with its embedded manifold structure)
makes `(Subtype.val : orbit G x → M)` a `C^∞` integral manifold of
`MulAction.orbitDistribution`. -/
theorem isIntegralManifold_orbit_of_free_proper
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) (x : M)
    [ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) (orbit G x)]
    (hval : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I' ∞
      (Subtype.val : orbit G x → M)) :
    TauCeti.IsIntegralManifold 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
      (orbitDistribution I I' G) (Subtype.val : orbit G x → M) := by
  classical
  have hinj : Function.Injective (fun g : G ↦ g • x) := fun g₁ g₂ hg ↦ by
    dsimp only at hg
    have h1 : (g₂⁻¹ * g₁) • x = x := by rw [mul_smul, hg, inv_smul_smul]
    exact (inv_mul_eq_one.mp (hfree (g₂⁻¹ * g₁) x h1)).symm
  let φ : G ≃ orbit G x :=
    { toFun := fun g ↦ ⟨g • x, mem_orbit_iff.mpr ⟨g, rfl⟩⟩
      invFun := fun y ↦ Classical.choose (mem_orbit_iff.mp y.2)
      left_inv := fun g ↦
        hinj (Classical.choose_spec (mem_orbit_iff.mp (mem_orbit_iff.mpr ⟨g, rfl⟩)))
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (mem_orbit_iff.mp y.2)) }
  have hθ := isSmoothEmbedding_smul_const_of_free_proper (I := I) (I' := I') hfree x
  have hval_comp : (Subtype.val : orbit G x → M) ∘ φ = fun g : G ↦ g • x := rfl
  have hθ_comp : (fun g : G ↦ g • x) ∘ φ.symm = (Subtype.val : orbit G x → M) := by
    ext y
    exact congrArg Subtype.val (φ.apply_symm_apply y)
  let Φ : G ≃ₘ^∞⟮I, 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)⟯ orbit G x :=
    { toEquiv := φ
      contMDiff_toFun := hval.contMDiff_iff_comp.mpr (hval_comp ▸ hθ.contMDiff)
      contMDiff_invFun := hθ.contMDiff_iff_comp.mpr (hθ_comp ▸ hval.contMDiff) }
  rw [TauCeti.isIntegralManifold_iff]
  refine ⟨⟨⟨x, mem_orbit_self x⟩⟩, hval.isImmersion, fun y ↦ ?_⟩
  have hval_eq : (Subtype.val : orbit G x → M) = (fun g : G ↦ g • x) ∘ Φ.symm := hθ_comp.symm
  rw [hval_eq, Diffeomorph.range_mfderiv_comp_diffeomorph Φ.symm (by simp) (fun g : G ↦ g • x) y,
    range_mfderiv_smul_const_eq_orbitDistribution]
  rfl

/-- **Existence of the embedded integral-manifold structure on every orbit.** Under a smooth, free,
proper Lie group action, every orbit `orbit G x` admits a smooth manifold structure making its
inclusion an embedded `C^∞` integral manifold of `MulAction.orbitDistribution`. -/
theorem exists_integralManifold_orbit_of_free_proper
    (hfree : ∀ (g : G) (y : M), g • y = y → g = 1) (x : M) :
    ∃ C : ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) (orbit G x),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞ (orbit G x) ∧
        Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) I' ∞
          (Subtype.val : orbit G x → M) ∧
        TauCeti.IsIntegralManifold 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
          (orbitDistribution I I' G) (Subtype.val : orbit G x → M) ∧
        ∃ Φ : G ≃ₘ^∞⟮I, 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ)⟯ orbit G x,
          ∀ g : G, Φ g = ⟨g • x, mem_orbit_iff.mpr ⟨g, rfl⟩⟩ := by
  obtain ⟨C, hman, hval, Φ, hΦ⟩ :=
    exists_diffeomorph_orbit_of_free_proper (I := I) (I' := I') hfree x
  let _ := C
  exact ⟨C, hman, hval, isIntegralManifold_orbit_of_free_proper hfree x hval, Φ, hΦ⟩

end EmbeddedOrbitIntegral

section NonFreeLocalOrbitImmersion

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]

omit [I.Boundaryless] in
/-- **Local tangent orbit immersion for arbitrary (non-free) smooth actions.** For any smooth Lie
group action of `G` on `M` (not necessarily free) and any `x : M`, letting
`d := Module.finrank ℝ (orbitDistribution I I' G x)`, there exist an open neighborhood `U` of `0`
in `Fin d → ℝ` and a `C^∞` immersion `φ : U → M` sending `⟨0, h0⟩ ↦ x` whose image lies in
`orbit G x` and whose differential at `⟨0, h0⟩` has range `orbitDistribution I I' G x`. -/
theorem exists_immersedSubmanifold_tangent_to_orbitDistribution (x : M) :
    let d := Module.finrank ℝ (orbitDistribution I I' G x)
    ∃ (U : TopologicalSpace.Opens (Fin d → ℝ)) (h0 : (0 : Fin d → ℝ) ∈ U) (φ : U → M),
      Manifold.IsImmersion 𝓘(ℝ, Fin d → ℝ) I' ∞ φ ∧
        φ ⟨0, h0⟩ = x ∧
        (∀ u : U, φ u ∈ orbit G x) ∧
        LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) I' φ ⟨0, h0⟩).toLinearMap =
          orbitDistribution I I' G x := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : CompleteSpace E' := FiniteDimensional.completeSpace ℝ E'
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : BoundarylessManifold I G := ContMDiffMul.boundarylessManifold
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) :=
    (tangentSpaceCastModel I (1 : G)).symm.toLinearEquiv.finiteDimensional
  let d := Module.finrank ℝ (orbitDistribution I I' G x)
  let evalX : GroupLieAlgebra I G →ₗ[ℝ] TangentSpace I' x :=
    TauCeti.orbitInfinitesimalLinearMap I I' (G := G) x
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl (LinearMap.ker evalX)
  have heval_injW : Function.Injective (evalX.comp W.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, Submodule.eq_bot_iff]
    rintro ⟨w, hw⟩ hmem
    have hw_ker : w ∈ LinearMap.ker evalX := hmem
    exact Subtype.ext (Submodule.disjoint_def.mp hKW.disjoint w hw_ker hw)
  have heval_rangeW : LinearMap.range (evalX.comp W.subtype) = orbitDistribution I I' G x := by
    rw [LinearMap.range_comp, Submodule.range_subtype, orbitDistribution_apply]
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_range]
    constructor
    · rintro ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩
    · rintro ⟨ξ, rfl⟩
      have hsum : ξ ∈ LinearMap.ker evalX ⊔ W := hKW.codisjoint.eq_top ▸ Submodule.mem_top
      obtain ⟨k, hk, w, hw, hkw⟩ := Submodule.mem_sup.mp hsum
      refine ⟨w, hw, ?_⟩
      have hk0 : evalX k = 0 := hk
      rw [← hkw, map_add, hk0, zero_add]
  let eOrbit : W ≃ₗ[ℝ] orbitDistribution I I' G x :=
    LinearEquiv.ofInjective (evalX.comp W.subtype) heval_injW |>.trans
      (LinearEquiv.ofEq _ _ heval_rangeW)
  have hdim : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ W := by
    rw [Module.finrank_fin_fun, eOrbit.finrank_eq]
  let eW : (Fin d → ℝ) ≃L[ℝ] W :=
    (LinearEquiv.ofFinrankEq (Fin d → ℝ) W hdim).toContinuousLinearEquiv
  let L : (Fin d → ℝ) →L[ℝ] GroupLieAlgebra I G := W.subtypeL.comp eW.toContinuousLinearMap
  have hL_inj : Function.Injective L := W.subtype_injective.comp eW.injective
  have hL_range : LinearMap.range (L : (Fin d → ℝ) →ₗ[ℝ] GroupLieAlgebra I G) = W := by
    change LinearMap.range (W.subtype.comp eW.toLinearEquiv.toLinearMap) = W
    rw [LinearMap.range_comp, eW.toLinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  let ψ : (Fin d → ℝ) → M := fun u ↦ mulInvariantExp (I := I) (L u) • x
  have hψ_smooth : ContMDiff 𝓘(ℝ, Fin d → ℝ) I' ∞ ψ := by
    let L_E : (Fin d → ℝ) →L[ℝ] E :=
      (tangentSpaceCastModel I (1 : G)).toContinuousLinearMap.comp L
    have hexp : ContMDiff 𝓘(ℝ, Fin d → ℝ) I ∞
        (fun u ↦ mulInvariantExp (I := I) (L u)) :=
      (contMDiff_mulInvariantExp (I := I) (G := G).comp L_E.contDiff.contMDiff).congr
        fun _ ↦ rfl
    exact (contMDiff_smul (I := I) (I' := I')).comp (hexp.prodMk contMDiff_const)
  have hψ_deriv (u : Fin d → ℝ) :
      mfderiv 𝓘(ℝ, Fin d → ℝ) I' ψ 0 u = evalX (L u) := by
    have hcurve :=
      TauCeti.isMIntegralCurve_mulInvariantExp_smul_smul (I := I) (I' := I') (L u) x 0
    have hfun : (fun t : ℝ ↦ ψ (t • u)) =
        fun t : ℝ ↦ mulInvariantExp (I := I) (t • L u) • x := by
      funext t
      simp only [ψ, map_smul]
    have hψ_mdiff : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) I' ψ 0 :=
      hψ_smooth.contMDiffAt.mdifferentiableAt (by simp)
    have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℝ) (fun t : ℝ ↦ t • u) 0
        (ContinuousLinearMap.toSpanSingleton ℝ u) := by
      have hf : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const u
      exact hf.hasFDerivAt.hasMFDerivAt
    have h1 : (mfderiv 𝓘(ℝ, ℝ) I' (fun t : ℝ ↦ ψ (t • u)) 0 (1 : ℝ) : E') =
        (mfderiv 𝓘(ℝ, Fin d → ℝ) I' ψ 0 u : E') := by
      have hcomp := mfderiv_comp_apply_of_eq (0 : ℝ) hψ_mdiff hline.mdifferentiableAt
        (zero_smul ℝ u) ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      change (mfderiv 𝓘(ℝ, ℝ) I' (fun t : ℝ ↦ ψ (t • u)) 0 (1 : ℝ) : E') =
          (mfderiv 𝓘(ℝ, Fin d → ℝ) I' ψ 0
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℝ) (fun t : ℝ ↦ t • u) 0 (1 : ℝ)) : E') at hcomp
      have hline_apply :
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℝ) (fun t : ℝ ↦ t • u) 0 (1 : ℝ) : Fin d → ℝ) = u := by
        have hl := DFunLike.congr_fun hline.mfderiv ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
        exact hl.trans (one_smul ℝ u)
      exact hcomp.trans
        (congrArg (fun w : Fin d → ℝ ↦ (mfderiv 𝓘(ℝ, Fin d → ℝ) I' ψ 0 w : E')) hline_apply)
    have h2 : (mfderiv 𝓘(ℝ, ℝ) I'
        (fun t : ℝ ↦ mulInvariantExp (I := I) (t • L u) • x) 0 (1 : ℝ) : E') = evalX (L u) := by
      have heq := DFunLike.congr_fun hcurve.mfderiv ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ))
      have hfvf : ∀ y : M, y = x →
          (TauCeti.fundamentalVectorField (I := I) (M := M) I' (L u) y : E') = evalX (L u) := by
        rintro _ rfl
        rfl
      have hy0 : mulInvariantExp (I := I) ((0 : ℝ) • L u) • x = x := by
        simp [zero_smul, mulInvariantExp_zero, one_smul]
      exact heq.trans ((one_smul ℝ _).trans (hfvf _ hy0))
    have hcongr : ∀ (f₁ f₂ : ℝ → M), f₁ = f₂ →
        (mfderiv 𝓘(ℝ, ℝ) I' f₁ 0 (1 : ℝ) : E') = (mfderiv 𝓘(ℝ, ℝ) I' f₂ 0 (1 : ℝ) : E') := by
      rintro _ _ rfl
      rfl
    exact h1.symm.trans ((hcongr _ _ hfun).trans h2)
  have hψ_inj0 : Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I' ψ 0) := by
    intro u v huv
    have huv' : evalX (L u) = evalX (L v) := by
      rw [← hψ_deriv u, ← hψ_deriv v]
      exact huv
    have hsub : L u - L v ∈ LinearMap.ker evalX := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact huv'
    have hWmem : L u - L v ∈ W := W.sub_mem (hL_range ▸ LinearMap.mem_range_self _ u)
      (hL_range ▸ LinearMap.mem_range_self _ v)
    have h0 : L u - L v = 0 := Submodule.disjoint_def.mp hKW.disjoint _ hsub hWmem
    exact hL_inj (sub_eq_zero.mp h0)
  have hψ_range0 :
      LinearMap.range (mfderiv 𝓘(ℝ, Fin d → ℝ) I' ψ 0).toLinearMap =
        orbitDistribution I I' G x := by
    rw [← heval_rangeW]
    ext (v : E')
    change (∃ u : Fin d → ℝ, (mfderiv 𝓘(ℝ, Fin d → ℝ) I' ψ 0 u : E') = v) ↔
      (∃ w : W, (evalX w.1 : E') = v)
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨L u, hL_range ▸ LinearMap.mem_range_self _ u⟩, (hψ_deriv u).symm⟩
    · rintro ⟨w, rfl⟩
      have hw_mem : w.1 ∈ LinearMap.range (L : (Fin d → ℝ) →ₗ[ℝ] GroupLieAlgebra I G) := by
        rw [hL_range]
        exact w.2
      obtain ⟨u, hu⟩ := hw_mem
      have hu' : L u = w.1 := hu
      exact ⟨u, (hψ_deriv u).trans (congrArg evalX hu')⟩
  have himm0 : Manifold.IsImmersionAt 𝓘(ℝ, Fin d → ℝ) I' ∞ ψ 0 :=
    (hψ_smooth.contMDiffOn.isImmersionAt_iff_injective_mfderiv isOpen_univ (Set.mem_univ 0)
      (by simp)).mpr hψ_inj0
  let U : TopologicalSpace.Opens (Fin d → ℝ) :=
    ⟨{u | Manifold.IsImmersionAt 𝓘(ℝ, Fin d → ℝ) I' ∞ ψ u}, IsOpen.isImmersionAt⟩
  have h0 : (0 : Fin d → ℝ) ∈ U := himm0
  let φ : U → M := ψ ∘ Subtype.val
  have hφ_smooth : ContMDiff 𝓘(ℝ, Fin d → ℝ) I' ∞ φ := hψ_smooth.comp contMDiff_subtype_val
  have hφ_imm : Manifold.IsImmersion 𝓘(ℝ, Fin d → ℝ) I' ∞ φ := by
    refine hφ_smooth.isImmersion_of_injective_mfderiv (by simp) fun u ↦ ?_
    have hinj_u : Function.Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I' ψ u.1) :=
      u.2.mfderiv_injective (by simp)
    intro a b hab
    apply hinj_u
    rw [TauCeti.Manifold.mfderiv_comp_subtype_val_apply,
      TauCeti.Manifold.mfderiv_comp_subtype_val_apply] at hab
    exact hab
  refine ⟨U, h0, φ, hφ_imm, ?_, fun u ↦ mem_orbit_iff.mpr ⟨_, rfl⟩, ?_⟩
  · simp [φ, ψ, mulInvariantExp_zero]
  · rw [TauCeti.Manifold.range_mfderiv_comp_subtype_val ⟨0, h0⟩]
    exact hψ_range0

end NonFreeLocalOrbitImmersion

end MulAction
