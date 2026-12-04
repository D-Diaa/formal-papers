module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.LorentzStructure
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RiemannianCovering
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# Killing–Hopf Universal Covering and Discrete Torsion-Free Holonomy in `O⁺(n, 1)`

This module establishes the Cartan–Ambrose–Hicks / Killing–Hopf universal covering and holonomy
representation for complete connected boundaryless hyperbolic manifolds of arbitrary dimension:

1. **Developing map and Cartan–Ambrose–Hicks theorem** (`TauCeti.developingMap`,
   `TauCeti.isLocalRiemannianIsometry_developingMap`,
   `TauCeti.eq_of_isLocalRiemannianIsometry_eq_at_point`): for any complete boundaryless smooth
   Riemannian manifold `M` of constant sectional curvature `-1`, the map
   `exp_{q₀}^M ∘ L ∘ (exp_{p₀}^{ℍⁿ})⁻¹` is a global smooth local Riemannian isometry and covering
   map `UpperHalfSpace E' → M`, uniquely determined by its value and differential at `p₀`.
2. **Universal covering for arbitrary `[BoundarylessManifold I M]`**
   (`TauCeti.hyperbolicUniversalCover`): via `WithInteriorCharts`, every complete connected
   boundaryless hyperbolic manifold `(M, g)` admits a smooth local Riemannian isometry and
   surjective regular covering map `UpperHalfSpace E' → M` sending `upperHalfSpaceBasePoint` to
   `x₀`.
3. **Deck group and discrete torsion-free holonomy in `O⁺(n, 1)`** (`TauCeti.deckToIsom`,
   `TauCeti.deckToLorentz`, `TauCeti.holonomySubgroup`, `TauCeti.holonomyEquiv`): every deck
   transformation is a global hyperbolic isometry, producing a group isomorphism
   `π₁(M, x₀) ≃* Γ ≤ O⁺(WithLp 2 (E' × ℝ))` onto a discrete, closed, countable subgroup acting
   freely on `UpperHalfSpace E'`.

## Main declarations

- `TauCeti.linearIsometryEquivOfFinrank`.
- `TauCeti.developingMap`, `TauCeti.isLocalRiemannianIsometry_developingMap`,
  `TauCeti.eq_of_isLocalRiemannianIsometry_eq_at_point`,
  `TauCeti.exists_isom_comp_eq_of_isLocalRiemannianIsometry`.
- `TauCeti.hyperbolicUniversalCover`, `TauCeti.isLocalRiemannianIsometry_hyperbolicUniversalCover`,
  `TauCeti.isCoveringMap_hyperbolicUniversalCover`, `TauCeti.surjective_hyperbolicUniversalCover`,
  `TauCeti.isRegular_hyperbolicUniversalCover`.
- `TauCeti.deckToIsom`, `TauCeti.deckToLorentz`, `TauCeti.holonomySubgroup`,
  `TauCeti.deckEquivHolonomySubgroup`, `TauCeti.holonomyEquiv`,
  `TauCeti.holonomySubgroup_free_action`, `TauCeti.discreteTopology_holonomySubgroup`,
  `TauCeti.isClosed_holonomySubgroup`, `TauCeti.countable_holonomySubgroup`.
-/

@[expose] public section

noncomputable section

open Bundle Filter Manifold Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Pointwise

namespace TauCeti

/-! ### 0. Topological instances on `UpperHalfSpace` and linear isometry helper -/

section BasicInstances

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']

instance instSecondCountableTopologyUpperHalfSpace :
    SecondCountableTopology (UpperHalfSpace E') :=
  (upperHalfSpaceExpDiffeomorph (upperHalfSpaceBasePoint (E := E'))).toHomeomorph
    |>.symm.isEmbedding.secondCountableTopology

instance instLindelofSpaceUpperHalfSpace : LindelofSpace (UpperHalfSpace E') :=
  inferInstance

instance instLocallyCompactSpaceUpperHalfSpace : LocallyCompactSpace (UpperHalfSpace E') :=
  (upperHalfSpaceExpDiffeomorph (upperHalfSpaceBasePoint (E := E'))).toHomeomorph
    |>.symm.isClosedEmbedding.locallyCompactSpace

instance instSigmaCompactSpaceUpperHalfSpace : SigmaCompactSpace (UpperHalfSpace E') :=
  inferInstance

/-- Any two finite-dimensional real inner product spaces of equal dimension are linearly
isometric. -/
def linearIsometryEquivOfFinrank {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (hdim : Module.finrank ℝ V = Module.finrank ℝ W) :
    V ≃ₗᵢ[ℝ] W :=
  ((stdOrthonormalBasis ℝ V).repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim))).trans
    (stdOrthonormalBasis ℝ W).repr.symm

/-- A covering map from a nonempty space into a connected space is surjective. -/
theorem isCoveringMap_surjective_of_connectedSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] [ConnectedSpace Y] {f : X → Y} (hf : IsCoveringMap f) :
    Function.Surjective f := by
  have hopen : IsOpen (Set.range f) := hf.isOpenMap.isOpen_range
  have hclosed : IsClosed (Set.range f) := by
    rw [← isOpen_compl_iff]
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨_, t, hyt, htopen, _, H, _⟩ := hf y
    refine ⟨t, ?_, htopen, hyt⟩
    intro z hz hzr
    rcases hzr with ⟨x, rfl⟩
    exact hy ⟨((H ⟨x, hz⟩).2 : X), (H ⟨x, hz⟩).2.2⟩
  have hne : (Set.range f).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨f x, x, rfl⟩
  rw [← Set.range_eq_univ]
  exact IsClopen.eq_univ ⟨hclosed, hopen⟩ hne

end BasicInstances

/-! ### 1. Cartan–Ambrose–Hicks / Killing–Hopf Developing Map -/

section DevelopingMap

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

local notation "P" => WithLp 2 (E' × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- On a complete boundaryless smooth Riemannian manifold, `exp_q` is defined on the entire
tangent space. -/
theorem expDomain_eq_univ_of_complete [CompleteSpace M] (q₀ : M) :
    Manifold.expDomain I M q₀ = Set.univ :=
  ((Manifold.tfae_expDomain_eq_univ (I := I) q₀).out 3 1).mp ‹CompleteSpace M›

/-- On a complete boundaryless smooth Riemannian manifold, `exp_{q₀}` is smooth everywhere. -/
theorem contMDiff_riemannianExp_of_complete [CompleteSpace M] (q₀ : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I q₀) I ∞ (Manifold.riemannianExp I M q₀) := by
  rw [← contMDiffOn_univ, ← expDomain_eq_univ_of_complete (I := I) q₀]
  exact Manifold.contMDiffOn_riemannianExp (I := I) (M := M) q₀

/-- The **Cartan–Ambrose–Hicks developing map** `exp_{q₀}^M ∘ L ∘ (exp_{p₀}^{ℍⁿ})⁻¹` from
`UpperHalfSpace E'` to `M` associated to basepoints `p₀`, `q₀` and a linear isometry
`L : T_{p₀} ℍⁿ ≃ₗᵢ T_{q₀} M`. -/
def developingMap (p₀ : UpperHalfSpace E') (q₀ : M)
    (L : TangentSpace J p₀ ≃ₗᵢ[ℝ] TangentSpace I q₀) (q : UpperHalfSpace E') : M :=
  Manifold.riemannianExp I M q₀ (L ((upperHalfSpaceExpDiffeomorph p₀).symm q))

omit [IsRiemannianManifold I M] in
@[simp]
theorem developingMap_basePoint (p₀ : UpperHalfSpace E') (q₀ : M)
    (L : TangentSpace J p₀ ≃ₗᵢ[ℝ] TangentSpace I q₀) :
    developingMap p₀ q₀ L p₀ = q₀ := by
  simp [developingMap, Manifold.riemannianExp_zero]

theorem contMDiff_developingMap [CompleteSpace M] (p₀ : UpperHalfSpace E') (q₀ : M)
    (L : TangentSpace J p₀ ≃ₗᵢ[ℝ] TangentSpace I q₀) :
    ContMDiff J I ∞ (developingMap p₀ q₀ L) :=
  (contMDiff_riemannianExp_of_complete (I := I) q₀).comp
    (L.toContinuousLinearMap.contMDiff.comp (upperHalfSpaceExpDiffeomorph p₀).symm.contMDiff)

/-- Abstract `HasMFDerivAt` for a continuous linear map between normed spaces, preventing Lean
from unfolding `TangentSpace` to the ambient model space. -/
private theorem hasMFDerivAt_clm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (A : V →L[ℝ] W) (v : V) :
    HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, W) A v A :=
  A.hasFDerivAt.hasMFDerivAt

/-- An injective continuous linear map between equal-dimensional finite-dimensional normed spaces
is invertible as a continuous linear equivalence. -/
private theorem isInvertible_of_injective_of_finrank {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : V →L[ℝ] W) (hinj : Function.Injective A)
    (hrank : Module.finrank ℝ V = Module.finrank ℝ W) :
    ∃ e : V ≃L[ℝ] W, (e : V →L[ℝ] W) = A :=
  ⟨(LinearMap.linearEquivOfInjective A.toLinearMap hinj hrank).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun w ↦ LinearMap.linearEquivOfInjective_apply hinj hrank w⟩

theorem mfderiv_developingMap_basePoint [CompleteSpace M] (p₀ : UpperHalfSpace E') (q₀ : M)
    (L : TangentSpace J p₀ ≃ₗᵢ[ℝ] TangentSpace I q₀) :
    mfderiv J I (developingMap p₀ q₀ L) p₀ = L.toContinuousLinearMap := by
  let Φ := upperHalfSpaceExpDiffeomorph p₀
  have hΦs_val : Φ.symm p₀ = 0 := upperHalfSpaceExpDiffeomorph_symm_self p₀
  have hΦs : MDifferentiableAt J 𝓘(ℝ, TangentSpace J p₀) Φ.symm p₀ :=
    Φ.symm.contMDiff.mdifferentiableAt (by simp)
  have hΦ_eq : (Φ : TangentSpace J p₀ → UpperHalfSpace E') =
      Manifold.riemannianExp J (UpperHalfSpace E') p₀ :=
    funext (coe_upperHalfSpaceExpDiffeomorph p₀)
  have hΦ0 : HasMFDerivAt 𝓘(ℝ, TangentSpace J p₀) J Φ 0
      (ContinuousLinearMap.id ℝ (TangentSpace J p₀)) := by
    have hexp : HasMFDerivAt 𝓘(ℝ, TangentSpace J p₀) J
        (Manifold.riemannianExp J (UpperHalfSpace E') p₀) 0
        (ContinuousLinearMap.id ℝ (TangentSpace J p₀)) := by
      have hmd : MDifferentiableAt 𝓘(ℝ, TangentSpace J p₀) J
          (Manifold.riemannianExp J (UpperHalfSpace E') p₀) 0 := by
        rw [← hΦ_eq]; exact Φ.contMDiff.mdifferentiableAt (by simp)
      have hmf : mfderiv 𝓘(ℝ, TangentSpace J p₀) J
          (Manifold.riemannianExp J (UpperHalfSpace E') p₀) 0 =
          ContinuousLinearMap.id ℝ (TangentSpace J p₀) := by
        ext v; exact Manifold.mfderiv_riemannianExp_apply_zero (I := J) p₀ v
      simpa only [hmf] using hmd.hasMFDerivAt
    rwa [← hΦ_eq] at hexp
  have hΦs_deriv : mfderiv J 𝓘(ℝ, TangentSpace J p₀) Φ.symm p₀ =
      ContinuousLinearMap.id ℝ (TangentSpace J p₀) := by
    have hΦ0' : HasMFDerivAt 𝓘(ℝ, TangentSpace J p₀) J Φ (Φ.symm p₀)
        (ContinuousLinearMap.id ℝ (TangentSpace J p₀)) := by
      rw [hΦs_val]; exact hΦ0
    have hcomp := (hΦ0'.comp p₀ hΦs.hasMFDerivAt).mfderiv
    have hid : (Φ ∘ Φ.symm) = id := funext fun x ↦ Φ.apply_symm_apply x
    rw [hid, mfderiv_id] at hcomp
    ext v
    exact (DFunLike.congr_fun hcomp v).symm
  have h1 : HasMFDerivAt J 𝓘(ℝ, TangentSpace J p₀) Φ.symm p₀
      (ContinuousLinearMap.id ℝ (TangentSpace J p₀)) := by
    simpa only [hΦs_deriv] using hΦs.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, TangentSpace J p₀) 𝓘(ℝ, TangentSpace I q₀)
      L.toContinuousLinearMap (Φ.symm p₀) L.toContinuousLinearMap :=
    hasMFDerivAt_clm L.toContinuousLinearMap (Φ.symm p₀)
  have hexp0 : HasMFDerivAt 𝓘(ℝ, TangentSpace I q₀) I (Manifold.riemannianExp I M q₀) 0
      (ContinuousLinearMap.id ℝ (TangentSpace I q₀)) := by
    have hmd : MDifferentiableAt 𝓘(ℝ, TangentSpace I q₀) I (Manifold.riemannianExp I M q₀) 0 :=
      (contMDiff_riemannianExp_of_complete (I := I) q₀).mdifferentiableAt (by simp)
    have hmf : mfderiv 𝓘(ℝ, TangentSpace I q₀) I (Manifold.riemannianExp I M q₀) 0 =
        ContinuousLinearMap.id ℝ (TangentSpace I q₀) := by
      ext v
      exact Manifold.mfderiv_riemannianExp_apply_zero (I := I) q₀ v
    simpa only [hmf] using hmd.hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, TangentSpace I q₀) I (Manifold.riemannianExp I M q₀)
      (L.toContinuousLinearMap (Φ.symm p₀)) (ContinuousLinearMap.id ℝ (TangentSpace I q₀)) := by
    rw [hΦs_val, map_zero]; exact hexp0
  have hcomp := (h3.comp p₀ (h2.comp p₀ h1)).mfderiv
  exact hcomp.trans (by ext v; rfl)

/-- Orthogonal projection onto `ℝ ∙ v` commutes with any linear isometry equivalence `L`. -/
private theorem starProjection_span_linearIsometryEquiv {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (L : V ≃ₗᵢ[ℝ] W) (v w : V) :
    (Submodule.span ℝ {L v}).starProjection (L w) =
      L ((Submodule.span ℝ {v}).starProjection w) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := Submodule.span ℝ {L v}) ?_ ?_
  · have hmem := Submodule.starProjection_apply_mem (Submodule.span ℝ {v}) w
    rw [Submodule.mem_span_singleton] at hmem ⊢
    rcases hmem with ⟨c, hc⟩
    exact ⟨c, by rw [← map_smul, hc]⟩
  · intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [← map_sub, ← map_smul, LinearIsometryEquiv.inner_map_map]
    exact Submodule.inner_left_of_mem_orthogonal
      (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
      (Submodule.sub_starProjection_mem_orthogonal w)

/-- **Cartan–Ambrose–Hicks Theorem (constant curvature `-1`)**: when `M` is complete of constant
sectional curvature `-1`, `developingMap p₀ q₀ L : UpperHalfSpace E' → M` is a global smooth local
Riemannian isometry. -/
theorem isLocalRiemannianIsometry_developingMap [CompleteSpace M]
    (hcurv : (CovariantDerivative.leviCivitaConnection I M).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) (-1))
    (p₀ : UpperHalfSpace E') (q₀ : M)
    (L : TangentSpace J p₀ ≃ₗᵢ[ℝ] TangentSpace I q₀) :
    IsLocalRiemannianIsometry J I (developingMap p₀ q₀ L) := by
  let Φ := upperHalfSpaceExpDiffeomorph p₀
  have hcurvM := (CovariantDerivative.hasConstantSectionalCurvature_iff _ _ _).mp hcurv
  have hcurvH := (CovariantDerivative.hasConstantSectionalCurvature_iff _ _ _).mp
    (UpperHalfSpace.hasConstantSectionalCurvature (E := E'))
  have hdomM := expDomain_eq_univ_of_complete (I := I) q₀
  have hdomH := expDomain_upperHalfSpace_eq_univ p₀
  have hinner : ∀ q (u₁ u₂ : TangentSpace J q),
      ⟪mfderiv J I (developingMap p₀ q₀ L) q u₁,
        mfderiv J I (developingMap p₀ q₀ L) q u₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ := fun q u₁ u₂ ↦ by
    set v : TangentSpace J p₀ := Φ.symm q
    set w₁ : TangentSpace J p₀ := mfderiv J 𝓘(ℝ, TangentSpace J p₀) Φ.symm q u₁
    set w₂ : TangentSpace J p₀ := mfderiv J 𝓘(ℝ, TangentSpace J p₀) Φ.symm q u₂
    have hΦs : MDifferentiableAt J 𝓘(ℝ, TangentSpace J p₀) Φ.symm q :=
      Φ.symm.contMDiff.mdifferentiableAt (by simp)
    have hL : HasMFDerivAt 𝓘(ℝ, TangentSpace J p₀) 𝓘(ℝ, TangentSpace I q₀)
        L.toContinuousLinearMap v L.toContinuousLinearMap :=
      hasMFDerivAt_clm L.toContinuousLinearMap v
    have hexpM : MDifferentiableAt 𝓘(ℝ, TangentSpace I q₀) I (Manifold.riemannianExp I M q₀)
        (L v) :=
      (contMDiff_riemannianExp_of_complete (I := I) q₀).mdifferentiableAt (by simp)
    have hΦ_eq : (Φ : TangentSpace J p₀ → UpperHalfSpace E') =
        Manifold.riemannianExp J (UpperHalfSpace E') p₀ :=
      funext (coe_upperHalfSpaceExpDiffeomorph p₀)
    have hu_eq : ∀ u : TangentSpace J q,
        TotalSpace.mk' P (Manifold.riemannianExp J (UpperHalfSpace E') p₀ v)
          (mfderiv 𝓘(ℝ, TangentSpace J p₀) J (Manifold.riemannianExp J (UpperHalfSpace E') p₀) v
            (mfderiv J 𝓘(ℝ, TangentSpace J p₀) Φ.symm q u)) =
          TotalSpace.mk' P q u := fun u ↦ by
      have hc := mfderiv_comp_apply (I := J) (I' := 𝓘(ℝ, TangentSpace J p₀)) (I'' := J) q
        (Φ.contMDiff.mdifferentiableAt (by simp)) hΦs u
      have hid : (Φ ∘ Φ.symm) = id := funext fun x ↦ Φ.apply_symm_apply x
      rw [hid, mfderiv_id, ContinuousLinearMap.id_apply] at hc
      have h1 : TotalSpace.mk' P (Φ v)
          (mfderiv 𝓘(ℝ, TangentSpace J p₀) J Φ v (mfderiv J 𝓘(ℝ, TangentSpace J p₀) Φ.symm q u)) =
          TotalSpace.mk' P q u := by
        have hΦv : Φ v = q := Φ.apply_symm_apply q
        exact TotalSpace.ext hΦv (by
          have hval : mfderiv 𝓘(ℝ, TangentSpace J p₀) J Φ v
              (mfderiv J 𝓘(ℝ, TangentSpace J p₀) Φ.symm q u) =
              mfderiv 𝓘(ℝ, TangentSpace J p₀) J Φ (Φ.symm q)
                (mfderiv J 𝓘(ℝ, TangentSpace J p₀) Φ.symm q u) := rfl
          rw [hval, ← hc]
          exact HEq.rfl)
      rw [hΦ_eq] at h1
      exact h1
    have hdev_mf : mfderiv J I (developingMap p₀ q₀ L) q =
        (mfderiv 𝓘(ℝ, TangentSpace I q₀) I (Manifold.riemannianExp I M q₀) (L v)).comp
          (L.toContinuousLinearMap.comp (mfderiv J 𝓘(ℝ, TangentSpace J p₀) Φ.symm q)) :=
      (hexpM.hasMFDerivAt.comp q (hL.comp q hΦs.hasMFDerivAt)).mfderiv
    have hdev_eq : ∀ u : TangentSpace J q,
        mfderiv J I (developingMap p₀ q₀ L) q u =
          mfderiv 𝓘(ℝ, TangentSpace I q₀) I (Manifold.riemannianExp I M q₀) (L v)
            (L (mfderiv J 𝓘(ℝ, TangentSpace J p₀) Φ.symm q u)) := fun u ↦ by
      rw [hdev_mf]
      rfl
    rw [hdev_eq u₁, hdev_eq u₂]
    have hM := Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (I := I)
      (M := M) (p := q₀) (v := L v) (κ := -1) (hK := fun _ _ ↦ hcurvM _)
      (hv := by rw [hdomM]; trivial) (L w₁) (L w₂)
    have hH := Manifold.inner_mfderiv_riemannianExp_of_hasSectionalCurvatureAt (I := J)
      (M := UpperHalfSpace E') (p := p₀) (v := v) (κ := -1) (hK := fun _ _ ↦ hcurvH _)
      (hv := by rw [hdomH]; trivial) w₁ w₂
    change ⟪mfderiv 𝓘(ℝ, TangentSpace I q₀) I (Manifold.riemannianExp I M q₀) (L v) (L w₁),
      mfderiv 𝓘(ℝ, TangentSpace I q₀) I (Manifold.riemannianExp I M q₀) (L v) (L w₂)⟫_ℝ =
      ⟪u₁, u₂⟫_ℝ
    rw [hM, starProjection_span_linearIsometryEquiv L v w₁,
      starProjection_span_linearIsometryEquiv L v w₂, ← map_sub, ← map_sub,
      LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.norm_map, ← hH]
    have h1 := hu_eq u₁
    have h2 := hu_eq u₂
    change ⟪(TotalSpace.mk' P (Manifold.riemannianExp J (UpperHalfSpace E') p₀ v)
        (mfderiv 𝓘(ℝ, TangentSpace J p₀) J (Manifold.riemannianExp J (UpperHalfSpace E') p₀) v
          w₁)).2,
      (TotalSpace.mk' P (Manifold.riemannianExp J (UpperHalfSpace E') p₀ v)
        (mfderiv 𝓘(ℝ, TangentSpace J p₀) J (Manifold.riemannianExp J (UpperHalfSpace E') p₀) v
          w₂)).2⟫_ℝ = ⟪u₁, u₂⟫_ℝ
    have hpair : ∀ {a b : UpperHalfSpace E'} {ua va : TangentSpace J a} {ub vb : TangentSpace J b},
        TotalSpace.mk' P a ua = TotalSpace.mk' P b ub →
        TotalSpace.mk' P a va = TotalSpace.mk' P b vb →
        ⟪ua, va⟫_ℝ = ⟪ub, vb⟫_ℝ := by
      rintro a b ua va ub vb h1 h2
      have hab : a = b := congrArg TotalSpace.proj h1
      subst hab
      have hu : ua = ub := congrArg TotalSpace.snd h1
      have hv : va = vb := congrArg TotalSpace.snd h2
      rw [hu, hv]
    exact hpair h1 h2
  have hrank : Module.finrank ℝ P = Module.finrank ℝ E := L.toLinearEquiv.finrank_eq
  refine
    { contMDiff := contMDiff_developingMap p₀ q₀ L
      isInvertible_mfderiv := fun q ↦ ?_
      inner_mfderiv := hinner }
  have hinj : Function.Injective (mfderiv J I (developingMap p₀ q₀ L) q) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h0 : ⟪u, u⟫_ℝ = 0 := by rw [← hinner q u u, hu, inner_zero_left]
    exact inner_self_eq_zero.mp h0
  exact isInvertible_of_injective_of_finrank (mfderiv J I (developingMap p₀ q₀ L) q) hinj hrank

/-- **Uniqueness of local Riemannian isometries from `UpperHalfSpace E'`**: two local Riemannian
isometries `f₁, f₂ : UpperHalfSpace E' → M` into a complete boundaryless Riemannian manifold
agreeing at a point `p₀` together with their differentials at `p₀` are equal everywhere. -/
theorem eq_of_isLocalRiemannianIsometry_eq_at_point [CompleteSpace M]
    {f₁ f₂ : UpperHalfSpace E' → M}
    (hf₁ : IsLocalRiemannianIsometry J I f₁) (hf₂ : IsLocalRiemannianIsometry J I f₂)
    (p₀ : UpperHalfSpace E')
    (hd : ∀ v : TangentSpace J p₀,
      TotalSpace.mk' E (f₁ p₀) (mfderiv J I f₁ p₀ v) =
        TotalSpace.mk' E (f₂ p₀) (mfderiv J I f₂ p₀ v)) :
    f₁ = f₂ := by
  funext q
  set v := (upperHalfSpaceExpDiffeomorph p₀).symm q
  have hq : Manifold.riemannianExp J (UpperHalfSpace E') p₀ v = q := by
    rw [← coe_upperHalfSpaceExpDiffeomorph]
    exact (upperHalfSpaceExpDiffeomorph p₀).apply_symm_apply q
  have hdomH : Icc (0 : ℝ) 1 ⊆ Manifold.geodesicInterval J (UpperHalfSpace E') p₀ v := fun t _ ↦
    Manifold.mem_geodesicInterval_iff_smul_mem_expDomain.mpr
      (by rw [expDomain_upperHalfSpace_eq_univ]; trivial)
  have hγH : Manifold.IsGeodesicCurveOnFrom J
      (Manifold.maximalGeodesic J (UpperHalfSpace E') p₀ v) (Icc 0 1) p₀ v :=
    (Manifold.isGeodesicCurveOnFrom_maximalGeodesic (I := J) p₀ v).mono
      (uniqueDiffOn_Icc zero_lt_one) hdomH ⟨le_rfl, zero_le_one⟩
  have hgeod : ∀ {f : UpperHalfSpace E' → M} (hf : IsLocalRiemannianIsometry J I f),
      f (Manifold.riemannianExp J (UpperHalfSpace E') p₀ v) =
        Manifold.riemannianExp I M (f p₀) (mfderiv J I f p₀ v) := fun {f} hf ↦ by
    have hdomM : Icc (0 : ℝ) 1 ⊆ Manifold.geodesicInterval I M (f p₀) (mfderiv J I f p₀ v) :=
      fun t _ ↦ Manifold.mem_geodesicInterval_iff_smul_mem_expDomain.mpr
        (by rw [expDomain_eq_univ_of_complete]; trivial)
    have hfγ_geod : Manifold.IsGeodesicCurveOn I
        (f ∘ Manifold.maximalGeodesic J (UpperHalfSpace E') p₀ v) (Icc 0 1) :=
      hf.isGeodesicCurveOn_comp hγH.isGeodesicCurveOn
    have hfγ_from : Manifold.IsGeodesicCurveOnFrom I
        (f ∘ Manifold.maximalGeodesic J (UpperHalfSpace E') p₀ v) (Icc 0 1) (f p₀)
        (mfderiv J I f p₀ v) := by
      refine ⟨hfγ_geod, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hmd : MDifferentiableWithinAt 𝓘(ℝ) J
          (Manifold.maximalGeodesic J (UpperHalfSpace E') p₀ v) (Icc 0 1) 0 :=
        (hγH.isGeodesicCurveOn.contMDiffOn 0 ⟨le_rfl, zero_le_one⟩).mdifferentiableWithinAt
          (by simp)
      have hvel : Manifold.curveVelocityWithin I
          (f ∘ Manifold.maximalGeodesic J (UpperHalfSpace E') p₀ v) (Icc 0 1) 0 =
          mfderiv J I f (Manifold.maximalGeodesic J (UpperHalfSpace E') p₀ v 0)
            (Manifold.curveVelocityWithin J
              (Manifold.maximalGeodesic J (UpperHalfSpace E') p₀ v) (Icc 0 1) 0) := by
        rw [Manifold.curveVelocityWithin_apply, Manifold.curveVelocityWithin_apply]
        have hc := ((hf.mdifferentiableAt _).hasMFDerivAt.comp_hasMFDerivWithinAt 0
          hmd.hasMFDerivWithinAt).mfderivWithin
          (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩).uniqueMDiffWithinAt
        exact DFunLike.congr_fun hc 1
      rw [hvel]
      exact congrArg (fun z : TangentBundle J (UpperHalfSpace E') ↦
        TotalSpace.mk' E (f z.proj) (mfderiv J I f z.proj z.2)) hγH.initial_eq
    have heq := hfγ_from.eqOn_maximalGeodesic_of_subset isPreconnected_Icc hdomM
      ⟨zero_le_one, le_rfl⟩
    simpa only [Manifold.riemannianExp_def, Function.comp_apply] using heq.symm
  rw [← hq, hgeod hf₁, hgeod hf₂]
  exact congrArg (fun z : TangentBundle I M ↦ Manifold.riemannianExp I M z.proj z.2) (hd v)

/-- The developing map is a covering map onto `M`. -/
theorem isCoveringMap_developingMap [CompleteSpace M]
    (hcurv : (CovariantDerivative.leviCivitaConnection I M).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) (-1))
    (p₀ : UpperHalfSpace E') (q₀ : M)
    (L : TangentSpace J p₀ ≃ₗᵢ[ℝ] TangentSpace I q₀) :
    IsCoveringMap (developingMap p₀ q₀ L) := by
  let _ : MetricSpace (UpperHalfSpace E') :=
    MetricSpace.ofRiemannianMetric J (UpperHalfSpace E')
  have _ : CompleteSpace (UpperHalfSpace E') := UpperHalfSpace.completeSpace_of_riemannianMetric
  exact (isLocalRiemannianIsometry_developingMap hcurv p₀ q₀ L).isCoveringMap_of_completeSpace

/-- The developing map is surjective onto any connected `M`. -/
theorem surjective_developingMap [CompleteSpace M] [ConnectedSpace M]
    (hcurv : (CovariantDerivative.leviCivitaConnection I M).HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) (-1))
    (p₀ : UpperHalfSpace E') (q₀ : M)
    (L : TangentSpace J p₀ ≃ₗᵢ[ℝ] TangentSpace I q₀) :
    Function.Surjective (developingMap p₀ q₀ L) :=
  isCoveringMap_surjective_of_connectedSpace (isCoveringMap_developingMap hcurv p₀ q₀ L)

/-- Auxiliary helper turning an invertible isometric differential `mfderiv I J f x` into a
`LinearIsometryEquiv`. -/
def mfderivLinearIsometryEquiv {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {f : M₁ → M₂} (hf : IsLocalRiemannianIsometry I₁ I₂ f) (x : M₁) :
    TangentSpace I₁ x ≃ₗᵢ[ℝ] TangentSpace I₂ (f x) where
  toLinearEquiv := (hf.isInvertible_mfderiv x).choose.toLinearEquiv
  norm_map' v := by
    have hspec : ((hf.isInvertible_mfderiv x).choose :
        TangentSpace I₁ x →L[ℝ] TangentSpace I₂ (f x)) = mfderiv I₁ I₂ f x :=
      (hf.isInvertible_mfderiv x).choose_spec
    have happ : (hf.isInvertible_mfderiv x).choose v = mfderiv I₁ I₂ f x v :=
      congrArg (fun A : TangentSpace I₁ x →L[ℝ] TangentSpace I₂ (f x) ↦ A v) hspec
    change ‖(hf.isInvertible_mfderiv x).choose v‖ = ‖v‖
    rw [happ]
    have hsq : ‖mfderiv I₁ I₂ f x v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact hf.inner_mfderiv x v v
    nlinarith [norm_nonneg (mfderiv I₁ I₂ f x v), norm_nonneg v]

@[simp]
theorem mfderivLinearIsometryEquiv_apply {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    {f : M₁ → M₂} (hf : IsLocalRiemannianIsometry I₁ I₂ f) (x : M₁) (v : TangentSpace I₁ x) :
    mfderivLinearIsometryEquiv hf x v = mfderiv I₁ I₂ f x v :=
  congrArg (fun A : TangentSpace I₁ x →L[ℝ] TangentSpace I₂ (f x) ↦ A v)
    (hf.isInvertible_mfderiv x).choose_spec

/-- Any two points `e₁, e₂` in the same fibre of a local Riemannian isometry
`f : UpperHalfSpace E' → M` into a complete boundaryless manifold `M` are related by a global
Riemannian isometry of `UpperHalfSpace E'` preserving `f`. -/
theorem exists_isom_comp_eq_of_isLocalRiemannianIsometry [CompleteSpace M]
    {f : UpperHalfSpace E' → M} (hf : IsLocalRiemannianIsometry J I f)
    {e₁ e₂ : UpperHalfSpace E'} (he : f e₁ = f e₂) :
    ∃ φ : Isom J (UpperHalfSpace E'), f ∘ φ = f ∧ φ e₁ = e₂ := by
  have hL_aux : ∀ {y₁ y₂ : M} (_hy : y₁ = y₂)
      (L₁ : TangentSpace J e₁ ≃ₗᵢ[ℝ] TangentSpace I y₁)
      (L₂ : TangentSpace J e₂ ≃ₗᵢ[ℝ] TangentSpace I y₂),
      ∃ L : TangentSpace J e₁ ≃ₗᵢ[ℝ] TangentSpace J e₂,
        ∀ v, TotalSpace.mk' E y₂ (L₂ (L v)) = TotalSpace.mk' E y₁ (L₁ v) := by
    rintro y₁ _ rfl L₁ L₂
    exact ⟨L₁.trans L₂.symm, fun v ↦ by simp⟩
  obtain ⟨L, hL_raw⟩ :=
    hL_aux he (mfderivLinearIsometryEquiv hf e₁) (mfderivLinearIsometryEquiv hf e₂)
  have hL_spec : ∀ v : TangentSpace J e₁,
      TotalSpace.mk' E (f e₂) (mfderiv J I f e₂ (L v)) =
        TotalSpace.mk' E (f e₁) (mfderiv J I f e₁ v) := fun v ↦ by
    simpa only [mfderivLinearIsometryEquiv_apply] using hL_raw v
  let _ : MetricSpace (UpperHalfSpace E') :=
    MetricSpace.ofRiemannianMetric J (UpperHalfSpace E')
  have _ : CompleteSpace (UpperHalfSpace E') := UpperHalfSpace.completeSpace_of_riemannianMetric
  have hdev_loc : IsLocalRiemannianIsometry J J (developingMap e₁ e₂ L) :=
    isLocalRiemannianIsometry_developingMap (UpperHalfSpace.hasConstantSectionalCurvature (E := E'))
      e₁ e₂ L
  let φ : Isom J (UpperHalfSpace E') := hdev_loc.toRiemannianIsometry
  refine ⟨φ, ?_, ?_⟩
  · have hφ_eq : (φ : UpperHalfSpace E' → UpperHalfSpace E') = developingMap e₁ e₂ L :=
      funext hdev_loc.coe_toRiemannianIsometry
    have hcomp_loc : IsLocalRiemannianIsometry J I (f ∘ φ) :=
      hf.comp φ.isLocalRiemannianIsometry
    refine eq_of_isLocalRiemannianIsometry_eq_at_point hcomp_loc hf e₁ fun v ↦ ?_
    have hmd := mfderiv_comp_apply (I := J) (I' := J) (I'' := I) e₁
      (hf.mdifferentiableAt (φ e₁)) (φ.mdifferentiable e₁) v
    have hdφ : mfderiv J J (φ : UpperHalfSpace E' → UpperHalfSpace E') e₁ v = L v := by
      rw [hφ_eq, mfderiv_developingMap_basePoint]; rfl
    have hφe : φ e₁ = e₂ := by rw [hφ_eq, developingMap_basePoint]
    change TotalSpace.mk' E (f (φ e₁)) (mfderiv J I (f ∘ φ) e₁ v) = _
    rw [hmd, ← hL_spec v]
    revert hdφ
    generalize φ e₁ = x at hφe ⊢
    subst hφe
    intro hdφ
    rw [hdφ]
  · exact (hdev_loc.coe_toRiemannianIsometry e₁).trans (developingMap_basePoint e₁ e₂ L)

end DevelopingMap

/-! ### 2. Killing–Hopf Universal Cover for Arbitrary `[BoundarylessManifold I M]` -/

section HyperbolicUniversalCover

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

local notation "P" => WithLp 2 (E' × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- Auxiliary developing map into `WithInteriorCharts I M`, where the model with corners is
`𝓘(ℝ, E)` (strictly boundaryless) and the hyperbolic distance metric is complete. -/
def hyperbolicUniversalCoverInterior (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    UpperHalfSpace E' → WithInteriorCharts I M :=
  let M' := WithInteriorCharts I M
  let g' := WithInteriorCharts.pullbackHyperbolicMetric I M g
  let _ : RiemannianBundle (fun y : M' ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨g'.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M' ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun y : M' ↦ TangentSpace 𝓘(ℝ, E) y)
  let _ : MetricSpace M' := MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M'
  let q₀ : M' := WithInteriorCharts.toWithInteriorCharts x₀
  let L : TangentSpace J (upperHalfSpaceBasePoint (E := E')) ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) q₀ :=
    linearIsometryEquivOfFinrank hdim
  developingMap upperHalfSpaceBasePoint q₀ L

/-- Combined geometric properties of `hyperbolicUniversalCoverInterior`: basepoint value,
local Riemannian isometry, covering map, and fiber-transitivity by hyperbolic isometries. -/
private theorem hyperbolicUniversalCoverInterior_spec (g : HyperbolicMetric (I := I) (M := M))
    (x₀ : M) (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    let M' := WithInteriorCharts I M
    let g' := WithInteriorCharts.pullbackHyperbolicMetric I M g
    let _ : RiemannianBundle (fun y : M' ↦ TangentSpace 𝓘(ℝ, E) y) :=
      ⟨g'.metric.toRiemannianMetric⟩
    hyperbolicUniversalCoverInterior (E' := E') g x₀ hdim upperHalfSpaceBasePoint =
        WithInteriorCharts.toWithInteriorCharts x₀ ∧
      IsLocalRiemannianIsometry J 𝓘(ℝ, E)
        (hyperbolicUniversalCoverInterior (E' := E') g x₀ hdim) ∧
      IsCoveringMap (hyperbolicUniversalCoverInterior (E' := E') g x₀ hdim) ∧
      (∀ e₁ e₂ : UpperHalfSpace E',
        hyperbolicUniversalCoverInterior (E' := E') g x₀ hdim e₁ =
          hyperbolicUniversalCoverInterior (E' := E') g x₀ hdim e₂ →
        ∃ φ : Isom J (UpperHalfSpace E'),
          hyperbolicUniversalCoverInterior (E' := E') g x₀ hdim ∘ φ =
            hyperbolicUniversalCoverInterior (E' := E') g x₀ hdim ∧ φ e₁ = e₂) := by
  let M' := WithInteriorCharts I M
  let g' := WithInteriorCharts.pullbackHyperbolicMetric I M g
  let _ : RiemannianBundle (fun y : M' ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨g'.metric.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun y : M' ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun y : M' ↦ TangentSpace 𝓘(ℝ, E) y)
  let _ : MetricSpace M' := MetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M'
  have _ : CompleteSpace M' := g'.complete
  have hcurv : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E) M').HasConstantSectionalCurvature
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection 𝓘(ℝ, E)) (-1) :=
    g'.hasConstantSectionalCurvature
  let q₀ : M' := WithInteriorCharts.toWithInteriorCharts x₀
  let L : TangentSpace J (upperHalfSpaceBasePoint (E := E')) ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) q₀ :=
    linearIsometryEquivOfFinrank hdim
  have hdev := isLocalRiemannianIsometry_developingMap (I := 𝓘(ℝ, E)) (M := M') hcurv
    upperHalfSpaceBasePoint q₀ L
  exact ⟨developingMap_basePoint upperHalfSpaceBasePoint q₀ L, hdev,
    isCoveringMap_developingMap (I := 𝓘(ℝ, E)) (M := M') hcurv upperHalfSpaceBasePoint q₀ L,
    fun _ _ he ↦ exists_isom_comp_eq_of_isLocalRiemannianIsometry hdev he⟩

/-- **Killing–Hopf Universal Covering Map**: for any complete connected boundaryless hyperbolic
manifold `(M, g)` with basepoint `x₀` and equal-dimensional upper half-space `UpperHalfSpace E'`,
produces a smooth local Riemannian isometry and regular universal covering map
`UpperHalfSpace E' → M` sending `upperHalfSpaceBasePoint` to `x₀`. -/
def hyperbolicUniversalCover (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) (q : UpperHalfSpace E') : M :=
  (hyperbolicUniversalCoverInterior (E' := E') g x₀ hdim q).ofWithInteriorCharts

@[simp]
theorem hyperbolicUniversalCover_basePoint (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    hyperbolicUniversalCover (E' := E') g x₀ hdim upperHalfSpaceBasePoint = x₀ :=
  congrArg WithInteriorCharts.ofWithInteriorCharts
    (hyperbolicUniversalCoverInterior_spec g x₀ hdim).1

theorem isLocalRiemannianIsometry_hyperbolicUniversalCover
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
    IsLocalRiemannianIsometry J I (hyperbolicUniversalCover (E' := E') g x₀ hdim) := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.metric.toRiemannianMetric⟩
  let M' := WithInteriorCharts I M
  let g' := WithInteriorCharts.pullbackHyperbolicMetric I M g
  let _ : RiemannianBundle (fun y : M' ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨g'.metric.toRiemannianMetric⟩
  let Φ : RiemannianIsometry I 𝓘(ℝ, E) M M' := WithInteriorCharts.riemannianIsometry I M g
  have hfun : (Φ.symm : M' → M) ∘ hyperbolicUniversalCoverInterior (E' := E') g x₀ hdim =
      hyperbolicUniversalCover (E' := E') g x₀ hdim := funext fun q ↦ by
    apply Φ.injective
    change Φ (Φ.symm (hyperbolicUniversalCoverInterior (E' := E') g x₀ hdim q)) =
      Φ (hyperbolicUniversalCover (E' := E') g x₀ hdim q)
    rw [Φ.apply_symm_apply]
    rfl
  rw [← hfun]
  exact Φ.symm.isLocalRiemannianIsometry.comp
    (hyperbolicUniversalCoverInterior_spec g x₀ hdim).2.1

theorem isCoveringMap_hyperbolicUniversalCover
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    IsCoveringMap (hyperbolicUniversalCover (E' := E') g x₀ hdim) :=
  (hyperbolicUniversalCoverInterior_spec g x₀ hdim).2.2.1.homeomorph_comp
    (WithInteriorCharts.homeomorph I M).symm

theorem surjective_hyperbolicUniversalCover
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    Function.Surjective (hyperbolicUniversalCover (E' := E') g x₀ hdim) :=
  isCoveringMap_surjective_of_connectedSpace
    (isCoveringMap_hyperbolicUniversalCover (E' := E') g x₀ hdim)

/-- Any two points in the same fibre of `hyperbolicUniversalCover` are related by a global
Riemannian isometry of `UpperHalfSpace E'` preserving the covering projection. -/
theorem exists_isom_comp_hyperbolicUniversalCover_eq
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E)
    {e₁ e₂ : UpperHalfSpace E'}
    (he : hyperbolicUniversalCover (E' := E') g x₀ hdim e₁ =
      hyperbolicUniversalCover (E' := E') g x₀ hdim e₂) :
    ∃ φ : Isom J (UpperHalfSpace E'),
      hyperbolicUniversalCover (E' := E') g x₀ hdim ∘ φ =
        hyperbolicUniversalCover (E' := E') g x₀ hdim ∧ φ e₁ = e₂ := by
  have he' : hyperbolicUniversalCoverInterior (E' := E') g x₀ hdim e₁ =
      hyperbolicUniversalCoverInterior (E' := E') g x₀ hdim e₂ :=
    (WithInteriorCharts.equiv I M).symm.injective he
  obtain ⟨φ, hφ_comp, hφ_pt⟩ :=
    (hyperbolicUniversalCoverInterior_spec g x₀ hdim).2.2.2 e₁ e₂ he'
  refine ⟨φ, funext fun q ↦ ?_, hφ_pt⟩
  exact congrArg WithInteriorCharts.ofWithInteriorCharts (congrFun hφ_comp q)

theorem isRegular_hyperbolicUniversalCover
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    Deck.IsRegular (hyperbolicUniversalCover (E' := E') g x₀ hdim) := by
  rw [Deck.isRegular_iff_exists_apply_eq]
  refine ⟨surjective_hyperbolicUniversalCover g x₀ hdim, fun {e₁ e₂} he ↦ ?_⟩
  obtain ⟨φ, hφ_comp, hφ_pt⟩ := exists_isom_comp_hyperbolicUniversalCover_eq g x₀ hdim he
  exact ⟨⟨φ.toDiffeomorph.toHomeomorph, hφ_comp⟩, hφ_pt⟩

end HyperbolicUniversalCover

/-! ### 3. Deck Group and Discrete Torsion-Free Holonomy in `O⁺(n, 1)` -/

section HolonomyGroup

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

local notation "P" => WithLp 2 (E' × ℝ)
local notation "J" => 𝓘(ℝ, P)

/-- Every deck transformation of `hyperbolicUniversalCover g x₀ hdim` agrees pointwise with a
global hyperbolic isometry in `Isom J (UpperHalfSpace E')`. -/
theorem exists_isom_of_deck (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E)
    (τ : deck (hyperbolicUniversalCover (E' := E') g x₀ hdim)) :
    ∃ φ : Isom J (UpperHalfSpace E'), ∀ q, φ q = τ.1 q := by
  let p := hyperbolicUniversalCover (E' := E') g x₀ hdim
  have hcov : IsCoveringMap p := isCoveringMap_hyperbolicUniversalCover g x₀ hdim
  have hcancel := Deck.isCancelSMul hcov
  have he : p upperHalfSpaceBasePoint = p (τ.1 upperHalfSpaceBasePoint) :=
    (congrFun (deck.comp_eq τ) upperHalfSpaceBasePoint).symm
  obtain ⟨φ, hφ_comp, hφ_pt⟩ := exists_isom_comp_hyperbolicUniversalCover_eq g x₀ hdim he
  let τ' : deck p := ⟨φ.toDiffeomorph.toHomeomorph, hφ_comp⟩
  have hτ_eq : τ' = τ := hcancel.right_cancel τ' τ upperHalfSpaceBasePoint hφ_pt
  exact ⟨φ, fun q ↦ congrArg (fun σ : deck p ↦ σ.1 q) hτ_eq⟩

/-- Every deck transformation of `hyperbolicUniversalCover g x₀ hdim` is uniquely realized by a
global hyperbolic isometry in `Isom J (UpperHalfSpace E')`. -/
def deckToIsom (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    deck (hyperbolicUniversalCover (E' := E') g x₀ hdim) →* Isom J (UpperHalfSpace E') where
  toFun τ := (exists_isom_of_deck g x₀ hdim τ).choose
  map_one' := by
    apply RiemannianIsometry.ext
    intro q
    rw [RiemannianIsometry.one_apply]
    exact (exists_isom_of_deck g x₀ hdim 1).choose_spec q
  map_mul' τ₁ τ₂ := by
    apply RiemannianIsometry.ext
    intro q
    rw [RiemannianIsometry.mul_apply]
    rw [(exists_isom_of_deck g x₀ hdim (τ₁ * τ₂)).choose_spec q,
      (exists_isom_of_deck g x₀ hdim τ₂).choose_spec q,
      (exists_isom_of_deck g x₀ hdim τ₁).choose_spec]
    rfl

@[simp]
theorem deckToIsom_apply (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E)
    (τ : deck (hyperbolicUniversalCover (E' := E') g x₀ hdim)) (q : UpperHalfSpace E') :
    deckToIsom g x₀ hdim τ q = τ.1 q :=
  (exists_isom_of_deck g x₀ hdim τ).choose_spec q

/-- The injective group homomorphism embedding the deck transformation group of
`hyperbolicUniversalCover g x₀ hdim` into the orthochronous Lorentz group `O⁺(WithLp 2 (E' × ℝ))`.
-/
def deckToLorentz (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    deck (hyperbolicUniversalCover (E' := E') g x₀ hdim) →* OrthochronousLorentz P :=
  (upperHalfSpaceIsomMulEquivLorentz (E := E')).toMonoidHom.comp (deckToIsom g x₀ hdim)

theorem deckToLorentz_injective (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    Function.Injective (deckToLorentz g x₀ hdim) := by
  intro τ₁ τ₂ h
  have hisom : deckToIsom g x₀ hdim τ₁ = deckToIsom g x₀ hdim τ₂ :=
    (upperHalfSpaceIsomMulEquivLorentz (E := E')).injective h
  apply Subtype.ext
  apply Homeomorph.ext
  intro q
  have hq := congrArg (fun φ : Isom J (UpperHalfSpace E') ↦ φ q) hisom
  simpa only [deckToIsom_apply] using hq

theorem lorentzToUpperHalfSpaceIsom_deckToLorentz
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E)
    (τ : deck (hyperbolicUniversalCover (E' := E') g x₀ hdim)) (q : UpperHalfSpace E') :
    lorentzToUpperHalfSpaceIsom (deckToLorentz g x₀ hdim τ) q = τ.1 q := by
  simp only [deckToLorentz, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hsymm : lorentzToUpperHalfSpaceIsom
      (upperHalfSpaceIsomMulEquivLorentz (E := E') (deckToIsom g x₀ hdim τ)) =
      deckToIsom g x₀ hdim τ :=
    (upperHalfSpaceIsomMulEquivLorentz (E := E')).symm_apply_apply _
  rw [hsymm, deckToIsom_apply]

/-- The **holonomy subgroup** `Γ ≤ O⁺(WithLp 2 (E' × ℝ))` of `(M, g, x₀)`, i.e., the image of the
deck group of `hyperbolicUniversalCover g x₀ hdim` inside `O⁺(WithLp 2 (E' × ℝ))`. -/
def holonomySubgroup (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) : Subgroup (OrthochronousLorentz P) :=
  (deckToLorentz g x₀ hdim).range

/-- Canonical group isomorphism `deck p ≃* holonomySubgroup g x₀ hdim`. -/
def deckEquivHolonomySubgroup (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    deck (hyperbolicUniversalCover (E' := E') g x₀ hdim) ≃* holonomySubgroup g x₀ hdim :=
  MulEquiv.ofBijective (deckToLorentz g x₀ hdim).rangeRestrict
    ⟨fun _ _ h ↦ deckToLorentz_injective g x₀ hdim (congrArg Subtype.val h),
      (deckToLorentz g x₀ hdim).rangeRestrict_surjective⟩

/-- Canonical **holonomy isomorphism** `π₁(M, x₀) ≃* holonomySubgroup g x₀ hdim`, sending a loop
class `α` to the inverse of the deck transformation moving `upperHalfSpaceBasePoint` along the
monodromy of `α`. -/
def holonomyEquiv (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    FundamentalGroup M x₀ ≃* holonomySubgroup g x₀ hdim :=
  let p := hyperbolicUniversalCover (E' := E') g x₀ hdim
  let hreg : Deck.IsRegular p := isRegular_hyperbolicUniversalCover g x₀ hdim
  let hcov : IsCoveringMap p := isCoveringMap_hyperbolicUniversalCover g x₀ hdim
  let e₀ : p ⁻¹' {x₀} := ⟨upperHalfSpaceBasePoint, hyperbolicUniversalCover_basePoint g x₀ hdim⟩
  let invOp : (deck p)ᵐᵒᵖ ≃* deck p :=
    { toFun := fun x ↦ x.unop⁻¹
      invFun := fun x ↦ MulOpposite.op x⁻¹
      left_inv := fun x ↦ by simp
      right_inv := fun x ↦ by simp
      map_mul' := fun x y ↦ by simp [MulOpposite.unop_mul, mul_inv_rev] }
  ((hreg.fundamentalGroupEquiv hcov e₀).trans invOp).trans
    (deckEquivHolonomySubgroup g x₀ hdim)

/-- Characterization of `holonomyEquiv`: `(holonomyEquiv α)⁻¹` moves `upperHalfSpaceBasePoint`
to the monodromy translate of `upperHalfSpaceBasePoint` along `α`. -/
theorem holonomyEquiv_inv_smul_basePoint (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) (α : FundamentalGroup M x₀) :
    lorentzToUpperHalfSpaceIsom (holonomyEquiv g x₀ hdim α).1⁻¹ upperHalfSpaceBasePoint =
      ((isCoveringMap_hyperbolicUniversalCover g x₀ hdim).monodromy α.toPath
        ⟨upperHalfSpaceBasePoint, hyperbolicUniversalCover_basePoint g x₀ hdim⟩ :
          UpperHalfSpace E') := by
  let p := hyperbolicUniversalCover (E' := E') g x₀ hdim
  let hreg : Deck.IsRegular p := isRegular_hyperbolicUniversalCover g x₀ hdim
  let hcov : IsCoveringMap p := isCoveringMap_hyperbolicUniversalCover g x₀ hdim
  let e₀ : p ⁻¹' {x₀} := ⟨upperHalfSpaceBasePoint, hyperbolicUniversalCover_basePoint g x₀ hdim⟩
  have h1 : (holonomyEquiv g x₀ hdim α).1⁻¹ =
      deckToLorentz g x₀ hdim (hreg.fundamentalGroupEquiv hcov e₀ α).unop := by
    change (deckToLorentz g x₀ hdim (hreg.fundamentalGroupEquiv hcov e₀ α).unop⁻¹)⁻¹ = _
    rw [map_inv, inv_inv]
  rw [h1, lorentzToUpperHalfSpaceIsom_deckToLorentz]
  exact hreg.fundamentalGroupEquiv_unop_apply hcov e₀ α

/-- Every element of `holonomySubgroup` preserves the universal covering map. -/
theorem hyperbolicUniversalCover_comp_holonomy (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E)
    {γ : OrthochronousLorentz P} (hγ : γ ∈ holonomySubgroup g x₀ hdim) (q : UpperHalfSpace E') :
    hyperbolicUniversalCover (E' := E') g x₀ hdim (lorentzToUpperHalfSpaceIsom γ q) =
      hyperbolicUniversalCover (E' := E') g x₀ hdim q := by
  rcases hγ with ⟨τ, rfl⟩
  rw [lorentzToUpperHalfSpaceIsom_deckToLorentz]
  exact congrFun (deck.comp_eq τ) q

/-- Two points of `UpperHalfSpace E'` have the same projection under `hyperbolicUniversalCover` if
and only if they lie in the same orbit of `holonomySubgroup`. -/
theorem hyperbolicUniversalCover_eq_iff_mem_holonomy_orbit
    (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) (q₁ q₂ : UpperHalfSpace E') :
    hyperbolicUniversalCover (E' := E') g x₀ hdim q₁ =
        hyperbolicUniversalCover (E' := E') g x₀ hdim q₂ ↔
      ∃ γ ∈ holonomySubgroup g x₀ hdim, lorentzToUpperHalfSpaceIsom γ q₁ = q₂ := by
  constructor
  · intro he
    obtain ⟨τ, hτ⟩ := (isRegular_hyperbolicUniversalCover g x₀ hdim).exists_apply_eq he
    exact ⟨deckToLorentz g x₀ hdim τ, ⟨τ, rfl⟩, by
      rw [lorentzToUpperHalfSpaceIsom_deckToLorentz, hτ]⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact (hyperbolicUniversalCover_comp_holonomy g x₀ hdim hγ q₁).symm

/-- **Free (hence torsion-free) action of `holonomySubgroup`**: any element of `holonomySubgroup`
fixing a single point of `UpperHalfSpace E'` is the identity. -/
theorem holonomySubgroup_free_action (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E)
    {γ : OrthochronousLorentz P} (hγ : γ ∈ holonomySubgroup g x₀ hdim)
    {q : UpperHalfSpace E'} (hq : lorentzToUpperHalfSpaceIsom γ q = q) : γ = 1 := by
  rcases hγ with ⟨τ, rfl⟩
  rw [lorentzToUpperHalfSpaceIsom_deckToLorentz] at hq
  have hcancel := Deck.isCancelSMul (isCoveringMap_hyperbolicUniversalCover (E' := E') g x₀ hdim)
  have hτ : τ = 1 := hcancel.right_cancel τ 1 q hq
  rw [hτ, map_one]

/-- **Discreteness of the holonomy subgroup** in `O⁺(WithLp 2 (E' × ℝ))`. -/
theorem discreteTopology_holonomySubgroup (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    DiscreteTopology (holonomySubgroup g x₀ hdim) := by
  let p := hyperbolicUniversalCover (E' := E') g x₀ hdim
  have hcov : IsCoveringMap p := isCoveringMap_hyperbolicUniversalCover g x₀ hdim
  let p₀ : UpperHalfSpace E' := upperHalfSpaceBasePoint
  have hp₀ : p p₀ = x₀ := hyperbolicUniversalCover_basePoint g x₀ hdim
  obtain ⟨hdisc_fib, t, hx₀t, _, hpreopen, H, hH⟩ := hcov x₀
  let e₀ : p ⁻¹' t := ⟨p₀, by simpa [hp₀] using hx₀t⟩
  let U : Set (UpperHalfSpace E') :=
    (Subtype.val : p ⁻¹' t → UpperHalfSpace E') '' (H ⁻¹' (Set.univ ×ˢ {(H e₀).2}))
  have hUopen : IsOpen U := by
    have hsub : IsOpen (H ⁻¹' (Set.univ ×ˢ {(H e₀).2})) :=
      (isOpen_univ.prod (isOpen_discrete _)).preimage H.continuous
    exact hpreopen.isOpenMap_subtype_val _ hsub
  have hp₀U : p₀ ∈ U := ⟨e₀, ⟨trivial, rfl⟩, rfl⟩
  let V : Set (OrthochronousLorentz P) :=
    {h : OrthochronousLorentz P |
      hyperboloidToUpperHalfSpace (h • cayleyToHyperboloid p₀) ∈ U}
  have hVopen : IsOpen V := by
    have hcont : Continuous (fun h : OrthochronousLorentz P ↦
        hyperboloidToUpperHalfSpace (h • cayleyToHyperboloid p₀)) :=
      cayleyHomeomorph.symm.continuous.comp
        (OrthochronousLorentz.continuous_smul_hyperboloid.comp
          (continuous_id.prodMk continuous_const))
    exact hUopen.preimage hcont
  have h1V : (1 : OrthochronousLorentz P) ∈ V := by
    change hyperboloidToUpperHalfSpace ((1 : OrthochronousLorentz P) • cayleyToHyperboloid p₀) ∈ U
    rw [one_smul, hyperboloidToUpperHalfSpace_cayley]
    exact hp₀U
  have hV_inter : ((Subtype.val : holonomySubgroup g x₀ hdim → OrthochronousLorentz P) ⁻¹' V) =
      {1} := by
    ext ⟨γ, hγ⟩
    simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, OneMemClass.coe_one]
    constructor
    · intro hmem
      rcases hγ with ⟨τ, rfl⟩
      have hτU : τ.1 p₀ ∈ U := by
        rw [← lorentzToUpperHalfSpaceIsom_deckToLorentz]
        exact hmem
      rcases hτU with ⟨e₁, ⟨_, he₁2⟩, he₁val⟩
      have hfst : (H e₁).1 = (H e₀).1 := Subtype.ext (by
        rw [hH e₁, hH e₀, he₁val]
        exact congrFun (deck.comp_eq τ) p₀)
      have heqH : H e₁ = H e₀ := Prod.ext hfst he₁2
      have hfix : τ.1 p₀ = p₀ := by
        rw [← he₁val]
        exact congrArg Subtype.val (H.injective heqH)
      have hcancel := Deck.isCancelSMul hcov
      have hτ1 : τ = 1 := hcancel.right_cancel τ 1 p₀ hfix
      rw [hτ1, map_one]
    · rintro rfl
      exact h1V
  refine discreteTopology_of_isOpen_singleton_one ?_
  rw [← hV_inter]
  exact hVopen.preimage continuous_subtype_val

/-- The holonomy subgroup is closed in `O⁺(WithLp 2 (E' × ℝ))`. -/
theorem isClosed_holonomySubgroup (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    IsClosed (holonomySubgroup g x₀ hdim : Set (OrthochronousLorentz P)) := by
  have _ : DiscreteTopology (holonomySubgroup g x₀ hdim) :=
    discreteTopology_holonomySubgroup g x₀ hdim
  exact (holonomySubgroup g x₀ hdim).isClosed_of_discreteTopology

/-- The holonomy subgroup is countable. -/
theorem countable_holonomySubgroup (g : HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E) :
    Countable (holonomySubgroup g x₀ hdim) := by
  have _ : DiscreteTopology (holonomySubgroup g x₀ hdim) :=
    discreteTopology_holonomySubgroup g x₀ hdim
  exact countable_univ_iff.mp isLindelof_univ.countable_of_discrete

end HolonomyGroup

end TauCeti
