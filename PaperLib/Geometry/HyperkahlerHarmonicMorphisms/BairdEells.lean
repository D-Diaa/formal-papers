/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.HorizontalConformality
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.VerticalFiberTrace

import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.FugledeIshihara
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Smoothness

/-!
# The Baird–Eells Formula for Horizontally Conformal Submersions

Smoothness of horizontal and vertical orthogonal projections for horizontally conformal maps, the
**Baird–Eells tension-field identity** (`IsHorizontallyConformalWith.tensionField_eq`), its
surface-target minimal-fiber harmonic map and harmonic morphism corollaries (`Module.finrank ℝ F =
2`), and `[Nontrivial]` witnesses on conformally rescaled planes.

## Main declarations

* `IsHorizontallyConformalWith.starProjection_orthogonal_ker_apply`,
  `IsHorizontallyConformalWith.contMDiff_starProjection_orthogonal_ker`, and
  `IsHorizontallyConformalWith.verticalFiberTrace_eq_sum_vertical_fields`: horizontal
  projection smoothness and vertical-field trace formula for horizontally conformal submersions.
* `IsHorizontallyConformalWith.tensionField_eq`: the **Baird–Eells formula**
  `τ(φ)(x) = ((2 - finrank ℝ F) * (lam x)⁻¹) • dφ_x(∇^M lam(x)) - dφ_x(H_𝒱(x))`.
* `IsHorizontallyConformalWith.tensionField_eq_of_finrank_eq_two` and minimal-fiber
  surface corollaries `isHarmonicMap_iff_verticalFiberTrace_eq_zero_of_finrank_eq_two` and
  `isHarmonicMorphism_of_verticalFiberTrace_eq_zero_of_finrank_eq_two`:
  vanishing of the dilation-gradient term onto surfaces (`dim N = 2`) and minimal-fiber criteria.
* `IsHorizontallyConformalWith.expRescaledPlaneMetric`,
  `isHorizontallyConformalWith_and_verticalFiberTrace_ne_zero_expRescaledPlaneMetric`, and
  `not_isHarmonicMap_expNeg_fst_expRescaledPlaneMetric` (in `IsHorizontallyConformalWith`):
  non-constant-dilation and non-minimal-fiber witnesses on `WithMetric expRescaledPlaneMetric`.
-/

public section
noncomputable section

/-! ### 1. Projection regularity and vertical-field trace formula -/
namespace IsHorizontallyConformalWith
open Bundle Function Manifold Set TauCeti VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology
section ProjectionRegularity
variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {φ : M → N} {lam : M → ℝ}
/-- Adjoint formula `proj_{kerᗮ} v = (lam x ^ 2)⁻¹ • (mfderiv I J φ x)† (mfderiv I J φ x v)`. -/
theorem starProjection_orthogonal_ker_apply (h : IsHorizontallyConformalWith I J φ lam) (x : M)
    (v : TangentSpace I x) : (mfderiv I J φ x).kerᗮ.starProjection v =
      (lam x ^ 2)⁻¹ • ContinuousLinearMap.adjoint (mfderiv I J φ x) (mfderiv I J φ x v) := by
  let L := mfderiv I J φ x
  set z : TangentSpace I x := (lam x ^ 2)⁻¹ • ContinuousLinearMap.adjoint L (L v)
  have hz : z ∈ L.kerᗮ :=
    Submodule.smul_mem _ _ (ContinuousLinearMap.adjoint_apply_mem_orthogonal_ker L (L v))
  have hvz : v - z ∈ L.ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    have hcomp := DFunLike.congr_fun
      (h.isHorizontallyWeaklyConformalWith.isHorizontallyWeaklyConformalWith_mfderiv x
        |>.comp_adjoint_eq) (L v)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hcomp
    dsimp only [z]; rw [map_smul, hcomp, inv_smul_smul₀ (pow_ne_zero 2 (h.pos x).ne'), sub_self]
  conv_lhs => rw [(add_sub_cancel z v).symm]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hz,
    Submodule.starProjection_orthogonal_apply_eq_zero hvz, add_zero]

/-- Recovering a horizontal vector from its image under `mfderiv`. -/
theorem inv_sq_smul_adjoint_mfderiv_of_mem (h : IsHorizontallyConformalWith I J φ lam) (x : M)
    {v : TangentSpace I x} (hv : v ∈ (mfderiv I J φ x).kerᗮ) :
    (lam x ^ 2)⁻¹ • ContinuousLinearMap.adjoint (mfderiv I J φ x) (mfderiv I J φ x v) = v := by
  rw [← starProjection_orthogonal_ker_apply h x v, Submodule.starProjection_eq_self_iff.mpr hv]

variable [IsManifold I ∞ M] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
/-- Smoothness (`C^∞`) of the horizontal orthogonal projection field when `Nontrivial F`. -/
theorem contMDiff_starProjection_orthogonal_ker [Nontrivial F]
    (h : IsHorizontallyConformalWith I J φ lam) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
      (mfderiv I J φ x).kerᗮ.starProjection) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro a; let e := trivializationAt E (TangentSpace I) a
  have hinv : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (lam y ^ 2)⁻¹) :=
    h.contMDiff_dilation_sq.inv₀ fun y ↦ pow_ne_zero 2 (h.pos y).ne'
  have hs := Manifold.contMDiffOn_hom_of_localFrame (I := I) (n := ∞) (e := e) (e' := e)
    (Module.finBasis ℝ E) (f := id) contMDiffOn_id (fun _ hx ↦ ⟨hx, hx⟩) (u := e.baseSet)
    (A := fun x ↦ (mfderiv I J φ x).kerᗮ.starProjection) (by
      intro j x hx
      have hX := (e.contMDiffOn_localFrame_baseSet (I := I) ∞
        (Module.finBasis ℝ E) j).contMDiffAt (e.open_baseSet.mem_nhds hx)
      have hφx := h.contMDiff x
      have hdf : ContMDiffAt I (J.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F (φ y)
          (mfderiv I J φ y (e.localFrame (Module.finBasis ℝ E) j y))) x := by
        simpa only [Function.comp_def, tangentMap] using
          (hφx.contMDiffAt_tangentMap le_rfl).comp x hX
      refine ((hinv x).smul_section (hφx.mfderiv_adjoint_apply
        (W := fun y ↦ mfderiv I J φ y (e.localFrame (Module.finBasis ℝ E) j y)) hdf)
        |>.contMDiffWithinAt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
          congrArg (TotalSpace.mk' E y) (starProjection_orthogonal_ker_apply h y _))
        (congrArg (TotalSpace.mk' E x) (starProjection_orthogonal_ker_apply h x _)))
  exact hs.contMDiffAt (e.open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) a))

/-- Smoothness (`C^∞`) of the vertical orthogonal projection field when `Nontrivial F`. -/
theorem contMDiff_starProjection_ker [Nontrivial F] (h : IsHorizontallyConformalWith I J φ lam) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
      (mfderiv I J φ x).ker.starProjection) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hid : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
      (ContinuousLinearMap.id ℝ (TangentSpace I x))) :=
    (TauCeti.contMDiff_hom_bundle_iff _).mpr contMDiff_id
  refine (hid.sub_section (contMDiff_starProjection_orthogonal_ker h)).congr fun x ↦ ?_
  simp only [Pi.sub_apply, Submodule.starProjection_orthogonal]; congr 1; abel

/-- **Vertical-field trace formula for horizontally conformal maps** (`Nontrivial F`): for any
family of differentiable vertical vector fields `V β` forming an orthonormal basis of
`(mfderiv I J φ x).ker` at `x`,
`verticalFiberTrace I J φ x = ∑ β, proj_{kerᗮ} (∇_{V β x} (V β))`. -/
theorem verticalFiberTrace_eq_sum_vertical_fields [Nontrivial F]
    (h : IsHorizontallyConformalWith I J φ lam) {x : M} {κ : Type*} [Fintype κ]
    (V : κ → Π y : M, TangentSpace I y)
    (hV : ∀ β, MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (V β y)) x)
    (hker : ∀ β y, V β y ∈ (mfderiv I J φ y).ker)
    (bV : OrthonormalBasis κ ℝ (mfderiv I J φ x).ker)
    (hbV : ∀ β, (bV β : TangentSpace I x) = V β x) :
    Manifold.verticalFiberTrace I J φ x = ∑ β, (mfderiv I J φ x).kerᗮ.starProjection
      (CovariantDerivative.leviCivitaConnection I M (V β) x (V β x)) :=
  Manifold.verticalFiberTrace_eq_sum_vertical_fields_of_mdifferentiableAt
    ((contMDiff_starProjection_orthogonal_ker h).mdifferentiableAt (by simp)) V hV hker bV hbV
end ProjectionRegularity

section WithMetricHelpers
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private theorem riemannianBundle_of_inner_eq
    [inst : RiemannianBundle (fun z : M ↦ TangentSpace I z)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun z : M ↦ TangentSpace I z))
    (hinner : ∀ x v w, g.inner x v w = RiemannianBundle.g.inner x v w) :
    (⟨g.toRiemannianMetric⟩ : RiemannianBundle (fun z : M ↦ TangentSpace I z)) = inst := by
  obtain ⟨⟨ginner, _, _, _, _⟩⟩ := inst; cases hgt : g.toRiemannianMetric with
  | mk h1 _ _ _ _ =>
    have hh1 : h1 = g.inner := congrArg RiemannianMetric.inner hgt.symm
    congr 2; funext x; ext v w; rw [hh1]; exact hinner x v w

variable [FiniteDimensional ℝ E]
private theorem withMetric_isometry
    (g' : ContMDiffRiemannianMetric I ∞ E (fun z : M ↦ TangentSpace I z)) :
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
    IsLocalRiemannianIsometry I I (WithMetric.ofWithMetric : WithMetric g' → M) :=
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
  ⟨WithMetric.contMDiff_ofWithMetric,
    fun p ↦ WithMetric.mfderiv_ofWithMetric p ▸ ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩,
    fun p a b ↦ (WithMetric.inner_def p a b).symm⟩

private theorem withMetric_mpullback_eq
    (g' : ContMDiffRiemannianMetric I ∞ E (fun z : M ↦ TangentSpace I z))
    (Y : Π y : M, TangentSpace I y) (q : WithMetric g') :
    VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric g' → M) Y q =
      mfderiv I I (WithMetric.toWithMetric g') q.ofWithMetric (Y q.ofWithMetric) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
  have hiso := withMetric_isometry g'; apply hiso.mfderiv_injective q
  rw [hiso.mfderiv_apply_mpullback, WithMetric.mfderiv_ofWithMetric_apply,
    WithMetric.mfderiv_toWithMetric_apply]

private theorem withMetric_leviCivita_mpullback
    (g' : ContMDiffRiemannianMetric I ∞ E (fun z : M ↦ TangentSpace I z))
    {Y : Π y : M, TangentSpace I y} {x : M}
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (Y y)) x)
    (v : TangentSpace I x) :
    mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g' x)
      (CovariantDerivative.leviCivitaConnection I (WithMetric g')
        (VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric g' → M) Y)
        (WithMetric.toWithMetric g' x) (mfderiv I I (WithMetric.toWithMetric g') x v)) =
      (let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
       let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
         IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
       CovariantDerivative.leviCivitaConnection I M Y x v) := by
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hc := (withMetric_isometry g').mfderiv_leviCivitaConnection_mpullback
    (x := WithMetric.toWithMetric g' x) hY (mfderiv I I (WithMetric.toWithMetric g') x v)
  rwa [WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x v] at hc

private theorem withMetric_rescale_vertical_basis {F G N : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace N] [ChartedSpace G N] [RiemannianBundle (fun z : M ↦ TangentSpace I z)]
    (g' : ContMDiffRiemannianMetric I ∞ E (fun z : M ↦ TangentSpace I z))
    {φ : M → N} {lam : M → ℝ} {x : M} (hpos : 0 < lam x)
    (hg' : ∀ v w, g'.inner x v w = lam x ^ 2 * ⟪v, w⟫_ℝ) {κ : Type*} [Fintype κ]
    (bV : OrthonormalBasis κ ℝ (mfderiv I J φ x).ker) (V : κ → Π y : M, TangentSpace I y)
    (hV_ker : ∀ β y, V β y ∈ (mfderiv I J φ y).ker)
    (hV_at : ∀ β, (bV β : TangentSpace I x) = V β x) :
    ∃ bV' : OrthonormalBasis κ ℝ
      (mfderiv I J (φ ∘ (WithMetric.ofWithMetric : WithMetric g' → M))
        (WithMetric.toWithMetric g' x)).ker,
      ∀ β, (bV' β : TangentSpace I (WithMetric.toWithMetric g' x)) =
        (lam x)⁻¹ • mfderiv I I (WithMetric.toWithMetric g') x (V β x) := by
  set p' := WithMetric.toWithMetric g' x; set φ' : WithMetric g' → N := φ ∘ WithMetric.ofWithMetric
  classical
  have hv_ker (β) : (lam x)⁻¹ • mfderiv I I (WithMetric.toWithMetric g') x (V β x) ∈
      (mfderiv I J φ' p').ker := by
    have hv0 : mfderiv I J φ x (V β x) = 0 := LinearMap.mem_ker.mp (hV_ker β x)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_smul,
      WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply]
    dsimp only [p']; rw [WithMetric.ofWithMetric_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric, hv0, smul_zero]
  let v' : κ → (mfderiv I J φ' p').ker := fun β ↦ ⟨_, hv_ker β⟩
  have hv'_ortho : Orthonormal ℝ v' := by
    rw [orthonormal_iff_ite]; intro α β
    change ⟪(v' α : TangentSpace I p'), (v' β : TangentSpace I p')⟫_ℝ = _
    rw [WithMetric.inner_def]; dsimp only [v', p']
    have hm (γ : κ) : mfderiv I I WithMetric.ofWithMetric (WithMetric.toWithMetric g' x)
        ((lam x)⁻¹ • mfderiv I I (WithMetric.toWithMetric g') x (V γ x)) = (lam x)⁻¹ • V γ x := by
      rw [map_smul, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    rw [WithMetric.ofWithMetric_toWithMetric, hm α, hm β, hg', ← hV_at α, ← hV_at β,
      real_inner_smul_left, real_inner_smul_right]
    have hob := orthonormal_iff_ite.mp bV.orthonormal α β
    change ⟪(bV α : TangentSpace I x), (bV β : TangentSpace I x)⟫_ℝ = _ at hob
    rw [hob]; split_ifs <;> field_simp [hpos.ne']
  refine ⟨OrthonormalBasis.mk hv'_ortho fun ⟨w, hw⟩ _ ↦ ?_, fun β ↦
    congrArg Subtype.val (congrFun (OrthonormalBasis.coe_mk hv'_ortho _) β)⟩
  have hw_ker : mfderiv I I WithMetric.ofWithMetric p' w ∈ (mfderiv I J φ x).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw ⊢
    have hc := DFunLike.congr_fun (WithMetric.mfderiv_comp_ofWithMetric (I' := J) φ p') w
    rw [ContinuousLinearMap.comp_apply] at hc; exact hc.symm.trans hw
  set w₀ : (mfderiv I J φ x).ker := ⟨mfderiv I I WithMetric.ofWithMetric p' w, hw_ker⟩
  have hw_eq : (⟨w, hw⟩ : (mfderiv I J φ' p').ker) = ∑ β, (bV.repr w₀ β * lam x) • v' β := by
    apply Subtype.ext; rw [Submodule.coe_sum]
    have hw0_val : (w₀ : TangentSpace I x) = ∑ β, bV.repr w₀ β • (bV β : TangentSpace I x) := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg (fun u : (mfderiv I J φ x).ker ↦ (u : TangentSpace I x)) (bV.sum_repr w₀).symm
    calc w = mfderiv I I (WithMetric.toWithMetric g') x (w₀ : TangentSpace I x) :=
          (WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric p' w).symm
      _ = ∑ β, bV.repr w₀ β • mfderiv I I (WithMetric.toWithMetric g') x (bV β) := by
          rw [hw0_val, map_sum]; exact Finset.sum_congr rfl fun β _ ↦ map_smul _ _ _
      _ = ∑ β, (((bV.repr w₀ β * lam x) • v' β : (mfderiv I J φ' p').ker) : TangentSpace I p') := by
          refine Finset.sum_congr rfl fun β _ ↦ ?_; dsimp only [v']
          rw [Submodule.coe_smul, hV_at β, smul_smul, mul_inv_cancel_right₀ hpos.ne']
  rw [hw_eq]
  exact Submodule.sum_mem _ fun β _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
end WithMetricHelpers

section BairdEellsFormula
variable {E H M F G N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N]
private theorem cast_finrank_ker_mfderiv_of_surjective {φ : M → N} {x : M}
    (hsurj : Surjective (mfderiv I J φ x)) : (Module.finrank ℝ (mfderiv I J φ x).ker : ℝ) =
      (Module.finrank ℝ E : ℝ) - (Module.finrank ℝ F : ℝ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (mfderiv I J φ x).toLinearMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
    TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace] at h1
  have hcast : (Module.finrank ℝ F : ℝ) + (Module.finrank ℝ (mfderiv I J φ x).ker : ℝ) =
      (Module.finrank ℝ E : ℝ) := by exact_mod_cast h1
  linarith

private theorem mfderiv_starProjection_orthogonal_ker (φ : M → N) (x : M)
    [RiemannianBundle (fun z : M ↦ TangentSpace I z)] (w : TangentSpace I x) :
    mfderiv I J φ x ((mfderiv I J φ x).kerᗮ.starProjection w) = mfderiv I J φ x w := by
  have hm : mfderiv I J φ x ((mfderiv I J φ x).ker.starProjection w) = 0 :=
    LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem _ _)
  conv_rhs => rw [← (mfderiv I J φ x).ker.starProjection_add_starProjection_orthogonal w]
  rw [map_add, hm, zero_add]

variable [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] {φ : M → N} {lam : M → ℝ}
private theorem mfderiv_verticalFiberTrace_rescale_field_term
    (hφ : IsHorizontallyConformalWith I J φ lam) (hlam_diff : ContMDiff I 𝓘(ℝ) ∞ lam)
    (g : ContMDiffRiemannianMetric I ∞ E (fun z : M ↦ TangentSpace I z))
    (hinner : ∀ z v w, g.inner z v w = RiemannianBundle.g.inner z v w)
    {f : M → ℝ} (hf_eq : f = fun z ↦ lam z ^ 2)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ z, 0 < f z) {Y : Π y : M, TangentSpace I y} {x : M}
    (hY_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun y ↦ TotalSpace.mk' E y (Y y)) x)
    (hY_ker : ∀ y, Y y ∈ (mfderiv I J φ y).ker) (hY_norm : ⟪Y x, Y x⟫_ℝ = 1) :
    let g' := g.rescale f hf hf_pos; let p' := WithMetric.toWithMetric g' x
    let Y' : Π q : WithMetric g', TangentSpace I q := fun q ↦
      (lam q.ofWithMetric)⁻¹ • mfderiv I I (WithMetric.toWithMetric g') q.ofWithMetric
        (Y q.ofWithMetric)
    mfderiv I J (φ ∘ WithMetric.ofWithMetric) p'
      (CovariantDerivative.leviCivitaConnection I (WithMetric g') Y' p' (Y' p')) =
      (lam x ^ 2)⁻¹ • mfderiv I J φ x (CovariantDerivative.leviCivitaConnection I M Y x (Y x)) -
        (lam x ^ 3)⁻¹ • mfderiv I J φ x (Manifold.mgradient I lam x) := by
  set g' := g.rescale f hf hf_pos; set p' := WithMetric.toWithMetric g' x
  let W' : Π q : WithMetric g', TangentSpace I q :=
    VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric g' → M) Y
  let Y' : Π q : WithMetric g', TangentSpace I q := fun q ↦
    (lam q.ofWithMetric)⁻¹ • mfderiv I I (WithMetric.toWithMetric g') q.ofWithMetric
      (Y q.ofWithMetric)
  let fn' : WithMetric g' → ℝ := fun q ↦ (lam q.ofWithMetric)⁻¹
  have hY'_eq : Y' = fn' • W' := funext fun q ↦ by
    change Y' q = fn' q • W' q; dsimp only [Y', fn', W']; rw [withMetric_mpullback_eq g' Y q]
  have hW'_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun q ↦ TotalSpace.mk' E q (W' q)) p' :=
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
    (withMetric_isometry g').mdifferentiableAt_mpullback hY_diff
  have hfn_diff : MDifferentiableAt I 𝓘(ℝ) fn' p' :=
    ((hlam_diff.inv₀ fun y ↦ (hφ.pos y).ne').comp WithMetric.contMDiff_ofWithMetric)
      |>.mdifferentiableAt (by simp)
  have hleib := (CovariantDerivative.leviCivitaConnection I (WithMetric g'))
    |>.isCovariantDerivativeOnUniv.leibniz hW'_diff hfn_diff
  change mfderiv I J (φ ∘ WithMetric.ofWithMetric) p'
    (CovariantDerivative.leviCivitaConnection I (WithMetric g') Y' p' (Y' p')) = _
  rw [hY'_eq, hleib]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
  have hdφ_Y : mfderiv I J φ x (Y x) = 0 := LinearMap.mem_ker.mp (hY_ker x)
  have hW'_ker : mfderiv I J (φ ∘ WithMetric.ofWithMetric) p' (W' p') = 0 := by
    change mfderiv I J (φ ∘ WithMetric.ofWithMetric) p'
      (VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric g' → M) Y p') = 0
    rw [withMetric_mpullback_eq g' Y p', WithMetric.mfderiv_comp_ofWithMetric,
      ContinuousLinearMap.comp_apply, WithMetric.ofWithMetric_toWithMetric,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric, hdφ_Y]
  rw [hW'_ker, smul_zero, add_zero]
  have hY'_p' : (fn' • W') p' = (lam x)⁻¹ • mfderiv I I (WithMetric.toWithMetric g') x (Y x) := by
    change fn' p' • W' p' = _; dsimp only [fn', W', p']
    rw [withMetric_mpullback_eq g' Y _, WithMetric.ofWithMetric_toWithMetric]
  have hfn'_p' : fn' p' = (lam x)⁻¹ := rfl
  rw [hY'_p', hfn'_p', map_smul, map_smul, smul_smul]
  have hφ'_apply (u : TangentSpace I p') : mfderiv I J (φ ∘ WithMetric.ofWithMetric) p' u =
      mfderiv I J φ x (mfderiv I I WithMetric.ofWithMetric p' u) := by
    rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply]
  rw [hφ'_apply, withMetric_leviCivita_mpullback g' hY_diff (Y x)]
  have hrescale := g.leviCivitaConnection_rescale_apply (by simp : (1 : ℕ∞ω) ≤ ∞) hf hf_pos
    hY_diff (Y x)
  have hcov_same : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
        ⟨g.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      CovariantDerivative.leviCivitaConnection I M Y x (Y x) +
        Manifold.conformalConnectionTensor I f x (Y x) (Y x)) =
      CovariantDerivative.leviCivitaConnection I M Y x (Y x) +
        Manifold.conformalConnectionTensor I f x (Y x) (Y x) := by
    have heq := riemannianBundle_of_inner_eq g hinner; dsimp only; congr!
  dsimp only [g']; rw [hrescale, hcov_same, map_add]
  have hpow : f = fun y ↦ lam y ^ (2 : ℝ) :=
    hf_eq.trans (funext fun y ↦ (Real.rpow_two (lam y)).symm)
  have hconf_tensor : Manifold.conformalConnectionTensor I f x (Y x) (Y x) =
      (2 : ℝ) • Manifold.conformalConnectionTensor I lam x (Y x) (Y x) := by
    rw [hpow, Manifold.conformalConnectionTensor_rpow
      (hlam_diff.mdifferentiableAt (by simp)) (hφ.pos x) 2, smul_apply, smul_apply]
  have hdφ_conf : mfderiv I J φ x (Manifold.conformalConnectionTensor I f x (Y x) (Y x)) =
      -(lam x)⁻¹ • mfderiv I J φ x (Manifold.mgradient I lam x) := by
    rw [hconf_tensor, map_smul, Manifold.conformalConnectionTensor_apply, map_smul, map_sub,
      map_add, map_smul, map_smul, hdφ_Y, smul_zero, add_zero, zero_sub, hY_norm, one_smul,
      smul_neg, smul_neg, smul_smul, neg_smul]
    congr 1; match_scalars; field_simp [(hφ.pos x).ne']
  rw [hdφ_conf, smul_add, neg_smul, smul_neg, smul_smul, ← sub_eq_add_neg]
  have hc1 : (lam x)⁻¹ * (lam x)⁻¹ = (lam x ^ 2)⁻¹ := by field_simp [(hφ.pos x).ne']
  have hc2 : (lam x ^ 2)⁻¹ * (lam x)⁻¹ = (lam x ^ 3)⁻¹ := by field_simp [(hφ.pos x).ne']
  rw [hc1, hc2]

variable [FiniteDimensional ℝ F] [I.Boundaryless] [IsManifold J ∞ N]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
private theorem mfderiv_verticalFiberTrace_rescale [Nontrivial F]
    (hφ : IsHorizontallyConformalWith I J φ lam) (x : M) :
    let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun z : M ↦ TangentSpace I z)
    let g' := g.rescale (fun z ↦ lam z ^ 2) hφ.contMDiff_dilation_sq
      (fun z ↦ sq_pos_of_pos (hφ.pos z))
    mfderiv I J (φ ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g' x)
      (Manifold.verticalFiberTrace I J (φ ∘ (WithMetric.ofWithMetric : WithMetric g' → M))
        (WithMetric.toWithMetric g' x)) =
      (lam x ^ 2)⁻¹ • mfderiv I J φ x (Manifold.verticalFiberTrace I J φ x) -
        (((Module.finrank ℝ E : ℝ) - (Module.finrank ℝ F : ℝ)) * (lam x ^ 3)⁻¹) •
          mfderiv I J φ x (Manifold.mgradient I lam x) := by
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun z : M ↦ TangentSpace I z)
  have hinner : ∀ z v w, g.inner z v w = RiemannianBundle.g.inner z v w :=
    fun z v w ↦ ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner z v w
  set f : M → ℝ := fun z ↦ lam z ^ 2 with hf_eq
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hφ.contMDiff_dilation_sq
  have hf_pos : ∀ z, 0 < f z := fun z ↦ sq_pos_of_pos (hφ.pos z)
  let g' := g.rescale f hf hf_pos
  have hsub : IsRiemannianSubmersion I J (φ ∘ (WithMetric.ofWithMetric : WithMetric g' → M)) :=
    hφ.isRiemannianSubmersion_rescale
  have hQ := (contMDiff_starProjection_ker hφ).mdifferentiableAt (by simp) (x := x)
  let bV := stdOrthonormalBasis ℝ (mfderiv I J φ x).ker
  let V : Fin (Module.finrank ℝ (mfderiv I J φ x).ker) → Π y : M, TangentSpace I y :=
    fun β y ↦ (mfderiv I J φ y).ker.starProjection
      (FiberBundle.extend E (bV β : TangentSpace I x) y)
  have hV_diff (β) : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E y (V β y)) x :=
    hQ.clm_bundle_apply (FiberBundle.mdifferentiableAt_extend I E _)
  have hV_ker (β) (y : M) : V β y ∈ (mfderiv I J φ y).ker := Submodule.starProjection_apply_mem _ _
  have hV_at (β) : (bV β : TangentSpace I x) = V β x := by
    dsimp only [V]
    rw [FiberBundle.extend_apply_self, Submodule.starProjection_eq_self_iff.mpr (bV β).2]
  have hlam_diff : ContMDiff I 𝓘(ℝ) ∞ lam := hφ.contMDiff_dilation
  have hinv_lam : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ (lam y)⁻¹) :=
    hlam_diff.inv₀ fun y ↦ (hφ.pos y).ne'
  let V' : Fin (Module.finrank ℝ (mfderiv I J φ x).ker) → Π q : WithMetric g', TangentSpace I q :=
    fun β q ↦ (lam q.ofWithMetric)⁻¹ •
      mfderiv I I (WithMetric.toWithMetric g') q.ofWithMetric (V β q.ofWithMetric)
  have hV'_ker (β) (q : WithMetric g') :
      V' β q ∈ (mfderiv I J (φ ∘ WithMetric.ofWithMetric) q).ker := by
    have hv0 : mfderiv I J φ q.ofWithMetric (V β q.ofWithMetric) = 0 :=
      LinearMap.mem_ker.mp (hV_ker β q.ofWithMetric)
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; dsimp only [V']
    rw [map_smul, WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
      WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric, hv0, smul_zero]
  have hV'_diff (β) : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun q ↦ TotalSpace.mk' E q (V' β q)) (WithMetric.toWithMetric g' x) := by
    have hpull : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (fun q ↦ TotalSpace.mk' E q
        (VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric g' → M) (V β) q))
        (WithMetric.toWithMetric g' x) :=
      let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g'.toRiemannianMetric⟩
      (withMetric_isometry g').mdifferentiableAt_mpullback (hV_diff β)
    let fn' : WithMetric g' → ℝ := fun q ↦ (lam q.ofWithMetric)⁻¹
    have hfn_diff : MDifferentiableAt I 𝓘(ℝ) fn' (WithMetric.toWithMetric g' x) :=
      (hinv_lam.comp WithMetric.contMDiff_ofWithMetric).mdifferentiableAt (by simp)
    refine (hfn_diff.smul_section hpull).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun q ↦ congrArg (TotalSpace.mk' E q) ?_)
    change V' β q =
      fn' q • VectorField.mpullback I I (WithMetric.ofWithMetric : WithMetric g' → M) (V β) q
    dsimp only [V', fn']; rw [withMetric_mpullback_eq g' (V β) q]
  obtain ⟨bV', hbV'⟩ := withMetric_rescale_vertical_basis g' (hφ.pos x)
    (fun v w ↦ by rw [ContMDiffRiemannianMetric.rescale_inner, hinner]; rfl) bV V hV_ker hV_at
  have htrace' := hsub.verticalFiberTrace_eq_sum_vertical_fields V' hV'_diff hV'_ker bV' hbV'
  have htrace := verticalFiberTrace_eq_sum_vertical_fields hφ V hV_diff hV_ker bV hV_at
  change mfderiv I J (φ ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g' x)
    (Manifold.verticalFiberTrace I J (φ ∘ WithMetric.ofWithMetric)
      (WithMetric.toWithMetric g' x)) = _
  rw [htrace', htrace, map_sum, map_sum, Finset.smul_sum]
  simp_rw [mfderiv_starProjection_orthogonal_ker]
  have hterm (β) : mfderiv I J (φ ∘ WithMetric.ofWithMetric) (WithMetric.toWithMetric g' x)
      (CovariantDerivative.leviCivitaConnection I (WithMetric g') (V' β)
        (WithMetric.toWithMetric g' x) (V' β (WithMetric.toWithMetric g' x))) =
      (lam x ^ 2)⁻¹ • mfderiv I J φ x
        (CovariantDerivative.leviCivitaConnection I M (V β) x (V β x)) -
      (lam x ^ 3)⁻¹ • mfderiv I J φ x (Manifold.mgradient I lam x) :=
    mfderiv_verticalFiberTrace_rescale_field_term hφ hlam_diff g hinner hf_eq hf hf_pos
      (hV_diff β) (hV_ker β)
      (by rw [← hV_at β, ← Submodule.coe_inner, real_inner_self_eq_norm_sq, bV.orthonormal.1 β,
        one_pow])
  rw [Finset.sum_congr rfl fun β _ ↦ hterm β, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    cast_finrank_ker_mfderiv_of_surjective (hφ.surjective_mfderiv x)]

variable [J.Boundaryless]
/-- **The Baird–Eells Formula for Horizontally Conformal Submersions.** For smooth boundaryless
Riemannian manifolds with `Nontrivial F` and a smooth horizontally conformal map `φ : M → N` with
positive dilation `lam : M → ℝ`, the tension field of `φ` at every `x : M` satisfies
`τ(φ)(x) = ((2 - Module.finrank ℝ F) * (lam x)⁻¹) • dφ_x(∇^M lam(x)) - dφ_x(H_𝒱(x))`. -/
theorem tensionField_eq [Nontrivial F] (hφ : IsHorizontallyConformalWith I J φ lam) (x : M) :
    Manifold.tensionField I J φ x =
      ((2 - (Module.finrank ℝ F : ℝ)) * (lam x)⁻¹) •
          mfderiv I J φ x (Manifold.mgradient I lam x) -
        mfderiv I J φ x (Manifold.verticalFiberTrace I J φ x) := by
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun z : M ↦ TangentSpace I z)
  have hinner : ∀ z v w, g.inner z v w = RiemannianBundle.g.inner z v w :=
    fun z v w ↦ ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner z v w
  let f : M → ℝ := fun z ↦ lam z ^ 2
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hφ.contMDiff_dilation_sq
  have hf_pos : ∀ z, 0 < f z := fun z ↦ sq_pos_of_pos (hφ.pos z)
  set g' := g.rescale f hf hf_pos; set p' : WithMetric g' := WithMetric.toWithMetric g' x
  set φ' : WithMetric g' → N := φ ∘ WithMetric.ofWithMetric
  have hsub : IsRiemannianSubmersion I J φ' := hφ.isRiemannianSubmersion_rescale
  have hφ2 : ContMDiffAt I J 2 φ x := (hφ.contMDiff.of_le (by simp)) x
  have hφ'2 : ContMDiffAt I J 2 φ' p' :=
    hφ2.comp p' WithMetric.contMDiff_ofWithMetric.contMDiffAt
  let bM := stdOrthonormalBasis ℝ (TangentSpace I x)
  let bN := stdOrthonormalBasis ℝ (TangentSpace J (φ x))
  let bM' := stdOrthonormalBasis ℝ (TangentSpace I p')
  symm; rw [Manifold.eq_tensionField_iff hφ2 bM]; intro u hu
  have huφ : ContMDiffAt I 𝓘(ℝ) 2 (u ∘ φ) x := hu.comp x hφ2
  have hlap_rescale := g.laplaceBeltrami_rescale (by simp : (1 : ℕ∞ω) ≤ ∞) hf hf_pos huφ
  have hlap_same : (let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
        ⟨g.toRiemannianMetric⟩
      let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      (f x)⁻¹ * (Manifold.laplaceBeltrami I (u ∘ φ) x + ((Module.finrank ℝ E : ℝ) - 2) / (2 * f x) *
        ⟪Manifold.mgradient I f x, Manifold.mgradient I (u ∘ φ) x⟫_ℝ)) =
      (lam x ^ 2)⁻¹ * (Manifold.laplaceBeltrami I (u ∘ φ) x + ((Module.finrank ℝ E : ℝ) - 2) /
        (2 * lam x ^ 2) * ⟪Manifold.mgradient I f x, Manifold.mgradient I (u ∘ φ) x⟫_ℝ) := by
    have heq := riemannianBundle_of_inner_eq g hinner; dsimp only [f]; congr!
  have hlap_wm := WithMetric.laplaceBeltrami_comp_ofWithMetric g' (by simp : (1 : ℕ∞ω) ≤ ∞) huφ
  dsimp only [g'] at hlap_wm; rw [hlap_rescale, hlap_same] at hlap_wm
  let B : TangentSpace J (φ x) →ₗ[ℝ] TangentSpace J (φ x) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (Manifold.hessian J u (φ x))
      (fun _ _ _ ↦ Manifold.hessian_add_left J u (φ x) _ _ _)
      (fun _ _ _ ↦ Manifold.hessian_smul_left J u (φ x) _ _ _)
      (fun _ _ _ ↦ Manifold.hessian_add_right J u (φ x) _ _ _)
      (fun _ _ _ ↦ Manifold.hessian_smul_right J u (φ x) _ _ _)
  have hsub_chain : Manifold.laplaceBeltrami I ((u ∘ φ) ∘ WithMetric.ofWithMetric) p' =
      ⟪Manifold.mgradient J u (φ x),
        -mfderiv I J φ' p' (Manifold.verticalFiberTrace I J φ' p')⟫_ℝ +
        ∑ j, Manifold.hessian J u (φ x) (bN j) (bN j) := by
    change Manifold.laplaceBeltrami I (u ∘ φ') p' = _
    have hsub_wc :=
      (isHorizontallyConformalWith_one_iff_isRiemannianSubmersion.mpr
        hsub).isHorizontallyWeaklyConformalWith
    have htr := (hsub_wc.isHorizontallyWeaklyConformalWith_mfderiv p').sum_bilinear_map_apply
      bM' bN B
    simp only [Pi.one_apply, one_pow, one_smul, B, LinearMap.mk₂_apply] at htr
    rw [Manifold.laplaceBeltrami_comp_manifold hφ'2 hu bM', hsub.tensionField_eq p']
    exact congrArg (_ + ·) htr
  have htr_M : ∑ i, Manifold.hessian J u (φ x)
      (mfderiv I J φ x (bM i)) (mfderiv I J φ x (bM i)) =
      lam x ^ 2 * ∑ j, Manifold.hessian J u (φ x) (bN j) (bN j) := by
    simpa only [B, LinearMap.mk₂_apply, smul_eq_mul] using
      (hφ.isHorizontallyWeaklyConformalWith.isHorizontallyWeaklyConformalWith_mfderiv x)
        |>.sum_bilinear_map_apply bM bN B
  have hgrad_f : Manifold.mgradient I f x = (2 * lam x) • Manifold.mgradient I lam x := by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * lam x) (lam x) := by
      simpa using hasDerivAt_pow 2 (lam x)
    exact Manifold.mgradient_comp_hasDerivAt hd (hφ.contMDiff_dilation.mdifferentiableAt (by simp))
  have hinner_grad : ⟪Manifold.mgradient I f x, Manifold.mgradient I (u ∘ φ) x⟫_ℝ =
      2 * lam x * ⟪Manifold.mgradient J u (φ x),
        mfderiv I J φ x (Manifold.mgradient I lam x)⟫_ℝ := by
    rw [hgrad_f, mgradient_comp_eq_mfderiv_adjoint (hu.mdifferentiableAt (by simp))
      (hφ.contMDiff.mdifferentiableAt (by simp)), real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hvft := mfderiv_verticalFiberTrace_rescale hφ x
  dsimp only [φ', p', g', g, f] at hsub_chain hvft hlap_wm
  rw [hsub_chain, hvft, hinner_grad] at hlap_wm
  have hmul := congrArg (lam x ^ 2 * ·) hlap_wm
  rw [mul_inv_cancel_left₀ (pow_ne_zero 2 (hφ.pos x).ne')] at hmul
  rw [eq_sub_of_add_eq hmul.symm, htr_M]
  simp only [inner_neg_right, inner_sub_right, real_inner_smul_right]
  field_simp [(hφ.pos x).ne']; ring

/-- **Surface-target Baird–Eells Theorem:** when `Module.finrank ℝ F = 2`, the gradient-dilation
term in the Baird–Eells formula vanishes identically, so `τ(φ)(x) = -dφ_x(H_𝒱(x))` for every
smooth horizontally conformal map `φ : M → N` between boundaryless Riemannian manifolds. -/
theorem tensionField_eq_of_finrank_eq_two (hφ : IsHorizontallyConformalWith I J φ lam)
    (hdim : Module.finrank ℝ F = 2) (x : M) :
    Manifold.tensionField I J φ x = -mfderiv I J φ x (Manifold.verticalFiberTrace I J φ x) := by
  let _ : Nontrivial F := Module.nontrivial_of_finrank_pos (hdim ▸ zero_lt_two)
  rw [tensionField_eq hφ x, hdim]; simp

/-- **Minimal-fiber harmonic map criterion onto surfaces:** when `Module.finrank ℝ F = 2`, a smooth
horizontally conformal map `φ : M → N` between boundaryless Riemannian manifolds is a harmonic map
if and only if its vertical fiber trace vanishes everywhere. -/
theorem isHarmonicMap_iff_verticalFiberTrace_eq_zero_of_finrank_eq_two
    (hφ : IsHorizontallyConformalWith I J φ lam) (hdim : Module.finrank ℝ F = 2) :
    Manifold.IsHarmonicMap I J φ ↔ ∀ x, Manifold.verticalFiberTrace I J φ x = 0 := by
  rw [Manifold.isHarmonicMap_iff, and_iff_right (hφ.contMDiff.of_le (by simp))]
  refine forall_congr' fun x ↦ ?_; rw [tensionField_eq_of_finrank_eq_two hφ hdim x, neg_eq_zero]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero]⟩
  have hrec := inv_sq_smul_adjoint_mfderiv_of_mem hφ x
    (Manifold.verticalFiberTrace_mem_orthogonal_ker φ x)
  rw [hx, map_zero, smul_zero] at hrec; exact hrec.symm

/-- **Minimal-fiber harmonic morphism theorem onto surfaces:** when `Module.finrank ℝ F = 2`, every
smooth horizontally conformal map `φ : M → N` between boundaryless Riemannian manifolds with
minimal fibers (`verticalFiberTrace = 0`) is a harmonic morphism. -/
theorem isHarmonicMorphism_of_verticalFiberTrace_eq_zero_of_finrank_eq_two
    (hφ : IsHorizontallyConformalWith I J φ lam) (hdim : Module.finrank ℝ F = 2)
    (hmin : ∀ x, Manifold.verticalFiberTrace I J φ x = 0) :
    Manifold.IsHarmonicMorphism I J φ :=
  hφ.isHorizontallyWeaklyConformalWith.isHarmonicMorphism_of_isHarmonicMap
    ((isHarmonicMap_iff_verticalFiberTrace_eq_zero_of_finrank_eq_two hφ hdim).mpr hmin)
end BairdEellsFormula

/-! ### 2. Domain-authentic `[Nontrivial]` witnesses -/
section Witnesses
private theorem mgradient_id_real (x : ℝ) :
    Manifold.mgradient 𝓘(ℝ, ℝ) (id : ℝ → ℝ) x = (NormedSpace.fromTangentSpace x).symm 1 :=
  (Manifold.mgradient_eq_gradient (id : ℝ → ℝ) x).trans (by simp [gradient_eq_deriv']; rfl)

/-- Conformally rescaled plane metric `e^{-2x} (dx² + dy²)` on `ℝ × ℝ`. -/
def expRescaledPlaneMetric :
    ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (ℝ × ℝ)
      (fun p : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (n := ∞)
    (F := ℝ × ℝ) (V := fun p : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p)).rescale
      (fun p : ℝ × ℝ ↦ Real.exp (-2 * p.1))
      (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul contMDiff_fst))
      (fun p ↦ Real.exp_pos (-2 * p.1))

/-- Definitional unfolding of `IsHorizontallyConformalWith.expRescaledPlaneMetric`. -/
theorem expRescaledPlaneMetric_def : expRescaledPlaneMetric =
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (n := ∞)
      (F := ℝ × ℝ) (V := fun p : ℝ × ℝ ↦ TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p)).rescale
        (fun p : ℝ × ℝ ↦ Real.exp (-2 * p.1))
        (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul contMDiff_fst))
        (fun p ↦ Real.exp_pos (-2 * p.1)) := by rw [expRescaledPlaneMetric]

@[simp, grind =] theorem expRescaledPlaneMetric_inner (p : ℝ × ℝ)
    (v w : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p) :
    expRescaledPlaneMetric.inner p v w = Real.exp (-2 * p.1) * ⟪v, w⟫_ℝ := by
  rw [expRescaledPlaneMetric_def, ContMDiffRiemannianMetric.rescale_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]; rfl

/-- **Conformal non-constant-dilation witness:** on `WithMetric expRescaledPlaneMetric`,
`Prod.fst ∘ WithMetric.ofWithMetric` is horizontally conformal with dilation `Real.exp ∘ fst` and
harmonic, with `verticalFiberTrace ≠ 0` cancelling `(2 - 1) λ⁻¹ dφ(∇λ) ≠ 0`. -/
theorem isHorizontallyConformalWith_and_verticalFiberTrace_ne_zero_expRescaledPlaneMetric :
    IsHorizontallyConformalWith (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        ((@Prod.fst ℝ ℝ) ∘ (WithMetric.ofWithMetric : WithMetric expRescaledPlaneMetric → ℝ × ℝ))
        ((fun p : ℝ × ℝ ↦ Real.exp p.1) ∘ WithMetric.ofWithMetric) ∧
      Manifold.IsHarmonicMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        ((@Prod.fst ℝ ℝ) ∘ (WithMetric.ofWithMetric : WithMetric expRescaledPlaneMetric → ℝ × ℝ)) ∧
      (∃ q : WithMetric expRescaledPlaneMetric,
        Manifold.verticalFiberTrace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
          ((@Prod.fst ℝ ℝ) ∘ (WithMetric.ofWithMetric :
            WithMetric expRescaledPlaneMetric → ℝ × ℝ)) q ≠ 0) := by
  let I2 := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)
  let g₀ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I2) (n := ∞) (F := ℝ × ℝ) (V := fun p : ℝ × ℝ ↦ TangentSpace I2 p)
  let φ : WithMetric expRescaledPlaneMetric → ℝ := (@Prod.fst ℝ ℝ) ∘ WithMetric.ofWithMetric
  have hconf : IsHorizontallyConformalWith I2 𝓘(ℝ, ℝ) φ
      ((fun p : ℝ × ℝ ↦ Real.exp p.1) ∘ WithMetric.ofWithMetric) := by
    have hl : ContMDiff I2 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ Real.exp p.1 ^ 2) :=
      (Real.contDiff_exp.contMDiff.comp contMDiff_fst).pow 2
    have hpos : ∀ p : ℝ × ℝ, 0 < Real.exp p.1 := fun p ↦ Real.exp_pos p.1
    rw [isHorizontallyConformalWith_iff_isRiemannianSubmersion_rescale
      expRescaledPlaneMetric hl hpos]
    have hg''_eq : expRescaledPlaneMetric.rescale (fun p : ℝ × ℝ ↦ Real.exp p.1 ^ 2) hl
        (fun p ↦ sq_pos_of_pos (hpos p)) = g₀ := by
      ext p u v
      rw [ContMDiffRiemannianMetric.rescale_inner, expRescaledPlaneMetric_inner,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      have hexp : Real.exp p.1 ^ 2 * Real.exp (-2 * p.1) = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [← mul_assoc, hexp, one_mul]; rfl
    rw [hg''_eq, ← isHorizontallyConformalWith_one_iff_isRiemannianSubmersion]
    change IsHorizontallyConformalWith I2 𝓘(ℝ, ℝ)
      ((@Prod.fst ℝ ℝ) ∘ WithMetric.ofWithMetric) ((1 : ℝ × ℝ → ℝ) ∘ WithMetric.ofWithMetric)
    rw [isHorizontallyConformalWith_comp_ofWithMetric_iff,
      isHorizontallyConformalWith_one_iff_isRiemannianSubmersion]
    exact isRiemannianSubmersion_fst
  have hharm : Manifold.IsHarmonicMap I2 𝓘(ℝ, ℝ) φ := by
    rw [Manifold.isHarmonicMap_scalar_iff]
    have hsmooth : ContMDiff I2 𝓘(ℝ, ℝ) ∞ φ := contMDiff_fst.comp WithMetric.contMDiff_ofWithMetric
    refine ⟨hsmooth.of_le (by simp), fun q ↦ ?_⟩
    obtain ⟨p, rfl⟩ : ∃ p, WithMetric.toWithMetric expRescaledPlaneMetric p = q :=
      ⟨q.ofWithMetric, WithMetric.toWithMetric_ofWithMetric _ q⟩
    rw [WithMetric.laplaceBeltrami_comp_ofWithMetric expRescaledPlaneMetric
      (by simp : (1 : ℕ∞ω) ≤ ∞) contMDiffAt_fst]
    have hres := g₀.laplaceBeltrami_rescale (by simp : (1 : ℕ∞ω) ≤ ∞)
      (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul contMDiff_fst))
      (fun z ↦ Real.exp_pos (-2 * z.1)) (u := @Prod.fst ℝ ℝ) (x := p) contMDiffAt_fst
    have hdim2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    rw [expRescaledPlaneMetric_def, hres, hdim2]
    have hlap0 : Manifold.laplaceBeltrami I2 (@Prod.fst ℝ ℝ) p = 0 :=
      (Manifold.isHarmonicMap_scalar_iff.mp verticalFiberTrace_fst_eq_zero.2.2.1).2 p
    have hsame : (let _ : RiemannianBundle (fun z : ℝ × ℝ ↦ TangentSpace I2 z) :=
          ⟨g₀.toRiemannianMetric⟩
        let _ : IsContMDiffRiemannianBundle I2 1 (ℝ × ℝ) (fun z : ℝ × ℝ ↦ TangentSpace I2 z) :=
          IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
        Manifold.laplaceBeltrami I2 (@Prod.fst ℝ ℝ) p) =
        Manifold.laplaceBeltrami I2 (@Prod.fst ℝ ℝ) p := by
      have heq := riemannianBundle_of_inner_eq g₀
        (fun z v w ↦ ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner z v w)
      dsimp only; congr!
    dsimp only at hsame ⊢; rw [hsame, hlap0]; ring
  refine ⟨hconf, hharm, ?_⟩
  let q₀ := WithMetric.toWithMetric expRescaledPlaneMetric (0, 0)
  refine ⟨q₀, fun hvft0 ↦ ?_⟩
  have hbe := tensionField_eq hconf q₀
  rw [(Manifold.isHarmonicMap_iff.mp hharm).2 q₀, hvft0, map_zero, sub_zero, Module.finrank_self,
    Nat.cast_one] at hbe
  let lam := (fun p : ℝ × ℝ ↦ Real.exp p.1) ∘
    (WithMetric.ofWithMetric : WithMetric expRescaledPlaneMetric → ℝ × ℝ)
  have hlam : lam = Real.exp ∘ φ := rfl
  have hpair : ⟪(NormedSpace.fromTangentSpace (φ q₀)).symm 1,
      mfderiv I2 𝓘(ℝ, ℝ) φ q₀ (Manifold.mgradient I2 lam q₀)⟫_ℝ = 1 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← mgradient_id_real (φ q₀),
      ← mgradient_comp_eq_mfderiv_adjoint (u := id) mdifferentiableAt_id
        (hconf.contMDiff.mdifferentiableAt (by simp)), Function.id_comp]
    have hgrad_lam : Manifold.mgradient I2 lam q₀ =
        Real.exp (φ q₀) • Manifold.mgradient I2 φ q₀ := by
      rw [hlam]; simpa using Manifold.mgradient_comp_hasDerivAt (Real.hasDerivAt_exp (φ q₀))
        (hconf.contMDiff.mdifferentiableAt (by simp))
    have hin := hconf.isHorizontallyWeaklyConformalWith.inner_mgradient_comp (x := q₀)
      (u := id) (v := id) mdifferentiableAt_id mdifferentiableAt_id
    rw [Function.id_comp, mgradient_id_real, Manifold.inner_tangentSpace_vectorSpace,
      ContinuousLinearEquiv.apply_symm_apply, RCLike.inner_apply, conj_trivial, mul_one,
      mul_one] at hin
    rw [hgrad_lam, real_inner_smul_right, hin]; simp [φ, q₀]
  have hzero_vec : mfderiv I2 𝓘(ℝ, ℝ) φ q₀ (Manifold.mgradient I2 lam q₀) = 0 :=
    (smul_eq_zero.mp hbe.symm).resolve_left
      (mul_ne_zero (by norm_num) (inv_ne_zero (Real.exp_pos _).ne'))
  rw [hzero_vec, inner_zero_right] at hpair; norm_num at hpair

/-- **Negative Riemannian-submersion witness:** `(p ↦ Real.exp (-p.1)) ∘ WithMetric.ofWithMetric`
on `WithMetric expRescaledPlaneMetric` is a smooth Riemannian submersion with
`verticalFiberTrace ≠ 0`, `¬ IsHarmonicMap`, and `¬ IsHarmonicMorphism`. -/
theorem not_isHarmonicMap_expNeg_fst_expRescaledPlaneMetric :
    IsRiemannianSubmersion (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        ((fun p : ℝ × ℝ ↦ Real.exp (-p.1)) ∘
          (WithMetric.ofWithMetric : WithMetric expRescaledPlaneMetric → ℝ × ℝ)) ∧
      (∃ q : WithMetric expRescaledPlaneMetric,
        Manifold.verticalFiberTrace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
          ((fun p : ℝ × ℝ ↦ Real.exp (-p.1)) ∘
            (WithMetric.ofWithMetric : WithMetric expRescaledPlaneMetric → ℝ × ℝ)) q ≠ 0) ∧
      ¬ Manifold.IsHarmonicMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
          ((fun p : ℝ × ℝ ↦ Real.exp (-p.1)) ∘
            (WithMetric.ofWithMetric : WithMetric expRescaledPlaneMetric → ℝ × ℝ)) ∧
      ¬ Manifold.IsHarmonicMorphism (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
          ((fun p : ℝ × ℝ ↦ Real.exp (-p.1)) ∘
            (WithMetric.ofWithMetric : WithMetric expRescaledPlaneMetric → ℝ × ℝ)) := by
  let I2 := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)
  let g₀ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I2) (n := ∞) (F := ℝ × ℝ) (V := fun p : ℝ × ℝ ↦ TangentSpace I2 p)
  let h : ℝ → ℝ := Real.exp ∘ Neg.neg
  let f₀ : ℝ × ℝ → ℝ := h ∘ Prod.fst
  obtain ⟨hconf_φ, hharm_φ, _⟩ :=
    isHorizontallyConformalWith_and_verticalFiberTrace_ne_zero_expRescaledPlaneMetric
  have hh_conf : IsHorizontallyConformalWith 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h h := by
    rw [isHorizontallyConformalWith_iff, isHorizontallyWeaklyConformalWith_modelSpace_iff]
    have hdiff : ContDiff ℝ ∞ h := Real.contDiff_exp.comp contDiff_neg
    refine ⟨hdiff.contMDiff, ⟨hdiff.differentiable (by simp), fun t ↦ ?_⟩,
      fun t ↦ Real.exp_pos (-t)⟩
    have hd : HasDerivAt h (-h t) t := by
      simpa [h] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have hnn : 0 ≤ h t := (Real.exp_pos (-t)).le
    rw [hd.hasFDerivAt.fderiv,
      ContinuousLinearMap.isHorizontallyWeaklyConformalWith_iff_inner_adjoint hnn]
    intro u v
    have hadj : ContinuousLinearMap.adjoint (ContinuousLinearMap.toSpanSingleton ℝ (-h t)) =
        (-h t) • ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun _ ↦ ext_inner_left ℝ fun z ↦ by
        rw [ContinuousLinearMap.adjoint_inner_right]; simp [RCLike.inner_apply]; ring
    rw [hadj]; simp [RCLike.inner_apply]; ring
  have hf₀_conf : IsHorizontallyConformalWith I2 𝓘(ℝ, ℝ) f₀ f₀ := by
    have hc := hh_conf.comp isHorizontallyConformalWith_fst
    have hlam : (fun p : ℝ × ℝ ↦ h p.1 * (1 : ℝ × ℝ → ℝ) p) = f₀ := funext fun _ ↦ mul_one _
    rwa [hlam] at hc
  have hl : ContMDiff I2 𝓘(ℝ) ∞ (fun p : ℝ × ℝ ↦ f₀ p ^ 2) := hf₀_conf.contMDiff_dilation_sq
  have hpos : ∀ p : ℝ × ℝ, 0 < f₀ p := fun p ↦ Real.exp_pos (-p.1)
  have hg_eq : expRescaledPlaneMetric = g₀.rescale (fun p : ℝ × ℝ ↦ f₀ p ^ 2) hl
      (fun p ↦ sq_pos_of_pos (hpos p)) := by
    ext p u v
    rw [expRescaledPlaneMetric_inner, ContMDiffRiemannianMetric.rescale_inner,
      ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
    dsimp only [f₀, h, Function.comp_apply]; rw [sq, ← Real.exp_add]; ring_nf; rfl
  have hsub : IsRiemannianSubmersion I2 𝓘(ℝ, ℝ)
      (f₀ ∘ (WithMetric.ofWithMetric : WithMetric expRescaledPlaneMetric → ℝ × ℝ)) := by
    rw [hg_eq, ← isHorizontallyConformalWith_iff_isRiemannianSubmersion_rescale g₀ hl hpos,
      isHorizontallyConformalWith_comp_ofWithMetric_iff]
    exact hf₀_conf
  let q₀ := WithMetric.toWithMetric expRescaledPlaneMetric (0, 0)
  have hlap_ψ : Manifold.laplaceBeltrami I2 ((fun p : ℝ × ℝ ↦ Real.exp (-p.1)) ∘
      (WithMetric.ofWithMetric : WithMetric expRescaledPlaneMetric → ℝ × ℝ)) q₀ = 1 := by
    let φ : WithMetric expRescaledPlaneMetric → ℝ := (@Prod.fst ℝ ℝ) ∘ WithMetric.ofWithMetric
    change Manifold.laplaceBeltrami I2 (h ∘ φ) q₀ = 1
    have hhh : ContDiffOn ℝ 2 h Set.univ := (Real.contDiff_exp.comp contDiff_neg).contDiffOn
    rw [Manifold.laplaceBeltrami_comp I2 isOpen_univ hhh
      ((Manifold.isHarmonicMap_scalar_iff.mp hharm_φ).1) (fun _ ↦ mem_univ _) q₀,
      (Manifold.isHarmonicMap_scalar_iff.mp hharm_φ).2 q₀, mul_zero, zero_add]
    have hd1 : deriv h = -h := funext fun t ↦ by
      simpa [h] using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).deriv
    have hd2 : deriv (deriv h) 0 = 1 := by
      rw [hd1]
      have hd_neg := ((Real.hasDerivAt_exp (-(0 : ℝ))).comp (0 : ℝ) (hasDerivAt_neg 0)).neg.deriv
      simpa [h] using hd_neg
    have hin := hconf_φ.isHorizontallyWeaklyConformalWith.inner_mgradient_comp (x := q₀)
      (u := id) (v := id) mdifferentiableAt_id mdifferentiableAt_id
    rw [Function.id_comp, mgradient_id_real, Manifold.inner_tangentSpace_vectorSpace,
      ContinuousLinearEquiv.apply_symm_apply, RCLike.inner_apply, conj_trivial,
      real_inner_self_eq_norm_sq] at hin
    change deriv (deriv h) (φ q₀) * ‖Manifold.mgradient I2 φ q₀‖ ^ 2 = 1
    have hφ0 : φ q₀ = 0 := rfl
    rw [hφ0, hd2]; dsimp only [φ]; rw [hin]; simp [q₀]
  have hnot_harm : ¬ Manifold.IsHarmonicMap I2 𝓘(ℝ, ℝ)
      ((fun p : ℝ × ℝ ↦ Real.exp (-p.1)) ∘
        (WithMetric.ofWithMetric : WithMetric expRescaledPlaneMetric → ℝ × ℝ)) := by
    rw [Manifold.isHarmonicMap_scalar_iff]; rintro ⟨_, h0⟩; linarith [h0 q₀, hlap_ψ]
  have hnot_vft : ∃ q, Manifold.verticalFiberTrace I2 𝓘(ℝ, ℝ)
      ((fun p : ℝ × ℝ ↦ Real.exp (-p.1)) ∘
        (WithMetric.ofWithMetric : WithMetric expRescaledPlaneMetric → ℝ × ℝ)) q ≠ 0 := by
    by_contra! hall; exact hnot_harm (hsub.isHarmonicMap_iff_verticalFiberTrace_eq_zero.mpr hall)
  refine ⟨hsub, hnot_vft, hnot_harm, fun hmorph ↦ ?_⟩
  have hid_harm : ∀ y ∈ (Set.univ : Set ℝ),
      Manifold.laplaceBeltrami 𝓘(ℝ, ℝ) (id : ℝ → ℝ) y = 0 := fun y _ ↦ by
    simpa [Manifold.tensionField_id] using
      (Manifold.tensionField_scalar (I := 𝓘(ℝ, ℝ)) (f := id) (x := y) contMDiffAt_id).symm
  have hpull := ((Manifold.isHarmonicMorphism_iff.mp hmorph).2 Set.univ isOpen_univ id
    contMDiff_id.contMDiffOn hid_harm).2 q₀ (mem_univ q₀)
  rw [Function.id_comp] at hpull; linarith [hpull, hlap_ψ]
end Witnesses
end IsHorizontallyConformalWith
end
