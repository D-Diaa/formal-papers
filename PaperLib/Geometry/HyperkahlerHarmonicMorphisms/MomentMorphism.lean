/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.QuaternionicHopf
public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.VerticalFiberTrace

import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.BairdEells
import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.FugledeIshihara
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Smoothness

/-!
# Hyperkähler Moment Harmonic Morphisms and Open-Set Fiber Curvature Balance

Synthesis of hyperkähler moment map geometry with the Fuglede–Ishihara and Baird–Eells theorems:
every scalar-triple or Lie-algebra-evaluated hyperkähler moment map on a `T2Space` hyperkähler
manifold is a harmonic morphism intertwining the Laplace–Beltrami operator with squared dilation
`x ↦ ‖X x‖ ^ 2`, and on any open subset where `X` is nowhere vanishing its projected fiber mean
curvature balances `-‖X x‖⁻¹ • dμ_x(∇ ‖X‖(x))`. Applied to the Euclidean quaternionic Hopf map
`quaternionicHopf`, this yields explicit radial fiber curvature `-(2 * (‖q‖ ^ 2)⁻¹) • π_Hopf(q)`
and non-minimal fibers on `ℍ \ {0}`.

## Main declarations

* `IsHorizontallyWeaklyConformalWith.tensionField_eq_of_isOpen` and
  `IsHorizontallyWeaklyConformalWith.tensionField_eq_of_pos`: open-subset and pointwise
  non-critical Baird–Eells tension-field formulas for smooth horizontally weakly conformal maps.
* `SmoothHypercomplexStructure.momentMapAtElement`,
  `SmoothHypercomplexStructure.IsHyperkahlerMomentMap.isCircleMomentMap`,
  `SmoothHypercomplexStructure.IsCircleMomentMap.isHarmonicMorphism`, and
  `SmoothHypercomplexStructure.IsCircleMomentMap.laplaceBeltrami_comp`: Lie-algebra scalar-triple
  evaluation, harmonic morphism structure, and Laplace–Beltrami intertwining.
* `SmoothHypercomplexStructure.IsCircleMomentMap.mfderiv_verticalFiberTrace_eq_of_isOpen`,
  `SmoothHypercomplexStructure.IsCircleMomentMap.mfderiv_verticalFiberTrace_eq_of_ne_zero`,
  `SmoothHypercomplexStructure.IsCircleMomentMap.verticalFiberTrace_eq_of_ne_zero`, and
  `SmoothHypercomplexStructure.IsCircleMomentMap.verticalFiberTrace_eq_of_forall_ne_zero`:
  projected and horizontal fiber mean curvature balance on non-vanishing open subsets and points.
* `SmoothHypercomplexStructure.quaternionicHopf_laplaceBeltrami_comp`,
  `SmoothHypercomplexStructure.mfderiv_verticalFiberTrace_quaternionicHopf_of_ne_zero`,
  `SmoothHypercomplexStructure.quaternionicHopf_smul`,
SmoothHypercomplexStructure.fromTangentSpace_mfderiv_verticalFiberTrace_quaternionicHopf_of_ne_zero,
  and `SmoothHypercomplexStructure.verticalFiberTrace_quaternionicHopfOne_one_ne_zero`:
  Laplacian intertwining and exact non-zero fiber mean curvature for the Euclidean quaternionic
  Hopf map.
-/

public section
noncomputable section

namespace IsHorizontallyWeaklyConformalWith

open Bundle Function Manifold Set TauCeti TopologicalSpace WithLp
open scoped ContDiff InnerProductSpace Manifold Quaternion RealInnerProductSpace TauCeti Topology

/-! ### 1. Local-isometry transport and open-set Baird–Eells formula -/

private lemma starProjection_orthogonal_ker_of_pos {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {L : E₁ →L[ℝ] E₂} {c : ℝ} (hL : L.IsHorizontallyWeaklyConformalWith c) (hc : 0 < c) (v : E₁) :
    L.kerᗮ.starProjection v = (c ^ 2)⁻¹ • ContinuousLinearMap.adjoint L (L v) := by
  set z : E₁ := (c ^ 2)⁻¹ • ContinuousLinearMap.adjoint L (L v)
  have hz : z ∈ L.kerᗮ :=
    Submodule.smul_mem _ _ (ContinuousLinearMap.adjoint_apply_mem_orthogonal_ker L (L v))
  have hvz : v - z ∈ L.ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
    have hcomp := DFunLike.congr_fun hL.comp_adjoint_eq (L v)
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply] at hcomp
    dsimp only [z]; rw [map_smul, hcomp, inv_smul_smul₀ (pow_ne_zero 2 hc.ne'), sub_self]
  conv_lhs => rw [(add_sub_cancel z v).symm]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hz,
    Submodule.starProjection_orthogonal_apply_eq_zero hvz, add_zero]

private lemma isHorizontallyWeaklyConformalWith_of_localIsometry {E H M E' H' P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'}
    [TopologicalSpace P] [ChartedSpace H' P] [RiemannianBundle (fun p : P ↦ TangentSpace K p)]
    {ι : P → M} (hι : IsLocalRiemannianIsometry K I ι) :
    IsHorizontallyWeaklyConformalWith K I ι 1 :=
  isHorizontallyWeaklyConformalWith_iff.mpr fun p ↦
    isHorizontallyWeaklyConformalAtWith_iff.mpr
      ⟨hι.mdifferentiableAt p, ContinuousLinearMap.isHorizontallyWeaklyConformalWith_iff.mpr
        ⟨zero_le_one, by norm_num, fun _ ↦ ⟨hι.mfderiv_surjective p, fun u _ v _ ↦ by
          rw [Pi.one_apply, one_pow, one_mul]; exact hι.inner_mfderiv p u v⟩⟩⟩

section FiberTraceIsometry
variable {E H M E' H' P F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P]
  [IsManifold K ∞ P] [RiemannianBundle (fun p : P ↦ TangentSpace K p)]
  [IsContMDiffRiemannianBundle K ∞ E' (fun p : P ↦ TangentSpace K p)]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]

private lemma mfderiv_verticalFiberTrace_comp_localIsometry
    {ι : P → M} (hι : IsLocalRiemannianIsometry K I ι) {φ : M → N} {p : P}
    (hφ : MDifferentiable I J φ)
    (hP_P : MDifferentiableAt K (K.prod 𝓘(ℝ, E' →L[ℝ] E')) (fun q ↦ TotalSpace.mk' (E' →L[ℝ] E')
      (E := fun z : P ↦ TangentSpace K z →L[ℝ] TangentSpace K z) q
      (mfderiv K J (φ ∘ ι) q).kerᗮ.starProjection) p)
    (hP_M : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (mfderiv I J φ y).kerᗮ.starProjection) (ι p)) :
    mfderiv K I ι p (Manifold.verticalFiberTrace K J (φ ∘ ι) p) =
      Manifold.verticalFiberTrace I J φ (ι p) := by
  let _ : IsManifold K 2 P := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle K 1 E' (fun q : P ↦ TangentSpace K q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hid : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (ContinuousLinearMap.id ℝ (TangentSpace I y))) (ι p) :=
    ((TauCeti.contMDiff_hom_bundle_iff _).mpr contMDiff_id) (ι p)
  have hQ_M : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (mfderiv I J φ y).ker.starProjection) (ι p) := by
    refine ((hid.sub_section hP_M).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_))
      |>.mdifferentiableAt (by simp)
    congr 1; ext v; simp [Submodule.starProjection_orthogonal_val]
  let bV := stdOrthonormalBasis ℝ (mfderiv I J φ (ι p)).ker
  let V : Fin (Module.finrank ℝ (mfderiv I J φ (ι p)).ker) → Π y : M, TangentSpace I y :=
    fun β y ↦ (mfderiv I J φ y).ker.starProjection
      (FiberBundle.extend E (bV β : TangentSpace I (ι p)) y)
  have hV_diff (β) : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y ↦ TotalSpace.mk' E y (V β y)) (ι p) :=
    hQ_M.clm_bundle_apply (FiberBundle.mdifferentiableAt_extend I E _)
  have hV_ker (β) (y : M) : V β y ∈ (mfderiv I J φ y).ker := Submodule.starProjection_apply_mem _ _
  have hV_at (β) : (bV β : TangentSpace I (ι p)) = V β (ι p) := by
    dsimp only [V]
    rw [FiberBundle.extend_apply_self, Submodule.starProjection_eq_self_iff.mpr (bV β).2]
  let V' : Fin (Module.finrank ℝ (mfderiv I J φ (ι p)).ker) → Π q : P, TangentSpace K q :=
    fun β ↦ VectorField.mpullback K I ι (V β)
  have hV'_diff (β) : MDifferentiableAt K (K.prod 𝓘(ℝ, E'))
      (fun q ↦ TotalSpace.mk' E' q (V' β q)) p := hι.mdifferentiableAt_mpullback (hV_diff β)
  have hV'_ker (β) (q : P) : V' β q ∈ (mfderiv K J (φ ∘ ι) q).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      mfderiv_comp_apply q (hφ (ι q)) (hι.mdifferentiableAt q)]
    dsimp only [V']; rw [hι.mfderiv_apply_mpullback]; exact LinearMap.mem_ker.mp (hV_ker β (ι q))
  obtain ⟨e, he⟩ := hι.exists_linearIsometryEquiv_eq_mfderiv p
  have he_ker (w : TangentSpace K p) :
      w ∈ (mfderiv K J (φ ∘ ι) p).ker ↔ e w ∈ (mfderiv I J φ (ι p)).ker := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe, he, mfderiv_comp_apply p (hφ (ι p)) (hι.mdifferentiableAt p)]
  let eKer : (mfderiv K J (φ ∘ ι) p).ker ≃ₗᵢ[ℝ] (mfderiv I J φ (ι p)).ker :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨e w, (he_ker w).mp hw⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨e.symm u, (he_ker (e.symm u)).mpr (by rwa [e.apply_symm_apply])⟩
      left_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.symm_apply_apply w)
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.apply_symm_apply u)
      map_add' := fun _ _ ↦ Subtype.ext (e.map_add _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (e.map_smul _ _)
      norm_map' := fun ⟨w, _⟩ ↦ e.norm_map w }
  let bV' := bV.map eKer.symm
  have hbV' (β) : (bV' β : TangentSpace K p) = V' β p := by
    apply hι.mfderiv_injective p
    dsimp only [V']; rw [hι.mfderiv_apply_mpullback, ← hV_at β, OrthonormalBasis.map_apply, ← he]
    exact e.apply_symm_apply (bV β : TangentSpace I (ι p))
  have hproj (w : TangentSpace K p) :
      mfderiv K I ι p ((mfderiv K J (φ ∘ ι) p).kerᗮ.starProjection w) =
        (mfderiv I J φ (ι p)).kerᗮ.starProjection (mfderiv K I ι p w) := by
    set u := (mfderiv K J (φ ∘ ι) p).kerᗮ.starProjection w
    have hu_mem : mfderiv K I ι p u ∈ (mfderiv I J φ (ι p)).kerᗮ := by
      rw [Submodule.mem_orthogonal]; intro z hz
      have hz' : e.symm z ∈ (mfderiv K J (φ ∘ ι) p).ker :=
        (he_ker (e.symm z)).mpr (by rwa [e.apply_symm_apply])
      rw [← e.apply_symm_apply z, he (e.symm z), hι.inner_mfderiv]
      exact Submodule.inner_right_of_mem_orthogonal hz' (Submodule.starProjection_apply_mem _ _)
    have hdiff_mem : mfderiv K I ι p (w - u) ∈ (mfderiv I J φ (ι p)).ker := by
      rw [← he]; exact (he_ker (w - u)).mp (by simp [u])
    conv_rhs => rw [show mfderiv K I ι p w = mfderiv K I ι p u + mfderiv K I ι p (w - u) by
      rw [← map_add, add_sub_cancel]]
    rw [map_add, Submodule.starProjection_eq_self_iff.mpr hu_mem,
      Submodule.starProjection_orthogonal_apply_eq_zero hdiff_mem, add_zero]
  rw [Manifold.verticalFiberTrace_eq_sum_vertical_fields_of_mdifferentiableAt hP_P V' hV'_diff
      hV'_ker bV' hbV',
    Manifold.verticalFiberTrace_eq_sum_vertical_fields_of_mdifferentiableAt
      (hP_M.mdifferentiableAt (by simp)) V hV_diff hV_ker bV hV_at, map_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  dsimp only [V']
  rw [hproj, hι.mfderiv_leviCivitaConnection_mpullback (hV_diff β), hι.mfderiv_apply_mpullback]
end FiberTraceIsometry

section OpenBairdEells
variable {E H M E' H' P F G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace N] [ChartedSpace G N]
  [IsManifold J ∞ N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

private lemma contMDiffAt_starProjection_orthogonal_ker_of_isOpen [Nontrivial F]
    {φ : M → N} {lam : M → ℝ} (hφ : ContMDiff I J ∞ φ)
    (hwc : IsHorizontallyWeaklyConformalWith I J φ lam)
    {U : Set M} (hU : IsOpen U) (hpos : ∀ y ∈ U, 0 < lam y) {x : M} (hx : x ∈ U) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y
      (mfderiv I J φ y).kerᗮ.starProjection) x := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ := fun y : M ↦ VectorBundle.finiteDimensional ℝ E (TangentSpace I) y
  let _ := fun w : N ↦ VectorBundle.finiteDimensional ℝ F (TangentSpace J) w
  let e := trivializationAt E (TangentSpace I) x
  let W : Set M := e.baseSet ∩ U
  have hW_open : IsOpen W := e.open_baseSet.inter hU
  have hxW : x ∈ W := ⟨FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x, hx⟩
  have hinv : ∀ y ∈ W, ContMDiffAt I 𝓘(ℝ) ∞ (fun z ↦ (lam z ^ 2)⁻¹) y := fun y hy ↦
    (hwc.contMDiff_dilation_sq hφ y).inv₀ (pow_ne_zero 2 (hpos y hy.2).ne')
  have hs := Manifold.contMDiffOn_hom_of_localFrame (I := I) (n := ∞) (e := e) (e' := e)
    (Module.finBasis ℝ E) (f := id) contMDiffOn_id (fun _ hy ↦ ⟨hy.1, hy.1⟩) (u := W)
    (A := fun y ↦ (mfderiv I J φ y).kerᗮ.starProjection) (by
      intro j y hy
      have hX := (e.contMDiffOn_localFrame_baseSet (I := I) ∞
        (Module.finBasis ℝ E) j).contMDiffAt (e.open_baseSet.mem_nhds hy.1)
      have hφy := hφ y
      have hdf : ContMDiffAt I (J.prod 𝓘(ℝ, F)) ∞ (fun z ↦ TotalSpace.mk' F (φ z)
          (mfderiv I J φ z (e.localFrame (Module.finBasis ℝ E) j z))) y := by
        simpa only [Function.comp_def, tangentMap] using
          (hφy.contMDiffAt_tangentMap le_rfl).comp y hX
      have hev : ∀ᶠ z in 𝓝 y, TotalSpace.mk' E z ((mfderiv I J φ z).kerᗮ.starProjection
          (e.localFrame (Module.finBasis ℝ E) j z)) = TotalSpace.mk' E z
            ((lam z ^ 2)⁻¹ • ContinuousLinearMap.adjoint (mfderiv I J φ z)
              (mfderiv I J φ z (e.localFrame (Module.finBasis ℝ E) j z))) := by
        filter_upwards [hW_open.mem_nhds hy] with z hz
        exact congrArg (TotalSpace.mk' E z) (starProjection_orthogonal_ker_of_pos
          (hwc.isHorizontallyWeaklyConformalWith_mfderiv z) (hpos z hz.2) _)
      exact (((hinv y hy).smul_section (hφy.mfderiv_adjoint_apply
        (W := fun z ↦ mfderiv I J φ z (e.localFrame (Module.finBasis ℝ E) j z)) hdf)
        |>.congr_of_eventuallyEq hev).contMDiffWithinAt))
  exact hs.contMDiffAt (hW_open.mem_nhds hxW)

private lemma tensionField_comp_localIsometry
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P]
    [IsManifold K ∞ P] [RiemannianBundle (fun p : P ↦ TangentSpace K p)]
    [IsContMDiffRiemannianBundle K ∞ E' (fun p : P ↦ TangentSpace K p)] [J.Boundaryless]
    {ι : P → M} (hι : IsLocalRiemannianIsometry K I ι) {φ : M → N} {p : P}
    (hφ : ContMDiffAt I J 2 φ (ι p)) :
    Manifold.tensionField K J (φ ∘ ι) p = Manifold.tensionField I J φ (ι p) := by
  let _ : IsManifold K 2 P := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold J 2 N := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle K 1 E' (fun q : P ↦ TangentSpace K q) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun z : M ↦ TangentSpace I z) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  obtain ⟨e, he⟩ := hι.exists_linearIsometryEquiv_eq_mfderiv p
  let b := stdOrthonormalBasis ℝ (TangentSpace I (ι p))
  let b' := b.map e.symm
  have hcomp2 : ContMDiffAt K J 2 (φ ∘ ι) p := hφ.comp p (hι.contMDiff.contMDiffAt.of_le (by simp))
  symm; rw [Manifold.eq_tensionField_iff hcomp2 b']; intro u hu
  have hb' (i) : mfderiv K I ι p (b' i) = b i := by
    rw [OrthonormalBasis.map_apply, ← he, e.apply_symm_apply]
  have hlap : Manifold.laplaceBeltrami K ((u ∘ φ) ∘ ι) p =
      Manifold.laplaceBeltrami I (u ∘ φ) (ι p) := by
    rw [Manifold.laplaceBeltrami_eq_sum_hessian K _ p b',
      Manifold.laplaceBeltrami_eq_sum_hessian I (u ∘ φ) (ι p) b]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [hι.hessian_comp (hu.comp (ι p) hφ), hb']
  change Manifold.laplaceBeltrami K ((u ∘ φ) ∘ ι) p = _
  rw [hlap, Manifold.laplaceBeltrami_comp_manifold hφ hu b]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [mfderiv_comp_apply p (hφ.mdifferentiableAt (by simp)) (hι.mdifferentiableAt p), hb']

variable [I.Boundaryless] [J.Boundaryless] [Nontrivial F]

/-- **Open-subset Baird–Eells formula** for a smooth horizontally weakly conformal map `φ : M → N`
whose dilation `lam` is strictly positive on an open subset `U ⊆ M`. -/
theorem tensionField_eq_of_isOpen
    {φ : M → N} {lam : M → ℝ} (hwc : IsHorizontallyWeaklyConformalWith I J φ lam)
    (hφ : ContMDiff I J ∞ φ) {U : Set M} (hU : IsOpen U) (hpos : ∀ y ∈ U, 0 < lam y)
    {x : M} (hx : x ∈ U) :
    Manifold.tensionField I J φ x =
      ((2 - (Module.finrank ℝ F : ℝ)) * (lam x)⁻¹) •
          mfderiv I J φ x (Manifold.mgradient I lam x) -
        mfderiv I J φ x (Manifold.verticalFiberTrace I J φ x) := by
  let U' : Opens M := ⟨U, hU⟩
  let p₀ : U' := ⟨x, hx⟩
  let ι : U' → M := Subtype.val
  have hι : IsLocalRiemannianIsometry I I ι :=
    { contMDiff := contMDiff_subtype_val
      isInvertible_mfderiv := fun p ↦
        ⟨Manifold.tangentSpaceOpenEquiv (I := I) p, (Manifold.mfderiv_subtype_val p).symm⟩
      inner_mfderiv := fun p v w ↦ by
        rw [Manifold.mfderiv_subtype_val, Manifold.inner_tangentSpace_open U' p v w]; rfl }
  have hφ'_conf : IsHorizontallyConformalWith I J (φ ∘ ι) (lam ∘ ι) := by
    refine isHorizontallyConformalWith_iff.mpr ⟨hφ.comp hι.contMDiff, ?_, fun p ↦ hpos p.1 p.2⟩
    simpa only [Pi.one_apply, mul_one, Function.comp_def] using
      hwc.comp (isHorizontallyWeaklyConformalWith_of_localIsometry hι)
  have hlam_diff : MDifferentiableAt I 𝓘(ℝ) lam x := by
    have hc : ContMDiffAt I 𝓘(ℝ) ∞ lam x :=
      ((Real.contDiffAt_sqrt (pow_ne_zero 2 (hpos x hx).ne')).comp_contMDiffAt (I := I)
        (f := fun y : M ↦ lam y ^ 2) (hwc.contMDiff_dilation_sq hφ x)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦
            (Real.sqrt_sq (hwc.isHorizontallyWeaklyConformalWith_mfderiv y).nonneg).symm)
    exact hc.mdifferentiableAt (by simp)
  have hP_M := contMDiffAt_starProjection_orthogonal_ker_of_isOpen hφ hwc hU hpos hx
  have hP_U :=
    (IsHorizontallyConformalWith.contMDiff_starProjection_orthogonal_ker
      hφ'_conf).mdifferentiableAt (by simp) (x := p₀)
  have hbe := IsHorizontallyConformalWith.tensionField_eq hφ'_conf p₀
  have hτ := tensionField_comp_localIsometry hι ((hφ.of_le (by simp)) (ι p₀))
  have hvft := mfderiv_verticalFiberTrace_comp_localIsometry hι
    (fun y ↦ (hφ y).mdifferentiableAt (by simp)) hP_U hP_M
  have hgrad := hι.mfderiv_mgradient_comp (x := p₀) hlam_diff
  rw [hτ] at hbe; rw [hbe]
  dsimp only [Function.comp_apply, p₀, ι] at hvft hgrad ⊢
  rw [mfderiv_comp_apply p₀ ((hφ x).mdifferentiableAt (by simp)) (hι.mdifferentiableAt p₀),
    mfderiv_comp_apply p₀ ((hφ x).mdifferentiableAt (by simp)) (hι.mdifferentiableAt p₀),
    hgrad, hvft]

/-- **Pointwise non-critical Baird–Eells formula** at any point `x : M` where `0 < lam x`. -/
theorem tensionField_eq_of_pos
    {φ : M → N} {lam : M → ℝ} (hwc : IsHorizontallyWeaklyConformalWith I J φ lam)
    (hφ : ContMDiff I J ∞ φ) {x : M} (hpos : 0 < lam x) :
    Manifold.tensionField I J φ x =
      ((2 - (Module.finrank ℝ F : ℝ)) * (lam x)⁻¹) •
          mfderiv I J φ x (Manifold.mgradient I lam x) -
        mfderiv I J φ x (Manifold.verticalFiberTrace I J φ x) :=
  tensionField_eq_of_isOpen hwc hφ
    (isOpen_lt continuous_const (hwc.contMDiff_dilation_sq hφ).continuous)
    (fun y (hy : 0 < lam y ^ 2) ↦
      ((hwc.isHorizontallyWeaklyConformalWith_mfderiv y).nonneg.lt_iff_ne).mpr fun h0 ↦
        hy.ne' (by simp [h0.symm]))
    (sq_pos_of_pos hpos)
end OpenBairdEells

end IsHorizontallyWeaklyConformalWith

/-! ### 2. Lie-algebra moment evaluation, harmonic morphisms, and fiber curvature balance -/

namespace SmoothHypercomplexStructure

open Bundle Function Manifold Set TauCeti TopologicalSpace WithLp
open scoped ContDiff InnerProductSpace Manifold Quaternion RealInnerProductSpace TauCeti Topology

/-- Bundled scalar-triple map `M → EuclideanSpace ℝ (Fin 3)` evaluating a Lie-algebra hyperkähler
moment triple `(μI, μJ, μK)` at `Z : 𝔤` via `x ↦ (μI x Z, μJ x Z, μK x Z)`. -/
@[expose] def momentMapAtElement {M 𝔤 : Type*} [AddCommMonoid 𝔤] [Module ℝ 𝔤]
    (μI μJ μK : M → Module.Dual ℝ 𝔤) (Z : 𝔤) (x : M) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![μI x Z, μJ x Z, μK x Z]

theorem momentMapAtElement_def {M 𝔤 : Type*} [AddCommMonoid 𝔤] [Module ℝ 𝔤]
    (μI μJ μK : M → Module.Dual ℝ 𝔤) (Z : 𝔤) (x : M) :
    momentMapAtElement μI μJ μK Z x = toLp 2 ![μI x Z, μJ x Z, μK x Z] := rfl

@[simp, grind =] theorem momentMapAtElement_apply_zero {M 𝔤 : Type*} [AddCommMonoid 𝔤] [Module ℝ 𝔤]
    (μI μJ μK : M → Module.Dual ℝ 𝔤) (Z : 𝔤) (x : M) :
    momentMapAtElement μI μJ μK Z x 0 = μI x Z := rfl

@[simp, grind =] theorem momentMapAtElement_apply_one {M 𝔤 : Type*} [AddCommMonoid 𝔤] [Module ℝ 𝔤]
    (μI μJ μK : M → Module.Dual ℝ 𝔤) (Z : 𝔤) (x : M) :
    momentMapAtElement μI μJ μK Z x 1 = μJ x Z := rfl

@[simp, grind =] theorem momentMapAtElement_apply_two {M 𝔤 : Type*} [AddCommMonoid 𝔤] [Module ℝ 𝔤]
    (μI μJ μK : M → Module.Dual ℝ 𝔤) (Z : 𝔤) (x : M) :
    momentMapAtElement μI μJ μK Z x 2 = μK x Z := rfl

section HyperkahlerMomentMorphism
variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

namespace IsHyperkahlerMomentMap
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {H : SmoothHypercomplexStructure I M}
  {a : InfinitesimalAction 𝔤 I M} {μI μJ μK : M → Module.Dual ℝ 𝔤}
  (hM : H.IsHyperkahlerMomentMap a μI μJ μK)
include hM

/-- Evaluating a Lie-algebra hyperkähler moment map `(μI, μJ, μK)` at any `Z : 𝔤` yields a circle
hyperkähler moment map for the fundamental tri-holomorphic Killing field `a Z`. -/
theorem isCircleMomentMap (Z : 𝔤) :
    H.IsCircleMomentMap (a Z) (momentMapAtElement μI μJ μK Z) := by
  obtain ⟨_, hI, hJ, hK⟩ := TauCeti.SmoothHypercomplexStructure.isHyperkahlerMomentMap_iff.mp hM
  exact TauCeti.SmoothHypercomplexStructure.isCircleMomentMap_iff.mpr
    ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contMDiff.comp
        (contMDiff_pi_module_iff.mpr fun i ↦ by
          fin_cases i; exacts [hI.contMDiff Z, hJ.contMDiff Z, hK.contMDiff Z]),
      fun x v ↦ (hI.eval₂_apply Z x v).symm,
      fun x v ↦ (hJ.eval₂_apply Z x v).symm,
      fun x v ↦ (hK.eval₂_apply Z x v).symm⟩

/-- On any hyperhermitian manifold, `momentMapAtElement μI μJ μK Z` is horizontally weakly
conformal with dilation `x ↦ ‖a Z x‖`. -/
theorem isHorizontallyWeaklyConformalWith (hH : H.IsHyperhermitian) (Z : 𝔤) :
    IsHorizontallyWeaklyConformalWith I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (momentMapAtElement μI μJ μK Z) (fun x ↦ ‖a Z x‖) :=
  (isCircleMomentMap hM Z).isHorizontallyWeaklyConformalWith hH
end IsHyperkahlerMomentMap

section T2MorphismAndCurvature
variable [T2Space M]

namespace IsCircleMomentMap
variable {H : SmoothHypercomplexStructure I M} {X : Π x : M, TangentSpace I x}
  {μ : M → EuclideanSpace ℝ (Fin 3)} (hμ : H.IsCircleMomentMap X μ)
include hμ

/-- **Hyperkähler moment harmonic morphism theorem**: every circle hyperkähler moment map `μ` of a
tri-holomorphic vector field `X` on a `T2Space` hyperkähler manifold is a harmonic morphism. -/
theorem isHarmonicMorphism (hHK : H.IsHyperkahler) (hX : H.IsTriholomorphic X) :
    Manifold.IsHarmonicMorphism I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ :=
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  (hμ.isHorizontallyWeaklyConformalWith hHK.isHyperhermitian).isHarmonicMorphism_of_isHarmonicMap
    (hμ.isHarmonicMap hHK hX)

/-- Specialization of `IsCircleMomentMap.isHarmonicMorphism` to `IsTriholomorphicKilling`. -/
theorem isHarmonicMorphism_of_isTriholomorphicKilling (hHK : H.IsHyperkahler)
    (hXK : H.IsTriholomorphicKilling X) :
    Manifold.IsHarmonicMorphism I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ :=
  isHarmonicMorphism hμ hHK hXK.isTriholomorphic

/-- **Laplace–Beltrami intertwining** for a hyperkähler circle moment map:
`Δ_M(u ∘ μ)(x) = ‖X x‖ ^ 2 * Δ_{ℝ³} u(μ x)` for every `u` that is `C²` at `μ x`. -/
theorem laplaceBeltrami_comp (hHK : H.IsHyperkahler) (hX : H.IsTriholomorphic X) {x : M}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) 2 u (μ x)) :
    Manifold.laplaceBeltrami I (u ∘ μ) x =
      ‖X x‖ ^ 2 * Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u (μ x) :=
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  (hμ.isHorizontallyWeaklyConformalWith hHK.isHyperhermitian).laplaceBeltrami_comp_of_isHarmonicMap
    (hμ.isHarmonicMap hHK hX) hu

/-- `ContDiffAt` convenience form of `IsCircleMomentMap.laplaceBeltrami_comp`. -/
theorem laplaceBeltrami_comp_of_contDiffAt (hHK : H.IsHyperkahler) (hX : H.IsTriholomorphic X)
    {x : M} {u : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : ContDiffAt ℝ 2 u (μ x)) :
    Manifold.laplaceBeltrami I (u ∘ μ) x =
      ‖X x‖ ^ 2 * Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u (μ x) :=
  laplaceBeltrami_comp hμ hHK hX hu.contMDiffAt

/-- Specialization of `IsCircleMomentMap.laplaceBeltrami_comp` to `IsTriholomorphicKilling`. -/
theorem laplaceBeltrami_comp_of_isTriholomorphicKilling (hHK : H.IsHyperkahler)
    (hXK : H.IsTriholomorphicKilling X) {x : M} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) 2 u (μ x)) :
    Manifold.laplaceBeltrami I (u ∘ μ) x =
      ‖X x‖ ^ 2 * Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u (μ x) :=
  laplaceBeltrami_comp hμ hHK hXK.isTriholomorphic hu

section BoundarylessBalance
variable [I.Boundaryless]

/-- **Open-subset Baird–Eells fiber curvature balance** for hyperkähler moment maps: on any open
subset `U ⊆ M` where `X` is nowhere vanishing, `dμ_x(H_𝒱(x)) = -‖X x‖⁻¹ • dμ_x(∇^M ‖X‖(x))`. -/
theorem mfderiv_verticalFiberTrace_eq_of_isOpen (hHK : H.IsHyperkahler)
    (hX : H.IsTriholomorphic X) {U : Set M} (hU : IsOpen U) (hne : ∀ y ∈ U, X y ≠ 0)
    {x : M} (hx : x ∈ U) :
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x
        (Manifold.verticalFiberTrace I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x) =
      -(‖X x‖⁻¹ • mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x
        (Manifold.mgradient I (fun y ↦ ‖X y‖) x)) := by
  have hbe := IsHorizontallyWeaklyConformalWith.tensionField_eq_of_isOpen
    (hμ.isHorizontallyWeaklyConformalWith hHK.isHyperhermitian)
    hμ.contMDiff hU (fun y hy ↦ norm_pos_iff.mpr (hne y hy)) hx
  have hτ : Manifold.tensionField I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x = 0 :=
    (Manifold.isHarmonicMap_iff.mp (hμ.isHarmonicMap hHK hX)).2 x
  have hdim : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) = 3 := by simp
  rw [hτ, hdim, show ((2 : ℝ) - 3) * ‖X x‖⁻¹ = -‖X x‖⁻¹ by ring, neg_smul] at hbe
  exact (sub_eq_zero.mp hbe.symm).symm

/-- Specialization of `mfderiv_verticalFiberTrace_eq_of_isOpen` to `IsTriholomorphicKilling`. -/
theorem mfderiv_verticalFiberTrace_eq_of_isOpen_of_isTriholomorphicKilling
    (hHK : H.IsHyperkahler) (hXK : H.IsTriholomorphicKilling X) {U : Set M} (hU : IsOpen U)
    (hne : ∀ y ∈ U, X y ≠ 0) {x : M} (hx : x ∈ U) :
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x
        (Manifold.verticalFiberTrace I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x) =
      -(‖X x‖⁻¹ • mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x
        (Manifold.mgradient I (fun y ↦ ‖X y‖) x)) :=
  mfderiv_verticalFiberTrace_eq_of_isOpen hμ hHK hXK.isTriholomorphic hU hne hx

/-- **Pointwise fiber curvature balance** at any point `x : M` where `X x ≠ 0`. -/
theorem mfderiv_verticalFiberTrace_eq_of_ne_zero (hHK : H.IsHyperkahler)
    (hX : H.IsTriholomorphic X) {x : M} (hx : X x ≠ 0) :
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x
        (Manifold.verticalFiberTrace I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x) =
      -(‖X x‖⁻¹ • mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x
        (Manifold.mgradient I (fun y ↦ ‖X y‖) x)) := by
  have hsq := (hμ.isHorizontallyWeaklyConformalWith hHK.isHyperhermitian).contMDiff_dilation_sq
    hμ.contMDiff
  exact mfderiv_verticalFiberTrace_eq_of_isOpen hμ hHK hX
    (isOpen_lt continuous_const hsq.continuous)
    (fun y (hy : 0 < ‖X y‖ ^ 2) h0 ↦ hy.ne' (by simp [h0]))
    (sq_pos_of_pos (norm_pos_iff.mpr hx))

/-- **Global nowhere-vanishing fiber curvature balance** when `∀ y : M, X y ≠ 0`. -/
theorem mfderiv_verticalFiberTrace_eq_of_forall_ne_zero (hHK : H.IsHyperkahler)
    (hX : H.IsTriholomorphic X) (hne : ∀ y : M, X y ≠ 0) (x : M) :
    mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x
        (Manifold.verticalFiberTrace I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x) =
      -(‖X x‖⁻¹ • mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x
        (Manifold.mgradient I (fun y ↦ ‖X y‖) x)) :=
  mfderiv_verticalFiberTrace_eq_of_ne_zero hμ hHK hX (hne x)

/-- **Horizontal fiber mean curvature recovery** at any `x : M` with `X x ≠ 0`:
`H_𝒱(x) = -(‖X x‖⁻¹ • proj_{ker(dμ_x)ᗮ}(∇^M ‖X‖(x)))`. -/
theorem verticalFiberTrace_eq_of_ne_zero (hHK : H.IsHyperkahler) (hX : H.IsTriholomorphic X)
    {x : M} (hx : X x ≠ 0) :
    Manifold.verticalFiberTrace I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x =
      -(‖X x‖⁻¹ • (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x).kerᗮ.starProjection
        (Manifold.mgradient I (fun y ↦ ‖X y‖) x)) := by
  let L := mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x
  have hL := (hμ.isHorizontallyWeaklyConformalWith
    hHK.isHyperhermitian).isHorizontallyWeaklyConformalWith_mfderiv x
  have hpos : 0 < ‖X x‖ := norm_pos_iff.mpr hx
  have h1 := IsHorizontallyWeaklyConformalWith.starProjection_orthogonal_ker_of_pos hL hpos
    (Manifold.verticalFiberTrace I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x)
  rw [Manifold.starProjection_orthogonal_ker_verticalFiberTrace] at h1
  have h2 := IsHorizontallyWeaklyConformalWith.starProjection_orthogonal_ker_of_pos hL hpos
    (Manifold.mgradient I (fun y ↦ ‖X y‖) x)
  rw [h1, mfderiv_verticalFiberTrace_eq_of_ne_zero hμ hHK hX hx, map_neg, map_smul, smul_neg,
    smul_comm (‖X x‖ ^ 2)⁻¹ ‖X x‖⁻¹, ← h2]

/-- Global horizontal recovery of `verticalFiberTrace` via `inv_sq_smul_adjoint_mfderiv_of_mem` when
`X` is nowhere vanishing on `M`. -/
theorem verticalFiberTrace_eq_of_forall_ne_zero (hHK : H.IsHyperkahler)
    (hX : H.IsTriholomorphic X) (hne : ∀ y : M, X y ≠ 0) (x : M) :
    Manifold.verticalFiberTrace I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x =
      -(‖X x‖ ^ 3)⁻¹ • ContinuousLinearMap.adjoint
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x)
        (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) μ x
          (Manifold.mgradient I (fun y ↦ ‖X y‖) x)) := by
  have hconf := hμ.isHorizontallyConformalWith_of_ne_zero hHK.isHyperhermitian hne
  have hrec := IsHorizontallyConformalWith.inv_sq_smul_adjoint_mfderiv_of_mem hconf x
    (Manifold.verticalFiberTrace_mem_orthogonal_ker μ x)
  rw [← hrec, mfderiv_verticalFiberTrace_eq_of_forall_ne_zero hμ hHK hX hne x, map_neg, map_smul,
    smul_neg, smul_smul, neg_smul]
  congr 1; field_simp [(norm_pos_iff.mpr (hne x)).ne']
end BoundarylessBalance
end IsCircleMomentMap

namespace IsHyperkahlerMomentMap
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {H : SmoothHypercomplexStructure I M}
  {a : InfinitesimalAction 𝔤 I M} {μI μJ μK : M → Module.Dual ℝ 𝔤}
  (hM : H.IsHyperkahlerMomentMap a μI μJ μK)
include hM

/-- Every Lie-algebra evaluation `momentMapAtElement μI μJ μK Z` (`Z : 𝔤`) on a `T2Space`
hyperkähler manifold is a harmonic map. -/
theorem isHarmonicMap (hHK : H.IsHyperkahler) (Z : 𝔤) :
    Manifold.IsHarmonicMap I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (momentMapAtElement μI μJ μK Z) :=
  (isCircleMomentMap hM Z).isHarmonicMap hHK (hM.1 Z).isTriholomorphic

/-- Every Lie-algebra evaluation `momentMapAtElement μI μJ μK Z` (`Z : 𝔤`) on a `T2Space`
hyperkähler manifold is a harmonic morphism. -/
theorem isHarmonicMorphism (hHK : H.IsHyperkahler) (Z : 𝔤) :
    Manifold.IsHarmonicMorphism I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (momentMapAtElement μI μJ μK Z) :=
  IsCircleMomentMap.isHarmonicMorphism (isCircleMomentMap hM Z) hHK (hM.1 Z).isTriholomorphic

/-- Laplace–Beltrami intertwining for `momentMapAtElement μI μJ μK Z` with dilation `‖a Z x‖`. -/
theorem laplaceBeltrami_comp (hHK : H.IsHyperkahler) (Z : 𝔤) {x : M}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) 2 u (momentMapAtElement μI μJ μK Z x)) :
    Manifold.laplaceBeltrami I (u ∘ momentMapAtElement μI μJ μK Z) x =
      ‖a Z x‖ ^ 2 *
        Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u
          (momentMapAtElement μI μJ μK Z x) :=
  IsCircleMomentMap.laplaceBeltrami_comp (isCircleMomentMap hM Z) hHK (hM.1 Z).isTriholomorphic hu
end IsHyperkahlerMomentMap
end T2MorphismAndCurvature
end HyperkahlerMomentMorphism

/-! ### 3. Application to `quaternionicHopf` and non-zero fiber curvature on `ℍ \ {0}` -/

section QuaternionicHopfConsequences
private lemma mgradient_norm_of_ne {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {q : V} (hq : q ≠ 0) :
    Manifold.mgradient 𝓘(ℝ, V) (fun z : V ↦ ‖z‖) q =
      (NormedSpace.fromTangentSpace q).symm (‖q‖⁻¹ • q) := by
  refine (Manifold.eq_mgradient_iff.mpr fun v ↦ ?_).symm
  rw [Manifold.inner_tangentSpace_vectorSpace, (NormedSpace.fromTangentSpace q).apply_symm_apply,
    real_inner_smul_left, mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    (hasFDerivAt_norm_of_ne hq).fderiv, smul_apply, innerSL_apply_apply, smul_eq_mul]; rfl

/-- **Laplace–Beltrami intertwining for `quaternionicHopf`**:
`Δ(u ∘ quaternionicHopf ι)(q) = ‖q‖ ^ 2 * Δ u (quaternionicHopf ι q)`. -/
theorem quaternionicHopf_laplaceBeltrami_comp {ι : Type*} [Fintype ι]
    {q : PiLp 2 fun _ : ι ↦ ℍ} {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) 2 u (quaternionicHopf ι q)) :
    Manifold.laplaceBeltrami 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) (u ∘ quaternionicHopf ι) q =
      ‖q‖ ^ 2 * Manifold.laplaceBeltrami 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) u (quaternionicHopf ι q) :=
  by simpa only [norm_quatRightCircleField] using
    IsCircleMomentMap.laplaceBeltrami_comp (isCircleMomentMap_quaternionicHopf ι)
      (isHyperkahler_flatLeftQuatHypercomplex ι) (isTriholomorphic_quatRightCircleField ι) hu

/-- **Fiber curvature balance for `quaternionicHopf`** away from the origin (`q ≠ 0`). -/
theorem mfderiv_verticalFiberTrace_quaternionicHopf_of_ne_zero {ι : Type*} [Fintype ι]
    {q : PiLp 2 fun _ : ι ↦ ℍ} (hq : q ≠ 0) :
    mfderiv 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (quaternionicHopf ι) q
        (Manifold.verticalFiberTrace 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (quaternionicHopf ι) q) =
      -(‖q‖⁻¹ • mfderiv 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (quaternionicHopf ι) q
        (Manifold.mgradient 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) (fun z ↦ ‖z‖) q)) := by
  have hXq : quatRightCircleField ι q ≠ 0 := fun h0 ↦
    hq (norm_eq_zero.mp (by rw [← norm_quatRightCircleField ι q, h0, norm_zero]))
  simpa only [norm_quatRightCircleField] using
    IsCircleMomentMap.mfderiv_verticalFiberTrace_eq_of_ne_zero
      (isCircleMomentMap_quaternionicHopf ι) (isHyperkahler_flatLeftQuatHypercomplex ι)
      (isTriholomorphic_quatRightCircleField ι) hXq

/-- Quadratic real homogeneity `quaternionicHopf ι (t • q) = (t ^ 2) • quaternionicHopf ι q`. -/
@[simp, grind =] theorem quaternionicHopf_smul (ι : Type*) [Fintype ι] (t : ℝ)
    (q : PiLp 2 fun _ : ι ↦ ℍ) : quaternionicHopf ι (t • q) = (t ^ 2) • quaternionicHopf ι q := by
  refine PiLp.ext fun r ↦ ?_
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.smul_apply,
    smul_eq_mul, quaternionicHopf_apply_zero, quaternionicHopf_apply_one,
    quaternionicHopf_apply_two, map_smul,
    (leftQuatHypercomplex ι).structI.toLinearMap.map_smul,
    (leftQuatHypercomplex ι).structJ.toLinearMap.map_smul,
    (leftQuatHypercomplex ι).structK.toLinearMap.map_smul,
    real_inner_smul_left, real_inner_smul_right] <;> ring

private lemma fderiv_quaternionicHopf_self (ι : Type*) [Fintype ι] (q : PiLp 2 fun _ : ι ↦ ℍ) :
    fderiv ℝ (quaternionicHopf ι) q q = (2 : ℝ) • quaternionicHopf ι q := by
  have hd : DifferentiableAt ℝ (quaternionicHopf ι) q :=
    (((isCircleMomentMap_quaternionicHopf ι).contMDiff q).mdifferentiableAt
      (by simp)).differentiableAt
  refine PiLp.ext fun r ↦ ?_
  let pr : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) r
  have hpt : id (1 : ℝ) • q = q := one_smul ℝ q
  have hdf := pr.hasFDerivAt.comp (id (1 : ℝ) • q) (hpt.symm ▸ hd.hasFDerivAt)
  have h1 := hdf.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const q)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * quaternionicHopf ι q r)
      (2 * quaternionicHopf ι q r) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).mul_const (quaternionicHopf ι q r)
  have heq : ((⇑pr ∘ quaternionicHopf ι) ∘ fun t : ℝ ↦ id t • q) =
      fun t : ℝ ↦ t ^ 2 * quaternionicHopf ι q r :=
    funext fun t ↦ by
      change pr (quaternionicHopf ι (t • q)) = t ^ 2 * quaternionicHopf ι q r
      rw [quaternionicHopf_smul]; rfl
  rw [heq] at h1
  have huniq := h1.unique h2
  simp only [pr, PiLp.proj_apply, ContinuousLinearMap.comp_apply, id_eq, one_smul] at huniq
  simpa only [PiLp.smul_apply, smul_eq_mul] using huniq

/-- **Closed-form projected fiber mean curvature of `quaternionicHopf`** for `q ≠ 0`:
`d(π_Hopf)_q(H_𝒱(q)) = -(2 * (‖q‖ ^ 2)⁻¹) • π_Hopf(q)`. -/
theorem fromTangentSpace_mfderiv_verticalFiberTrace_quaternionicHopf_of_ne_zero {ι : Type*}
    [Fintype ι] {q : PiLp 2 fun _ : ι ↦ ℍ} (hq : q ≠ 0) :
    NormedSpace.fromTangentSpace (quaternionicHopf ι q)
      (mfderiv 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (quaternionicHopf ι) q
        (Manifold.verticalFiberTrace 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (quaternionicHopf ι) q)) =
      -(2 * (‖q‖ ^ 2)⁻¹) • quaternionicHopf ι q := by
  rw [mfderiv_verticalFiberTrace_quaternionicHopf_of_ne_zero hq, map_neg, map_smul,
    mgradient_norm_of_ne hq, mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, map_smul, fderiv_quaternionicHopf_self,
    smul_smul, neg_smul]
  congr 1; field_simp [(norm_pos_iff.mpr hq).ne']

/-- **Active non-minimal fiber witness on `ℍ \ {0}`**: at `q = 1` (`piLpFinOneQuatIsometry.symm 1`),
`quaternionicHopf (Fin 1)` has `d(π_Hopf)(H_𝒱) = e₀ ≠ 0` and `verticalFiberTrace ≠ 0`, and
`quaternionicHopfOne` on `ℍ` likewise satisfies `d(π_Hopf)(H_𝒱(1)) ≠ 0` and `H_𝒱(1) ≠ 0`. -/
theorem verticalFiberTrace_quaternionicHopfOne_one_ne_zero :
    let q₁ : PiLp 2 fun _ : Fin 1 ↦ ℍ := piLpFinOneQuatIsometry.symm 1
    NormedSpace.fromTangentSpace (quaternionicHopf (Fin 1) q₁)
      (mfderiv 𝓘(ℝ, PiLp 2 fun _ : Fin 1 ↦ ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (quaternionicHopf (Fin 1)) q₁
        (Manifold.verticalFiberTrace 𝓘(ℝ, PiLp 2 fun _ : Fin 1 ↦ ℍ)
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (quaternionicHopf (Fin 1)) q₁)) =
      EuclideanSpace.single 0 (1 : ℝ) ∧
    Manifold.verticalFiberTrace 𝓘(ℝ, PiLp 2 fun _ : Fin 1 ↦ ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (quaternionicHopf (Fin 1)) q₁ ≠ 0 ∧
    mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) quaternionicHopfOne 1
      (Manifold.verticalFiberTrace 𝓘(ℝ, ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        quaternionicHopfOne 1) ≠ 0 ∧
    Manifold.verticalFiberTrace 𝓘(ℝ, ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) quaternionicHopfOne 1 ≠ 0 :=
  by
  set q₁ : PiLp 2 fun _ : Fin 1 ↦ ℍ := piLpFinOneQuatIsometry.symm 1
  have hq₁_norm : ‖q₁‖ = 1 := by rw [piLpFinOneQuatIsometry.symm.norm_map, norm_one]
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hq₁_norm; exact zero_ne_one hq₁_norm
  have hval : NormedSpace.fromTangentSpace (quaternionicHopf (Fin 1) q₁)
      (mfderiv 𝓘(ℝ, PiLp 2 fun _ : Fin 1 ↦ ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (quaternionicHopf (Fin 1)) q₁
        (Manifold.verticalFiberTrace 𝓘(ℝ, PiLp 2 fun _ : Fin 1 ↦ ℍ)
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (quaternionicHopf (Fin 1)) q₁)) =
      EuclideanSpace.single 0 (1 : ℝ) := by
    rw [fromTangentSpace_mfderiv_verticalFiberTrace_quaternionicHopf_of_ne_zero hq₁_ne, hq₁_norm,
      quaternionicHopf_fin_one_symm, quaternionicHopfOne_eq_quadratic]
    exact PiLp.ext fun r ↦ by fin_cases r <;> simp; norm_num
  have he₀_ne : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h0 ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
  have hmfd_q₁_ne : mfderiv 𝓘(ℝ, PiLp 2 fun _ : Fin 1 ↦ ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (quaternionicHopf (Fin 1)) q₁
      (Manifold.verticalFiberTrace 𝓘(ℝ, PiLp 2 fun _ : Fin 1 ↦ ℍ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (quaternionicHopf (Fin 1)) q₁) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hval; exact he₀_ne hval.symm
  have hvft_q₁_ne : Manifold.verticalFiberTrace 𝓘(ℝ, PiLp 2 fun _ : Fin 1 ↦ ℍ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (quaternionicHopf (Fin 1)) q₁ ≠ 0 := fun h0 ↦
    hmfd_q₁_ne (by rw [h0, map_zero])
  let eL : ℍ ≃L[ℝ] PiLp 2 fun _ : Fin 1 ↦ ℍ := piLpFinOneQuatIsometry.symm.toContinuousLinearEquiv
  have hfd_eL (x : ℍ) : fderiv ℝ (eL : ℍ → PiLp 2 fun _ : Fin 1 ↦ ℍ) x =
      (eL : ℍ →L[ℝ] PiLp 2 fun _ : Fin 1 ↦ ℍ) := eL.fderiv
  have hι : IsLocalRiemannianIsometry 𝓘(ℝ, ℍ) 𝓘(ℝ, PiLp 2 fun _ : Fin 1 ↦ ℍ) eL :=
    { contMDiff := eL.contDiff.contMDiff
      isInvertible_mfderiv := fun x ↦ by
        rw [mfderiv_eq_fderiv, hfd_eL x]
        exact ⟨((NormedSpace.fromTangentSpace x).trans eL).trans
          (NormedSpace.fromTangentSpace (eL x)).symm, rfl⟩
      inner_mfderiv := fun x v w ↦ by
        rw [Manifold.inner_tangentSpace_vectorSpace, Manifold.inner_tangentSpace_vectorSpace,
          mfderiv_eq_fderiv, hfd_eL x]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply]
        exact piLpFinOneQuatIsometry.symm.inner_map_map _ _ }
  have hhopf_eq : quaternionicHopfOne = quaternionicHopf (Fin 1) ∘ eL :=
    funext fun q ↦ (quaternionicHopf_fin_one_symm q).symm
  have hP_M := IsHorizontallyWeaklyConformalWith.contMDiffAt_starProjection_orthogonal_ker_of_isOpen
    (isCircleMomentMap_quaternionicHopf (Fin 1)).contMDiff
    (isHorizontallyWeaklyConformalWith_quaternionicHopf (Fin 1))
    isOpen_compl_singleton (fun y hy ↦ norm_pos_iff.mpr hy) hq₁_ne
  have hP_H :=
    (IsHorizontallyWeaklyConformalWith.contMDiffAt_starProjection_orthogonal_ker_of_isOpen
      ((isCircleMomentMap_quaternionicHopf (Fin 1)).contMDiff.comp hι.contMDiff)
      (by
        simpa only [Pi.one_apply, mul_one, Function.comp_def] using
          (isHorizontallyWeaklyConformalWith_quaternionicHopf (Fin 1)).comp
            (IsHorizontallyWeaklyConformalWith.isHorizontallyWeaklyConformalWith_of_localIsometry
              hι))
      isOpen_compl_singleton (fun y (hy : y ≠ (0 : ℍ)) ↦ norm_pos_iff.mpr
        fun h0 ↦ hy (piLpFinOneQuatIsometry.symm.injective (by simpa using h0)))
      one_ne_zero).mdifferentiableAt (by simp)
  have hvft_eq := IsHorizontallyWeaklyConformalWith.mfderiv_verticalFiberTrace_comp_localIsometry hι
    (fun y ↦ (isCircleMomentMap_quaternionicHopf (Fin 1)).mdifferentiableAt y) hP_H hP_M
  have heL1 : eL 1 = q₁ := rfl
  have hmfd_one : mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) quaternionicHopfOne 1
      (Manifold.verticalFiberTrace 𝓘(ℝ, ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) quaternionicHopfOne 1) =
      mfderiv 𝓘(ℝ, PiLp 2 fun _ : Fin 1 ↦ ℍ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (quaternionicHopf (Fin 1)) q₁
        (Manifold.verticalFiberTrace 𝓘(ℝ, PiLp 2 fun _ : Fin 1 ↦ ℍ)
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (quaternionicHopf (Fin 1)) q₁) := by
    rw [hhopf_eq, mfderiv_comp_apply (1 : ℍ)
      ((isCircleMomentMap_quaternionicHopf (Fin 1)).mdifferentiableAt (eL 1))
      (hι.mdifferentiableAt 1), hvft_eq, heL1]
  refine ⟨hval, hvft_q₁_ne, hmfd_one ▸ hmfd_q₁_ne,
    fun h0 ↦ hmfd_q₁_ne (by rw [← hmfd_one, h0]; exact map_zero _)⟩
end QuaternionicHopfConsequences
end SmoothHypercomplexStructure
end
