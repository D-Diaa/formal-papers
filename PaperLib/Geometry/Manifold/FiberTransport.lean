module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Diffeomorphism.Sphere
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.Diffeomorph
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Quotient.Descent
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.Submersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Chart.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Ehresmann Fiber Transport and Quotient Bundles

This module develops smooth horizontal lifting of vector fields along submersions, Ehresmann's local
trivialization and connected-base fiber diffeomorphism theorem for proper smooth submersions, and
its specialization to quotients of trivial product bundles by smooth free fiberwise actions of
finite groups:

1. **Smooth horizontal lifts (`Manifold.exists_contMDiff_mfderiv_eq_of_isSubmersion`)**:
   On a finite-dimensional, Hausdorff, σ-compact boundaryless manifold `M`, any smooth vector field
   `Y` on a boundaryless manifold `B` lifts along a `C^∞` submersion `f : M → B` to a smooth
   vector field `X` satisfying `df_x (X x) = Y (f x)` everywhere, constructed by patching local
   normal-form right inverses with a convex partition of unity.
2. **Ehresmann local trivialization and connected-base fiber transport
   (`Manifold.ehresmann_local_trivialization`, `Manifold.nonempty_diffeomorph_regularFiber`)**:
   Every proper `C^∞` submersion `f : M → B` between Hausdorff finite-dimensional boundaryless
   manifolds is locally trivial over an open neighborhood `U` of any `b₀ : B`, and when `B` is
   connected, all regular fibers `{x : M // f x = b}` are mutually `C^∞` diffeomorphic.
3. **Finite-group quotient bundles (`Manifold.fiberQuotientDiffeomorphRegularFiber`,
   `Manifold.nonempty_diffeomorph_fiberQuotient_of_connectedSpace`)**:
   If a finite group `G` acts smoothly and freely on `F₀ × B` preserving the base coordinate `B`,
   with `F₀` compact and `B` connected, the descended projection `(F₀ × B) / G → B` is a proper
   smooth submersion whose regular fiber over `b` is `C^∞` diffeomorphic to
   `Manifold.FiberQuotient G hproj b`; hence all fiber quotients over `b₀` and `b₁` are `C^∞`
   diffeomorphic.
4. **Witnesses (`Manifold.nonempty_diffeomorph_fiberQuotient_trivial_circle_real`,
   `Manifold.not_nonempty_homeomorph_puncturedPlane_proj_fiber`)**:
   A nontrivial positive bundle transport witness on `(S¹ × ℝ) / (ℤ/2)` and a sharp non-proper
   submersion counterexample on `ℝ² \ {(1, 0)} → ℝ` whose fibers over `0` and `1` are
   non-homeomorphic.

## Main declarations

* `Manifold.exists_contMDiff_mfderiv_eq_of_isSubmersion`
* `Manifold.isRegularValue_of_isSubmersion`
* `Manifold.ehresmann_local_trivialization`
* `Manifold.nonempty_diffeomorph_regularFiber`
* `Manifold.fiberAction`, `Manifold.FiberPoint`, `Manifold.FiberQuotient`
* `Manifold.FiberQuotient.mk`, `Manifold.FiberQuotient.isManifold`,
  `Manifold.FiberQuotient.isLocalDiffeomorph_mk`, `Manifold.FiberQuotient.diffeomorphOfEq`
* `Manifold.isSubmersion_orbitRelQuotientLift_snd`
* `Manifold.isProperMap_orbitRelQuotientLift_snd`
* `Manifold.fiberQuotientDiffeomorphRegularFiber`
* `Manifold.nonempty_diffeomorph_fiberQuotient_of_connectedSpace`
* `Manifold.nonempty_diffeomorph_fiberQuotient_trivial_circle_real`
* `Manifold.not_nonempty_homeomorph_puncturedPlane_proj_fiber`
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti TopologicalSpace Topology
open scoped ContDiff Manifold

namespace Manifold

section HorizontalLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M]
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J ∞ B]

private lemma contMDiffAt_tangentBundle_self {E₀ : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] {g : E₀ → E₀} {p₀ : E₀} (hg : ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₀) ∞ g p₀) :
    ContMDiffAt 𝓘(ℝ, E₀) 𝓘(ℝ, E₀).tangent ∞
      (fun p ↦ (⟨p, g p⟩ : TangentBundle 𝓘(ℝ, E₀) E₀)) p₀ :=
  contMDiffAt_vectorSpace_iff_contDiffAt.2 (contMDiffAt_iff_contDiffAt.1 hg)

omit [FiniteDimensional ℝ F] [J.Boundaryless] in
/-- **Existence of smooth horizontal lifts along submersions**: if `f : M → B` is a `C^∞`
submersion between finite-dimensional boundaryless manifolds with `M` Hausdorff and σ-compact,
then every `C^∞` vector field `Y` on `B` lifts to a `C^∞` vector field `X` on `M` satisfying
`mfderiv I J f x (X x) = Y (f x)` for all `x : M`. -/
theorem exists_contMDiff_mfderiv_eq_of_isSubmersion {f : M → B}
    (hf : Manifold.IsSubmersion I J ∞ f)
    {Y : (b : B) → TangentSpace J b}
    (hY : ContMDiff J J.tangent ∞ (fun b ↦ (⟨b, Y b⟩ : TangentBundle J B))) :
    ∃ X : (x : M) → TangentSpace I x,
      ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)) ∧
      ∀ x : M, mfderiv I J f x (X x) = Y (f x) := by
  have hf_cd : ContMDiff I J ∞ f := hf.contMDiff
  have ht_conv : ∀ x : M, Convex ℝ {v : TangentSpace I x | mfderiv I J f x v = Y (f x)} := by
    intro x u hu v hv a b ha hb hab
    simp only [mem_ofPred_eq] at hu hv ⊢
    rw [map_add, map_smul, map_smul, hu, hv, ← add_smul, hab, one_smul]
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s_loc : (x : M) → TangentSpace I x,
      CMDiff[U] ∞ (T% s_loc) ∧
      ∀ y ∈ U, s_loc y ∈ {v : TangentSpace I y | mfderiv I J f y v = Y (f y)} := by
    intro x₀
    let h := (hf.isSubmersionAt x₀).isSubmersionAtOfComplement_complement
    let U : Set M := h.domChart.source
    let φ := h.domChart.extend I
    let ψ := h.codChart.extend J
    let Y_coord : M → F := fun y ↦ mvfderiv J ψ (f y) (Y (f y))
    let X_coord : M → E := fun y ↦ h.equiv.symm (Y_coord y, 0)
    let W : (p : E) → TangentSpace 𝓘(ℝ, E) p := fun p ↦ X_coord (φ.symm p)
    let s_loc : (y : M) → TangentSpace I y := VectorField.mpullback I 𝓘(ℝ, E) φ W
    refine ⟨U, h.domChart.open_source.mem_nhds h.mem_domChart_source, s_loc, ?_, fun y hy ↦ ?_⟩
    · intro y hy
      have hfy : f y ∈ h.codChart.source := h.source_subset_preimage_source hy
      have hψ_at : ContMDiffAt J 𝓘(ℝ, F) ∞ ψ (f y) :=
        h.codChart.contMDiffAt_extend h.codChart_mem_maximalAtlas hfy
      have hY_at : ContMDiffAt I J.tangent ∞ (fun z ↦ (⟨f z, Y (f z)⟩ : TangentBundle J B)) y :=
        (hY (f y)).comp y (hf_cd y)
      have hYcoord_at : ContMDiffAt I 𝓘(ℝ, F) ∞ Y_coord y := by
        have hmv : ContMDiffAt J.tangent 𝓘(ℝ, F) ∞
            (fun q : TangentBundle J B ↦ mvfderiv J ψ q.1 q.2) ⟨f y, Y (f y)⟩ :=
          hψ_at.contMDiffAt_mvfderiv_apply (m := ∞) (n := ∞) (by simp)
        exact (hmv.comp y hY_at).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      have hXcoord_at : ContMDiffAt I 𝓘(ℝ, E) ∞ X_coord y :=
        ((h.equiv.symm.contDiff (n := ∞)).contMDiff (Y_coord y, 0)).comp y
          (hYcoord_at.prodMk_space contMDiffAt_const)
      have hyφ_src : y ∈ φ.source := by simpa [φ, OpenPartialHomeomorph.extend_source] using hy
      have hφ_at : ContMDiffAt I 𝓘(ℝ, E) ∞ φ y :=
        h.domChart.contMDiffAt_extend h.domChart_mem_maximalAtlas hy
      have hφsymm_at : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ y) := by
        have hmem : φ y ∈ I '' h.domChart.target := by
          rw [I.image_eq h.domChart.target, ← OpenPartialHomeomorph.extend_target]
          exact φ.map_source hyφ_src
        have hopen : IsOpen (I '' h.domChart.target) := by
          rw [I.image_eq h.domChart.target, ← OpenPartialHomeomorph.extend_target]
          exact h.domChart.isOpen_extend_target
        exact (contMDiffOn_extend_symm h.domChart_mem_maximalAtlas).contMDiffAt
          (hopen.mem_nhds hmem)
      have hW_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun p ↦ X_coord (φ.symm p)) (φ y) := by
        have hX_at' : ContMDiffAt I 𝓘(ℝ, E) ∞ X_coord (φ.symm (φ y)) := by
          rwa [φ.left_inv hyφ_src]
        exact hX_at'.comp (φ y) hφsymm_at
      have hV_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun p ↦ (⟨p, W p⟩ : TangentBundle 𝓘(ℝ, E) E)) (φ y) :=
        contMDiffAt_tangentBundle_self hW_at
      have hinv := isInvertible_mfderiv_extend
        (IsManifold.maximalAtlas_subset_of_le (by simp) h.domChart_mem_maximalAtlas) hy
      exact (hV_at.mpullback_vectorField_preimage hφ_at hinv (by simp)).contMDiffWithinAt
    · simp only [mem_ofPred_eq]
      have hyφ_src : y ∈ φ.source := by simpa [φ, OpenPartialHomeomorph.extend_source] using hy
      have hfy : f y ∈ h.codChart.source := h.source_subset_preimage_source hy
      have hψ_inv := isInvertible_mfderiv_extend
        (IsManifold.maximalAtlas_subset_of_le (by simp) h.codChart_mem_maximalAtlas) hfy
      have hφ_inv := isInvertible_mfderiv_extend
        (IsManifold.maximalAtlas_subset_of_le (by simp) h.domChart_mem_maximalAtlas) hy
      refine hψ_inv.injective ?_
      have hchain :
          mfderiv J 𝓘(ℝ, F) ψ (f y) (mfderiv I J f y (s_loc y)) =
            h.projection (mfderiv I 𝓘(ℝ, E) φ y (s_loc y)) :=
        DFunLike.congr_fun (h.mfderiv_extend_comp_mfderiv (by simp) hy) (s_loc y)
      rw [hchain]
      have hloc_eq : mfderiv I 𝓘(ℝ, E) φ y (s_loc y) = X_coord y := by
        simp only [s_loc, VectorField.mpullback_apply]
        rw [hφ_inv.self_apply_inverse]
        simp only [W, φ.left_inv hyφ_src]
        rfl
      rw [hloc_eq]
      have hproj_eq : h.projection (X_coord y) = Y_coord y := by
        simp [X_coord, Manifold.IsSubmersionAtOfComplement.projection_apply]
      rw [hproj_eq]
      exact (mvfderiv_apply_eq_mfderiv_apply ψ (f y) (Y (f y))).symm
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (fun x ↦ TangentSpace I x)
    (fun x ↦ {v : TangentSpace I x | mfderiv I J f x v = Y (f x)}) ht_conv hloc
  refine ⟨s, fun x ↦ s.contMDiff x, fun x ↦ ?_⟩
  exact hs x

end HorizontalLift

section Ehresmann

/-- Every value of a `C^∞` submersion is a regular value. -/
theorem isRegularValue_of_isSubmersion {E H F G M B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace B] [ChartedSpace G B]
    {f : M → B} (hf : Manifold.IsSubmersion I J ∞ f) (b : B) : IsRegularValue I J f b := by
  rw [TauCeti.isRegularValue_iff]
  exact fun x _ ↦ isRegularPoint_iff.mpr ((hf.isSubmersionAt x).surjective_mfderiv (by simp))

private lemma isOpen_extChartAt_symm_image_ball {F G B : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    [TopologicalSpace B] [ChartedSpace G B] (b₀ : B) {r : ℝ}
    (hr : ball (extChartAt J b₀ b₀) r ⊆ (extChartAt J b₀).target) :
    IsOpen ((extChartAt J b₀).symm '' ball (extChartAt J b₀ b₀) r) := by
  let ψ := extChartAt J b₀
  have himg : ψ.symm '' ball (ψ b₀) r = ψ.source ∩ ψ ⁻¹' ball (ψ b₀) r := by
    ext b
    refine ⟨?_, ?_⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨ψ.map_target (hr hw), ?_⟩
      simpa [ψ.right_inv (hr hw)] using hw
    · rintro ⟨hb_src, hb_ball⟩
      exact ⟨ψ b, hb_ball, ψ.left_inv hb_src⟩
  rw [himg]
  exact (continuousOn_extChartAt b₀).isOpen_inter_preimage
    (isOpen_extChartAt_source b₀) isOpen_ball

private lemma ball_eq_iUnion_closedBall_sub {F : Type*} [NormedAddCommGroup F]
    {c₀ : F} {R : ℝ} :
    ball c₀ R = ⋃ n : ℕ, closedBall c₀ (R - 1 / ((n : ℝ) + 1)) := by
  ext y
  simp only [mem_ball, mem_iUnion, mem_closedBall]
  refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    exact ⟨n, by linarith⟩
  · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

private lemma isCompact_preimage_restrict_opens {M B : Type*} [TopologicalSpace M]
    [TopologicalSpace B] {f : M → B} (hprop : IsProperMap f)
    {B' : TopologicalSpace.Opens B} {M' : TopologicalSpace.Opens M}
    (hM' : (M' : Set M) = f ⁻¹' (B' : Set B)) {K : Set B'} (hK : IsCompact K) :
    IsCompact ((fun z : M' ↦ (⟨f z.1, by
      have hz : (z : M) ∈ (M' : Set M) := z.2
      rw [hM'] at hz; exact hz⟩ : B')) ⁻¹' K) := by
  let f' : M' → B' := fun z ↦ ⟨f z.1, Set.mem_preimage.mp (hM' ▸ (z.2 : (z : M) ∈ (M' : Set M)))⟩
  have hK' := hprop.isCompact_preimage (hK.image continuous_subtype_val)
  have himg : (Subtype.val : M' → M) '' (f' ⁻¹' K) = f ⁻¹' ((Subtype.val : B' → B) '' K) := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, hxM⟩, hxK, rfl⟩; exact ⟨f' ⟨x, hxM⟩, hxK, rfl⟩
    · rintro ⟨⟨b, hbB⟩, hbK, hfx⟩
      subst hfx
      exact ⟨⟨x, show x ∈ (M' : Set M) from hM'.symm ▸ (Set.mem_preimage.mpr hbB)⟩, hbK, rfl⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, himg]
  exact hK'

section FlowPrefix

private def flowPrefixNeg {d : ℕ} {M' : Type*} (φ : Fin d → ℝ → M' → M') :
    ∀ k : ℕ, k ≤ d → (Fin d → ℝ) → M' → M'
  | 0, _, _, z => z
  | k + 1, hk, t, z => φ ⟨k, hk⟩ (-t ⟨k, hk⟩) (flowPrefixNeg φ k (Nat.le_of_succ_le hk) t z)

private def flowPrefixPos {d : ℕ} {M' : Type*} (φ : Fin d → ℝ → M' → M') :
    ∀ k : ℕ, k ≤ d → (Fin d → ℝ) → M' → M'
  | 0, _, _, y => y
  | k + 1, hk, t, y => flowPrefixPos φ k (Nat.le_of_succ_le hk) t (φ ⟨k, hk⟩ (t ⟨k, hk⟩) y)

private lemma contMDiff_flowPrefixNeg {E H M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M'] [ChartedSpace H M']
    {d : ℕ} {φ : Fin d → ℝ → M' → M'}
    (hφ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M' ↦ φ i p.1 p.2)) :
    ∀ k (hk : k ≤ d), ContMDiff (𝓘(ℝ, Fin d → ℝ).prod I) I ∞
      (fun q : (Fin d → ℝ) × M' ↦ flowPrefixNeg φ k hk q.1 q.2)
  | 0, _ => contMDiff_snd
  | k + 1, hk => by
    have hcoord : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : (Fin d → ℝ) × M' ↦ -q.1 ⟨k, hk⟩) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) ⟨k, hk⟩).contDiff.contMDiff.comp
        contMDiff_fst).neg
    exact (hφ ⟨k, hk⟩).comp (hcoord.prodMk (contMDiff_flowPrefixNeg hφ k (Nat.le_of_succ_le hk)))

private lemma contMDiff_flowPrefixPos {E H M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M'] [ChartedSpace H M']
    {d : ℕ} {φ : Fin d → ℝ → M' → M'}
    (hφ : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M' ↦ φ i p.1 p.2)) :
    ∀ k (hk : k ≤ d), ContMDiff (𝓘(ℝ, Fin d → ℝ).prod I) I ∞
      (fun q : (Fin d → ℝ) × M' ↦ flowPrefixPos φ k hk q.1 q.2)
  | 0, _ => contMDiff_snd
  | k + 1, hk => by
    have hcoord : ContMDiff (𝓘(ℝ, Fin d → ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : (Fin d → ℝ) × M' ↦ q.1 ⟨k, hk⟩) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) ⟨k, hk⟩).contDiff.contMDiff.comp
        contMDiff_fst
    exact (contMDiff_flowPrefixPos hφ k (Nat.le_of_succ_le hk)).comp
      (contMDiff_fst.prodMk ((hφ ⟨k, hk⟩).comp (hcoord.prodMk contMDiff_snd)))

private lemma flowPrefixPos_flowPrefixNeg {d : ℕ} {M' : Type*} {φ : Fin d → ℝ → M' → M'}
    (hinv : ∀ i s z, φ i s (φ i (-s) z) = z) :
    ∀ k (hk : k ≤ d) (t : Fin d → ℝ) (z : M'),
      flowPrefixPos φ k hk t (flowPrefixNeg φ k hk t z) = z
  | 0, _, _, _ => rfl
  | k + 1, hk, t, z => by
    simp only [flowPrefixPos, flowPrefixNeg, hinv]
    exact flowPrefixPos_flowPrefixNeg hinv k (Nat.le_of_succ_le hk) t z

private lemma flowPrefixNeg_flowPrefixPos {d : ℕ} {M' : Type*} {φ : Fin d → ℝ → M' → M'}
    (hinv : ∀ i s y, φ i (-s) (φ i s y) = y) :
    ∀ k (hk : k ≤ d) (t : Fin d → ℝ) (y : M'),
      flowPrefixNeg φ k hk t (flowPrefixPos φ k hk t y) = y
  | 0, _, _, _ => rfl
  | k + 1, hk, t, y => by
    simp only [flowPrefixNeg, flowPrefixPos]
    rw [flowPrefixNeg_flowPrefixPos hinv k (Nat.le_of_succ_le hk) t (φ ⟨k, hk⟩ (t ⟨k, hk⟩) y)]
    exact hinv ⟨k, hk⟩ (t ⟨k, hk⟩) y

private def prefixFilter (d k : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ (i : ℕ) < k

private lemma notMem_prefixFilter {d k : ℕ} (hk : k < d) :
    (⟨k, hk⟩ : Fin d) ∉ prefixFilter d k := by simp [prefixFilter]

private lemma prefixFilter_succ {d k : ℕ} (hk : k < d) :
    prefixFilter d (k + 1) = insert ⟨k, hk⟩ (prefixFilter d k) := by
  ext i; simp only [prefixFilter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Fin.ext_iff]; omega

private lemma prefixFilter_self (d : ℕ) : prefixFilter d d = Finset.univ :=
  Finset.filter_true_of_mem fun i _ ↦ i.isLt

end FlowPrefix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J ∞ B]

private lemma isSubmersion_restrict_opens {f : M → B} (hf : Manifold.IsSubmersion I J ∞ f)
    {B' : TopologicalSpace.Opens B} {M' : TopologicalSpace.Opens M}
    (hM' : (M' : Set M) = f ⁻¹' (B' : Set B)) :
    Manifold.IsSubmersion I J ∞ (fun z : M' ↦
      (⟨f z.1, Set.mem_preimage.mp (hM' ▸ (z.2 : (z : M) ∈ (M' : Set M)))⟩ : B')) := by
  let f' : M' → B' := fun z ↦
    ⟨f z.1, Set.mem_preimage.mp (hM' ▸ (z.2 : (z : M) ∈ (M' : Set M)))⟩
  have hf'_cd : ContMDiff I J ∞ f' :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff B' f').mp (hf.contMDiff.comp contMDiff_subtype_val)
  refine (hf'_cd.isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun z ↦ ?_).isSubmersion
  intro w
  obtain ⟨v, hv⟩ := (hf.isSubmersionAt z.1).surjective_mfderiv (by simp)
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := J) (f' z) w)
  refine ⟨(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) z).symm v, ?_⟩
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := J) (f' z)).injective
  rw [TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_apply (f := f') (A := f) rfl,
    ContinuousLinearEquiv.apply_symm_apply, hv]

variable [J.Boundaryless] [T2Space M] [T2Space B]

private lemma eq_symm_add_smul_of_isMIntegralCurve {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H M'] [T2Space M'] [IsManifold I ∞ M']
    {B' : Type*} [TopologicalSpace B'] [ChartedSpace G B'] [T2Space B'] [IsManifold J ∞ B']
    {f' : M' → B'} (hf'_cd : ContMDiff I J ∞ f')
    {b₀' : B'} {R : ℝ}
    (hR : closedBall (extChartAt J b₀' b₀') (2.5 * R) ⊆ (extChartAt J b₀').target)
    {ρ : ContDiffBump (extChartAt J b₀' b₀')} (hrIn : ρ.rIn = 2 * R) (hrOut : ρ.rOut = 2.5 * R)
    {v : F} {X : (z : M') → TangentSpace I z}
    (hX_cd : ContMDiff I I.tangent ∞ (fun z ↦ (⟨z, X z⟩ : TangentBundle I M')))
    (hX_comp : IsCompleteVectorField X)
    (hX_lift : ∀ z, mfderiv I J f' z (X z) = bumpChartField b₀' ρ v (f' z))
    {z : M'} {p : F} (hp : f' z = (extChartAt J b₀').symm p) {t : ℝ}
    (hpt : ‖p - extChartAt J b₀' b₀'‖ + |t| * ‖v‖ < 2 * R) :
    f' (globalFlow X (hX_cd.of_le (by simp)) hX_comp t z) =
      (extChartAt J b₀').symm (p + t • v) := by
  let c₀ := extChartAt J b₀' b₀'
  let ψ := extChartAt J b₀'
  have hρ_tgt : closedBall c₀ ρ.rOut ⊆ ψ.target := by simpa [c₀, ψ, hrOut] using hR
  set δ := (ρ.rIn - ‖p - c₀‖ - |t| * ‖v‖) / (‖v‖ + 1) with hδ
  have hv1 : 0 < ‖v‖ + 1 := by positivity
  have hδ0 : 0 < δ := div_pos (by linarith [hrIn]) hv1
  have hδv : δ * (‖v‖ + 1) = ρ.rIn - ‖p - c₀‖ - |t| * ‖v‖ := div_mul_cancel₀ _ hv1.ne'
  let a : ℝ := -(|t| + δ)
  let b : ℝ := |t| + δ
  have hseg : ∀ s ∈ Ioo a b, p + s • v ∈ ball c₀ ρ.rIn := fun s hs ↦ by
    have hs' : |s| * ‖v‖ ≤ (|t| + δ) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (abs_lt.2 hs).le (norm_nonneg v)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
    calc ‖p - c₀ + s • v‖ ≤ ‖p - c₀‖ + |s| * ‖v‖ := by
          rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
      _ < ρ.rIn := by nlinarith
  have hcurve_seg : IsMIntegralCurveOn (fun s ↦ ψ.symm (p + s • v))
      (bumpChartField b₀' ρ v) (Ioo a b) :=
    isMIntegralCurveOn_bumpChartField v hρ_tgt hseg
  have hcurve_flow : IsMIntegralCurve
      (fun s ↦ f' (globalFlow X (hX_cd.of_le (by simp)) hX_comp s z))
      (bumpChartField b₀' ρ v) := fun s ↦ by
    have h1 := isMIntegralCurve_globalFlow (hX_cd.of_le (by simp)) hX_comp z s
    have h2 := (hf'_cd.mdifferentiable (by simp) _).hasMFDerivAt.comp s h1
    have hEq : (mfderiv I J f' (globalFlow X (hX_cd.of_le (by simp)) hX_comp s z)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X (globalFlow X (hX_cd.of_le (by simp)) hX_comp s z))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight
          (bumpChartField b₀' ρ v (f' (globalFlow X (hX_cd.of_le (by simp)) hX_comp s z))) := by
      ext1
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, hX_lift]
    have h2' : HasMFDerivAt 𝓘(ℝ, ℝ) J
        (fun t ↦ f' (globalFlow X (hX_cd.of_le (by simp)) hX_comp t z)) s
        ((mfderiv I J f' (globalFlow X (hX_cd.of_le (by simp)) hX_comp s z)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (X (globalFlow X (hX_cd.of_le (by simp)) hX_comp s z)))) := h2
    exact hEq ▸ h2'
  have hY_cd : ContMDiff J J.tangent 1
      (fun b ↦ (⟨b, bumpChartField b₀' ρ v b⟩ : TangentBundle J B')) :=
    (contMDiff_bumpChartField v (n := ∞) (m := (1 : ℕ∞)) (by simp) hρ_tgt).of_le (by simp)
  have h0_mem : (0 : ℝ) ∈ Ioo a b := ⟨by linarith [abs_nonneg t], by linarith [abs_nonneg t]⟩
  have ht_mem : t ∈ Ioo a b := abs_lt.1 (lt_add_of_pos_right _ hδ0)
  have hinit : f' (globalFlow X (hX_cd.of_le (by simp)) hX_comp 0 z) =
      ψ.symm (p + (0 : ℝ) • v) := by
    rw [Flow.map_zero_apply, hp, zero_smul, add_zero]
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless h0_mem hY_cd
    (hcurve_flow.isMIntegralCurveOn _) hcurve_seg hinit ht_mem

omit [T2Space M] [T2Space B] in
private lemma fiber_diffeomorph_of_localTriv {f : M → B}
    (hf : Manifold.IsSubmersion I J ∞ f) {U : TopologicalSpace.Opens B}
    {b b' : B} (hb' : b' ∈ U) :
    let _ := regularFiberChartedSpace (by simp) hf.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b))
      (isRegularValue_of_isSubmersion hf b)
    let _ := regularFiberChartedSpace (by simp) hf.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b'))
      (isRegularValue_of_isSubmersion hf b')
    ∀ Φ : (⟨f ⁻¹' (U : Set B), U.isOpen.preimage hf.contMDiff.continuous⟩ :
        TopologicalSpace.Opens M) ≃ₘ^∞⟮
        I, J.prod 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)⟯
        (U × {x : M // f x = b}),
      (∀ z, (Φ z).1.1 = f z.1) →
      Nonempty ({x : M // f x = b'} ≃ₘ^∞⟮
        𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ),
        𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)⟯ {x : M // f x = b}) := by
  intro _ _ Φ hΦ
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
  let _ := regularFiberChartedSpace (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b))
    (isRegularValue_of_isSubmersion hf b)
  let _ := regularFiberChartedSpace (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b'))
    (isRegularValue_of_isSubmersion hf b')
  have _ := isManifold_regularFiber (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b))
    (isRegularValue_of_isSubmersion hf b)
  have _ := isManifold_regularFiber (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b'))
    (isRegularValue_of_isSubmersion hf b')
  have hemb_b' := isSmoothEmbedding_coe_regularFiber (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b'))
    (isRegularValue_of_isSubmersion hf b')
  let M_U : TopologicalSpace.Opens M :=
    ⟨f ⁻¹' (U : Set B), U.isOpen.preimage hf.contMDiff.continuous⟩
  let toM_U : {x : M // f x = b'} → M_U := fun x ↦ ⟨x.1, by simpa [M_U, x.2] using hb'⟩
  have htoM_U : ContMDiff K I ∞ toM_U :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff M_U toM_U).mp hemb_b'.contMDiff
  let toFun : {x : M // f x = b'} → {x : M // f x = b} := fun x ↦ (Φ (toM_U x)).2
  have hinv_mem (y : {x : M // f x = b}) : f (Φ.symm (⟨b', hb'⟩, y)).1 = b' :=
    (hΦ (Φ.symm (⟨b', hb'⟩, y))).symm.trans
      (congrArg (fun p : U × {x : M // f x = b} ↦ p.1.1) (Φ.apply_symm_apply (⟨b', hb'⟩, y)))
  let invFun : {x : M // f x = b} → {x : M // f x = b'} := fun y ↦
    ⟨(Φ.symm (⟨b', hb'⟩, y)).1, hinv_mem y⟩
  refine ⟨⟨⟨toFun, invFun, fun x ↦ ?_, fun y ↦ ?_⟩, ?_, ?_⟩⟩
  · apply Subtype.ext
    have hfst : (Φ (toM_U x)).1 = ⟨b', hb'⟩ := Subtype.ext ((hΦ (toM_U x)).trans x.2)
    have hpair : (⟨b', hb'⟩, toFun x) = Φ (toM_U x) := Prod.ext hfst.symm rfl
    change (Φ.symm (⟨b', hb'⟩, toFun x)).1 = x.1
    rw [hpair, Φ.symm_apply_apply]
  · exact congrArg Prod.snd (Φ.apply_symm_apply (⟨b', hb'⟩, y))
  · exact contMDiff_snd.comp (Φ.contMDiff.comp htoM_U)
  · exact hemb_b'.contMDiff_iff_comp.mpr <| contMDiff_subtype_val.comp
      (Φ.symm.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))

/-- **Ehresmann local trivialization theorem**: for every proper `C^∞` submersion `f : M → B`
between Hausdorff finite-dimensional boundaryless manifolds and every `b₀ : B`, there exist an open
neighborhood `U` of `b₀` and a `C^∞` diffeomorphism `Φ : f⁻¹(U) ≃ₘ^∞ U × f⁻¹(b₀)` commuting with
the projection onto `U`. -/
theorem ehresmann_local_trivialization {f : M → B}
    (hf : Manifold.IsSubmersion I J ∞ f) (hprop : IsProperMap f) (b₀ : B) :
    let _ := regularFiberChartedSpace (by simp) hf.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b₀))
      (isRegularValue_of_isSubmersion hf b₀)
    ∃ U : TopologicalSpace.Opens B, b₀ ∈ U ∧
      ∃ Φ : (⟨f ⁻¹' (U : Set B), U.isOpen.preimage hf.contMDiff.continuous⟩ :
          TopologicalSpace.Opens M) ≃ₘ^∞⟮
          I, J.prod 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)⟯
          (U × {x : M // f x = b₀}),
        ∀ z, (Φ z).1.1 = f z.1 := by
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
  let _ := regularFiberChartedSpace (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b₀))
    (isRegularValue_of_isSubmersion hf b₀)
  have _ := isManifold_regularFiber (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b₀))
    (isRegularValue_of_isSubmersion hf b₀)
  have hemb_fib := isSmoothEmbedding_coe_regularFiber (by simp) hf.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b₀))
    (isRegularValue_of_isSubmersion hf b₀)
  let ψ := extChartAt J b₀
  let c₀ : F := ψ b₀
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.1 (extChartAt_target_mem_nhds (I := J) b₀)
  let R : ℝ := r₀ / 3
  have hR_pos : 0 < R := by positivity
  have h3R_sub : closedBall c₀ (3 * R) ⊆ ψ.target := by
    have h3 : 3 * R = r₀ := by simp [R]; ring
    rwa [h3]
  have hball3R_sub : ball c₀ (3 * R) ⊆ ψ.target := ball_subset_closedBall.trans h3R_sub
  let B'_set : Set B := ψ.symm '' ball c₀ (3 * R)
  have hB'_open : IsOpen B'_set := isOpen_extChartAt_symm_image_ball b₀ hball3R_sub
  let B' : TopologicalSpace.Opens B := ⟨B'_set, hB'_open⟩
  have hb₀B' : b₀ ∈ B' :=
    ⟨c₀, mem_ball_self (by positivity), ψ.left_inv (mem_extChartAt_source b₀)⟩
  let b₀' : B' := ⟨b₀, hb₀B'⟩
  let M' : TopologicalSpace.Opens M := ⟨f ⁻¹' B'_set, hB'_open.preimage hf.contMDiff.continuous⟩
  let f' : M' → B' := fun z ↦ ⟨f z.1, z.2⟩
  have hf'_sub : Manifold.IsSubmersion I J ∞ f' := isSubmersion_restrict_opens hf rfl
  have hf'_cd : ContMDiff I J ∞ f' := hf'_sub.contMDiff
  have hf'_comp : ∀ {C : Set B'}, IsCompact C → IsCompact (f' ⁻¹' C) :=
    isCompact_preimage_restrict_opens hprop rfl
  have : SigmaCompactSpace B' := by
    refine SigmaCompactSpace_iff_exists_compact_covering.mpr ?_
    refine ⟨fun n ↦ (Subtype.val : B' → B) ⁻¹'
        (ψ.symm '' closedBall c₀ (3 * R - 1 / ((n : ℝ) + 1))), fun n ↦ ?_, ?_⟩
    · have hsub_tgt : closedBall c₀ (3 * R - 1 / ((n : ℝ) + 1)) ⊆ ψ.target := fun x hx ↦
        hball3R_sub <| by
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [mem_closedBall] at hx; rw [mem_ball]; linarith
      have hK_img : IsCompact (ψ.symm '' closedBall c₀ (3 * R - 1 / ((n : ℝ) + 1))) :=
        (isCompact_closedBall _ _).image_of_continuousOn
          ((continuousOn_extChartAt_symm b₀).mono hsub_tgt)
      have hK_sub : ψ.symm '' closedBall c₀ (3 * R - 1 / ((n : ℝ) + 1)) ⊆ B'_set := by
        rintro b ⟨w, hw, rfl⟩
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨w, by rw [mem_ball]; rw [mem_closedBall] at hw; linarith, rfl⟩
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
      change IsCompact ((Subtype.val : B' → B) '' ((Subtype.val : B' → B) ⁻¹' _))
      rw [Set.image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_self_of_subset_left (show _ ⊆ (B' : Set B) from hK_sub)]
      exact hK_img
    · refine eq_univ_of_forall fun b ↦ ?_
      obtain ⟨w, hw, hwb⟩ := b.2
      rw [ball_eq_iUnion_closedBall_sub (F := F) (c₀ := c₀), mem_iUnion] at hw
      obtain ⟨n, hn⟩ := hw
      exact mem_iUnion.mpr ⟨n, mem_preimage.mpr ⟨w, hn, hwb⟩⟩
  have : SigmaCompactSpace M' := by
    refine SigmaCompactSpace_iff_exists_compact_covering.mpr ?_
    obtain ⟨K_B, hK_B, hK_cov⟩ := SigmaCompactSpace.exists_compact_covering (X := B')
    refine ⟨fun n ↦ f' ⁻¹' K_B n, fun n ↦ hf'_comp (hK_B n), ?_⟩
    rw [← preimage_iUnion, hK_cov, preimage_univ]
  let ψ' := extChartAt J b₀'
  have hψ'c : ψ' b₀' = c₀ := by change J (chartAt G b₀ b₀) = J (chartAt G b₀ b₀); rfl
  have hψ'_target : closedBall (ψ' b₀') (2.5 * R) ⊆ ψ'.target := by
    rw [hψ'c, B'.extChartAt_target_eq b₀']
    intro p hp
    have hp_ball3R : p ∈ ball c₀ (3 * R) := by rw [mem_closedBall] at hp; rw [mem_ball]; linarith
    exact ⟨hball3R_sub hp_ball3R, ⟨p, hp_ball3R, rfl⟩⟩
  let ρ : ContDiffBump (ψ' b₀') :=
    { rIn := 2 * R, rOut := 2.5 * R, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  have hρ_tgt : closedBall (ψ' b₀') ρ.rOut ⊆ ψ'.target := hψ'_target
  let d : ℕ := Module.finrank ℝ F
  let bBasis : Module.Basis (Fin d) ℝ F := Module.finBasis ℝ F
  let Y' : Fin d → (b : B') → TangentSpace J b := fun i ↦ bumpChartField b₀' ρ (bBasis i)
  have hY'_cd : ∀ i, ContMDiff J J.tangent ∞ (fun b ↦ (⟨b, Y' i b⟩ : TangentBundle J B')) :=
    fun i ↦ contMDiff_bumpChartField (bBasis i) (n := ∞) (m := (⊤ : ℕ∞)) (by simp) hρ_tgt
  have hlifts : ∀ i : Fin d, ∃ X₀ : (z : M') → TangentSpace I z,
      ContMDiff I I.tangent ∞ (fun z ↦ (⟨z, X₀ z⟩ : TangentBundle I M')) ∧
      ∀ z : M', mfderiv I J f' z (X₀ z) = Y' i (f' z) :=
    fun i ↦ exists_contMDiff_mfderiv_eq_of_isSubmersion hf'_sub (hY'_cd i)
  choose X_raw hX_raw_cd hX_raw_lift using hlifts
  let K_B : Set B' := ψ'.symm '' closedBall (ψ' b₀') ρ.rOut
  have hK_B_comp : IsCompact K_B :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm b₀').mono hρ_tgt)
  obtain ⟨χ, hχ_cd, hχ_one, hχ_supp, -, -⟩ :=
    hK_B_comp.exists_contMDiff_one_nhds_tsupport_subset (I := J) isOpen_univ (subset_univ K_B)
  let X : Fin d → (z : M') → TangentSpace I z := fun i z ↦ χ (f' z) • X_raw i z
  have hX_cd : ∀ i, ContMDiff I I.tangent ∞ (fun z ↦ (⟨z, X i z⟩ : TangentBundle I M')) :=
    fun i ↦ (hχ_cd.comp hf'_cd).smul_section (hX_raw_cd i)
  have hX_comp : ∀ i, IsCompleteVectorField (X i) := fun i ↦ by
    refine isCompleteVectorField_of_isCompact_of_eq_zero_off ((hX_cd i).of_le (by simp))
      (hf'_comp hχ_supp) fun z hz ↦ ?_
    dsimp only [X]
    have hnot : f' z ∉ Function.support χ := fun h ↦ hz (subset_tsupport χ h)
    rw [Function.notMem_support.1 hnot, zero_smul]
  have hX_lift : ∀ i z, mfderiv I J f' z (X i z) = Y' i (f' z) := fun i z ↦ by
    simp only [X, map_smul, hX_raw_lift i z]
    by_cases hz : f' z ∈ K_B
    · rw [hχ_one.self_of_nhdsSet _ hz, one_smul]
    · dsimp only [Y']; rw [bumpChartField_eq_zero (bBasis i) hz, smul_zero]
  let φ : Fin d → ℝ → M' → M' := fun i t z ↦
    globalFlow (X i) ((hX_cd i).of_le (by simp)) (hX_comp i) t z
  have hφ_cd : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M' ↦ φ i p.1 p.2) :=
    fun i ↦ contMDiff_globalFlow_uncurry (hX_comp i) (by simp) (hX_cd i)
  have hφ_inv : ∀ i s z, φ i s (φ i (-s) z) = z := fun i s z ↦ by
    simp only [φ]; rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  have hφ_inv' : ∀ i s z, φ i (-s) (φ i s z) = z := fun i s z ↦ by
    simp only [φ]; rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  let coordCLM : Fin d → F →L[ℝ] ℝ := fun i ↦ (bBasis.coord i).toContinuousLinearMap
  let S : ℝ := ∑ i : Fin d, ‖coordCLM i‖ * ‖bBasis i‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let r : ℝ := R / (1 + S)
  have hr_pos : 0 < r := div_pos hR_pos (by linarith)
  have hr_le_R : r ≤ R := div_le_self hR_pos.le (by linarith)
  have hr_3R : ball c₀ r ⊆ ψ.target := (ball_subset_ball (by linarith)).trans hball3R_sub
  let U_set : Set B := ψ.symm '' ball c₀ r
  have hU_open : IsOpen U_set := isOpen_extChartAt_symm_image_ball b₀ hr_3R
  let U : TopologicalSpace.Opens B := ⟨U_set, hU_open⟩
  have hb₀U : b₀ ∈ U := ⟨c₀, mem_ball_self hr_pos, ψ.left_inv (mem_extChartAt_source b₀)⟩
  have hU_le_B' : U ≤ B' := fun b ⟨w, hw, hwb⟩ ↦
    ⟨w, mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hw) (by linarith)), hwb⟩
  let M_U : TopologicalSpace.Opens M :=
    ⟨f ⁻¹' (U : Set B), hU_open.preimage hf.contMDiff.continuous⟩
  have hM_U_le_M' : M_U ≤ M' := fun z hz ↦ hU_le_B' hz
  have hψ_U : ∀ b ∈ U, b ∈ ψ.source ∧ ψ b ∈ ball c₀ r := by
    rintro b ⟨w, hw, rfl⟩
    exact ⟨ψ.map_target (hr_3R hw), by simpa [ψ.right_inv (hr_3R hw)] using hw⟩
  let coeffs : B' → (Fin d → ℝ) := fun b i ↦ coordCLM i (ψ' b - c₀)
  have hcoeffs_cd : ContMDiff J 𝓘(ℝ, Fin d → ℝ) ∞ coeffs := by
    refine contMDiff_pi_module_iff.mpr fun i ↦ (coordCLM i).contDiff.contMDiff.comp ?_
    have hψ'_cd : ContMDiff J 𝓘(ℝ, F) ∞ ψ' := fun b ↦ by
      have hb_src : b ∈ (chartAt G b₀').source := by
        rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
        obtain ⟨w, hw, hwb⟩ := b.2
        have hbψ : (b : B) ∈ ψ.source := by rw [← hwb]; exact ψ.map_target (hball3R_sub hw)
        simpa [ψ, extChartAt_source] using hbψ
      exact contMDiffAt_extChartAt' hb_src
    exact hψ'_cd.sub contMDiff_const
  have hcoeff_bound : ∀ {p : F}, p ∈ ball c₀ r →
      ‖p - c₀‖ + ∑ i : Fin d, |coordCLM i (p - c₀)| * ‖bBasis i‖ < 2 * R := fun {p} hp ↦ by
    have hp_lt : ‖p - c₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hp
    have hterm (i : Fin d) :
        |coordCLM i (p - c₀)| * ‖bBasis i‖ ≤ (‖coordCLM i‖ * ‖bBasis i‖) * r := by
      have h1 := ((coordCLM i).le_opNorm (p - c₀)).trans
        (mul_le_mul_of_nonneg_left hp_lt.le (norm_nonneg _))
      rw [Real.norm_eq_abs] at h1
      nlinarith [norm_nonneg (bBasis i)]
    have hsum : ∑ i : Fin d, |coordCLM i (p - c₀)| * ‖bBasis i‖ ≤ S * r :=
      (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp [S, Finset.sum_mul])
    have hSR : (1 + S) * r = R := by simp [r]; field_simp [(by linarith : 1 + S ≠ 0)]
    linarith
  have hsum_repr (p : F) : ∑ i : Fin d, coordCLM i (p - c₀) • bBasis i = p - c₀ :=
    bBasis.sum_repr (p - c₀)
  have hneg_img : ∀ k (hk : k ≤ d) (t : Fin d → ℝ) (z : M') (p : F),
      f' z = ψ'.symm p →
      ‖p - c₀‖ + ∑ i ∈ prefixFilter d k, |t i| * ‖bBasis i‖ < 2 * R →
      f' (flowPrefixNeg φ k hk t z) = ψ'.symm (p - ∑ i ∈ prefixFilter d k, t i • bBasis i) := by
    intro k
    induction k with
    | zero => intro _ t z p hp _; simpa [flowPrefixNeg, prefixFilter] using hp
    | succ k ih =>
      intro hk t z p hp hbd
      have hprev := ih (Nat.le_of_succ_le hk) t z p hp <| by
        rw [prefixFilter_succ hk, Finset.sum_insert (notMem_prefixFilter hk)] at hbd
        linarith [show 0 ≤ |t ⟨k, hk⟩| * ‖bBasis ⟨k, hk⟩‖ by positivity]
      let p_prev : F := p - ∑ i ∈ prefixFilter d k, t i • bBasis i
      have hprev_bd : ‖p_prev - c₀‖ + |-t ⟨k, hk⟩| * ‖bBasis ⟨k, hk⟩‖ < 2 * R := by
        have htri : ‖p_prev - c₀‖ ≤ ‖p - c₀‖ + ∑ i ∈ prefixFilter d k, |t i| * ‖bBasis i‖ := by
          calc ‖p - ∑ i ∈ prefixFilter d k, t i • bBasis i - c₀‖
              = ‖(p - c₀) - ∑ i ∈ prefixFilter d k, t i • bBasis i‖ := by abel_nf
            _ ≤ ‖p - c₀‖ + ‖∑ i ∈ prefixFilter d k, t i • bBasis i‖ := norm_sub_le _ _
            _ ≤ ‖p - c₀‖ + ∑ i ∈ prefixFilter d k, ‖t i • bBasis i‖ :=
                add_le_add le_rfl (norm_sum_le _ _)
            _ = ‖p - c₀‖ + ∑ i ∈ prefixFilter d k, |t i| * ‖bBasis i‖ := by
                simp_rw [norm_smul, Real.norm_eq_abs]
        rw [prefixFilter_succ hk, Finset.sum_insert (notMem_prefixFilter hk)] at hbd
        rw [abs_neg]; linarith
      have hstep := eq_symm_add_smul_of_isMIntegralCurve hf'_cd hψ'_target rfl rfl
        (hX_cd ⟨k, hk⟩) (hX_comp ⟨k, hk⟩) (hX_lift ⟨k, hk⟩) hprev (by rw [hψ'c]; exact hprev_bd)
      have hrhs : p_prev + (-t ⟨k, hk⟩) • bBasis ⟨k, hk⟩ =
          p - ∑ i ∈ prefixFilter d (k + 1), t i • bBasis i := by
        rw [prefixFilter_succ hk, Finset.sum_insert (notMem_prefixFilter hk)]
        dsimp only [p_prev]; rw [neg_smul]; abel
      change f' (flowPrefixNeg φ (k + 1) hk t z) =
        ψ'.symm (p_prev + (-t ⟨k, hk⟩) • bBasis ⟨k, hk⟩) at hstep
      rwa [hrhs] at hstep
  have hpos_img : ∀ k (hk : k ≤ d) (t : Fin d → ℝ) (y : M') (p : F),
      f' y = ψ'.symm p →
      ‖p - c₀‖ + ∑ i ∈ prefixFilter d k, |t i| * ‖bBasis i‖ < 2 * R →
      f' (flowPrefixPos φ k hk t y) = ψ'.symm (p + ∑ i ∈ prefixFilter d k, t i • bBasis i) := by
    intro k
    induction k with
    | zero => intro _ t y p hp _; simpa [flowPrefixPos, prefixFilter] using hp
    | succ k ih =>
      intro hk t y p hp hbd
      have hbd_step : ‖p - c₀‖ + |t ⟨k, hk⟩| * ‖bBasis ⟨k, hk⟩‖ < 2 * R := by
        rw [prefixFilter_succ hk, Finset.sum_insert (notMem_prefixFilter hk)] at hbd
        have hnonneg : 0 ≤ ∑ i ∈ prefixFilter d k, |t i| * ‖bBasis i‖ :=
          Finset.sum_nonneg fun i _ ↦ by positivity
        linarith
      have hstep := eq_symm_add_smul_of_isMIntegralCurve hf'_cd hψ'_target rfl rfl
        (hX_cd ⟨k, hk⟩) (hX_comp ⟨k, hk⟩) (hX_lift ⟨k, hk⟩) hp (by rw [hψ'c]; exact hbd_step)
      let p_next : F := p + t ⟨k, hk⟩ • bBasis ⟨k, hk⟩
      have hnext_bd : ‖p_next - c₀‖ + ∑ i ∈ prefixFilter d k, |t i| * ‖bBasis i‖ < 2 * R := by
        have htri : ‖p_next - c₀‖ ≤ ‖p - c₀‖ + |t ⟨k, hk⟩| * ‖bBasis ⟨k, hk⟩‖ := by
          calc ‖p + t ⟨k, hk⟩ • bBasis ⟨k, hk⟩ - c₀‖
              = ‖(p - c₀) + t ⟨k, hk⟩ • bBasis ⟨k, hk⟩‖ := by abel_nf
            _ ≤ ‖p - c₀‖ + ‖t ⟨k, hk⟩ • bBasis ⟨k, hk⟩‖ := norm_add_le _ _
            _ = ‖p - c₀‖ + |t ⟨k, hk⟩| * ‖bBasis ⟨k, hk⟩‖ := by rw [norm_smul, Real.norm_eq_abs]
        rw [prefixFilter_succ hk, Finset.sum_insert (notMem_prefixFilter hk)] at hbd
        linarith
      have hrest := ih (Nat.le_of_succ_le hk) t (φ ⟨k, hk⟩ (t ⟨k, hk⟩) y) p_next hstep hnext_bd
      change f' (flowPrefixPos φ k (Nat.le_of_succ_le hk) t (φ ⟨k, hk⟩ (t ⟨k, hk⟩) y)) =
        ψ'.symm (p + ∑ i ∈ prefixFilter d (k + 1), t i • bBasis i)
      rw [prefixFilter_succ hk, Finset.sum_insert (notMem_prefixFilter hk), ← add_assoc]
      exact hrest
  have hU_mem_ψ' (b : U) : (U.inclusion hU_le_B' b) ∈ ψ'.source := by
    rw [extChartAt_source, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
    simpa [ψ, extChartAt_source] using (hψ_U b.1 b.2).1
  have hU_ball (b : U) : ψ' (U.inclusion hU_le_B' b) ∈ ball c₀ r := by
    change ψ b.1 ∈ ball c₀ r
    exact (hψ_U b.1 b.2).2
  have hpos_flow (b : U) (y : {x : M // f x = b₀}) :
      f' (flowPrefixPos φ d le_rfl (coeffs (U.inclusion hU_le_B' b))
        ⟨y.1, show y.1 ∈ M' from show f y.1 ∈ B' from y.2.symm ▸ hb₀B'⟩) =
        U.inclusion hU_le_B' b := by
    let b' : B' := U.inclusion hU_le_B' b
    let y' : M' := ⟨y.1, show y.1 ∈ M' from show f y.1 ∈ B' from y.2.symm ▸ hb₀B'⟩
    have hp : f' y' = ψ'.symm c₀ := by
      rw [show f' y' = b₀' from Subtype.ext y.2, ← hψ'c, ψ'.left_inv (mem_extChartAt_source b₀')]
    have hbd : ‖c₀ - c₀‖ + ∑ i ∈ prefixFilter d d, |coeffs b' i| * ‖bBasis i‖ < 2 * R := by
      rw [prefixFilter_self, sub_self, norm_zero, zero_add]
      linarith [hcoeff_bound (hU_ball b), norm_nonneg (ψ' b' - c₀)]
    have hflow := hpos_img d le_rfl (coeffs b') y' c₀ hp hbd
    rw [prefixFilter_self] at hflow
    have hrepr : c₀ + ∑ i : Fin d, coeffs b' i • bBasis i = ψ' b' := by
      rw [show ∑ i : Fin d, coeffs b' i • bBasis i = ψ' b' - c₀ from hsum_repr (ψ' b')]; abel
    rwa [hrepr, ψ'.left_inv (hU_mem_ψ' b)] at hflow
  have htoFib_mem (z : M_U) :
      f (flowPrefixNeg φ d le_rfl (coeffs (f' (M_U.inclusion hM_U_le_M' z)))
        (M_U.inclusion hM_U_le_M' z)).1 = b₀ := by
    let bU : U := ⟨f z.1, z.2⟩
    let b' : B' := U.inclusion hU_le_B' bU
    have hp : f' (M_U.inclusion hM_U_le_M' z) = ψ'.symm (ψ' b') := by
      rw [show f' (M_U.inclusion hM_U_le_M' z) = b' from rfl, ψ'.left_inv (hU_mem_ψ' bU)]
    have hbd : ‖ψ' b' - c₀‖ + ∑ i ∈ prefixFilter d d, |coeffs b' i| * ‖bBasis i‖ < 2 * R := by
      rw [prefixFilter_self]; exact hcoeff_bound (hU_ball bU)
    have hflow := hneg_img d le_rfl (coeffs b') (M_U.inclusion hM_U_le_M' z) (ψ' b') hp hbd
    rw [prefixFilter_self] at hflow
    have hrepr : ψ' b' - ∑ i : Fin d, coeffs b' i • bBasis i = c₀ := by
      rw [show ∑ i : Fin d, coeffs b' i • bBasis i = ψ' b' - c₀ from hsum_repr (ψ' b')]; abel
    rw [hrepr, ← hψ'c, ψ'.left_inv (mem_extChartAt_source b₀')] at hflow
    exact congrArg Subtype.val hflow
  have htoM_U_mem (b : U) (y : {x : M // f x = b₀}) :
      f (flowPrefixPos φ d le_rfl (coeffs (U.inclusion hU_le_B' b))
        ⟨y.1, show y.1 ∈ M' from show f y.1 ∈ B' from y.2.symm ▸ hb₀B'⟩).1 ∈ U := by
    have hmem : f (flowPrefixPos φ d le_rfl (coeffs (U.inclusion hU_le_B' b))
        ⟨y.1, show y.1 ∈ M' from show f y.1 ∈ B' from y.2.symm ▸ hb₀B'⟩).1 = b.1 :=
      congrArg (fun q : B' ↦ (q : B)) (hpos_flow b y)
    rw [hmem]
    exact b.2
  let toFun : M_U → U × {x : M // f x = b₀} := fun z ↦
    (⟨f z.1, z.2⟩,
      ⟨(flowPrefixNeg φ d le_rfl (coeffs (f' (M_U.inclusion hM_U_le_M' z)))
        (M_U.inclusion hM_U_le_M' z)).1, htoFib_mem z⟩)
  let invFun : U × {x : M // f x = b₀} → M_U := fun q ↦
    ⟨(flowPrefixPos φ d le_rfl (coeffs (U.inclusion hU_le_B' q.1))
      ⟨q.2.1, show q.2.1 ∈ M' from show f q.2.1 ∈ B' from q.2.2.symm ▸ hb₀B'⟩).1,
      htoM_U_mem q.1 q.2⟩
  refine ⟨U, hb₀U, ⟨⟨toFun, invFun, fun z ↦ ?_, fun ⟨b, y⟩ ↦ ?_⟩, ?_, ?_⟩, fun _ ↦ rfl⟩
  · apply Subtype.ext
    change (flowPrefixPos φ d le_rfl (coeffs (f' (M_U.inclusion hM_U_le_M' z)))
      (flowPrefixNeg φ d le_rfl (coeffs (f' (M_U.inclusion hM_U_le_M' z)))
        (M_U.inclusion hM_U_le_M' z))).1 = z.1
    rw [flowPrefixPos_flowPrefixNeg hφ_inv]
  · apply Prod.ext
    · exact Subtype.ext (congrArg (fun q : B' ↦ (q : B)) (hpos_flow b y))
    · apply Subtype.ext
      change (flowPrefixNeg φ d le_rfl (coeffs (f' (M_U.inclusion hM_U_le_M' (invFun (b, y)))))
        (M_U.inclusion hM_U_le_M' (invFun (b, y)))).1 = y.1
      rw [show f' (M_U.inclusion hM_U_le_M' (invFun (b, y))) = U.inclusion hU_le_B' b from
        hpos_flow b y]
      exact congrArg Subtype.val
        (flowPrefixNeg_flowPrefixPos hφ_inv' d le_rfl (coeffs (U.inclusion hU_le_B' b))
          ⟨y.1, show y.1 ∈ M' from show f y.1 ∈ B' from y.2.symm ▸ hb₀B'⟩)
  · refine ContMDiff.prodMk
      ((TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp (hf.contMDiff.comp contMDiff_subtype_val))
      (hemb_fib.contMDiff_iff_comp.mpr <| contMDiff_subtype_val.comp <|
        (contMDiff_flowPrefixNeg hφ_cd d le_rfl).comp
          ((hcoeffs_cd.comp (hf'_cd.comp (contMDiff_inclusion hM_U_le_M'))).prodMk
            (contMDiff_inclusion hM_U_le_M')))
  · refine (TauCeti.ContMDiff.subtypeVal_comp_iff M_U _).mp ?_
    have hy_cd : ContMDiff (J.prod K) I ∞
        (fun q : U × {x : M // f x = b₀} ↦
          (⟨q.2.1, show q.2.1 ∈ M' from show f q.2.1 ∈ B' from q.2.2.symm ▸ hb₀B'⟩ : M')) :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff M' _).mp (hemb_fib.contMDiff.comp contMDiff_snd)
    exact (contMDiff_subtype_val.comp ((contMDiff_flowPrefixPos hφ_cd d le_rfl).comp
      ((hcoeffs_cd.comp ((contMDiff_inclusion hU_le_B').comp contMDiff_fst)).prodMk hy_cd))).congr
      fun _ ↦ rfl

/-- **Connected-base fiber transport**: for a proper `C^∞` submersion `f : M → B` between
Hausdorff finite-dimensional boundaryless manifolds over a connected base `B`, any two regular
fibers `{x : M // f x = b₀}` and `{x : M // f x = b₁}` are `C^∞` diffeomorphic. -/
theorem nonempty_diffeomorph_regularFiber [ConnectedSpace B] {f : M → B}
    (hf : Manifold.IsSubmersion I J ∞ f) (hprop : IsProperMap f) (b₀ b₁ : B) :
    let _ := regularFiberChartedSpace (by simp) hf.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b₀))
      (isRegularValue_of_isSubmersion hf b₀)
    let _ := regularFiberChartedSpace (by simp) hf.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b₁))
      (isRegularValue_of_isSubmersion hf b₁)
    Nonempty ({x : M // f x = b₀} ≃ₘ^∞⟮
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ),
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)⟯ {x : M // f x = b₁}) := by
  intro _ _
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
  let Fiber : B → Type _ := fun b ↦ {x : M // f x = b}
  let cs : ∀ b : B, ChartedSpace (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) (Fiber b) :=
    fun b ↦ regularFiberChartedSpace (by simp) hf.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := J) (M := B) (x := b))
      (isRegularValue_of_isSubmersion hf b)
  let S : Set B := {b : B | @Nonempty (@Diffeomorph ℝ _ _ _ _ _ _ _ _ _ _ _ K K
    (Fiber b₀) _ (cs b₀) (Fiber b) _ (cs b) ∞)}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro b ⟨e₀⟩
    obtain ⟨U, hbU, Φ, hΦ⟩ := ehresmann_local_trivialization hf hprop b
    refine ⟨U, fun b' hb' ↦ ?_, U.isOpen, hbU⟩
    obtain ⟨e₁⟩ := fiber_diffeomorph_of_localTriv hf hb' Φ hΦ
    exact ⟨e₀.trans e₁.symm⟩
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro b hb
    obtain ⟨U, hbU, Φ, hΦ⟩ := ehresmann_local_trivialization hf hprop b
    refine ⟨U, fun b' hb' ⟨e₀⟩ ↦ hb ?_, U.isOpen, hbU⟩
    obtain ⟨e₁⟩ := fiber_diffeomorph_of_localTriv hf hb' Φ hΦ
    exact ⟨e₀.trans e₁⟩
  have hb₀S : b₀ ∈ S := ⟨let _ := cs b₀; Diffeomorph.refl K (Fiber b₀) ∞⟩
  have hS_univ : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨b₀, hb₀S⟩
  have hb₁S : b₁ ∈ S := hS_univ ▸ mem_univ b₁
  exact hb₁S

end Ehresmann

section QuotientBundles

/-- Fiberwise restriction of a base-preserving action of `G` on `F₀ × B` to the slice over
`b : B`, acting by `g •_b x = (g • (x, b)).1`. -/
@[expose, instance_reducible]
def fiberAction (G : Type*) {F₀ B : Type*} [Group G] [MulAction G (F₀ × B)]
    (hproj : ∀ (g : G) (p : F₀ × B), (g • p).2 = p.2) (b : B) : MulAction G F₀ where
  smul g x := (g • (x, b)).1
  one_smul x := by
    change ((1 : G) • (x, b)).1 = x
    rw [one_smul]
  mul_smul g₁ g₂ x := by
    have h2 : g₂ • (x, b) = ((g₂ • (x, b)).1, b) := Prod.ext rfl (hproj g₂ (x, b))
    change ((g₁ * g₂) • (x, b)).1 = (g₁ • ((g₂ • (x, b)).1, b)).1
    rw [mul_smul, ← h2]

theorem fiberAction_smul {G F₀ B : Type*} [Group G] [MulAction G (F₀ × B)]
    (hproj : ∀ (g : G) (p : F₀ × B), (g • p).2 = p.2) (b : B) (g : G) (x : F₀) :
    @SMul.smul G F₀ (fiberAction G hproj b).toSMul g x = (g • (x, b)).1 := rfl

/-- Copy of the fiber `F₀` over a base point `b : B`, carrying the induced fiberwise `G`-action
`(g, x) ↦ (g • (x, b)).1` as its canonical instance. Keeping distinct types per base point `b`
avoids typeclass collisions between distinct fibers. -/
@[ext]
structure FiberPoint (G : Type*) {F₀ B : Type*} [Group G] [MulAction G (F₀ × B)]
    (hproj : ∀ (g : G) (p : F₀ × B), (g • p).2 = p.2) (b : B) where
  /-- Pack a point of `F₀` into the fiber copy over `b`. -/
  toFiberPoint ::
  /-- Underlying point of `F₀`. -/
  ofFiberPoint : F₀

namespace FiberPoint

section Topology

variable (G : Type*) {F₀ B : Type*} [Group G] [MulAction G (F₀ × B)]
  (hproj : ∀ (g : G) (p : F₀ × B), (g • p).2 = p.2) (b : B)

instance instMulAction : MulAction G (FiberPoint G hproj b) where
  smul g x := { ofFiberPoint := (g • (x.ofFiberPoint, b)).1 }
  one_smul x := FiberPoint.ext <| by
    change ((1 : G) • (x.ofFiberPoint, b)).1 = x.ofFiberPoint
    rw [one_smul]
  mul_smul g₁ g₂ x := FiberPoint.ext <| by
    have h2 : g₂ • (x.ofFiberPoint, b) = ((g₂ • (x.ofFiberPoint, b)).1, b) :=
      Prod.ext rfl (hproj g₂ (x.ofFiberPoint, b))
    change ((g₁ * g₂) • (x.ofFiberPoint, b)).1 = (g₁ • ((g₂ • (x.ofFiberPoint, b)).1, b)).1
    rw [mul_smul, ← h2]

@[simp, grind =]
theorem ofFiberPoint_smul (g : G) (x : FiberPoint G hproj b) :
    (g • x).ofFiberPoint = (g • (x.ofFiberPoint, b)).1 := rfl

instance instIsCancelSMul [IsCancelSMul G (F₀ × B)] : IsCancelSMul G (FiberPoint G hproj b) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x hgx ↦ by
    have hfst : (g • (x.ofFiberPoint, b)).1 = (x.ofFiberPoint, b).1 := by
      simpa [ofFiberPoint_smul] using congrArg ofFiberPoint hgx
    have hp : g • (x.ofFiberPoint, b) = (1 : G) • (x.ofFiberPoint, b) :=
      (Prod.ext hfst (hproj g (x.ofFiberPoint, b))).trans (one_smul G (x.ofFiberPoint, b)).symm
    exact IsCancelSMul.right_cancel g 1 (x.ofFiberPoint, b) hp

variable [TopologicalSpace F₀] [TopologicalSpace B]

instance instTopologicalSpace : TopologicalSpace (FiberPoint G hproj b) :=
  TopologicalSpace.induced ofFiberPoint ‹_›

/-- Homeomorphism between the fiber copy `FiberPoint G hproj b` and `F₀`. -/
@[expose] def homeomorph : FiberPoint G hproj b ≃ₜ F₀ where
  toFun := ofFiberPoint
  invFun := toFiberPoint
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

omit [TopologicalSpace B] in
@[simp, grind =] theorem coe_homeomorph : ⇑(homeomorph G hproj b) = ofFiberPoint := rfl

omit [TopologicalSpace B] in
@[simp, grind =] theorem coe_homeomorph_symm : ⇑(homeomorph G hproj b).symm = toFiberPoint := rfl

instance instT2Space [T2Space F₀] : T2Space (FiberPoint G hproj b) :=
  (homeomorph G hproj b).isEmbedding.t2Space

instance instCompactSpace [CompactSpace F₀] : CompactSpace (FiberPoint G hproj b) :=
  (homeomorph G hproj b).symm.compactSpace

instance instContinuousConstSMul [ContinuousConstSMul G (F₀ × B)] :
    ContinuousConstSMul G (FiberPoint G hproj b) where
  continuous_const_smul g := by
    rw [(homeomorph G hproj b).isEmbedding.continuous_iff]
    exact continuous_fst.comp
      ((continuous_const_smul (Γ := G) (T := F₀ × B) g).comp
        ((homeomorph G hproj b).continuous.prodMk continuous_const))

end Topology

section Manifold

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {F₀ : Type*} [TopologicalSpace F₀] [ChartedSpace H₀ F₀]
  {B : Type*} [TopologicalSpace B]
  (G : Type*) [Group G] [MulAction G (F₀ × B)]
  (hproj : ∀ (g : G) (p : F₀ × B), (g • p).2 = p.2) (b : B)

instance instChartedSpace : ChartedSpace H₀ (FiberPoint G hproj b) :=
  (homeomorph G hproj b).pullbackChartedSpace

instance instIsManifold [IsManifold I₀ ∞ F₀] : IsManifold I₀ ∞ (FiberPoint G hproj b) :=
  (homeomorph G hproj b).pullback_isManifold I₀ ∞

/-- Canonical `C^∞` diffeomorphism `FiberPoint G hproj b ≃ₘ^∞ F₀`. -/
def diffeomorph : FiberPoint G hproj b ≃ₘ^∞⟮I₀, I₀⟯ F₀ :=
  (homeomorph G hproj b).pullbackDiffeomorph I₀ ∞

omit [TopologicalSpace B] in
@[simp, grind =]
theorem coe_diffeomorph :
    ⇑(diffeomorph G hproj b (I₀ := I₀)) = ofFiberPoint :=
  (homeomorph G hproj b).coe_pullbackDiffeomorph I₀ ∞

omit [TopologicalSpace B] in
@[simp, grind =]
theorem coe_diffeomorph_symm :
    ⇑(diffeomorph G hproj b (I₀ := I₀)).symm = toFiberPoint :=
  (homeomorph G hproj b).coe_pullbackDiffeomorph_symm I₀ ∞

private lemma contMDiffConstSMul_fiberPoint
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    [ChartedSpace H₁ B]
    [ContMDiffConstSMul (I₀.prod I₁) ∞ G (F₀ × B)] :
    ContMDiffConstSMul I₀ ∞ G (FiberPoint G hproj b) where
  contMDiff_const_smul g := by
    refine ((diffeomorph G hproj b (I₀ := I₀)).symm.contMDiff.comp <|
      contMDiff_fst.comp <|
      (contMDiff_const_smul (I := I₀.prod I₁) (n := ∞) (Γ := G) (M := F₀ × B) g).comp <|
        (diffeomorph G hproj b (I₀ := I₀)).contMDiff.prodMk
          (contMDiff_const (c := b))).congr fun x ↦ ?_
    simp only [Function.comp_apply, coe_diffeomorph, coe_diffeomorph_symm]
    rfl

end Manifold

end FiberPoint

/-- The quotient `F₀ / G_b` of a fiber of `(F₀ × B) / G → B` over `b : B`. -/
@[expose] def FiberQuotient (G : Type*) {F₀ B : Type*} [Group G] [MulAction G (F₀ × B)]
    (hproj : ∀ (g : G) (p : F₀ × B), (g • p).2 = p.2) (b : B) : Type _ :=
  _root_.MulAction.orbitRel.Quotient G (FiberPoint G hproj b)

namespace FiberQuotient

section Instances

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {F₀ : Type*} [TopologicalSpace F₀] [ChartedSpace H₀ F₀]
  {B : Type*} [TopologicalSpace B]
  (G : Type*) [Group G] [MulAction G (F₀ × B)]
  (hproj : ∀ (g : G) (p : F₀ × B), (g • p).2 = p.2) (b : B)

instance instTopologicalSpace : TopologicalSpace (FiberQuotient G hproj b) :=
  inferInstanceAs (TopologicalSpace (_root_.MulAction.orbitRel.Quotient G (FiberPoint G hproj b)))

instance instT2Space [T2Space F₀] [CompactSpace F₀] [Finite G] [ContinuousConstSMul G (F₀ × B)] :
    T2Space (FiberQuotient G hproj b) :=
  inferInstanceAs (T2Space (_root_.MulAction.orbitRel.Quotient G (FiberPoint G hproj b)))

instance instCompactSpace [CompactSpace F₀] : CompactSpace (FiberQuotient G hproj b) :=
  inferInstanceAs (CompactSpace (_root_.MulAction.orbitRel.Quotient G (FiberPoint G hproj b)))

instance instChartedSpace [T2Space F₀] [CompactSpace F₀] [Finite G]
    [IsCancelSMul G (F₀ × B)] [ContinuousConstSMul G (F₀ × B)] :
    ChartedSpace H₀ (FiberQuotient G hproj b) :=
  inferInstanceAs
    (ChartedSpace H₀ (_root_.MulAction.orbitRel.Quotient G (FiberPoint G hproj b)))

/-- The fiber quotient `FiberQuotient G hproj b` is a `C^∞` manifold modelled on `I₀`. -/
theorem isManifold {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [ChartedSpace H₁ B]
    [T2Space F₀] [CompactSpace F₀] [Finite G] [IsCancelSMul G (F₀ × B)]
    [ContinuousConstSMul G (F₀ × B)] [IsManifold I₀ ∞ F₀]
    [ContMDiffConstSMul (I₀.prod I₁) ∞ G (F₀ × B)] :
    IsManifold I₀ ∞ (FiberQuotient G hproj b) :=
  let _ := FiberPoint.contMDiffConstSMul_fiberPoint (I₀ := I₀) (G := G) (hproj := hproj) (b := b) I₁
  inferInstanceAs (IsManifold I₀ ∞ (_root_.MulAction.orbitRel.Quotient G (FiberPoint G hproj b)))

/-- The quotient projection `F₀ → FiberQuotient G hproj b`. -/
@[expose] def mk : F₀ → FiberQuotient G hproj b :=
  Quotient.mk (_root_.MulAction.orbitRel G (FiberPoint G hproj b)) ∘ FiberPoint.toFiberPoint

omit [TopologicalSpace F₀] [TopologicalSpace B] in
/-- Definitional unfolding of `FiberQuotient.mk`. -/
theorem mk_def (x : F₀) :
    mk G hproj b x =
      Quotient.mk (_root_.MulAction.orbitRel G (FiberPoint G hproj b))
        (FiberPoint.toFiberPoint x) := rfl

omit [TopologicalSpace B] in
theorem mk_surjective : Function.Surjective (mk G hproj b) :=
  Quotient.mk_surjective.comp (FiberPoint.homeomorph G hproj b).symm.surjective

theorem isLocalDiffeomorph_mk {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [ChartedSpace H₁ B]
    [T2Space F₀] [CompactSpace F₀] [Finite G] [IsCancelSMul G (F₀ × B)]
    [ContinuousConstSMul G (F₀ × B)] [IsManifold I₀ ∞ F₀]
    [ContMDiffConstSMul (I₀.prod I₁) ∞ G (F₀ × B)] :
    IsLocalDiffeomorph I₀ I₀ ∞ (mk G hproj b) := fun x ↦ by
  let _ := FiberPoint.contMDiffConstSMul_fiberPoint (I₀ := I₀) (G := G) (hproj := hproj) (b := b) I₁
  have hq : IsLocalDiffeomorph I₀ I₀ ∞
      (Quotient.mk (_root_.MulAction.orbitRel G (FiberPoint G hproj b))) :=
    TauCeti.isLocalDiffeomorph_quotientMk
  have hcomp : mk G hproj b =
      Quotient.mk (_root_.MulAction.orbitRel G (FiberPoint G hproj b)) ∘
        ⇑(FiberPoint.diffeomorph G hproj b (I₀ := I₀)).symm := by
    ext y
    simp only [mk_def, Function.comp_apply, FiberPoint.coe_diffeomorph_symm]
    rfl
  rw [hcomp]
  exact IsLocalDiffeomorphAt.comp (K := I₀) (P := FiberQuotient G hproj b)
    ((FiberPoint.diffeomorph G hproj b (I₀ := I₀)).symm.isLocalDiffeomorph x) (hq _)

/-- Identification between `_root_.MulAction.orbitRel.Quotient G F₀` for any smooth free action
agreeing with the `b`-fiber action and `FiberQuotient G hproj b`. -/
def diffeomorphOfEq {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [ChartedSpace H₁ B]
    [T2Space F₀] [CompactSpace F₀] [Finite G] [IsCancelSMul G (F₀ × B)]
    [ContinuousConstSMul G (F₀ × B)] [IsManifold I₀ ∞ F₀]
    [ContMDiffConstSMul (I₀.prod I₁) ∞ G (F₀ × B)]
    [_root_.MulAction G F₀] [ContinuousConstSMul G F₀] [IsCancelSMul G F₀]
    [ContMDiffConstSMul I₀ ∞ G F₀]
    (hmatch : ∀ (g : G) (x : F₀), (g • (x, b) : F₀ × B).1 = g • x) :
    _root_.MulAction.orbitRel.Quotient G F₀ ≃ₘ^∞⟮I₀, I₀⟯ FiberQuotient G hproj b := by
  let _ := FiberPoint.contMDiffConstSMul_fiberPoint (I₀ := I₀) (G := G) (hproj := hproj) (b := b) I₁
  let _ := isManifold (I₀ := I₀) G hproj b I₁
  have hfwd_inv : ∀ (g : G) (x : F₀), mk G hproj b (g • x) = mk G hproj b x := fun g x ↦
    Quotient.sound ⟨g, FiberPoint.ext (by simp [hmatch g x])⟩
  let inv₀ : F₀ → _root_.MulAction.orbitRel.Quotient G F₀ :=
    Quotient.mk (_root_.MulAction.orbitRel G F₀)
  have hinv_inv : ∀ (g : G) (x : FiberPoint G hproj b),
      (inv₀ ∘ FiberPoint.ofFiberPoint) (g • x) = (inv₀ ∘ FiberPoint.ofFiberPoint) x := fun g x ↦
    Quotient.sound ⟨g, by
      change g • x.ofFiberPoint = (g • x).ofFiberPoint
      simp [hmatch g x.ofFiberPoint]⟩
  let fwd := TauCeti.MulAction.orbitRelQuotientLift (mk G hproj b) hfwd_inv
  let inv : FiberQuotient G hproj b → _root_.MulAction.orbitRel.Quotient G F₀ :=
    TauCeti.MulAction.orbitRelQuotientLift (inv₀ ∘ FiberPoint.ofFiberPoint) hinv_inv
  have hfwd_cd : ContMDiff I₀ I₀ ∞ fwd :=
    (TauCeti.contMDiff_orbitRelQuotientLift_iff (I := I₀) (I' := I₀) (n := ∞) (m := ∞)
      (G := G) le_rfl).mpr (isLocalDiffeomorph_mk G hproj b I₁).contMDiff
  have hof : ContMDiff I₀ I₀ ∞ (FiberPoint.ofFiberPoint (G := G) (hproj := hproj) (b := b)) := by
    rw [← FiberPoint.coe_diffeomorph (I₀ := I₀) (G := G) (hproj := hproj) (b := b)]
    exact (FiberPoint.diffeomorph G hproj b (I₀ := I₀)).contMDiff
  have hinv_cd : ContMDiff I₀ I₀ ∞ inv :=
    (TauCeti.contMDiff_orbitRelQuotientLift_iff (I := I₀) (I' := I₀) (n := ∞) (m := ∞)
      (G := G) le_rfl).mpr
      ((TauCeti.isLocalDiffeomorph_quotientMk (I := I₀) (n := ∞) (G := G)).contMDiff.comp hof)
  exact ⟨⟨fwd, inv,
    fun q ↦ Quotient.inductionOn q fun x ↦ by
      dsimp only [fwd, inv]
      rw [TauCeti.MulAction.orbitRelQuotientLift_mk, mk_def]
      exact TauCeti.MulAction.orbitRelQuotientLift_mk _,
    fun q ↦ Quotient.inductionOn q fun x ↦ by
      dsimp only [fwd, inv]
      rw [TauCeti.MulAction.orbitRelQuotientLift_mk]
      change TauCeti.MulAction.orbitRelQuotientLift (mk G hproj b) hfwd_inv
        (Quotient.mk (_root_.MulAction.orbitRel G F₀) x.ofFiberPoint) = _
      rw [TauCeti.MulAction.orbitRelQuotientLift_mk, mk_def]⟩,
    hfwd_cd, hinv_cd⟩

@[simp, grind =]
theorem diffeomorphOfEq_mk {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [ChartedSpace H₁ B]
    [T2Space F₀] [CompactSpace F₀] [Finite G] [IsCancelSMul G (F₀ × B)]
    [ContinuousConstSMul G (F₀ × B)] [IsManifold I₀ ∞ F₀]
    [ContMDiffConstSMul (I₀.prod I₁) ∞ G (F₀ × B)]
    [_root_.MulAction G F₀] [ContinuousConstSMul G F₀] [IsCancelSMul G F₀]
    [ContMDiffConstSMul I₀ ∞ G F₀]
    (hmatch : ∀ (g : G) (x : F₀), (g • (x, b) : F₀ × B).1 = g • x) (x : F₀) :
    diffeomorphOfEq (I₀ := I₀) G hproj b I₁ hmatch
      (Quotient.mk (_root_.MulAction.orbitRel G F₀) x) = mk G hproj b x := by
  dsimp [diffeomorphOfEq]
  exact TauCeti.MulAction.orbitRelQuotientLift_mk (G := G) (f := mk G hproj b) x

end Instances

end FiberQuotient

section Transport

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  {F₀ : Type*} [TopologicalSpace F₀] [ChartedSpace H₀ F₀] [T2Space F₀] [IsManifold I₀ ∞ F₀]
  [CompactSpace F₀]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace H₁ B] [T2Space B] [LocallyCompactSpace B]
  [IsManifold I₁ ∞ B]
  {G : Type*} [Group G] [Finite G] [MulAction G (F₀ × B)] [IsCancelSMul G (F₀ × B)]
  [ContinuousConstSMul G (F₀ × B)] [ContMDiffConstSMul (I₀.prod I₁) ∞ G (F₀ × B)]

omit [FiniteDimensional ℝ E₀] [I₀.Boundaryless] [FiniteDimensional ℝ E₁]
  [I₁.Boundaryless] in
/-- The descended bundle projection `(F₀ × B) / G → B` is a `C^∞` submersion. -/
theorem isSubmersion_orbitRelQuotientLift_snd
    (hproj : ∀ (g : G) (p : F₀ × B), (g • p).2 = p.2) :
    Manifold.IsSubmersion (I₀.prod I₁) I₁ ∞
      (TauCeti.MulAction.orbitRelQuotientLift Prod.snd hproj) := by
  have hsnd_comp : Manifold.IsSubmersionOfComplement E₀ (I₀.prod I₁) I₁ ∞ (@Prod.snd F₀ B) := by
    refine Manifold.isSubmersionOfComplement_iff.mpr fun p ↦ ?_
    refine .mk_of_continuousAt continuous_snd.continuousAt
      (ContinuousLinearEquiv.prodComm ℝ E₀ E₁) (chartAt (ModelProd H₀ H₁) p) (chartAt H₁ p.2)
      (mem_chart_source _ p) (mem_chart_source _ p.2) (IsManifold.chart_mem_maximalAtlas p)
      (IsManifold.chart_mem_maximalAtlas p.2) ?_
    intro y hy
    rw [← extChartAt, ← extChartAt] at *
    rw [extChartAt_prod] at hy ⊢
    exact (extChartAt I₁ p.2).right_inv hy.2
  refine (Manifold.isSubmersionOfComplement_iff (F := E₀).mpr (fun q ↦ ?_)).isSubmersion
  induction q using Quotient.inductionOn with | h p =>
  refine ((TauCeti.isLocalDiffeomorph_quotientMk (I := I₀.prod I₁) (n := ∞)
    (G := G) p).isSubmersionAtOfComplement_comp_iff).mp ?_
  simpa only [TauCeti.MulAction.orbitRelQuotientLift_comp_mk] using hsnd_comp.isSubmersionAt p

omit [FiniteDimensional ℝ E₀] [I₀.Boundaryless] [T2Space F₀] [IsManifold I₀ ∞ F₀]
  [FiniteDimensional ℝ E₁] [I₁.Boundaryless] [T2Space B] [LocallyCompactSpace B]
  [IsManifold I₁ ∞ B] [Finite G] [IsCancelSMul G (F₀ × B)] [ContinuousConstSMul G (F₀ × B)]
  [ContMDiffConstSMul (I₀.prod I₁) ∞ G (F₀ × B)] in
/-- The descended bundle projection `(F₀ × B) / G → B` is a proper map when `F₀` is compact. -/
theorem isProperMap_orbitRelQuotientLift_snd
    (hproj : ∀ (g : G) (p : F₀ × B), (g • p).2 = p.2) :
    IsProperMap (TauCeti.MulAction.orbitRelQuotientLift Prod.snd hproj) := by
  have hq : Continuous (Quotient.mk (_root_.MulAction.orbitRel G (F₀ × B))) :=
    continuous_quotient_mk'
  refine isProperMap_of_comp_of_surj hq (continuous_orbitRelQuotientLift_iff.mpr continuous_snd)
    ?_ Quotient.mk_surjective
  rw [TauCeti.MulAction.orbitRelQuotientLift_comp_mk]
  exact isProperMap_snd_of_compactSpace

/-- Each quotient fiber `FiberQuotient G hproj b` is `C^∞` diffeomorphic to the corresponding
regular fiber of `(F₀ × B) / G → B`. -/
def fiberQuotientDiffeomorphRegularFiber
    (hproj : ∀ (g : G) (p : F₀ × B), (g • p).2 = p.2) (b : B) :
    let _ := regularFiberChartedSpace (by simp)
      (isSubmersion_orbitRelQuotientLift_snd (I₀ := I₀) (I₁ := I₁) hproj).contMDiff
      (BoundarylessManifold.isInteriorPoint (I := I₁) (M := B) (x := b))
      (isRegularValue_of_isSubmersion
        (isSubmersion_orbitRelQuotientLift_snd (I₀ := I₀) (I₁ := I₁) hproj) b)
    FiberQuotient G hproj b ≃ₘ^∞⟮I₀,
      𝓘(ℝ, Fin (Module.finrank ℝ (E₀ × E₁) - Module.finrank ℝ E₁) → ℝ)⟯
      {q : _root_.MulAction.orbitRel.Quotient G (F₀ × B) //
        TauCeti.MulAction.orbitRelQuotientLift Prod.snd hproj q = b} := by
  let proj := TauCeti.MulAction.orbitRelQuotientLift Prod.snd hproj
  have hproj_sub := isSubmersion_orbitRelQuotientLift_snd (I₀ := I₀) (I₁ := I₁) hproj
  let _ := regularFiberChartedSpace (by simp) hproj_sub.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := I₁) (M := B) (x := b))
    (isRegularValue_of_isSubmersion hproj_sub b)
  have _ := isManifold_regularFiber (by simp) hproj_sub.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := I₁) (M := B) (x := b))
    (isRegularValue_of_isSubmersion hproj_sub b)
  have _ := FiberQuotient.isManifold (I₀ := I₀) G hproj b I₁
  let q_tot : F₀ × B → _root_.MulAction.orbitRel.Quotient G (F₀ × B) :=
    Quotient.mk (_root_.MulAction.orbitRel G (F₀ × B))
  let ι₀ : FiberPoint G hproj b →
      {q : _root_.MulAction.orbitRel.Quotient G (F₀ × B) // proj q = b} :=
    fun x ↦ ⟨q_tot (x.ofFiberPoint, b),
      TauCeti.MulAction.orbitRelQuotientLift_mk (G := G) (f := Prod.snd) (x.ofFiberPoint, b)⟩
  have hι₀_inv (g : G) (x : FiberPoint G hproj b) : ι₀ (g • x) = ι₀ x := by
    apply Subtype.ext
    change q_tot ((g • x).ofFiberPoint, b) = q_tot (x.ofFiberPoint, b)
    have hsm : g • (x.ofFiberPoint, b) = ((g • x).ofFiberPoint, b) :=
      Prod.ext rfl (hproj g (x.ofFiberPoint, b))
    exact Quotient.sound (s := _root_.MulAction.orbitRel G (F₀ × B)) ⟨g, hsm⟩
  let ι : FiberQuotient G hproj b →
      {q : _root_.MulAction.orbitRel.Quotient G (F₀ × B) // proj q = b} :=
    Quotient.lift ι₀ fun x y hxy ↦ by
      obtain ⟨g, rfl⟩ := _root_.MulAction.orbitRel_apply.1 hxy
      exact hι₀_inv g y
  have hι_cont : Continuous ι := by
    change Continuous (Quotient.lift ι₀ _)
    refine Continuous.quotient_lift (Continuous.subtype_mk ?_ _) _
    exact continuous_quotient_mk'.comp
      ((FiberPoint.homeomorph G hproj b).continuous.prodMk continuous_const)
  have hι_inj : Function.Injective ι := by
    intro a₁ a₂ ha
    induction a₁ using Quotient.inductionOn with | h x₁ =>
    induction a₂ using Quotient.inductionOn with | h x₂ =>
    have hq : q_tot (x₁.ofFiberPoint, b) = q_tot (x₂.ofFiberPoint, b) := congrArg Subtype.val ha
    obtain ⟨g, hg⟩ := _root_.MulAction.orbitRel_apply.1 (Quotient.exact hq)
    exact Quotient.sound ⟨g, FiberPoint.ext (congrArg Prod.fst hg)⟩
  have hι_surj : Function.Surjective ι := by
    rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with | h p =>
    rcases p with ⟨x, b'⟩
    have hbb' : b' = b := by
      simpa [proj, TauCeti.MulAction.orbitRelQuotientLift_mk] using hq
    refine ⟨FiberQuotient.mk G hproj b x, Subtype.ext ?_⟩
    change q_tot (x, b) = q_tot (x, b')
    rw [hbb']
  let eEquiv := Equiv.ofBijective ι ⟨hι_inj, hι_surj⟩
  have he_inv_cont : Continuous eEquiv.symm := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hC' : IsClosed (eEquiv '' C) := (hC.isCompact.image hι_cont).isClosed
    rwa [Equiv.image_eq_preimage_symm] at hC'
  let e : FiberQuotient G hproj b ≃ₜ
      {q : _root_.MulAction.orbitRel.Quotient G (F₀ × B) // proj q = b} :=
    { toEquiv := eEquiv, continuous_toFun := hι_cont, continuous_invFun := he_inv_cont }
  let j₁ : FiberQuotient G hproj b → _root_.MulAction.orbitRel.Quotient G (F₀ × B) :=
    Subtype.val ∘ e
  let j₂ : {q : _root_.MulAction.orbitRel.Quotient G (F₀ × B) // proj q = b} →
      _root_.MulAction.orbitRel.Quotient G (F₀ × B) := Subtype.val
  have hj₂ : Manifold.IsImmersion _ (I₀.prod I₁) ∞ j₂ :=
    (isSmoothEmbedding_coe_regularFiber (by simp) hproj_sub.contMDiff
      (BoundarylessManifold.isInteriorPoint (I := I₁) (M := B) (x := b))
      (isRegularValue_of_isSubmersion hproj_sub b)).isImmersion
  have hslice_cd : ContMDiff I₀ (I₀.prod I₁) ∞ (fun x : F₀ ↦ (x, b)) :=
    contMDiff_id.prodMk contMDiff_const
  have hslice_imm : Manifold.IsImmersion I₀ (I₀.prod I₁) ∞ (fun x : F₀ ↦ (x, b)) := by
    refine hslice_cd.isImmersion_of_injective_mfderiv (by simp) fun x v₁ v₂ hv ↦ ?_
    have hd := mfderiv_prodMk (I := I₀) (I' := I₀) (I'' := I₁)
      (f := fun x : F₀ ↦ x) (g := fun _ : F₀ ↦ b) (x := x)
      (mdifferentiableAt_id (I := I₀) (x := x))
      (mdifferentiableAt_const (I := I₀) (I' := I₁) (c := b) (x := x))
    rw [hd] at hv
    have hv1 := congrArg Prod.fst hv
    change (mfderiv I₀ I₀ id x) v₁ = (mfderiv I₀ I₀ id x) v₂ at hv1
    simpa [mfderiv_id] using hv1
  have hj₁ : Manifold.IsImmersion I₀ (I₀.prod I₁) ∞ j₁ := by
    rw [TauCeti.isImmersion_iff_forall_isImmersionAt]
    intro a
    obtain ⟨x, rfl⟩ := FiberQuotient.mk_surjective G hproj b a
    refine (TauCeti.isImmersionAt_comp_isLocalDiffeomorphAt_iff (J := I₀.prod I₁) (f := j₁)
      (FiberQuotient.isLocalDiffeomorph_mk G hproj b I₁ x)).mp ?_
    have hcomp_j₁ : j₁ ∘ FiberQuotient.mk G hproj b = q_tot ∘ (fun x : F₀ ↦ (x, b)) := rfl
    rw [hcomp_j₁]
    exact TauCeti.isImmersionAt_isLocalDiffeomorphAt_comp
      (TauCeti.isLocalDiffeomorph_quotientMk (x, b)) (hslice_imm.isImmersionAt x)
  exact e.diffeomorphOfImmersions hj₁ hj₂ rfl

end Transport

/-- **Finite-group quotient bundle fiber transport**: if a finite group `G` acts smoothly and
freely on `F₀ × B` preserving `B`, with `F₀` compact and `B` connected, then any two fiber
quotients `FiberQuotient G hproj b₀` and `FiberQuotient G hproj b₁` are `C^∞` diffeomorphic. -/
theorem nonempty_diffeomorph_fiberQuotient_of_connectedSpace
    {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
    {F₀ : Type*} [TopologicalSpace F₀] [ChartedSpace H₀ F₀] [T2Space F₀] [IsManifold I₀ ∞ F₀]
    [CompactSpace F₀]
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [I₁.Boundaryless]
    {B : Type*} [TopologicalSpace B] [ChartedSpace H₁ B] [T2Space B] [LocallyCompactSpace B]
    [IsManifold I₁ ∞ B] [ConnectedSpace B]
    {G : Type*} [Group G] [Finite G] [MulAction G (F₀ × B)] [IsCancelSMul G (F₀ × B)]
    [ContinuousConstSMul G (F₀ × B)] [ContMDiffConstSMul (I₀.prod I₁) ∞ G (F₀ × B)]
    (hproj : ∀ (g : G) (p : F₀ × B), (g • p).2 = p.2) (b₀ b₁ : B) :
    Nonempty (FiberQuotient G hproj b₀ ≃ₘ^∞⟮I₀, I₀⟯ FiberQuotient G hproj b₁) := by
  have hproj_sub := isSubmersion_orbitRelQuotientLift_snd (I₀ := I₀) (I₁ := I₁) hproj
  have hproj_prop := isProperMap_orbitRelQuotientLift_snd (F₀ := F₀) (B := B) hproj
  let _ := regularFiberChartedSpace (by simp) hproj_sub.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := I₁) (M := B) (x := b₀))
    (isRegularValue_of_isSubmersion hproj_sub b₀)
  let _ := regularFiberChartedSpace (by simp) hproj_sub.contMDiff
    (BoundarylessManifold.isInteriorPoint (I := I₁) (M := B) (x := b₁))
    (isRegularValue_of_isSubmersion hproj_sub b₁)
  obtain ⟨emid⟩ := nonempty_diffeomorph_regularFiber hproj_sub hproj_prop b₀ b₁
  let e₀ := fiberQuotientDiffeomorphRegularFiber (I₀ := I₀) (I₁ := I₁) hproj b₀
  let e₁ := fiberQuotientDiffeomorphRegularFiber (I₀ := I₀) (I₁ := I₁) hproj b₁
  exact ⟨(e₀.trans emid).trans e₁.symm⟩

end QuotientBundles

section Witnesses

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Free antipodal `ℤ/2`-action on `S¹ × ℝ` preserving the `ℝ` coordinate. -/
@[expose, instance_reducible] def circleRealAction :
    _root_.MulAction (Multiplicative (ZMod 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) where
  smul g p := if g.toAdd = 0 then p else (-p.1, p.2)
  one_smul p := by
    change (if (1 : Multiplicative (ZMod 2)).toAdd = 0 then p else (-p.1, p.2)) = p
    simp
  mul_smul g₁ g₂ p := by
    change (if (g₁ * g₂).toAdd = 0 then p else (-p.1, p.2)) =
      (if g₁.toAdd = 0 then (if g₂.toAdd = 0 then p else (-p.1, p.2))
      else (-(if g₂.toAdd = 0 then p else (-p.1, p.2)).1,
        (if g₂.toAdd = 0 then p else (-p.1, p.2)).2))
    have hfin : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hfin g₁.toAdd with h1 | h1 <;> rcases hfin g₂.toAdd with h2 | h2 <;>
      simp [h1, h2, show (0 : ZMod 2) + 1 = 1 from rfl, show (1 : ZMod 2) + 1 = 0 from by decide]

/-- Base-coordinate invariance of the antipodal `ℤ/2`-action on `S¹ × ℝ`. -/
theorem circleRealFiberProj :
    let _ := circleRealAction
    ∀ (g : Multiplicative (ZMod 2)) (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ),
      (g • p).2 = p.2 := fun g p ↦ by
  change (if g.toAdd = 0 then p else (-p.1, p.2)).2 = p.2
  split_ifs <;> rfl

/-- Free-action witness for `circleRealAction`. -/
theorem isCancelSMul_circleReal :
    let _ := circleRealAction
    IsCancelSMul (Multiplicative (ZMod 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) := by
  let _ := circleRealAction
  refine isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g p hp ↦ ?_
  by_cases hg : g.toAdd = 0
  · exact Multiplicative.toAdd.injective hg
  · exfalso
    have hp1 : (-p.1 : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = p.1 := by
      have hp' : (g • p).1 = p.1 := congrArg Prod.fst hp
      change (if g.toAdd = 0 then p else (-p.1, p.2)).1 = p.1 at hp'
      simpa [hg] using hp'
    have h2 : (2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      rw [two_smul]
      nth_rw 2 [← congrArg Subtype.val hp1]
      simp
    have hv := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hn := mem_sphere_zero_iff_norm.mp p.1.2
    rw [hv, norm_zero] at hn; norm_num at hn

/-- Continuity witness for `circleRealAction`. -/
theorem continuousConstSMul_circleReal :
    let _ := circleRealAction
    ContinuousConstSMul (Multiplicative (ZMod 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) := by
  let _ := circleRealAction
  refine ⟨fun g ↦ ?_⟩
  change Continuous fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
    if g.toAdd = 0 then p else (-p.1, p.2)
  split_ifs
  · exact continuous_id
  · exact (continuous_neg.comp continuous_fst).prodMk continuous_snd

private lemma contMDiffConstSMul_circleReal :
    let _ := circleRealAction
    ContMDiffConstSMul ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ (Multiplicative (ZMod 2))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) := by
  let _ := circleRealAction; refine ⟨fun g ↦ ?_⟩
  change ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
    (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
      if g.toAdd = 0 then p else (-p.1, p.2))
  split_ifs
  · exact contMDiff_id
  · have hneg : ContMDiff (𝓡 1) (𝓡 1) ∞ (Neg.neg :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      rw [show (Neg.neg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → _) =
          LinearIsometryEquiv.unitSphereEquiv (.neg ℝ (E := EuclideanSpace ℝ (Fin 2))) from
        funext fun y ↦ Subtype.ext (by simp)]
      exact (LinearIsometryEquiv.contMDiff_unitSphereEquiv _).of_le le_top
    exact (hneg.comp contMDiff_fst).prodMk contMDiff_snd

/-- Positive bundle transport witness: the antipodal `ℤ/2`-quotient fibers of `(S¹ × ℝ) / (ℤ/2)`
over `0` and `1` are `C^∞` diffeomorphic. -/
theorem nonempty_diffeomorph_fiberQuotient_trivial_circle_real :
    let _ := circleRealAction
    let _ := isCancelSMul_circleReal
    let _ := continuousConstSMul_circleReal
    Nonempty (FiberQuotient (Multiplicative (ZMod 2)) circleRealFiberProj (0 : ℝ) ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      FiberQuotient (Multiplicative (ZMod 2)) circleRealFiberProj (1 : ℝ)) := by
  intro _ _ _; let _ := circleRealAction; have _ := isCancelSMul_circleReal
  have _ := continuousConstSMul_circleReal; have _ := contMDiffConstSMul_circleReal
  exact nonempty_diffeomorph_fiberQuotient_of_connectedSpace 𝓘(ℝ, ℝ) circleRealFiberProj 0 1

/-- **Sharpness of properness in Ehresmann's theorem**: the first coordinate projection on the
open punctured plane `ℝ² \ {(1, 0)} → ℝ` is a `C^∞` surjective submersion over the connected
base `ℝ`, yet its fibers over `0` and `1` are not homeomorphic (and hence it is not proper). -/
theorem not_nonempty_homeomorph_puncturedPlane_proj_fiber :
    let U : TopologicalSpace.Opens (ℝ × ℝ) := ⟨{(1, 0)}ᶜ, isClosed_singleton.isOpen_compl⟩
    let f : U → ℝ := fun p ↦ p.1.1
    Manifold.IsSubmersion (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f ∧
    Function.Surjective f ∧
    ¬ Nonempty ({p : U // f p = 0} ≃ₜ {p : U // f p = 1}) ∧
    ¬ IsProperMap f := by
  intro U f
  have hsub : Manifold.IsSubmersion (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f :=
    (Manifold.isSubmersionOfComplement_iff (F := ℝ).mpr fun p ↦
      (TauCeti.isLocalDiffeomorph_subtype_val p).isSubmersionAtOfComplement_comp
        ((Manifold.isSubmersionOfComplement_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ))
          (M := ℝ) (N := ℝ) (n := ∞)).isSubmersionAt p.1)).isSubmersion
  have hsurj : Function.Surjective f := fun x ↦ ⟨⟨(x, 1), by simp [U]⟩, rfl⟩
  have hnot_homeo : ¬ Nonempty ({p : U // f p = 0} ≃ₜ {p : U // f p = 1}) := by
    rintro ⟨e⟩
    have h0_conn : ConnectedSpace {p : U // f p = 0} := by
      let g : ℝ → {p : U // f p = 0} := fun t ↦ ⟨⟨(0, t), by simp [U]⟩, rfl⟩
      have hg_surj : Function.Surjective g := fun ⟨⟨⟨_, y⟩, _⟩, hx⟩ ↦
        ⟨y, Subtype.ext (Subtype.ext (Prod.ext hx.symm rfl))⟩
      have hpc : IsPathConnected (univ : Set {p : U // f p = 0}) := by
        rw [← hg_surj.range_eq, ← Set.image_univ]
        exact isPathConnected_univ.image' (by fun_prop : Continuous g).continuousOn
      let _ : PathConnectedSpace {p : U // f p = 0} := pathConnectedSpace_iff_univ.mpr hpc
      exact PathConnectedSpace.connectedSpace
    have h1_conn : ConnectedSpace {p : U // f p = 1} := e.surjective.connectedSpace e.continuous
    let Sneg : Set {p : U // f p = 1} := {p | p.1.1.2 < 0}
    let Spos : Set {p : U // f p = 1} := {p | 0 < p.1.1.2}
    have hcont2 : Continuous (fun p : {p : U // f p = 1} ↦ p.1.1.2) := by fun_prop
    have hdisj : Disjoint Sneg Spos := Set.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Sneg, Spos, mem_ofPred_eq] at h1 h2; linarith
    have hSneg_clopen : IsClopen Sneg := ⟨by
      rw [← isOpen_compl_iff, show Snegᶜ = Spos from by
        ext p; simp only [mem_compl_iff, Sneg, Spos, mem_ofPred_eq, not_lt]
        exact ⟨fun h ↦ lt_of_le_of_ne h (fun hy ↦ p.1.2 (Prod.ext p.2 hy.symm)), le_of_lt⟩]
      exact isOpen_lt continuous_const hcont2, isOpen_lt hcont2 continuous_const⟩
    have hSneg_univ := hSneg_clopen.eq_univ ⟨⟨⟨(1, -1), by simp [U]⟩, rfl⟩, by norm_num [Sneg]⟩
    exact Set.disjoint_left.mp hdisj
      (hSneg_univ ▸ mem_univ (⟨⟨(1, 1), by simp [U]⟩, rfl⟩ : {p : U // f p = 1}))
      (by norm_num [Spos])
  have hnot_prop : ¬ IsProperMap f := fun hprop ↦ by
    let _ := regularFiberChartedSpace (by simp) hsub.contMDiff (BoundarylessManifold.isInteriorPoint
      (I := 𝓘(ℝ, ℝ)) (M := ℝ) (x := (0 : ℝ))) (isRegularValue_of_isSubmersion hsub 0)
    let _ := regularFiberChartedSpace (by simp) hsub.contMDiff (BoundarylessManifold.isInteriorPoint
      (I := 𝓘(ℝ, ℝ)) (M := ℝ) (x := (1 : ℝ))) (isRegularValue_of_isSubmersion hsub 1)
    exact (nonempty_diffeomorph_regularFiber hsub hprop (0 : ℝ) (1 : ℝ)).elim
      fun e ↦ hnot_homeo ⟨e.toHomeomorph⟩
  exact ⟨hsub, hsurj, hnot_homeo, hnot_prop⟩

end Witnesses

end Manifold
