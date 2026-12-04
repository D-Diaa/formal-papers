/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CharacteristicForm
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.Topology.Covering.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

import PaperLib.Geometry.IndexTheory.ChernGaussBonnet
import PaperLib.Geometry.IndexTheory.GoodCover
import PaperLib.Geometry.IndexTheory.ModelReduction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Small.Defs
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Orientation.Cover.Smooth
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Unoriented Generalized Chern–Gauss–Bonnet Theorem

Proves that the de Rham Euler characteristic agrees with the topological/cellular Euler
characteristic on every closed smooth manifold, establishes the oriented Chern–Gauss–Bonnet
theorem on arbitrary finite-dimensional closed models purely in Lean with standard axioms, and
proves the unoriented generalized Chern–Gauss–Bonnet theorem on arbitrary (possibly non-orientable
or disconnected) closed smooth Riemannian manifolds via the orientation double cover.

## Main declarations

- `PaperLib.Riemannian.finiteCWType_of_closedManifold`: every closed boundaryless smooth manifold
  over a finite-dimensional model has finite CW type.
- `PaperLib.Riemannian.deRhamEulerChar_eq_eulerChar`: equality of `deRhamEulerChar` and
  `eulerChar` on every closed smooth manifold over an arbitrary finite-dimensional model.
- `PaperLib.Riemannian.eulerChar_eq_zero_of_odd_finrank_of_boundaryless` and
  `PaperLib.Riemannian.deRhamEulerChar_eq_zero_of_odd_of_boundaryless`: vanishing of topological
  and de Rham Euler characteristics on odd-dimensional closed smooth manifolds without
  orientability.
- `PaperLib.Riemannian.continuous_chernGaussBonnetDensity_of_closed`: continuity of
  `chernGaussBonnetDensity` on closed boundaryless smooth Riemannian manifolds over arbitrary
  finite-dimensional models.
- `PaperLib.Riemannian.integral_chernGaussBonnetDensity_eq_deRhamEulerChar_of_orientation` and
  `PaperLib.Riemannian.integral_chernGaussBonnetDensity_eq_eulerChar_of_orientation`: oriented
  Chern–Gauss–Bonnet theorem on arbitrary closed models (Lean with standard axioms).
- `PaperLib.Riemannian.chernGaussBonnetDensity_map_of_isLocalRiemannianIsometry`,
  `PaperLib.Riemannian.map_riemannianVolume_of_isCoveringMap_of_card_fiber`, and
  `PaperLib.Riemannian.integral_comp_of_isCoveringMap_of_isLocalRiemannianIsometry`:
  local-isometry invariance of the Chern–Gauss–Bonnet density and volume pushforward along a
  `d`-sheeted local-isometric covering.
- `PaperLib.Riemannian.integral_chernGaussBonnetDensity_eq_eulerChar` and
  `PaperLib.Riemannian.integral_chernGaussBonnetDensity_eq_deRhamEulerChar`: unoriented
  generalized Chern–Gauss–Bonnet theorem on arbitrary closed smooth Riemannian manifolds of even
  dimension.
- `PaperLib.Riemannian.eulerChar_sphere_even_eq_two`,
  `PaperLib.Riemannian.eulerChar_sphere_odd_eq_zero`, and
  `PaperLib.Riemannian.integral_chernGaussBonnetDensity_sphere_even`: concrete sphere benchmarks
  on unit round spheres.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter MeasureTheory Module Riemannian.Tensor Set TauCeti Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace PaperLib.Riemannian

open TauCeti.Manifold

/-! ### 1. Model reduction and de Rham–topological Euler characteristic bridge -/

section ModelBridge

/-- Auxiliary type synonym to equip a manifold with transported Euclidean charts without conflicting
with existing `ChartedSpace` instances. -/
private def TransportedManifold (M : Type*) : Type _ := M

private instance {M : Type*} [TopologicalSpace M] :
    TopologicalSpace (TransportedManifold M) :=
  inferInstanceAs (TopologicalSpace M)

private instance {M : Type*} [TopologicalSpace M] [CompactSpace M] :
    CompactSpace (TransportedManifold M) :=
  inferInstanceAs (CompactSpace M)

private instance {M : Type*} [TopologicalSpace M] [T2Space M] :
    T2Space (TransportedManifold M) :=
  inferInstanceAs (T2Space M)

/-- The identity homeomorphism between `TransportedManifold M` and `M`. -/
private def transportedHomeomorph (M : Type*) [TopologicalSpace M] :
    TransportedManifold M ≃ₜ M where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- Construct a `ContMDiffRiemannianMetric` from `[RiemannianBundle]` and
`[IsContMDiffRiemannianBundle]`. -/
private def contMDiffRiemannianMetricOfBundle
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [hsm : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) := by
  let g := hsm.exists_contMDiff.choose
  have hgs : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g x)) :=
    hsm.exists_contMDiff.choose_spec.1
  have hgeq : ∀ (x : M) (v w : TangentSpace I x), ⟪v, w⟫_ℝ = g x v w :=
    hsm.exists_contMDiff.choose_spec.2
  exact
    { inner := g
      symm := fun x v w ↦ by rw [← hgeq, ← hgeq, real_inner_comm]
      pos := fun x v hv ↦ by rw [← hgeq]; exact real_inner_self_pos.mpr hv
      isVonNBounded := fun x ↦ by
        have hball : {v : TangentSpace I x | g x v v < 1} = Metric.ball (0 : TangentSpace I x) 1 :=
          by
            ext v
            simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, ← hgeq,
              real_inner_self_eq_norm_sq]
            exact ⟨fun h ↦ by nlinarith [norm_nonneg v],
              fun h ↦ by nlinarith [norm_nonneg v]⟩
        rw [hball]
        exact NormedSpace.isVonNBounded_ball ℝ (TangentSpace I x) 1
      contMDiff := hgs }

/-- Reduce a closed boundaryless smooth manifold `(M : Type*)` over an arbitrary finite-dimensional
model `I` to a compact Hausdorff smooth manifold `(M₀ : Type 0)` modelled on `𝓡 m`. -/
private theorem exists_diffeomorph_euclideanModel
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M] {m : ℕ} (hm : Module.finrank ℝ E = m) :
    ∃ (M₀ : Type) (_ : TopologicalSpace M₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) M₀)
      (_ : CompactSpace M₀) (_ : T2Space M₀) (_ : IsManifold (𝓡 m) ∞ M₀),
      Nonempty (M ≃ₘ⟮I, 𝓡 m⟯ M₀) := by
  classical
  let F₀ := EuclideanSpace ℝ (Fin m)
  let eDim : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] F₀ :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hm)).toContinuousLinearEquiv
  have hchart_ex : ∀ x : M, ∃ U : TopologicalSpace.Opens M, x ∈ U ∧
      Nonempty (U ≃ₘ⟮I, 𝓡 m⟯ F₀) := fun x ↦ by
    obtain ⟨U, hxU, ⟨e⟩⟩ :=
      exists_opens_diffeomorph_euclideanSpace (I := I) (n := (⊤ : ℕ∞))
        (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
    exact ⟨U, hxU, ⟨e.trans eDim.toDiffeomorph⟩⟩
  let U : M → TopologicalSpace.Opens M := fun x ↦ (hchart_ex x).choose
  have hxU : ∀ x : M, x ∈ U x := fun x ↦ (hchart_ex x).choose_spec.1
  let ψ : ∀ x : M, U x ≃ₘ⟮I, 𝓡 m⟯ F₀ := fun x ↦ (hchart_ex x).choose_spec.2.some
  have hcover : (Set.univ : Set M) ⊆ ⋃ x : M, (U x : Set M) := fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : M ↦ (U x : Set M))
    (fun x ↦ (U x).isOpen) hcover
  have hsmall : Small.{0} M := by
    have hsurj : Function.Surjective
        (fun p : (_ : s) × F₀ ↦ ((ψ p.1.1).symm p.2 : M)) := fun y ↦ by
      obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
      exact ⟨⟨⟨x, hxs⟩, ψ x ⟨y, hyx⟩⟩,
        congrArg Subtype.val ((ψ x).symm_apply_apply ⟨y, hyx⟩)⟩
    exact small_of_surjective hsurj
  let _ : Small.{0} M := hsmall
  let M₀ : Type := Shrink.{0} M
  let eqM : M ≃ M₀ := equivShrink M
  let _ : TopologicalSpace M₀ := TopologicalSpace.induced eqM.symm inferInstance
  let hHomeo : M ≃ₜ M₀ :=
    { toEquiv := eqM
      continuous_toFun := continuous_induced_rng.mpr (by
        have hcomp : eqM.symm ∘ eqM.toFun = id := funext eqM.symm_apply_apply
        rw [hcomp]
        exact continuous_id)
      continuous_invFun := continuous_induced_dom }
  let _ : CompactSpace M₀ := hHomeo.compactSpace
  let _ : T2Space M₀ := hHomeo.symm.isClosedEmbedding.t2Space
  let c : M → OpenPartialHomeomorph M₀ F₀ := fun x ↦
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    let emb : OpenPartialHomeomorph (U x) M :=
      (U x).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val
    (hHomeo.symm.toOpenPartialHomeomorph.trans emb.symm).trans
      (ψ x).toHomeomorph.toOpenPartialHomeomorph
  have hc_src (x : M) : (c x).source = hHomeo.symm ⁻¹' (U x : Set M) := by
    ext y
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    simp [c]
  have hc_tgt (x : M) : (c x).target = Set.univ := by
    ext z
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    simp [c]
  have hc_apply (x : M) (y : M₀) (hy : hHomeo.symm y ∈ U x) :
      c x y = ψ x ⟨hHomeo.symm y, hy⟩ := by
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    simp only [c, OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_apply,
      Diffeomorph.coe_toHomeomorph]
    congr 1
    apply Subtype.ext
    have hmem : hHomeo.symm y ∈ Set.range (Subtype.val : U x → M) :=
      ⟨(⟨hHomeo.symm y, hy⟩ : U x), rfl⟩
    simpa using Topology.IsOpenEmbedding.toOpenPartialHomeomorph_right_inv
      (Subtype.val : U x → M) (U x).isOpen.isOpenEmbedding_subtypeVal hmem
  have hc_symm_apply (x : M) (z : F₀) :
      (c x).symm z = hHomeo ((ψ x).symm z : M) := by
    let _ : Nonempty (U x) := ⟨⟨x, hxU x⟩⟩
    simp [c, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply]
  let _ : ChartedSpace F₀ M₀ :=
    { atlas := Set.range c
      chartAt := fun y ↦ c (hHomeo.symm y)
      mem_chart_source := fun y ↦ by rw [hc_src]; exact hxU (hHomeo.symm y)
      chart_mem_atlas := fun y ↦ ⟨hHomeo.symm y, rfl⟩ }
  have htrans_smooth (x₁ x₂ : M) :
      ContDiffOn ℝ ∞ ((c x₁).symm.trans (c x₂)) ((c x₁).symm.trans (c x₂)).source := by
    intro z hz
    have hopen : IsOpen ((c x₁).symm.trans (c x₂)).source :=
      ((c x₁).symm.trans (c x₂)).open_source
    let V : TopologicalSpace.Opens F₀ := ⟨((c x₁).symm.trans (c x₂)).source, hopen⟩
    have hsrc_mem : ∀ w ∈ V, ((ψ x₁).symm w : M) ∈ U x₂ := fun w hw ↦ by
      change w ∈ ((c x₁).symm.trans (c x₂)).source at hw
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hc_tgt,
        Set.univ_inter, Set.mem_preimage, hc_symm_apply, hc_src, Set.mem_preimage,
        hHomeo.symm_apply_apply] at hw
      exact hw
    have h1 : ContMDiffAt (𝓡 m) I ∞ (fun w : F₀ ↦ ((ψ x₁).symm w : M)) z :=
      (contMDiff_subtype_val.comp (ψ x₁).symm.contMDiff) z
    let fLift : V → U x₂ := fun w ↦ ⟨((ψ x₁).symm w.1 : M), hsrc_mem w.1 w.2⟩
    have hlift : ContMDiffAt (𝓡 m) I ∞ fLift (⟨z, hz⟩ : V) :=
      (ContMDiffAt.subtypeVal_comp_iff (U x₂) fLift (⟨z, hz⟩ : V)).mp
        ((contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩)).mpr h1)
    have hcomp : ContMDiffAt (𝓡 m) (𝓡 m) ∞
        (fun w : V ↦ ψ x₂ (fLift w)) (⟨z, hz⟩ : V) :=
      (ψ x₂).contMDiff.contMDiffAt.comp (⟨z, hz⟩ : V) hlift
    have hsub_eq : (fun w : V ↦ c x₂ ((c x₁).symm w.1)) =
        (fun w : V ↦ ψ x₂ (fLift w)) := by
      funext w
      rw [hc_symm_apply, hc_apply x₂ _ (by simpa using hsrc_mem w.1 w.2)]
      simp [fLift]
    have hcont_at : ContMDiffAt (𝓡 m) (𝓡 m) ∞
        (fun w : F₀ ↦ c x₂ ((c x₁).symm w)) z :=
      contMDiffAt_subtype_iff (U := V) (x := ⟨z, hz⟩) |>.mp (hsub_eq ▸ hcomp)
    exact (contMDiffAt_iff_contDiffAt.mp hcont_at).contDiffWithinAt
  let _ : IsManifold (𝓡 m) ∞ M₀ :=
    { compatible := by
        rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
        simp only [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
          Function.comp_id, Set.preimage_id, Set.range_id, Set.inter_univ]
        exact ⟨htrans_smooth x₁ x₂, htrans_smooth x₂ x₁⟩ }
  have hΦ_smooth : ContMDiff I (𝓡 m) ∞ hHomeo := by
    intro x
    have hchart : ContMDiffAt I (𝓡 m) ∞ (c x ∘ hHomeo) x := by
      have hψ_at : ContMDiffAt I (𝓡 m) ∞ (ψ x) ⟨x, hxU x⟩ := (ψ x).contMDiff _
      have hsub_eq : (fun p : U x ↦ (c x ∘ hHomeo) p.1) = ψ x := by
        funext p
        simp only [Function.comp_apply, hc_apply x (hHomeo p.1) (by simp)]
        congr 1
        exact Subtype.ext (hHomeo.symm_apply_apply p.1)
      exact contMDiffAt_subtype_iff (U := U x) (x := ⟨x, hxU x⟩) |>.mp (hsub_eq ▸ hψ_at)
    have hch_eq : chartAt F₀ (hHomeo x) = c x := by
      change c (hHomeo.symm (hHomeo x)) = c x
      rw [hHomeo.symm_apply_apply]
    exact (contMDiffAt_iff_target (x := x)).mpr
      ⟨hHomeo.continuous.continuousAt, by
        have heq : (extChartAt (𝓡 m) (hHomeo x) ∘ hHomeo) = c x ∘ hHomeo := by
          funext y; simp [extChartAt, hch_eq]
        rw [heq]; exact hchart⟩
  have hΦ_symm_smooth : ContMDiff (𝓡 m) I ∞ hHomeo.symm := by
    intro y
    set x := hHomeo.symm y
    have hmem : y ∈ (c x).source := by rw [hc_src]; exact hxU x
    have h1 : ContMDiffAt (𝓡 m) I ∞ (hHomeo.symm ∘ (c x).symm) (c x y) := by
      have heq : hHomeo.symm ∘ (c x).symm = fun z : F₀ ↦ ((ψ x).symm z : M) := by
        funext z; simp [hc_symm_apply]
      rw [heq]
      exact (contMDiff_subtype_val.comp (ψ x).symm.contMDiff) _
    have h2 : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (c x) y :=
      (contMDiffOn_chart (I := 𝓡 m) (x := y)).contMDiffAt ((c x).open_source.mem_nhds hmem)
    exact (h1.comp y h2).congr_of_eventuallyEq (by
      filter_upwards [(c x).open_source.mem_nhds hmem] with w hw
      simp only [Function.comp_apply, (c x).left_inv hw])
  refine ⟨M₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨{ toEquiv := hHomeo.toEquiv
       contMDiff_toFun := hΦ_smooth
       contMDiff_invFun := hΦ_symm_smooth }⟩⟩

/-- Reduce a closed boundaryless smooth Riemannian manifold `(M : Type*)` over `I` to a
Riemannian-isometric compact Hausdorff smooth Riemannian manifold `(M₀ : Type 0)` modelled on
`𝓡 m`. -/
private theorem exists_riemannianIsometry_euclideanModel
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m : ℕ} (hm : Module.finrank ℝ E = m) :
    ∃ (M₀ : Type) (_ : TopologicalSpace M₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin m)) M₀)
      (_ : CompactSpace M₀) (_ : T2Space M₀) (_ : MeasurableSpace M₀) (_ : BorelSpace M₀)
      (_ : IsManifold (𝓡 m) ∞ M₀)
      (_ : RiemannianBundle (fun y : M₀ ↦ TangentSpace (𝓡 m) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
        (fun y : M₀ ↦ TangentSpace (𝓡 m) y))
      (_ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin m))
        (fun y : M₀ ↦ TangentSpace (𝓡 m) y)),
      Nonempty (RiemannianIsometry I (𝓡 m) M M₀) := by
  obtain ⟨M₀, _, _, _, _, _, ⟨Φ_diff⟩⟩ := exists_diffeomorph_euclideanModel (I := I) (M := M) hm
  let F₀ := EuclideanSpace ℝ (Fin m)
  let _ : MeasurableSpace M₀ := borel M₀
  let _ : BorelSpace M₀ := ⟨rfl⟩
  let gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    contMDiffRiemannianMetricOfBundle
  let g₀ : ContMDiffRiemannianMetric (𝓡 m) ∞ F₀ (fun y : M₀ ↦ TangentSpace (𝓡 m) y) :=
    gM.pullback Φ_diff.symm (by simpa using Φ_diff.symm.contMDiff)
      (fun y ↦ (Φ_diff.symm.isInvertible_mfderiv (x := y) (by simp)).bijective.1)
  let _ : RiemannianBundle (fun y : M₀ ↦ TangentSpace (𝓡 m) y) := ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ F₀ (fun y : M₀ ↦ TangentSpace (𝓡 m) y) :=
    ⟨g₀.inner, g₀.contMDiff, fun _ _ _ ↦ rfl⟩
  let _ : IsContinuousRiemannianBundle F₀ (fun y : M₀ ↦ TangentSpace (𝓡 m) y) :=
    ⟨g₀.inner, g₀.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let Φ : RiemannianIsometry I (𝓡 m) M M₀ :=
    { toDiffeomorph := Φ_diff
      inner_mfderiv' := fun x v w ↦ by
        have hinner0 : ∀ (y : M₀) (u₁ u₂ : TangentSpace (𝓡 m) y),
            ⟪u₁, u₂⟫_ℝ = ⟪mfderiv (𝓡 m) I Φ_diff.symm y u₁,
              mfderiv (𝓡 m) I Φ_diff.symm y u₂⟫_ℝ := fun y u₁ u₂ ↦ by
          change g₀.inner y u₁ u₂ = _
          rw [ContMDiffRiemannianMetric.pullback_inner]
          exact ((inferInstance : IsContMDiffRiemannianBundle I ∞ E
            (fun x : M ↦ TangentSpace I x)).exists_contMDiff.choose_spec.2 _ _ _).symm
        rw [hinner0 (Φ_diff x),
          Diffeomorph.mfderiv_symm_apply_mfderiv_apply Φ_diff (by simp) x v,
          Diffeomorph.mfderiv_symm_apply_mfderiv_apply Φ_diff (by simp) x w,
          Φ_diff.symm_apply_apply x] }
  exact ⟨M₀, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨Φ⟩⟩

/-- A closed boundaryless smooth manifold of model dimension `0` is finite and discrete. -/
private theorem discreteTopology_and_finite_of_finrank_zero
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [IsManifold I ∞ M] (hdim0 : Module.finrank ℝ E = 0) :
    DiscreteTopology M ∧ Finite M := by
  have hdisc : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    obtain ⟨U, hxU, ⟨e⟩⟩ :=
      exists_opens_diffeomorph_euclideanSpace (I := I) (n := (⊤ : ℕ∞))
        (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
    have hsubU : Subsingleton U := by
      have : Subsingleton (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
        rw [hdim0]; infer_instance
      exact e.toEquiv.subsingleton
    have hUx : (U : Set M) = {x} := by
      ext y
      refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hxU⟩
      exact congrArg Subtype.val (@Subsingleton.elim U hsubU ⟨y, hy⟩ ⟨x, hxU⟩)
    rw [← hUx]
    exact U.isOpen
  exact ⟨hdisc, Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete⟩

/-- Every closed boundaryless smooth manifold over a finite-dimensional model has finite CW type. -/
theorem finiteCWType_of_closedManifold
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M] :
    FiniteCWType M := by
  rcases isEmpty_or_nonempty M with hE | _
  · exact FiniteCWType.of_discreteTopology M
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | _
  · obtain ⟨_, _⟩ := discreteTopology_and_finite_of_finrank_zero (I := I) (M := M) hdim0
    exact FiniteCWType.of_discreteTopology M
  obtain ⟨M₀, _, _, _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_euclideanModel (I := I) (M := M) rfl
  let eT : TransportedManifold M ≃ₜ M₀ := Φ.toHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (TransportedManifold M) :=
    eT.pullbackChartedSpace
  let _ : IsManifold (𝓡 (Module.finrank ℝ E)) ∞ (TransportedManifold M) :=
    eT.pullback_isManifold (𝓡 (Module.finrank ℝ E)) ∞
  let eM := transportedHomeomorph M
  have : FiniteCWType (TransportedManifold M) :=
    FiniteCWType.of_isManifold (I := 𝓡 (Module.finrank ℝ E)) (TransportedManifold M)
  exact eM.symm.finiteCWType

/-- **Agreement of de Rham and topological Euler characteristics**: on any closed boundaryless
smooth manifold `M` over a finite-dimensional model `I`, `χ_dR(M) = χ(M)`. -/
theorem deRhamEulerChar_eq_eulerChar
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M] [FiniteCWType M] :
    deRhamEulerChar I M = eulerChar M := by
  classical
  rcases isEmpty_or_nonempty M with hE | _
  · have hsub_cohom (k : ℕ) : Subsingleton (deRhamCohomology I M k) := by
      have hsub_form : Subsingleton (SmoothForm I M ℝ k) :=
        ⟨fun α β ↦ by ext x; exact isEmptyElim x⟩
      exact ⟨fun a b ↦ by
        obtain ⟨α, rfl⟩ := deRhamCohomology.mk_surjective I k a
        obtain ⟨β, rfl⟩ := deRhamCohomology.mk_surjective I k b
        congr 1; exact Subsingleton.elim α β⟩
    have hdR0 : deRhamEulerChar I M = 0 := by
      rw [deRhamEulerChar_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      let _ := hsub_cohom k
      simp [deRhamBetti_def, Module.finrank_zero_of_subsingleton]
    have heu0 : eulerChar M = 0 := by
      convert (eulerChar_of_discreteTopology (X := M))
      simp [Nat.card_of_isEmpty]
    rw [hdR0, heu0]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hdim0 | hm_pos
  · obtain ⟨_, _⟩ := discreteTopology_and_finite_of_finrank_zero (I := I) (M := M) hdim0
    have hdR : deRhamEulerChar I M = (Nat.card M : ℤ) := by
      rw [deRhamEulerChar_def, hdim0, Finset.sum_range_one, pow_zero, one_mul, deRhamBetti_def,
        finrank_deRhamCohomology_zero_of_discreteTopology]
    have heu : eulerChar M = (Nat.card M : ℤ) := by
      convert (eulerChar_of_discreteTopology (X := M))
    rw [hdR, heu]
  set m := Module.finrank ℝ E
  obtain ⟨M₀, _, _, _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_euclideanModel (I := I) (M := M) rfl
  let _ : SigmaCompactSpace M₀ := inferInstance
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric
    (IB := 𝓡 m) (n := (⊤ : ℕ∞)) (B := M₀) (F := EuclideanSpace ℝ (Fin m))
    (E := fun y : M₀ ↦ TangentSpace (𝓡 m) y)
  let _ : RiemannianBundle (fun y : M₀ ↦ TangentSpace (𝓡 m) y) := ⟨g₀.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
      (fun y : M₀ ↦ TangentSpace (𝓡 m) y) :=
    ⟨g₀.inner, g₀.contMDiff.of_le (by simp), fun _ _ _ ↦ rfl⟩
  obtain ⟨f₀, hf₀⟩ := exists_isMorse (I := 𝓡 m) (M := M₀)
  have hdR_morse : deRhamEulerChar (𝓡 m) M₀ =
      ∑ p ∈ hf₀.finite_criticalPoints.toFinset, (-1 : ℤ) ^ manifoldMorseIndex (𝓡 m) f₀ p :=
    deRhamEulerChar_eq_sum_morseIndex hf₀
  let eT : TransportedManifold M ≃ₜ M₀ := Φ.toHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) (TransportedManifold M) :=
    eT.pullbackChartedSpace
  let _ : IsManifold (𝓡 m) ∞ (TransportedManifold M) := eT.pullback_isManifold (𝓡 m) ∞
  let ψ : TransportedManifold M ≃ₘ⟮𝓡 m, 𝓡 m⟯ M₀ := eT.pullbackDiffeomorph (𝓡 m) ∞
  let f : TransportedManifold M → ℝ := f₀ ∘ ψ
  have hψ_loc : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ ψ := ψ.isLocalDiffeomorph
  have hf_morse : IsMorse (𝓡 m) f := by
    rw [isMorse_iff]
    refine ⟨hf₀.contMDiff.comp ψ.contMDiff, fun x hcrit ↦ ?_⟩
    have hcrit_pt : x ∈ criticalPoints (𝓡 m) f :=
      mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.mpr hcrit
    have hcrit₀ : ψ x ∈ criticalPoints (𝓡 m) f₀ :=
      (hψ_loc x).mem_criticalPoints_comp_iff (by simp) |>.mp hcrit_pt
    have hnd₀ : IsManifoldNondegenerateCriticalPoint (𝓡 m) f₀ (ψ x) :=
      hf₀.isManifoldNondegenerateCriticalPoint
        (mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.mp hcrit₀)
    exact ((hψ_loc x).isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).mpr hnd₀
  let eM := transportedHomeomorph M
  have : FiniteCWType (TransportedManifold M) := eM.finiteCWType
  have heu_morse : eulerChar (TransportedManifold M) =
      ∑ x ∈ hf_morse.finite_criticalPoints.toFinset,
        (-1 : ℤ) ^ manifoldMorseIndex (𝓡 m) f x := by
    rw [← hf_morse.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar,
      sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum
        hf_morse.finite_criticalPoints le_rfl]
  have hsum_eq :
      (∑ x ∈ hf_morse.finite_criticalPoints.toFinset,
        (-1 : ℤ) ^ manifoldMorseIndex (𝓡 m) f x) =
      ∑ p ∈ hf₀.finite_criticalPoints.toFinset,
        (-1 : ℤ) ^ manifoldMorseIndex (𝓡 m) f₀ p := by
    refine Finset.sum_nbij ψ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Set.Finite.mem_toFinset] at hx ⊢
      exact ((hψ_loc x).mem_criticalPoints_comp_iff (by simp)).mp hx
    · intro x _ y _ hxy
      exact ψ.injective hxy
    · intro p hp
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hp
      refine ⟨ψ.symm p, ?_, ψ.apply_symm_apply p⟩
      simp only [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ((hψ_loc (ψ.symm p)).mem_criticalPoints_comp_iff (by simp)).mpr
        (by simpa using hp)
    · intro x hx
      simp only [Set.Finite.mem_toFinset] at hx
      have hx₀ : ψ x ∈ criticalPoints (𝓡 m) f₀ :=
        ((hψ_loc x).mem_criticalPoints_comp_iff (by simp)).mp hx
      rw [(hψ_loc x).manifoldMorseIndex_comp (by simp)
        ((hf₀.contMDiff (ψ x)).of_le (by simp)) hx₀]
  rw [deRhamEulerChar_eq_of_diffeomorph I M Φ, hdR_morse, ← hsum_eq, ← heu_morse,
    eM.eulerChar_eq]

/-- **Odd-dimensional vanishing of the topological Euler characteristic** for closed boundaryless
smooth manifolds over arbitrary finite-dimensional models. -/
theorem eulerChar_eq_zero_of_odd_finrank_of_boundaryless
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M] [FiniteCWType M] (hodd : Odd (Module.finrank ℝ E)) :
    eulerChar M = 0 := by
  rcases isEmpty_or_nonempty M with hE | _
  · convert (eulerChar_of_discreteTopology (X := M))
    simp [Nat.card_of_isEmpty]
  set m := Module.finrank ℝ E
  obtain ⟨M₀, _, _, _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_euclideanModel (I := I) (M := M) rfl
  let eT : TransportedManifold M ≃ₜ M₀ := Φ.toHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) (TransportedManifold M) :=
    eT.pullbackChartedSpace
  let _ : IsManifold (𝓡 m) ∞ (TransportedManifold M) := eT.pullback_isManifold (𝓡 m) ∞
  let eM := transportedHomeomorph M
  have : FiniteCWType (TransportedManifold M) := eM.finiteCWType
  have hodd' : Odd (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := by
    simpa [finrank_euclideanSpace_fin, m] using hodd
  rw [← eM.eulerChar_eq]
  exact eulerChar_eq_zero_of_odd_finrank (TransportedManifold M) (𝓡 m) hodd'

/-- **Odd-dimensional vanishing of the de Rham Euler characteristic** without orientability
assumptions, on any closed boundaryless smooth manifold over a finite-dimensional model. -/
theorem deRhamEulerChar_eq_zero_of_odd_of_boundaryless
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [IsManifold I ∞ M] (hodd : Odd (Module.finrank ℝ E)) :
    deRhamEulerChar I M = 0 := by
  have : FiniteCWType M := finiteCWType_of_closedManifold I M
  rw [deRhamEulerChar_eq_eulerChar I M, eulerChar_eq_zero_of_odd_finrank_of_boundaryless I M hodd]

end ModelBridge

/-! ### 2. Oriented Chern–Gauss–Bonnet on arbitrary closed models -/

section DensityContinuity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Continuity of the Chern–Gauss–Bonnet density on any closed boundaryless smooth Riemannian
manifold over a finite-dimensional model. -/
theorem continuous_chernGaussBonnetDensity_of_closed
    {r : ℕ} (hdim : Module.finrank ℝ E = 2 * r) :
    Continuous (chernGaussBonnetDensity I M r hdim) := by
  rcases isEmpty_or_nonempty M with hE | _
  · exact continuous_of_discreteTopology
  rcases Nat.eq_zero_or_pos r with rfl | _
  · have hconst : chernGaussBonnetDensity I M 0 hdim = fun _ ↦ (1 : ℝ) :=
      funext fun x ↦ chernGaussBonnetDensity_zero I M hdim x
    rw [hconst]
    exact continuous_const
  obtain ⟨M₀, _, _, _, _, _, _, _, _, _, _, ⟨Φ⟩⟩ :=
    exists_riemannianIsometry_euclideanModel (I := I) (M := M) hdim
  have hdim0 : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * r))) = 2 * r :=
    finrank_euclideanSpace_fin
  have hpt : chernGaussBonnetDensity I M r hdim =
      fun x ↦ chernGaussBonnetDensity (𝓡 (2 * r)) M₀ r hdim0 (Φ x) :=
    funext fun x ↦ (chernGaussBonnetDensity_map_of_riemannianIsometry hdim hdim0 Φ x).symm
  rw [hpt]
  exact (continuous_chernGaussBonnetDensity hdim0).comp Φ.toDiffeomorph.toHomeomorph.continuous

end DensityContinuity

section OrientedGaussBonnet

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Oriented Chern–Gauss–Bonnet Theorem on arbitrary closed models**: for any closed oriented
smooth Riemannian manifold `(M, g, o)` of even dimension `2 * r` over a finite-dimensional model
`I`, `∫_M e_CGB dV = χ_dR(M)`. -/
theorem integral_chernGaussBonnetDensity_eq_deRhamEulerChar_of_orientation
    {r : ℕ} (o : Manifold.Orientation I M (Fin (2 * r))) (hdim : Module.finrank ℝ E = 2 * r) :
    ∫ x, chernGaussBonnetDensity I M r hdim x ∂riemannianVolume I M =
      (deRhamEulerChar I M : ℝ) := by
  classical
  rcases isEmpty_or_nonempty M with hE | _
  · exact (atiyahSinger_hodge_gaussBonnet_chern_of_isEmpty o).2 r hdim
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact (atiyahSinger_hodge_gaussBonnet_chern_zeroDim o).2 0 hdim
  obtain ⟨M₀, _, _, _, _, _, _, _, _, _, _, ⟨Φ⟩⟩ :=
    exists_riemannianIsometry_euclideanModel (I := I) (M := M) hdim
  let o₀ : Manifold.Orientation (𝓡 (2 * r)) M₀ (Fin (2 * r)) :=
    o.pullback (Φ.toDiffeomorph.symm.contMDiff.of_le (by simp))
      (fun y ↦ Φ.toDiffeomorph.symm.isInvertible_mfderiv (x := y) (by simp)) (by simp)
  have hdim0 : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * r))) = 2 * r :=
    finrank_euclideanSpace_fin
  have hmp := Φ.measurePreserving_riemannianVolume_euclidean hdim
  have hemb : MeasurableEmbedding Φ := Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
  have hpt : (fun x : M ↦ chernGaussBonnetDensity I M r hdim x) =
      fun x ↦ chernGaussBonnetDensity (𝓡 (2 * r)) M₀ r hdim0 (Φ x) :=
    funext fun x ↦ (chernGaussBonnetDensity_map_of_riemannianIsometry hdim hdim0 Φ x).symm
  rw [hpt, hmp.integral_comp hemb, chernGaussBonnet_euclidean hr_pos o₀ hdim0,
    deRhamEulerChar_eq_of_diffeomorph I M Φ.toDiffeomorph]

/-- **Oriented Chern–Gauss–Bonnet Theorem (topological Euler characteristic form)**: on any closed
oriented smooth Riemannian manifold `(M, g, o)` of even dimension `2 * r`,
`∫_M e_CGB dV = χ(M)`. -/
theorem integral_chernGaussBonnetDensity_eq_eulerChar_of_orientation [FiniteCWType M]
    {r : ℕ} (o : Manifold.Orientation I M (Fin (2 * r))) (hdim : Module.finrank ℝ E = 2 * r) :
    ∫ x, chernGaussBonnetDensity I M r hdim x ∂riemannianVolume I M =
      (eulerChar M : ℝ) := by
  rw [integral_chernGaussBonnetDensity_eq_deRhamEulerChar_of_orientation o hdim,
    deRhamEulerChar_eq_eulerChar I M]

end OrientedGaussBonnet

/-! ### 3. Unoriented Generalized Chern–Gauss–Bonnet via Orientation Double Cover -/

section UnorientedGaussBonnet

/-- Local Riemannian isometries preserve the Chern–Gauss–Bonnet Euler density pointwise. -/
theorem chernGaussBonnetDensity_map_of_isLocalRiemannianIsometry
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace N] [ChartedSpace H' N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    {r : ℕ} (hdimM : Module.finrank ℝ E = 2 * r) (hdimN : Module.finrank ℝ F = 2 * r)
    {f : M → N} (hf : IsLocalRiemannianIsometry I J f) (x : M) :
    chernGaussBonnetDensity J N r hdimN (f x) = chernGaussBonnetDensity I M r hdimM x := by
  obtain ⟨L, hL⟩ := hf.exists_linearIsometryEquiv_eq_mfderiv x
  let eM : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace I x) :=
    (stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr ((TauCeti.finrank_tangentSpace (I := I) x).trans hdimM))
  let eN : OrthonormalBasis (Fin (2 * r)) ℝ (TangentSpace J (f x)) := eM.map L
  rw [chernGaussBonnetDensity_eq_of_orthonormalBasis J N r hdimN (f x) eN,
    chernGaussBonnetDensity_eq_of_orthonormalBasis I M r hdimM x eM]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp only [eN, OrthonormalBasis.map_apply, hL]
  exact hf.inner_curvatureTensor_mfderiv x _ _ _ _

/-- A `d`-sheeted covering map that is a local Riemannian isometry multiplies the Riemannian
volume measure by `d` under pushforward: `Measure.map f vol_{M'} = d • vol_M`. -/
theorem map_riemannianVolume_of_isCoveringMap_of_card_fiber
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    [MeasurableSpace M'] [BorelSpace M'] [LindelofSpace M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E (fun x : M' ↦ TangentSpace I' x)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    {f : M' → M} (hcov : IsCoveringMap f) (hiso : IsLocalRiemannianIsometry I' I f)
    (hfin : ∀ y : M, Finite ↥(f ⁻¹' {y})) {d : ℕ} (hd : ∀ y : M, Nat.card ↥(f ⁻¹' {y}) = d) :
    Measure.map f (riemannianVolume I' M') = (d : ℝ≥0∞) • riemannianVolume I M := by
  classical
  have hf_meas : Measurable f := hcov.continuous.measurable
  have hloc : ∀ x₀ : M, ∃ W : Set M, IsOpen W ∧ x₀ ∈ W ∧
      (Measure.map f (riemannianVolume I' M')).restrict W =
        ((d : ℝ≥0∞) • riemannianVolume I M).restrict W := by
    intro x₀
    obtain ⟨_, U, hx₀U, hU, hfU, Hcov, hHcov⟩ := hcov x₀
    have hfib : Finite ↥(f ⁻¹' {x₀}) := hfin x₀
    let sec : ↥(f ⁻¹' {x₀}) → U → M' := fun i y ↦ (Hcov.symm (y, i)).1
    have hsec_cont (i : ↥(f ⁻¹' {x₀})) : Continuous (sec i) :=
      continuous_subtype_val.comp
        (Hcov.symm.continuous.comp (continuous_id.prodMk continuous_const))
    have hf_sec (i : ↥(f ⁻¹' {x₀})) (y : U) : f (sec i y) = y.1 := by
      have h1 := hHcov (Hcov.symm (y, i))
      rw [Hcov.apply_symm_apply] at h1
      exact h1.symm
    let α : ↥(f ⁻¹' {x₀}) → M' := fun i ↦ sec i ⟨x₀, hx₀U⟩
    let V : ↥(f ⁻¹' {x₀}) → Set U := fun i ↦ sec i ⁻¹' (chartAt H' (α i)).source
    have hV_open (i : ↥(f ⁻¹' {x₀})) : IsOpen (V i) :=
      (chartAt H' (α i)).open_source.preimage (hsec_cont i)
    have hx₀V (i : ↥(f ⁻¹' {x₀})) : (⟨x₀, hx₀U⟩ : U) ∈ V i :=
      mem_chart_source H' (α i)
    let Vint : Set U := ⋂ i : ↥(f ⁻¹' {x₀}), V i
    have hVint_open : IsOpen Vint := isOpen_iInter_of_finite hV_open
    let W : Set M := (chartAt H x₀).source ∩ Subtype.val '' Vint
    have hW_open : IsOpen W :=
      (chartAt H x₀).open_source.inter (hU.isOpenMap_subtype_val _ hVint_open)
    have hx₀W : x₀ ∈ W :=
      ⟨mem_chart_source H x₀, ⟨⟨x₀, hx₀U⟩, mem_iInter.mpr hx₀V, rfl⟩⟩
    refine ⟨W, hW_open, hx₀W, ?_⟩
    ext s hs
    rw [Measure.restrict_apply hs, Measure.map_apply hf_meas (hs.inter hW_open.measurableSet),
      Measure.restrict_apply hs, smul_apply, smul_eq_mul]
    let A : Set M := s ∩ W
    have hA_meas : MeasurableSet A := hs.inter hW_open.measurableSet
    have hA_chart : A ⊆ (chartAt H x₀).source := inter_subset_right.trans inter_subset_left
    have hA_U : A ⊆ U := fun y hy ↦ by
      obtain ⟨⟨z, hz⟩, -, rfl⟩ := hy.2.2
      exact hz
    have hA_Vint : ∀ {y : M} (hy : y ∈ A), (⟨y, hA_U hy⟩ : U) ∈ Vint := fun {y} hy ↦ by
      obtain ⟨z, hz, rfl⟩ := hy.2.2
      exact hz
    let sheetOpen (i : ↥(f ⁻¹' {x₀})) : Set M' :=
      Subtype.val '' ((fun p : f ⁻¹' U ↦ (Hcov p).2) ⁻¹' {i})
    have hsheetOpen_open (i : ↥(f ⁻¹' {x₀})) : IsOpen (sheetOpen i) :=
      hfU.isOpenMap_subtype_val _
        ((isOpen_discrete {i}).preimage (continuous_snd.comp Hcov.continuous))
    let sheet (i : ↥(f ⁻¹' {x₀})) : Set M' := f ⁻¹' A ∩ sheetOpen i
    have hsheet_meas (i : ↥(f ⁻¹' {x₀})) : MeasurableSet (sheet i) :=
      (hf_meas hA_meas).inter (hsheetOpen_open i).measurableSet
    have hmem_sheet (i : ↥(f ⁻¹' {x₀})) (e : M') :
        e ∈ sheet i ↔ ∃ he : f e ∈ A, (Hcov ⟨e, hA_U he⟩).2 = i := by
      constructor
      · rintro ⟨heA, ⟨p, hp, rfl⟩⟩
        exact ⟨heA, hp⟩
      · rintro ⟨heA, hi⟩
        exact ⟨heA, ⟨⟨e, hA_U heA⟩, hi, rfl⟩⟩
    have hpre_eq : f ⁻¹' A = ⋃ i : ↥(f ⁻¹' {x₀}), sheet i := by
      ext e
      simp only [mem_preimage, mem_iUnion]
      constructor
      · intro heA
        exact ⟨(Hcov ⟨e, hA_U heA⟩).2, (hmem_sheet _ e).2 ⟨heA, rfl⟩⟩
      · rintro ⟨i, hi⟩
        exact ((hmem_sheet i e).1 hi).1
    have hdisj : Pairwise (Function.onFun Disjoint sheet) := by
      intro i j hij
      dsimp [Function.onFun]
      rw [disjoint_left]
      intro e hi hj
      obtain ⟨heA, h1⟩ := (hmem_sheet i e).1 hi
      obtain ⟨_, h2⟩ := (hmem_sheet j e).1 hj
      exact hij (h1.symm.trans h2)
    have hsheet_vol (i : ↥(f ⁻¹' {x₀})) :
        riemannianVolume I' M' (sheet i) = riemannianVolume I M A := by
      have hinj : InjOn f (sheet i) := by
        intro e₁ h1 e₂ h2 hf12
        obtain ⟨he1A, hi1⟩ := (hmem_sheet i e₁).1 h1
        obtain ⟨he2A, hi2⟩ := (hmem_sheet i e₂).1 h2
        have hH12 : Hcov ⟨e₁, hA_U he1A⟩ = Hcov ⟨e₂, hA_U he2A⟩ :=
          Prod.ext (Subtype.ext ((hHcov ⟨e₁, hA_U he1A⟩).trans
            (hf12.trans (hHcov ⟨e₂, hA_U he2A⟩).symm))) (hi1.trans hi2.symm)
        exact congrArg Subtype.val (Hcov.injective hH12)
      have himage : f '' sheet i = A := by
        ext y
        constructor
        · rintro ⟨e, he, rfl⟩
          exact ((hmem_sheet i e).1 he).1
        · intro hyA
          refine ⟨sec i ⟨y, hA_U hyA⟩, (hmem_sheet i _).2 ⟨?_, ?_⟩, hf_sec i ⟨y, hA_U hyA⟩⟩
          · rw [hf_sec]; exact hyA
          · have hsec_mem :
                (⟨sec i ⟨y, hA_U hyA⟩, hA_U (by rw [hf_sec]; exact hyA)⟩ : f ⁻¹' U) =
                  Hcov.symm (⟨y, hA_U hyA⟩, i) := Subtype.ext rfl
            rw [hsec_mem, Hcov.apply_symm_apply]
      have hsub_chart : sheet i ⊆ (chartAt H' (α i)).source := by
        intro e he
        obtain ⟨heA, hi⟩ := (hmem_sheet i e).1 he
        have hVi := mem_iInter.mp (hA_Vint heA) i
        have hHe : Hcov ⟨e, hA_U heA⟩ = (⟨f e, hA_U heA⟩, i) :=
          Prod.ext (Subtype.ext (hHcov _)) hi
        have he_eq : e = sec i ⟨f e, hA_U heA⟩ := by
          have := congrArg (fun p ↦ (Hcov.symm p).1) hHe
          simpa only [Hcov.symm_apply_apply] using this
        rw [he_eq]
        exact hVi
      have hmaps : MapsTo f (sheet i) (chartAt H x₀).source := fun e he ↦
        hA_chart ((hmem_sheet i e).1 he).1
      rw [riemannianVolume_apply_of_subset hsub_chart,
        ← himage, riemannianVolume_apply_of_subset (himage ▸ hA_chart)]
      exact (chartRiemannianVolume_image_of_inner_mfderiv (hsheet_meas i) hinj hsub_chart hmaps
        (fun e _ ↦ hiso.inner_mfderiv e)).symm
    let _ : Fintype ↥(f ⁻¹' {x₀}) := Fintype.ofFinite _
    rw [hpre_eq, measure_iUnion hdisj hsheet_meas]
    simp_rw [hsheet_vol, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, hd x₀]
    rfl
  choose W hW_open hx₀W hW_eq using hloc
  obtain ⟨t, ht, hcov_t⟩ :=
    LindelofSpace.elim_nhds_subcover W (fun x₀ ↦ (hW_open x₀).mem_nhds (hx₀W x₀))
  exact Measure.ext_of_biUnion_eq_univ ht hcov_t (fun x₀ _ ↦ hW_eq x₀)

/-- Pushing forward a continuous integrand along a `d`-sheeted local-isometric covering map
multiplies the Riemannian volume integral by `d`. -/
theorem integral_comp_of_isCoveringMap_of_isLocalRiemannianIsometry
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    [MeasurableSpace M'] [BorelSpace M'] [LindelofSpace M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
    [IsContinuousRiemannianBundle E (fun x : M' ↦ TangentSpace I' x)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)]
    {f : M' → M} (hcov : IsCoveringMap f) (hiso : IsLocalRiemannianIsometry I' I f)
    (hfin : ∀ y : M, Finite ↥(f ⁻¹' {y})) {d : ℕ} (hd : ∀ y : M, Nat.card ↥(f ⁻¹' {y}) = d)
    {φ : M → ℝ} (hφ : Continuous φ) :
    ∫ x, φ (f x) ∂riemannianVolume I' M' = (d : ℝ) * ∫ y, φ y ∂riemannianVolume I M := by
  have hmap := map_riemannianVolume_of_isCoveringMap_of_card_fiber hcov hiso hfin hd
  have hmeas : AEMeasurable f (riemannianVolume I' M') := hcov.continuous.measurable.aemeasurable
  have hφ_aesm : AEStronglyMeasurable φ (Measure.map f (riemannianVolume I' M')) :=
    hφ.aestronglyMeasurable
  rw [← integral_map hmeas hφ_aesm, hmap, integral_smul_measure]
  simp

/-- Zero-dimensional unoriented Chern–Gauss–Bonnet: a closed zero-dimensional smooth Riemannian
manifold is finite discrete, and both `∫ e_CGB dV` and `eulerChar M` equal `Nat.card M`. -/
private theorem integral_chernGaussBonnetDensity_zeroDim
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [FiniteCWType M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 2 * 0) :
    ∫ x, chernGaussBonnetDensity I M 0 hdim x ∂riemannianVolume I M =
      (eulerChar M : ℝ) := by
  classical
  obtain ⟨_, _⟩ := discreteTopology_and_finite_of_finrank_zero (I := I) (M := M) hdim
  let _ : Fintype M := Fintype.ofFinite M
  have heul : eulerChar M = (Fintype.card M : ℤ) := by
    convert (eulerChar_of_discreteTopology (X := M))
    rw [Nat.card_eq_fintype_card]
  rw [heul, Int.cast_natCast]
  have hdens : (fun x : M ↦ chernGaussBonnetDensity I M 0 hdim x) = fun _ ↦ (1 : ℝ) :=
    funext fun x ↦ chernGaussBonnetDensity_zero I M hdim x
  rw [hdens, integral_const, smul_eq_mul, mul_one, measureReal_def]
  have hpt : ∀ x : M, riemannianVolume I M {x} = 1 := fun x ↦ by
    have hx_sub : ({x} : Set M) ⊆ (chartAt H x).source :=
      Set.singleton_subset_iff.mpr (mem_chart_source H x)
    rw [riemannianVolume_apply_of_subset hx_sub]
    let _ : MeasurableSpace E := borel E
    let _ : BorelSpace E := ⟨rfl⟩
    rw [chartRiemannianVolume_apply x (measurableSet_singleton x)]
    have himg : extChartAt I x '' ({x} ∩ (extChartAt I x).source) = Set.univ := by
      have hsubE : Subsingleton E := Module.finrank_zero_iff.mp hdim
      ext y
      simp only [mem_image, mem_inter_iff, mem_singleton_iff, mem_univ, iff_true]
      exact ⟨x, ⟨rfl, mem_extChartAt_source x⟩, Subsingleton.elim _ _⟩
    rw [himg, setLIntegral_univ]
    have hconst : ∀ y : E,
        ENNReal.ofReal (chartVolumeDensity (I := I) x ((extChartAt I x).symm y)) = 1 :=
      fun y ↦ by
        have hgram :
            (chartGramMatrix (I := I) x ((extChartAt I x).symm y)).det = 1 := by
          have : IsEmpty (Fin (Module.finrank ℝ E)) :=
            ⟨fun i ↦ Nat.not_lt_zero i.1 (by simpa [hdim] using i.isLt)⟩
          exact Matrix.det_isEmpty
        rw [chartVolumeDensity_def, hgram, Real.sqrt_one, ENNReal.ofReal_one]
    simp_rw [hconst]
    rw [lintegral_one]
    have : IsEmpty (Fin (Module.finrank ℝ E)) :=
      ⟨fun i ↦ Nat.not_lt_zero i.1 (by simpa [hdim] using i.isLt)⟩
    have hpar : parallelepiped (Module.finBasis ℝ E) = Set.univ := by
      rw [parallelepiped_basis_eq]; ext z; simp
    rw [← hpar]
    exact (Module.finBasis ℝ E).addHaar_self
  have huniv : riemannianVolume I M Set.univ = (Fintype.card M : ℝ≥0∞) := by
    have huniv_eq : (Set.univ : Set M) = ⋃ x ∈ (Finset.univ : Finset M), ({x} : Set M) := by
      ext x; simp
    rw [huniv_eq, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    simp [hpt]
  rw [huniv, ENNReal.toReal_natCast]

/-- Unoriented Chern–Gauss–Bonnet on a `Type 0` manifold modelled on `𝓡 (2 * r)`, via the
orientation double cover (which lives in `Type 0`). -/
private theorem integral_chernGaussBonnetDensity_eq_eulerChar_model
    {r : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * r))) M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [IsManifold (𝓡 (2 * r)) ∞ M] [FiniteCWType M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    [IsContMDiffRiemannianBundle (𝓡 (2 * r)) ∞ (EuclideanSpace ℝ (Fin (2 * r)))
      (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (2 * r)))
      (fun x : M ↦ TangentSpace (𝓡 (2 * r)) x)]
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * r))) = 2 * r) :
    ∫ x, chernGaussBonnetDensity (𝓡 (2 * r)) M r hdim x
        ∂riemannianVolume (𝓡 (2 * r)) M =
      (eulerChar M : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin (2 * r))
  let I := 𝓡 (2 * r)
  have : CompactSpace (OrientationCover I M) :=
    VectorBundleOrientationCover.compactSpace (Fintype.card_fin _)
  let gM : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) :=
    contMDiffRiemannianMetricOfBundle
  let pr : OrientationCover I M → M := VectorBundleOrientationCover.proj
  have hpr_sm : ContMDiff I I ((∞ : ℕ∞ω) + 1) pr := by
    simpa only [show (∞ : ℕ∞ω) + 1 = (∞ : ℕ∞ω) by simp] using
      (OrientationCover.contMDiff_proj (I := I) (M := M) (n := ∞))
  have hpr_inj : ∀ p : OrientationCover I M, Function.Injective (mfderiv I I pr p) := fun p ↦
    ((OrientationCover.isLocalDiffeomorph_proj (I := I) (M := M) (n := 1)).isInvertible_mfderiv
      one_ne_zero p).injective
  let g_pull : ContMDiffRiemannianMetric I ∞ E
      (fun p : OrientationCover I M ↦ TangentSpace I p) :=
    gM.pullback pr hpr_sm hpr_inj
  let M_hat := WithMetric g_pull
  have : BoundarylessManifold I M_hat :=
    (WithMetric.diffeomorph g_pull 1).isLocalDiffeomorph.boundarylessManifold one_ne_zero
  have : T2Space M_hat := (WithMetric.homeomorph g_pull).isClosedEmbedding.t2Space
  let π_hat : M_hat → M := pr ∘ WithMetric.ofWithMetric
  have hπ_eq : π_hat = pr ∘ WithMetric.homeomorph g_pull := funext fun x ↦ by simp [π_hat]
  have hcov_hat : IsCoveringMap π_hat :=
    hπ_eq ▸ (OrientationCover.isCoveringMap_proj I M).comp_homeomorph (WithMetric.homeomorph g_pull)
  have hfib_eqv (y : M) : ↥(π_hat ⁻¹' {y}) ≃ ↥(pr ⁻¹' {y}) :=
    (WithMetric.homeomorph g_pull).toEquiv.subtypeEquiv (fun x ↦ by simp [π_hat])
  have hfib_card_pr (y : M) : Nat.card ↥(pr ⁻¹' {y}) = 2 := by
    rw [Nat.card_coe_set_eq]
    exact VectorBundleOrientationCover.ncard_fiber (Fintype.card_fin _) y
  have hfib_card (y : M) : Nat.card ↥(π_hat ⁻¹' {y}) = 2 :=
    (Nat.card_congr (hfib_eqv y)).trans (hfib_card_pr y)
  have hfib_fin (y : M) : Finite ↥(π_hat ⁻¹' {y}) :=
    Nat.finite_of_card_ne_zero (by rw [hfib_card y]; decide)
  have : FiniteCWType M_hat := hcov_hat.finiteCWType hfib_fin
  have hiso_hat : IsLocalRiemannianIsometry I I π_hat :=
    { contMDiff :=
        (OrientationCover.contMDiff_proj (I := I) (M := M) (n := ∞)).comp
          WithMetric.contMDiff_ofWithMetric
      isInvertible_mfderiv := fun x ↦ by
        change (mfderiv I I (pr ∘ WithMetric.ofWithMetric) x).IsInvertible
        rw [WithMetric.mfderiv_comp_ofWithMetric]
        refine ((OrientationCover.isLocalDiffeomorph_proj (I := I) (M := M) (n := 1)
          ).isInvertible_mfderiv one_ne_zero x.ofWithMetric).comp ?_
        rw [← WithMetric.coe_diffeomorph (g := g_pull) 1]
        exact (WithMetric.diffeomorph g_pull 1).isInvertible_mfderiv one_ne_zero
      inner_mfderiv := fun x v w ↦ by
        change inner ℝ (mfderiv I I (pr ∘ WithMetric.ofWithMetric) x v)
          (mfderiv I I (pr ∘ WithMetric.ofWithMetric) x w) = inner ℝ v w
        rw [WithMetric.mfderiv_comp_ofWithMetric, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, WithMetric.inner_def]
        dsimp only [g_pull]
        rw [ContMDiffRiemannianMetric.pullback_inner]
        exact (inferInstance : IsContMDiffRiemannianBundle I ∞ E
          (fun x : M ↦ TangentSpace I x)).exists_contMDiff.choose_spec.2 _ _ _ }
  let o_cov : Manifold.Orientation I (OrientationCover I M) (Fin (2 * r)) :=
    (OrientationCover.canonicalOrientation (I := I) (M := M)).reindex (finCongr hdim)
  let o_hat : Manifold.Orientation I M_hat (Fin (2 * r)) :=
    o_cov.pullback (WithMetric.contMDiff_ofWithMetric (k := 1))
      (fun x ↦ by
        rw [← WithMetric.coe_diffeomorph (g := g_pull) 1]
        exact (WithMetric.diffeomorph g_pull 1).isInvertible_mfderiv one_ne_zero)
      (by rw [Fintype.card_fin, hdim])
  have hcgb_hat := integral_chernGaussBonnetDensity_eq_eulerChar_of_orientation o_hat hdim
  have hpt : (fun x : M_hat ↦ chernGaussBonnetDensity I M_hat r hdim x) =
      fun x ↦ chernGaussBonnetDensity I M r hdim (π_hat x) :=
    funext fun x ↦ (chernGaussBonnetDensity_map_of_isLocalRiemannianIsometry hdim hdim
      hiso_hat x).symm
  have hint_cov := integral_comp_of_isCoveringMap_of_isLocalRiemannianIsometry hcov_hat hiso_hat
    hfib_fin hfib_card (continuous_chernGaussBonnetDensity (M := M) hdim)
  have heu_cov := eulerChar_eq_mul_of_isCoveringMap hcov_hat hfib_fin hfib_card
  rw [hpt, hint_cov, heu_cov] at hcgb_hat
  push_cast at hcgb_hat
  linarith

/-- **Unoriented Generalized Chern–Gauss–Bonnet Theorem (topological Euler characteristic form)**:
for ANY closed smooth Riemannian manifold `M` of even dimension `2 * r` (without orientability or
connectedness hypotheses), `∫_M e_CGB dV = χ(M)`. -/
theorem integral_chernGaussBonnetDensity_eq_eulerChar
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M] [FiniteCWType M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {r : ℕ} (hdim : Module.finrank ℝ E = 2 * r) :
    ∫ x, chernGaussBonnetDensity I M r hdim x ∂riemannianVolume I M =
      (eulerChar M : ℝ) := by
  rcases isEmpty_or_nonempty M with hE | _
  · rw [integral_of_isEmpty]
    have heu0 : eulerChar M = 0 := by
      convert (eulerChar_of_discreteTopology (X := M))
      simp [Nat.card_of_isEmpty]
    rw [heu0, Int.cast_zero]
  rcases Nat.eq_zero_or_pos r with rfl | _
  · exact integral_chernGaussBonnetDensity_zeroDim hdim
  obtain ⟨M₀, _, _, _, _, _, _, _, _, _, _, ⟨Φ⟩⟩ :=
    exists_riemannianIsometry_euclideanModel (I := I) (M := M) hdim
  have : FiniteCWType M₀ := FiniteCWType.of_isManifold (I := 𝓡 (2 * r)) M₀
  have hdim0 : Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * r))) = 2 * r :=
    finrank_euclideanSpace_fin
  have hmp := Φ.measurePreserving_riemannianVolume_euclidean hdim
  have hemb : MeasurableEmbedding Φ := Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
  have hpt : (fun x : M ↦ chernGaussBonnetDensity I M r hdim x) =
      fun x ↦ chernGaussBonnetDensity (𝓡 (2 * r)) M₀ r hdim0 (Φ x) :=
    funext fun x ↦ (chernGaussBonnetDensity_map_of_riemannianIsometry hdim hdim0 Φ x).symm
  rw [hpt, hmp.integral_comp hemb, integral_chernGaussBonnetDensity_eq_eulerChar_model hdim0,
    ← deRhamEulerChar_eq_eulerChar (𝓡 (2 * r)) M₀,
    ← deRhamEulerChar_eq_of_diffeomorph I M Φ.toDiffeomorph,
    deRhamEulerChar_eq_eulerChar I M]

/-- **Unoriented Generalized Chern–Gauss–Bonnet Theorem (de Rham Euler characteristic form)**:
for ANY closed smooth Riemannian manifold `M` of even dimension `2 * r` (without orientability or
connectedness hypotheses), `∫_M e_CGB dV = χ_dR(M)`. -/
theorem integral_chernGaussBonnetDensity_eq_deRhamEulerChar
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {r : ℕ} (hdim : Module.finrank ℝ E = 2 * r) :
    ∫ x, chernGaussBonnetDensity I M r hdim x ∂riemannianVolume I M =
      (deRhamEulerChar I M : ℝ) := by
  have : FiniteCWType M := finiteCWType_of_closedManifold I M
  rw [integral_chernGaussBonnetDensity_eq_eulerChar hdim, deRhamEulerChar_eq_eulerChar I M]

end UnorientedGaussBonnet

/-! ### 4. Concrete sphere benchmarks -/

section SphereBenchmarks

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- The unit round even sphere `S^{2r}` has topological Euler characteristic `2`. -/
theorem eulerChar_sphere_even_eq_two (r : ℕ) :
    eulerChar (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * r + 1))) 1) = 2 := by
  rw [eulerChar_sphere (E := EuclideanSpace ℝ (Fin (2 * r + 1))) (n := 2 * r)
    finrank_euclideanSpace_fin, pow_mul, neg_one_sq, one_pow]
  norm_num

/-- The unit round odd sphere `S^{2r + 1}` has topological Euler characteristic `0`. -/
theorem eulerChar_sphere_odd_eq_zero (r : ℕ) :
    eulerChar (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * r + 2))) 1) = 0 := by
  rw [eulerChar_sphere (E := EuclideanSpace ℝ (Fin (2 * r + 2))) (n := 2 * r + 1)
    finrank_euclideanSpace_fin, pow_succ, pow_mul, neg_one_sq, one_pow]
  norm_num

/-- **Even-sphere Chern–Gauss–Bonnet benchmark**: on the unit round `2r`-sphere `S^{2r}`, the
integral of `chernGaussBonnetDensity` equals `2`. -/
theorem integral_chernGaussBonnetDensity_sphere_even (r : ℕ) :
    ∫ x, chernGaussBonnetDensity (𝓡 (2 * r))
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * r + 1))) 1) r
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * r)) x
        ∂riemannianVolume (𝓡 (2 * r))
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * r + 1))) 1) = 2 := by
  rw [integral_chernGaussBonnetDensity_eq_eulerChar
      (I := 𝓡 (2 * r)) (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * r + 1))) 1)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 * r)),
    eulerChar_sphere_even_eq_two r]
  norm_num

end SphereBenchmarks

end PaperLib.Riemannian
