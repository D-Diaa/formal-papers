/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.FloerHomology.BoundaryPush
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.Geometry.Manifold.Boundary.Charts
public import TauCeti.Geometry.Manifold.Boundary.Orientation
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import TauCeti.Geometry.Manifold.Boundary.Derivative
import TauCeti.Geometry.Manifold.Flow.FlowOut
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.VectorField.Transverse

/-!
# Inward Collar Flow-Outs for Compact Smooth Manifolds with Boundary

Given a compact Hausdorff smooth `(n + 1)`-manifold `M` with boundary modelled on
`EuclideanHalfSpace (n + 1)` and a smooth topological embedding `f : M → N` with everywhere
invertible differential into a Hausdorff `σ`-compact boundaryless smooth `(n + 1)`-manifold `N`,
this module develops the smooth inward collar flow-out construction under standard Lean axioms:

## Main results

* `PaperLib.exists_inwardVectorField`: constructs a smooth complete vector field `X` on `N` whose
  pullback along `f` points strictly inward at every boundary point of `M`.
* `PaperLib.exists_neg_flow_notMem_range`: shows that flowing backwards for arbitrarily small
  negative time along an inward vector field starting from any boundary point exits `range f`.
* `PaperLib.exists_collarFlowOut_boundary`: builds an intrinsic two-sided smooth collar flow-out
  `Ψ : ℝ × ∂M → N` which is a local diffeomorphism, injective on `(-ε, ε) × ∂M`, equals `f` at
  `t = 0`, maps `(-ε, 0) × ∂M` outside `range f`, and maps `(0, ε) × ∂M` into `f '' int M`.
* `PaperLib.isOpen_collaredNeighborhood`, `PaperLib.connectedSpace_collaredNeighborhood`,
  `PaperLib.homotopyEquiv_collaredNeighborhood`: for any sub-collar radius `0 < r < ε`, proves
  that the collared neighborhood `Ω_r = range f ∪ Ψ '' ((-r, r) × ∂M)` is open in `N`, connected
  whenever `M` is connected, and homotopy equivalent to `M`.
* `PaperLib.exists_collarFlowOut_circle`: short corollary specializing to a compact connected
  smooth 2-manifold `M` with boundary diffeomorphic to `Circle` pushed into `InteriorManifold M`.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer-Verlag,
  New York, 1976, DOI:10.1007/978-1-4684-9449-5.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, New York, 2012, DOI:10.1007/978-1-4419-9982-5.
-/

noncomputable section

open Bundle Filter Function Metric Module Set TopologicalSpace Topology
open TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace PaperLib

private local instance instFinrankRealComplex : Fact (finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

/-- Pasting lemma for continuity on a cover by two closed sets. -/
private theorem continuous_of_isClosed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ)
    {f : X → Y} (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro s hs
  have h1 : IsClosed (A ∩ f ⁻¹' s) := hfA.preimage_isClosed_of_isClosed hA hs
  have h2 : IsClosed (B ∩ f ⁻¹' s) := hfB.preimage_isClosed_of_isClosed hB hs
  have heq : f ⁻¹' s = (A ∩ f ⁻¹' s) ∪ (B ∩ f ⁻¹' s) := by
    rw [← union_inter_distrib_right, hAB, univ_inter]
  rw [heq]
  exact h1.union h2

section GeneralCollarFlowOut

variable {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) N]
  [IsManifold (𝓡 (n + 1)) ∞ N] [T2Space N]

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] in
/-- Every boundary point of a manifold modelled on `EuclideanHalfSpace (n + 1)` lies in the
closure of its manifold interior. -/
private theorem mem_closure_interior_of_mem_boundary {x : M}
    (hx : x ∈ (𝓡∂ (n + 1)).boundary M) :
    x ∈ closure ((𝓡∂ (n + 1)).interior M) := by
  let e := chartAt (EuclideanHalfSpace (n + 1)) x
  have hxs : x ∈ e.source := mem_chart_source _ x
  have he0 : (e x).1 0 = 0 :=
    (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (n := n) hxs).1 hx
  rw [mem_closure_iff_nhds]
  intro U hU
  have hV : e.symm ⁻¹' U ∩ e.target ∈ 𝓝 (e x) :=
    Filter.inter_mem
      ((e.symm.continuousAt (e.map_source hxs)).preimage_mem_nhds
        (by rwa [e.left_inv hxs]))
      (e.open_target.mem_nhds (e.map_source hxs))
  obtain ⟨W, hW_nhds, hW_sub⟩ :=
    nhds_induced (Subtype.val : EuclideanHalfSpace (n + 1) → E n) (e x) ▸ hV
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW_nhds
  let w : EuclideanHalfSpace (n + 1) :=
    ⟨(e x).1 + (r / 2) • EuclideanSpace.single 0 1, by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one, he0, zero_add]
      linarith⟩
  have hw_dist : w.1 ∈ ball (e x).1 r := by
    rw [mem_ball_iff_norm]
    have hsub : w.1 - (e x).1 = (r / 2) • EuclideanSpace.single 0 1 := by
      simp [w]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
      PiLp.norm_single, norm_one, mul_one]
    linarith
  have hw := hW_sub (hball hw_dist)
  refine ⟨e.symm w, hw.1, ?_⟩
  have hsrc : e.symm w ∈ e.source := e.map_target hw.2
  change (𝓡∂ (n + 1)).IsInteriorPoint (e.symm w)
  rw [ModelWithCorners.isInteriorPoint_euclideanHalfSpace_iff hsrc, e.right_inv hw.2]
  simp only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ↓reduceIte,
    smul_eq_mul, mul_one, he0, zero_add]
  linarith

omit [T2Space M] [T2Space N] in
/-- A smooth map `f : M → N` with invertible differential everywhere maps the manifold interior
`int M` onto an open subset of `N`. -/
private theorem isOpen_image_interior_of_isInvertible_mfderiv {f : M → N}
    (hf_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ f)
    (hf_inv : ∀ y, (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f y).IsInvertible) :
    IsOpen (f '' (𝓡∂ (n + 1)).interior M) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  have hInt_open : IsOpen ((𝓡∂ (n + 1)).interior M) :=
    (𝓡∂ (n + 1)).isOpen_interior (n := 1) one_ne_zero
  have hloc : IsLocalDiffeomorphOn (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ f ((𝓡∂ (n + 1)).interior M) := by
    intro y
    obtain ⟨L, hL⟩ := hf_inv y.1
    exact isLocalDiffeomorphAt_of_mfderiv_eq hf_cd.contMDiffOn hInt_open y.2 y.2 (by simp) hL
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨y, hy, rfl⟩
  have hmap : Filter.map f (𝓝 y) = 𝓝 (f y) := hloc.isLocalHomeomorphOn.map_nhds_eq hy
  rw [← hmap]
  exact Filter.image_mem_map (hInt_open.mem_nhds hy)

omit [T2Space M] in
/-- Smooth compactly supported complete vector field `X` on a Hausdorff `σ`-compact boundaryless
`(n + 1)`-manifold `N` whose pullback along a smooth embedding `f : M → N` with everywhere
invertible differential points strictly inward at every boundary point of the compact manifold `M`.
-/
public theorem exists_inwardVectorField [CompactSpace M] [SigmaCompactSpace N]
    {f : M → N}
    (hf_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ f) (hf_emb : IsEmbedding f)
    (hf_inv : ∀ y, (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f y).IsInvertible) :
    ∃ (X : (z : N) → TangentSpace (𝓡 (n + 1)) z),
      ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (T% X) ∧
      IsCompleteVectorField X ∧
      ∀ x : M, x ∈ (𝓡∂ (n + 1)).boundary M →
        IsOutwardPointing (n := n) x
          (-((hf_inv x).choose.symm (X (f x)))) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  let _ : IsManifold (𝓡 (n + 1)) 1 N := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  let B : Set M := (𝓡∂ (n + 1)).boundary M
  have hB_closed : IsClosed B := (𝓡∂ (n + 1)).isClosed_boundary one_ne_zero
  have hB_compact : IsCompact B := hB_closed.isCompact
  let fB : Set N := f '' B
  have hfB_compact : IsCompact fB := hB_compact.image hf_cd.continuous
  have hfB_closed : IsClosed fB := hfB_compact.isClosed
  let dfEquiv : ∀ y : M, TangentSpace (𝓡∂ (n + 1)) y ≃L[ℝ] TangentSpace (𝓡 (n + 1)) (f y) :=
    fun y => (hf_inv y).choose
  have hdfEquiv : ∀ y : M,
      (dfEquiv y : TangentSpace (𝓡∂ (n + 1)) y →L[ℝ] TangentSpace (𝓡 (n + 1)) (f y)) =
        mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f y := fun y => (hf_inv y).choose_spec
  let t : (z : N) → Set (TangentSpace (𝓡 (n + 1)) z) := fun z =>
    {v | ∀ y ∈ B, f y = z → IsOutwardPointing (n := n) y (-(dfEquiv y).symm v)}
  have ht : ∀ z, Convex ℝ (t z) := by
    intro z v hv w hw a b ha hb hab y hyB hyz
    subst hyz
    have hv' := hv y hyB rfl
    have hw' := hw y hyB rfl
    have hlin : -((dfEquiv y).symm (a • v + b • w)) =
        a • (-((dfEquiv y).symm v)) + b • (-((dfEquiv y).symm w)) := by
      rw [map_add, map_smul, map_smul, neg_add, smul_neg, smul_neg]
    rw [hlin]
    exact IsOutwardPointing.convex (n := n) y hv' hw' ha hb hab
  have hloc : ∀ z₀ : N, ∃ U ∈ 𝓝 z₀,
      ∃ s_loc : (z : N) → TangentSpace (𝓡 (n + 1)) z,
        ContMDiffOn (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (T% s_loc) U ∧
        ∀ z ∈ U, s_loc z ∈ t z := by
    intro z₀
    by_cases hz₀ : z₀ ∈ fB
    · obtain ⟨x₀, hx₀B, rfl⟩ := hz₀
      set eM := trivializationAt (E n) (TangentSpace (𝓡∂ (n + 1))) x₀
      set eI := trivializationAt (E n) (TangentSpace (𝓡 (n + 1))) (f x₀)
      have hx₀M : x₀ ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
      have hx₀I : f x₀ ∈ eI.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f x₀)
      let v₀M : TangentSpace (𝓡∂ (n + 1)) x₀ :=
        (eM.continuousLinearEquivAt ℝ x₀ hx₀M).symm (EuclideanSpace.single 0 1)
      let v₀I : TangentSpace (𝓡 (n + 1)) (f x₀) := dfEquiv x₀ v₀M
      let w₀ : E n := (eI ⟨f x₀, v₀I⟩).2
      obtain ⟨U₀, hU₀, hsm⟩ := FiberBundle.exists_contMDiffOn_extend
        (M := N) (V := TangentSpace (𝓡 (n + 1))) (k := ∞) (x₀ := f x₀)
        (𝓡 (n + 1)) (E n) v₀I
      let s_loc : (z : N) → TangentSpace (𝓡 (n + 1)) z :=
        FiberBundle.extend (E n) (E := TangentSpace (𝓡 (n + 1))) (x := f x₀) v₀I
      let c : M → E n →L[ℝ] E n :=
        inTangentCoordinates (𝓡∂ (n + 1)) (𝓡 (n + 1)) id f
          (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f) x₀
      have hc_cont : ContinuousAt c x₀ :=
        (((hf_cd x₀).of_le (m := 1) (by simp)).mfderiv_const (m := 0) (by simp)).continuousAt
      let T0 : E n ≃L[ℝ] E n :=
        ((eM.continuousLinearEquivAt ℝ x₀ hx₀M).symm.trans (dfEquiv x₀)).trans
          (eI.continuousLinearEquivAt ℝ (f x₀) hx₀I)
      have hc0 : c x₀ = (T0 : E n →L[ℝ] E n) := by
        simp only [c, inTangentCoordinates, id]
        rw [ContinuousLinearMap.inCoordinates_eq hx₀M hx₀I]
        ext u
        simp [T0, ← hdfEquiv x₀, eM, eI]
      have hinv_cont : ∀ᶠ y in 𝓝 x₀, ∃ L : E n ≃L[ℝ] E n, (L : E n →L[ℝ] E n) = c y ∧
          0 < (L.symm w₀) 0 := by
        let uT0 : (E n →L[ℝ] E n)ˣ :=
          ⟨(T0 : E n →L[ℝ] E n), (T0.symm : E n →L[ℝ] E n),
            by ext u : 1; exact T0.apply_symm_apply u,
            by ext u : 1; exact T0.symm_apply_apply u⟩
        have hT0u : IsUnit (c x₀) := by
          rw [hc0]
          exact ⟨uT0, rfl⟩
        have hunit : ∀ᶠ y in 𝓝 x₀, IsUnit (c y) :=
          hc_cont.eventually (Units.isOpen.mem_nhds hT0u)
        have hring : ContinuousAt (fun L : E n →L[ℝ] E n => Ring.inverse L) (c x₀) := by
          rw [hc0]
          exact NormedRing.inverse_continuousAt uT0
        have hval0 : (Ring.inverse (c x₀) w₀) 0 = 1 := by
          have hinv0 : Ring.inverse (c x₀) = (T0.symm : E n →L[ℝ] E n) := by
            rw [hc0]
            exact Ring.inverse_unit uT0
          rw [hinv0]
          have hw0_eq : w₀ = T0 (EuclideanSpace.single 0 1) := by
            simp only [w₀, v₀I, v₀M, T0, ContinuousLinearEquiv.trans_apply]
            exact (congrFun (eI.continuousLinearEquivAt_apply ℝ (f x₀) hx₀I) _).symm
          rw [hw0_eq]
          have hcancel : (T0.symm : E n →L[ℝ] E n) (T0 (EuclideanSpace.single 0 1)) =
              EuclideanSpace.single 0 1 := T0.symm_apply_apply _
          rw [hcancel]
          simp
        have hpos_ev : ∀ᶠ y in 𝓝 x₀, 0 < (Ring.inverse (c y) w₀) 0 := by
          have hcont_eval : ContinuousAt (fun y : M => (Ring.inverse (c y) w₀) 0) x₀ := by
            have h1 : ContinuousAt (fun y : M => Ring.inverse (c y)) x₀ := hring.comp hc_cont
            have h2 : ContinuousAt (fun y : M => Ring.inverse (c y) w₀) x₀ :=
              (ContinuousLinearMap.apply ℝ (E n) w₀).continuous.continuousAt.comp h1
            exact (EuclideanSpace.proj (0 : Fin (n + 1))).continuous.continuousAt.comp h2
          exact hcont_eval.eventually (lt_mem_nhds (by linarith [hval0]))
        filter_upwards [hunit, hpos_ev] with y hyu hypos
        obtain ⟨u, hu⟩ := hyu
        let L : E n ≃L[ℝ] E n :=
          { toLinearMap := (u : E n →L[ℝ] E n).toLinearMap
            invFun := (u.inv : E n →L[ℝ] E n)
            left_inv := fun x => congrFun (congrArg DFunLike.coe u.inv_mul) x
            right_inv := fun x => congrFun (congrArg DFunLike.coe u.mul_inv) x
            continuous_toFun := u.val.continuous
            continuous_invFun := u.inv.continuous }
        refine ⟨L, hu, ?_⟩
        have hinv_eq : Ring.inverse (c y) = (L.symm : E n →L[ℝ] E n) := by
          rw [← hu]
          exact Ring.inverse_unit u
        simpa [hinv_eq] using hypos
      have hbase_M : ∀ᶠ y in 𝓝 x₀, y ∈ eM.baseSet := eM.open_baseSet.mem_nhds hx₀M
      have hbase_I : ∀ᶠ y in 𝓝 x₀, f y ∈ eI.baseSet :=
        hf_cd.continuous.continuousAt.preimage_mem_nhds (eI.open_baseSet.mem_nhds hx₀I)
      have hchart_M : ∀ᶠ y in 𝓝 x₀, y ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source :=
        (isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀)
      obtain ⟨V, hV, hV_open, hx₀V⟩ := eventually_nhds_iff.1
        (hinv_cont.and (hbase_M.and (hbase_I.and hchart_M)))
      obtain ⟨W, hW_open, hWV⟩ := hf_emb.isInducing.isOpen_iff.1 hV_open
      have hfW : f x₀ ∈ W := by
        have : x₀ ∈ f ⁻¹' W := by rw [hWV]; exact hx₀V
        exact this
      refine ⟨U₀ ∩ W, Filter.inter_mem hU₀ (hW_open.mem_nhds hfW), s_loc,
        hsm.mono inter_subset_left, fun z hz y hyB hyz => ?_⟩
      have hyV : y ∈ V := by
        rw [← hWV]
        change f y ∈ W
        rw [hyz]
        exact hz.2
      obtain ⟨⟨L, hLc, hLpos⟩, hyM, hyI, hych⟩ := hV y hyV
      have hyz' : f y ∈ eI.baseSet := hyI
      have hs_coord : (eI ⟨f y, s_loc (f y)⟩).2 = w₀ := by
        simp only [s_loc, FiberBundle.extend]
        rw [eI.apply_mk_symm hyz']
      have hT_eq : (eI.continuousLinearEquivAt ℝ (f y) hyI).toContinuousLinearMap.comp
          ((dfEquiv y).toContinuousLinearMap.comp
            (eM.continuousLinearEquivAt ℝ y hyM).symm.toContinuousLinearMap) =
          (L : E n →L[ℝ] E n) := by
        rw [hLc]
        simp only [c, inTangentCoordinates, id]
        rw [ContinuousLinearMap.inCoordinates_eq hyM hyI]
        ext u
        simp [hdfEquiv y, eM, eI]
      have hvec : (eM.continuousLinearEquivAt ℝ y hyM) ((dfEquiv y).symm (s_loc (f y))) =
          L.symm w₀ := by
        apply L.injective
        rw [L.apply_symm_apply]
        have h1 : (eI.continuousLinearEquivAt ℝ (f y) hyI) (s_loc (f y)) = w₀ := by
          rw [eI.continuousLinearEquivAt_apply ℝ (f y) hyI]
          exact hs_coord
        rw [← h1]
        have h2 := congrArg (fun A : E n →L[ℝ] E n =>
          A ((eM.continuousLinearEquivAt ℝ y hyM) ((dfEquiv y).symm (s_loc (f y))))) hT_eq
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply] using
            h2.symm
      rw [← hyz, isOutwardPointing_iff_tangentCoordChange (n := n) hyB hych]
      let vy : E n := (dfEquiv y).symm (s_loc (f y))
      have htriv : tangentCoordChange (𝓡∂ (n + 1)) y x₀ y (-vy) =
          -(eM.continuousLinearEquivAt ℝ y hyM vy) := by
        rw [map_neg]
        rfl
      change (tangentCoordChange (𝓡∂ (n + 1)) y x₀ y (-vy)) 0 < 0
      rw [htriv, hvec]
      change -(L.symm w₀) 0 < 0
      linarith
    · refine ⟨fBᶜ, hfB_closed.isOpen_compl.mem_nhds hz₀,
        (fun _ => 0 : (z : N) → TangentSpace (𝓡 (n + 1)) z),
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 (n + 1)))).contMDiffOn,
        fun z hz y hyB hyz => (hz ⟨y, hyB, hyz⟩).elim⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (𝓡 (n + 1)) (TangentSpace (𝓡 (n + 1))) t ht hloc
  obtain ⟨ρ, hρ_cd, hρ_one, hρ_supp, -, -⟩ :=
    hfB_compact.exists_contMDiff_one_nhds_tsupport_subset (𝓡 (n + 1)) isOpen_univ (subset_univ _)
  let X : (z : N) → TangentSpace (𝓡 (n + 1)) z := fun z => ρ z • s z
  have hX_cd : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (T% X) := hρ_cd.smul_section s.contMDiff
  have hX_comp : IsCompleteVectorField X :=
    isCompleteVectorField_of_isCompact_of_eq_zero_off (hX_cd.of_le (by simp)) hρ_supp fun z hz => by
      simp [X, image_eq_zero_of_notMem_tsupport hz]
  refine ⟨X, hX_cd, hX_comp, fun x hxB => ?_⟩
  have hρx : ρ (f x) = 1 :=
    (eventually_nhdsSet_iff_forall.1 hρ_one (f x) ⟨x, hxB, rfl⟩).self_of_nhds
  have hXx : X (f x) = s (f x) := by simp [X, hρx]
  rw [hXx]
  exact hs (f x) x hxB rfl

omit [T2Space M] in
/-- Local half-space derivative argument: flowing backwards (`t < 0` small) along an inward
vector field starting from a boundary point `x₀ ∈ ∂M` immediately leaves `range f`. -/
public theorem exists_neg_flow_notMem_range {f : M → N}
    (hf_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ f) (hf_emb : IsEmbedding f)
    (hf_inv : ∀ y, (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f y).IsInvertible)
    {X : (z : N) → TangentSpace (𝓡 (n + 1)) z}
    (hX_cd : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞ (T% X))
    (hX_comp : IsCompleteVectorField X)
    {x₀ : M} (hx₀B : x₀ ∈ (𝓡∂ (n + 1)).boundary M)
    (hX_in : IsOutwardPointing (n := n) x₀ (-((hf_inv x₀).choose.symm (X (f x₀)))))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo (-δ) 0, globalFlow X (hX_cd.of_le (by simp)) hX_comp t (f x₀) ∉ range f := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  let _ : IsManifold (𝓡 (n + 1)) 1 N := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  set ψ := globalFlow X (hX_cd.of_le (by simp)) hX_comp
  set L : E n ≃L[ℝ] E n := (hf_inv x₀).choose
  have hL : (L : E n →L[ℝ] E n) = mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f x₀ := (hf_inv x₀).choose_spec
  set v : E n := L.symm (X (f x₀))
  have hv0 : 0 < v 0 := by
    have hneg := hX_in.coordinate_deriv_neg
    rw [mfderiv_extChartAt_self] at hneg
    change (-v) 0 < 0 at hneg
    simpa using hneg
  set g : E n → E n := writtenInExtChartAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) x₀ f
  set u₀ : E n := extChartAt (𝓡∂ (n + 1)) x₀ x₀
  have hu₀0 : u₀ 0 = 0 := by
    have h := (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (n := n)
      (mem_chart_source _ x₀)).1 hx₀B
    simpa [u₀, extChartAt_coe] using h
  have hg_deriv : HasFDerivWithinAt g (L : E n →L[ℝ] E n) (range (𝓡∂ (n + 1))) u₀ := by
    have hd := ((hf_cd x₀).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [← hL] at hd
    exact hd.2
  set c : ℝ → E n := fun t => extChartAt (𝓡 (n + 1)) (f x₀) (ψ t (f x₀))
  have hψ0 : ψ.toFun 0 (f x₀) = f x₀ := ψ.map_zero_apply (f x₀)
  have hc0 : c 0 = g u₀ := by
    simp only [c, g, u₀, hψ0, writtenInExtChartAt, Function.comp_apply,
      (extChartAt (𝓡∂ (n + 1)) x₀).left_inv (mem_extChartAt_source x₀)]
  have hc_fderiv :
      HasFDerivAt c (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (L v)) 0 := by
    have hcurve : IsMIntegralCurve (fun t => ψ t (f x₀)) X :=
      isMIntegralCurve_globalFlow _ hX_comp (f x₀)
    have hfd := (hcurve 0).2
    have hfun : writtenInExtChartAt 𝓘(ℝ) (𝓡 (n + 1)) 0 (fun t => ψ t (f x₀)) = c := by
      ext t i
      simp [writtenInExtChartAt, c, hψ0]
    have hvec_eq : X (ψ.toFun 0 (f x₀)) = L v := by
      rw [hψ0]
      exact (L.apply_symm_apply _).symm
    have h0 : (extChartAt 𝓘(ℝ) (0 : ℝ)) 0 = 0 := by simp
    rw [hfun, modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ, h0] at hfd
    have hderiv : HasDerivAt c (L v) 0 := by
      have hd := hfd.hasDerivAt
      refine Eq.subst (motive := fun y => HasDerivAt c y 0) ?_ hd
      change (1 : ℝ) • X (ψ.toFun 0 (f x₀)) = L v
      rw [one_smul, hvec_eq]
    exact hderiv.hasFDerivAt
  set K : ℝ := max ‖(L.symm : E n →L[ℝ] E n)‖ 1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set Mc : ℝ := ‖L v‖ + 1
  have hMcpos : 0 < Mc := by positivity
  set ε : ℝ := min (1 / (4 * K)) (v 0 / (8 * K ^ 2 * Mc))
  have hεpos : 0 < ε := lt_min (by positivity) (by positivity)
  set εc : ℝ := min (v 0 / (4 * K)) 1
  have hεcpos : 0 < εc := lt_min (by positivity) zero_lt_one
  have hg_o : ∀ᶠ u in 𝓝[range (𝓡∂ (n + 1))] u₀, ‖g u - g u₀ - L (u - u₀)‖ ≤ ε * ‖u - u₀‖ := by
    have h := hg_deriv.isLittleO.bound hεpos
    filter_upwards [h] with u hu
    simpa using hu
  have hc_o : ∀ᶠ t in 𝓝 (0 : ℝ), ‖c t - c 0 - t • L v‖ ≤ εc * |t| := by
    have h := hc_fderiv.isLittleO.bound hεcpos
    filter_upwards [h] with t ht
    simpa [Real.norm_eq_abs, sub_zero] using ht
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhdsWithin_iff.1 hg_o
  have hchart_nhd :
      extChartAt (𝓡∂ (n + 1)) x₀ ⁻¹' ball u₀ r₁ ∩ (extChartAt (𝓡∂ (n + 1)) x₀).source ∈ 𝓝 x₀ :=
    Filter.inter_mem
      ((continuousAt_extChartAt (I := 𝓡∂ (n + 1)) x₀).preimage_mem_nhds (ball_mem_nhds u₀ hr₁))
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  obtain ⟨V, hV_sub, hV_open, hx₀V⟩ := mem_nhds_iff.1 hchart_nhd
  obtain ⟨W, hW_open, hWV⟩ := hf_emb.isInducing.isOpen_iff.1 hV_open
  have hW_mem : f x₀ ∈ W := by
    have : x₀ ∈ f ⁻¹' W := by rw [hWV]; exact hx₀V
    exact this
  have hW_ev : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t (f x₀) ∈ W := by
    have hcont : ContinuousAt (fun t => ψ t (f x₀)) 0 :=
      (ψ.continuous continuous_id continuous_const).continuousAt
    exact hcont.preimage_mem_nhds (by simpa [hψ0] using hW_open.mem_nhds hW_mem)
  have hev_all := (hc_o.and hW_ev).and (Ioo_mem_nhds (neg_lt_zero.2 hδ) hδ)
  obtain ⟨η, hηpos, hη⟩ := Metric.mem_nhds_iff.1 hev_all
  let t₀ : ℝ := -(η / 2)
  have ht₀_mem : t₀ ∈ ball (0 : ℝ) η := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
    linarith
  obtain ⟨⟨hct₀, hWt₀⟩, ht₀δ⟩ := hη ht₀_mem
  have ht₀_neg : t₀ < 0 := by dsimp only [t₀]; linarith
  have habs_t₀ : |t₀| = -t₀ := abs_of_neg ht₀_neg
  refine ⟨t₀, ⟨ht₀δ.1, ht₀_neg⟩, ?_⟩
  rintro ⟨y, hy⟩
  have hyV : y ∈ V := by
    rw [← hWV]
    change f y ∈ W
    rw [hy]
    exact hWt₀
  have hy_ball : extChartAt (𝓡∂ (n + 1)) x₀ y ∈ ball u₀ r₁ := (hV_sub hyV).1
  have hy_src : y ∈ (extChartAt (𝓡∂ (n + 1)) x₀).source := (hV_sub hyV).2
  set u : E n := extChartAt (𝓡∂ (n + 1)) x₀ y
  have hu_rg : u ∈ range (𝓡∂ (n + 1)) := (extChartAt (𝓡∂ (n + 1)) x₀).map_source hy_src |> fun h =>
    ((extChartAt_target (I := 𝓡∂ (n + 1)) x₀).subset h).2
  have hu0_nonneg : 0 ≤ u 0 := by
    rwa [range_modelWithCornersEuclideanHalfSpace] at hu_rg
  have hgu : g u = c t₀ := by
    simp only [g, u, c, writtenInExtChartAt, Function.comp_apply,
      (extChartAt (𝓡∂ (n + 1)) x₀).left_inv hy_src, hy]
  have hgo : ‖g u - g u₀ - L (u - u₀)‖ ≤ ε * ‖u - u₀‖ := hr₁_sub ⟨hy_ball, hu_rg⟩
  rw [hgu, ← hc0] at hgo
  have hLsymm_le : ‖(L.symm : E n →L[ℝ] E n)‖ ≤ K := le_max_left _ _
  have hdiff_norm : ‖(u - u₀) - L.symm (c t₀ - c 0)‖ ≤ K * ε * ‖u - u₀‖ := by
    have h1 : (u - u₀) - L.symm (c t₀ - c 0) = -L.symm (c t₀ - c 0 - L (u - u₀)) := by
      simp [map_sub, L.symm_apply_apply]
    rw [h1, norm_neg]
    calc ‖L.symm (c t₀ - c 0 - L (u - u₀))‖
        ≤ ‖(L.symm : E n →L[ℝ] E n)‖ * ‖c t₀ - c 0 - L (u - u₀)‖ :=
          (L.symm : E n →L[ℝ] E n).le_opNorm _
      _ ≤ K * (ε * ‖u - u₀‖) := mul_le_mul hLsymm_le hgo (norm_nonneg _) hKpos.le
      _ = K * ε * ‖u - u₀‖ := by ring
  have hKε : K * ε ≤ 1 / 4 := by
    have h1 : ε ≤ 1 / (4 * K) := min_le_left _ _
    calc K * ε ≤ K * (1 / (4 * K)) := mul_le_mul_of_nonneg_left h1 hKpos.le
      _ = 1 / 4 := by field_simp [hKpos.ne']
  have hKε2 : K * ε ≤ v 0 / (8 * K * Mc) := by
    have h1 : ε ≤ v 0 / (8 * K ^ 2 * Mc) := min_le_right _ _
    calc K * ε ≤ K * (v 0 / (8 * K ^ 2 * Mc)) := mul_le_mul_of_nonneg_left h1 hKpos.le
      _ = v 0 / (8 * K * Mc) := by field_simp [hKpos.ne', hMcpos.ne']
  have hc_bound : ‖c t₀ - c 0‖ ≤ Mc * |t₀| := by
    have htri : ‖c t₀ - c 0‖ ≤ ‖c t₀ - c 0 - t₀ • L v‖ + ‖t₀ • L v‖ := by
      simpa using norm_add_le (c t₀ - c 0 - t₀ • L v) (t₀ • L v)
    rw [norm_smul, Real.norm_eq_abs] at htri
    have hεc1 : εc ≤ 1 := min_le_right _ _
    have hle1 : εc * |t₀| ≤ 1 * |t₀| := mul_le_mul_of_nonneg_right hεc1 (abs_nonneg _)
    dsimp only [Mc]
    linarith
  have hu_bound : ‖u - u₀‖ ≤ 2 * K * Mc * |t₀| := by
    have htri : ‖u - u₀‖ ≤ ‖(u - u₀) - L.symm (c t₀ - c 0)‖ + ‖L.symm (c t₀ - c 0)‖ := by
      simpa using norm_add_le ((u - u₀) - L.symm (c t₀ - c 0)) (L.symm (c t₀ - c 0))
    have hLsc : ‖L.symm (c t₀ - c 0)‖ ≤ K * (Mc * |t₀|) :=
      ((L.symm : E n →L[ℝ] E n).le_opNorm _).trans
        (mul_le_mul hLsymm_le hc_bound (norm_nonneg _) hKpos.le)
    have h14 : K * ε * ‖u - u₀‖ ≤ (1 / 4) * ‖u - u₀‖ :=
      mul_le_mul_of_nonneg_right hKε (norm_nonneg _)
    have h34 : (3 / 4) * ‖u - u₀‖ ≤ K * Mc * |t₀| := by linarith
    have hnonneg : 0 ≤ K * Mc * |t₀| := by positivity
    linarith
  have hterm1 : ‖(u - u₀) - L.symm (c t₀ - c 0)‖ ≤ (v 0 / 4) * |t₀| := by
    calc ‖(u - u₀) - L.symm (c t₀ - c 0)‖
        ≤ K * ε * ‖u - u₀‖ := hdiff_norm
      _ ≤ (v 0 / (8 * K * Mc)) * (2 * K * Mc * |t₀|) :=
          mul_le_mul hKε2 hu_bound (norm_nonneg _) (by positivity)
      _ = (v 0 / 4) * |t₀| := by field_simp [hKpos.ne', hMcpos.ne']; ring
  have hterm2 : ‖L.symm (c t₀ - c 0) - t₀ • v‖ ≤ (v 0 / 4) * |t₀| := by
    have h1 : L.symm (c t₀ - c 0) - t₀ • v = L.symm (c t₀ - c 0 - t₀ • L v) := by
      simp [map_sub, map_smul, L.symm_apply_apply]
    rw [h1]
    have hεc2 : εc ≤ v 0 / (4 * K) := min_le_left _ _
    calc ‖L.symm (c t₀ - c 0 - t₀ • L v)‖
        ≤ ‖(L.symm : E n →L[ℝ] E n)‖ * ‖c t₀ - c 0 - t₀ • L v‖ :=
          (L.symm : E n →L[ℝ] E n).le_opNorm _
      _ ≤ K * (εc * |t₀|) := mul_le_mul hLsymm_le hct₀ (norm_nonneg _) hKpos.le
      _ ≤ K * ((v 0 / (4 * K)) * |t₀|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hεc2 (abs_nonneg _)) hKpos.le
      _ = (v 0 / 4) * |t₀| := by field_simp [hKpos.ne']
  have htot : ‖(u - u₀) - t₀ • v‖ ≤ (v 0 / 2) * |t₀| := by
    have htri : ‖(u - u₀) - t₀ • v‖ ≤
        ‖(u - u₀) - L.symm (c t₀ - c 0)‖ + ‖L.symm (c t₀ - c 0) - t₀ • v‖ := by
      simpa using norm_add_le ((u - u₀) - L.symm (c t₀ - c 0)) (L.symm (c t₀ - c 0) - t₀ • v)
    linarith
  have hcoord : |((u - u₀) - t₀ • v) 0| ≤ (v 0 / 2) * |t₀| := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le ((u - u₀) - t₀ • v) (0 : Fin (n + 1))).trans htot
  have hcoord_eval : ((u - u₀) - t₀ • v) 0 = u 0 - t₀ * v 0 := by
    simp [hu₀0, smul_eq_mul]
  rw [hcoord_eval, abs_le, habs_t₀] at hcoord
  have hprod_neg : t₀ * v 0 < 0 := mul_neg_of_neg_of_pos ht₀_neg hv0
  linarith

omit [T2Space M] in
/-- Intrinsic two-sided smooth collar flow-out of a compact smooth `(n + 1)`-manifold `M` with
boundary embedded into a Hausdorff `σ`-compact boundaryless `(n + 1)`-manifold `N`: produces a
radius `ε > 0` and a smooth local diffeomorphism `Ψ : ℝ × ∂M → N` which is injective on
`(-ε, ε) × ∂M`, restricts to `f` at `t = 0`, maps `(-ε, 0) × ∂M` outside `range f`, and maps
`(0, ε) × ∂M` into `f '' int M`. -/
public theorem exists_collarFlowOut_boundary [CompactSpace M] [SigmaCompactSpace N]
    {f : M → N}
    (hf_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ f) (hf_emb : IsEmbedding f)
    (hf_inv : ∀ y, (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f y).IsInvertible) :
    ∃ (ε : ℝ) (_ : 0 < ε) (Ψ : ℝ × ↥((𝓡∂ (n + 1)).boundary M) → N),
      IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ Ψ ∧
      InjOn Ψ (Ioo (-ε) ε ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M))) ∧
      (∀ b : ↥((𝓡∂ (n + 1)).boundary M), Ψ (0, b) = f b.1) ∧
      (∀ t ∈ Ioo (-ε) 0, ∀ b : ↥((𝓡∂ (n + 1)).boundary M), Ψ (t, b) ∉ range f) ∧
      (∀ t ∈ Ioo 0 ε, ∀ b : ↥((𝓡∂ (n + 1)).boundary M),
        Ψ (t, b) ∈ f '' (𝓡∂ (n + 1)).interior M) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  let _ : IsManifold (𝓡 (n + 1)) 1 N := IsManifold.of_le (n := ∞) (m := 1) (by simp)
  let _ : IsManifold (𝓡 n) ∞ ((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  let _ : IsManifold (𝓡 n) 1 ((𝓡∂ (n + 1)).boundary M) := isManifold_boundary M
  have hB_closed : IsClosed ((𝓡∂ (n + 1)).boundary M) :=
    (𝓡∂ (n + 1)).isClosed_boundary one_ne_zero
  let _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary M) :=
    isCompact_iff_compactSpace.1 hB_closed.isCompact
  obtain ⟨X, hX_cd, hX_comp, hX_in⟩ := exists_inwardVectorField hf_cd hf_emb hf_inv
  let ι : ↥((𝓡∂ (n + 1)).boundary M) → N := fun b => f b.1
  have hval_cd : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞
      (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) :=
    (isSmoothEmbedding_subtypeVal_boundary (n := n) (k := ∞) M).contMDiff
  have hι_cd : ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ ι := hf_cd.comp hval_cd
  have hι_mfderiv : ∀ b : ↥((𝓡∂ (n + 1)).boundary M),
      mfderiv (𝓡 n) (𝓡 (n + 1)) ι b =
        (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f b.1).comp
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) b) :=
    fun b => by
      have h1 : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) f b.1 :=
        (hf_cd _).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt (𝓡 n) (𝓡∂ (n + 1))
          (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) b :=
        (hval_cd _).mdifferentiableAt (by simp)
      change mfderiv (𝓡 n) (𝓡 (n + 1)) (f ∘ Subtype.val) b = _
      rw [mfderiv_comp b h1 h2]
  have himm : ∀ b : ↥((𝓡∂ (n + 1)).boundary M),
      Injective (mfderiv (𝓡 n) (𝓡 (n + 1)) ι b) := fun b => by
    rw [hι_mfderiv b]
    have hinj1 : Injective (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f b.1) := by
      rw [← (hf_inv b.1).choose_spec]
      exact (hf_inv b.1).choose.injective
    have hinj2 : Injective
        (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) b) := by
      rw [mfderiv_subtypeVal_boundary (n := n) b]
      intro u v huv
      let u' : EuclideanSpace ℝ (Fin n) := u
      let v' : EuclideanSpace ℝ (Fin n) := v
      have hproj : euclideanHalfSpaceBoundaryProj n (euclideanHalfSpaceBoundaryParam n u') =
          euclideanHalfSpaceBoundaryProj n (euclideanHalfSpaceBoundaryParam n v') :=
        congrArg (euclideanHalfSpaceBoundaryProj n) huv
      rw [euclideanHalfSpaceBoundaryProj_param, euclideanHalfSpaceBoundaryProj_param] at hproj
      exact hproj
    exact hinj1.comp hinj2
  have htr : IsTransverseAlong (𝓡 n) X ι := by
    rw [isTransverseAlong_iff]
    intro b hz
    obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hz
    rw [hι_mfderiv b] at hw
    set Lb : E n ≃L[ℝ] E n := (hf_inv b.1).choose
    have hLb : (Lb : E n →L[ℝ] E n) = mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f b.1 :=
      (hf_inv b.1).choose_spec
    let xb : E n := X (f b.1)
    let ub : E n := Lb.symm xb
    let w' : EuclideanSpace ℝ (Fin n) := w
    have hinv_eq : ub = euclideanHalfSpaceBoundaryParam n w' := by
      apply Lb.injective
      dsimp only [ub]
      rw [Lb.apply_symm_apply]
      have hbd :
          (mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Subtype.val : ↥((𝓡∂ (n + 1)).boundary M) → M) b) w' =
            euclideanHalfSpaceBoundaryParam n w' :=
        congrArg (fun T => T w') (mfderiv_subtypeVal_boundary (n := n) b)
      have hw1 : (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f b.1)
          (euclideanHalfSpaceBoundaryParam n w') = xb := by
        rw [← hbd]
        exact hw
      have hw2 : (Lb : E n →L[ℝ] E n) (euclideanHalfSpaceBoundaryParam n w') =
          (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f b.1) (euclideanHalfSpaceBoundaryParam n w') :=
        congrArg (fun T : E n →L[ℝ] E n => T (euclideanHalfSpaceBoundaryParam n w')) hLb
      exact (hw2.trans hw1).symm
    have hzero : ub 0 = 0 := by
      rw [hinv_eq]
      exact euclideanHalfSpaceBoundaryParam_apply_zero (n := n) w'
    have hneg := (hX_in b.1 b.2).coordinate_deriv_neg
    rw [mfderiv_extChartAt_self] at hneg
    change (-ub) 0 < 0 at hneg
    simp [hzero] at hneg
  let Ψ : ℝ × ↥((𝓡∂ (n + 1)).boundary M) → N :=
    fun p => globalFlow X (hX_cd.of_le (by simp)) hX_comp p.1 (ι p.2)
  have hΨ_loc : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ Ψ :=
    isLocalDiffeomorph_globalFlow_comp hX_comp le_top hX_cd hι_cd himm htr
      (by simp)
  have hΨ_zero : ∀ b : ↥((𝓡∂ (n + 1)).boundary M), Ψ (0, b) = f b.1 := fun b => by
    simp [Ψ, ι]
  have hΨ_inj0 : InjOn Ψ (({0} : Set ℝ) ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M))) := by
    rintro ⟨t₁, b₁⟩ ⟨ht₁, -⟩ ⟨t₂, b₂⟩ ⟨ht₂, -⟩ hEq
    rw [mem_singleton_iff] at ht₁ ht₂
    subst ht₁; subst ht₂
    rw [hΨ_zero, hΨ_zero] at hEq
    exact Prod.ext rfl (Subtype.ext (hf_emb.injective hEq))
  obtain ⟨U, hU_open, hKU, hU_inj, -⟩ :=
    hΨ_inj0.exists_isOpen_superset_isLocalDiffeomorphOn
      (isCompact_singleton.prod isCompact_univ) (fun p _ => hΨ_loc p)
  obtain ⟨V, W, hV_open, hW_open, h0V, hunivW, hVWU⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU_open hKU
  obtain ⟨ε, hεpos, hεV⟩ := Metric.isOpen_iff.1 hV_open 0 (h0V rfl)
  have hIoo_sub : Ioo (-ε) ε ⊆ V := fun t ht => by
    apply hεV
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    exact ht
  have hΨ_inj : InjOn Ψ (Ioo (-ε) ε ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M))) :=
    hU_inj.mono (fun p hp => hVWU ⟨hIoo_sub hp.1, hunivW (mem_univ p.2)⟩)
  -- Side identification on `(-ε, 0) × ∂M` and `(0, ε) × ∂M` without requiring `∂M` connected.
  let U₀ : Set N := f '' (𝓡∂ (n + 1)).interior M
  have hU₀_open : IsOpen U₀ := isOpen_image_interior_of_isInvertible_mfderiv hf_cd hf_inv
  have hrange_closed : IsClosed (range f) := (isCompact_range hf_cd.continuous).isClosed
  have hU₀_sub : U₀ ⊆ range f := image_subset_range _ _
  have hU₀_int : U₀ ⊆ interior (range f) := interior_maximal hU₀_sub hU₀_open
  have hfront_sub : frontier (range f) ⊆ f '' (𝓡∂ (n + 1)).boundary M := by
    intro z hz
    rw [hrange_closed.frontier_eq] at hz
    obtain ⟨y, rfl⟩ := hz.1
    refine ⟨y, ?_, rfl⟩
    by_contra hyB
    have hyInt : y ∈ (𝓡∂ (n + 1)).interior M := by
      rcases ((𝓡∂ (n + 1)).interior_union_boundary_eq_univ (M := M)).symm ▸ mem_univ y with
          h | h
      · exact h
      · exact (hyB h).elim
    exact hz.2 (hU₀_int ⟨y, hyInt, rfl⟩)
  have hfB_eq :
      f '' (𝓡∂ (n + 1)).boundary M =
        Ψ '' (({0} : Set ℝ) ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M))) := by
    ext z
    constructor
    · rintro ⟨y, hyB, rfl⟩
      exact ⟨(0, ⟨y, hyB⟩), ⟨rfl, mem_univ _⟩, hΨ_zero ⟨y, hyB⟩⟩
    · rintro ⟨⟨t, b⟩, ⟨ht, -⟩, rfl⟩
      rw [mem_singleton_iff] at ht
      subst ht
      exact ⟨b.1, b.2, (hΨ_zero b).symm⟩
  have hΨ_cont : Continuous Ψ := hΨ_loc.contMDiff.continuous
  have hΨ_neg :
      ∀ t ∈ Ioo (-ε) 0, ∀ b : ↥((𝓡∂ (n + 1)).boundary M), Ψ (t, b) ∉ range f := by
    intro t ht b
    let Sneg_b : Set N := (fun s => Ψ (s, b)) '' Ioo (-ε) 0
    have hdisj : Disjoint Sneg_b (frontier (range f)) := by
      refine Disjoint.mono_right (hfront_sub.trans hfB_eq.subset) ?_
      rw [Set.disjoint_left]
      rintro z ⟨s, hs, rfl⟩ ⟨⟨t', b'⟩, ⟨ht', -⟩, hEq⟩
      rw [mem_singleton_iff] at ht'
      subst ht'
      have hmem1 : (s, b) ∈ Ioo (-ε) ε ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M)) :=
        ⟨⟨hs.1, hs.2.trans hεpos⟩, mem_univ _⟩
      have hmem2 : (0, b') ∈ Ioo (-ε) ε ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M)) :=
        ⟨⟨neg_lt_zero.2 hεpos, hεpos⟩, mem_univ _⟩
      have h0 := congrArg Prod.fst (hΨ_inj hmem1 hmem2 hEq.symm)
      linarith [hs.2]
    have hsub : Sneg_b ⊆ interior (range f) ∪ (range f)ᶜ := fun z hz => by
      by_cases hmem : z ∈ range f
      · left
        by_contra hnotint
        have hfr : z ∈ frontier (range f) := by
          rw [hrange_closed.frontier_eq]
          exact ⟨hmem, hnotint⟩
        exact Set.disjoint_left.1 hdisj hz hfr
      · exact Or.inr hmem
    have hconn : IsPreconnected Sneg_b :=
      isPreconnected_Ioo.image (fun s => Ψ (s, b))
        (hΨ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    obtain ⟨t₀, ht₀, ht₀_not⟩ :=
      exists_neg_flow_notMem_range hf_cd hf_emb hf_inv hX_cd hX_comp b.2 (hX_in b.1 b.2) hεpos
    have hnot_left : ¬ (Sneg_b ⊆ interior (range f)) := fun h =>
      ht₀_not (interior_subset (h ⟨t₀, ht₀, rfl⟩))
    have hcompl : Sneg_b ⊆ (range f)ᶜ := by
      rcases IsPreconnected.subset_or_subset isOpen_interior hrange_closed.isOpen_compl
          (Disjoint.mono_left interior_subset disjoint_compl_right) hsub hconn with hL | hR
      · exact (hnot_left hL).elim
      · exact hR
    exact hcompl ⟨t, ht, rfl⟩
  have hΨ_pos :
      ∀ t ∈ Ioo 0 ε, ∀ b : ↥((𝓡∂ (n + 1)).boundary M), Ψ (t, b) ∈ U₀ := by
    intro t ht b
    let eB := chartAt (EuclideanSpace ℝ (Fin n)) b
    have hbs : b ∈ eB.source := mem_chart_source _ b
    obtain ⟨ρ, hρpos, hρ_sub⟩ :=
      Metric.isOpen_iff.1 eB.open_target (eB b) (eB.map_source hbs)
    let Wb : Set ↥((𝓡∂ (n + 1)).boundary M) := eB.symm '' ball (eB b) ρ
    have hWb_open : IsOpen Wb := by
      have heq : Wb = eB.source ∩ eB ⁻¹' ball (eB b) ρ := by
        ext b'
        constructor
        · rintro ⟨u, hu, rfl⟩
          refine ⟨eB.map_target (hρ_sub hu), ?_⟩
          change eB (eB.symm u) ∈ ball (eB b) ρ
          rwa [eB.right_inv (hρ_sub hu)]
        · rintro ⟨hb's, hb'u⟩
          exact ⟨eB b', hb'u, eB.left_inv hb's⟩
      rw [heq]
      exact eB.continuousOn_toFun.isOpen_inter_preimage eB.open_source isOpen_ball
    have hb_mem_Wb : b ∈ Wb := ⟨eB b, mem_ball_self hρpos, eB.left_inv hbs⟩
    have hWb_preconn : IsPreconnected Wb :=
      (convex_ball (eB b) ρ).isPreconnected.image eB.symm
        (eB.continuousOn_invFun.mono hρ_sub)
    let Spos_b : Set N := Ψ '' (Ioo 0 ε ×ˢ Wb)
    have hSpos_disj : Disjoint Spos_b (f '' (𝓡∂ (n + 1)).boundary M) := by
      rw [hfB_eq, Set.disjoint_left]
      rintro z ⟨⟨s, b₁⟩, ⟨hs, -⟩, rfl⟩ ⟨⟨t', b'⟩, ⟨ht', -⟩, hEq⟩
      rw [mem_singleton_iff] at ht'
      subst ht'
      have hmem1 : (s, b₁) ∈ Ioo (-ε) ε ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M)) :=
        ⟨⟨(neg_lt_zero.2 hεpos).trans hs.1, hs.2⟩, mem_univ _⟩
      have hmem2 : (0, b') ∈ Ioo (-ε) ε ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M)) :=
        ⟨⟨neg_lt_zero.2 hεpos, hεpos⟩, mem_univ _⟩
      have h0 := congrArg Prod.fst (hΨ_inj hmem1 hmem2 hEq.symm)
      linarith [hs.1]
    have hsub : Spos_b ⊆ interior (range f) ∪ (range f)ᶜ := fun z hz => by
      by_cases hmem : z ∈ range f
      · left
        by_contra hnotint
        have hfr : z ∈ frontier (range f) := by
          rw [hrange_closed.frontier_eq]
          exact ⟨hmem, hnotint⟩
        exact Set.disjoint_left.1 hSpos_disj hz (hfront_sub hfr)
      · exact Or.inr hmem
    have hSpos_conn : IsPreconnected Spos_b :=
      (isPreconnected_Ioo.prod hWb_preconn).image Ψ hΨ_cont.continuousOn
    have hb_cl : f b.1 ∈ closure U₀ :=
      image_closure_subset_closure_image hf_cd.continuous
        ⟨b.1, mem_closure_interior_of_mem_boundary b.2, rfl⟩
    have hN_open : IsOpen (Ψ '' (Ioo (-ε) ε ×ˢ Wb)) :=
      hΨ_loc.isOpenMap _ (isOpen_Ioo.prod hWb_open)
    have hN_mem : f b.1 ∈ Ψ '' (Ioo (-ε) ε ×ˢ Wb) :=
      ⟨(0, b), ⟨⟨neg_lt_zero.2 hεpos, hεpos⟩, hb_mem_Wb⟩, hΨ_zero b⟩
    obtain ⟨w, hwN, hwU₀⟩ := mem_closure_iff_nhds.1 hb_cl _ (hN_open.mem_nhds hN_mem)
    obtain ⟨⟨t₁, b₁⟩, ⟨ht₁, hb₁⟩, rfl⟩ := hwN
    have ht₁_pos : 0 < t₁ := by
      rcases lt_trichotomy t₁ 0 with hlt | rfl | hgt
      · exact (hΨ_neg t₁ ⟨ht₁.1, hlt⟩ b₁ (hU₀_sub hwU₀)).elim
      · obtain ⟨y, hyInt, hyEq⟩ := hwU₀
        rw [hΨ_zero] at hyEq
        have hy_eq : y = b₁.1 := hf_emb.injective hyEq
        rw [hy_eq] at hyInt
        exact ((𝓡∂ (n + 1)).disjoint_interior_boundary.le_bot ⟨hyInt, b₁.2⟩).elim
      · exact hgt
    have hSpos_int : Spos_b ⊆ interior (range f) := by
      rcases IsPreconnected.subset_or_subset isOpen_interior hrange_closed.isOpen_compl
          (Disjoint.mono_left interior_subset disjoint_compl_right) hsub hSpos_conn with hL | hR
      · exact hL
      · exact (hR ⟨(t₁, b₁), ⟨⟨ht₁_pos, ht₁.2⟩, hb₁⟩, rfl⟩ (hU₀_sub hwU₀)).elim
    have hmem_rg : Ψ (t, b) ∈ range f :=
      interior_subset (hSpos_int ⟨(t, b), ⟨ht, hb_mem_Wb⟩, rfl⟩)
    obtain ⟨y, hyEq⟩ := hmem_rg
    refine ⟨y, ?_, hyEq⟩
    by_contra hyInt
    have hyB : y ∈ (𝓡∂ (n + 1)).boundary M := by
      rcases ((𝓡∂ (n + 1)).interior_union_boundary_eq_univ (M := M)).symm ▸ mem_univ y with
          h | h
      · exact (hyInt h).elim
      · exact h
    exact Set.disjoint_left.1 hSpos_disj ⟨(t, b), ⟨ht, hb_mem_Wb⟩, rfl⟩ ⟨y, hyB, hyEq⟩
  exact ⟨ε, hεpos, Ψ, hΨ_loc, hΨ_inj, hΨ_zero, hΨ_neg, hΨ_pos⟩

omit [T2Space M] [T2Space N] in
/-- For any positive sub-collar radius `r`, the collared neighborhood
`range f ∪ Ψ '' ((-r, r) × ∂M)` of an embedded smooth manifold with boundary is open in `N`. -/
public theorem isOpen_collaredNeighborhood {f : M → N}
    (hf_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ f)
    (hf_inv : ∀ y, (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f y).IsInvertible)
    {Ψ : ℝ × ↥((𝓡∂ (n + 1)).boundary M) → N}
    (hΨ_loc : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ Ψ)
    (hΨ_zero : ∀ b : ↥((𝓡∂ (n + 1)).boundary M), Ψ (0, b) = f b.1)
    {r : ℝ} (hr : 0 < r) :
    IsOpen (range f ∪ Ψ '' (Ioo (-r) r ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M)))) := by
  let U₀ : Set N := f '' (𝓡∂ (n + 1)).interior M
  have hU₀_open : IsOpen U₀ := isOpen_image_interior_of_isInvertible_mfderiv hf_cd hf_inv
  have hU₀_sub : U₀ ⊆ range f := image_subset_range _ _
  have heq : range f ∪ Ψ '' (Ioo (-r) r ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M))) =
      U₀ ∪ Ψ '' (Ioo (-r) r ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M))) := by
    ext z
    constructor
    · rintro (⟨y, rfl⟩ | h)
      · rcases ((𝓡∂ (n + 1)).interior_union_boundary_eq_univ (M := M)).symm ▸ mem_univ y with
            hyI | hyB
        · exact Or.inl ⟨y, hyI, rfl⟩
        · exact Or.inr ⟨(0, ⟨y, hyB⟩), ⟨⟨neg_lt_zero.2 hr, hr⟩, mem_univ _⟩,
            hΨ_zero ⟨y, hyB⟩⟩
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (hU₀_sub h)
      · exact Or.inr h
  rw [heq]
  exact hU₀_open.union (hΨ_loc.isOpenMap _ (isOpen_Ioo.prod isOpen_univ))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡 (n + 1)) ∞ N] [T2Space M] [T2Space N] in
/-- If `M` is connected, then for any positive sub-collar radius `r`, the collared neighborhood
`range f ∪ Ψ '' ((-r, r) × ∂M)` is connected (without requiring `∂M` itself to be connected). -/
public theorem connectedSpace_collaredNeighborhood [ConnectedSpace M] {f : M → N}
    (hf_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ f)
    {Ψ : ℝ × ↥((𝓡∂ (n + 1)).boundary M) → N}
    (hΨ_loc : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ Ψ)
    (hΨ_zero : ∀ b : ↥((𝓡∂ (n + 1)).boundary M), Ψ (0, b) = f b.1)
    {r : ℝ} (hr : 0 < r) :
    ConnectedSpace ↥(range f ∪ Ψ '' (Ioo (-r) r ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M)))) := by
  let Ωset : Set N := range f ∪ Ψ '' (Ioo (-r) r ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M)))
  have h1 : IsConnected (range f) := isConnected_range hf_cd.continuous
  have hΨ_cont : Continuous Ψ := hΨ_loc.contMDiff.continuous
  have hpre : IsPreconnected Ωset := by
    have hΩ_eq : Ωset = range f ∪
        ⋃ b : ↥((𝓡∂ (n + 1)).boundary M), (fun t => Ψ (t, b)) '' Ioo (-r) r := by
      ext z
      simp only [Ωset, mem_union, mem_image, mem_prod, mem_univ, and_true, Prod.exists,
        mem_iUnion]
      constructor
      · rintro (h | ⟨t, b, ht, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b, t, ht, rfl⟩
      · rintro (h | ⟨b, t, ht, rfl⟩)
        · exact Or.inl h
        · exact Or.inr ⟨t, b, ht, rfl⟩
    rw [hΩ_eq]
    have hsub : range f ⊆ range f ∪
        ⋃ b : ↥((𝓡∂ (n + 1)).boundary M), (fun t => Ψ (t, b)) '' Ioo (-r) r := subset_union_left
    refine isPreconnected_iff_subset_of_disjoint_closed.2 fun u v hu hv hcov hdisj => ?_
    have hdisj1 : range f ∩ (u ∩ v) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      have : z ∈ (range f ∪
          ⋃ b : ↥((𝓡∂ (n + 1)).boundary M), (fun t => Ψ (t, b)) '' Ioo (-r) r) ∩ (u ∩ v) :=
        ⟨Or.inl hz.1, hz.2⟩
      rw [hdisj] at this
      exact this
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 h1.isPreconnected u v hu hv
        (hsub.trans hcov) hdisj1 with hL | hR
    · left
      rintro z (hz | hz)
      · exact hL hz
      · obtain ⟨b, t, ht, rfl⟩ := mem_iUnion.1 hz
        let seg : Set N := (fun s => Ψ (s, b)) '' Ioo (-r) r
        have hseg_sub : seg ⊆ range f ∪
            ⋃ b' : ↥((𝓡∂ (n + 1)).boundary M), (fun s => Ψ (s, b')) '' Ioo (-r) r :=
          fun w hw => Or.inr (mem_iUnion.2 ⟨b, hw⟩)
        have hseg_disj : seg ∩ (u ∩ v) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro w hw
          have : w ∈ (range f ∪
              ⋃ b' : ↥((𝓡∂ (n + 1)).boundary M), (fun s => Ψ (s, b')) '' Ioo (-r) r) ∩
              (u ∩ v) := ⟨hseg_sub hw.1, hw.2⟩
          rw [hdisj] at this
          exact this
        have hseg_conn : IsPreconnected seg :=
          isPreconnected_Ioo.image (fun s => Ψ (s, b))
            (hΨ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
        have h0_mem : Ψ (0, b) ∈ seg := ⟨0, ⟨neg_lt_zero.2 hr, hr⟩, rfl⟩
        have h0_u : Ψ (0, b) ∈ u := hL ⟨b.1, (hΨ_zero b).symm⟩
        rcases isPreconnected_iff_subset_of_disjoint_closed.1 hseg_conn u v hu hv
            (hseg_sub.trans hcov) hseg_disj with hsu | hsv
        · exact hsu ⟨t, ht, rfl⟩
        · exfalso
          have h0_v : Ψ (0, b) ∈ v := hsv h0_mem
          have : Ψ (0, b) ∈ seg ∩ (u ∩ v) := ⟨h0_mem, h0_u, h0_v⟩
          rw [hseg_disj] at this
          exact this
    · right
      rintro z (hz | hz)
      · exact hR hz
      · obtain ⟨b, t, ht, rfl⟩ := mem_iUnion.1 hz
        let seg : Set N := (fun s => Ψ (s, b)) '' Ioo (-r) r
        have hseg_sub : seg ⊆ range f ∪
            ⋃ b' : ↥((𝓡∂ (n + 1)).boundary M), (fun s => Ψ (s, b')) '' Ioo (-r) r :=
          fun w hw => Or.inr (mem_iUnion.2 ⟨b, hw⟩)
        have hseg_disj : seg ∩ (u ∩ v) = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          intro w hw
          have : w ∈ (range f ∪
              ⋃ b' : ↥((𝓡∂ (n + 1)).boundary M), (fun s => Ψ (s, b')) '' Ioo (-r) r) ∩
              (u ∩ v) := ⟨hseg_sub hw.1, hw.2⟩
          rw [hdisj] at this
          exact this
        have hseg_conn : IsPreconnected seg :=
          isPreconnected_Ioo.image (fun s => Ψ (s, b))
            (hΨ_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
        have h0_mem : Ψ (0, b) ∈ seg := ⟨0, ⟨neg_lt_zero.2 hr, hr⟩, rfl⟩
        have h0_v : Ψ (0, b) ∈ v := hR ⟨b.1, (hΨ_zero b).symm⟩
        rcases isPreconnected_iff_subset_of_disjoint_closed.1 hseg_conn u v hu hv
            (hseg_sub.trans hcov) hseg_disj with hsu | hsv
        · exfalso
          have h0_u : Ψ (0, b) ∈ u := hsu h0_mem
          have : Ψ (0, b) ∈ seg ∩ (u ∩ v) := ⟨h0_mem, h0_u, h0_v⟩
          rw [hseg_disj] at this
          exact this
        · exact hsv ⟨t, ht, rfl⟩
  exact Subtype.connectedSpace ⟨h1.nonempty.mono subset_union_left, hpre⟩

omit [T2Space M] in
/-- For any sub-collar radius `0 < r < ε` inside an injective collar flow-out `Ψ` with side
identification, the collared neighborhood `Ω = range f ∪ Ψ '' ((-r, r) × ∂M)` is homotopy
equivalent to `M` via a strong deformation retraction collapsing the negative collar onto `f '' ∂M`.
-/
public theorem homotopyEquiv_collaredNeighborhood [CompactSpace M] {f : M → N}
    (hf_cd : ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) ∞ f) (hf_emb : IsEmbedding f)
    (hf_inv : ∀ y, (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) f y).IsInvertible)
    {ε r : ℝ} (hr : 0 < r) (hrε : r < ε)
    {Ψ : ℝ × ↥((𝓡∂ (n + 1)).boundary M) → N}
    (hΨ_loc : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 n)) (𝓡 (n + 1)) ∞ Ψ)
    (hΨ_inj : InjOn Ψ (Ioo (-ε) ε ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M))))
    (hΨ_zero : ∀ b : ↥((𝓡∂ (n + 1)).boundary M), Ψ (0, b) = f b.1)
    (hΨ_neg : ∀ t ∈ Ioo (-ε) 0, ∀ b : ↥((𝓡∂ (n + 1)).boundary M), Ψ (t, b) ∉ range f)
    (hΨ_pos : ∀ t ∈ Ioo 0 ε, ∀ b : ↥((𝓡∂ (n + 1)).boundary M),
      Ψ (t, b) ∈ f '' (𝓡∂ (n + 1)).interior M) :
    Nonempty (ContinuousMap.HomotopyEquiv M
      ↥(range f ∪ Ψ '' (Ioo (-r) r ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M))))) := by
  let Ωset : Set N := range f ∪ Ψ '' (Ioo (-r) r ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M)))
  by_cases hBne : Nonempty ↥((𝓡∂ (n + 1)).boundary M)
  · have : Nonempty (ℝ × ↥((𝓡∂ (n + 1)).boundary M)) := ⟨(0, hBne.some)⟩
    let U₀ : Set N := f '' (𝓡∂ (n + 1)).interior M
    have hU₀_open : IsOpen U₀ := isOpen_image_interior_of_isInvertible_mfderiv hf_cd hf_inv
    have hU₀_sub : U₀ ⊆ range f := image_subset_range _ _
    have hrange_closed : IsClosed (range f) := (isCompact_range hf_cd.continuous).isClosed
    have hΨ_cont : Continuous Ψ := hΨ_loc.contMDiff.continuous
    let P := (hΨ_loc.isLocalDiffeomorphOn _).partialDiffeomorphOfInjOn
      (isOpen_Ioo.prod isOpen_univ) hΨ_inj
    have hP_src : P.source = Ioo (-ε) ε ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M)) :=
      (hΨ_loc.isLocalDiffeomorphOn _).partialDiffeomorphOfInjOn_source _ _
    have hP_tgt : P.target = Ψ '' (Ioo (-ε) ε ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M))) :=
      (hΨ_loc.isLocalDiffeomorphOn _).partialDiffeomorphOfInjOn_target _ _
    have hP_coe : ⇑P = Ψ :=
      (hΨ_loc.isLocalDiffeomorphOn _).coe_partialDiffeomorphOfInjOn _ _
    let A : Set Ωset := {u : Ωset | u.1 ∈ range f}
    let B : Set Ωset :=
      {u : Ωset | u.1 ∈ Ψ '' (Ioc (-r) 0 ×ˢ (univ : Set ↥((𝓡∂ (n + 1)).boundary M)))}
    have hA_closed : IsClosed A := hrange_closed.preimage continuous_subtype_val
    have hB_eq_compl : B = (Subtype.val ⁻¹' U₀)ᶜ := by
      ext u
      simp only [B, mem_ofPred_eq, mem_compl_iff, mem_preimage]
      constructor
      · rintro ⟨⟨t, b⟩, ⟨ht, -⟩, hEq⟩ hu₀
        rcases lt_or_eq_of_le ht.2 with hlt | rfl
        · exact hΨ_neg t ⟨by linarith [ht.1, hrε], hlt⟩ b (hEq ▸ hU₀_sub hu₀)
        · obtain ⟨y, hyInt, hyEq⟩ := hu₀
          rw [hΨ_zero] at hEq
          have hy_eq : y = b.1 := hf_emb.injective (hyEq.trans hEq.symm)
          rw [hy_eq] at hyInt
          exact ((𝓡∂ (n + 1)).disjoint_interior_boundary.le_bot ⟨hyInt, b.2⟩).elim
      · intro hnotU₀
        rcases u.2 with ⟨y, hyEq⟩ | ⟨⟨t, b⟩, ⟨ht, -⟩, hEq⟩
        · rcases ((𝓡∂ (n + 1)).interior_union_boundary_eq_univ (M := M)).symm ▸ mem_univ y with
              hyI | hyB
          · exact (hnotU₀ ⟨y, hyI, hyEq⟩).elim
          · exact ⟨(0, ⟨y, hyB⟩), ⟨⟨by linarith, le_rfl⟩, mem_univ _⟩, by
              simpa [hΨ_zero] using hyEq⟩
        · by_cases ht0 : t ≤ 0
          · exact ⟨(t, b), ⟨⟨ht.1, ht0⟩, mem_univ _⟩, hEq⟩
          · push Not at ht0
            exact (hnotU₀ (hEq ▸ hΨ_pos t ⟨ht0, ht.2.trans hrε⟩ b)).elim
    have hB_closed : IsClosed B := by
      rw [hB_eq_compl]
      exact (hU₀_open.preimage continuous_subtype_val).isClosed_compl
    have hAB_univ : A ∪ B = univ := by
      ext u
      simp only [mem_union, mem_univ, iff_true]
      by_cases h : u.1 ∈ U₀
      · exact Or.inl (hU₀_sub h)
      · exact Or.inr (hB_eq_compl.symm ▸ h)
    have hB_sub_tgt : Subtype.val '' B ⊆ P.target := by
      rintro _ ⟨u, ⟨⟨t, b⟩, ⟨ht, -⟩, hEq⟩, rfl⟩
      rw [hP_tgt]
      exact ⟨(t, b), ⟨⟨by linarith [ht.1, hrε], by linarith [ht.2, hr, hrε]⟩, mem_univ _⟩, hEq⟩
    let fEmbHomeo : M ≃ₜ range f := hf_emb.toHomeomorph
    classical
    let toFunM : M → Ωset := fun y => ⟨f y, Or.inl ⟨y, rfl⟩⟩
    let invFunΩ : Ωset → M := fun u =>
      if hu : u ∈ A then fEmbHomeo.symm ⟨u.1, hu⟩
      else (P.symm u.1).2.1
    have hinv_on_A : ∀ u (hu : u ∈ A), invFunΩ u = fEmbHomeo.symm ⟨u.1, hu⟩ := fun u hu => by
      simp [invFunΩ, hu]
    have hinv_on_B : ∀ u ∈ B, invFunΩ u = (P.symm u.1).2.1 := fun u hu => by
      obtain ⟨⟨t, b⟩, ⟨ht, -⟩, hEq⟩ := hu
      have hp_src : (t, b) ∈ P.source := by
        rw [hP_src]
        exact ⟨⟨by linarith [ht.1, hrε], by linarith [ht.2, hr, hrε]⟩, mem_univ _⟩
      have hPsym : P.symm u.1 = (t, b) := by
        rw [← hEq, ← hP_coe]
        exact P.left_inv hp_src
      by_cases huA : u ∈ A
      · rcases lt_or_eq_of_le ht.2 with hlt | rfl
        · exact (hΨ_neg t ⟨by linarith [ht.1, hrε], hlt⟩ b (hEq ▸ huA)).elim
        · simp only [invFunΩ, huA, ↓reduceDIte, hPsym]
          apply hf_emb.injective
          change f (fEmbHomeo.symm ⟨u.1, huA⟩) = f b.1
          have h1 : f (fEmbHomeo.symm ⟨u.1, huA⟩) = u.1 :=
            congrArg Subtype.val (fEmbHomeo.apply_symm_apply ⟨u.1, huA⟩)
          rw [h1, ← hEq, hΨ_zero]
      · simp [invFunΩ, huA]
    have hinv_contA : ContinuousOn invFunΩ A := by
      have hcont : ContinuousOn (fun u : Ωset => if hu : u ∈ A then fEmbHomeo.symm ⟨u.1, hu⟩
          else hBne.some.1) A := by
        have hc : Continuous (fun u : A => fEmbHomeo.symm ⟨u.1.1, u.2⟩) :=
          fEmbHomeo.symm.continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val |>.subtype_mk _)
        rw [continuousOn_iff_continuous_domRestrict]
        refine hc.congr fun u => ?_
        simp [u.2]
      exact hcont.congr fun u hu => by simp [invFunΩ, hu]
    have hinv_contB : ContinuousOn invFunΩ B := by
      have hPsym_cont : ContinuousOn (fun u : Ωset => (P.symm u.1).2.1) B :=
        continuous_subtype_val.comp_continuousOn <|
          continuous_snd.comp_continuousOn <|
            P.symm.contMDiffOn.continuousOn.comp continuous_subtype_val.continuousOn
              (fun u hu => hB_sub_tgt ⟨u, hu, rfl⟩)
      exact hPsym_cont.congr hinv_on_B
    have hinv_cont : Continuous invFunΩ :=
      continuous_of_isClosed_cover hA_closed hB_closed hAB_univ hinv_contA hinv_contB
    let iMap : C(M, Ωset) := ⟨toFunM, hf_cd.continuous.subtype_mk _⟩
    let rMap : C(Ωset, M) := ⟨invFunΩ, hinv_cont⟩
    have hleft : rMap.comp iMap = ContinuousMap.id M := by
      ext y
      change invFunΩ ⟨f y, Or.inl ⟨y, rfl⟩⟩ = y
      have hyA : (⟨f y, Or.inl ⟨y, rfl⟩⟩ : Ωset) ∈ A := ⟨y, rfl⟩
      rw [hinv_on_A _ hyA]
      apply hf_emb.injective
      exact congrArg Subtype.val (fEmbHomeo.apply_symm_apply ⟨f y, hyA⟩)
    have hH_mem : ∀ (s : unitInterval) (u : Ωset), u ∈ B →
        Ψ ((1 - (s : ℝ)) * (P.symm u.1).1, (P.symm u.1).2) ∈ Ωset := fun s u hu => by
      obtain ⟨⟨t, b⟩, ⟨ht, -⟩, hEq⟩ := hu
      have hp_src : (t, b) ∈ P.source := by
        rw [hP_src]
        exact ⟨⟨by linarith [ht.1, hrε], by linarith [ht.2, hr, hrε]⟩, mem_univ _⟩
      have hPsym : P.symm u.1 = (t, b) := by
        rw [← hEq, ← hP_coe]; exact P.left_inv hp_src
      rw [hPsym]
      refine Or.inr ⟨((1 - (s : ℝ)) * t, b), ⟨⟨?_, ?_⟩, mem_univ _⟩, rfl⟩
      · have hs0 : 0 ≤ (1 - (s : ℝ)) := by linarith [s.2.2]
        have h1 : (1 - (s : ℝ)) * (-r) ≤ (1 - (s : ℝ)) * t :=
          mul_le_mul_of_nonneg_left ht.1.le hs0
        nlinarith [ht.1, ht.2, s.2.1, s.2.2]
      · have hs0 : 0 ≤ (1 - (s : ℝ)) := by linarith [s.2.2]
        have hle : (1 - (s : ℝ)) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 ht.2
        linarith
    let Hfun : unitInterval × Ωset → Ωset := fun p =>
      if hp : p.2 ∈ A then p.2
      else ⟨Ψ ((1 - (p.1 : ℝ)) * (P.symm p.2.1).1, (P.symm p.2.1).2),
        hH_mem p.1 p.2 ((hAB_univ.symm ▸ mem_univ p.2).resolve_left hp)⟩
    have hH_on_A : ∀ p : unitInterval × Ωset, p.2 ∈ A → Hfun p = p.2 := fun p hp => by
      simp [Hfun, hp]
    have hH_on_B : ∀ p : unitInterval × Ωset, p.2 ∈ B →
        (Hfun p).1 = Ψ ((1 - (p.1 : ℝ)) * (P.symm p.2.1).1, (P.symm p.2.1).2) := fun p hp => by
      obtain ⟨⟨t, b⟩, ⟨ht, -⟩, hEq⟩ := hp
      have hp_src : (t, b) ∈ P.source := by
        rw [hP_src]
        exact ⟨⟨by linarith [ht.1, hrε], by linarith [ht.2, hr, hrε]⟩, mem_univ _⟩
      have hPsym : P.symm p.2.1 = (t, b) := by
        rw [← hEq, ← hP_coe]; exact P.left_inv hp_src
      by_cases hpA : p.2 ∈ A
      · rcases lt_or_eq_of_le ht.2 with hlt | rfl
        · exact (hΨ_neg t ⟨by linarith [ht.1, hrε], hlt⟩ b (hEq ▸ hpA)).elim
        · simp only [Hfun, hpA, ↓reduceDIte]
          rw [hPsym]
          simp only [mul_zero]
          exact hEq.symm
      · simp [Hfun, hpA]
    have hH_cont : Continuous Hfun := by
      have hIA : IsClosed ((univ : Set unitInterval) ×ˢ A) := isClosed_univ.prod hA_closed
      have hIB : IsClosed ((univ : Set unitInterval) ×ˢ B) := isClosed_univ.prod hB_closed
      have hIAB :
          ((univ : Set unitInterval) ×ˢ A) ∪ ((univ : Set unitInterval) ×ˢ B) = univ := by
        rw [← prod_union, hAB_univ, univ_prod_univ]
      refine continuous_of_isClosed_cover hIA hIB hIAB ?_ ?_
      · exact continuous_snd.continuousOn.congr fun p hp => hH_on_A p hp.2
      · rw [continuousOn_iff_continuous_domRestrict]
        refine Continuous.subtype_mk ?_ _
        have hcontB : ContinuousOn (fun p : unitInterval × Ωset =>
            Ψ ((1 - (p.1 : ℝ)) * (P.symm p.2.1).1, (P.symm p.2.1).2))
            ((univ : Set unitInterval) ×ˢ B) := by
          refine hΨ_cont.comp_continuousOn ?_
          have hP_comp : ContinuousOn (fun p : unitInterval × Ωset => P.symm p.2.1)
              ((univ : Set unitInterval) ×ˢ B) :=
            P.symm.contMDiffOn.continuousOn.comp
              (continuous_subtype_val.comp continuous_snd).continuousOn
              (fun p hp => hB_sub_tgt ⟨p.2, hp.2, rfl⟩)
          refine ContinuousOn.prodMk ?_ (continuous_snd.comp_continuousOn hP_comp)
          exact (continuous_const.sub
            (continuous_subtype_val.comp continuous_fst)).continuousOn.mul
            (continuous_fst.comp_continuousOn hP_comp)
        rw [continuousOn_iff_continuous_domRestrict] at hcontB
        exact hcontB.congr fun p => (hH_on_B p.1 p.2.2).symm
    let H : ContinuousMap.Homotopy (ContinuousMap.id Ωset) (iMap.comp rMap) :=
      { toFun := Hfun
        continuous_toFun := hH_cont
        map_zero_left := fun u => by
          by_cases huA : u ∈ A
          · exact hH_on_A (0, u) huA
          · have huB : u ∈ B := (hAB_univ.symm ▸ mem_univ u).resolve_left huA
            apply Subtype.ext
            rw [hH_on_B (0, u) huB]
            obtain ⟨⟨t, b⟩, ⟨ht, -⟩, hEq⟩ := huB
            have hp_src : (t, b) ∈ P.source := by
              rw [hP_src]
              exact ⟨⟨by linarith [ht.1, hrε], by linarith [ht.2, hr, hrε]⟩, mem_univ _⟩
            have hPsym : P.symm u.1 = (t, b) := by
              rw [← hEq, ← hP_coe]; exact P.left_inv hp_src
            rw [hPsym]
            change Ψ ((1 - (0 : ℝ)) * t, b) = u.1
            simp only [sub_zero, one_mul]
            exact hEq
        map_one_left := fun u => by
          by_cases huA : u ∈ A
          · apply Subtype.ext
            rw [hH_on_A (1, u) huA]
            change u.1 = f (invFunΩ u)
            rw [hinv_on_A u huA]
            exact (congrArg Subtype.val (fEmbHomeo.apply_symm_apply ⟨u.1, huA⟩)).symm
          · have huB : u ∈ B := (hAB_univ.symm ▸ mem_univ u).resolve_left huA
            apply Subtype.ext
            rw [hH_on_B (1, u) huB]
            change Ψ ((1 - (1 : ℝ)) * (P.symm u.1).1, (P.symm u.1).2) = f (invFunΩ u)
            rw [hinv_on_B u huB]
            simp [hΨ_zero] }
    exact ⟨{ toFun := iMap
             invFun := rMap
             left_inv := ⟨ContinuousMap.Homotopy.refl _ |>.cast hleft.symm rfl⟩
             right_inv := ⟨H.symm⟩ }⟩
  · have hΩ_eq : Ωset = range f := by
      ext z
      simp only [Ωset, mem_union, mem_image, mem_prod, mem_univ, and_true, Prod.exists,
        or_iff_left_iff_imp]
      rintro ⟨_, b, -, -⟩
      exact (hBne ⟨b⟩).elim
    exact ⟨(hf_emb.toHomeomorph.trans (Homeomorph.setCongr hΩ_eq.symm)).toHomotopyEquiv⟩

end GeneralCollarFlowOut

section CircleBoundarySurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] [ConnectedSpace M]

/-- Smooth inward collar flow-out of a compact connected 2-manifold with boundary diffeomorphic to
`Circle`, together with side identification and a homotopy equivalence `M ≃ₕ Ω`. -/
public theorem exists_collarFlowOut_circle
    {fInt : M → InteriorManifold M}
    (hf_cd : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fInt) (hf_emb : IsEmbedding fInt)
    (hf_inv : ∀ y, (mfderiv (𝓡∂ 2) (𝓡 2) fInt y).IsInvertible)
    (σ : ↥((𝓡∂ 2).boundary M) ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    ∃ (δ : ℝ) (_ : 0 < δ)
      (Ψ : ℝ × Circle → InteriorManifold M)
      (Ω : Opens (InteriorManifold M)),
      IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ Ψ ∧
      InjOn Ψ (Ioo (-2 * δ) (2 * δ) ×ˢ (univ : Set Circle)) ∧
      (∀ z : Circle, Ψ (0, z) = fInt (σ.symm z).1) ∧
      (∀ t ∈ Ioo (-2 * δ) 0, ∀ z : Circle, Ψ (t, z) ∉ range fInt) ∧
      (∀ t ∈ Ioo 0 (2 * δ), ∀ z : Circle, Ψ (t, z) ∈ fInt '' (𝓡∂ 2).interior M) ∧
      (Ω : Set (InteriorManifold M)) = range fInt ∪ Ψ '' (Ioo (-δ) δ ×ˢ (univ : Set Circle)) ∧
      ConnectedSpace Ω ∧
      Nonempty (ContinuousMap.HomotopyEquiv M Ω) := by
  let _ : ChartedSpace (EuclideanHalfSpace (1 + 1)) M :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 2) M)
  let _ : IsManifold (𝓡∂ (1 + 1)) ∞ M := inferInstanceAs (IsManifold (𝓡∂ 2) ∞ M)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (1 + 1))) (InteriorManifold M) :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (InteriorManifold M))
  let _ : IsManifold (𝓡 (1 + 1)) ∞ (InteriorManifold M) :=
    inferInstanceAs (IsManifold (𝓡 2) ∞ (InteriorManifold M))
  let _ : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary M) := isManifold_boundary M
  obtain ⟨ε, hεpos, Ψ₀, hΨ₀_loc, hΨ₀_inj, hΨ₀_zero, hΨ₀_neg, hΨ₀_pos⟩ :=
    exists_collarFlowOut_boundary (n := 1) hf_cd hf_emb hf_inv
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  have h2δ : 2 * δ = ε := by dsimp only [δ]; ring
  have hneg2δ : -2 * δ = -ε := by dsimp only [δ]; ring
  let reparam : (ℝ × Circle) ≃ₘ⟮𝓘(ℝ).prod (𝓡 1), 𝓘(ℝ).prod (𝓡 1)⟯
      (ℝ × ↥((𝓡∂ 2).boundary M)) :=
    (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).prodCongr σ.symm
  let Ψ : ℝ × Circle → InteriorManifold M := fun p => Ψ₀ (p.1, σ.symm p.2)
  have hΨ_loc : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ Ψ := fun p =>
    (reparam.isLocalDiffeomorph p).comp (𝓡 2) (InteriorManifold M) (hΨ₀_loc (reparam p))
  have hΨ_inj : InjOn Ψ (Ioo (-2 * δ) (2 * δ) ×ˢ (univ : Set Circle)) := by
    rintro ⟨t₁, z₁⟩ ⟨ht₁, -⟩ ⟨t₂, z₂⟩ ⟨ht₂, -⟩ hEq
    rw [hneg2δ, h2δ] at ht₁ ht₂
    have hpair : (t₁, σ.symm z₁) = (t₂, σ.symm z₂) :=
      hΨ₀_inj ⟨ht₁, mem_univ _⟩ ⟨ht₂, mem_univ _⟩ hEq
    rw [Prod.mk.injEq] at hpair
    exact Prod.ext hpair.1 (σ.symm.injective hpair.2)
  have hΨ_zero : ∀ z : Circle, Ψ (0, z) = fInt (σ.symm z).1 := fun z => hΨ₀_zero (σ.symm z)
  have hΨ_neg : ∀ t ∈ Ioo (-2 * δ) 0, ∀ z : Circle, Ψ (t, z) ∉ range fInt := fun t ht z => by
    rw [hneg2δ] at ht
    exact hΨ₀_neg t ht (σ.symm z)
  have hΨ_pos : ∀ t ∈ Ioo 0 (2 * δ), ∀ z : Circle, Ψ (t, z) ∈ fInt '' (𝓡∂ 2).interior M :=
    fun t ht z => by
      rw [h2δ] at ht
      exact hΨ₀_pos t ht (σ.symm z)
  have himg_eq :
      Ψ '' (Ioo (-δ) δ ×ˢ (univ : Set Circle)) =
        Ψ₀ '' (Ioo (-δ) δ ×ˢ (univ : Set ↥((𝓡∂ 2).boundary M))) := by
    ext z
    constructor
    · rintro ⟨⟨t, ζ⟩, ⟨ht, -⟩, rfl⟩
      exact ⟨(t, σ.symm ζ), ⟨ht, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨t, b⟩, ⟨ht, -⟩, rfl⟩
      exact ⟨(t, σ b), ⟨ht, mem_univ _⟩, by simp [Ψ]⟩
  have hΩ_open : IsOpen (range fInt ∪ Ψ '' (Ioo (-δ) δ ×ˢ (univ : Set Circle))) := by
    rw [himg_eq]
    exact isOpen_collaredNeighborhood (n := 1) hf_cd hf_inv hΨ₀_loc hΨ₀_zero hδ
  let Ω : Opens (InteriorManifold M) := ⟨_, hΩ_open⟩
  have hΩ_set_eq : (Ω : Set (InteriorManifold M)) =
      range fInt ∪ Ψ₀ '' (Ioo (-δ) δ ×ˢ (univ : Set ↥((𝓡∂ 2).boundary M))) :=
    congrArg (range fInt ∪ ·) himg_eq
  let eΩ : ↥(range fInt ∪ Ψ₀ '' (Ioo (-δ) δ ×ˢ (univ : Set ↥((𝓡∂ 2).boundary M)))) ≃ₜ Ω :=
    Homeomorph.setCongr hΩ_set_eq.symm
  have hΩ_conn : ConnectedSpace Ω := by
    have : ConnectedSpace
        ↥(range fInt ∪ Ψ₀ '' (Ioo (-δ) δ ×ˢ (univ : Set ↥((𝓡∂ 2).boundary M)))) :=
      connectedSpace_collaredNeighborhood (n := 1) hf_cd hΨ₀_loc hΨ₀_zero hδ
    exact eΩ.surjective.connectedSpace eΩ.continuous
  have hΩ_heq : Nonempty (ContinuousMap.HomotopyEquiv M Ω) := by
    obtain ⟨heq₀⟩ := homotopyEquiv_collaredNeighborhood (n := 1) hf_cd hf_emb hf_inv hδ
      (show δ < ε by dsimp only [δ]; linarith) hΨ₀_loc hΨ₀_inj hΨ₀_zero hΨ₀_neg hΨ₀_pos
    exact ⟨heq₀.trans eΩ.toHomotopyEquiv⟩
  exact ⟨δ, hδ, Ψ, Ω, hΨ_loc, hΨ_inj, hΨ_zero, hΨ_neg, hΨ_pos, rfl, hΩ_conn, hΩ_heq⟩

end CircleBoundarySurface

end PaperLib
