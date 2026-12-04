module

public import TauCeti.Geometry.Manifold.ConnectedSum.Prime
public import TauCeti.Geometry.Manifold.Instances.MappingTorus
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
public import TauCeti.Geometry.Manifold.Orientation.Basic

import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Homogeneity
import TauCeti.Geometry.Manifold.ConnectedSum.Assoc
import TauCeti.Geometry.Manifold.ConnectedSum.Topology
import TauCeti.Geometry.Manifold.ContMDiff.Parametrization
import TauCeti.Geometry.Manifold.Instances.MappingTorus.Orientation
import TauCeti.Geometry.Manifold.Orientation.AddCircle
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Manifold.SmoothIsotopy.DiscTheorem
import TauCeti.Geometry.Sphere.Connected

import all TauCeti.Geometry.Manifold.ConnectedSum.Prime

/-!
# Sphere Bundles Over the Circle, Connected-Sum Closure, and Surgery Topology

Pure differential-topological infrastructure for neck-surgery decompositions of closed smooth
`n`-manifolds:

1. Canonical closed smooth `n`-manifolds (`[NeZero n]`): the trivial sphere bundle
   `CurvatureFlow.SphereProdCircle n` (`Sⁿ⁻¹ × S¹`) and the twisted sphere bundle
   `CurvatureFlow.TwistedSphereBundle n` (the smooth mapping torus of the coordinate-`0` reflection
   `CurvatureFlow.sphereReflection n` on `Sⁿ⁻¹`), equipped with `T2Space`, `CompactSpace`,
   `SecondCountableTopology`, `ChartedSpace (EuclideanSpace ℝ (Fin n))`, `IsManifold (𝓡 n) ∞`,
   `ConnectedSpace` (for `2 ≤ n`), explicit diffeomorphisms to their product and mapping-torus
   models, orientability of `CurvatureFlow.SphereProdCircle n`, non-orientability of
   `CurvatureFlow.TwistedSphereBundle n` (`2 ≤ n`), and non-diffeomorphism between the two.
2. The predicate `CurvatureFlow.IsSphereOrBundleSum n M` characterizing closed `n`-manifolds
   diffeomorphic to a finite connected sum of copies of `CurvatureFlow.SphereProdCircle n` and
   `CurvatureFlow.TwistedSphereBundle n` (with the empty sum being `Sⁿ`), proved closed under
   `TauCeti.IsConnectedSumOf (𝓡 n) ⊤ M A B` for closed connected Hausdorff smooth `n`-manifolds
   (`2 ≤ n`) via ball relocation, sphere-unit absorption, and associativity.
3. The neck-surgery transition system `CurvatureFlow.ClosedComponent n`,
   `CurvatureFlow.IsNeckSurgeryStep n`, and `CurvatureFlow.IsNeckSurgerySequence n`, proving that
   every closed connected smooth `n`-manifold (`2 ≤ n`) reducing to extinction (`[]`) satisfies
   `CurvatureFlow.IsSphereOrBundleSum n M`, together with positive witnesses and the disconnected
   sharpness counterexample `Sⁿ ⊔ Sⁿ`.

## Main declarations

* `CurvatureFlow.SphereProdCircle`, `CurvatureFlow.sphereProdCircleDiffeomorph`,
  `CurvatureFlow.orientable_sphereProdCircle`.
* `CurvatureFlow.sphereReflection`, `CurvatureFlow.TwistedSphereBundle`,
  `CurvatureFlow.twistedSphereBundleDiffeomorph`,
  `CurvatureFlow.not_orientable_twistedSphereBundle`,
  `CurvatureFlow.isEmpty_sphereProdCircle_diffeomorph_twistedSphereBundle`.
* `CurvatureFlow.IsSphereOrBundleSum`, `CurvatureFlow.IsSphereOrBundleSum.diffeomorph_iff`,
  `CurvatureFlow.isSphereOrBundleSum_iff_disj`,
  `CurvatureFlow.isSphereOrBundleSum_iff_exists_isIteratedConnectedSum`,
  `CurvatureFlow.isSphereOrBundleSum_of_isConnectedSumOf`.
* `CurvatureFlow.ClosedComponent`, `CurvatureFlow.IsNeckSurgeryStep`,
  `CurvatureFlow.IsNeckSurgerySequence`,
  `CurvatureFlow.isSphereOrBundleSum_of_isNeckSurgerySequence_nil`,
  `CurvatureFlow.isSphereOrBundleSum_of_neckSurgeryExtinction`,
  `CurvatureFlow.exists_isNeckSurgerySequence_nil_connectedSum`,
  `CurvatureFlow.sharpness_sum_sphere_disconnected`.
-/

public section

noncomputable section

open Function Metric Module Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

universe u

namespace CurvatureFlow

/-! ### 1. Euclidean Model Equivalences, Orientation Transport, and Mapping Torus Topology -/

section Helpers

private theorem isConnectedSumOf_iff {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (k : ℕ∞)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (N₁ : Type*) [TopologicalSpace N₁] [T1Space N₁] [ChartedSpace H N₁]
    (N₂ : Type*) [TopologicalSpace N₂] [T1Space N₂] [ChartedSpace H N₂] :
    IsConnectedSumOf I k M N₁ N₂ ↔
      ∃ (e₁ : E → N₁) (e₂ : E → N₂) (h₁ : IsOpenEmbedding e₁) (h₂ : IsOpenEmbedding e₂),
        IsLocalDiffeomorph 𝓘(ℝ, E) I k e₁ ∧ IsLocalDiffeomorph 𝓘(ℝ, E) I k e₂ ∧
          let _ := ConnectedSum.chartedSpace (H := H) h₁ h₂
          Nonempty (ConnectedSum e₁ e₂ ≃ₘ^k⟮I, I⟯ M) :=
  Iff.rfl

/-- Dimension fact `finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1` for `n ≠ 0`, enabling
stereographic manifold charts on `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` modelled on
`EuclideanSpace ℝ (Fin (n - 1))`. -/
instance instFactFinrankEuclideanSpacePredSucc (n : ℕ) [NeZero n] :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact (Nat.sub_add_cancel (NeZero.one_le (n := n))).symm⟩

/-- Canonical `C^∞` linear equivalence `(EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃L[ℝ] ℝⁿ`. -/
@[expose] def prodRealEquivEuclidean (n : ℕ) [NeZero n] :
    (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let finOne : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  let eProd := (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin (n - 1)))).prodCongr finOne.symm
  let eAdd := (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n - 1) (m := 1)).symm
  let eCast : EuclideanSpace ℝ (Fin ((n - 1) + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (Nat.sub_add_cancel (NeZero.one_le (n := n))))).toContinuousLinearEquiv
  (eProd.trans eAdd).trans eCast

/-- Canonical `C^∞` diffeomorphism identifying `ModelProd ℝ^{n-1} ℝ` with `ℝⁿ`. -/
@[expose] def prodRealDiffeomorph (n : ℕ) [NeZero n] :
    ModelProd (EuclideanSpace ℝ (Fin (n - 1))) ℝ ≃ₘ^∞⟮(𝓡 (n - 1)).prod 𝓘(ℝ), 𝓡 n⟯
      EuclideanSpace ℝ (Fin n) where
  toEquiv := (prodRealEquivEuclidean n).toEquiv
  contMDiff_toFun _ :=
    (contMDiffAt_iff (I := (𝓡 (n - 1)).prod 𝓘(ℝ)) (I' := 𝓡 n)).2
      ⟨(prodRealEquivEuclidean n).continuous.continuousAt,
        (prodRealEquivEuclidean n).contDiff.contDiffWithinAt⟩
  contMDiff_invFun _ :=
    (contMDiffAt_iff (I := 𝓡 n) (I' := (𝓡 (n - 1)).prod 𝓘(ℝ))).2
      ⟨(prodRealEquivEuclidean n).symm.continuous.continuousAt,
        (prodRealEquivEuclidean n).symm.contDiff.contDiffWithinAt⟩

/-- Canonical `C^∞` diffeomorphism identifying `ModelProd ℝ ℝ^{n-1}` with `ℝⁿ`. -/
@[expose] def realProdDiffeomorph (n : ℕ) [NeZero n] :
    ModelProd ℝ (EuclideanSpace ℝ (Fin (n - 1))) ≃ₘ^∞⟮𝓘(ℝ).prod (𝓡 (n - 1)), 𝓡 n⟯
      EuclideanSpace ℝ (Fin n) :=
  let L : (ℝ × EuclideanSpace ℝ (Fin (n - 1))) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ _).trans (prodRealEquivEuclidean n)
  { toEquiv := L.toEquiv
    contMDiff_toFun := fun _ ↦
      (contMDiffAt_iff (I := 𝓘(ℝ).prod (𝓡 (n - 1))) (I' := 𝓡 n)).2
        ⟨L.continuous.continuousAt, L.contDiff.contDiffWithinAt⟩
    contMDiff_invFun := fun _ ↦
      (contMDiffAt_iff (I := 𝓡 n) (I' := 𝓘(ℝ).prod (𝓡 (n - 1)))).2
        ⟨L.symm.continuous.continuousAt, L.symm.contDiff.contDiffWithinAt⟩ }

/-- Identity `C^∞` diffeomorphism between `X` charted on `H` and `X` with composite charts
over `H'` along `Φ : H ≃ₘ^∞⟮I, I'⟯ H'`. -/
@[expose] def idDiffeomorphChartedSpaceComp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    (Φ : H ≃ₘ^∞⟮I, I'⟯ H') (X : Type*) [TopologicalSpace X]
    [cOrig : ChartedSpace H X] [IsManifold I ∞ X] :
    let _ := Φ.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
    @Diffeomorph ℝ _ E _ _ E' _ _ H _ H' _ I I' X _ cOrig X _
      (ChartedSpace.comp H' H X) ∞ :=
  let _ := Φ.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  let _ := ChartedSpace.comp H' H X
  have _ : IsManifold I' ∞ X := Φ.isManifold_chartedSpaceComp X
  { toEquiv := Equiv.refl X
    contMDiff_toFun := fun x ↦ by
      rw [contMDiffAt_iff]
      refine ⟨continuousAt_id, ?_⟩
      have hΦ := (contMDiffAt_iff (I := I) (I' := I') (x := chartAt H x x)).1
        (Φ.contMDiff (chartAt H x x)) |>.2
      change ContDiffWithinAt ℝ ∞ (I' ∘ Φ ∘ I.symm) (range I) (I (chartAt H x x)) at hΦ
      have hpt : I (chartAt H x x) = extChartAt I x x := rfl
      rw [hpt] at hΦ
      have heq : (extChartAt I' x ∘ (Equiv.refl X) ∘ (extChartAt I x).symm) =ᶠ[
          𝓝[range I] (extChartAt I x x)] (I' ∘ Φ ∘ I.symm) := by
        have hopen : IsOpen (I.symm ⁻¹' (chartAt H x).target) :=
          (chartAt H x).open_target.preimage I.continuous_symm
        have hmem : extChartAt I x x ∈ I.symm ⁻¹' (chartAt H x).target := by
          rw [mem_preimage, extChartAt_coe, comp_apply, I.left_inv]
          exact (chartAt H x).map_source (mem_chart_source H x)
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with v hv
        change I' (Φ (chartAt H x ((chartAt H x).symm (I.symm v)))) = I' (Φ (I.symm v))
        rw [(chartAt H x).right_inv hv]
      exact hΦ.congr_of_eventuallyEq heq (by
        change I' (Φ (chartAt H x ((chartAt H x).symm (I.symm (I (chartAt H x x)))))) =
          I' (Φ (I.symm (I (chartAt H x x))))
        rw [I.left_inv, (chartAt H x).right_inv ((chartAt H x).map_source (mem_chart_source H x))])
    contMDiff_invFun := fun x ↦ by
      rw [contMDiffAt_iff]
      refine ⟨continuousAt_id, ?_⟩
      have hΦ := (contMDiffAt_iff (I := I') (I' := I) (x := Φ (chartAt H x x))).1
        (Φ.symm.contMDiff (Φ (chartAt H x x))) |>.2
      change ContDiffWithinAt ℝ ∞ (I ∘ Φ.symm ∘ I'.symm) (range I') (I' (Φ (chartAt H x x))) at hΦ
      have hpt : I' (Φ (chartAt H x x)) = extChartAt I' x x := rfl
      rw [hpt] at hΦ
      have heq : (extChartAt I x ∘ (Equiv.refl X).symm ∘ (extChartAt I' x).symm) =ᶠ[
          𝓝[range I'] (extChartAt I' x x)] (I ∘ Φ.symm ∘ I'.symm) := by
        have hopen : IsOpen (I'.symm ⁻¹' (Φ.symm ⁻¹' (chartAt H x).target)) :=
          ((chartAt H x).open_target.preimage Φ.symm.continuous).preimage I'.continuous_symm
        have hmem : extChartAt I' x x ∈ I'.symm ⁻¹' (Φ.symm ⁻¹' (chartAt H x).target) := by
          rw [mem_preimage, mem_preimage, extChartAt_coe, comp_apply]
          change Φ.symm (I'.symm (I' (Φ (chartAt H x x)))) ∈ (chartAt H x).target
          rw [I'.left_inv, Φ.symm_apply_apply]
          exact (chartAt H x).map_source (mem_chart_source H x)
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with v hv
        change I (chartAt H x ((chartAt H x).symm (Φ.symm (I'.symm v)))) = I (Φ.symm (I'.symm v))
        rw [(chartAt H x).right_inv hv]
      exact hΦ.congr_of_eventuallyEq heq (by
        change I (chartAt H x ((chartAt H x).symm (Φ.symm (I'.symm (I' (Φ (chartAt H x x))))))) =
          I (Φ.symm (I'.symm (I' (Φ (chartAt H x x)))))
        rw [I'.left_inv, Φ.symm_apply_apply,
          (chartAt H x).right_inv ((chartAt H x).map_source (mem_chart_source H x))]) }


private theorem orientable_iff_of_diffeomorph
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
    (Φ : M ≃ₘ^∞⟮I, J⟯ N) (hEF : Module.finrank ℝ E = Module.finrank ℝ F) :
    Orientable I M ↔ Orientable J N := by
  constructor
  · rintro ⟨⟨o⟩⟩
    exact ⟨⟨(o.reindex (finCongr hEF)).pullback (Φ.symm.contMDiff.of_le (by simp))
      (fun _ ↦ Φ.symm.isInvertible_mfderiv (by simp)) (Fintype.card_fin _)⟩⟩
  · rintro ⟨⟨o⟩⟩
    exact ⟨⟨(o.reindex (finCongr hEF.symm)).pullback (Φ.contMDiff.of_le (by simp))
      (fun _ ↦ Φ.isInvertible_mfderiv (by simp)) (Fintype.card_fin _)⟩⟩

private theorem compactSpace_smoothMappingTorus
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] {n : ℕ∞ω}
    (φ : M ≃ₘ^n⟮I, I⟯ M) : CompactSpace (SmoothMappingTorus φ) := by
  refine isCompact_univ_iff.1 <|
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).image
      (SmoothMappingTorus.continuous_uncurry_mk φ) |>.of_isClosed_subset isClosed_univ ?_
  intro z _
  obtain ⟨⟨t, x⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective φ z
  refine ⟨(t - ⌊t⌋, (φ ^ ⌊t⌋) x),
    ⟨⟨sub_nonneg.2 (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩, mem_univ _⟩, ?_⟩
  change SmoothMappingTorus.mk φ (t - ⌊t⌋) ((φ ^ ⌊t⌋) x) = SmoothMappingTorus.mk φ t x
  rw [← SmoothMappingTorus.mk_add_intCast, sub_add_cancel]

private theorem connectedSpace_smoothMappingTorus
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [ConnectedSpace M] {n : ℕ∞ω}
    (φ : M ≃ₘ^n⟮I, I⟯ M) : ConnectedSpace (SmoothMappingTorus φ) :=
  (SmoothMappingTorus.uncurry_mk_surjective φ).connectedSpace
    (SmoothMappingTorus.continuous_uncurry_mk φ)

end Helpers

/-! ### 2. Trivial and Twisted Sphere Bundles Over `S¹` -/

section SphereProdCircle

/-- The trivial `(n - 1)`-sphere bundle over the circle, `Sⁿ⁻¹ × S¹`, as a smooth `n`-manifold
modelled on `EuclideanSpace ℝ (Fin n)`. -/
@[ext]
structure SphereProdCircle (n : ℕ) where
  /-- Underlying point in `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle`. -/
  point : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle

namespace SphereProdCircle

instance (n : ℕ) : TopologicalSpace (SphereProdCircle n) :=
  TopologicalSpace.induced SphereProdCircle.point inferInstance

/-- Homeomorphism identifying `SphereProdCircle n` with `Sⁿ⁻¹ × UnitAddCircle`. -/
@[expose] def homeomorph (n : ℕ) :
    SphereProdCircle n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle where
  toFun := SphereProdCircle.point
  invFun := SphereProdCircle.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem homeomorph_apply (n : ℕ) (x : SphereProdCircle n) : homeomorph n x = x.point := rfl

@[simp]
theorem homeomorph_symm_apply (n : ℕ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle) :
    (homeomorph n).symm p = ⟨p⟩ := rfl

instance (n : ℕ) : T2Space (SphereProdCircle n) := (homeomorph n).symm.t2Space

instance (n : ℕ) : CompactSpace (SphereProdCircle n) :=
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  (homeomorph n).symm.compactSpace

instance (n : ℕ) : SecondCountableTopology (SphereProdCircle n) :=
  (homeomorph n).isEmbedding.secondCountableTopology

instance (n : ℕ) [NeZero n] : Nonempty (SphereProdCircle n) :=
  ⟨⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩, 0⟩⟩⟩

end SphereProdCircle

/-- For `2 ≤ n`, `SphereProdCircle n` (`Sⁿ⁻¹ × S¹`) is connected. -/
theorem connectedSpace_sphereProdCircle {n : ℕ} (hn : 2 ≤ n) :
    ConnectedSpace (SphereProdCircle n) := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    connectedSpace_euclideanSphere (by omega)
  exact (SphereProdCircle.homeomorph n).symm.surjective.connectedSpace
    (SphereProdCircle.homeomorph n).symm.continuous

instance (n : ℕ) : ConnectedSpace (SphereProdCircle (n + 2)) :=
  connectedSpace_sphereProdCircle (by omega)

@[instance_reducible]
instance instChartedSpaceSphereProdCircle (n : ℕ) [NeZero n] :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (SphereProdCircle n) :=
  let _ := (prodRealDiffeomorph n).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
    (by simp)
  let _ := ChartedSpace.comp (EuclideanSpace ℝ (Fin n))
    (ModelProd (EuclideanSpace ℝ (Fin (n - 1))) ℝ)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle)
  (SphereProdCircle.homeomorph n).pullbackChartedSpace

instance instIsManifoldSphereProdCircle (n : ℕ) [NeZero n] :
    IsManifold (𝓡 n) ∞ (SphereProdCircle n) :=
  let _ := (prodRealDiffeomorph n).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
    (by simp)
  let _ := ChartedSpace.comp (EuclideanSpace ℝ (Fin n))
    (ModelProd (EuclideanSpace ℝ (Fin (n - 1))) ℝ)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle)
  have _ : IsManifold (𝓡 n) ∞
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle) :=
    (prodRealDiffeomorph n).isManifold_chartedSpaceComp _
  (SphereProdCircle.homeomorph n).pullback_isManifold (𝓡 n) ∞

/-- Explicit smooth diffeomorphism between `SphereProdCircle n` and the product manifold
`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle`. -/
def sphereProdCircleDiffeomorph (n : ℕ) [NeZero n] :
    SphereProdCircle n ≃ₘ^∞⟮𝓡 n, (𝓡 (n - 1)).prod 𝓘(ℝ)⟯
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle) :=
  let _ := (prodRealDiffeomorph n).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
    (by simp)
  let _ := ChartedSpace.comp (EuclideanSpace ℝ (Fin n))
    (ModelProd (EuclideanSpace ℝ (Fin (n - 1))) ℝ)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle)
  have _ : IsManifold (𝓡 n) ∞
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle) :=
    (prodRealDiffeomorph n).isManifold_chartedSpaceComp _
  ((SphereProdCircle.homeomorph n).pullbackDiffeomorph (𝓡 n) ∞).trans
    (idDiffeomorphChartedSpaceComp (prodRealDiffeomorph n) _).symm

@[simp]
theorem sphereProdCircleDiffeomorph_apply (n : ℕ) [NeZero n] (x : SphereProdCircle n) :
    sphereProdCircleDiffeomorph n x = x.point := by
  simp [sphereProdCircleDiffeomorph, idDiffeomorphChartedSpaceComp]; rfl

@[simp]
theorem sphereProdCircleDiffeomorph_symm_apply (n : ℕ) [NeZero n]
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle) :
    (sphereProdCircleDiffeomorph n).symm p = ⟨p⟩ := by
  simp [sphereProdCircleDiffeomorph, idDiffeomorphChartedSpaceComp]; rfl

/-- For `1 ≤ n` (`[NeZero n]`), `SphereProdCircle n` is orientable. -/
theorem orientable_sphereProdCircle (n : ℕ) [NeZero n] :
    Orientable (𝓡 n) (SphereProdCircle n) := by
  have : Orientable (𝓡 (n - 1)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    orientable_sphere
  have : Orientable ((𝓡 (n - 1)).prod 𝓘(ℝ))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 × UnitAddCircle) :=
    inferInstance
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      Module.finrank_self]
    exact (Nat.sub_add_cancel (NeZero.one_le (n := n))).symm
  exact (orientable_iff_of_diffeomorph (sphereProdCircleDiffeomorph n) hdim).mpr this

end SphereProdCircle

section TwistedSphereBundle

/-- Linear isometry of `EuclideanSpace ℝ (Fin n)` negating coordinate `0` (reflection across the
hyperplane perpendicular to the `0`-th standard basis vector). -/
def coordZeroReflection (n : ℕ) [NeZero n] :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ℝ ∙ EuclideanSpace.single (0 : Fin n) (1 : ℝ))ᗮ.reflection

@[simp]
theorem coordZeroReflection_symm (n : ℕ) [NeZero n] :
    (coordZeroReflection n).symm = coordZeroReflection n :=
  Submodule.reflection_symm

@[simp]
theorem coordZeroReflection_apply (n : ℕ) [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    coordZeroReflection n x i = if i = 0 then -x 0 else x i := by
  have hv : ‖EuclideanSpace.single (0 : Fin n) (1 : ℝ)‖ = 1 := by simp
  rw [coordZeroReflection, reflection_orthogonal_singleton_apply hv,
    EuclideanSpace.inner_single_left]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, map_one]
  split_ifs with hi
  · subst hi; ring
  · ring

private theorem det_coordZeroReflection (n : ℕ) [NeZero n] :
    LinearMap.det ((coordZeroReflection n : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] _).toLinearEquiv :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = -1 := by
  have hv : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z 0) h
    simp at this
  rw [← LinearEquiv.coe_det]
  exact linearEquiv_det_reflection_orthogonal_singleton hv

/-- Smooth reflection of `Sⁿ⁻¹ ⊆ EuclideanSpace ℝ (Fin n)` induced by negating coordinate `0`. -/
@[expose] def sphereReflection (n : ℕ) [NeZero n] :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₘ^∞⟮𝓡 (n - 1), 𝓡 (n - 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toEquiv :=
    { toFun := fun u ↦ ⟨coordZeroReflection n u,
        mem_sphere_zero_iff_norm.2 (by rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere])⟩
      invFun := fun u ↦ ⟨coordZeroReflection n u,
        mem_sphere_zero_iff_norm.2 (by rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere])⟩
      left_inv := fun u ↦ Subtype.ext (by
        ext i; simp only [coordZeroReflection_apply]; split_ifs with hi <;> simp [hi])
      right_inv := fun u ↦ Subtype.ext (by
        ext i; simp only [coordZeroReflection_apply]; split_ifs with hi <;> simp [hi]) }
  contMDiff_toFun :=
    ((coordZeroReflection n).toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := n - 1))).codRestrict_sphere _
  contMDiff_invFun :=
    ((coordZeroReflection n).toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_coe_sphere (n := n - 1))).codRestrict_sphere _

@[simp]
theorem coe_sphereReflection_apply (n : ℕ) [NeZero n]
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (sphereReflection n u : EuclideanSpace ℝ (Fin n)) = coordZeroReflection n u := rfl

@[simp]
theorem sphereReflection_symm (n : ℕ) [NeZero n] :
    (sphereReflection n).symm = sphereReflection n := rfl

@[simp]
theorem sphereReflection_sphereReflection (n : ℕ) [NeZero n]
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    sphereReflection n (sphereReflection n u) = u := by
  ext i
  simp only [coe_sphereReflection_apply, coordZeroReflection_apply]
  split_ifs with hi
  · subst hi; simp
  · rfl

private theorem isOrientationReversingAt_sphereReflection {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin ((n - 1) + 1)) :=
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr (Nat.sub_add_cancel (NeZero.one_le (n := n))).symm)).orientation
    Manifold.Orientation.IsOrientationReversingAt oE.sphereOrientation oE.sphereOrientation
      (sphereReflection n) u := by
  intro oE
  have : NeZero (n - 1) := ⟨by omega⟩
  let r := coordZeroReflection n
  let φ := sphereReflection n
  let oS := oE.sphereOrientation
  let b₀ : Module.Basis (Fin (n - 1)) ℝ (TangentSpace (𝓡 (n - 1)) u) :=
    (EuclideanSpace.basisFun (Fin (n - 1)) ℝ).toBasis.map
      (tangentSpaceCastModel (𝓡 (n - 1)) u).symm.toLinearEquiv
  let b : Module.Basis (Fin (n - 1)) ℝ (TangentSpace (𝓡 (n - 1)) u) :=
    b₀.adjustToOrientation (oS.orientationAt u)
  have hb : b.orientation = oS.orientationAt u := Basis.orientation_adjustToOrientation _ _
  let D : TangentSpace (𝓡 (n - 1)) u ≃L[ℝ] TangentSpace (𝓡 (n - 1)) (φ u) :=
    (φ.isLocalDiffeomorph u).mfderivToContinuousLinearEquiv (by simp)
  let b' : Module.Basis (Fin (n - 1)) ℝ (TangentSpace (𝓡 (n - 1)) (φ u)) :=
    b.map D.toLinearEquiv
  have hbb' (i : Fin (n - 1)) : mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) φ u (b i) = b' i := by
    rw [← (φ.isLocalDiffeomorph u).mfderivToContinuousLinearEquiv_coe (by simp)]
    rfl
  rw [Manifold.Orientation.isOrientationReversingAt_iff_of_basis b b' hbb', iff_true_left hb,
    oE.orientation_eq_neg_orientationAt_sphereOrientation_iff]
  have hι (w : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin n)) (n := n - 1) (m := 1)
      w).mdifferentiableAt one_ne_zero
  have hd (v : TangentSpace (𝓡 (n - 1)) u) :
      mvfderiv (𝓡 (n - 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
          EuclideanSpace ℝ (Fin n)) (φ u) (mfderiv (𝓡 (n - 1)) (𝓡 (n - 1)) φ u v) =
        r (mvfderiv (𝓡 (n - 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
          EuclideanSpace ℝ (Fin n)) u v) := by
    rw [← mvfderiv_comp_apply u (hι _) ((φ.contMDiff u).mdifferentiableAt (by simp)),
      show ((↑) ∘ φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) =
        (r.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘
          (↑) from funext (coe_sphereReflection_apply n)]
    exact (r.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).mvfderiv_comp_apply (hι u) v
  let tuple : Fin ((n - 1) + 1) → EuclideanSpace ℝ (Fin n) :=
    Fin.cons (u : EuclideanSpace ℝ (Fin n)) fun i ↦
      mvfderiv (𝓡 (n - 1)) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
        EuclideanSpace ℝ (Fin n)) u (b i)
  have htuple : (Fin.cons ((φ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      EuclideanSpace ℝ (Fin n)) fun i ↦ mvfderiv (𝓡 (n - 1)) ((↑) : Metric.sphere (0 :
      EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) (φ u) (b' i)) =
      r ∘ tuple := by
    ext i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · simp only [Fin.cons_zero, comp_apply, tuple, φ, r, coe_sphereReflection_apply]
    · simp only [Fin.cons_succ, comp_apply, tuple, ← hbb', hd]
  rw [htuple]
  have hmap : _root_.Orientation.map (Fin ((n - 1) + 1)) r.toLinearEquiv oE = -oE := by
    rw [(_root_.Orientation.map_eq_neg_iff_det_neg oE r.toLinearEquiv (by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin]
      exact Nat.sub_add_cancel (NeZero.one_le (n := n)))), det_coordZeroReflection]
    norm_num
  have hvol := oE.volumeForm_map r (r ∘ tuple)
  rw [hmap, _root_.Orientation.volumeForm_neg_orientation, neg_apply,
    show r.symm ∘ (r ∘ tuple) = tuple from funext fun i ↦ r.symm_apply_apply (tuple i)] at hvol
  have hpos : 0 < oE.volumeForm tuple :=
    (oE.orientation_eq_orientationAt_sphereOrientation_iff b).1 hb
  linarith

/-- The twisted `(n - 1)`-sphere bundle over `S¹`, realized as the smooth mapping torus of the
coordinate-`0` reflection `sphereReflection n`. -/
@[ext]
structure TwistedSphereBundle (n : ℕ) [NeZero n] where
  /-- Underlying point of `SmoothMappingTorus (sphereReflection n)`. -/
  point : SmoothMappingTorus (sphereReflection n)

namespace TwistedSphereBundle

instance (n : ℕ) [NeZero n] : TopologicalSpace (TwistedSphereBundle n) :=
  TopologicalSpace.induced TwistedSphereBundle.point inferInstance

/-- Homeomorphism identifying `TwistedSphereBundle n` with
`SmoothMappingTorus (sphereReflection n)`. -/
@[expose] def homeomorph (n : ℕ) [NeZero n] :
    TwistedSphereBundle n ≃ₜ SmoothMappingTorus (sphereReflection n) where
  toFun := TwistedSphereBundle.point
  invFun := TwistedSphereBundle.mk
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.2 continuous_id

@[simp]
theorem homeomorph_apply (n : ℕ) [NeZero n] (x : TwistedSphereBundle n) :
    homeomorph n x = x.point := rfl

@[simp]
theorem homeomorph_symm_apply (n : ℕ) [NeZero n]
    (p : SmoothMappingTorus (sphereReflection n)) :
    (homeomorph n).symm p = ⟨p⟩ := rfl

instance (n : ℕ) [NeZero n] : T2Space (TwistedSphereBundle n) := (homeomorph n).symm.t2Space

instance (n : ℕ) [NeZero n] : CompactSpace (TwistedSphereBundle n) :=
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : CompactSpace (SmoothMappingTorus (sphereReflection n)) :=
    compactSpace_smoothMappingTorus (sphereReflection n)
  (homeomorph n).symm.compactSpace

instance (n : ℕ) [NeZero n] : SecondCountableTopology (TwistedSphereBundle n) :=
  (homeomorph n).isEmbedding.secondCountableTopology

instance (n : ℕ) [NeZero n] : Nonempty (TwistedSphereBundle n) :=
  ⟨⟨SmoothMappingTorus.mk (sphereReflection n) 0 ⟨EuclideanSpace.single 0 1, by simp⟩⟩⟩

end TwistedSphereBundle

/-- For `2 ≤ n`, `TwistedSphereBundle n` (`Sⁿ⁻¹ ×~ S¹`) is connected. -/
theorem connectedSpace_twistedSphereBundle {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ConnectedSpace (TwistedSphereBundle n) := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    connectedSpace_euclideanSphere (by omega)
  have : ConnectedSpace (SmoothMappingTorus (sphereReflection n)) :=
    connectedSpace_smoothMappingTorus (sphereReflection n)
  exact (TwistedSphereBundle.homeomorph n).symm.surjective.connectedSpace
    (TwistedSphereBundle.homeomorph n).symm.continuous

instance (n : ℕ) : ConnectedSpace (TwistedSphereBundle (n + 2)) :=
  connectedSpace_twistedSphereBundle (by omega)

@[instance_reducible]
instance instChartedSpaceTwistedSphereBundle (n : ℕ) [NeZero n] :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (TwistedSphereBundle n) :=
  let _ := (realProdDiffeomorph n).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
    (by simp)
  let _ := ChartedSpace.comp (EuclideanSpace ℝ (Fin n))
    (ModelProd ℝ (EuclideanSpace ℝ (Fin (n - 1)))) (SmoothMappingTorus (sphereReflection n))
  (TwistedSphereBundle.homeomorph n).pullbackChartedSpace

instance instIsManifoldTwistedSphereBundle (n : ℕ) [NeZero n] :
    IsManifold (𝓡 n) ∞ (TwistedSphereBundle n) :=
  let _ := (realProdDiffeomorph n).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
    (by simp)
  let _ := ChartedSpace.comp (EuclideanSpace ℝ (Fin n))
    (ModelProd ℝ (EuclideanSpace ℝ (Fin (n - 1)))) (SmoothMappingTorus (sphereReflection n))
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have _ : IsManifold (𝓡 n) ∞ (SmoothMappingTorus (sphereReflection n)) :=
    (realProdDiffeomorph n).isManifold_chartedSpaceComp _
  (TwistedSphereBundle.homeomorph n).pullback_isManifold (𝓡 n) ∞

/-- Explicit smooth diffeomorphism between `TwistedSphereBundle n` and
`TauCeti.SmoothMappingTorus (sphereReflection n)`. -/
def twistedSphereBundleDiffeomorph (n : ℕ) [NeZero n] :
    TwistedSphereBundle n ≃ₘ^∞⟮𝓡 n, 𝓘(ℝ).prod (𝓡 (n - 1))⟯
      SmoothMappingTorus (sphereReflection n) :=
  let _ := (realProdDiffeomorph n).toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
    (by simp)
  let _ := ChartedSpace.comp (EuclideanSpace ℝ (Fin n))
    (ModelProd ℝ (EuclideanSpace ℝ (Fin (n - 1)))) (SmoothMappingTorus (sphereReflection n))
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have _ : IsManifold (𝓡 n) ∞ (SmoothMappingTorus (sphereReflection n)) :=
    (realProdDiffeomorph n).isManifold_chartedSpaceComp _
  ((TwistedSphereBundle.homeomorph n).pullbackDiffeomorph (𝓡 n) ∞).trans
    (idDiffeomorphChartedSpaceComp (realProdDiffeomorph n) _).symm

@[simp]
theorem twistedSphereBundleDiffeomorph_apply (n : ℕ) [NeZero n] (x : TwistedSphereBundle n) :
    twistedSphereBundleDiffeomorph n x = x.point := by
  simp [twistedSphereBundleDiffeomorph, idDiffeomorphChartedSpaceComp]; rfl

@[simp]
theorem twistedSphereBundleDiffeomorph_symm_apply (n : ℕ) [NeZero n]
    (p : SmoothMappingTorus (sphereReflection n)) :
    (twistedSphereBundleDiffeomorph n).symm p = ⟨p⟩ := by
  simp [twistedSphereBundleDiffeomorph, idDiffeomorphChartedSpaceComp]; rfl

/-- For `2 ≤ n`, `TwistedSphereBundle n` is not orientable, because the fiber monodromy
`sphereReflection n` reverses the orientation of the connected fiber `Sⁿ⁻¹`. -/
theorem not_orientable_twistedSphereBundle {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ Orientable (𝓡 n) (TwistedSphereBundle n) := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    connectedSpace_euclideanSphere (by omega)
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin ((n - 1) + 1)) :=
    ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr (Nat.sub_add_cancel (NeZero.one_le (n := n))).symm)).orientation
  let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  have hnot := SmoothMappingTorus.not_orientable_of_isOrientationReversingAt
    (sphereReflection n) oE.sphereOrientation
    (isOrientationReversingAt_sphereReflection hn u₀)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (n - 1))) := by
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    exact (Nat.add_sub_cancel' (NeZero.one_le (n := n))).symm
  intro hOr
  exact hnot ((orientable_iff_of_diffeomorph (twistedSphereBundleDiffeomorph n) hdim).mp hOr)

/-- For `2 ≤ n`, `SphereProdCircle n` and `TwistedSphereBundle n` are not smoothly diffeomorphic. -/
theorem isEmpty_sphereProdCircle_diffeomorph_twistedSphereBundle {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    IsEmpty (SphereProdCircle n ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ TwistedSphereBundle n) :=
  ⟨fun Φ ↦ not_orientable_twistedSphereBundle hn
    ((orientable_iff_of_diffeomorph Φ rfl).mp (orientable_sphereProdCircle n))⟩

end TwistedSphereBundle

/-! ### 3. Ball Relocation, Associativity, `IsSphereOrBundleSum`, and Connected-Sum Closure -/

section BallRelocationAndAssoc

private theorem not_compactSpace_euclideanSpace (n : ℕ) [NeZero n] :
    ¬ CompactSpace (EuclideanSpace ℝ (Fin n)) := by
  intro _
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (isCompact_univ (X := EuclideanSpace ℝ (Fin n))).isBounded
  have hle := hC ((|C| + 1) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) (mem_univ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), PiLp.norm_single, norm_one,
    mul_one] at hle
  linarith [le_abs_self C]

private theorem exists_notMem_range_of_isOpenEmbedding {n : ℕ} [NeZero n]
    {N : Type*} [TopologicalSpace N] [CompactSpace N]
    {b : EuclideanSpace ℝ (Fin n) → N} (hb : IsOpenEmbedding b) :
    ∃ p : N, p ∉ range b := by
  by_contra h
  push Not at h
  have hsurj : Function.Surjective b := h
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ N :=
    (hb.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr (Set.range_eq_univ.2 hsurj))).trans
      (Homeomorph.Set.univ N)
  exact not_compactSpace_euclideanSpace n e.symm.compactSpace

private theorem exists_isOpenEmbedding_isLocalDiffeomorph_subset {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ e : EuclideanSpace ℝ (Fin n) → M,
      e 0 = x ∧ range e ⊆ U ∧ IsOpenEmbedding e ∧
        IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e := by
  let V : Opens M := ⟨U, hU⟩
  have : IsManifold (𝓡 n) ((⊤ : ℕ∞) : ℕ∞ω) V := inferInstanceAs (IsManifold (𝓡 n) ∞ V)
  obtain ⟨e₀, he0, he, de⟩ := exists_isOpenEmbedding_isLocalDiffeomorph
    (F := EuclideanSpace ℝ (Fin n)) (n := (⊤ : ℕ∞)) (⟨x, hx⟩ : V)
  refine ⟨Subtype.val ∘ e₀, congrArg Subtype.val he0, ?_,
    V.isOpen.isOpenEmbedding_subtypeVal.comp he, fun v ↦
      (de v).comp (hg := isLocalDiffeomorph_subtype_val (e₀ v))⟩
  rintro _ ⟨v, rfl⟩
  exact (e₀ v).2

private theorem det_fderiv_chartAt_comp_ne_zero {n : ℕ}
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {b : EuclideanSpace ℝ (Fin n) → N}
    (db : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b) :
    (fderiv ℝ (chartAt (EuclideanSpace ℝ (Fin n)) (b 0) ∘ b) 0).det ≠ 0 := by
  set c := chartAt (EuclideanSpace ℝ (Fin n)) (b 0)
  have hc : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ c (b 0) :=
    c.isLocalDiffeomorphAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      (mem_chart_source _ _)
  have hcomp : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (c ∘ b) 0 := (db 0).comp (hg := hc)
  let e : TangentSpace (𝓡 n) (0 : EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      TangentSpace (𝓡 n) ((c ∘ b) 0) :=
    hcomp.mfderivToContinuousLinearEquiv (by simp)
  let e' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((tangentSpaceCastModel (𝓡 n) (0 : EuclideanSpace ℝ (Fin n))).symm.trans e).trans
      (tangentSpaceCastModel (𝓡 n) ((c ∘ b) 0))
  have he : (e' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
      fderiv ℝ (c ∘ b) 0 := by
    ext v i
    have hv := DFunLike.congr_fun (hcomp.mfderivToContinuousLinearEquiv_coe (by simp)) v
    rw [mfderiv_eq_fderiv] at hv
    exact congrArg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hv
  rw [← he, ContinuousLinearMap.det]
  have he_coe : ((e' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = e'.toLinearEquiv := rfl
  rw [he_coe, ← LinearEquiv.coe_det]
  exact Units.ne_zero _

/-- **Ball relocation on a closed connected manifold**: replacing the second ball `b` in
`ConnectedSum a b` by any other coordinate ball `b'` on a closed connected Hausdorff smooth
`n`-manifold (`1 ≤ n`, not necessarily orientable) preserves the diffeomorphism type up to
possibly reflecting the first ball `a`. -/
private theorem nonempty_diffeomorph_connectedSum_right_relocate {n : ℕ} [NeZero n]
    {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {a : EuclideanSpace ℝ (Fin n) → M} {b b' : EuclideanSpace ℝ (Fin n) → N}
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b) (hb' : IsOpenEmbedding b')
    (da : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ a)
    (db : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b)
    (db' : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b') :
    ∃ (a' : EuclideanSpace ℝ (Fin n) → M) (ha' : IsOpenEmbedding a'),
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ a' ∧
        let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) ha hb
        let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) ha' hb'
        Nonempty (ConnectedSum a b ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ ConnectedSum a' b') := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨Ψ, -, -, -, hΨ⟩ := exists_diffeotopy_final_apply_eq (I := 𝓡 n) (n := ∞) (m := ⊤)
    le_top le_rfl (b 0) (b' 0)
  let b₁ : E → N := Ψ.final ∘ b
  have hb₁ : IsOpenEmbedding b₁ := Ψ.final.toHomeomorph.isOpenEmbedding.comp hb
  have db₁ : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b₁ :=
    fun v ↦ (db v).comp (hg := Ψ.final.isLocalDiffeomorph _)
  let f₁ := SmoothEmbedding.id.compLocalDiffeomorph b₁ db₁ hb₁.isEmbedding
  let f₂ := SmoothEmbedding.id.compLocalDiffeomorph b' db' hb'.isEmbedding
  have hf0 : f₁ 0 = f₂ 0 := by simpa [f₁, f₂, b₁] using hΨ
  have hf1_coe : ⇑f₁ = b₁ := by simp [f₁]
  have hf2_coe : ⇑f₂ = b' := by simp [f₂]
  have hd1 : (fderiv ℝ (chartAt E (f₁ 0) ∘ f₁) 0).det ≠ 0 := by
    rw [hf1_coe]; exact det_fderiv_chartAt_comp_ne_zero db₁
  have hd2 : (fderiv ℝ (chartAt E (f₁ 0) ∘ f₂) 0).det ≠ 0 := by
    rw [hf0, hf2_coe]; exact det_fderiv_chartAt_comp_ne_zero db'
  have hmul_ne : (fderiv ℝ (chartAt E (f₁ 0) ∘ f₁) 0).det *
      (fderiv ℝ (chartAt E (f₁ 0) ∘ f₂) 0).det ≠ 0 :=
    mul_ne_zero hd1 hd2
  by_cases hpos : 0 < (fderiv ℝ (chartAt E (f₁ 0) ∘ f₁) 0).det *
      (fderiv ℝ (chartAt E (f₁ 0) ∘ f₂) 0).det
  · obtain ⟨Φ, -, -, -, hΦ⟩ := f₁.exists_diffeotopy_eqOn_of_det_chartAt_mul_pos f₂ hf0 hpos
      (isCompact_closedBall (0 : E) 1)
    have hφ : ((Ψ.final.trans Φ.final) ∘ b) =ᶠ[𝓝 0] b' :=
      Filter.eventuallyEq_of_mem (closedBall_mem_nhds 0 one_pos) fun v hv ↦ by
        simpa [f₁, f₂, b₁] using hΦ hv
    exact ⟨a, ha, da,
      ConnectedSum.nonempty_diffeomorph_of_eventuallyEq (Diffeomorph.refl (𝓡 n) M ∞)
        (Ψ.final.trans Φ.final) Filter.EventuallyEq.rfl hφ ha hb ha hb' da db da db'⟩
  · have hneg : (fderiv ℝ (chartAt E (f₁ 0) ∘ f₁) 0).det *
        (fderiv ℝ (chartAt E (f₁ 0) ∘ f₂) 0).det < 0 :=
      lt_of_le_of_ne (not_lt.1 hpos) hmul_ne
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_eq_succ (instFactFinrankEuclideanSpacePredSucc n).out
    obtain ⟨R, hR⟩ := TauCeti.exists_det_neg (F := E)
    let bR := b ∘ R; let b₁R := b₁ ∘ R; let aR := a ∘ R
    have hbR := hb.comp_linearIsometryEquiv R; have dbR := db.comp_linearIsometryEquiv R
    have haR := ha.comp_linearIsometryEquiv R; have daR := da.comp_linearIsometryEquiv R
    have hb₁R := hb₁.comp_linearIsometryEquiv R; have db₁R := db₁.comp_linearIsometryEquiv R
    let f₁R := SmoothEmbedding.id.compLocalDiffeomorph b₁R db₁R hb₁R.isEmbedding
    have hf1R_coe : ⇑f₁R = b₁R := by simp [f₁R]
    have hfR0 : f₁R 0 = f₂ 0 := by simpa [f₁R, b₁R, f₁] using hf0
    have hfderivR : fderiv ℝ (chartAt E (f₁R 0) ∘ f₁R) 0 =
        (fderiv ℝ (chartAt E (f₁ 0) ∘ f₁) 0) ∘L R.toContinuousLinearEquiv := by
      rw [hfR0, ← hf0, hf1R_coe, hf1_coe]
      have hcomp : (chartAt E (b₁ 0) ∘ b₁R) =
          (chartAt E (b₁ 0) ∘ b₁) ∘ R.toContinuousLinearEquiv := rfl
      rw [hcomp, ContinuousLinearEquiv.comp_right_fderiv]
      simp
    have hdetR : (fderiv ℝ (chartAt E (f₁R 0) ∘ f₁R) 0).det =
        (fderiv ℝ (chartAt E (f₁ 0) ∘ f₁) 0).det *
          LinearMap.det (R.toContinuousLinearEquiv : E →ₗ[ℝ] E) := by
      rw [hfderivR, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
        LinearMap.det_comp]
      rfl
    have hposR : 0 < (fderiv ℝ (chartAt E (f₁R 0) ∘ f₁R) 0).det *
        (fderiv ℝ (chartAt E (f₁ 0) ∘ f₂) 0).det := by
      rw [hdetR, mul_right_comm]
      exact mul_pos_of_neg_of_neg hneg hR
    obtain ⟨Φ, -, -, -, hΦ⟩ := f₁R.exists_diffeotopy_eqOn_of_det_chartAt_mul_pos f₂ hfR0
      (by simpa only [hfR0, ← hf0] using hposR) (isCompact_closedBall (0 : E) 1)
    have hφ : ((Ψ.final.trans Φ.final) ∘ bR) =ᶠ[𝓝 0] b' :=
      Filter.eventuallyEq_of_mem (closedBall_mem_nhds 0 one_pos) fun v hv ↦ by
        simpa [f₁R, f₂, b₁R, b₁, bR] using hΦ hv
    let _ := ConnectedSum.chartedSpace (H := E) ha hb
    let _ := ConnectedSum.chartedSpace (H := E) haR hbR
    let _ := ConnectedSum.chartedSpace (H := E) haR hb'
    obtain ⟨ψ⟩ := ConnectedSum.nonempty_diffeomorph_of_eventuallyEq (Diffeomorph.refl (𝓡 n) M ∞)
      (Ψ.final.trans Φ.final) Filter.EventuallyEq.rfl hφ haR hbR haR hb' daR dbR daR db'
    exact ⟨aR, haR, daR, ⟨(ConnectedSum.compLinearIsometryEquivDiffeomorph R ha hb da db).trans ψ⟩⟩

/-- **Sphere unit for `IsConnectedSumOf`**: a smooth connected sum of a Hausdorff smooth
`n`-manifold `A` (`1 ≤ n`) with `Sⁿ` along arbitrary coordinate balls is smoothly diffeomorphic
to `A`. -/
theorem nonempty_diffeomorph_of_isConnectedSumOf_sphere {n : ℕ} [NeZero n]
    {M A : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace A] [T2Space A] [ChartedSpace (EuclideanSpace ℝ (Fin n)) A]
    [IsManifold (𝓡 n) ∞ A]
    (h : IsConnectedSumOf (𝓡 n) ⊤ M A (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ A) := by
  obtain ⟨e, s, he, hs, de, ds, ⟨Φ⟩⟩ := (isConnectedSumOf_iff _ _ _ _ _).mp h
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    connectedSpace_euclideanSphere (by have := NeZero.pos n; omega)
  let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) he hs
  obtain ⟨e', he', de', ⟨χ⟩⟩ := nonempty_diffeomorph_connectedSum_right_relocate
    he hs (isOpenEmbedding_sphereBall v) de ds (isLocalDiffeomorph_sphereBall v ∞)
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) he'
    (isOpenEmbedding_sphereBall v)
  exact ⟨Φ.symm.trans (χ.trans (connectedSumSphereDiffeomorph he' de' v))⟩

/-- **Associativity of `IsConnectedSumOf`**: if `AB` is a smooth connected sum of `A` and `B`, and
`M` is a smooth connected sum of `AB` and `C` (for closed connected Hausdorff smooth `n`-manifolds
with `2 ≤ n`), then there exists a closed connected Hausdorff smooth `n`-manifold `N` which is a
connected sum of `B` and `C` such that `M` is a connected sum of `A` and `N`. -/
theorem exists_isConnectedSumOf_assoc {n : ℕ} (hn : 2 ≤ n)
    {M AB A B C : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace AB] [T2Space AB] [ChartedSpace (EuclideanSpace ℝ (Fin n)) AB]
    [IsManifold (𝓡 n) ∞ AB]
    [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) A] [IsManifold (𝓡 n) ∞ A]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
    [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) C] [IsManifold (𝓡 n) ∞ C]
    (hAB : IsConnectedSumOf (𝓡 n) ⊤ AB A B) (hM : IsConnectedSumOf (𝓡 n) ⊤ M AB C) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ConnectedSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : IsManifold (𝓡 n) ∞ N),
      IsConnectedSumOf (𝓡 n) ⊤ N B C ∧ IsConnectedSumOf (𝓡 n) ⊤ M A N := by
  have : NeZero n := ⟨by omega⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  obtain ⟨a, b, ha, hb, da, db, ⟨φ₁⟩⟩ := (isConnectedSumOf_iff _ _ _ _ _).mp hAB
  obtain ⟨d, c, hd, hc, dd, dc, ⟨φ₂⟩⟩ := (isConnectedSumOf_iff _ _ _ _ _).mp hM
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) ha hb
  have _ : IsManifold (𝓡 n) ∞ (ConnectedSum a b) := ConnectedSum.isManifold ha hb da db
  have _ : T2Space (ConnectedSum a b) := ConnectedSum.t2Space ha hb
  have _ : CompactSpace (ConnectedSum a b) := ConnectedSum.compactSpace ha hb
  have _ : ConnectedSpace (ConnectedSum a b) := ConnectedSum.connectedSpace hrank ha hb
  have _ : CompactSpace AB := φ₁.toHomeomorph.compactSpace
  have _ : ConnectedSpace AB := φ₁.toHomeomorph.surjective.connectedSpace φ₁.continuous
  obtain ⟨p, hp⟩ := exists_notMem_range_of_isOpenEmbedding hb
  have hp0 : p ∈ ({b 0}ᶜ : Set B) := fun h ↦ hp ⟨0, (mem_singleton_iff.1 h).symm⟩
  obtain ⟨b', hb'0, hb'sub, hb', db'⟩ :=
    exists_isOpenEmbedding_isLocalDiffeomorph_subset (n := n) isOpen_compl_singleton hp0
  have hbb' : b' 0 ∉ range b := hb'0 ▸ hp
  have hb'b : b 0 ∉ range b' := fun ⟨v, hv⟩ ↦ hb'sub (mem_range_self v) hv
  have _ : T1Space (ConnectedSum a b) := inferInstance
  let d' : EuclideanSpace ℝ (Fin n) → AB := φ₁ ∘ ConnectedSum.inrBall a b b' hb'b
  have hd' : IsOpenEmbedding d' :=
    φ₁.toHomeomorph.isOpenEmbedding.comp (ConnectedSum.isOpenEmbedding_inrBall ha hb hb'b hb')
  have dd' : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ d' := fun v ↦
    (ConnectedSum.isLocalDiffeomorph_inrBall ha hb da db hb'b db' v).comp
      (hg := φ₁.isLocalDiffeomorph _)
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) hd hc
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) hc hd
  obtain ⟨c', hc', dc', ⟨ψ_reloc⟩⟩ := nonempty_diffeomorph_connectedSum_right_relocate
    hc hd hd' dc dd dd'
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) hc' hd'
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) hd' hc'
  let h1 := (ConnectedSum.commDiffeomorph hd hc dd dc).trans
    (ψ_reloc.trans (ConnectedSum.commDiffeomorph hc' hd' dc' dd'))
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n))
    (ConnectedSum.isOpenEmbedding_inrBall ha hb hb'b hb') hc'
  obtain ⟨h2⟩ := ConnectedSum.nonempty_diffeomorph_of_eventuallyEq
    (e₁' := ConnectedSum.inrBall a b b' hb'b) (e₂' := c')
    φ₁.symm (Diffeomorph.refl (𝓡 n) C ∞) (Filter.Eventually.of_forall fun v ↦ by simp [d'])
    (Filter.Eventually.of_forall fun _ ↦ rfl) hd' hc'
    (ConnectedSum.isOpenEmbedding_inrBall ha hb hb'b hb') hc' dd' dc'
    (ConnectedSum.isLocalDiffeomorph_inrBall ha hb da db hb'b db') dc'
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) hb' hc'
  have _ : T2Space (ConnectedSum b' c') := ConnectedSum.t2Space hb' hc'
  have _ : CompactSpace (ConnectedSum b' c') := ConnectedSum.compactSpace hb' hc'
  have _ : ConnectedSpace (ConnectedSum b' c') := ConnectedSum.connectedSpace hrank hb' hc'
  have _ : IsManifold (𝓡 n) ∞ (ConnectedSum b' c') := ConnectedSum.isManifold hb' hc' db' dc'
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) ha
    (ConnectedSum.isOpenEmbedding_inlBall hb' hc' hbb' hb)
  let h3 := ConnectedSum.assocDiffeomorph hbb' hb'b ha hb hb' hc' da db db' dc'
  let ψ := ((h3.symm.trans h2.symm).trans h1.symm).trans φ₂
  refine ⟨ConnectedSum b' c', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, isConnectedSumOf_of_diffeomorph hb' hc' db' dc'
      (Diffeomorph.refl (𝓡 n) (ConnectedSum b' c') ∞), ?_⟩
  exact isConnectedSumOf_of_diffeomorph ha (ConnectedSum.isOpenEmbedding_inlBall hb' hc' hbb' hb)
    da (ConnectedSum.isLocalDiffeomorph_inlBall hb' hc' db' dc' hbb' db) ψ

end BallRelocationAndAssoc

section IsSphereOrBundleSum

/-- Every iterated connected sum of connected smooth `n`-manifolds (`2 ≤ n`) is connected. -/
theorem isIteratedConnectedSum_connectedSpace {n : ℕ} (hn : 2 ≤ n)
    {k : ℕ} {P : Fin k → Type}
    [∀ i, TopologicalSpace (P i)] [∀ i, T1Space (P i)]
    [∀ i, ConnectedSpace (P i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i)]
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hPM : IsIteratedConnectedSum n P M) : ConnectedSpace M := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  induction k generalizing M with
  | zero =>
    obtain ⟨φ⟩ := (isIteratedConnectedSum_zero_iff P).mp hPM
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      connectedSpace_euclideanSphere (by omega)
    exact φ.symm.toHomeomorph.surjective.connectedSpace φ.symm.continuous
  | succ k ih =>
    obtain ⟨N, _, _, _, _, _, hPN, hMPN⟩ := (isIteratedConnectedSum_succ_iff P).mp hPM
    have : ConnectedSpace N := ih hPN
    obtain ⟨e₁, e₂, h₁, h₂, -, -, ⟨φ⟩⟩ := (isConnectedSumOf_iff _ _ _ _ _).mp hMPN
    let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) h₁ h₂
    have : ConnectedSpace (ConnectedSum e₁ e₂) := ConnectedSum.connectedSpace hrank h₁ h₂
    exact φ.toHomeomorph.surjective.connectedSpace φ.continuous

private abbrev bundleFactor (n : ℕ) [NeZero n] (b : Bool) : Type :=
  Bool.rec (TwistedSphereBundle n) (SphereProdCircle n) b

private instance (n : ℕ) [NeZero n] (b : Bool) : TopologicalSpace (bundleFactor n b) :=
  match b with | false => inferInstance | true => inferInstance

private instance (n : ℕ) [NeZero n] (b : Bool) : T2Space (bundleFactor n b) :=
  match b with | false => inferInstance | true => inferInstance

private instance (n : ℕ) [NeZero n] (b : Bool) : CompactSpace (bundleFactor n b) :=
  match b with | false => inferInstance | true => inferInstance

@[instance_reducible]
private instance (n : ℕ) [NeZero n] (b : Bool) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (bundleFactor n b) :=
  match b with | false => inferInstance | true => inferInstance

private instance (n : ℕ) [NeZero n] (b : Bool) : IsManifold (𝓡 n) ∞ (bundleFactor n b) :=
  match b with | false => inferInstance | true => inferInstance

private theorem bundleFactor_connectedSpace {n : ℕ} [NeZero n] (hn : 2 ≤ n) (b : Bool) :
    ConnectedSpace (bundleFactor n b) := by
  cases b
  · exact connectedSpace_twistedSphereBundle hn
  · exact connectedSpace_sphereProdCircle hn

private theorem nonempty_diffeomorph_bundleFactor (n : ℕ) [NeZero n] (b : Bool) :
    Nonempty (bundleFactor n b ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ SphereProdCircle n) ∨
      Nonempty (bundleFactor n b ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ TwistedSphereBundle n) := by
  cases b
  · exact Or.inr ⟨Diffeomorph.refl (𝓡 n) (TwistedSphereBundle n) ∞⟩
  · exact Or.inl ⟨Diffeomorph.refl (𝓡 n) (SphereProdCircle n) ∞⟩

/-- A closed smooth `n`-manifold `M` satisfies `IsSphereOrBundleSum n M` if it is smoothly
diffeomorphic either to `Sⁿ` or (for `1 ≤ n`) to a finite iterated connected sum of copies of
`SphereProdCircle n` and `TwistedSphereBundle n`. -/
def IsSphereOrBundleSum (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Prop :=
  Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∨
    ∃ (_ : NeZero n) (k : ℕ) (P : Fin k → Type)
      (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
      (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i))
      (_ : ∀ i, IsManifold (𝓡 n) ∞ (P i)),
      1 ≤ k ∧
        (∀ i, Nonempty (P i ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ SphereProdCircle n) ∨
          Nonempty (P i ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ TwistedSphereBundle n)) ∧
        IsIteratedConnectedSum n P M

/-- Definitional unfolding of `IsSphereOrBundleSum`. -/
theorem isSphereOrBundleSum_def (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    IsSphereOrBundleSum n M ↔
      Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∨
        ∃ (_ : NeZero n) (k : ℕ) (P : Fin k → Type)
          (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
          (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i))
          (_ : ∀ i, IsManifold (𝓡 n) ∞ (P i)),
          1 ≤ k ∧
            (∀ i, Nonempty (P i ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ SphereProdCircle n) ∨
              Nonempty (P i ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ TwistedSphereBundle n)) ∧
            IsIteratedConnectedSum n P M :=
  Iff.rfl

private theorem isIteratedConnectedSum_of_diffeomorph {n k : ℕ}
    {P Q : Fin k → Type}
    [∀ i, TopologicalSpace (P i)] [∀ i, T2Space (P i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i)] [∀ i, IsManifold (𝓡 n) ∞ (P i)]
    [∀ i, TopologicalSpace (Q i)] [∀ i, T2Space (Q i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (Q i)] [∀ i, IsManifold (𝓡 n) ∞ (Q i)]
    (hPQ : ∀ i, Nonempty (P i ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Q i))
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hPM : IsIteratedConnectedSum n P M) : IsIteratedConnectedSum n Q M := by
  induction k generalizing M with
  | zero =>
    exact (isIteratedConnectedSum_zero_iff Q).mpr ((isIteratedConnectedSum_zero_iff P).mp hPM)
  | succ k ih =>
    obtain ⟨N, _, _, _, _, _, hPN, hMPN⟩ := (isIteratedConnectedSum_succ_iff P).mp hPM
    obtain ⟨φ₀⟩ := hPQ 0
    exact (isIteratedConnectedSum_succ_iff Q).mpr
      ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        ih (fun i ↦ hPQ i.succ) hPN,
        hMPN.congr (Diffeomorph.refl (𝓡 n) M ∞) φ₀ (Diffeomorph.refl (𝓡 n) N ∞)⟩

/-- Explicit disjunctive characterization of `IsSphereOrBundleSum n M` for `1 ≤ n` (`[NeZero n]`):
`M` is diffeomorphic to `Sⁿ`, or `M` is an iterated connected sum of `k ≥ 1` closed smooth
`n`-manifolds each diffeomorphic to `SphereProdCircle n` or `TwistedSphereBundle n`. -/
theorem isSphereOrBundleSum_iff_disj {n : ℕ} [NeZero n] (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    IsSphereOrBundleSum n M ↔
      Nonempty (M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∨
        ∃ (k : ℕ) (P : Fin k → Type)
          (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
          (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i))
          (_ : ∀ i, IsManifold (𝓡 n) ∞ (P i)),
          1 ≤ k ∧
            (∀ i, Nonempty (P i ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ SphereProdCircle n) ∨
              Nonempty (P i ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ TwistedSphereBundle n)) ∧
            IsIteratedConnectedSum n P M := by
  constructor
  · rintro (h | ⟨_, k, P, _, _, _, _, _, hk, hP, hPM⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hk, hP, hPM⟩
  · rintro (h | ⟨k, P, _, _, _, _, _, hk, hP, hPM⟩)
    · exact Or.inl h
    · exact Or.inr ⟨‹_›, k, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hk, hP, hPM⟩

/-- Iterated connected-sum characterization of `IsSphereOrBundleSum n M` for `1 ≤ n` (`[NeZero n]`):
`M` satisfies `IsSphereOrBundleSum n M` iff `M` is an iterated connected sum (`k ≥ 0`) of closed
smooth `n`-manifolds each diffeomorphic to `SphereProdCircle n` or `TwistedSphereBundle n`. -/
theorem isSphereOrBundleSum_iff_exists_isIteratedConnectedSum {n : ℕ} [NeZero n] (M : Type)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    IsSphereOrBundleSum n M ↔
      ∃ (k : ℕ) (P : Fin k → Type)
        (_ : ∀ i, TopologicalSpace (P i)) (_ : ∀ i, T2Space (P i))
        (_ : ∀ i, CompactSpace (P i)) (_ : ∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i))
        (_ : ∀ i, IsManifold (𝓡 n) ∞ (P i)),
        (∀ i, Nonempty (P i ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ SphereProdCircle n) ∨
          Nonempty (P i ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ TwistedSphereBundle n)) ∧
        IsIteratedConnectedSum n P M := by
  rw [isSphereOrBundleSum_iff_disj]
  constructor
  · rintro (h | ⟨k, P, _, _, _, _, _, _, hP, hPM⟩)
    · refine ⟨0, fun _ ↦ SphereProdCircle n, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, fun i ↦ i.elim0, ?_⟩
      exact (isIteratedConnectedSum_zero_iff _).mpr h
    · exact ⟨k, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hP, hPM⟩
  · rintro ⟨k, P, _, _, _, _, _, hP, hPM⟩
    cases k with
    | zero => exact Or.inl ((isIteratedConnectedSum_zero_iff P).mp hPM)
    | succ k => exact Or.inr ⟨k + 1, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, Nat.succ_pos _, hP, hPM⟩

private theorem isSphereOrBundleSum_iff_exists_bool_aux {n : ℕ} [NeZero n] (M : Type)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :
    IsSphereOrBundleSum n M ↔
      ∃ (k : ℕ) (b : Fin k → Bool),
        IsIteratedConnectedSum n (fun i ↦ bundleFactor n (b i)) M := by
  rw [isSphereOrBundleSum_iff_exists_isIteratedConnectedSum]
  constructor
  · rintro ⟨k, P, _, _, _, _, _, hP, hPM⟩
    have hb : ∀ i : Fin k, ∃ b : Bool,
        Nonempty (P i ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ bundleFactor n b) := fun i ↦ by
      rcases hP i with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    choose b hb using hb
    exact ⟨k, b, isIteratedConnectedSum_of_diffeomorph hb hPM⟩
  · rintro ⟨k, b, hPM⟩
    exact ⟨k, fun i ↦ bundleFactor n (b i), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, fun i ↦ nonempty_diffeomorph_bundleFactor n (b i), hPM⟩

/-- `IsSphereOrBundleSum` is preserved by smooth diffeomorphisms. -/
theorem IsSphereOrBundleSum.of_diffeomorph {n : ℕ}
    {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (h : IsSphereOrBundleSum n M) (Φ : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :
    IsSphereOrBundleSum n N := by
  rcases h with hS | ⟨hn, k, P, _, _, _, _, _, hk, hP, hPM⟩
  · obtain ⟨ψ⟩ := hS
    exact Or.inl ⟨Φ.symm.trans ψ⟩
  · exact Or.inr ⟨hn, k, P, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, hk, hP, hPM.trans_diffeomorph Φ⟩

/-- `IsSphereOrBundleSum` is invariant under smooth diffeomorphisms. -/
theorem IsSphereOrBundleSum.diffeomorph_iff {n : ℕ}
    {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    (Φ : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ N) :
    IsSphereOrBundleSum n M ↔ IsSphereOrBundleSum n N :=
  ⟨fun h ↦ h.of_diffeomorph Φ, fun h ↦ h.of_diffeomorph Φ.symm⟩

/-- Every `n`-sphere `Sⁿ` satisfies `IsSphereOrBundleSum n`. -/
theorem isSphereOrBundleSum_sphere (n : ℕ) :
    IsSphereOrBundleSum n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  Or.inl ⟨Diffeomorph.refl (𝓡 n) _ ∞⟩

/-- For `1 ≤ n` (`[NeZero n]`), `SphereProdCircle n` satisfies `IsSphereOrBundleSum n`. -/
theorem isSphereOrBundleSum_sphereProdCircle (n : ℕ) [NeZero n] :
    IsSphereOrBundleSum n (SphereProdCircle n) :=
  (isSphereOrBundleSum_iff_exists_bool_aux (SphereProdCircle n)).2
    ⟨1, fun _ ↦ true, isIteratedConnectedSum_one (fun _ : Fin 1 ↦ bundleFactor n true)
      (Diffeomorph.refl (𝓡 n) (SphereProdCircle n) ∞)⟩

/-- For `1 ≤ n` (`[NeZero n]`), `TwistedSphereBundle n` satisfies `IsSphereOrBundleSum n`. -/
theorem isSphereOrBundleSum_twistedSphereBundle (n : ℕ) [NeZero n] :
    IsSphereOrBundleSum n (TwistedSphereBundle n) :=
  (isSphereOrBundleSum_iff_exists_bool_aux (TwistedSphereBundle n)).2
    ⟨1, fun _ ↦ false, isIteratedConnectedSum_one (fun _ : Fin 1 ↦ bundleFactor n false)
      (Diffeomorph.refl (𝓡 n) (TwistedSphereBundle n) ∞)⟩

/-- For `2 ≤ n`, every manifold satisfying `IsSphereOrBundleSum n M` is connected. -/
theorem IsSphereOrBundleSum.connectedSpace {n : ℕ} (hn : 2 ≤ n)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (h : IsSphereOrBundleSum n M) : ConnectedSpace M := by
  rcases h with hS | ⟨_, k, P, _, _, _, _, _, _, hP, hPM⟩
  · obtain ⟨φ⟩ := hS
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      connectedSpace_euclideanSphere (by omega)
    exact φ.symm.toHomeomorph.surjective.connectedSpace φ.symm.continuous
  · have : ∀ i : Fin k, ConnectedSpace (P i) := fun i ↦ by
      rcases hP i with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
      · have : ConnectedSpace (SphereProdCircle n) := connectedSpace_sphereProdCircle hn
        exact φ.symm.toHomeomorph.surjective.connectedSpace φ.symm.continuous
      · have : ConnectedSpace (TwistedSphereBundle n) := connectedSpace_twistedSphereBundle hn
        exact φ.symm.toHomeomorph.surjective.connectedSpace φ.symm.continuous
    exact isIteratedConnectedSum_connectedSpace hn hPM

private theorem isSphereOrBundleSum_of_isIteratedConnectedSum_left {n : ℕ} (hn : 2 ≤ n)
    [NeZero n] {k : ℕ} (b : Fin k → Bool)
    {A B M : Type} [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) A] [IsManifold (𝓡 n) ∞ A]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (hPA : IsIteratedConnectedSum n (fun i ↦ bundleFactor n (b i)) A)
    (hB : IsSphereOrBundleSum n B)
    (hM : IsConnectedSumOf (𝓡 n) ⊤ M A B) :
    IsSphereOrBundleSum n M := by
  induction k generalizing A M with
  | zero =>
    obtain ⟨φ⟩ := (isIteratedConnectedSum_zero_iff _).mp hPA
    obtain ⟨ψ⟩ := nonempty_diffeomorph_of_isConnectedSumOf_sphere
      (hM.symm.congr (Diffeomorph.refl (𝓡 n) M ∞) (Diffeomorph.refl (𝓡 n) B ∞) φ)
    exact hB.of_diffeomorph ψ.symm
  | succ k ih =>
    obtain ⟨A', _, _, _, _, _, hPA', hAA'⟩ :=
      (isIteratedConnectedSum_succ_iff (fun i ↦ bundleFactor n (b i))).mp hPA
    have hconn0 : ConnectedSpace (bundleFactor n (b 0)) := bundleFactor_connectedSpace hn (b 0)
    have hconn_succ : ∀ i : Fin k, ConnectedSpace (bundleFactor n (b i.succ)) :=
      fun i ↦ bundleFactor_connectedSpace hn (b i.succ)
    have hconnA' : ConnectedSpace A' := isIteratedConnectedSum_connectedSpace hn hPA'
    obtain ⟨N, _, _, _, _, _, _, hN, hMN⟩ := exists_isConnectedSumOf_assoc hn hAA' hM
    have hSN : IsSphereOrBundleSum n N := ih (fun i ↦ b i.succ) hPA' hN
    obtain ⟨l, c, hQN⟩ := (isSphereOrBundleSum_iff_exists_bool_aux N).mp hSN
    let b' : Fin (l + 1) → Bool := Fin.cases (b 0) c
    refine (isSphereOrBundleSum_iff_exists_bool_aux M).mpr ⟨l + 1, b', ?_⟩
    exact (isIteratedConnectedSum_succ_iff (fun i ↦ bundleFactor n (b' i))).mpr
      ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hQN, hMN⟩

/-- **Connected-sum closure of `IsSphereOrBundleSum`**: for `2 ≤ n`, a connected sum of two
closed connected Hausdorff smooth `n`-manifolds satisfying `IsSphereOrBundleSum n` again satisfies
`IsSphereOrBundleSum n`. -/
theorem isSphereOrBundleSum_of_isConnectedSumOf {n : ℕ} (hn : 2 ≤ n)
    {M A B : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [TopologicalSpace A] [T2Space A] [CompactSpace A] [ConnectedSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) A] [IsManifold (𝓡 n) ∞ A]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) B] [IsManifold (𝓡 n) ∞ B]
    (hM : IsConnectedSumOf (𝓡 n) ⊤ M A B)
    (hA : IsSphereOrBundleSum n A) (hB : IsSphereOrBundleSum n B) :
    IsSphereOrBundleSum n M := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨k, b, hPA⟩ := (isSphereOrBundleSum_iff_exists_bool_aux A).mp hA
  exact isSphereOrBundleSum_of_isIteratedConnectedSum_left hn b hPA hB hM

end IsSphereOrBundleSum

/-! ### 4. Neck-Surgery Transition Model, Extinction Theorem, and Sharpness Counterexample -/

section SurgeryTransitions

/-- A closed, connected, Hausdorff, smooth `n`-manifold component without boundary modelled on
`EuclideanSpace ℝ (Fin n)`. -/
structure ClosedComponent (n : ℕ) : Type 1 where
  /-- Underlying manifold carrier. -/
  Carrier : Type
  /-- Topological space instance on the carrier. -/
  topSpace : TopologicalSpace Carrier := by infer_instance
  /-- Hausdorff separation on the carrier. -/
  t2 : T2Space Carrier := by infer_instance
  /-- Compactness of the carrier. -/
  compact : CompactSpace Carrier := by infer_instance
  /-- Connectedness of the carrier. -/
  connected : ConnectedSpace Carrier := by infer_instance
  /-- Euclidean charted-space structure. -/
  charted : ChartedSpace (EuclideanSpace ℝ (Fin n)) Carrier := by infer_instance
  /-- Smooth (`C^∞`) manifold structure without boundary modelled on `EuclideanSpace ℝ (Fin n)`. -/
  manifold : IsManifold (𝓡 n) ∞ Carrier := by infer_instance

attribute [instance] ClosedComponent.topSpace ClosedComponent.t2 ClosedComponent.compact
  ClosedComponent.connected ClosedComponent.charted ClosedComponent.manifold

namespace ClosedComponent

/-- Canonical `ClosedComponent n` wrapping an unbundled closed connected Hausdorff smooth
`n`-manifold `M`. -/
@[expose] def of (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    ClosedComponent n :=
  { Carrier := M }

@[simp]
theorem carrier_of (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    (of n M).Carrier = M := rfl

/-- The round `n`-sphere `Sⁿ` as a `ClosedComponent n` (`1 ≤ n`). -/
def sphere {n : ℕ} (hn : 1 ≤ n) : ClosedComponent n :=
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    connectedSpace_euclideanSphere (by omega)
  of n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The trivial sphere bundle `SphereProdCircle n` as a `ClosedComponent n` (`2 ≤ n`). -/
def sphereProdCircle {n : ℕ} (hn : 2 ≤ n) : ClosedComponent n :=
  have : NeZero n := ⟨by omega⟩
  have : ConnectedSpace (SphereProdCircle n) := connectedSpace_sphereProdCircle hn
  of n (SphereProdCircle n)

/-- The twisted sphere bundle `TwistedSphereBundle n` as a `ClosedComponent n` (`2 ≤ n`). -/
def twistedSphereBundle {n : ℕ} (hn : 2 ≤ n) : ClosedComponent n :=
  have : NeZero n := ⟨by omega⟩
  have : ConnectedSpace (TwistedSphereBundle n) := connectedSpace_twistedSphereBundle hn
  of n (TwistedSphereBundle n)

end ClosedComponent

/-- Elementary neck-surgery / canonical-neighborhood transitions on lists of closed connected
smooth `n`-manifold components:
* `perm`: arbitrary reordering of components;
* `replace`: replacing a component by a smoothly diffeomorphic one;
* `discardSphere`: discarding a canonical component diffeomorphic to `Sⁿ`;
* `discardProdBundle`: discarding a canonical component diffeomorphic to `SphereProdCircle n`;
* `discardTwistedBundle`: discarding a canonical component diffeomorphic to
  `TwistedSphereBundle n`;
* `separatingCut`: splitting a component `X` along a separating neck into `[X₁, X₂]` when
  `IsConnectedSumOf (𝓡 n) ⊤ X X₁ X₂`;
* `nonseparatingCutProd`: cutting a non-separating handle off `X` to `[X']` when
  `IsConnectedSumOf (𝓡 n) ⊤ X X' (SphereProdCircle n)`;
* `nonseparatingCutTwisted`: cutting a non-separating twisted handle off `X` to `[X']` when
  `IsConnectedSumOf (𝓡 n) ⊤ X X' (TwistedSphereBundle n)`. -/
inductive IsNeckSurgeryStep (n : ℕ) :
    List (ClosedComponent n) → List (ClosedComponent n) → Prop
  | perm {l₁ l₂ : List (ClosedComponent n)} (h : l₁.Perm l₂) :
      IsNeckSurgeryStep n l₁ l₂
  | replace (l₁ l₂ : List (ClosedComponent n)) {X X' : ClosedComponent n}
      (h : Nonempty (X.Carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ X'.Carrier)) :
      IsNeckSurgeryStep n (l₁ ++ X :: l₂) (l₁ ++ X' :: l₂)
  | discardSphere (l₁ l₂ : List (ClosedComponent n)) {X : ClosedComponent n}
      (h : Nonempty
        (X.Carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
      IsNeckSurgeryStep n (l₁ ++ X :: l₂) (l₁ ++ l₂)
  | discardProdBundle [NeZero n] (l₁ l₂ : List (ClosedComponent n)) {X : ClosedComponent n}
      (h : Nonempty (X.Carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ SphereProdCircle n)) :
      IsNeckSurgeryStep n (l₁ ++ X :: l₂) (l₁ ++ l₂)
  | discardTwistedBundle [NeZero n] (l₁ l₂ : List (ClosedComponent n)) {X : ClosedComponent n}
      (h : Nonempty (X.Carrier ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ TwistedSphereBundle n)) :
      IsNeckSurgeryStep n (l₁ ++ X :: l₂) (l₁ ++ l₂)
  | separatingCut (l₁ l₂ : List (ClosedComponent n)) {X X₁ X₂ : ClosedComponent n}
      (h : IsConnectedSumOf (𝓡 n) ⊤ X.Carrier X₁.Carrier X₂.Carrier) :
      IsNeckSurgeryStep n (l₁ ++ X :: l₂) (l₁ ++ X₁ :: X₂ :: l₂)
  | nonseparatingCutProd [NeZero n] (l₁ l₂ : List (ClosedComponent n))
      {X X' : ClosedComponent n}
      (h : IsConnectedSumOf (𝓡 n) ⊤ X.Carrier X'.Carrier (SphereProdCircle n)) :
      IsNeckSurgeryStep n (l₁ ++ X :: l₂) (l₁ ++ X' :: l₂)
  | nonseparatingCutTwisted [NeZero n] (l₁ l₂ : List (ClosedComponent n))
      {X X' : ClosedComponent n}
      (h : IsConnectedSumOf (𝓡 n) ⊤ X.Carrier X'.Carrier (TwistedSphereBundle n)) :
      IsNeckSurgeryStep n (l₁ ++ X :: l₂) (l₁ ++ X' :: l₂)

/-- Multi-step neck-surgery sequence: reflexive-transitive closure of `IsNeckSurgeryStep n`. -/
def IsNeckSurgerySequence (n : ℕ) :
    List (ClosedComponent n) → List (ClosedComponent n) → Prop :=
  Relation.ReflTransGen (IsNeckSurgeryStep n)

/-- Definitional unfolding of `IsNeckSurgerySequence`. -/
theorem isNeckSurgerySequence_def (n : ℕ) (l₁ l₂ : List (ClosedComponent n)) :
    IsNeckSurgerySequence n l₁ l₂ ↔ Relation.ReflTransGen (IsNeckSurgeryStep n) l₁ l₂ :=
  Iff.rfl

theorem isNeckSurgerySequence_refl (n : ℕ) (l : List (ClosedComponent n)) :
    IsNeckSurgerySequence n l l :=
  Relation.ReflTransGen.refl

theorem isNeckSurgerySequence_step {n : ℕ} {l₁ l₂ : List (ClosedComponent n)}
    (h : IsNeckSurgeryStep n l₁ l₂) : IsNeckSurgerySequence n l₁ l₂ :=
  Relation.ReflTransGen.single h

theorem isNeckSurgerySequence_trans {n : ℕ} {l₁ l₂ l₃ : List (ClosedComponent n)}
    (h₁₂ : IsNeckSurgerySequence n l₁ l₂) (h₂₃ : IsNeckSurgerySequence n l₂ l₃) :
    IsNeckSurgerySequence n l₁ l₃ :=
  Relation.ReflTransGen.trans h₁₂ h₂₃

private theorem forall_isSphereOrBundleSum_of_isNeckSurgeryStep {n : ℕ} (hn : 2 ≤ n)
    {l₁ l₂ : List (ClosedComponent n)} (hstep : IsNeckSurgeryStep n l₁ l₂)
    (hl₂ : ∀ X ∈ l₂, IsSphereOrBundleSum n X.Carrier) :
    ∀ X ∈ l₁, IsSphereOrBundleSum n X.Carrier := by
  have helper {l₁ l₂ : List (ClosedComponent n)} {X : ClosedComponent n}
      (hX : IsSphereOrBundleSum n X.Carrier)
      (hl : ∀ Y ∈ l₁ ++ l₂, IsSphereOrBundleSum n Y.Carrier) :
      ∀ Y ∈ l₁ ++ X :: l₂, IsSphereOrBundleSum n Y.Carrier := by
    intro Y hY
    simp only [List.mem_append, List.mem_cons] at hY
    rcases hY with h1 | rfl | h2
    · exact hl Y (by simp [h1])
    · exact hX
    · exact hl Y (by simp [h2])
  have hmem : ∀ (l₁ l₂ : List (ClosedComponent n)) (X : ClosedComponent n),
      (∀ Y ∈ l₁ ++ X :: l₂, IsSphereOrBundleSum n Y.Carrier) →
      ∀ Y ∈ l₁ ++ l₂, IsSphereOrBundleSum n Y.Carrier := fun l₁ l₂ X hl Y hY ↦
    hl Y (by simp only [List.mem_append, List.mem_cons] at hY ⊢; tauto)
  cases hstep with
  | perm h => exact fun X hX ↦ hl₂ X (h.subset hX)
  | @replace l₁ l₂ X X' h =>
    exact helper ((IsSphereOrBundleSum.diffeomorph_iff h.some).mpr (hl₂ X' (by simp)))
      (hmem l₁ l₂ X' hl₂)
  | @discardSphere l₁ l₂ X h =>
    exact helper ((IsSphereOrBundleSum.diffeomorph_iff h.some).mpr (isSphereOrBundleSum_sphere n))
      hl₂
  | @discardProdBundle _ l₁ l₂ X h =>
    exact helper ((IsSphereOrBundleSum.diffeomorph_iff h.some).mpr
      (isSphereOrBundleSum_sphereProdCircle n)) hl₂
  | @discardTwistedBundle _ l₁ l₂ X h =>
    exact helper ((IsSphereOrBundleSum.diffeomorph_iff h.some).mpr
      (isSphereOrBundleSum_twistedSphereBundle n)) hl₂
  | @separatingCut l₁ l₂ X X₁ X₂ h =>
    exact helper (isSphereOrBundleSum_of_isConnectedSumOf hn h (hl₂ X₁ (by simp))
      (hl₂ X₂ (by simp))) (fun Y hY ↦ hl₂ Y (by
        simp only [List.mem_append, List.mem_cons] at hY ⊢; tauto))
  | @nonseparatingCutProd _ l₁ l₂ X X' h =>
    have : ConnectedSpace (SphereProdCircle n) := connectedSpace_sphereProdCircle hn
    exact helper (isSphereOrBundleSum_of_isConnectedSumOf hn h (hl₂ X' (by simp))
      (isSphereOrBundleSum_sphereProdCircle n)) (hmem l₁ l₂ X' hl₂)
  | @nonseparatingCutTwisted _ l₁ l₂ X X' h =>
    have : ConnectedSpace (TwistedSphereBundle n) := connectedSpace_twistedSphereBundle hn
    exact helper (isSphereOrBundleSum_of_isConnectedSumOf hn h (hl₂ X' (by simp))
      (isSphereOrBundleSum_twistedSphereBundle n)) (hmem l₁ l₂ X' hl₂)

/-- **Backward invariant of neck-surgery sequences**: for `2 ≤ n`, if every component of `l₂`
satisfies `IsSphereOrBundleSum n` and `IsNeckSurgerySequence n l₁ l₂`, then every component of `l₁`
satisfies `IsSphereOrBundleSum n`. -/
theorem forall_isSphereOrBundleSum_of_isNeckSurgerySequence {n : ℕ} (hn : 2 ≤ n)
    {l₁ l₂ : List (ClosedComponent n)} (hseq : IsNeckSurgerySequence n l₁ l₂)
    (hl₂ : ∀ X ∈ l₂, IsSphereOrBundleSum n X.Carrier) :
    ∀ X ∈ l₁, IsSphereOrBundleSum n X.Carrier := by
  induction hseq with
  | refl => exact hl₂
  | tail _ hstep ih =>
    intro X hX
    exact ih (forall_isSphereOrBundleSum_of_isNeckSurgeryStep hn hstep hl₂) X hX

/-- **Neck-surgery extinction theorem**: for `2 ≤ n`, if a closed connected smooth `n`-manifold
component `M` reduces to extinction (`[]`) via `IsNeckSurgerySequence n [M] []`, then `M`
satisfies `IsSphereOrBundleSum n M.Carrier`. -/
theorem isSphereOrBundleSum_of_isNeckSurgerySequence_nil {n : ℕ} (hn : 2 ≤ n)
    {M : ClosedComponent n} (hseq : IsNeckSurgerySequence n [M] []) :
    IsSphereOrBundleSum n M.Carrier :=
  forall_isSphereOrBundleSum_of_isNeckSurgerySequence hn hseq (fun _ h ↦ (List.not_mem_nil h).elim)
    M (by simp)

/-- Unbundled form of `isSphereOrBundleSum_of_isNeckSurgerySequence_nil`: for `2 ≤ n`, any closed
connected Hausdorff smooth `n`-manifold `M` whose singleton component reduces to `[]` satisfies
`IsSphereOrBundleSum n M`. -/
theorem isSphereOrBundleSum_of_neckSurgeryExtinction {n : ℕ} (hn : 2 ≤ n)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (hseq : IsNeckSurgerySequence n [ClosedComponent.of n M] []) :
    IsSphereOrBundleSum n M :=
  isSphereOrBundleSum_of_isNeckSurgerySequence_nil hn hseq

/-- Positive witness (non-vacuity): for `2 ≤ n`, the connected sum
`SphereProdCircle n # TwistedSphereBundle n` reduces to extinction in two surgery steps (`[]`). -/
theorem exists_isNeckSurgerySequence_nil_connectedSum {n : ℕ} (hn : 2 ≤ n) :
    ∃ M : ClosedComponent n,
      IsConnectedSumOf (𝓡 n) ⊤ M.Carrier
        (ClosedComponent.sphereProdCircle hn).Carrier
        (ClosedComponent.twistedSphereBundle hn).Carrier ∧
      IsNeckSurgerySequence n [M] [] := by
  have : NeZero n := ⟨by omega⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n)
  let A := ClosedComponent.sphereProdCircle hn
  let B := ClosedComponent.twistedSphereBundle hn
  obtain ⟨e₁, -, h₁, d₁⟩ := exists_isOpenEmbedding_isLocalDiffeomorph
    (F := EuclideanSpace ℝ (Fin n)) (n := (⊤ : ℕ∞)) (Classical.arbitrary A.Carrier)
  obtain ⟨e₂, -, h₂, d₂⟩ := exists_isOpenEmbedding_isLocalDiffeomorph
    (F := EuclideanSpace ℝ (Fin n)) (n := (⊤ : ℕ∞)) (Classical.arbitrary B.Carrier)
  let _ := ConnectedSum.chartedSpace (H := EuclideanSpace ℝ (Fin n)) h₁ h₂
  have _ : T2Space (ConnectedSum e₁ e₂) := ConnectedSum.t2Space h₁ h₂
  have _ : CompactSpace (ConnectedSum e₁ e₂) := ConnectedSum.compactSpace h₁ h₂
  have _ : ConnectedSpace (ConnectedSum e₁ e₂) := ConnectedSum.connectedSpace hrank h₁ h₂
  have _ : IsManifold (𝓡 n) ∞ (ConnectedSum e₁ e₂) := ConnectedSum.isManifold h₁ h₂ d₁ d₂
  let M : ClosedComponent n := ClosedComponent.of n (ConnectedSum e₁ e₂)
  have hsum : IsConnectedSumOf (𝓡 n) ⊤ M.Carrier A.Carrier B.Carrier :=
    isConnectedSumOf_of_diffeomorph h₁ h₂ d₁ d₂ (Diffeomorph.refl (𝓡 n) _ ∞)
  have step1 : IsNeckSurgeryStep n [M] [A] :=
    IsNeckSurgeryStep.nonseparatingCutTwisted [] [] hsum
  have step2 : IsNeckSurgeryStep n [A] [] :=
    IsNeckSurgeryStep.discardProdBundle [] [] ⟨Diffeomorph.refl (𝓡 n) _ ∞⟩
  exact ⟨M, hsum, (isNeckSurgerySequence_step step1).trans (isNeckSurgerySequence_step step2)⟩

/-- **Sharpness counterexample (`Sⁿ ⊔ Sⁿ`)**: for `2 ≤ n`, the disjoint union `Sⁿ ⊔ Sⁿ`
(`Sum (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (sphere (0 : ℝ^{n+1}) 1)`, i.e.
`Sum (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)` with itself) is a compact Hausdorff smooth
`n`-manifold without boundary, is NOT connected, does NOT satisfy `IsSphereOrBundleSum n`,
is NOT smoothly diffeomorphic to `Sⁿ`, and is NOT an iterated connected sum of any family of
connected `n`-manifolds (in particular of copies of `SphereProdCircle n` and
`TwistedSphereBundle n`). -/
theorem sharpness_sum_sphere_disconnected {n : ℕ} (hn : 2 ≤ n) :
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    let X := Sum S S
    CompactSpace X ∧ T2Space X ∧ IsManifold (𝓡 n) ∞ X ∧ ¬ ConnectedSpace X ∧
      ¬ IsSphereOrBundleSum n X ∧ IsEmpty (X ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S) ∧
      ∀ (k : ℕ) (P : Fin k → Type) [∀ i, TopologicalSpace (P i)] [∀ i, T1Space (P i)]
        [∀ i, ConnectedSpace (P i)] [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (P i)],
        ¬ IsIteratedConnectedSum n P X := by
  intro S X
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let x₀ : S := ⟨EuclideanSpace.single 0 1, by
    change EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) ∈ Metric.sphere 0 1
    simp [PiLp.norm_single]⟩
  have hnotconn : ¬ ConnectedSpace X := by
    intro hconn
    rcases isClopen_iff.1 (isClopen_range_inl : IsClopen (range (Sum.inl : S → X))) with h0 | h1
    · exact Set.nonempty_iff_ne_empty.1 ⟨Sum.inl x₀, mem_range_self x₀⟩ h0
    · have : Sum.inr x₀ ∈ range (Sum.inl : S → X) := h1 ▸ mem_univ (Sum.inr x₀)
      obtain ⟨y, hy⟩ := this
      exact absurd hy Sum.inl_ne_inr
  refine ⟨inferInstance, inferInstance, inferInstance, hnotconn, ?_, ⟨fun Φ ↦ ?_⟩, ?_⟩
  · exact fun h ↦ hnotconn (h.connectedSpace hn)
  · have : ConnectedSpace S := connectedSpace_euclideanSphere (by omega)
    exact hnotconn (Φ.symm.toHomeomorph.surjective.connectedSpace Φ.symm.continuous)
  · intro k P _ _ _ _ hPX
    exact hnotconn (isIteratedConnectedSum_connectedSpace hn hPX)

end SurgeryTransitions

end CurvatureFlow
