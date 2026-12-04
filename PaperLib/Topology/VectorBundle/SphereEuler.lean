module

public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Orientation.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.Morse.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
import TauCeti.Geometry.Sphere.Connected

/-!
# Cross-Model-Fiber Euler Class Invariance and Sphere Tangent Euler Number

1. **Cross-model-fiber Euler class invariance**:
   - Proves `VectorBundleOrientation.singularCohomologyMap_thomPairMapOfFiberwise_id_of_finrank_eq`,
     `eulerClass_eq_of_fiberwise_of_finrank_eq`, `eulerClass_eq_neg_of_fiberwise_of_finrank_eq`,
     and `comapEquiv` (`comapEquiv_apply`), comparing Thom and Euler classes across oriented real
     vector bundles whose model fibers have equal finite dimension without requiring definitional
     model-fiber equality.
2. **Euler number of `TS^{m+1}`**:
   - Computes `⟨e(TS^{m+1}), [S^{m+1}]⟩ = 1 + (-1)^(m+1)` for every smooth manifold orientation
     of `S^{m+1}` via the Poincaré–Hopf index sum of the round-metric gradient of a sphere height
     function (`evalFundamentalClass_eulerClass_sphere_tangent`).

## Main declarations

- `TauCeti.VectorBundleOrientation.singularCohomologyMap_thomPairMapOfFiberwise_id_of_finrank_eq`
- `TauCeti.VectorBundleOrientation.eulerClass_eq_of_fiberwise_of_finrank_eq`
- `TauCeti.VectorBundleOrientation.eulerClass_eq_neg_of_fiberwise_of_finrank_eq`
- `TauCeti.VectorBundleOrientation.comapEquiv`
- `TauCeti.evalFundamentalClass_eulerClass_sphere_tangent`
-/

@[expose] public section

noncomputable section

open Bundle CategoryTheory Function Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace

namespace TauCeti

/-! ### 1. Cross-model-fiber Euler class invariance -/

section EulerClassComparison

variable {B : Type} [TopologicalSpace B]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : B → Type} [TopologicalSpace (TotalSpace F' E')]
  [∀ b, AddCommMonoid (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, TopologicalSpace (E' b)]
  [FiberBundle F' E'] [VectorBundle ℝ F' E']
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}

/-- Cross-model-fiber naturality of the Thom class under an orientation-preserving bundle
isomorphism `φ b : E' b ≃L[ℝ] E b`. -/
theorem VectorBundleOrientation.singularCohomologyMap_thomPairMapOfFiberwise_id_of_finrank_eq
    (o' : VectorBundleOrientation F' E' (Fin (n + 1))) (hF' : finrank ℝ F' = n + 1)
    (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
    {φ : ∀ b, E' b ≃L[ℝ] E b}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.2))
    (ho : ∀ b, Orientation.map (Fin (n + 1)) (φ b).toLinearEquiv (o' b) = o b) :
    TopPair.singularCohomologyMap
        (thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ) (n + 1) (o.thomClass hF) =
      o'.thomClass hF' := by
  refine (o'.eq_thomClass_iff hF' _).2 fun e' _ b hb' ↦ ?_
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) (ContinuousMap.id B b)
  rw [← TopPair.singularCohomologyMap_comp_apply,
    fiberThomPairMap_comp_thomPairMapOfFiberwise (g := ContinuousMap.id B) hφ b,
    TopPair.singularCohomologyMap_comp_apply,
    o.singularCohomologyMap_fiberThomPairMap_thomClass hF _ hb,
    ← TopPair.singularCohomologyMap_comp_apply, ← Iso.trans_hom]
  let φ' : E' b ≃L[ℝ] E (ContinuousMap.id B b) := φ b
  change TopPair.singularCohomologyMap
      ((φ'.complZeroPairIso ≪≫
        ((trivializationAt F E (ContinuousMap.id B b)).continuousLinearEquivAt ℝ
          (ContinuousMap.id B b) hb).complZeroPairIso).hom) (n + 1)
      (((trivializationAt F E (ContinuousMap.id B b)).mapOrientation (Fin (n + 1)) hb
        (o (ContinuousMap.id B b))).localCohomologyClass hF) = _
  rw [← ContinuousLinearEquiv.complZeroPairIso_trans, Trivialization.mapOrientation_apply,
    Trivialization.mapOrientation_apply]
  rw [show o (ContinuousMap.id B b) = Orientation.map (Fin (n + 1)) φ'.toLinearEquiv (o' b) from
    (ho b).symm, ← Orientation.map_trans]
  let f₁ : E' b ≃L[ℝ] F' := e'.continuousLinearEquivAt ℝ b hb'
  let f₂ : E' b ≃L[ℝ] F := φ'.trans
    ((trivializationAt F E (ContinuousMap.id B b)).continuousLinearEquivAt ℝ
      (ContinuousMap.id B b) hb)
  let h : F' ≃L[ℝ] F := f₁.symm.trans f₂
  have hf₂ : f₂ = f₁.trans h := by ext x; simp [h]
  have hmap : Orientation.map (Fin (n + 1)) f₂.toLinearEquiv (o' b) =
      (Orientation.map (Fin (n + 1)) f₁.toLinearEquiv (o' b)).map
        (Fin (n + 1)) h.toLinearEquiv := by
    rw [show f₂.toLinearEquiv = f₁.toLinearEquiv.trans h.toLinearEquiv by rw [hf₂]; rfl]
    exact Orientation.map_trans f₁.toLinearEquiv h.toLinearEquiv (o' b)
  change TopPair.singularCohomologyMap f₂.complZeroPairIso.hom (n + 1)
      ((Orientation.map (Fin (n + 1)) f₂.toLinearEquiv (o' b)).localCohomologyClass hF) =
    TopPair.singularCohomologyMap f₁.complZeroPairIso.hom (n + 1)
      ((Orientation.map (Fin (n + 1)) f₁.toLinearEquiv (o' b)).localCohomologyClass hF')
  rw [hmap, hf₂, ContinuousLinearEquiv.complZeroPairIso_trans, Iso.trans_hom,
    TopPair.singularCohomologyMap_comp_apply,
    Orientation.singularCohomologyMap_localCohomologyClass h _ hF' hF]

/-- Cross-model-fiber equality of Euler classes under an orientation-preserving bundle
isomorphism `φ b : E' b ≃L[ℝ] E b`. -/
theorem VectorBundleOrientation.eulerClass_eq_of_fiberwise_of_finrank_eq
    (o' : VectorBundleOrientation F' E' (Fin (n + 1))) (hF' : finrank ℝ F' = n + 1)
    (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
    {φ : ∀ b, E' b ≃L[ℝ] E b}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.2))
    (ho : ∀ b, Orientation.map (Fin (n + 1)) (φ b).toLinearEquiv (o' b) = o b) :
    o'.eulerClass hF' = o.eulerClass hF := by
  rw [eulerClass_def, eulerClass_def,
    ← VectorBundleOrientation.singularCohomologyMap_thomPairMapOfFiberwise_id_of_finrank_eq
      o' hF' o hF hφ ho]
  exact ConcreteCategory.congr_hom
    (eulerClass_thomPairMapOfFiberwise_id hφ (n + 1)) (o.thomClass hF)

/-- Cross-model-fiber negation of Euler classes under an orientation-reversing bundle
isomorphism `φ b : E' b ≃L[ℝ] E b`. -/
theorem VectorBundleOrientation.eulerClass_eq_neg_of_fiberwise_of_finrank_eq
    (o' : VectorBundleOrientation F' E' (Fin (n + 1))) (hF' : finrank ℝ F' = n + 1)
    (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
    {φ : ∀ b, E' b ≃L[ℝ] E b}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.2))
    (ho : ∀ b, Orientation.map (Fin (n + 1)) (φ b).toLinearEquiv (o' b) = -o b) :
    o'.eulerClass hF' = -o.eulerClass hF := by
  rw [← eulerClass_neg]
  exact VectorBundleOrientation.eulerClass_eq_of_fiberwise_of_finrank_eq o' hF' (-o) hF hφ ho

/-- Pull back a `VectorBundleOrientation` along a fibrewise equivalence `φ b : E' b ≃L[ℝ] E b`
whose total-space map is continuous. -/
def VectorBundleOrientation.comapEquiv
    (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
    (hF' : finrank ℝ F' = n + 1) {φ : ∀ b, E' b ≃L[ℝ] E b}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.2)) :
    VectorBundleOrientation F' E' (Fin (n + 1)) := by
  have : FiniteDimensional ℝ F' := FiniteDimensional.of_finrank_eq_succ hF'
  have : FiniteDimensional ℝ F := FiniteDimensional.of_finrank_eq_succ hF
  refine VectorBundleOrientation.ofEventually (by simp [hF'])
    (fun b ↦ Orientation.map (Fin (n + 1)) (φ b).symm.toLinearEquiv (o b))
    (fun b ↦ trivializationAt F' E' b) (fun b ↦ FiberBundle.mem_baseSet_trivializationAt' b)
    fun b ↦ ?_
  let e' := trivializationAt F' E' b; let e := trivializationAt F E b
  have hb' := FiberBundle.mem_baseSet_trivializationAt' (F := F') (E := E') b
  have hb := FiberBundle.mem_baseSet_trivializationAt' (F := F) (E := E) b
  have : AddCommGroup (E b) := Module.addCommMonoidToAddCommGroup ℝ
  have : AddCommGroup (E' b) := Module.addCommMonoidToAddCommGroup ℝ
  let L₀ : F ≃L[ℝ] F' := ContinuousLinearEquiv.ofFinrankEq (hF.trans hF'.symm)
  let U := ↥(e'.baseSet ∩ e.baseSet)
  let eeq (x : U) : F' ≃L[ℝ] F' := (e'.continuousLinearEquivAt ℝ x.1 x.2.1).symm.trans
    ((φ x.1).trans ((e.continuousLinearEquivAt ℝ x.1 x.2.2).trans L₀))
  have hT_cont : Continuous fun x : U ↦ (eeq x).toContinuousLinearMap.det := by
    refine ContinuousLinearMap.continuous_det.comp (continuous_clm_apply.2 fun v ↦ ?_)
    have hsym : Continuous fun x : U ↦ TotalSpace.mk' F' x.1 (e'.symm x.1 v) :=
      (e'.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
        (continuous_subtype_val.prodMk continuous_const)
        fun x ↦ e'.mk_mem_target.2 x.2.1).congr fun x ↦ (e'.mk_symm x.2.1 v).symm
    exact (L₀.continuous.comp (continuous_snd.comp <| e.continuousOn.comp_continuous
      (hφ.comp hsym) fun x ↦ e.mem_source.2 x.2.2)).congr fun _ ↦ rfl
  let bU : U := ⟨b, ⟨hb', hb⟩⟩
  have hdetb : (eeq bU).toContinuousLinearMap.det ≠ 0 :=
    (LinearEquiv.isUnit_det' (eeq bU).toLinearEquiv).ne_zero
  obtain ⟨W, hWo, hWU⟩ := isOpen_induced_iff.1
    (isOpen_lt continuous_const (hT_cont.mul continuous_const))
  have hbW : b ∈ W := by change bU ∈ Subtype.val ⁻¹' W; rw [hWU]; exact mul_self_pos.2 hdetb
  have hmem := (hWo.inter (e'.open_baseSet.inter e.open_baseSet)).mem_nhds ⟨hbW, ⟨hb', hb⟩⟩
  filter_upwards [hmem, o.eventually_mapOrientation_eq' b] with
    x ⟨hxW, ⟨hxe', hxe⟩⟩ ho_x hx'
  let xU : U := ⟨x, ⟨hxe', hxe⟩⟩
  have hxpos : 0 < (eeq xU).toContinuousLinearMap.det * (eeq bU).toContinuousLinearMap.det := by
    change xU ∈ Subtype.val ⁻¹' W at hxW; rwa [hWU] at hxW
  have heq_map (y : U) :
      Orientation.map (Fin (n + 1)) (eeq y).toLinearEquiv
          (e'.mapOrientation (Fin (n + 1)) y.2.1
            (Orientation.map (Fin (n + 1)) (φ y.1).symm.toLinearEquiv (o y.1))) =
        Orientation.map (Fin (n + 1)) L₀.toLinearEquiv
          (e.mapOrientation (Fin (n + 1)) y.2.2 (o y.1)) := by
    have : AddCommGroup (E y.1) := Module.addCommMonoidToAddCommGroup ℝ
    have : AddCommGroup (E' y.1) := Module.addCommMonoidToAddCommGroup ℝ
    simp only [Trivialization.mapOrientation_apply, ← Orientation.map_trans]
    refine congrArg (fun f : E y.1 ≃ₗ[ℝ] F' ↦ Orientation.map (Fin (n + 1)) f (o y.1))
      (LinearEquiv.ext fun v ↦ ?_)
    change L₀ (e.continuousLinearEquivAt ℝ y.1 y.2.2
      ((φ y.1) ((e'.continuousLinearEquivAt ℝ y.1 y.2.1).symm
        (e'.continuousLinearEquivAt ℝ y.1 y.2.1 ((φ y.1).symm v))))) =
      L₀ (e.continuousLinearEquivAt ℝ y.1 y.2.2 v)
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hL : (Orientation.map (Fin (n + 1)) L₀.toLinearEquiv
      (e.mapOrientation (Fin (n + 1)) hxe (o x))) =
      Orientation.map (Fin (n + 1)) L₀.toLinearEquiv
        (e.mapOrientation (Fin (n + 1)) hb (o b)) :=
    congrArg (Orientation.map (Fin (n + 1)) L₀.toLinearEquiv) (ho_x hxe)
  rw [← heq_map xU, ← heq_map bU] at hL
  have hinv := congrArg (Orientation.map (Fin (n + 1)) (eeq xU).symm.toLinearEquiv) hL
  have hsymm_eq :
      (eeq xU).toLinearEquiv.trans (eeq xU).symm.toLinearEquiv = LinearEquiv.refl ℝ F' :=
    LinearEquiv.self_trans_symm (eeq xU).toLinearEquiv
  rw [← Orientation.map_trans, hsymm_eq, Orientation.map_refl, Equiv.refl_apply,
    ← Orientation.map_trans] at hinv
  change e'.mapOrientation (Fin (n + 1)) hx' _ = _
  rw [show e'.mapOrientation (Fin (n + 1)) hx' _ =
      e'.mapOrientation (Fin (n + 1)) xU.2.1 _ from rfl, hinv]
  refine (Orientation.map_eq_iff_det_pos _ _ (by simp [hF'])).2 ?_
  rw [← LinearEquiv.coe_det, LinearEquiv.det_trans,
    show (eeq xU).symm.toLinearEquiv = (eeq xU).toLinearEquiv.symm from rfl,
    LinearEquiv.det_symm, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    LinearEquiv.coe_det, LinearEquiv.coe_det]
  change 0 < (eeq xU).toContinuousLinearMap.det⁻¹ * (eeq bU).toContinuousLinearMap.det
  rw [inv_mul_eq_div, div_pos_iff]
  rcases lt_or_gt_of_ne hdetb with hbneg | hbpos
  · right; exact ⟨by nlinarith, by nlinarith⟩
  · left; exact ⟨hbpos, by nlinarith⟩

@[simp] theorem VectorBundleOrientation.comapEquiv_apply
    (o : VectorBundleOrientation F E (Fin (n + 1))) (hF : finrank ℝ F = n + 1)
    (hF' : finrank ℝ F' = n + 1) {φ : ∀ b, E' b ≃L[ℝ] E b}
    (hφ : Continuous fun v : TotalSpace F' E' ↦ TotalSpace.mk' F v.proj (φ v.proj v.2))
    (b : B) :
    o.comapEquiv hF hF' hφ b =
      Orientation.map (Fin (n + 1)) (φ b).symm.toLinearEquiv (o b) := by
  dsimp only [VectorBundleOrientation.comapEquiv]
  rw [VectorBundleOrientation.coe_ofEventually]

end EulerClassComparison

/-! ### 2. Euler number of `TS^{m+1}` -/

section SphereEulerNumber

private lemma localOrientation_euclidean_eq_refl {m : ℕ}
    (oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin (m + 1))) (Fin (m + 1))) :
    oE.localOrientation (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)) =
      (OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
        (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) oE
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 1)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have hE : finrank ℝ E = m + 1 := finrank_euclideanSpace_fin
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ULift.{0} (Fin (m + 1))) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ Equiv.ulift.symm
  have hModel : finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin (m + 1)))) = m + 1 := by simp
  let oE' := _root_.Orientation.map (Fin (m + 1)) L.toLinearEquiv oE
  have hmap := _root_.Orientation.localOrientation_map L.toContinuousLinearEquiv oE hE hModel
  have heucl := _root_.Orientation.localOrientation_euclideanSpace oE' hModel
  have hrefl : ((OpenPartialHomeomorph.refl E).localOrientationOfOrientedChart
      (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) oE hE).map
      L.toContinuousLinearEquiv.complZeroPairIso =
      (OpenPartialHomeomorph.refl _).localOrientationOfOrientedChart
        (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) oE' hModel := by
    let R := ModuleCat.of ℤ (ULift.{0} ℤ)
    let eE := singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl E)
      (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) oE hE
    let eM := singularHomologyComplSingletonIsoOfOrientation R
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (ULift.{0} (Fin (m + 1)))))
      (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ 0) oE' hModel
    have hrad : TopPair.Hom.snd L.toContinuousLinearEquiv.complZeroPairIso.hom ≫
        TopCat.ofHom (complSingletonHomotopyEquivSphere
          (0 : EuclideanSpace ℝ (ULift.{0} (Fin (m + 1))))).toFun =
        TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun ≫
          TopCat.ofHom ⟨L.toLinearIsometry.unitSphereMap,
            L.toLinearIsometry.continuous_unitSphereMap⟩ := by
      refine TopCat.ext fun z ↦ Subtype.ext ?_
      let z' : ↥({0}ᶜ : Set E) := z
      have harg : (TopPair.Hom.snd L.toContinuousLinearEquiv.complZeroPairIso.hom z :
          ↥({0}ᶜ : Set (EuclideanSpace ℝ (ULift.{0} (Fin (m + 1)))))) =
          ⟨L z'.1, L.toContinuousLinearEquiv.mapsTo_compl_zero z'.2⟩ := by
        apply Subtype.ext; rw [L.toContinuousLinearEquiv.complZeroPairIso_hom]
        exact TopPair.ofSubsetMap_snd_apply _ _ z
      erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      change ((complSingletonHomotopyEquivSphere
          (0 : EuclideanSpace ℝ (ULift.{0} (Fin (m + 1))))).toFun
          (TopPair.Hom.snd L.toContinuousLinearEquiv.complZeroPairIso.hom z) :
          EuclideanSpace ℝ (ULift.{0} (Fin (m + 1)))) =
        (L.toLinearIsometry.unitSphereMap
          ((complSingletonHomotopyEquivSphere (0 : E)).toFun z') :
          EuclideanSpace ℝ (ULift.{0} (Fin (m + 1))))
      rw [harg, coe_complSingletonHomotopyEquivSphere_apply,
        LinearIsometry.coe_unitSphereMap_apply, coe_complSingletonHomotopyEquivSphere_apply]
      change ‖L z'.1 - 0‖⁻¹ • (L z'.1 - 0) = L (‖z'.1 - 0‖⁻¹ • (z'.1 - 0))
      rw [sub_zero, sub_zero, L.norm_map, map_smul]
    have hrad_hom :
        (reducedSingularHomologyFunctor R m).map
            (TopPair.Hom.snd L.toContinuousLinearEquiv.complZeroPairIso.hom) ≫
          (reducedSingularHomologyFunctor R m).map (TopCat.ofHom
            (complSingletonHomotopyEquivSphere
              (0 : EuclideanSpace ℝ (ULift.{0} (Fin (m + 1))))).toFun) =
          (reducedSingularHomologyFunctor R m).map
            (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun) ≫
          (reducedSingularHomologyFunctor R m).map (TopCat.ofHom
            ⟨L.toLinearIsometry.unitSphereMap, L.toLinearIsometry.continuous_unitSphereMap⟩) :=
      ((reducedSingularHomologyFunctor R m).map_comp _ _).symm.trans
        ((congrArg ((reducedSingularHomologyFunctor R m).map) hrad).trans
          ((reducedSingularHomologyFunctor R m).map_comp _ _))
    have hcomm : TopPair.singularHomologyMap L.toContinuousLinearEquiv.complZeroPairIso.hom R
        (m + 1) ≫ eM.hom = eE.hom := by
      simp only [eE, eM, singularHomologyComplSingletonIsoOfOrientation_refl_hom]
      rw [← TopPair.reducedSingularHomologyδ_naturality_assoc]; congr 1
      refine (Category.assoc _ _ _).symm.trans <|
        (congrArg (fun u ↦ CategoryStruct.comp u
          (reducedSingularHomologySphereIsoOfOrientation R oE' hModel).hom) hrad_hom).trans <|
        (Category.assoc _ _ _).trans <|
        congrArg (fun u ↦ CategoryStruct.comp
          ((reducedSingularHomologyFunctor R m).map
            (TopCat.ofHom (complSingletonHomotopyEquivSphere (0 : E)).toFun)) u)
          (reducedSingularHomologySphereIsoOfOrientation_hom_naturality R oE oE' L rfl hE)
    apply Subtype.ext
    rw [LocalOrientation.coe_map, OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
      OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
    apply (ConcreteCategory.bijective_of_isIso eM.hom).1
    rw [← ConcreteCategory.comp_apply, hcomm]
    exact (eE.inv_hom_id_apply 1).trans (eM.inv_hom_id_apply 1).symm
  have hinj : Function.Injective (fun u : LocalOrientation E 0 (m + 1) ↦
      u.map L.toContinuousLinearEquiv.complZeroPairIso) := fun a b hab ↦ by
    have h := congrArg (fun u ↦ u.map L.toContinuousLinearEquiv.complZeroPairIso.symm) hab
    simp only [← LocalOrientation.map_trans, Iso.self_symm_id] at h
    exact (LocalOrientation.map_refl a).symm.trans (h.trans (LocalOrientation.map_refl b))
  exact hinj (hmap.symm.trans (heucl.trans hrefl.symm))

private lemma localHomologyMap_chartAt_sub_localOrientation {m : ℕ}
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
    [IsManifold (𝓡 (m + 1)) ∞ N] [T2Space N]
    (o : TauCeti.Manifold.Orientation (𝓡 (m + 1)) N (Fin (m + 1))) (z : N) :
    let φ := chartAt (EuclideanSpace ℝ (Fin (m + 1))) z
    localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      (⟨fun x : φ.source ↦ φ x - φ z, φ.continuousOn.domRestrict.sub continuous_const⟩ :
        C(φ.source, EuclideanSpace ℝ (Fin (m + 1))))
      (S := {⟨z, mem_chart_source (EuclideanSpace ℝ (Fin (m + 1))) z⟩}) (T := {0})
      (fun x hx ↦ Subtype.ext (φ.injOn x.2 (mem_chart_source _ z)
        (sub_eq_zero.1 (show φ x - φ z = 0 from hx))))
      (m + 1)
      ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv
        ⟨z, mem_chart_source (EuclideanSpace ℝ (Fin (m + 1))) z⟩ (m + 1)).symm
        (o.toHomologicalOrientation finrank_euclideanSpace_fin z)).val =
      ((o.orientationAt z).localOrientation finrank_euclideanSpace_fin).val := by
  let _ : IsManifold (𝓡 (m + 1)) 1 N := IsManifold.of_le (n := ∞) (by simp)
  let F := EuclideanSpace ℝ (Fin (m + 1))
  have hF : finrank ℝ F = m + 1 := finrank_euclideanSpace_fin
  dsimp only
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  set φ := chartAt F z; set hz : z ∈ φ.source := mem_chart_source F z
  let oE : _root_.Orientation ℝ F (Fin (m + 1)) := o.orientationAt z
  let fsub : C(φ.source, F) := ⟨fun x : φ.source ↦ φ x - φ z,
    φ.continuousOn.domRestrict.sub continuous_const⟩
  let sφ : C(φ.source, F) := ⟨φ.source.domRestrict φ, φ.continuousOn.domRestrict⟩
  let tr : C(F, F) := ⟨fun y ↦ (0 : F) + (y - φ z), by fun_prop⟩
  have hsφ_pre : sφ ⁻¹' {φ z} ⊆ {⟨z, hz⟩} :=
    fun x hx ↦ Subtype.ext (φ.injOn x.2 hz hx)
  have htr_pre : tr ⁻¹' {0} ⊆ {φ z} := fun y hy ↦ by
    change (0 : F) + (y - φ z) = 0 at hy; rwa [zero_add, sub_eq_zero] at hy
  have hsub_pre : ContinuousMap.subtypeVal φ.source ⁻¹' ({z} : Set N) ⊆ {⟨z, hz⟩} :=
    fun x hx ↦ Subtype.ext (by simpa using hx)
  set w := ((φ.open_source.isOpenEmbedding_subtypeVal.localOrientationEquiv
    ⟨z, hz⟩ (m + 1)).symm (o.toHomologicalOrientation hF z)).val
  have hw_inc : localHomologyMap R (ContinuousMap.subtypeVal φ.source) hsub_pre (m + 1) w =
      (φ.localOrientationOfOrientedChart hz oE hF).val :=
    (φ.open_source.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
      ⟨z, hz⟩ (o.toHomologicalOrientation hF z) hsub_pre).trans (by
      rw [o.toHomologicalOrientation_apply, localOrientationOfManifoldOrientation_eq])
  have hsφ_w : localHomologyMap R sφ hsφ_pre (m + 1) w =
      ((OpenPartialHomeomorph.refl F).localOrientationOfOrientedChart
        (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ (φ z)) oE hF).val := by
    have hset : ({⟨z, hz⟩}ᶜ : Set φ.source) = Subtype.val ⁻¹' ({z}ᶜ : Set N) := by
      ext x; simp [Subtype.ext_iff]
    let j : TopPair.ofSubset ({⟨z, hz⟩}ᶜ : Set (TopCat.of φ.source)) ⟶
        TopPair.interPair (X := TopCat.of N) φ.source {z}ᶜ :=
      TopPair.ofSubsetMap (𝟙 (TopCat.of φ.source)) (by rw [hset]; exact Set.Subset.rfl)
    have hexc : localHomologyMap R (ContinuousMap.subtypeVal φ.source) hsub_pre (m + 1) =
        TopPair.singularHomologyMap j R (m + 1) ≫
          TopPair.singularHomologyMap
            (TopPair.excisionMap (X := TopCat.of N) φ.source {z}ᶜ) R (m + 1) := by
      rw [← TopPair.singularHomologyMap_comp, localHomologyMap_def]; congr 1
      apply TopPair.hom_ext_of_fst; refine TopCat.ext fun x ↦ ?_; dsimp only [j]
      erw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst_apply,
        TopPair.ofSubsetMap_fst_apply, TopPair.excisionMap_fst_apply]; rfl
    have hsrc : localHomologyMap R sφ hsφ_pre (m + 1) =
        TopPair.singularHomologyMap j R (m + 1) ≫
          TopPair.singularHomologyMap (TopPair.ofSubsetIso (X := TopCat.of φ.source)
            (Y := TopCat.of φ.target) φ.toHomeomorphSourceTarget
            (B := Subtype.val ⁻¹' {z}ᶜ) (B' := Subtype.val ⁻¹' {φ z}ᶜ)
            fun x ↦ (φ.injOn.eq_iff x.2 hz).not.symm).hom R (m + 1) ≫
          TopPair.singularHomologyMap
            (TopPair.excisionMap (X := TopCat.of F) φ.target {φ z}ᶜ) R (m + 1) := by
      rw [← TopPair.singularHomologyMap_comp, ← TopPair.singularHomologyMap_comp,
        localHomologyMap_def]; congr 1
      apply TopPair.hom_ext_of_fst; refine TopCat.ext fun x ↦ ?_; dsimp only [j]
      erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, TopPair.ofSubsetMap_fst_apply,
        TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetIso_hom, TopPair.ofSubsetMap_fst_apply,
        TopPair.excisionMap_fst_apply]; rfl
    have h1 : localHomologyMap R (ContinuousMap.subtypeVal φ.source) hsub_pre (m + 1) ≫
          (singularHomologyComplSingletonIsoOfChart R φ hz (m + 1)).hom =
        localHomologyMap R sφ hsφ_pre (m + 1) := by
      rw [hexc, Category.assoc,
        singularHomologyMap_excisionMap_comp_singularHomologyComplSingletonIsoOfChart_hom
          R φ hz (m + 1), hsrc]
    have h2 := ConcreteCategory.congr_hom h1 w; simp only [ConcreteCategory.comp_apply] at h2
    rw [hw_inc] at h2; rw [← h2]
    let eφ := singularHomologyComplSingletonIsoOfOrientation R φ hz oE hF
    let e0 := singularHomologyComplSingletonIsoOfOrientation R (OpenPartialHomeomorph.refl F)
      (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ (φ z)) oE hF
    rw [OpenPartialHomeomorph.coe_localOrientationOfOrientedChart,
      OpenPartialHomeomorph.coe_localOrientationOfOrientedChart]
    apply (ConcreteCategory.bijective_of_isIso e0.hom).1
    rw [← ConcreteCategory.comp_apply, ← singularHomologyComplSingletonIsoOfOrientation_hom_eq]
    exact (eφ.inv_hom_id_apply 1).trans (e0.inv_hom_id_apply 1).symm
  have htr_eq := localHomologyMap_translate_localOrientationOfOrientedChart_refl
    (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ (φ z))
    (by rw [OpenPartialHomeomorph.refl_source]; exact mem_univ (0 : F)) htr_pre oE hF
  have hfsub_pre : fsub ⁻¹' {0} ⊆ {⟨z, hz⟩} := fun x hx ↦
    Subtype.ext (φ.injOn x.2 hz (sub_eq_zero.1 hx))
  have hcomp_eq : fsub = tr.comp sφ := ContinuousMap.ext fun x ↦ by
    change φ x - φ z = 0 + (φ x - φ z); simp
  have hcomp_map : localHomologyMap R fsub hfsub_pre (m + 1) w =
      localHomologyMap R tr htr_pre (m + 1) (localHomologyMap R sφ hsφ_pre (m + 1) w) := by
    have h' := ConcreteCategory.congr_hom
      (localHomologyMap_comp R sφ tr hsφ_pre htr_pre (m + 1)) w
    simp only [ConcreteCategory.comp_apply] at h'
    have h_eq : localHomologyMap R fsub hfsub_pre (m + 1) =
        localHomologyMap R (tr.comp sφ) (fun x hx ↦ hsφ_pre (htr_pre hx)) (m + 1) := by
      congr 1
    rw [h_eq, ← h']
  exact hcomp_map.trans (by rw [hsφ_w, htr_eq, ← localOrientation_euclidean_eq_refl oE])

attribute [local instance] finrank_euclideanSpace_fin_succ_fact in
private lemma coord_mgradient_sphereHeight {m : ℕ}
    (v : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    (trivializationAt (EuclideanSpace ℝ (Fin (m + 1))) (TangentSpace (𝓡 (m + 1))) v
      (TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1)))
        ((chartAt (EuclideanSpace ℝ (Fin (m + 1))) v).symm y)
        (Manifold.mgradient (𝓡 (m + 1)) (sphereHeight v)
          ((chartAt (EuclideanSpace ℝ (Fin (m + 1))) v).symm y)))).2 = -y := by
  let F := EuclideanSpace ℝ (Fin (m + 1))
  let φ := chartAt F v
  have hy_tgt : y ∈ φ.target := by rw [show φ = stereographic' (m + 1) (-v) from rfl]; simp
  have hx_src : φ.symm y ∈ φ.source := φ.map_target hy_tgt
  have hsymm_md : MDifferentiableAt (𝓡 (m + 1)) (𝓡 (m + 1)) φ.symm y := by
    rw [show φ = stereographic' (m + 1) (-v) from rfl]
    exact mdifferentiableAt_atlas_symm (e := stereographic' (m + 1) (-v))
      (Exists.intro (-v) rfl) (by simp)
  have hchart_md : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ, F) φ (φ.symm y) :=
    mdifferentiableAt_atlas (e := stereographic' (m + 1) (-v)) (Exists.intro (-v) rfl) hx_src
  let Dψ : F →L[ℝ] TangentSpace (𝓡 (m + 1)) (φ.symm y) :=
    mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) φ.symm y
  let Dφ : TangentSpace (𝓡 (m + 1)) (φ.symm y) →L[ℝ] F :=
    mfderiv (𝓡 (m + 1)) 𝓘(ℝ, F) φ (φ.symm y)
  have hDcomp : Dφ.comp Dψ = ContinuousLinearMap.id ℝ F := by
    have hc : (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, F) (φ ∘ φ.symm) y : F →L[ℝ] F) =
        Dφ.comp Dψ := mfderiv_comp y hchart_md hsymm_md
    have heq : φ ∘ φ.symm =ᶠ[𝓝 y] id :=
      Filter.eventuallyEq_of_mem (φ.open_target.mem_nhds hy_tgt) fun z hz ↦ φ.right_inv hz
    rw [← hc, heq.mfderiv_eq, mfderiv_id]; rfl
  let g := Manifold.mgradient (𝓡 (m + 1)) (sphereHeight v) (φ.symm y)
  let u := Dφ g
  have hg_eq : g = Dψ u := by
    have hfin : finrank ℝ (TangentSpace (𝓡 (m + 1)) (φ.symm y)) = finrank ℝ F :=
      TauCeti.finrank_tangentSpace (I := 𝓡 (m + 1)) (φ.symm y)
    have hinj : Function.Injective Dφ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2
        fun b ↦ ⟨Dψ b, congrArg (fun L ↦ L b) hDcomp⟩
    refine hinj ?_
    change Dφ g = (Dφ.comp Dψ) u
    rw [hDcomp, ContinuousLinearMap.id_apply]
  have htriv : (trivializationAt F (TangentSpace (𝓡 (m + 1))) v
      (TotalSpace.mk' F (φ.symm y) g)).2 = u := by
    rw [TangentBundle.trivializationAt_apply]
    exact congrArg (fun L : TangentSpace (𝓡 (m + 1)) (φ.symm y) →L[ℝ] F ↦ L g)
      (mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 (m + 1)) hx_src).symm
  rw [htriv]
  refine ext_inner_right ℝ fun w ↦ ?_
  have hinn : ⟪Dψ u, Dψ w⟫_ℝ = (4 / (‖y‖ ^ 2 + 4)) ^ 2 * ⟪u, w⟫_ℝ := by
    change inner ℝ (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (stereographic' (m + 1) (-v)).symm y u)
      (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (stereographic' (m + 1) (-v)).symm y w) = _
    exact inner_mfderiv_stereographic'_symm (-v) y u w
  rw [← hg_eq, Manifold.inner_mgradient] at hinn
  have hdh : mvfderiv (𝓡 (m + 1)) (sphereHeight v) (φ.symm y) (Dψ w) =
      (-16 / (‖y‖ ^ 2 + 4) ^ 2) * ⟪y, w⟫_ℝ := by
    have hcomp_h : HasFDerivAt (sphereHeight v ∘ φ.symm)
        ((-16 / (‖y‖ ^ 2 + 4) ^ 2) • innerSL ℝ y) y := by
      rw [sphereHeight_comp_chartAt_symm]; exact hasFDerivAt_stereographicHeight y
    have hmfd : MDifferentiableAt (𝓡 (m + 1)) 𝓘(ℝ) (sphereHeight v) (φ.symm y) :=
      ((contMDiff_sphereHeight (m := 1) v) (φ.symm y)).mdifferentiableAt one_ne_zero
    have hchain : fderiv ℝ (sphereHeight v ∘ φ.symm) y w =
        mvfderiv (𝓡 (m + 1)) (sphereHeight v) (φ.symm y) (Dψ w) := by
      have := mvfderiv_comp_apply y hmfd hsymm_md w
      rwa [mvfderiv_eq_fderiv] at this
    rw [← hchain, hcomp_h.fderiv]; simp [innerSL_apply_apply]
  rw [hdh] at hinn
  have huw : ⟪u, w⟫_ℝ = -⟪y, w⟫_ℝ := by
    have hpos : 0 < ‖y‖ ^ 2 + 4 := by positivity
    field_simp at hinn; linarith
  rw [huw, ← inner_neg_left]

attribute [local instance] finrank_euclideanSpace_fin_succ_fact in
private lemma sectionIndex_mgradient_sphereHeight_pole (m : ℕ)
    (o : Manifold.Orientation (𝓡 (m + 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (Fin (m + 1)))
    (p q : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hpq : sphereHeight p = fun x ↦ ε * sphereHeight q x)
    (hs_cont : Continuous fun x ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) x
        (Manifold.mgradient (𝓡 (m + 1)) (sphereHeight p) x))
    (hZ : {x : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 |
      Manifold.mgradient (𝓡 (m + 1)) (sphereHeight p) x = 0}.Finite) :
    o.toVectorBundleOrientation.sectionIndex finrank_euclideanSpace_fin
        (o.toHomologicalOrientation finrank_euclideanSpace_fin) hs_cont q =
      SignType.sign ((-ε) ^ (m + 1)) := by
  let F := EuclideanSpace ℝ (Fin (m + 1))
  have hF : finrank ℝ F = m + 1 := finrank_euclideanSpace_fin
  let s := Manifold.mgradient (𝓡 (m + 1)) (sphereHeight p)
  let φ := chartAt F q
  let e := trivializationAt F (TangentSpace (𝓡 (m + 1))) q
  let oE := o.orientationAt q
  have hqe : q ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' q
  have hqφ : q ∈ φ.source := mem_chart_source F q
  have he_oz : e.mapOrientation (Fin (m + 1)) hqe (o.toVectorBundleOrientation q) = oE := by
    induction o using Manifold.Orientation.inductionOn with
    | _ l =>
      dsimp only [oE]
      rw [Manifold.Orientation.toVectorBundleOrientation_mk,
        Manifold.Orientation.orientationAt_mk,
        Manifold.OrientationLift.toVectorBundleOrientation_apply,
        l.mapOrientation_orientationAt hqφ, l.orientationAt_eq]
  obtain ⟨W, hW_sub, hW_open, hqW⟩ := _root_.eventually_nhds_iff.1
    ((o.toVectorBundleOrientation.eventually_mapOrientation_eq (by simp) e hqe).mono
      fun x hx hxe ↦ (hx hxe).trans he_oz)
  let U : Set (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
    ((W ∩ e.baseSet) ∩ φ.source) ∩ ({x | s x = 0} \ {q})ᶜ
  have hUo : IsOpen U :=
    ((hW_open.inter e.open_baseSet).inter φ.open_source).inter hZ.sdiff.isClosed.isOpen_compl
  have hs_smul (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
      s x = ε • Manifold.mgradient (𝓡 (m + 1)) (sphereHeight q) x := by
    refine (Manifold.eq_mgradient_iff.2 fun v ↦ ?_).symm
    rw [real_inner_smul_left, Manifold.inner_mgradient]
    have hsc : sphereHeight p = ε • sphereHeight q := hpq
    rw [hsc, mvfderiv_const_smul_field (sphereHeight q) x ε]; rfl
  have hsz : s q = 0 := by
    rw [hs_smul q, Manifold.mgradient_eq_zero_iff.2
      ((mvfderiv_sphereHeight_eq_zero_iff q q).2 (.inl rfl)), smul_zero]
  have hqU : q ∈ U := ⟨⟨⟨hqW, hqe⟩, hqφ⟩, fun h ↦ h.2 rfl⟩
  have hUz : ∀ x ∈ U, s x = 0 → x = q :=
    fun x hx h0 ↦ by_contra fun hne ↦ hx.2 ⟨h0, hne⟩
  have hUe : U ⊆ e.baseSet := fun _ hx ↦ hx.1.1.2
  have hUφ : U ⊆ φ.source := fun _ hx ↦ hx.1.2
  have hφq : φ q = 0 := by
    simpa [φ, extChartAt_coe] using extChartAt_sphere_apply_self (n := m + 1) q
  have hcoord (y : F) : (e (TotalSpace.mk' F (φ.symm y) (s (φ.symm y)))).2 = (-ε) • y := by
    have hy_tgt : y ∈ φ.target := by rw [show φ = stereographic' (m + 1) (-q) from rfl]; simp
    have hy_base : φ.symm y ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using φ.map_target hy_tgt
    have hlin := congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hy_base) (s (φ.symm y))
    have hlin2 := congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hy_base)
      (Manifold.mgradient (𝓡 (m + 1)) (sphereHeight q) (φ.symm y))
    change _ = (-ε) • y
    rw [← hlin, hs_smul, map_smul, hlin2, coord_mgradient_sphereHeight q y, smul_neg, neg_smul]
  have hfd : HasFDerivAt (fun y : F ↦ (e (TotalSpace.mk' F (φ.symm y) (s (φ.symm y)))).2)
      ((-ε) • ContinuousLinearMap.id ℝ F) (φ q) := by
    rw [hφq]; simp_rw [hcoord]
    exact ((hasFDerivAt_id (𝕜 := ℝ) (0 : F)).const_smul (-ε)).congr_fderiv (by ext w; simp)
  have hdet_eq : ((-ε) • ContinuousLinearMap.id ℝ F).det = (-ε) ^ (m + 1) := by
    change LinearMap.det ((-ε) • LinearMap.id : F →ₗ[ℝ] F) = _
    rw [LinearMap.det_smul, hF, LinearMap.det_id, mul_one]
  have hdet_ne : ((-ε) • ContinuousLinearMap.id ℝ F).det ≠ 0 := by
    rw [hdet_eq]; rcases hε with rfl | rfl <;> norm_num
  rw [o.toVectorBundleOrientation.sectionIndex_eq_sign_det_of_hasFDerivAt hF
    (o.toHomologicalOrientation hF) hs_cont e φ hUo hqU hUz hsz hUe hUφ
    (fun x hx ↦ hW_sub x hx.1.1.1 (hUe hx))
    (localHomologyMap_chartAt_sub_localOrientation o q) hfd hdet_ne, hdet_eq]

attribute [local instance] finrank_euclideanSpace_fin_succ_fact in
/-- **Poincaré–Hopf / Euler number of `TS^{m+1}`**: for every smooth orientation `o` of
`S^{m+1}`, `⟨e(TS^{m+1}), [S^{m+1}]⟩ = 1 + (-1)^(m + 1)`. -/
theorem evalFundamentalClass_eulerClass_sphere_tangent (m : ℕ)
    (o : Manifold.Orientation (𝓡 (m + 1))
      (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (Fin (m + 1))) :
    ((o.toHomologicalOrientation finrank_euclideanSpace_fin).evalFundamentalClass
      finrank_euclideanSpace_fin (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id _)
      (o.toVectorBundleOrientation.eulerClass finrank_euclideanSpace_fin)).down =
      1 + (-1 : ℤ) ^ (m + 1) := by
  let E := EuclideanSpace ℝ (Fin (m + 2))
  let F := EuclideanSpace ℝ (Fin (m + 1))
  have hF : finrank ℝ F = m + 1 := finrank_euclideanSpace_fin
  have hp_mem : EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ) ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ))]
  let p : sphere (0 : E) 1 := ⟨EuclideanSpace.single 0 1, hp_mem⟩
  let s : ∀ x : sphere (0 : E) 1, TangentSpace (𝓡 (m + 1)) x :=
    Manifold.mgradient (𝓡 (m + 1)) (sphereHeight p)
  have hs_cont : Continuous fun x ↦ TotalSpace.mk' F x (s x) :=
    (Manifold.contMDiff_mgradient (n := ∞)
      ((contMDiff_sphereHeight p).of_le le_top)).continuous
  have hzero_iff (x : sphere (0 : E) 1) : s x = 0 ↔ x = p ∨ x = -p :=
    Manifold.mgradient_eq_zero_iff.trans (mvfderiv_sphereHeight_eq_zero_iff p x)
  have hne_poles : p ≠ -p := ne_neg_of_mem_unit_sphere ℝ p
  have hZ_eq : {x : sphere (0 : E) 1 | s x = 0} = ({p, -p} : Set (sphere (0 : E) 1)) := by
    ext x; simp [hzero_iff]
  have hZ : {x : sphere (0 : E) 1 | s x = 0}.Finite :=
    hZ_eq ▸ (finite_singleton (-p) |>.insert p)
  rw [o.toVectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex hF
    (o.toHomologicalOrientation hF) hs_cont hF hZ]
  have hfin_eq : hZ.toFinset = {p, -p} := by ext x; simp [hZ_eq]
  rw [hfin_eq, Finset.sum_pair hne_poles,
    sectionIndex_mgradient_sphereHeight_pole m o p p 1 (.inl rfl)
      (funext fun _ ↦ (one_mul _).symm) hs_cont hZ,
    sectionIndex_mgradient_sphereHeight_pole m o p (-p) (-1) (.inr rfl)
      (funext fun x ↦ by rw [sphereHeight_neg, Pi.neg_apply, neg_one_mul, neg_neg]) hs_cont hZ]
  have h1 : (SignType.sign ((-1 : ℝ) ^ (m + 1)) : ℤ) = (-1 : ℤ) ^ (m + 1) := by
    rcases Nat.even_or_odd (m + 1) with hev | hodd
    · rw [hev.neg_one_pow, hev.neg_one_pow]; simp
    · rw [hodd.neg_one_pow, hodd.neg_one_pow]; simp
  have h2 : (SignType.sign ((-(-1 : ℝ)) ^ (m + 1)) : ℤ) = 1 := by
    rw [neg_neg, one_pow]; simp
  linarith

end SphereEulerNumber

end TauCeti

end
