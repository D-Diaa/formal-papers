module

public import PaperLib.Topology.Homotopy.DoldFibration.Defs
public import TauCeti.Topology.Homotopy.MappingPath.Basic

import TauCeti.Topology.Homotopy.HurewiczFibration.PathPullback
import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction
import TauCeti.Topology.Homotopy.Sigma

/-!
# Dold's Characterization, Fiber Invariance, and Operations on h-Fibrations

This module develops Dold's characterization of h-fibrations (`Topology.IsHFibration`) as maps
fiber homotopy equivalent to Hurewicz fibrations, homotopy invariance of fibers over a
path-connected base, total-space path connectedness and path-component localization, and
closure under Whitney sums and disjoint unions.

## Main declarations

* `Topology.IsHFibration.fiberHomotopyEquivEndpoint`: an h-fibration is fiber homotopy equivalent
  to the endpoint fibration of its mapping-path space.
* `Topology.IsHFibration.of_fiberHomotopyEquiv`: a continuous map fiber homotopy equivalent to a
  Hurewicz fibration is an h-fibration.
* `Topology.IsHFibration.up`: universe lifting for h-fibrations.
* `Topology.isHFibration_iff_fiberHomotopyEquiv`: characterization of h-fibrations as maps fiber
  homotopy equivalent to Hurewicz fibrations.
* `Topology.IsHFibration.fiberHomotopyEquiv_fibers`: homotopy equivalence of all fibers over a
  path-connected base.
* `Topology.IsHFibration.pathConnectedSpace_fibers` and `Topology.IsHFibration.pathConnectedSpace`:
  path connectedness of all fibers and of the total space when the base is path-connected and one
  fiber is path-connected.
* `Topology.IsHFibration.image_pathComponent_eq`, `Topology.IsHFibration.restrict_pathComponent`,
  `Topology.IsHFibration.restrict_image_pathComponent`, `Topology.isHFibration_of_pathComponent`,
  and `Topology.isHFibration_iff_pathComponent`: path-component image property and localization
  to path components on locally path-connected total spaces.
* `Topology.WhitneySum`: Whitney sum of an indexed family over a common base, with
  `whitneySum_def`, `WhitneySum.ext`, `WhitneySum.proj`, `WhitneySum.component`,
  `WhitneySum.fiberHomeomorph`, `WhitneySum.homeomorphNonempty`, `WhitneySum.homeomorphEmpty`,
  and `WhitneySum.isHFibration_proj`.
* `Topology.IsHFibration.sigmaMap`, `Topology.IsHFibration.sigma`, and
  `Topology.isHFibration_sigmaMk`: disjoint unions, fold maps, and summand inclusions of
  h-fibrations.
-/

@[expose] public section

open TauCeti unitInterval Set

universe w u u' v

namespace Topology

/-! ### Dold's characterization of h-fibrations -/

section Characterization

variable {E : Type u} {E' : Type u'} {B : Type v}
  [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace B]

/-- An h-fibration `p : C(E, B)` is fiber homotopy equivalent to the endpoint fibration of its
mapping-path space `MappingPathSpace p`. -/
noncomputable def IsHFibration.fiberHomotopyEquivEndpoint {p : C(E, B)}
    (hp : IsHFibration.{max u v} p) :
    FiberHomotopyEquiv p (MappingPathSpace.endpoint p) := by
  let γ : C(I × MappingPathSpace p, B) := ⟨fun q ↦ q.2.val.2 q.1, by fun_prop⟩
  have hγ₀ : ∀ x : MappingPathSpace p, γ (0, x) = p (MappingPathSpace.proj p x) :=
    fun x ↦ x.property.trans (congrArg p (MappingPathSpace.proj_apply p x).symm)
  have hex := (hasWeakCoveringHomotopyProperty_iff_fiberHomotopic p).1
    (hp.hasWeakCoveringHomotopyProperty (MappingPathSpace p))
    (MappingPathSpace.proj p) γ hγ₀
  let G : C(I × MappingPathSpace p, E) := hex.choose
  have hG : p ∘ G = γ := hex.choose_spec.1
  have hT : ContinuousMap.FiberHomotopic p ⟨fun x ↦ G (0, x), by fun_prop⟩
      (MappingPathSpace.proj p) := hex.choose_spec.2
  let G₀ : C(MappingPathSpace p, E) := ⟨fun x ↦ G (0, x), by fun_prop⟩
  let g : C(MappingPathSpace p, E) := ⟨fun x ↦ G (1, x), by fun_prop⟩
  have hg : p.comp g = MappingPathSpace.endpoint p :=
    ContinuousMap.ext fun x ↦ (congrFun hG (1, x)).trans (MappingPathSpace.endpoint_apply p x).symm
  have hleft : p.FiberHomotopic (g.comp (MappingPathSpace.incl p)) (.id E) := by
    have h₁ : p.FiberHomotopic (G₀.comp (MappingPathSpace.incl p)) (.id E) := by
      simpa [MappingPathSpace.proj_comp_incl] using hT.precomp (MappingPathSpace.incl p)
    have h₂ : p.FiberHomotopic (G₀.comp (MappingPathSpace.incl p))
        (g.comp (MappingPathSpace.incl p)) := by
      refine ContinuousMap.fiberHomotopic_iff_exists_homotopy.2 ⟨{
        toFun := fun q ↦ G (q.1, MappingPathSpace.incl p q.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun _ ↦ rfl
        map_one_left := fun _ ↦ rfl }, fun e t ↦ ?_⟩
      have hpt : p (G (t, MappingPathSpace.incl p e)) = p e := by
        simpa [γ, MappingPathSpace.incl_val] using congrFun hG (t, MappingPathSpace.incl p e)
      have hp0 : p (G (0, MappingPathSpace.incl p e)) = p e := by
        simpa [γ, MappingPathSpace.incl_val] using congrFun hG (0, MappingPathSpace.incl p e)
      have hp1 : p (G (1, MappingPathSpace.incl p e)) = p e := by
        simpa [γ, MappingPathSpace.incl_val] using congrFun hG (1, MappingPathSpace.incl p e)
      exact ⟨hpt.trans hp0.symm, hpt.trans hp1.symm⟩
    exact h₂.symm.trans h₁
  have hright : (MappingPathSpace.endpoint p).FiberHomotopic
      ((MappingPathSpace.incl p).comp g) (.id (MappingPathSpace p)) := by
    have hH₀_mem (x : MappingPathSpace p) : x.val.2 0 = p (G₀ x) := by
      have h0 : p (G (0, x)) = x.val.2 0 := congrFun hG (0, x)
      exact h0.symm
    let H₀ : C(MappingPathSpace p, MappingPathSpace p) :=
      ⟨fun x ↦ ⟨(G₀ x, x.val.2), hH₀_mem x⟩,
        (G₀.continuous.prodMk continuous_subtype_val.snd).subtype_mk _⟩
    have h₃ : (MappingPathSpace.endpoint p).FiberHomotopic H₀
        ((MappingPathSpace.incl p).comp g) := by
      have hpath (q : I × MappingPathSpace p) :
          q.2.val.2 (Set.Icc.convexComb q.1 1 0) = p (G q) := by
        rw [Set.Icc.convexComb_zero]
        exact (congrFun hG q).symm
      have hcont : Continuous fun q : I × MappingPathSpace p ↦
          (⟨fun t ↦ q.2.val.2 (Set.Icc.convexComb q.1 1 t),
            q.2.val.2.continuous.comp (Set.Icc.continuous_convexComb _ _)⟩ : C(I, B)) := by
        apply ContinuousMap.continuous_of_continuous_uncurry
        exact ((continuous_snd.comp continuous_fst).subtype_val.snd).eval
          (Set.Icc.continuous_convexComb_prod.comp
            ((continuous_fst.comp continuous_fst).prodMk
              (continuous_const.prodMk continuous_snd)))
      refine ContinuousMap.fiberHomotopic_iff_exists_homotopy.2 ⟨{
        toFun := fun q ↦ ⟨(G q,
          ⟨fun t ↦ q.2.val.2 (Set.Icc.convexComb q.1 1 t),
            q.2.val.2.continuous.comp (Set.Icc.continuous_convexComb q.1 1)⟩), hpath q⟩
        continuous_toFun := (G.continuous.prodMk hcont).subtype_mk _
        map_zero_left := fun x ↦ Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t ↦ by
          simp [H₀]))
        map_one_left := fun x ↦ Subtype.ext (Prod.ext (by simp [g]) (ContinuousMap.ext fun t ↦ by
          have h1 : x.val.2 1 = p (g x) := (congrFun hG (1, x)).symm
          simp [g, h1])) }, fun x s ↦ ?_⟩
      have h1 : x.val.2 1 = p (g x) := (congrFun hG (1, x)).symm
      refine ⟨?_, ?_⟩
      · rw [MappingPathSpace.endpoint_apply, MappingPathSpace.endpoint_apply]
        change x.val.2 (Set.Icc.convexComb s 1 1) = x.val.2 1
        rw [Set.Icc.convexComb_one]
      · rw [MappingPathSpace.endpoint_apply, ContinuousMap.comp_apply,
          MappingPathSpace.endpoint_apply]
        change x.val.2 (Set.Icc.convexComb s 1 1) = (MappingPathSpace.incl p (g x)).val.2 1
        rw [Set.Icc.convexComb_one, MappingPathSpace.incl_val, ContinuousMap.const_apply]
        exact h1
    have h₄ : (MappingPathSpace.endpoint p).FiberHomotopic H₀ (.id (MappingPathSpace p)) := by
      obtain ⟨T, hTprop⟩ := ContinuousMap.fiberHomotopic_iff_exists_homotopy.1 hT
      have hT_mem (q : I × MappingPathSpace p) : q.2.val.2 0 = p (T q) :=
        q.2.property.trans ((congrArg p (MappingPathSpace.proj_apply p q.2).symm).trans
          (hTprop q.2 q.1).2.symm)
      refine ContinuousMap.fiberHomotopic_iff_exists_homotopy.2 ⟨{
        toFun := fun q ↦ ⟨(T q, q.2.val.2), hT_mem q⟩
        continuous_toFun :=
          (T.continuous.prodMk (continuous_snd.subtype_val.snd)).subtype_mk _
        map_zero_left := fun x ↦ Subtype.ext (Prod.ext (T.apply_zero x) rfl)
        map_one_left := fun x ↦ Subtype.ext (Prod.ext
          ((T.apply_one x).trans (MappingPathSpace.proj_apply p x)) rfl) }, fun x _ ↦ ?_⟩
      refine ⟨?_, ?_⟩
      · rw [MappingPathSpace.endpoint_apply, MappingPathSpace.endpoint_apply]
        rfl
      · rw [MappingPathSpace.endpoint_apply, ContinuousMap.id_apply,
          MappingPathSpace.endpoint_apply]
        rfl
    exact h₃.symm.trans h₄
  exact FiberHomotopyEquiv.ofFiberHomotopic (MappingPathSpace.incl p) g
    (MappingPathSpace.endpoint_comp_incl p) hg hleft hright

/-- A continuous map fiber homotopy equivalent to a Hurewicz fibration is an h-fibration. -/
theorem IsHFibration.of_fiberHomotopyEquiv {p : C(E, B)} {q : C(E', B)}
    (hq : IsHurewiczFibration.{w} q) (Φ : FiberHomotopyEquiv p q) :
    IsHFibration.{w} p := by
  refine isHFibration_iff.2 ⟨p.continuous, fun A _ ↦ ?_⟩
  rw [hasWeakCoveringHomotopyProperty_iff_fiberHomotopic p]
  intro f H hH
  have hH' : ∀ a, H (0, a) = q (Φ.toFun (f a)) := fun a ↦
    (hH a).trans (DFunLike.congr_fun Φ.comp_toFun.symm (f a))
  obtain ⟨G', hG', hG'₀⟩ := (hq.hasHomotopyLiftingProperty A) (Φ.toFun.comp f) H hH'
  refine ⟨Φ.invFun.comp G', ?_, ?_⟩
  · ext z
    have hqG : q (G' z) = H z := congrFun hG' z
    calc
      p (Φ.invFun (G' z)) = q (G' z) := DFunLike.congr_fun Φ.comp_invFun (G' z)
      _ = H z := hqG
  · have hcomp : (⟨fun a ↦ (Φ.invFun.comp G') (0, a), by fun_prop⟩ : C(A, E)) =
        (Φ.invFun.comp Φ.toFun).comp f :=
      ContinuousMap.ext fun a ↦ congrArg Φ.invFun (hG'₀ a)
    rw [hcomp]
    simpa using Φ.left_inv_fiberHomotopic.precomp f

/-- An h-fibration for test spaces in `Type (max u v)` is an h-fibration for test spaces in
every universe. -/
theorem IsHFibration.up {p : E → B} (hp : IsHFibration.{max u v} p) :
    IsHFibration.{w} p := by
  let pC : C(E, B) := ⟨p, hp.continuous⟩
  exact IsHFibration.of_fiberHomotopyEquiv (p := pC)
    (MappingPathSpace.isHurewiczFibration_endpoint.{w} pC)
    (hp.fiberHomotopyEquivEndpoint (p := pC))

/-- A continuous map `p : C(E, B)` is an h-fibration if and only if it is fiber homotopy
equivalent to a Hurewicz fibration. -/
theorem isHFibration_iff_fiberHomotopyEquiv {p : C(E, B)} :
    IsHFibration.{max u v} p ↔
      ∃ (E' : Type (max u v)) (_ : TopologicalSpace E') (q : C(E', B)),
        IsHurewiczFibration.{max u v} q ∧ Nonempty (FiberHomotopyEquiv p q) := by
  constructor
  · intro hp
    exact ⟨MappingPathSpace p, inferInstance, MappingPathSpace.endpoint p,
      MappingPathSpace.isHurewiczFibration_endpoint p, ⟨hp.fiberHomotopyEquivEndpoint⟩⟩
  · rintro ⟨E', _, q, hq, ⟨Φ⟩⟩
    exact IsHFibration.of_fiberHomotopyEquiv hq Φ

end Characterization

/-! ### Fiber invariance, connectedness, and component localization -/

section FiberInvariance

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

private theorem homotopyEquiv_pathConnectedSpace {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y)
    [PathConnectedSpace X] : PathConnectedSpace Y := by
  refine ⟨⟨e (Classical.arbitrary X)⟩, fun y₁ y₂ ↦ ?_⟩
  obtain ⟨H⟩ := e.right_inv
  have hy (y : Y) : Joined (e (e.symm y)) y :=
    ⟨⟨⟨fun t ↦ H (t, y), by fun_prop⟩, H.apply_zero y, H.apply_one y⟩⟩
  exact (hy y₁).symm.trans
    (((PathConnectedSpace.joined (e.symm y₁) (e.symm y₂)).map e.continuous).trans (hy y₂))

/-- Over a path-connected base, any two fibers of an h-fibration are homotopy equivalent. -/
theorem IsHFibration.fiberHomotopyEquiv_fibers [PathConnectedSpace B] {p : E → B}
    (hp : IsHFibration.{max u v} p) (b₁ b₂ : B) :
    Nonempty (ContinuousMap.HomotopyEquiv (p ⁻¹' {b₁}) (p ⁻¹' {b₂})) := by
  let pC : C(E, B) := ⟨p, hp.continuous⟩
  let Φ := hp.fiberHomotopyEquivEndpoint (p := pC)
  let γ := PathConnectedSpace.somePath b₁ b₂
  let α : C(I, B) := γ.toContinuousMap
  have hq : IsHurewiczFibration.{max u v} (MappingPathSpace.endpoint pC) :=
    MappingPathSpace.isHurewiczFibration_endpoint pC
  let ψ := PathPullback.fiberHomotopyEquiv (α := α) hq 0 1
  let d₁ : (p ⁻¹' {b₁}) ≃ₜ {e : E // pC e = b₁} :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let d₂ : {e : E // pC e = b₂} ≃ₜ (p ⁻¹' {b₂}) :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let e₁ : (MappingPathSpace.endpoint pC ⁻¹' {α 0}) ≃ₜ
      {x : MappingPathSpace pC // MappingPathSpace.endpoint pC x = b₁} :=
    { toFun := fun x ↦ ⟨x.1, (Set.mem_singleton_iff.1 x.2).trans γ.source⟩
      invFun := fun x ↦ ⟨x.1, Set.mem_singleton_iff.2 (x.2.trans γ.source.symm)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let e₂ : (MappingPathSpace.endpoint pC ⁻¹' {α 1}) ≃ₜ
      {x : MappingPathSpace pC // MappingPathSpace.endpoint pC x = b₂} :=
    { toFun := fun x ↦ ⟨x.1, (Set.mem_singleton_iff.1 x.2).trans γ.target⟩
      invFun := fun x ↦ ⟨x.1, Set.mem_singleton_iff.2 (x.2.trans γ.target.symm)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  exact ⟨((d₁.toHomotopyEquiv.trans (Φ.fiber b₁)).trans e₁.symm.toHomotopyEquiv).trans
    (ψ.trans ((e₂.toHomotopyEquiv.trans (Φ.fiber b₂).symm).trans d₂.toHomotopyEquiv))⟩

/-- Over a path-connected base, if one fiber of an h-fibration is path-connected, then every
fiber is path-connected. -/
theorem IsHFibration.pathConnectedSpace_fibers [PathConnectedSpace B] {p : E → B}
    (hp : IsHFibration.{max u v} p) {b₀ : B} (hb₀ : PathConnectedSpace (p ⁻¹' {b₀}))
    (b : B) : PathConnectedSpace (p ⁻¹' {b}) :=
  let ⟨e⟩ := hp.fiberHomotopyEquiv_fibers b₀ b
  @homotopyEquiv_pathConnectedSpace _ _ _ _ e hb₀

/-- An h-fibration maps each path component of the total space onto the path component of its
image. -/
theorem IsHFibration.image_pathComponent_eq {p : E → B} (hp : IsHFibration.{0} p) (e₀ : E) :
    p '' pathComponent e₀ = pathComponent (p e₀) := by
  refine (hp.continuous.image_pathComponent_subset e₀).antisymm fun b hb ↦ ?_
  let γ : Path (p e₀) b := hb.somePath
  let H : C(I × PUnit, B) := ⟨fun z ↦ γ z.1, by fun_prop⟩
  obtain ⟨G, K, hG, _⟩ := hp.hasWeakCoveringHomotopyProperty PUnit
    (ContinuousMap.const PUnit e₀) H fun _ ↦ γ.source
  have hjoined : Joined e₀ (G (1, PUnit.unit)) := by
    have h1 : Joined (G (0, PUnit.unit)) e₀ :=
      ⟨⟨⟨fun t ↦ K (t, PUnit.unit), by fun_prop⟩, K.apply_zero _, K.apply_one _⟩⟩
    have h2 : Joined (G (0, PUnit.unit)) (G (1, PUnit.unit)) :=
      ⟨⟨⟨fun t ↦ G (t, PUnit.unit), by fun_prop⟩, rfl, rfl⟩⟩
    exact h1.symm.trans h2
  exact ⟨G (1, PUnit.unit), hjoined, (congrFun hG (1, PUnit.unit)).trans γ.target⟩

/-- If the base of an h-fibration is path-connected and at least one fiber is path-connected,
then the total space is path-connected. -/
theorem IsHFibration.pathConnectedSpace [PathConnectedSpace B] {p : E → B}
    (hp : IsHFibration.{max u v} p) {b₀ : B} (hb₀ : PathConnectedSpace (p ⁻¹' {b₀})) :
    PathConnectedSpace E := by
  have hfib : ∀ b : B, PathConnectedSpace (p ⁻¹' {b}) := hp.pathConnectedSpace_fibers hb₀
  obtain ⟨e₀, -⟩ := (hfib b₀).nonempty
  refine ⟨⟨e₀⟩, fun x y ↦ ?_⟩
  have hy : p y ∈ p '' pathComponent x := by
    rw [(hp.down.{0, max u v}).image_pathComponent_eq x]
    exact PathConnectedSpace.joined (p x) (p y)
  obtain ⟨x', hxx', hx'y⟩ := hy
  have hfiby := hfib (p y)
  have hx'y_joined : Joined x' y :=
    (@PathConnectedSpace.joined _ _ hfiby ⟨x', hx'y⟩ ⟨y, rfl⟩).map continuous_subtype_val
  exact hxx'.trans hx'y_joined

private def homeomorphSubtypeUniv {X : Type*} [TopologicalSpace X] {P : X → Prop}
    (hP : ∀ x, P x) : X ≃ₜ {x : X // P x} where
  toFun x := ⟨x, hP x⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

/-- Restricting an h-fibration to a path component of the total space and the corresponding path
component of the base yields an h-fibration. -/
theorem IsHFibration.restrict_pathComponent {p : E → B} (hp : IsHFibration.{w} p) (e₀ : E) :
    IsHFibration.{w}
      (Set.MapsTo.restrict p (pathComponent e₀) (pathComponent (p e₀))
        fun _ h ↦ h.map hp.continuous) := by
  have hS : ∀ ⦃e e' : E⦄, e ∈ pathComponent e₀ → Joined e e' → e' ∈ pathComponent e₀ :=
    fun _ _ he hee' ↦ he.trans hee'
  have h1 : IsHFibration.{w} ((pathComponent (p e₀)).restrictPreimage (p ∘ Subtype.val :
      pathComponent e₀ → B)) :=
    (hp.comp_subtypeVal hS).restrictPreimage (pathComponent (p e₀))
  let e : pathComponent e₀ ≃ₜ
      {x : pathComponent e₀ // (p ∘ Subtype.val) x ∈ pathComponent (p e₀)} :=
    homeomorphSubtypeUniv fun x ↦ x.2.map hp.continuous
  exact h1.comp_homeomorph e

/-- Restricting an h-fibration to a path component of the total space and its image yields an
h-fibration. -/
theorem IsHFibration.restrict_image_pathComponent {p : E → B} (hp : IsHFibration.{w} p)
    (e₀ : E) :
    IsHFibration.{w}
      (Set.MapsTo.restrict p (pathComponent e₀) (p '' pathComponent e₀)
        fun _ h ↦ ⟨_, h, rfl⟩) := by
  have hS : ∀ ⦃e e' : E⦄, e ∈ pathComponent e₀ → Joined e e' → e' ∈ pathComponent e₀ :=
    fun _ _ he hee' ↦ he.trans hee'
  have h1 : IsHFibration.{w} ((p '' pathComponent e₀).restrictPreimage (p ∘ Subtype.val :
      pathComponent e₀ → B)) :=
    (hp.comp_subtypeVal hS).restrictPreimage (p '' pathComponent e₀)
  let e : pathComponent e₀ ≃ₜ
      {x : pathComponent e₀ // (p ∘ Subtype.val) x ∈ p '' pathComponent e₀} :=
    homeomorphSubtypeUniv fun x ↦ ⟨x.1, x.2, rfl⟩
  exact h1.comp_homeomorph e

private theorem continuous_of_open_pieces {κ : Type*} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {U : κ → Set X} (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) {f : X → Y}
    (hf : ∀ i, Continuous fun x : U i ↦ f x.1) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i, hx⟩ := hcover x
  have hcon : ContinuousOn f (U i) := continuousOn_iff_continuous_domRestrict.2 (hf i)
  exact hcon.continuousAt ((hU i).mem_nhds hx)

/-- On a locally path-connected total space, a map that carries each path component onto a path
component of the base and restricts to an h-fibration on each path component is an h-fibration.
-/
theorem isHFibration_of_pathComponent [LocallyPathConnectedSpace E] {p : E → B}
    (himg : ∀ e₀, ∃ b₀, p '' pathComponent e₀ = pathComponent b₀)
    (hrest : ∀ e₀, IsHFibration.{w}
      (Set.MapsTo.restrict p (pathComponent e₀) (p '' pathComponent e₀)
        fun _ h ↦ ⟨_, h, rfl⟩)) :
    IsHFibration.{w} p := by
  have hpc : Continuous p := by
    rw [continuous_iff_continuousAt]
    intro e₀
    have hcon : Continuous ((pathComponent e₀).domRestrict p) :=
      continuous_subtype_val.comp (hrest e₀).continuous
    rw [← continuousOn_iff_continuous_domRestrict] at hcon
    exact hcon.continuousAt ((IsOpen.pathComponent e₀).mem_nhds (mem_pathComponent_self e₀))
  let pC : C(E, B) := ⟨p, hpc⟩
  refine isHFibration_iff.2 ⟨hpc, fun A _ ↦ ?_⟩
  change HasWeakCoveringHomotopyProperty pC A
  rw [hasWeakCoveringHomotopyProperty_iff_fiberHomotopic pC]
  intro f H hH
  let P (c : ZerothHomotopy E) : Set E := pathComponent c.out
  let Ac (c : ZerothHomotopy E) : Set A := f ⁻¹' P c
  have hAc_open (c : ZerothHomotopy E) : IsOpen (Ac c) :=
    (IsOpen.pathComponent c.out).preimage f.continuous
  let cOf (a : A) : ZerothHomotopy E := ZerothHomotopy.mk (f a)
  have ha_mem (a : A) : a ∈ Ac (cOf a) :=
    Quotient.exact (Quotient.out_eq (cOf a))
  have hc_eq {c : ZerothHomotopy E} {a : A} (ha : a ∈ Ac c) : cOf a = c :=
    (Quotient.sound ha).symm.trans (Quotient.out_eq c)
  have himg_eq (c : ZerothHomotopy E) : p '' P c = pathComponent (p c.out) := by
    obtain ⟨b₀, hb₀⟩ := himg c.out
    have hmem : p c.out ∈ pathComponent b₀ := hb₀ ▸ ⟨c.out, mem_pathComponent_self _, rfl⟩
    exact hb₀.trans (pathComponent_congr hmem).symm
  have hH_mem (c : ZerothHomotopy E) (z : I × Ac c) : H (z.1, z.2.1) ∈ p '' P c := by
    rw [himg_eq c]
    have h0 : p (f z.2.1) ∈ pathComponent (p c.out) := by
      rw [← himg_eq c]
      exact ⟨f z.2.1, z.2.2, rfl⟩
    have hpath : Joined (H (0, z.2.1)) (H (z.1, z.2.1)) :=
      ⟨⟨⟨fun s ↦ H (s * z.1, z.2.1), by fun_prop⟩, by simp, by simp⟩⟩
    rw [hH z.2.1] at hpath
    exact h0.trans hpath
  have hex (c : ZerothHomotopy E) :
      ∃ (Gc : C(I × Ac c, P c))
        (Kc : ContinuousMap.Homotopy ⟨fun a ↦ Gc (0, a), by fun_prop⟩
          ⟨fun a ↦ ⟨f a.1, a.2⟩, by fun_prop⟩),
        (∀ z, p (Gc z).1 = H (z.1, z.2.1)) ∧
          (∀ a t, p (Kc (t, a)).1 = p (Gc (0, a)).1 ∧ p (Kc (t, a)).1 = p (f a.1)) := by
    let fc : C(Ac c, P c) := ⟨fun a ↦ ⟨f a.1, a.2⟩, by fun_prop⟩
    let Hc : C(I × Ac c, p '' P c) := ⟨fun z ↦ ⟨H (z.1, z.2.1), hH_mem c z⟩, by fun_prop⟩
    obtain ⟨Gc, Kc, hGc, hKc⟩ := (hrest c.out).hasWeakCoveringHomotopyProperty (Ac c) fc Hc
      fun a ↦ Subtype.ext (hH a.1)
    exact ⟨Gc, Kc, fun z ↦ congrArg Subtype.val (congrFun hGc z),
      fun a t ↦ ⟨congrArg Subtype.val (hKc a t).1, congrArg Subtype.val (hKc a t).2⟩⟩
  choose Gc Kc hGc hKc using hex
  let Gfun (z : I × A) : E := (Gc (cOf z.2) (z.1, ⟨z.2, ha_mem z.2⟩)).1
  let Kfun (z : I × A) : E := (Kc (cOf z.2) (z.1, ⟨z.2, ha_mem z.2⟩)).1
  have hGcast : ∀ {c₁ c₂ : ZerothHomotopy E} (h : c₁ = c₂) (t : I) {a : A}
      (h₁ : a ∈ Ac c₁) (h₂ : a ∈ Ac c₂),
      (Gc c₁ (t, ⟨a, h₁⟩)).1 = (Gc c₂ (t, ⟨a, h₂⟩)).1 := by
    rintro c₁ _ rfl t a h₁ h₂; rfl
  have hKcast : ∀ {c₁ c₂ : ZerothHomotopy E} (h : c₁ = c₂) (t : I) {a : A}
      (h₁ : a ∈ Ac c₁) (h₂ : a ∈ Ac c₂),
      (Kc c₁ (t, ⟨a, h₁⟩)).1 = (Kc c₂ (t, ⟨a, h₂⟩)).1 := by
    rintro c₁ _ rfl t a h₁ h₂; rfl
  have hGcont : Continuous Gfun := by
    refine continuous_of_open_pieces (U := fun c : ZerothHomotopy E ↦ (univ : Set I) ×ˢ Ac c)
      (fun c ↦ isOpen_univ.prod (hAc_open c)) (fun z ↦ ⟨cOf z.2, trivial, ha_mem z.2⟩)
      fun c ↦ ?_
    have heq : (fun z : (univ : Set I) ×ˢ Ac c ↦ Gfun z.1) =
        fun z ↦ (Gc c (z.1.1, ⟨z.1.2, z.2.2⟩)).1 :=
      funext fun z ↦ hGcast (hc_eq z.2.2) z.1.1 _ _
    rw [heq]
    fun_prop
  have hKcont : Continuous Kfun := by
    refine continuous_of_open_pieces (U := fun c : ZerothHomotopy E ↦ (univ : Set I) ×ˢ Ac c)
      (fun c ↦ isOpen_univ.prod (hAc_open c)) (fun z ↦ ⟨cOf z.2, trivial, ha_mem z.2⟩)
      fun c ↦ ?_
    have heq : (fun z : (univ : Set I) ×ˢ Ac c ↦ Kfun z.1) =
        fun z ↦ (Kc c (z.1.1, ⟨z.1.2, z.2.2⟩)).1 :=
      funext fun z ↦ hKcast (hc_eq z.2.2) z.1.1 _ _
    rw [heq]
    fun_prop
  refine ⟨⟨Gfun, hGcont⟩, funext fun z ↦ hGc (cOf z.2) (z.1, ⟨z.2, ha_mem z.2⟩), ?_⟩
  refine ContinuousMap.fiberHomotopic_iff_exists_homotopy.2 ⟨{
    toFun := Kfun
    continuous_toFun := hKcont
    map_zero_left := fun a ↦ congrArg Subtype.val ((Kc (cOf a)).apply_zero ⟨a, ha_mem a⟩)
    map_one_left := fun a ↦ congrArg Subtype.val ((Kc (cOf a)).apply_one ⟨a, ha_mem a⟩) },
    fun a t ↦ hKc (cOf a) ⟨a, ha_mem a⟩ t⟩

/-- On a locally path-connected total space, a map is an h-fibration if and only if it maps
each path component onto a path component of the base and its restriction to each path component
onto its image is an h-fibration. -/
theorem isHFibration_iff_pathComponent [LocallyPathConnectedSpace E] {p : E → B} :
    IsHFibration.{w} p ↔
      (∀ e₀, ∃ b₀, p '' pathComponent e₀ = pathComponent b₀) ∧
        ∀ e₀, IsHFibration.{w}
          (Set.MapsTo.restrict p (pathComponent e₀) (p '' pathComponent e₀)
            fun _ h ↦ ⟨_, h, rfl⟩) :=
  ⟨fun hp ↦ ⟨fun e₀ ↦ ⟨p e₀, (hp.down.{0, w}).image_pathComponent_eq e₀⟩,
      hp.restrict_image_pathComponent⟩,
    fun ⟨himg, hrest⟩ ↦ isHFibration_of_pathComponent himg hrest⟩

end FiberInvariance

/-! ### Whitney sums and disjoint unions -/

section WhitneySum

section

variable {J : Type*} {E : J → Type*} {B : Type*}

/-- The Whitney sum of an indexed family of maps `p j : E j → B` over a common base `B`,
realized as the subspace of `B × ∀ j, E j` where all coordinates project to the base point. -/
def WhitneySum (p : ∀ j, E j → B) : Type _ :=
  { x : B × (∀ j, E j) // ∀ j, p j (x.2 j) = x.1 }

/-- Definitional unfolding of `Topology.WhitneySum`. -/
theorem whitneySum_def (p : ∀ j, E j → B) :
    WhitneySum p = { x : B × (∀ j, E j) // ∀ j, p j (x.2 j) = x.1 } :=
  rfl

namespace WhitneySum

/-- Construct an element of `WhitneySum p` from a base point and compatible fiber
coordinates. -/
def mk {p : ∀ j, E j → B} (b : B) (e : ∀ j, E j) (h : ∀ j, p j (e j) = b) : WhitneySum p :=
  ⟨(b, e), h⟩

/-- The canonical projection from a Whitney sum `WhitneySum p` to the base `B`. -/
def proj (p : ∀ j, E j → B) (x : WhitneySum p) : B :=
  x.1.1

/-- The `j`-th coordinate projection from a Whitney sum `WhitneySum p` to `E j`. -/
def component (p : ∀ j, E j → B) (j : J) (x : WhitneySum p) : E j :=
  x.1.2 j

/-- Base projection of `WhitneySum.mk`. -/
@[simp]
theorem proj_mk (p : ∀ j, E j → B) (b : B) (e : ∀ j, E j) (h : ∀ j, p j (e j) = b) :
    proj p (mk b e h) = b :=
  rfl

/-- Coordinate projection of `WhitneySum.mk`. -/
@[simp]
theorem component_mk (p : ∀ j, E j → B) (b : B) (e : ∀ j, E j) (h : ∀ j, p j (e j) = b)
    (j : J) : component p j (mk b e h) = e j :=
  rfl

/-- Each coordinate of an element in `WhitneySum p` projects to its base point. -/
theorem component_eq (p : ∀ j, E j → B) (j : J) (x : WhitneySum p) :
    p j (component p j x) = proj p x :=
  x.2 j

/-- Two elements of `WhitneySum p` are equal when their base projections and all coordinates
agree. -/
@[ext]
theorem ext {p : ∀ j, E j → B} {x y : WhitneySum p} (hb : proj p x = proj p y)
    (he : ∀ j, component p j x = component p j y) : x = y :=
  Subtype.ext (Prod.ext hb (funext he))

/-- Rebuilding an element of `WhitneySum p` from its base projection and coordinates yields the
original element. -/
@[simp]
theorem mk_proj_component {p : ∀ j, E j → B} (x : WhitneySum p) :
    mk (proj p x) (fun j ↦ component p j x) (fun j ↦ component_eq p j x) = x :=
  ext rfl fun _ ↦ rfl

end WhitneySum

end

namespace WhitneySum

variable {J : Type*} {E : J → Type*} {B : Type*}
  [∀ j, TopologicalSpace (E j)] [TopologicalSpace B]

/-- Subspace topology on `WhitneySum p` inherited from `B × ∀ j, E j`. -/
instance instTopologicalSpace (p : ∀ j, E j → B) : TopologicalSpace (WhitneySum p) :=
  inferInstanceAs <| TopologicalSpace { x : B × (∀ j, E j) // ∀ j, p j (x.2 j) = x.1 }

/-- Continuity of the canonical projection `WhitneySum.proj p : WhitneySum p → B`. -/
@[continuity, fun_prop]
theorem continuous_proj (p : ∀ j, E j → B) : Continuous (proj p) :=
  continuous_fst.comp continuous_subtype_val

/-- Continuity of the `j`-th coordinate projection `WhitneySum.component p j`. -/
@[continuity, fun_prop]
theorem continuous_component (p : ∀ j, E j → B) (j : J) : Continuous (component p j) :=
  (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)

/-- Continuity of maps into `WhitneySum p` constructed via `WhitneySum.mk`. -/
@[continuity, fun_prop]
theorem continuous_mk {X : Type*} [TopologicalSpace X] {p : ∀ j, E j → B}
    {b : X → B} {e : X → ∀ j, E j} (h : ∀ x j, p j (e x j) = b x)
    (hb : Continuous b) (he : Continuous e) :
    Continuous fun x ↦ mk (b x) (e x) (h x) :=
  (hb.prodMk he).subtype_mk _

/-- The fiber of `WhitneySum.proj p` over `b : B` is canonically homeomorphic to the product
`∀ j, p j ⁻¹' {b}` of the individual fibers over `b`. -/
def fiberHomeomorph (p : ∀ j, E j → B) (b : B) :
    proj p ⁻¹' {b} ≃ₜ ∀ j, p j ⁻¹' {b} where
  toFun x j := ⟨component p j x.1, (component_eq p j x.1).trans x.2⟩
  invFun y := ⟨mk b (fun j ↦ (y j).1) (fun j ↦ (y j).2), rfl⟩
  left_inv x := Subtype.ext (ext x.2.symm fun _ ↦ rfl)
  right_inv _ := funext fun _ ↦ Subtype.ext rfl
  continuous_toFun :=
    continuous_pi fun j ↦ ((continuous_component p j).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_const.prodMk (continuous_pi fun j ↦
      continuous_subtype_val.comp (continuous_apply j))).subtype_mk _).subtype_mk _

@[simp]
theorem fiberHomeomorph_apply_coe (p : ∀ j, E j → B) (b : B) (x : proj p ⁻¹' {b}) (j : J) :
    (fiberHomeomorph p b x j : E j) = component p j x.1 :=
  rfl

@[simp]
theorem fiberHomeomorph_symm_apply_coe (p : ∀ j, E j → B) (b : B) (y : ∀ j, p j ⁻¹' {b}) :
    ((fiberHomeomorph p b).symm y : WhitneySum p) = mk b (fun j ↦ (y j).1) (fun j ↦ (y j).2) :=
  rfl

/-- When the index type `J` is nonempty and every `p j` is continuous, `WhitneySum p` is
canonically homeomorphic to the fiber product
`{ e : ∀ j, E j // ∀ j₁ j₂, p j₁ (e j₁) = p j₂ (e j₂) }`. -/
noncomputable def homeomorphNonempty [Nonempty J] (p : ∀ j, E j → B)
    (hp : ∀ j, Continuous (p j)) :
    WhitneySum p ≃ₜ { e : ∀ j, E j // ∀ j₁ j₂ : J, p j₁ (e j₁) = p j₂ (e j₂) } where
  toFun x :=
    ⟨fun j ↦ component p j x, fun j₁ j₂ ↦ (component_eq p j₁ x).trans (component_eq p j₂ x).symm⟩
  invFun e :=
    let j₀ := Classical.arbitrary J
    mk (p j₀ (e.1 j₀)) e.1 fun j ↦ e.2 j j₀
  left_inv x := ext (component_eq p (Classical.arbitrary J) x) fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (continuous_pi fun j ↦ continuous_component p j).subtype_mk _
  continuous_invFun :=
    let j₀ := Classical.arbitrary J
    (((hp j₀).comp ((continuous_apply j₀).comp continuous_subtype_val)).prodMk
      continuous_subtype_val).subtype_mk _

@[simp]
theorem homeomorphNonempty_apply_coe [Nonempty J] (p : ∀ j, E j → B)
    (hp : ∀ j, Continuous (p j)) (x : WhitneySum p) (j : J) :
    ((homeomorphNonempty p hp x : ∀ k, E k) j) = component p j x :=
  rfl

@[simp]
theorem homeomorphNonempty_symm_component [Nonempty J] (p : ∀ j, E j → B)
    (hp : ∀ j, Continuous (p j))
    (e : { e : ∀ j, E j // ∀ j₁ j₂ : J, p j₁ (e j₁) = p j₂ (e j₂) }) (j : J) :
    component p j ((homeomorphNonempty p hp).symm e) = e.1 j :=
  rfl

/-- Base projection of the inverse of `WhitneySum.homeomorphNonempty`. -/
theorem homeomorphNonempty_symm_proj [Nonempty J] (p : ∀ j, E j → B)
    (hp : ∀ j, Continuous (p j))
    (e : { e : ∀ j, E j // ∀ j₁ j₂ : J, p j₁ (e j₁) = p j₂ (e j₂) }) (j : J) :
    proj p ((homeomorphNonempty p hp).symm e) = p j (e.1 j) :=
  e.2 _ j

/-- When the index type `J` is empty, `WhitneySum p` is canonically homeomorphic to `B`. -/
def homeomorphEmpty [IsEmpty J] (p : ∀ j, E j → B) : WhitneySum p ≃ₜ B where
  toFun := proj p
  invFun b := mk b isEmptyElim isEmptyElim
  left_inv _ := ext rfl isEmptyElim
  right_inv _ := rfl
  continuous_toFun := continuous_proj p
  continuous_invFun := (continuous_id.prodMk (continuous_pi isEmptyElim)).subtype_mk _

@[simp]
theorem homeomorphEmpty_apply [IsEmpty J] (p : ∀ j, E j → B) (x : WhitneySum p) :
    homeomorphEmpty p x = proj p x :=
  rfl

@[simp]
theorem homeomorphEmpty_symm_proj [IsEmpty J] (p : ∀ j, E j → B) (b : B) :
    proj p ((homeomorphEmpty p).symm b) = b :=
  rfl

/-- The projection of the Whitney sum of a family of h-fibrations is an h-fibration. -/
theorem isHFibration_proj {p : ∀ j, E j → B} (hp : ∀ j, IsHFibration.{w} (p j)) :
    IsHFibration.{w} (proj p) := by
  refine isHFibration_iff.2 ⟨continuous_proj p, fun A _ f H hH ↦ ?_⟩
  choose G K hG hK using fun j ↦ (hp j).hasWeakCoveringHomotopyProperty A
    ⟨fun a ↦ component p j (f a), by fun_prop⟩ H
    fun a ↦ (hH a).trans (component_eq p j (f a)).symm
  let Gsum : C(I × A, WhitneySum p) :=
    ⟨fun z ↦ mk (H z) (fun j ↦ G j z) fun j ↦ congrFun (hG j) z,
      continuous_mk _ H.continuous (continuous_pi fun j ↦ (G j).continuous)⟩
  let Ksum : ContinuousMap.Homotopy ⟨fun a ↦ Gsum (0, a), by fun_prop⟩ f :=
    { toFun := fun z ↦ mk (proj p (f z.2)) (fun j ↦ K j z)
        fun j ↦ (hK j z.2 z.1).2.trans (component_eq p j (f z.2))
      continuous_toFun := continuous_mk _
        ((continuous_proj p).comp (f.continuous.comp continuous_snd))
        (continuous_pi fun j ↦ (K j).continuous)
      map_zero_left := fun a ↦ ext (hH a).symm fun j ↦ (K j).apply_zero a
      map_one_left := fun a ↦ ext rfl fun j ↦ (K j).apply_one a }
  exact ⟨Gsum, Ksum, rfl, fun a _ ↦ ⟨(hH a).symm, rfl⟩⟩

end WhitneySum

end WhitneySum

section Sigma

private theorem sigma_cast_mk {κ : Type*} {Z : κ → Type*} {j₁ j₂ : κ} (eq : j₁ = j₂)
    (x : Z j₁) : (⟨j₂, cast (congrArg Z eq) x⟩ : Σ k, Z k) = ⟨j₁, x⟩ := by
  cases eq
  rfl

/-- The coproduct map `Sigma.map id p : (Σ j, E j) → (Σ j, B j)` of an indexed family of
h-fibrations is an h-fibration. -/
theorem IsHFibration.sigmaMap {J : Type*} {E : J → Type*} {B : J → Type*}
    [∀ j, TopologicalSpace (E j)] [∀ j, TopologicalSpace (B j)]
    {p : ∀ j, E j → B j} (hp : ∀ j, IsHFibration.{w} (p j)) :
    IsHFibration.{w} (Sigma.map id p : (Σ j, E j) → (Σ j, B j)) := by
  refine isHFibration_iff.2
    ⟨Continuous.sigma_map fun j ↦ (hp j).continuous, fun A _ f H hH ↦ ?_⟩
  have hHfst : ∀ t a, (H (t, a)).1 = (f a).1 := by
    intro t a
    obtain ⟨k, g, hg⟩ := ContinuousMap.exists_lift_sigma ⟨fun s ↦ H (s, a), by fun_prop⟩
    have ht := congrArg Sigma.fst (ContinuousMap.congr_fun hg t)
    have h0 := congrArg Sigma.fst (ContinuousMap.congr_fun hg 0)
    have h0' : (H (0, a)).1 = (f a).1 := congrArg Sigma.fst (hH a)
    exact ht.trans (h0.symm.trans h0')
  let S (j : J) : Set A := {a : A | (f a).1 = j}
  have hS_open (j : J) : IsOpen (S j) :=
    (isOpen_sigma_fst_preimage {j}).preimage f.continuous
  let fj (j : J) : C(S j, E j) := ⟨fun a ↦ cast (congrArg E a.2) (f a.1).2, by
    rw [IsEmbedding.sigmaMk.continuous_iff]
    have heq : (Sigma.mk j ∘ fun a : S j ↦ cast (congrArg E a.2) (f a.1).2) =
        f ∘ Subtype.val := funext fun a ↦ sigma_cast_mk a.2 (f a.1).2
    rw [heq]
    exact f.continuous.comp continuous_subtype_val⟩
  let Hj (j : J) : C(I × S j, B j) :=
    ⟨fun z ↦ cast (congrArg B ((hHfst z.1 z.2.1).trans z.2.2)) (H (z.1, z.2.1)).2, by
      rw [IsEmbedding.sigmaMk.continuous_iff]
      have heq : (Sigma.mk j ∘ fun z : I × S j ↦
          cast (congrArg B ((hHfst z.1 z.2.1).trans z.2.2)) (H (z.1, z.2.1)).2) =
          fun z ↦ H (z.1, z.2.1) :=
        funext fun z ↦ sigma_cast_mk ((hHfst z.1 z.2.1).trans z.2.2) (H (z.1, z.2.1)).2
      rw [heq]
      fun_prop⟩
  have hHj₀ (j : J) (a : S j) : Hj j (0, a) = p j (fj j a) := by
    apply sigma_mk_injective
    calc
      (⟨j, Hj j (0, a)⟩ : Σ k, B k) = H (0, a.1) :=
        sigma_cast_mk ((hHfst 0 a.1).trans a.2) (H (0, a.1)).2
      _ = Sigma.map id p (f a.1) := hH a.1
      _ = Sigma.map id p (⟨j, fj j a⟩ : Σ k, E k) :=
        congrArg (Sigma.map id p) (sigma_cast_mk a.2 (f a.1).2).symm
      _ = ⟨j, p j (fj j a)⟩ := rfl
  choose Gj Kj hGj hKj using fun j ↦
    (hp j).hasWeakCoveringHomotopyProperty (S j) (fj j) (Hj j) (hHj₀ j)
  let Gfun (z : I × A) : Σ j, E j := ⟨(f z.2).1, Gj (f z.2).1 (z.1, ⟨z.2, rfl⟩)⟩
  let Kfun (z : I × A) : Σ j, E j := ⟨(f z.2).1, Kj (f z.2).1 (z.1, ⟨z.2, rfl⟩)⟩
  have hGcast : ∀ {j₁ j₂ : J} (h : j₁ = j₂) (t : I) {a : A} (h₁ : a ∈ S j₁) (h₂ : a ∈ S j₂),
      (⟨j₁, Gj j₁ (t, ⟨a, h₁⟩)⟩ : Σ k, E k) = ⟨j₂, Gj j₂ (t, ⟨a, h₂⟩)⟩ := by
    rintro j₁ _ rfl t a h₁ h₂; rfl
  have hKcast : ∀ {j₁ j₂ : J} (h : j₁ = j₂) (t : I) {a : A} (h₁ : a ∈ S j₁) (h₂ : a ∈ S j₂),
      (⟨j₁, Kj j₁ (t, ⟨a, h₁⟩)⟩ : Σ k, E k) = ⟨j₂, Kj j₂ (t, ⟨a, h₂⟩)⟩ := by
    rintro j₁ _ rfl t a h₁ h₂; rfl
  have hGcont : Continuous Gfun := by
    refine continuous_of_open_pieces (U := fun j : J ↦ (univ : Set I) ×ˢ S j)
      (fun j ↦ isOpen_univ.prod (hS_open j)) (fun z ↦ ⟨(f z.2).1, trivial, rfl⟩) fun j ↦ ?_
    have heq : (fun z : (univ : Set I) ×ˢ S j ↦ Gfun z.1) =
        fun z ↦ Sigma.mk j (Gj j (z.1.1, ⟨z.1.2, z.2.2⟩)) :=
      funext fun z ↦ hGcast z.2.2 z.1.1 _ _
    rw [heq]
    exact continuous_sigmaMk.comp ((Gj j).continuous.comp
      (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)))
  have hKcont : Continuous Kfun := by
    refine continuous_of_open_pieces (U := fun j : J ↦ (univ : Set I) ×ˢ S j)
      (fun j ↦ isOpen_univ.prod (hS_open j)) (fun z ↦ ⟨(f z.2).1, trivial, rfl⟩) fun j ↦ ?_
    have heq : (fun z : (univ : Set I) ×ˢ S j ↦ Kfun z.1) =
        fun z ↦ Sigma.mk j (Kj j (z.1.1, ⟨z.1.2, z.2.2⟩)) :=
      funext fun z ↦ hKcast z.2.2 z.1.1 _ _
    rw [heq]
    exact continuous_sigmaMk.comp ((Kj j).continuous.comp
      (continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)))
  refine ⟨⟨Gfun, hGcont⟩, {
    toFun := Kfun
    continuous_toFun := hKcont
    map_zero_left := fun a ↦ Sigma.ext rfl (heq_of_eq ((Kj (f a).1).apply_zero ⟨a, rfl⟩))
    map_one_left := fun a ↦ by
      have h1 := (Kj (f a).1).apply_one ⟨a, rfl⟩
      dsimp [Kfun]
      rw [h1]
      exact sigma_cast_mk rfl (f a).2 }, funext fun z ↦ ?_, fun a t ↦ ?_⟩
  · dsimp [Gfun, Sigma.map]
    have hGz : p (f z.2).1 (Gj (f z.2).1 (z.1, ⟨z.2, rfl⟩)) =
        Hj (f z.2).1 (z.1, ⟨z.2, rfl⟩) := congrFun (hGj (f z.2).1) (z.1, ⟨z.2, rfl⟩)
    rw [hGz]
    exact sigma_cast_mk (hHfst z.1 z.2) (H z).2
  · dsimp [Kfun, Gfun, Sigma.map]
    have hKpt := hKj (f a).1 ⟨a, rfl⟩ t
    exact ⟨Sigma.ext rfl (heq_of_eq hKpt.1), Sigma.ext rfl (heq_of_eq hKpt.2)⟩

private theorem isHFibration_sigmaSnd (J : Type*) (B : Type*) [TopologicalSpace B] :
    IsHFibration.{w} (fun x : Σ _ : J, B ↦ x.2) := by
  refine IsHurewiczFibration.isHFibration (isHurewiczFibration_iff.2
    ⟨continuous_sigma_iff.2 fun _ ↦ continuous_id, fun A _ f H hH ↦ ?_⟩)
  let S (j : J) : Set A := {a : A | (f a).1 = j}
  have hS_open (j : J) : IsOpen (S j) :=
    (isOpen_sigma_fst_preimage {j}).preimage f.continuous
  let Gfun (z : I × A) : Σ _ : J, B := ⟨(f z.2).1, H z⟩
  have hGcont : Continuous Gfun := by
    refine continuous_of_open_pieces (U := fun j : J ↦ (univ : Set I) ×ˢ S j)
      (fun j ↦ isOpen_univ.prod (hS_open j)) (fun z ↦ ⟨(f z.2).1, trivial, rfl⟩) fun j ↦ ?_
    have heq : (fun z : (univ : Set I) ×ˢ S j ↦ Gfun z.1) =
        fun z ↦ Sigma.mk j (H z.1) :=
      funext fun z ↦ Sigma.ext z.2.2 HEq.rfl
    rw [heq]
    exact continuous_sigmaMk.comp (H.continuous.comp continuous_subtype_val)
  exact ⟨⟨Gfun, hGcont⟩, rfl, fun a ↦ Sigma.ext rfl (heq_of_eq (hH a))⟩

/-- The fold map `(Σ j, E j) → B` induced by an indexed family of h-fibrations into a common
base `B` is an h-fibration. -/
theorem IsHFibration.sigma {J : Type*} {E : J → Type*} {B : Type*}
    [∀ j, TopologicalSpace (E j)] [TopologicalSpace B]
    {p : ∀ j, E j → B} (hp : ∀ j, IsHFibration.{w} (p j)) :
    IsHFibration.{w} (fun x : Σ j, E j ↦ p x.1 x.2) :=
  (isHFibration_sigmaSnd J B).comp (IsHFibration.sigmaMap hp)

/-- The summand inclusion `Sigma.mk j : E j → Σ k, E k` into a disjoint union is an
h-fibration. -/
theorem isHFibration_sigmaMk {J : Type*} {E : J → Type*} [∀ k, TopologicalSpace (E k)]
    (j : J) : IsHFibration.{w} (Sigma.mk j : E j → Σ k, E k) := by
  refine IsHurewiczFibration.isHFibration (isHurewiczFibration_iff.2
    ⟨continuous_sigmaMk, fun A _ f H hH ↦ ?_⟩)
  have hfst : ∀ z : I × A, (H z).1 = j := by
    intro ⟨t, a⟩
    obtain ⟨k, g, hg⟩ := ContinuousMap.exists_lift_sigma ⟨fun s ↦ H (s, a), by fun_prop⟩
    have ht := congrArg Sigma.fst (ContinuousMap.congr_fun hg t)
    have h0 := congrArg Sigma.fst (ContinuousMap.congr_fun hg 0)
    have h0' : (H (0, a)).1 = j := congrArg Sigma.fst (hH a)
    exact ht.trans (h0.symm.trans h0')
  have hcont : Continuous fun z : I × A ↦ cast (congrArg E (hfst z)) (H z).2 := by
    rw [IsEmbedding.sigmaMk.continuous_iff]
    have heq : (Sigma.mk j ∘ fun z : I × A ↦ cast (congrArg E (hfst z)) (H z).2) = H :=
      funext fun z ↦ sigma_cast_mk (hfst z) (H z).2
    rw [heq]
    exact H.continuous
  refine ⟨⟨fun z ↦ cast (congrArg E (hfst z)) (H z).2, hcont⟩, ?_, fun a ↦ ?_⟩
  · exact funext fun z ↦ sigma_cast_mk (hfst z) (H z).2
  · exact sigma_mk_injective ((sigma_cast_mk (hfst (0, a)) (H (0, a)).2).trans (hH a))

end Sigma

end Topology
