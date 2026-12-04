module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.PartitionOfUnity
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
public import TauCeti.Topology.VectorBundle.Associated.Basic
public import PaperLib.Topology.FiberBundle.GroupCocycle.Mobius
public import PaperLib.Topology.VectorBundle.SectionModule

import TauCeti.Topology.Homotopy.HurewiczFibration.LocallyTrivial
import PaperLib.Topology.FiberBundle.AssociatedLinear

/-!
# Homotopy Invariance of Pullback Bundles and Feldbau's Theorem

Pulling back a Hurewicz fibration `p : E → B` along homotopic maps `f₀, f₁ : C(X, B)` produces a
canonical fiber homotopy equivalence over `X` between the topological fiber products
`FibrationPullback p f₀` and `FibrationPullback p f₁`, requiring neither manifold smoothness,
separation axioms, nor structure-group hypotheses. For any topological fiber bundle `E → B` with
model fiber `F`, `TotalSpace F ((⇑f) *ᵖ E)` is canonically homeomorphic over `X` to
`FibrationPullback (FiberBundle.projContinuousMap F E) f`; combining this with Dold's Hurewicz
fibration theorem yields fiber homotopy invariance of numerable and normal-paracompact pullback
bundles, Feldbau's trivialization theorem over contractible bases, global triviality criteria, and
sharp geometric witnesses over `ℝ` and `AddCircle (1 : ℝ)`.

## Main declarations

* `FibrationPullback`, `FibrationPullback.proj`, `FibrationPullback.lift`,
  `FibrationPullback.congrMap`, `FibrationPullback.idHomeomorph`,
  `FibrationPullback.constHomeomorph`: topological pullback `{z : X × E // f z.1 = p z.2}`
  and canonical base-change homeomorphisms.
* `FibrationPullback.sliceFiberHomotopyEquiv`,
  `FibrationPullback.fiberHomotopyEquivOfHomotopy`,
  `ContinuousMap.Homotopic.nonempty_fibrationPullback_fiberHomotopyEquiv`: interval-contraction
  homotopy lifts and canonical fiber homotopy equivalence `f₀^* E ≃_X f₁^* E`.
* `FiberBundle.projContinuousMap`, `FiberBundle.fiberHomeomorphPreimage`,
  `Bundle.Pullback.fiberHomeomorphPreimage`, `Bundle.Pullback.homeomorphFibrationPullback`,
  `FiberBundle.pullbackFiberHomotopyEquivOfPartitionOfUnity`,
  `FiberBundle.pullbackFiberHomotopyEquivOfPartitionOfUnityAt`,
  `FiberBundle.pullbackFiberHomotopyEquivOfHomotopy`,
  `FiberBundle.pullbackFiberHomotopyEquivAt`, `FiberBundle.pullbackTotalSpaceHomotopyEquiv`:
  homeomorphism between bundle and Hurewicz pullbacks and bundle pullback homotopy invariance.
* `FibrationPullback.feldbauFiberHomotopyEquiv`,
  `FiberBundle.feldbauFiberHomotopyEquivOfPartitionOfUnity`,
  `FiberBundle.feldbauFiberHomotopyEquiv`, `FiberBundle.realFiberHomotopyEquiv`: Feldbau's
  contractible-base fiber homotopy trivialization.
* `FiberBundle.isHomeomorphicTrivialFiberBundle_iff_exists_global_trivialization`: global
  trivialization characterization of `IsHomeomorphicTrivialFiberBundle F proj`.
* `FiberBundle.instConnectedSpaceMobiusCircleBundle`, `FiberBundle.MobiusLineBundle`,
  `FiberBundle.not_isHomeomorphicTrivialFiberBundle_mobiusCircleBundle`,
  `FiberBundle.mobiusLineZeroSection`,
  `FiberBundle.not_exists_nowhere_vanishing_contSection_mobiusLineBundle`: connectedness and
  non-triviality of `TauCeti.MobiusCircleBundle` and its associated real line bundle over
  `AddCircle (1 : ℝ)`.
-/

public section

open scoped Bundle
open Bundle (TotalSpace Trivialization)
open ContinuousMap Function MulOpposite Set Topology unitInterval

universe w uX uE uB uF

/-! ### Pullbacks of Hurewicz fibrations and homotopy invariance -/

/-- Topological pullback (fiber product) `{z : X × E // f z.1 = p z.2}` of `p : C(E, B)` along a
continuous base map `f : C(X, B)`, equipped with the subspace topology inherited from `X × E`. -/
abbrev FibrationPullback {E : Type uE} {B : Type uB} {X : Type uX}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
    (p : C(E, B)) (f : C(X, B)) : Type (max uX uE) :=
  {z : X × E // f z.1 = p z.2}

namespace FibrationPullback

open TauCeti (IsHurewiczFibration FiberHomotopyEquiv)

section Basic

variable {E : Type uE} {B : Type uB} {X : Type uX}
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X] {p : C(E, B)} {f : C(X, B)}

/-- First-coordinate base projection `FibrationPullback p f → X` sending `((x, e), _)` to `x`. -/
def proj : C(FibrationPullback p f, X) := ⟨fun z ↦ z.1.1, by fun_prop⟩

/-- Definitional unfolding of `FibrationPullback.proj`. -/
theorem proj_def : proj (p := p) (f := f) = ⟨fun z ↦ z.1.1, by fun_prop⟩ := (rfl)

/-- Evaluation formula for `FibrationPullback.proj`. -/
@[simp, grind =] theorem proj_apply (z : FibrationPullback p f) : proj z = z.1.1 := (rfl)

/-- Second-coordinate total-space lift `FibrationPullback p f → E` sending `((x, e), _)` to `e`. -/
def lift : C(FibrationPullback p f, E) := ⟨fun z ↦ z.1.2, by fun_prop⟩

/-- Definitional unfolding of `FibrationPullback.lift`. -/
theorem lift_def : lift (p := p) (f := f) = ⟨fun z ↦ z.1.2, by fun_prop⟩ := (rfl)

/-- Evaluation formula for `FibrationPullback.lift`. -/
@[simp, grind =] theorem lift_apply (z : FibrationPullback p f) : lift z = z.1.2 := (rfl)

/-- Commutation of the pullback square `f ∘ proj = p ∘ lift`. -/
theorem comp_proj : f.comp (proj (p := p) (f := f)) = p.comp (lift (p := p) (f := f)) :=
  ContinuousMap.ext fun z ↦ z.2

/-- Pulling back a Hurewicz fibration along `f : C(X, B)` produces a Hurewicz fibration over `X`. -/
theorem isHurewiczFibration_proj (hp : IsHurewiczFibration.{w} p) :
    IsHurewiczFibration.{w} (proj (p := p) (f := f)) :=
  hp.pullback f

/-- Canonical homeomorphism over `X` identifying pullbacks along pointwise equal maps. -/
def congrMap {g₀ g₁ : C(X, B)} (hg : ∀ x, g₀ x = g₁ x) :
    FibrationPullback p g₀ ≃ₜ FibrationPullback p g₁ where
  toFun z := ⟨z.1, (hg z.1.1).symm.trans z.2⟩
  invFun z := ⟨z.1, (hg z.1.1).trans z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Underlying pair formula for `congrMap`. -/
@[simp, grind =] theorem congrMap_coe {g₀ g₁ : C(X, B)} (hg : ∀ x, g₀ x = g₁ x)
    (z : FibrationPullback p g₀) : (congrMap (p := p) hg z : X × E) = z.1 := (rfl)

/-- Underlying pair formula for `(congrMap hg).symm`. -/
@[simp, grind =] theorem congrMap_symm_coe {g₀ g₁ : C(X, B)} (hg : ∀ x, g₀ x = g₁ x)
    (z : FibrationPullback p g₁) : ((congrMap (p := p) hg).symm z : X × E) = z.1 := (rfl)

/-- `congrMap` commutes with the base projections `proj`. -/
@[simp] theorem proj_comp_congrMap {g₀ g₁ : C(X, B)} (hg : ∀ x, g₀ x = g₁ x) :
    (proj (p := p) (f := g₁)).comp (congrMap (p := p) hg : C(_, _)) =
      proj (p := p) (f := g₀) := (rfl)

/-- Canonical homeomorphism `E ≃ₜ FibrationPullback p (.id B)` over `B`. -/
def idHomeomorph (p : C(E, B)) : E ≃ₜ FibrationPullback p (.id B) where
  toFun e := ⟨(p e, e), rfl⟩
  invFun z := z.1.2
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext z.2.symm rfl)
  continuous_toFun := (p.continuous.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_subtype_val.snd

/-- Underlying pair formula for `idHomeomorph`. -/
@[simp, grind =] theorem idHomeomorph_coe (p : C(E, B)) (e : E) :
    (idHomeomorph p e : B × E) = (p e, e) := (rfl)

/-- Evaluation formula for `(idHomeomorph p).symm`. -/
@[simp, grind =] theorem idHomeomorph_symm_apply (p : C(E, B)) (z : FibrationPullback p (.id B)) :
    (idHomeomorph p).symm z = z.1.2 := (rfl)

/-- `idHomeomorph` intertwines `p` with the pullback projection `proj`. -/
@[simp] theorem proj_comp_idHomeomorph (p : C(E, B)) :
    (proj (p := p) (f := .id B)).comp (idHomeomorph p : C(E, FibrationPullback p (.id B))) = p :=
  (rfl)

variable (X) in
/-- Canonical homeomorphism `FibrationPullback p (.const X b₀) ≃ₜ X × (p ⁻¹' {b₀})` over `X`. -/
def constHomeomorph (p : C(E, B)) (b₀ : B) :
    FibrationPullback p (.const X b₀) ≃ₜ X × (p ⁻¹' {b₀}) where
  toFun z := (z.1.1, ⟨z.1.2, z.2.symm⟩)
  invFun y := ⟨(y.1, y.2.1), y.2.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
  continuous_invFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- First-coordinate formula for `constHomeomorph`. -/
@[simp, grind =] theorem constHomeomorph_fst (p : C(E, B)) (b₀ : B)
    (z : FibrationPullback p (.const X b₀)) : (constHomeomorph X p b₀ z).1 = z.1.1 := (rfl)

/-- Underlying fiber-point formula for the second coordinate of `constHomeomorph`. -/
@[simp, grind =] theorem constHomeomorph_snd_coe (p : C(E, B)) (b₀ : B)
    (z : FibrationPullback p (.const X b₀)) : ((constHomeomorph X p b₀ z).2 : E) = z.1.2 := (rfl)

/-- Underlying pair formula for `(constHomeomorph X p b₀).symm`. -/
@[simp, grind =] theorem constHomeomorph_symm_coe (p : C(E, B)) (b₀ : B) (y : X × (p ⁻¹' {b₀})) :
    ((constHomeomorph X p b₀).symm y : X × E) = (y.1, y.2.1) := (rfl)

/-- `constHomeomorph` commutes with projection to `X`. -/
@[simp] theorem fst_comp_constHomeomorph (p : C(E, B)) (b₀ : B) :
    (ContinuousMap.fst : C(X × (p ⁻¹' {b₀}), X)).comp
        (constHomeomorph X p b₀ : C(FibrationPullback p (.const X b₀), X × (p ⁻¹' {b₀}))) =
      proj (p := p) (f := .const X b₀) := (rfl)

end Basic

section HomotopyInvariance

variable {E : Type uE} {B : Type uB} {X : Type uX}
  [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X] {p : C(E, B)} {f₀ f₁ : C(X, B)}

/-- Time-`a` slice map `x ↦ H (a, x)` of a homotopy `H : ContinuousMap.Homotopy f₀ f₁`. -/
def sliceMap (H : Homotopy f₀ f₁) (a : I) : C(X, B) := ⟨fun x ↦ H (a, x), by fun_prop⟩

/-- Definitional unfolding of `sliceMap`. -/
theorem sliceMap_def (H : Homotopy f₀ f₁) (a : I) :
    sliceMap H a = ⟨fun x ↦ H (a, x), by fun_prop⟩ := (rfl)

/-- Evaluation formula for `sliceMap`. -/
@[simp, grind =] theorem sliceMap_apply (H : Homotopy f₀ f₁) (a : I) (x : X) :
    sliceMap H a x = H (a, x) := (rfl)

/-- Slice inclusion `FibrationPullback p (sliceMap H a) → FibrationPullback p H.toContinuousMap`
sending `(x, e)` to `((a, x), e)`. -/
def sliceIncl (H : Homotopy f₀ f₁) (a : I) :
    C(FibrationPullback p (sliceMap H a), FibrationPullback p H.toContinuousMap) :=
  ⟨fun z ↦ ⟨((a, z.1.1), z.1.2), (sliceMap_apply H a z.1.1).symm.trans z.2⟩, by fun_prop⟩

/-- Definitional unfolding of `sliceIncl`. -/
theorem sliceIncl_def (H : Homotopy f₀ f₁) (a : I) :
    sliceIncl (p := p) H a =
      ⟨fun z ↦ ⟨((a, z.1.1), z.1.2), (sliceMap_apply H a z.1.1).symm.trans z.2⟩,
        by fun_prop⟩ := (rfl)

/-- Underlying pair formula for `sliceIncl`. -/
@[simp, grind =] theorem sliceIncl_coe (H : Homotopy f₀ f₁) (a : I)
    (z : FibrationPullback p (sliceMap H a)) :
    (sliceIncl H a z : (I × X) × E) = ((a, z.1.1), z.1.2) := (rfl)

/-- Parameter-space projection `FibrationPullback p H.toContinuousMap → X`, `((t, x), e) ↦ x`. -/
def timeProj (p : C(E, B)) (H : Homotopy f₀ f₁) :
    C(FibrationPullback p H.toContinuousMap, X) := ⟨fun w ↦ w.1.1.2, by fun_prop⟩

/-- Definitional unfolding of `timeProj`. -/
theorem timeProj_def (p : C(E, B)) (H : Homotopy f₀ f₁) :
    timeProj p H = ⟨fun w ↦ w.1.1.2, by fun_prop⟩ := (rfl)

/-- Evaluation formula for `timeProj`. -/
@[simp, grind =] theorem timeProj_apply (p : C(E, B)) (H : Homotopy f₀ f₁)
    (w : FibrationPullback p H.toContinuousMap) : timeProj p H w = w.1.1.2 := (rfl)

/-- `sliceIncl H a` covers the identity on `X` from `proj` to `timeProj p H`. -/
@[simp] theorem timeProj_comp_sliceIncl (H : Homotopy f₀ f₁) (a : I) :
    (timeProj p H).comp (sliceIncl (p := p) H a) = proj (p := p) (f := sliceMap H a) := (rfl)

private theorem exists_sliceDeformationLift (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (a : I) :
    ∃ G : C(I × FibrationPullback p H.toContinuousMap, FibrationPullback p H.toContinuousMap),
      (∀ z, proj (G z) = (Set.Icc.convexComb (proj z.2).1 a z.1, (proj z.2).2)) ∧
      ∀ w, G (0, w) = w := by
  obtain ⟨G, hG, hG₀⟩ :=
    (isHurewiczFibration_proj (f := H.toContinuousMap) hp).hasHomotopyLiftingProperty
      (FibrationPullback p H.toContinuousMap) (.id _)
      ⟨fun z ↦ (Set.Icc.convexComb (proj z.2).1 a z.1, (proj z.2).2), by fun_prop⟩
      (fun w ↦ by simp)
  exact ⟨G, congrFun hG, hG₀⟩

private noncomputable def sliceDeformationLift (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (a : I) :
    C(I × FibrationPullback p H.toContinuousMap, FibrationPullback p H.toContinuousMap) :=
  (exists_sliceDeformationLift hp H a).choose

private theorem proj_sliceDeformationLift (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (a : I) (z : I × FibrationPullback p H.toContinuousMap) :
    proj (sliceDeformationLift hp H a z) =
      (Set.Icc.convexComb (proj z.2).1 a z.1, (proj z.2).2) :=
  (exists_sliceDeformationLift hp H a).choose_spec.1 z

private theorem sliceDeformationLift_zero (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (a : I) (w : FibrationPullback p H.toContinuousMap) :
    sliceDeformationLift hp H a (0, w) = w :=
  (exists_sliceDeformationLift hp H a).choose_spec.2 w

private theorem fst_proj_sliceDeformationLift_one (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (a : I) (w : FibrationPullback p H.toContinuousMap) :
    (sliceDeformationLift hp H a (1, w)).1.1.1 = a := by
  simpa only [proj_apply, Set.Icc.convexComb_one] using
    congrArg Prod.fst (proj_sliceDeformationLift hp H a (1, w))

private theorem snd_proj_sliceDeformationLift (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (a : I) (s : I) (w : FibrationPullback p H.toContinuousMap) :
    (sliceDeformationLift hp H a (s, w)).1.1.2 = w.1.1.2 := by
  simpa only [proj_apply] using congrArg Prod.snd (proj_sliceDeformationLift hp H a (s, w))

/-- Fiber-homotopy inverse to `sliceIncl H a` over `X`, obtained by evaluating at `s = 1` a lift of
the linear deformation `(s, ((t, x), e)) ↦ (Set.Icc.convexComb t a s, x)` along the Hurewicz
fibration `FibrationPullback p H.toContinuousMap → I × X`. -/
noncomputable def toSlice (hp : IsHurewiczFibration.{max uX uE} p) (H : Homotopy f₀ f₁) (a : I) :
    C(FibrationPullback p H.toContinuousMap, FibrationPullback p (sliceMap H a)) :=
  let hprop (w : FibrationPullback p H.toContinuousMap) :
      sliceMap H a w.1.1.2 = p (sliceDeformationLift hp H a (1, w)).1.2 := by
    have hw := (sliceDeformationLift hp H a (1, w)).2
    have hpair : (sliceDeformationLift hp H a (1, w)).1.1 = (a, w.1.1.2) :=
      Prod.ext (fst_proj_sliceDeformationLift_one hp H a w)
        (snd_proj_sliceDeformationLift hp H a 1 w)
    rw [sliceMap_apply, ← hw, ← hpair]; rfl
  ⟨fun w ↦ ⟨(w.1.1.2, (sliceDeformationLift hp H a (1, w)).1.2), hprop w⟩,
    (continuous_subtype_val.fst.snd.prodMk
      (continuous_subtype_val.comp
        ((sliceDeformationLift hp H a).continuous.comp
          (continuous_const.prodMk continuous_id))).snd).subtype_mk hprop⟩

/-- First-coordinate formula for `toSlice`. -/
@[simp, grind =] theorem fst_toSlice (hp : IsHurewiczFibration.{max uX uE} p) (H : Homotopy f₀ f₁)
    (a : I) (w : FibrationPullback p H.toContinuousMap) :
    (toSlice hp H a w : X × E).1 = w.1.1.2 := (rfl)

/-- Base projection of `toSlice hp H a w`. -/
theorem proj_toSlice (hp : IsHurewiczFibration.{max uX uE} p) (H : Homotopy f₀ f₁) (a : I)
    (w : FibrationPullback p H.toContinuousMap) : proj (toSlice hp H a w) = w.1.1.2 := (rfl)

/-- `toSlice hp H a` covers the identity on `X` from `timeProj p H` to `proj`. -/
@[simp] theorem proj_comp_toSlice (hp : IsHurewiczFibration.{max uX uE} p) (H : Homotopy f₀ f₁)
    (a : I) : (proj (p := p) (f := sliceMap H a)).comp (toSlice hp H a) = timeProj p H := (rfl)

/-- Specification of `toSlice hp H a` as the endpoint at `s = 1` of a lifted interval contraction
over `I × X` fixing the `X`-coordinate throughout `s ∈ I`. -/
theorem exists_toSlice_eq_lift (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (a : I) :
    ∃ G : C(I × FibrationPullback p H.toContinuousMap, FibrationPullback p H.toContinuousMap),
      (∀ w, G (0, w) = w) ∧
      (∀ s w, proj (G (s, w)) = (Set.Icc.convexComb (proj w).1 a s, (proj w).2)) ∧
      ∀ w, (toSlice hp H a w : X × E) = (w.1.1.2, (G (1, w)).1.2) :=
  ⟨sliceDeformationLift hp H a, sliceDeformationLift_zero hp H a,
    fun s w ↦ proj_sliceDeformationLift hp H a (s, w), fun _ ↦ rfl⟩

private theorem sliceIncl_toSlice (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (a : I) (w : FibrationPullback p H.toContinuousMap) :
    sliceIncl H a (toSlice hp H a w) = sliceDeformationLift hp H a (1, w) :=
  Subtype.ext <| Prod.ext
    (Prod.ext (fst_proj_sliceDeformationLift_one hp H a w).symm
      (snd_proj_sliceDeformationLift hp H a 1 w).symm) rfl

/-- For every time `a : I`, `sliceIncl H a` and `toSlice hp H a` form a fiber homotopy equivalence
over `X` between `FibrationPullback p (sliceMap H a)` and `FibrationPullback p H.toContinuousMap`.
-/
noncomputable def sliceFiberHomotopyEquiv (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (a : I) :
    FiberHomotopyEquiv (proj (p := p) (f := sliceMap H a)) (timeProj p H) where
  toFun := sliceIncl H a
  invFun := toSlice hp H a
  comp_toFun := rfl
  comp_invFun := rfl
  left_inv := by
    have hprop (z : I × FibrationPullback p (sliceMap H a)) :
        sliceMap H a z.2.1.1 = p (sliceDeformationLift hp H a (z.1, sliceIncl H a z.2)).1.2 := by
      have hw := (sliceDeformationLift hp H a (z.1, sliceIncl H a z.2)).2
      have h1 : (sliceDeformationLift hp H a (z.1, sliceIncl H a z.2)).1.1 = (a, z.2.1.1) := by
        simpa only [proj_apply, sliceIncl_coe, Set.Icc.convexComb_eq] using
          proj_sliceDeformationLift hp H a (z.1, sliceIncl H a z.2)
      rw [sliceMap_apply, ← hw, ← h1]; rfl
    exact HomotopicWith.symm ⟨{
      toFun := fun z ↦
        ⟨(z.2.1.1, (sliceDeformationLift hp H a (z.1, sliceIncl H a z.2)).1.2), hprop z⟩
      continuous_toFun := (continuous_snd.subtype_val.fst.prodMk
        (continuous_subtype_val.comp ((sliceDeformationLift hp H a).continuous.comp
          (continuous_fst.prodMk ((sliceIncl H a).continuous.comp continuous_snd)))).snd).subtype_mk
            hprop
      map_zero_left := fun z ↦ Subtype.ext (Prod.ext rfl <|
        congrArg (fun w : FibrationPullback p H.toContinuousMap ↦ w.1.2)
          (sliceDeformationLift_zero hp H a (sliceIncl H a z)))
      map_one_left := fun _ ↦ rfl
      prop' := fun _ ↦ rfl }⟩
  right_inv := HomotopicWith.symm ⟨{
    toContinuousMap := sliceDeformationLift hp H a
    map_zero_left := sliceDeformationLift_zero hp H a
    map_one_left := fun w ↦ (sliceIncl_toSlice hp H a w).symm
    prop' := fun s ↦ ContinuousMap.ext fun w ↦ snd_proj_sliceDeformationLift hp H a s w }⟩

/-- The forward map of `sliceFiberHomotopyEquiv hp H a` is `sliceIncl H a`. -/
@[simp] theorem sliceFiberHomotopyEquiv_toFun (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (a : I) : (sliceFiberHomotopyEquiv hp H a).toFun = sliceIncl H a := (rfl)

/-- The inverse map of `sliceFiberHomotopyEquiv hp H a` is `toSlice hp H a`. -/
@[simp] theorem sliceFiberHomotopyEquiv_invFun (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (a : I) : (sliceFiberHomotopyEquiv hp H a).invFun = toSlice hp H a := (rfl)

/-- **Homotopy invariance of Hurewicz pullbacks**: given `hp : IsHurewiczFibration.{max uX uE} p`
and a homotopy `H : ContinuousMap.Homotopy f₀ f₁`, composing the slice `0` equivalence into
`FibrationPullback p H.toContinuousMap` with the inverse of the slice `1` equivalence constructs a
canonical fiber homotopy equivalence over `X` from `FibrationPullback p f₀` to
`FibrationPullback p f₁`. -/
noncomputable def fiberHomotopyEquivOfHomotopy (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) : FiberHomotopyEquiv (proj (p := p) (f := f₀)) (proj (p := p) (f := f₁)) :=
  let h₀ : ∀ x, f₀ x = sliceMap H 0 x := fun x ↦ by rw [sliceMap_apply, H.apply_zero]
  let h₁ : ∀ x, sliceMap H 1 x = f₁ x := fun x ↦ by rw [sliceMap_apply, H.apply_one]
  ((FiberHomotopyEquiv.ofHomeomorph (congrMap (p := p) h₀) (proj_comp_congrMap h₀)).trans
    (sliceFiberHomotopyEquiv hp H 0)).trans
    ((sliceFiberHomotopyEquiv hp H 1).symm.trans
      (FiberHomotopyEquiv.ofHomeomorph (congrMap (p := p) h₁) (proj_comp_congrMap h₁)))

/-- Definitional unfolding of `fiberHomotopyEquivOfHomotopy`. -/
theorem fiberHomotopyEquivOfHomotopy_def (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) :
    fiberHomotopyEquivOfHomotopy hp H =
      let h₀ : ∀ x, f₀ x = sliceMap H 0 x := fun x ↦ by rw [sliceMap_apply, H.apply_zero]
      let h₁ : ∀ x, sliceMap H 1 x = f₁ x := fun x ↦ by rw [sliceMap_apply, H.apply_one]
      ((FiberHomotopyEquiv.ofHomeomorph (congrMap (p := p) h₀) (proj_comp_congrMap h₀)).trans
        (sliceFiberHomotopyEquiv hp H 0)).trans
        ((sliceFiberHomotopyEquiv hp H 1).symm.trans
          (FiberHomotopyEquiv.ofHomeomorph (congrMap (p := p) h₁) (proj_comp_congrMap h₁))) := (rfl)

/-- The forward map of `fiberHomotopyEquivOfHomotopy` preserves the `X`-coordinate. -/
@[simp, grind =] theorem fst_fiberHomotopyEquivOfHomotopy_toFun
    (hp : IsHurewiczFibration.{max uX uE} p) (H : Homotopy f₀ f₁) (z : FibrationPullback p f₀) :
    ((fiberHomotopyEquivOfHomotopy hp H).toFun z : X × E).1 = z.1.1 :=
  DFunLike.congr_fun (fiberHomotopyEquivOfHomotopy hp H).comp_toFun z

/-- The inverse map of `fiberHomotopyEquivOfHomotopy` preserves the `X`-coordinate. -/
@[simp, grind =] theorem fst_fiberHomotopyEquivOfHomotopy_invFun
    (hp : IsHurewiczFibration.{max uX uE} p) (H : Homotopy f₀ f₁) (z : FibrationPullback p f₁) :
    ((fiberHomotopyEquivOfHomotopy hp H).invFun z : X × E).1 = z.1.1 :=
  DFunLike.congr_fun (fiberHomotopyEquivOfHomotopy hp H).comp_invFun z

/-- The forward map of `fiberHomotopyEquivOfHomotopy` commutes with `proj`. -/
theorem proj_fiberHomotopyEquivOfHomotopy_toFun (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (z : FibrationPullback p f₀) :
    proj ((fiberHomotopyEquivOfHomotopy hp H).toFun z) = proj z :=
  DFunLike.congr_fun (fiberHomotopyEquivOfHomotopy hp H).comp_toFun z

/-- The inverse map of `fiberHomotopyEquivOfHomotopy` commutes with `proj`. -/
theorem proj_fiberHomotopyEquivOfHomotopy_invFun (hp : IsHurewiczFibration.{max uX uE} p)
    (H : Homotopy f₀ f₁) (z : FibrationPullback p f₁) :
    proj ((fiberHomotopyEquivOfHomotopy hp H).invFun z) = proj z :=
  DFunLike.congr_fun (fiberHomotopyEquivOfHomotopy hp H).comp_invFun z

end HomotopyInvariance

end FibrationPullback

/-- If `f₀, f₁ : C(X, B)` are homotopic and `p : C(E, B)` is a Hurewicz fibration for test spaces in
`Type (max uX uE)`, then `FibrationPullback p f₀` and `FibrationPullback p f₁` are fiber homotopy
equivalent over `X`. -/
theorem ContinuousMap.Homotopic.nonempty_fibrationPullback_fiberHomotopyEquiv
    {E : Type uE} {B : Type uB} {X : Type uX}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X]
    {p : C(E, B)} (hp : TauCeti.IsHurewiczFibration.{max uX uE} p)
    {f₀ f₁ : C(X, B)} (h : f₀.Homotopic f₁) :
    Nonempty (TauCeti.FiberHomotopyEquiv
      (FibrationPullback.proj (p := p) (f := f₀))
      (FibrationPullback.proj (p := p) (f := f₁))) :=
  h.map (FibrationPullback.fiberHomotopyEquivOfHomotopy hp)

/-! ### Pullback bundles and bundle homotopy invariance -/

section PullbackBundles

namespace FiberBundle

variable {B : Type uB} {F : Type uF} {E : B → Type uE}
  [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

variable (F E) in
/-- Bundled continuous projection `C(TotalSpace F E, B)` of a topological fiber bundle `E → B`. -/
def projContinuousMap : C(TotalSpace F E, B) := ⟨π F E, FiberBundle.continuous_proj F E⟩

variable (F E) in
/-- Definitional unfolding of `FiberBundle.projContinuousMap`. -/
theorem projContinuousMap_def :
    projContinuousMap F E = ⟨π F E, FiberBundle.continuous_proj F E⟩ := (rfl)

/-- Evaluation formula for `FiberBundle.projContinuousMap`. -/
@[simp, grind =] theorem projContinuousMap_apply (z : TotalSpace F E) :
    projContinuousMap F E z = z.proj := (rfl)

variable (F E) in
/-- Canonical homeomorphism between the bundle fiber `E b` over `b : B` and the preimage subtype
`{z : TotalSpace F E // projContinuousMap F E z = b}`. -/
def fiberHomeomorphPreimage (b : B) : E b ≃ₜ {z : TotalSpace F E // projContinuousMap F E z = b}
    where
  toFun v := ⟨⟨b, v⟩, projContinuousMap_apply ⟨b, v⟩⟩
  invFun z := cast (congrArg E ((projContinuousMap_apply z.1).symm.trans z.2)) z.1.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨b', v⟩, h⟩ ↦ by
    cases (projContinuousMap_apply ⟨b', v⟩).symm.trans h; rfl
  continuous_toFun := (FiberBundle.continuous_totalSpaceMk F E b).subtype_mk _
  continuous_invFun := by
    rw [(FiberBundle.totalSpaceMk_isInducing F E b).continuous_iff]
    refine continuous_subtype_val.congr ?_
    rintro ⟨⟨b', v⟩, h⟩
    cases (projContinuousMap_apply ⟨b', v⟩).symm.trans h; rfl

/-- Underlying total-space point of `FiberBundle.fiberHomeomorphPreimage`. -/
@[simp, grind =] theorem fiberHomeomorphPreimage_coe (b : B) (v : E b) :
    (fiberHomeomorphPreimage F E b v : TotalSpace F E) = ⟨b, v⟩ := (rfl)

/-- Inverse evaluation formula for `FiberBundle.fiberHomeomorphPreimage`. -/
@[simp, grind =] theorem fiberHomeomorphPreimage_symm_mk (b : B) (v : E b) :
    (fiberHomeomorphPreimage F E b).symm ⟨⟨b, v⟩, projContinuousMap_apply ⟨b, v⟩⟩ = v := (rfl)

end FiberBundle

private theorem pullback_continuous_proj {B : Type uB} {X : Type uX} {F : Type uF}
    {E : B → Type uE} [TopologicalSpace X] [TopologicalSpace (TotalSpace F E)] (f : X → B) :
    Continuous (π F (f *ᵖ E)) :=
  Pullback.continuous_proj F E f

private theorem pullback_continuous_lift {B : Type uB} {X : Type uX} {F : Type uF}
    {E : B → Type uE} [TopologicalSpace X] [TopologicalSpace (TotalSpace F E)] (f : X → B) :
    Continuous (@Bundle.Pullback.lift B F E X f) :=
  Pullback.continuous_lift F E f

namespace Bundle.Pullback

variable {B : Type uB} {X : Type uX} {F : Type uF} {E : B → Type uE}
  [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

variable (F E) in
/-- Canonical homeomorphism over `X` between `TotalSpace F ((⇑f) *ᵖ E)` and the topological fiber
product `FibrationPullback (FiberBundle.projContinuousMap F E) f`. -/
def homeomorphFibrationPullback (f : C(X, B)) : TotalSpace F ((⇑f) *ᵖ E) ≃ₜ
      FibrationPullback (FiberBundle.projContinuousMap F E) f where
  toFun z :=
    ⟨(z.proj, Pullback.lift f z), (FiberBundle.projContinuousMap_apply (Pullback.lift f z)).symm⟩
  invFun w :=
    ⟨w.1.1, cast (congrArg E (w.2.trans (FiberBundle.projContinuousMap_apply w.1.2)).symm) w.1.2.2⟩
  left_inv := fun ⟨_, _⟩ ↦ rfl
  right_inv := fun ⟨⟨x, ⟨b, v⟩⟩, h⟩ ↦ by
    have hb : b = f x := (FiberBundle.projContinuousMap_apply ⟨b, v⟩).symm.trans h.symm
    subst hb; rfl
  continuous_toFun :=
    ((pullback_continuous_proj (F := F) (E := E) f).prodMk
      (pullback_continuous_lift (F := F) (E := E) f)).subtype_mk _
  continuous_invFun := by
    rw [Bundle.Pullback.continuous_iff]
    refine ⟨continuous_subtype_val.fst, continuous_subtype_val.snd.congr ?_⟩
    rintro ⟨⟨x, ⟨b, v⟩⟩, h⟩
    have hb : b = f x := (FiberBundle.projContinuousMap_apply ⟨b, v⟩).symm.trans h.symm
    subst hb; rfl

/-- Underlying pair formula for `Bundle.Pullback.homeomorphFibrationPullback`. -/
@[simp, grind =] theorem homeomorphFibrationPullback_coe (f : C(X, B))
    (z : TotalSpace F ((⇑f) *ᵖ E)) :
    (homeomorphFibrationPullback F E f z : X × TotalSpace F E) = (z.proj, Pullback.lift f z) :=
  (rfl)

/-- Base projection of `(homeomorphFibrationPullback F E f).symm w`. -/
@[simp, grind =] theorem proj_homeomorphFibrationPullback_symm (f : C(X, B))
    (w : FibrationPullback (FiberBundle.projContinuousMap F E) f) :
    ((homeomorphFibrationPullback F E f).symm w).proj = w.1.1 := (rfl)

/-- Lift evaluation of `(homeomorphFibrationPullback F E f).symm w`. -/
@[simp] theorem lift_homeomorphFibrationPullback_symm (f : C(X, B))
    (w : FibrationPullback (FiberBundle.projContinuousMap F E) f) :
    Pullback.lift (⇑f) ((homeomorphFibrationPullback F E f).symm w) = w.1.2 := by
  rcases w with ⟨⟨x, ⟨b, v⟩⟩, h⟩
  have hb : b = f x := (FiberBundle.projContinuousMap_apply ⟨b, v⟩).symm.trans h.symm
  subst hb; rfl

variable (F E) in
/-- Canonical homeomorphism between the pullback bundle fiber `((⇑f) *ᵖ E) x` over `x : X` and the
preimage subtype `{z : TotalSpace F ((⇑f) *ᵖ E) // z.proj = x}`, requiring no nonemptiness
assumption on `E`. -/
def fiberHomeomorphPreimage (f : C(X, B)) (x : X) :
    ((⇑f) *ᵖ E) x ≃ₜ {z : TotalSpace F ((⇑f) *ᵖ E) // z.proj = x} where
  toFun v := ⟨⟨x, v⟩, rfl⟩
  invFun z := cast (congrArg ((⇑f) *ᵖ E) z.2) z.1.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨x', v⟩, h⟩ ↦ by cases h; rfl
  continuous_toFun := by
    have hcont : Continuous (fun v : ((⇑f) *ᵖ E) x ↦ (⟨x, v⟩ : TotalSpace F ((⇑f) *ᵖ E))) :=
      (Bundle.Pullback.continuous_iff (F := F) (E := E) (f := ⇑f)
        (g := fun v : ((⇑f) *ᵖ E) x ↦ (⟨x, v⟩ : TotalSpace F ((⇑f) *ᵖ E)))).mpr
        ⟨continuous_const, FiberBundle.continuous_totalSpaceMk F E (f x)⟩
    exact hcont.subtype_mk fun _ ↦ rfl
  continuous_invFun := by
    have hcont : Continuous (fun v : ((⇑f) *ᵖ E) x ↦ (⟨x, v⟩ : TotalSpace F ((⇑f) *ᵖ E))) :=
      (Bundle.Pullback.continuous_iff (F := F) (E := E) (f := ⇑f)
        (g := fun v : ((⇑f) *ᵖ E) x ↦ (⟨x, v⟩ : TotalSpace F ((⇑f) *ᵖ E)))).mpr
        ⟨continuous_const, FiberBundle.continuous_totalSpaceMk F E (f x)⟩
    have hind : Topology.IsInducing
        (fun v : ((⇑f) *ᵖ E) x ↦ (⟨x, v⟩ : TotalSpace F ((⇑f) *ᵖ E))) :=
      Topology.IsInducing.of_comp hcont
        (pullback_continuous_lift (F := F) (E := E) f)
        (FiberBundle.totalSpaceMk_isInducing F E (f x))
    rw [hind.continuous_iff]
    refine continuous_subtype_val.congr ?_
    rintro ⟨⟨x', v⟩, h⟩
    cases h; rfl

/-- Underlying total-space point of `Bundle.Pullback.fiberHomeomorphPreimage`. -/
@[simp, grind =] theorem fiberHomeomorphPreimage_coe (f : C(X, B)) (x : X) (v : ((⇑f) *ᵖ E) x) :
    ((fiberHomeomorphPreimage F E f x v : {z : TotalSpace F ((⇑f) *ᵖ E) // z.proj = x}) :
      TotalSpace F ((⇑f) *ᵖ E)) = ⟨x, v⟩ := (rfl)

/-- Inverse evaluation formula for `Bundle.Pullback.fiberHomeomorphPreimage`. -/
@[simp, grind =] theorem fiberHomeomorphPreimage_symm_mk (f : C(X, B)) (x : X) (v : ((⇑f) *ᵖ E) x) :
    (fiberHomeomorphPreimage F E f x).symm
      (⟨⟨x, v⟩, rfl⟩ : {z : TotalSpace F ((⇑f) *ᵖ E) // z.proj = x}) = v := (rfl)

end Bundle.Pullback

/-- `homeomorphFibrationPullback` intertwines the pullback-bundle and fibration-pullback
projections. -/
@[simp] theorem Bundle.Pullback.fibrationPullbackProj_comp_homeomorphFibrationPullback
    {B : Type uB} {X : Type uX} {F : Type uF} {E : B → Type uE}
    [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace F]
    [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    (f : C(X, B)) :
    (FibrationPullback.proj (p := FiberBundle.projContinuousMap F E) (f := f)).comp
        (Bundle.Pullback.homeomorphFibrationPullback F E f : C(_, _)) =
      ⟨π F ((⇑f) *ᵖ E), Pullback.continuous_proj F E f⟩ := (rfl)

namespace FiberBundle

variable {B : Type uB} {X : Type uX} {F : Type uF} {E : B → Type uE}
  [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace F]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- **Bundle pullback homotopy invariance over a numerable trivializing cover**: if `E → B` admits
trivializations `e : ι → Trivialization F (π F E)` subordinate in open support to a partition of
unity `ρ : PartitionOfUnity ι B`, any homotopy `H : ContinuousMap.Homotopy f₀ f₁` induces a fiber
homotopy equivalence over `X` between `TotalSpace F ((⇑f₀) *ᵖ E)` and `TotalSpace F ((⇑f₁) *ᵖ E)`.
-/
noncomputable def pullbackFiberHomotopyEquivOfPartitionOfUnity {ι : Type*}
    (e : ι → Trivialization F (π F E)) (ρ : PartitionOfUnity ι B)
    (hρ : ∀ i, support (ρ i) ⊆ (e i).baseSet) {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁) :
    TauCeti.FiberHomotopyEquiv
      ⟨π F ((⇑f₀) *ᵖ E), Pullback.continuous_proj F E f₀⟩
      ⟨π F ((⇑f₁) *ᵖ E), Pullback.continuous_proj F E f₁⟩ :=
  let hp : TauCeti.IsHurewiczFibration.{max uX (max uB uE)} (projContinuousMap F E) :=
    TauCeti.isHurewiczFibration_of_partitionOfUnity_trivialization e ρ hρ
  ((TauCeti.FiberHomotopyEquiv.ofHomeomorph (Bundle.Pullback.homeomorphFibrationPullback F E f₀)
      (Bundle.Pullback.fibrationPullbackProj_comp_homeomorphFibrationPullback f₀)).trans
    (FibrationPullback.fiberHomotopyEquivOfHomotopy hp H)).trans
    (TauCeti.FiberHomotopyEquiv.ofHomeomorph (Bundle.Pullback.homeomorphFibrationPullback F E f₁)
      (Bundle.Pullback.fibrationPullbackProj_comp_homeomorphFibrationPullback f₁)).symm

/-- The forward map of `pullbackFiberHomotopyEquivOfPartitionOfUnity` preserves the base point. -/
@[simp, grind =] theorem proj_pullbackFiberHomotopyEquivOfPartitionOfUnity_toFun {ι : Type*}
    (e : ι → Trivialization F (π F E)) (ρ : PartitionOfUnity ι B)
    (hρ : ∀ i, support (ρ i) ⊆ (e i).baseSet) {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁)
    (z : TotalSpace F ((⇑f₀) *ᵖ E)) :
    ((pullbackFiberHomotopyEquivOfPartitionOfUnity e ρ hρ H).toFun z).proj = z.proj :=
  DFunLike.congr_fun (pullbackFiberHomotopyEquivOfPartitionOfUnity e ρ hρ H).comp_toFun z

/-- The inverse map of `pullbackFiberHomotopyEquivOfPartitionOfUnity` preserves the base point. -/
@[simp, grind =] theorem proj_pullbackFiberHomotopyEquivOfPartitionOfUnity_invFun {ι : Type*}
    (e : ι → Trivialization F (π F E)) (ρ : PartitionOfUnity ι B)
    (hρ : ∀ i, support (ρ i) ⊆ (e i).baseSet) {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁)
    (z : TotalSpace F ((⇑f₁) *ᵖ E)) :
    ((pullbackFiberHomotopyEquivOfPartitionOfUnity e ρ hρ H).invFun z).proj = z.proj :=
  DFunLike.congr_fun (pullbackFiberHomotopyEquivOfPartitionOfUnity e ρ hρ H).comp_invFun z

/-- Restriction of `pullbackFiberHomotopyEquivOfPartitionOfUnity` to the fibers over any `x : X`,
requiring no nonemptiness assumption on `E`. -/
noncomputable def pullbackFiberHomotopyEquivOfPartitionOfUnityAt {ι : Type*}
    (e : ι → Trivialization F (π F E)) (ρ : PartitionOfUnity ι B)
    (hρ : ∀ i, support (ρ i) ⊆ (e i).baseSet) {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁) (x : X) :
    HomotopyEquiv (((⇑f₀) *ᵖ E) x) (((⇑f₁) *ᵖ E) x) :=
  ((Bundle.Pullback.fiberHomeomorphPreimage F E f₀ x).toHomotopyEquiv.trans
    ((pullbackFiberHomotopyEquivOfPartitionOfUnity e ρ hρ H).fiber x)).trans
    (Bundle.Pullback.fiberHomeomorphPreimage F E f₁ x).symm.toHomotopyEquiv

/-- Definitional unfolding of `pullbackFiberHomotopyEquivOfPartitionOfUnityAt`. -/
theorem pullbackFiberHomotopyEquivOfPartitionOfUnityAt_def {ι : Type*}
    (e : ι → Trivialization F (π F E)) (ρ : PartitionOfUnity ι B)
    (hρ : ∀ i, support (ρ i) ⊆ (e i).baseSet) {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁) (x : X) :
    pullbackFiberHomotopyEquivOfPartitionOfUnityAt e ρ hρ H x =
      ((Bundle.Pullback.fiberHomeomorphPreimage F E f₀ x).toHomotopyEquiv.trans
        ((pullbackFiberHomotopyEquivOfPartitionOfUnity e ρ hρ H).fiber x)).trans
        (Bundle.Pullback.fiberHomeomorphPreimage F E f₁ x).symm.toHomotopyEquiv := (rfl)

/-- **Bundle pullback homotopy invariance over a normal paracompact base**: over any normal
paracompact space `B`, any homotopy `H : ContinuousMap.Homotopy f₀ f₁` induces a canonical fiber
homotopy equivalence over `X` between `TotalSpace F ((⇑f₀) *ᵖ E)` and `TotalSpace F ((⇑f₁) *ᵖ E)`.
-/
noncomputable def pullbackFiberHomotopyEquivOfHomotopy [NormalSpace B] [ParacompactSpace B]
    {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁) :
    TauCeti.FiberHomotopyEquiv
      ⟨π F ((⇑f₀) *ᵖ E), Pullback.continuous_proj F E f₀⟩
      ⟨π F ((⇑f₁) *ᵖ E), Pullback.continuous_proj F E f₁⟩ :=
  let hp : TauCeti.IsHurewiczFibration.{max uX (max uB uE)} (projContinuousMap F E) :=
    FiberBundle.isHurewiczFibration_proj F E
  ((TauCeti.FiberHomotopyEquiv.ofHomeomorph (Bundle.Pullback.homeomorphFibrationPullback F E f₀)
      (Bundle.Pullback.fibrationPullbackProj_comp_homeomorphFibrationPullback f₀)).trans
    (FibrationPullback.fiberHomotopyEquivOfHomotopy hp H)).trans
    (TauCeti.FiberHomotopyEquiv.ofHomeomorph (Bundle.Pullback.homeomorphFibrationPullback F E f₁)
      (Bundle.Pullback.fibrationPullbackProj_comp_homeomorphFibrationPullback f₁)).symm

/-- The forward map of `pullbackFiberHomotopyEquivOfHomotopy` preserves the base point. -/
@[simp, grind =] theorem proj_pullbackFiberHomotopyEquivOfHomotopy_toFun
    [NormalSpace B] [ParacompactSpace B] {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁)
    (z : TotalSpace F ((⇑f₀) *ᵖ E)) :
    ((pullbackFiberHomotopyEquivOfHomotopy (F := F) (E := E) H).toFun z).proj = z.proj :=
  DFunLike.congr_fun (pullbackFiberHomotopyEquivOfHomotopy (F := F) (E := E) H).comp_toFun z

/-- The inverse map of `pullbackFiberHomotopyEquivOfHomotopy` preserves the base point. -/
@[simp, grind =] theorem proj_pullbackFiberHomotopyEquivOfHomotopy_invFun
    [NormalSpace B] [ParacompactSpace B] {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁)
    (z : TotalSpace F ((⇑f₁) *ᵖ E)) :
    ((pullbackFiberHomotopyEquivOfHomotopy (F := F) (E := E) H).invFun z).proj = z.proj :=
  DFunLike.congr_fun (pullbackFiberHomotopyEquivOfHomotopy (F := F) (E := E) H).comp_invFun z

/-- Restriction of `pullbackFiberHomotopyEquivOfHomotopy` to the fibers over any `x : X`,
requiring no nonemptiness assumption on `E`. -/
noncomputable def pullbackFiberHomotopyEquivAt [NormalSpace B] [ParacompactSpace B]
    {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁) (x : X) :
    HomotopyEquiv (((⇑f₀) *ᵖ E) x) (((⇑f₁) *ᵖ E) x) :=
  ((Bundle.Pullback.fiberHomeomorphPreimage F E f₀ x).toHomotopyEquiv.trans
    ((pullbackFiberHomotopyEquivOfHomotopy (F := F) (E := E) H).fiber x)).trans
    (Bundle.Pullback.fiberHomeomorphPreimage F E f₁ x).symm.toHomotopyEquiv

/-- Definitional unfolding of `pullbackFiberHomotopyEquivAt`. -/
theorem pullbackFiberHomotopyEquivAt_def [NormalSpace B] [ParacompactSpace B]
    {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁) (x : X) :
    pullbackFiberHomotopyEquivAt (F := F) (E := E) H x =
      ((Bundle.Pullback.fiberHomeomorphPreimage F E f₀ x).toHomotopyEquiv.trans
        ((pullbackFiberHomotopyEquivOfHomotopy (F := F) (E := E) H).fiber x)).trans
        (Bundle.Pullback.fiberHomeomorphPreimage F E f₁ x).symm.toHomotopyEquiv := (rfl)

/-- Total-space homotopy equivalence induced by `H : ContinuousMap.Homotopy f₀ f₁` over a normal
paracompact base `B`. -/
noncomputable def pullbackTotalSpaceHomotopyEquiv [NormalSpace B] [ParacompactSpace B]
    {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁) :
    HomotopyEquiv (TotalSpace F ((⇑f₀) *ᵖ E)) (TotalSpace F ((⇑f₁) *ᵖ E)) :=
  (pullbackFiberHomotopyEquivOfHomotopy (F := F) (E := E) H).toHomotopyEquiv

/-- Definitional unfolding of `pullbackTotalSpaceHomotopyEquiv`. -/
theorem pullbackTotalSpaceHomotopyEquiv_def [NormalSpace B] [ParacompactSpace B]
    {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁) :
    pullbackTotalSpaceHomotopyEquiv (F := F) (E := E) H =
      (pullbackFiberHomotopyEquivOfHomotopy (F := F) (E := E) H).toHomotopyEquiv := (rfl)

/-- Forward evaluation formula for `pullbackTotalSpaceHomotopyEquiv`. -/
@[simp, grind =] theorem pullbackTotalSpaceHomotopyEquiv_apply
    [NormalSpace B] [ParacompactSpace B] {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁)
    (z : TotalSpace F ((⇑f₀) *ᵖ E)) :
    pullbackTotalSpaceHomotopyEquiv (F := F) (E := E) H z =
      (pullbackFiberHomotopyEquivOfHomotopy (F := F) (E := E) H).toFun z := by
  rw [pullbackTotalSpaceHomotopyEquiv_def, TauCeti.FiberHomotopyEquiv.toHomotopyEquiv_apply]

/-- Inverse evaluation formula for `pullbackTotalSpaceHomotopyEquiv`. -/
@[simp, grind =] theorem pullbackTotalSpaceHomotopyEquiv_symm_apply
    [NormalSpace B] [ParacompactSpace B] {f₀ f₁ : C(X, B)} (H : Homotopy f₀ f₁)
    (z : TotalSpace F ((⇑f₁) *ᵖ E)) :
    (pullbackTotalSpaceHomotopyEquiv (F := F) (E := E) H).symm z =
      (pullbackFiberHomotopyEquivOfHomotopy (F := F) (E := E) H).invFun z := by
  rw [pullbackTotalSpaceHomotopyEquiv_def, TauCeti.FiberHomotopyEquiv.toHomotopyEquiv_symm_apply]

/-- Homotopic maps `f₀, f₁ : C(X, B)` into a normal paracompact base `B` induce fiber homotopy
equivalent pullback bundles over `X`. -/
theorem nonempty_pullback_fiberHomotopyEquiv_of_homotopic [NormalSpace B] [ParacompactSpace B]
    {f₀ f₁ : C(X, B)} (h : f₀.Homotopic f₁) :
    Nonempty (TauCeti.FiberHomotopyEquiv
      ⟨π F ((⇑f₀) *ᵖ E), Pullback.continuous_proj F E f₀⟩
      ⟨π F ((⇑f₁) *ᵖ E), Pullback.continuous_proj F E f₁⟩) :=
  h.map (pullbackFiberHomotopyEquivOfHomotopy (F := F) (E := E))

end FiberBundle

end PullbackBundles

/-! ### Feldbau's fiber-homotopy trivialization over contractible bases -/

section Feldbau

private theorem homotopic_id_const_of_contractible {B : Type uB} [TopologicalSpace B]
    [ContractibleSpace B] (b₀ : B) : (ContinuousMap.id B).Homotopic (ContinuousMap.const B b₀) := by
  obtain ⟨b₁, hb₁⟩ := id_nullhomotopic B
  obtain ⟨γ⟩ := PathConnectedSpace.joined b₁ b₀
  exact hb₁.trans ⟨{
    toFun := fun tx ↦ γ tx.1
    continuous_toFun := γ.continuous.comp continuous_fst
    map_zero_left := fun _ ↦ γ.source
    map_one_left := fun _ ↦ γ.target }⟩

namespace FibrationPullback

open TauCeti (IsHurewiczFibration FiberHomotopyEquiv)

/-- **Feldbau's theorem for Hurewicz fibrations**: over any contractible space `B` and `b₀ : B`,
every Hurewicz fibration `p : C(E, B)` (for test spaces in `Type (max uB uE)`) is fiber homotopy
equivalent over `B` to `Prod.fst : B × (p ⁻¹' {b₀}) → B`. -/
noncomputable def feldbauFiberHomotopyEquiv
    {B : Type uB} {E : Type uE} [TopologicalSpace B] [TopologicalSpace E] [ContractibleSpace B]
    {p : C(E, B)} (hp : IsHurewiczFibration.{max uB uE} p) (b₀ : B) :
    FiberHomotopyEquiv p (ContinuousMap.fst : C(B × (p ⁻¹' {b₀}), B)) :=
  let H := (homotopic_id_const_of_contractible b₀).some
  ((FiberHomotopyEquiv.ofHomeomorph (idHomeomorph p) (proj_comp_idHomeomorph p)).trans
    (fiberHomotopyEquivOfHomotopy hp H)).trans
    (FiberHomotopyEquiv.ofHomeomorph (constHomeomorph B p b₀) (fst_comp_constHomeomorph p b₀))

/-- The forward map of `FibrationPullback.feldbauFiberHomotopyEquiv` preserves the base point. -/
@[simp, grind =] theorem fst_feldbauFiberHomotopyEquiv_toFun
    {B : Type uB} {E : Type uE} [TopologicalSpace B] [TopologicalSpace E] [ContractibleSpace B]
    {p : C(E, B)} (hp : IsHurewiczFibration.{max uB uE} p) (b₀ : B) (e : E) :
    ((feldbauFiberHomotopyEquiv hp b₀).toFun e).1 = p e :=
  DFunLike.congr_fun (feldbauFiberHomotopyEquiv hp b₀).comp_toFun e

/-- The inverse map of `FibrationPullback.feldbauFiberHomotopyEquiv` preserves the base point. -/
@[simp, grind =] theorem proj_feldbauFiberHomotopyEquiv_invFun
    {B : Type uB} {E : Type uE} [TopologicalSpace B] [TopologicalSpace E] [ContractibleSpace B]
    {p : C(E, B)} (hp : IsHurewiczFibration.{max uB uE} p) (b₀ : B)
    (x : B × (p ⁻¹' {b₀})) :
    p ((feldbauFiberHomotopyEquiv hp b₀).invFun x) = x.1 :=
  DFunLike.congr_fun (feldbauFiberHomotopyEquiv hp b₀).comp_invFun x

end FibrationPullback

namespace FiberBundle

variable {B : Type uB} {F : Type uF} {E : B → Type uE}
  [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- **Feldbau's theorem for numerable fiber bundles**: over a contractible base `B` with `b₀ : B`,
if `E → B` admits trivializations `e : ι → Trivialization F (π F E)` subordinate in open support to
`ρ : PartitionOfUnity ι B`, then `π F E` is fiber homotopy equivalent over `B` to `B × F → B`. -/
noncomputable def feldbauFiberHomotopyEquivOfPartitionOfUnity [ContractibleSpace B] (b₀ : B)
    {ι : Type*} (e : ι → Trivialization F (π F E)) (ρ : PartitionOfUnity ι B)
    (hρ : ∀ i, support (ρ i) ⊆ (e i).baseSet) :
    TauCeti.FiberHomotopyEquiv (projContinuousMap F E) (ContinuousMap.fst : C(B × F, B)) :=
  let hp : TauCeti.IsHurewiczFibration.{max uB (max uB uE)} (projContinuousMap F E) :=
    TauCeti.isHurewiczFibration_of_partitionOfUnity_trivialization e ρ hρ
  let hf := (fiberHomeomorphPreimage F E b₀).symm.trans (FiberBundle.homeomorphAt F E b₀)
  (FibrationPullback.feldbauFiberHomotopyEquiv hp b₀).trans
    (TauCeti.FiberHomotopyEquiv.ofHomeomorph ((Homeomorph.refl B).prodCongr hf)
      (ContinuousMap.ext fun _ ↦ rfl))

/-- The forward map of `feldbauFiberHomotopyEquivOfPartitionOfUnity` preserves the base point. -/
@[simp, grind =] theorem fst_feldbauFiberHomotopyEquivOfPartitionOfUnity_toFun
    [ContractibleSpace B] (b₀ : B) {ι : Type*} (e : ι → Trivialization F (π F E))
    (ρ : PartitionOfUnity ι B) (hρ : ∀ i, support (ρ i) ⊆ (e i).baseSet) (z : TotalSpace F E) :
    ((feldbauFiberHomotopyEquivOfPartitionOfUnity b₀ e ρ hρ).toFun z).1 = z.proj :=
  DFunLike.congr_fun (feldbauFiberHomotopyEquivOfPartitionOfUnity b₀ e ρ hρ).comp_toFun z

/-- The inverse map of `feldbauFiberHomotopyEquivOfPartitionOfUnity` preserves the base point. -/
@[simp, grind =] theorem proj_feldbauFiberHomotopyEquivOfPartitionOfUnity_invFun
    [ContractibleSpace B] (b₀ : B) {ι : Type*} (e : ι → Trivialization F (π F E))
    (ρ : PartitionOfUnity ι B) (hρ : ∀ i, support (ρ i) ⊆ (e i).baseSet) (x : B × F) :
    ((feldbauFiberHomotopyEquivOfPartitionOfUnity b₀ e ρ hρ).invFun x).proj = x.1 :=
  DFunLike.congr_fun (feldbauFiberHomotopyEquivOfPartitionOfUnity b₀ e ρ hρ).comp_invFun x

variable (F E) in
/-- **Feldbau's theorem for fiber bundles over contractible normal paracompact bases**: over any
contractible normal paracompact space `B` and `b₀ : B`, every fiber bundle `E → B` with model fiber
`F` is fiber homotopy equivalent over `B` to `Prod.fst : B × F → B`. -/
noncomputable def feldbauFiberHomotopyEquiv [ContractibleSpace B] [NormalSpace B]
    [ParacompactSpace B] (b₀ : B) :
    TauCeti.FiberHomotopyEquiv (projContinuousMap F E) (ContinuousMap.fst : C(B × F, B)) :=
  let hp : TauCeti.IsHurewiczFibration.{max uB (max uB uE)} (projContinuousMap F E) :=
    FiberBundle.isHurewiczFibration_proj F E
  let hf := (fiberHomeomorphPreimage F E b₀).symm.trans (FiberBundle.homeomorphAt F E b₀)
  (FibrationPullback.feldbauFiberHomotopyEquiv hp b₀).trans
    (TauCeti.FiberHomotopyEquiv.ofHomeomorph ((Homeomorph.refl B).prodCongr hf)
      (ContinuousMap.ext fun _ ↦ rfl))

/-- The forward map of `feldbauFiberHomotopyEquiv` preserves the base point. -/
@[simp, grind =] theorem fst_feldbauFiberHomotopyEquiv_toFun
    [ContractibleSpace B] [NormalSpace B] [ParacompactSpace B] (b₀ : B) (z : TotalSpace F E) :
    ((feldbauFiberHomotopyEquiv F E b₀).toFun z).1 = z.proj :=
  DFunLike.congr_fun (feldbauFiberHomotopyEquiv F E b₀).comp_toFun z

/-- The inverse map of `feldbauFiberHomotopyEquiv` preserves the base point. -/
@[simp, grind =] theorem proj_feldbauFiberHomotopyEquiv_invFun
    [ContractibleSpace B] [NormalSpace B] [ParacompactSpace B] (b₀ : B) (x : B × F) :
    ((feldbauFiberHomotopyEquiv F E b₀).invFun x).proj = x.1 :=
  DFunLike.congr_fun (feldbauFiberHomotopyEquiv F E b₀).comp_invFun x

end FiberBundle

end Feldbau

/-! ### Global triviality characterizations and sharpness witnesses -/

section GlobalTriviality

namespace FiberBundle

/-- `IsHomeomorphicTrivialFiberBundle F proj` holds if and only if there exists a bundle
trivialization `e : Bundle.Trivialization F proj` with `e.baseSet = Set.univ`. -/
theorem isHomeomorphicTrivialFiberBundle_iff_exists_global_trivialization
    {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z] {proj : Z → B} :
    IsHomeomorphicTrivialFiberBundle F proj ↔ ∃ e : Trivialization F proj, e.baseSet = univ := by
  refine ⟨fun ⟨h, hh⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · exact ⟨{
      toOpenPartialHomeomorph := h.toOpenPartialHomeomorph
      baseSet := univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := univ_prod_univ.symm
      proj_toFun := fun x _ ↦ hh x }, rfl⟩
  · have hsrc : e.source = univ := by rw [e.source_eq, he, preimage_univ]
    have htgt : e.target = univ := by rw [e.target_eq, he, univ_prod_univ]
    exact ⟨e.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv hsrc htgt,
      fun x ↦ e.coe_fst (hsrc.symm ▸ mem_univ x)⟩

/-- Over the contractible metric base `ℝ`, every topological fiber bundle `E : ℝ → Type*` with model
fiber `F` is fiber homotopy equivalent over `ℝ` to `Prod.fst : ℝ × F → ℝ`. -/
noncomputable def realFiberHomotopyEquiv (F : Type uF) (E : ℝ → Type uE)
    [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] :
    TauCeti.FiberHomotopyEquiv (projContinuousMap F E) (ContinuousMap.fst : C(ℝ × F, ℝ)) :=
  feldbauFiberHomotopyEquiv F E (0 : ℝ)

/-- Definitional unfolding of `realFiberHomotopyEquiv`. -/
theorem realFiberHomotopyEquiv_def (F : Type uF) (E : ℝ → Type uE)
    [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] :
    realFiberHomotopyEquiv F E = feldbauFiberHomotopyEquiv F E (0 : ℝ) := (rfl)

/-- The forward map of `realFiberHomotopyEquiv` preserves the base point in `ℝ`. -/
@[simp, grind =] theorem fst_realFiberHomotopyEquiv_toFun (F : Type uF) (E : ℝ → Type uE)
    [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] (z : TotalSpace F E) :
    ((realFiberHomotopyEquiv F E).toFun z).1 = z.proj :=
  fst_feldbauFiberHomotopyEquiv_toFun (0 : ℝ) z

/-- The inverse map of `realFiberHomotopyEquiv` preserves the base point in `ℝ`. -/
@[simp, grind =] theorem proj_realFiberHomotopyEquiv_invFun (F : Type uF) (E : ℝ → Type uE)
    [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] (x : ℝ × F) :
    ((realFiberHomotopyEquiv F E).invFun x).proj = x.1 :=
  proj_feldbauFiberHomotopyEquiv_invFun (0 : ℝ) x

/-- Positive witness over `ℝ`: `Bundle.Trivial ℝ ℝ` satisfies `IsHomeomorphicTrivialFiberBundle`. -/
theorem isHomeomorphicTrivialFiberBundle_trivial_real :
    IsHomeomorphicTrivialFiberBundle ℝ (π ℝ (Bundle.Trivial ℝ ℝ)) :=
  isHomeomorphicTrivialFiberBundle_iff_exists_global_trivialization.mpr
    ⟨Bundle.Trivial.trivialization ℝ ℝ, Bundle.Trivial.trivialization_baseSet ℝ ℝ⟩

end FiberBundle

end GlobalTriviality

/-! ### The Möbius principal `ℤˣ`-bundle and line bundle over `AddCircle (1 : ℝ)` -/

namespace FiberBundle

noncomputable section Mobius

/-- The projection of `TauCeti.MobiusCircleBundle` is a Hurewicz fibration for any test universe
`w`. -/
theorem isHurewiczFibration_mobiusCircleBundle :
    TauCeti.IsHurewiczFibration.{w} (π ℤˣ TauCeti.MobiusCircleBundle) :=
  FiberBundle.isHurewiczFibration_proj ℤˣ TauCeti.MobiusCircleBundle

private theorem mobiusCircleLocalTriv_symm_eq (i j : Fin 2) {b : AddCircle (1 : ℝ)}
    (hb : b ∈ TauCeti.twoArcCircleCover i ∩ TauCeti.twoArcCircleCover j) (u : ℤˣ) :
    (TauCeti.mobiusCircleBundleCore.localTriv j).toOpenPartialHomeomorph.symm (b, u) =
      (TauCeti.mobiusCircleBundleCore.localTriv i).toOpenPartialHomeomorph.symm
        (b, TauCeti.mobiusCircleCocycle j i b • u) :=
  TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_symm_apply TauCeti.twoArcCircleCover
    TauCeti.mobiusCircleCocycle TauCeti.isContinuousGroupCocycle_mobiusCircleCocycle.mul_eq ℤˣ
    TauCeti.isOpen_twoArcCircleCover TauCeti.twoArcCircleIndexAt
    TauCeti.mem_twoArcCircleCover_indexAt
    TauCeti.isContinuousGroupCocycle_mobiusCircleCocycle.continuousOn i j hb u

/-- The total space `TotalSpace ℤˣ TauCeti.MobiusCircleBundle` of the Möbius double cover is
connected. -/
instance instConnectedSpaceMobiusCircleBundle :
    ConnectedSpace (TotalSpace ℤˣ TauCeti.MobiusCircleBundle) := by
  let xPos : AddCircle (1 : ℝ) := ((1 / 4 : ℝ) : AddCircle (1 : ℝ))
  let xNeg : AddCircle (1 : ℝ) := ((3 / 4 : ℝ) : AddCircle (1 : ℝ))
  have hxPosP : xPos ∈ TauCeti.twoArcOverlapPos := by
    rw [TauCeti.twoArcOverlapPos_def]
    exact ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hxNegN : xNeg ∈ TauCeti.twoArcOverlapNeg := by
    rw [TauCeti.twoArcOverlapNeg_def]
    exact ⟨3 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hxPosInter : xPos ∈ TauCeti.twoArcCircleCover 0 ∩ TauCeti.twoArcCircleCover 1 := by
    rw [TauCeti.twoArcCircleCover_inter_eq_union]
    exact Or.inl hxPosP
  have hxNegInter : xNeg ∈ TauCeti.twoArcCircleCover 0 ∩ TauCeti.twoArcCircleCover 1 := by
    rw [TauCeti.twoArcCircleCover_inter_eq_union]
    exact Or.inr hxNegN
  have hxPos01 : TauCeti.mobiusCircleCocycle 0 1 xPos = 1 :=
    TauCeti.mobiusCircleCocycle_of_mem_pos (by decide) hxPosP
  have hxPos10 : TauCeti.mobiusCircleCocycle 1 0 xPos = 1 :=
    TauCeti.mobiusCircleCocycle_of_mem_pos (by decide) hxPosP
  have hxNeg10 : TauCeti.mobiusCircleCocycle 1 0 xNeg = -1 :=
    TauCeti.mobiusCircleCocycle_of_mem_neg (by decide) hxNegN
  have hbaseSet (i : Fin 2) :
      (TauCeti.mobiusCircleBundleCore.localTriv i).baseSet = TauCeti.twoArcCircleCover i :=
    TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_baseSet TauCeti.twoArcCircleCover
      TauCeti.mobiusCircleCocycle TauCeti.isContinuousGroupCocycle_mobiusCircleCocycle.mul_eq ℤˣ
      TauCeti.isOpen_twoArcCircleCover TauCeti.twoArcCircleIndexAt
      TauCeti.mem_twoArcCircleCover_indexAt
      TauCeti.isContinuousGroupCocycle_mobiusCircleCocycle.continuousOn i
  rw [connectedSpace_iff_clopen]
  refine ⟨⟨⟨0, (FiberBundle.homeomorphAt ℤˣ TauCeti.MobiusCircleBundle 0).symm 1⟩⟩, fun K hK ↦ ?_⟩
  classical
  let fK : TotalSpace ℤˣ TauCeti.MobiusCircleBundle → Bool := fun z ↦ decide (z ∈ K)
  have hfK : Continuous fK := continuous_discrete_rng.mpr fun b ↦ by
    cases b
    · rw [(by ext z; simp [fK] : fK ⁻¹' {false} = Kᶜ)]; exact hK.compl.isOpen
    · rw [(by ext z; simp [fK] : fK ⁻¹' {true} = K)]; exact hK.isOpen
  have hconst (i : Fin 2) (u : ℤˣ) ⦃y z : AddCircle (1 : ℝ)⦄
      (hy : y ∈ TauCeti.twoArcCircleCover i) (hz : z ∈ TauCeti.twoArcCircleCover i) :
      fK ((TauCeti.mobiusCircleBundleCore.localTriv i).toOpenPartialHomeomorph.symm (y, u)) =
        fK ((TauCeti.mobiusCircleBundleCore.localTriv i).toOpenPartialHomeomorph.symm (z, u)) := by
    have hsymm : ContinuousOn
        (fun b ↦ (TauCeti.mobiusCircleBundleCore.localTriv i).toOpenPartialHomeomorph.symm (b, u))
        (TauCeti.twoArcCircleCover i) :=
      hbaseSet i ▸ (TauCeti.mobiusCircleBundleCore.localTriv i).continuousOn_symm_prodMk_left
    exact (TauCeti.isConnected_twoArcCircleCover i).isPreconnected.constant
      (hfK.comp_continuousOn hsymm) hy hz
  let b₀ := fK ((TauCeti.mobiusCircleBundleCore.localTriv 0).toOpenPartialHomeomorph.symm (xPos, 1))
  have h_0_1 (y : AddCircle (1 : ℝ)) (hy : y ∈ TauCeti.twoArcCircleCover 0) :
      fK ((TauCeti.mobiusCircleBundleCore.localTriv 0).toOpenPartialHomeomorph.symm (y, 1)) = b₀ :=
    hconst 0 1 hy hxPosInter.1
  have h_1_neg1 (y : AddCircle (1 : ℝ)) (hy : y ∈ TauCeti.twoArcCircleCover 1) :
      fK ((TauCeti.mobiusCircleBundleCore.localTriv 1).toOpenPartialHomeomorph.symm (y, -1)) =
        b₀ := by
    refine (hconst 1 (-1) hy hxNegInter.2).trans ?_
    rw [mobiusCircleLocalTriv_symm_eq 0 1 hxNegInter (-1),
      (by rw [hxNeg10]; rfl : TauCeti.mobiusCircleCocycle 1 0 xNeg • (-1 : ℤˣ) = 1)]
    exact h_0_1 xNeg hxNegInter.1
  have h_0_neg1 (y : AddCircle (1 : ℝ)) (hy : y ∈ TauCeti.twoArcCircleCover 0) :
      fK ((TauCeti.mobiusCircleBundleCore.localTriv 0).toOpenPartialHomeomorph.symm (y, -1)) =
        b₀ := by
    refine (hconst 0 (-1) hy hxPosInter.1).trans ?_
    rw [mobiusCircleLocalTriv_symm_eq 1 0 ⟨hxPosInter.2, hxPosInter.1⟩ (-1),
      (by rw [hxPos01]; rfl : TauCeti.mobiusCircleCocycle 0 1 xPos • (-1 : ℤˣ) = -1)]
    exact h_1_neg1 xPos hxPosInter.2
  have h_1_1 (y : AddCircle (1 : ℝ)) (hy : y ∈ TauCeti.twoArcCircleCover 1) :
      fK ((TauCeti.mobiusCircleBundleCore.localTriv 1).toOpenPartialHomeomorph.symm (y, 1)) =
        b₀ := by
    refine (hconst 1 1 hy hxPosInter.2).trans ?_
    rw [mobiusCircleLocalTriv_symm_eq 0 1 hxPosInter 1,
      (by rw [hxPos10]; rfl : TauCeti.mobiusCircleCocycle 1 0 xPos • (1 : ℤˣ) = 1)]
  have hall_chart (i : Fin 2) (u : ℤˣ) (b : AddCircle (1 : ℝ))
      (hb : b ∈ TauCeti.twoArcCircleCover i) :
      fK ((TauCeti.mobiusCircleBundleCore.localTriv i).toOpenPartialHomeomorph.symm (b, u)) =
        b₀ := by
    rcases Int.units_eq_one_or u with hu | hu
    · rw [hu]; fin_cases i; exacts [h_0_1 b hb, h_1_1 b hb]
    · rw [hu]; fin_cases i; exacts [h_0_neg1 b hb, h_1_neg1 b hb]
  have hall (z : TotalSpace ℤˣ TauCeti.MobiusCircleBundle) : fK z = b₀ := by
    let i := TauCeti.twoArcCircleIndexAt z.proj
    have hmem_arc : z.proj ∈ TauCeti.twoArcCircleCover i :=
      TauCeti.mem_twoArcCircleCover_indexAt z.proj
    have hsrc : z ∈ (TauCeti.mobiusCircleBundleCore.localTriv i).source :=
      (TauCeti.mobiusCircleBundleCore.localTriv i).mem_source.mpr ((hbaseSet i).symm ▸ hmem_arc)
    have hpair : TauCeti.mobiusCircleBundleCore.localTriv i z =
        (z.proj, (TauCeti.mobiusCircleBundleCore.localTriv i z).2) :=
      Prod.ext ((TauCeti.mobiusCircleBundleCore.localTriv i).coe_fst hsrc) rfl
    rw [← (TauCeti.mobiusCircleBundleCore.localTriv i).symm_apply_apply hsrc, hpair]
    exact hall_chart i (TauCeti.mobiusCircleBundleCore.localTriv i z).2 z.proj hmem_arc
  cases hb₀ : b₀
  · exact Or.inl <| Set.ext fun z ↦
      ⟨fun hz ↦ by have := hall z; simp [fK, hz, hb₀] at this, False.elim⟩
  · exact Or.inr <| Set.ext fun z ↦ ⟨fun _ ↦ mem_univ z, fun _ ↦ by simpa [fK, hb₀] using hall z⟩

/-- `AddCircle (1 : ℝ) × ℤˣ` is disconnected, splitting into the `+1` and `-1` sheets. -/
theorem not_connectedSpace_addCircle_prod_intUnits :
    ¬ ConnectedSpace (AddCircle (1 : ℝ) × ℤˣ) := by
  intro hconn
  let S : Set (AddCircle (1 : ℝ) × ℤˣ) := univ ×ˢ ({(1 : ℤˣ)} : Set ℤˣ)
  rcases isClopen_iff.mp (isClopen_univ.prod (isClopen_discrete _) : IsClopen S) with h0 | h1
  · have hmem : ((0 : AddCircle (1 : ℝ)), (1 : ℤˣ)) ∈ univ ×ˢ ({(1 : ℤˣ)} : Set ℤˣ) :=
      ⟨mem_univ _, rfl⟩
    rw [h0] at hmem
    exact hmem
  · exact absurd ((h1.symm ▸ mem_univ ((0 : AddCircle (1 : ℝ)), (-1 : ℤˣ)) : _ ∈ S).2) (by decide)

/-- There exists no homeomorphism between `TotalSpace ℤˣ TauCeti.MobiusCircleBundle` and
`AddCircle (1 : ℝ) × ℤˣ`. -/
theorem isEmpty_mobiusCircleBundle_homeomorph_prod :
    IsEmpty (TotalSpace ℤˣ TauCeti.MobiusCircleBundle ≃ₜ AddCircle (1 : ℝ) × ℤˣ) :=
  ⟨fun h ↦ not_connectedSpace_addCircle_prod_intUnits (h.connectedSpace_iff.mp inferInstance)⟩

/-- Negative witness over `AddCircle (1 : ℝ)`: `TauCeti.MobiusCircleBundle` is not topologically
homeomorphic over `AddCircle (1 : ℝ)` to the trivial product bundle. -/
theorem not_isHomeomorphicTrivialFiberBundle_mobiusCircleBundle :
    ¬ IsHomeomorphicTrivialFiberBundle ℤˣ (π ℤˣ TauCeti.MobiusCircleBundle) :=
  fun ⟨h, _⟩ ↦ isEmpty_mobiusCircleBundle_homeomorph_prod.false h

/-- The Möbius real line bundle `P_mob ×_{ℤˣ} ℝ` over `AddCircle (1 : ℝ)` associated to
`TauCeti.MobiusCircleBundle` via the sign action `(u : ℤ) • v` of `ℤˣ` on `ℝ`. -/
abbrev MobiusLineBundle : AddCircle (1 : ℝ) → Type :=
  TauCeti.AssociatedBundle ℤˣ TauCeti.MobiusCircleBundle ℝ

/-- Continuous global zero section of `MobiusLineBundle` over `AddCircle (1 : ℝ)`. -/
def mobiusLineZeroSection : Bundle.ContSection ℝ ℝ MobiusLineBundle := 0

/-- Definitional unfolding of `mobiusLineZeroSection`. -/
theorem mobiusLineZeroSection_def :
    mobiusLineZeroSection = (0 : Bundle.ContSection ℝ ℝ MobiusLineBundle) := (rfl)

/-- Evaluation formula for `mobiusLineZeroSection`. -/
@[simp, grind =] theorem mobiusLineZeroSection_apply (x : AddCircle (1 : ℝ)) :
    mobiusLineZeroSection x = 0 := (rfl)

/-- `MobiusLineBundle` admits a continuous global section (namely `mobiusLineZeroSection`). -/
theorem exists_contSection_mobiusLineBundle :
    Nonempty (Bundle.ContSection ℝ ℝ MobiusLineBundle) := ⟨mobiusLineZeroSection⟩

/-- For any principal `ℤˣ`-bundle `P` over a nonempty base `B` with connected total space, the
associated real line bundle `AssociatedBundle ℤˣ P ℝ` admits no nowhere-vanishing continuous global
section: any continuous global section corresponds under
`Bundle.AssociatedBundle.contSectionLinearEquiv` to an odd continuous map `TotalSpace ℤˣ P → ℝ`,
which vanishes somewhere by the intermediate value theorem. -/
theorem not_exists_nowhere_vanishing_contSection_of_connected
    {B : Type*} [TopologicalSpace B] [Nonempty B] {P : B → Type*}
    [TopologicalSpace (TotalSpace ℤˣ P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle ℤˣ P] [∀ b, MulAction ℤˣᵐᵒᵖ (P b)] [TauCeti.PrincipalBundle ℤˣ P]
    [ConnectedSpace (TotalSpace ℤˣ P)] :
    ¬ (∃ s : Bundle.ContSection ℝ ℝ (TauCeti.AssociatedBundle ℤˣ P ℝ), ∀ b, s b ≠ 0) := by
  rintro ⟨s, hs⟩
  let φSub := Bundle.AssociatedBundle.contSectionLinearEquiv ℝ ℤˣ P ℝ s
  let φ : C(TotalSpace ℤˣ P, ℝ) := φSub.1
  have hφ_eq : ∀ x, φ x = Bundle.AssociatedBundle.toEquivariant ℤˣ ⇑s x :=
    Bundle.AssociatedBundle.contSectionLinearEquiv_apply s
  have hφ_equiv : Bundle.AssociatedBundle.IsFrameEquivariant ℤˣ ⇑φ :=
    Bundle.AssociatedBundle.mem_frameEquivariantSubmodule_iff.mp φSub.2
  obtain ⟨b₀⟩ := ‹Nonempty B›
  let p₀ : P b₀ := (FiberBundle.homeomorphAt ℤˣ P b₀).symm 1
  let z₀ : TotalSpace ℤˣ P := ⟨b₀, p₀⟩
  let z₁ : TotalSpace ℤˣ P := ⟨b₀, op (-1 : ℤˣ) • p₀⟩
  have hneg : φ z₁ = -φ z₀ := by
    have h := hφ_equiv.apply_smul b₀ p₀ (-1 : ℤˣ)
    rwa [Int.units_inv_eq_self, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul] at h
  have h0_mem : (0 : ℝ) ∈ range φ := by
    rcases le_total (φ z₀) 0 with hle | hge
    · obtain ⟨z, _, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ z₀) (mem_univ z₁)
        φ.continuous.continuousOn ⟨hle, by linarith⟩
      exact ⟨z, hz⟩
    · obtain ⟨z, _, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ z₁) (mem_univ z₀)
        φ.continuous.continuousOn ⟨by linarith, hge⟩
      exact ⟨z, hz⟩
  rcases h0_mem with ⟨⟨b, p⟩, hzero⟩
  refine hs b ?_
  rw [← Bundle.AssociatedBundle.mk_toEquivariant (G := ℤˣ) ⇑s p, ← hφ_eq ⟨b, p⟩, hzero,
    TauCeti.AssociatedBundle.mk_zero]

/-- Sharpness of associated-bundle versus principal-bundle sections: although `MobiusLineBundle`
admits a continuous global section (`0`), it admits **no nowhere-vanishing continuous global
section** over `AddCircle (1 : ℝ)`. -/
theorem not_exists_nowhere_vanishing_contSection_mobiusLineBundle :
    ¬ (∃ s : Bundle.ContSection ℝ ℝ MobiusLineBundle, ∀ x, s x ≠ 0) :=
  not_exists_nowhere_vanishing_contSection_of_connected

end Mobius

end FiberBundle
