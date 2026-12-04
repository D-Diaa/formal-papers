module

public import PaperLib.Topology.Homotopy.HomotopyLimit
public import TauCeti.Topology.PathComponent
public import TauCeti.Topology.VectorBundle.Orientation.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.VectorBundle.Constructions
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Topology.Homotopy.GenLoop.Homeomorph
import TauCeti.Topology.Homotopy.GenLoop.Loop
import TauCeti.Topology.Homotopy.GenLoop.Map
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import TauCeti.Topology.Homotopy.MappingPath.Fiber
import TauCeti.Topology.VectorBundle.Pullback

/-!
# Loop-Space, Homotopy-Pullback, and Vector-Bundle Orientation Bridge

Interoperability theorems connecting pointed homotopy pullbacks, path and loop spaces,
`ZerothHomotopy` and higher homotopy groups under index equivalences, `commHomotopy` and
`compCommHomotopy` identities, and coherent `TauCeti.VectorBundleOrientation` pullbacks along
`HomotopyPullback.fst` and `HomotopyPullback.snd`, using standard Lean axioms.

## Main definitions

- `homotopyPullbackUniqueHomeomorphPath`, `homotopyPullbackPointEquivLoopSpace`: explicit
  homeomorphisms from pointed homotopy pullbacks over singleton domains to `Path x₀ y₀` and
  `Ω X x₀`.
- `loopSpaceMap`, `homotopyPullbackPointMap`, `zerothHomotopyMap`: functorial maps induced by
  based and unbased continuous maps on loop spaces, pointed homotopy pullbacks, and
  `ZerothHomotopy`.
- `homotopyPullbackPointZerothEquivFundamentalGroup`, `zerothHomotopyLoopSpaceEquivCongr`,
  `homotopyPullbackPointHomotopyGroupShiftOfEq`, `homotopyPullbackPointHomotopyGroupShift`:
  equivalences and dimension-shifting group isomorphisms connecting `ZerothHomotopy` and
  `HomotopyGroup M` of pointed homotopy pullbacks to `FundamentalGroup X x₀` and
  `HomotopyGroup (M ⊕ Fin 1) X x₀`.
- `unitAddCircleWindingOneLoop`: standard winding-number-one loop in `Ω UnitAddCircle 0`.

## Main results

- `homotopyPullbackPointEquivLoopSpace_natural`, `homotopyPullbackPointEquivLoopSpace_symm_natural`,
  `homotopyPullbackPointZerothEquivFundamentalGroup_natural`,
  `homotopyPullbackPointHomotopyGroupShift_natural`: naturality of the loop-space homeomorphism,
  fundamental-group equivalence, and dimension-shifting homotopy-group isomorphism.
- `vectorBundleOrientation_homotopyPullback_trivial_compat`,
  `vectorBundleOrientation_homotopyPullback_compat`,
  `vectorBundleOrientation_homotopyPullback_chart_compat`,
  `vectorBundleOrientation_commHomotopy_compat`, `vectorBundleOrientation_fromPullback_compat`:
  coherence of pulled-back `TauCeti.VectorBundleOrientation` sections across connecting paths,
  commuting homotopies, universal lifts, and strict pullbacks.
- `fundamentalGroup_unitAddCircleWindingOneLoop_ne_one`,
  `nontrivial_homotopyPullback_zerothHomotopy_unitAddCircle`: nontriviality of the
  winding-number-one loop and of `ZerothHomotopy` of the pointed homotopy pullback over
  `UnitAddCircle`.

## References

- A. Hatcher, *Algebraic Topology*, Cambridge University Press (2001).
- E. H. Spanier, *Algebraic Topology*, Springer (1981), doi:10.1007/978-1-4684-9322-1.
-/

public section

namespace PaperLib.Topology.LoopCechGroupoidInterop

open scoped Topology.Homotopy unitInterval

section PointedPullbackAndLoopSpace

universe u u' u'' v w

/-- Explicit homeomorphism from the homotopy pullback of two constant maps with `Unique`
domains to the path space `Path x₀ y₀`. -/
def homotopyPullbackUniqueHomeomorphPath {Z : Type u} [TopologicalSpace Z]
    (A : Type v) (B : Type w) [TopologicalSpace A] [TopologicalSpace B]
    [Unique A] [Unique B] (x₀ y₀ : Z) :
    HomotopyPullback (ContinuousMap.const A x₀) (ContinuousMap.const B y₀) ≃ₜ Path x₀ y₀ where
  toFun p := ⟨p.val.2.2, p.property.1, p.property.2⟩
  invFun γ := ⟨(default, default, γ.toContinuousMap), γ.source, γ.target⟩
  left_inv _ := HomotopyPullback.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) rfl
  right_inv _ := Path.ext rfl
  continuous_toFun := continuous_induced_rng.mpr continuous_subtype_val.snd.snd
  continuous_invFun := Continuous.subtype_mk
    (continuous_const.prodMk (continuous_const.prodMk continuous_induced_dom)) _

/-- Pointwise evaluation of `homotopyPullbackUniqueHomeomorphPath`. -/
@[simp, grind =]
theorem homotopyPullbackUniqueHomeomorphPath_apply {Z : Type u} [TopologicalSpace Z]
    (A : Type v) (B : Type w) [TopologicalSpace A] [TopologicalSpace B]
    [Unique A] [Unique B] (x₀ y₀ : Z)
    (p : HomotopyPullback (ContinuousMap.const A x₀) (ContinuousMap.const B y₀)) (t : I) :
    homotopyPullbackUniqueHomeomorphPath A B x₀ y₀ p t = p.val.2.2 t := by
  rfl

/-- Underlying continuous map of `homotopyPullbackUniqueHomeomorphPath`. -/
@[simp]
theorem homotopyPullbackUniqueHomeomorphPath_toContinuousMap {Z : Type u} [TopologicalSpace Z]
    (A : Type v) (B : Type w) [TopologicalSpace A] [TopologicalSpace B]
    [Unique A] [Unique B] (x₀ y₀ : Z)
    (p : HomotopyPullback (ContinuousMap.const A x₀) (ContinuousMap.const B y₀)) :
    (homotopyPullbackUniqueHomeomorphPath A B x₀ y₀ p).toContinuousMap = p.val.2.2 := by
  rfl

/-- Underlying triple of `(homotopyPullbackUniqueHomeomorphPath A B x₀ y₀).symm γ`. -/
@[simp, grind =]
theorem homotopyPullbackUniqueHomeomorphPath_symm_val {Z : Type u} [TopologicalSpace Z]
    (A : Type v) (B : Type w) [TopologicalSpace A] [TopologicalSpace B]
    [Unique A] [Unique B] (x₀ y₀ : Z) (γ : Path x₀ y₀) :
    ((homotopyPullbackUniqueHomeomorphPath A B x₀ y₀).symm γ).val =
      (default, default, γ.toContinuousMap) := by
  rfl

/-- Left projection of `(homotopyPullbackUniqueHomeomorphPath A B x₀ y₀).symm γ`. -/
theorem homotopyPullbackUniqueHomeomorphPath_symm_fst {Z : Type u} [TopologicalSpace Z]
    (A : Type v) (B : Type w) [TopologicalSpace A] [TopologicalSpace B]
    [Unique A] [Unique B] (x₀ y₀ : Z) (γ : Path x₀ y₀) :
    HomotopyPullback.fst (ContinuousMap.const A x₀) (ContinuousMap.const B y₀)
      ((homotopyPullbackUniqueHomeomorphPath A B x₀ y₀).symm γ) = default := by
  rfl

/-- Right projection of `(homotopyPullbackUniqueHomeomorphPath A B x₀ y₀).symm γ`. -/
theorem homotopyPullbackUniqueHomeomorphPath_symm_snd {Z : Type u} [TopologicalSpace Z]
    (A : Type v) (B : Type w) [TopologicalSpace A] [TopologicalSpace B]
    [Unique A] [Unique B] (x₀ y₀ : Z) (γ : Path x₀ y₀) :
    HomotopyPullback.snd (ContinuousMap.const A x₀) (ContinuousMap.const B y₀)
      ((homotopyPullbackUniqueHomeomorphPath A B x₀ y₀).symm γ) = default := by
  rfl

/-- Connecting path of `(homotopyPullbackUniqueHomeomorphPath A B x₀ y₀).symm γ`. -/
theorem homotopyPullbackUniqueHomeomorphPath_symm_path {Z : Type u} [TopologicalSpace Z]
    (A : Type v) (B : Type w) [TopologicalSpace A] [TopologicalSpace B]
    [Unique A] [Unique B] (x₀ y₀ : Z) (γ : Path x₀ y₀) :
    HomotopyPullback.path (ContinuousMap.const A x₀) (ContinuousMap.const B y₀)
      ((homotopyPullbackUniqueHomeomorphPath A B x₀ y₀).symm γ) = γ.toContinuousMap := by
  rfl

/-- Image of `HomotopyPullback.fromPullback` under `homotopyPullbackUniqueHomeomorphPath`. -/
@[grind =]
theorem homotopyPullbackUniqueHomeomorphPath_fromPullback {Z : Type u} [TopologicalSpace Z]
    (A : Type v) (B : Type w) [TopologicalSpace A] [TopologicalSpace B]
    [Unique A] [Unique B] (x₀ : Z)
    (p : { q : A × B // ContinuousMap.const A x₀ q.1 = ContinuousMap.const B x₀ q.2 }) :
    homotopyPullbackUniqueHomeomorphPath A B x₀ x₀
      (HomotopyPullback.fromPullback (ContinuousMap.const A x₀)
        (ContinuousMap.const B x₀) p) = Path.refl x₀ := by
  ext t
  rw [homotopyPullbackUniqueHomeomorphPath_apply]
  change (HomotopyPullback.fromPullback (ContinuousMap.const A x₀)
    (ContinuousMap.const B x₀) p).val.2.2 t = x₀
  rw [HomotopyPullback.fromPullback_val]
  rfl

/-- Inverse image of `Path.refl x₀` under `homotopyPullbackUniqueHomeomorphPath`. -/
@[simp, grind =]
theorem homotopyPullbackUniqueHomeomorphPath_symm_refl {Z : Type u} [TopologicalSpace Z]
    (A : Type v) (B : Type w) [TopologicalSpace A] [TopologicalSpace B]
    [Unique A] [Unique B] (x₀ : Z) :
    (homotopyPullbackUniqueHomeomorphPath A B x₀ x₀).symm (Path.refl x₀) =
      HomotopyPullback.fromPullback (ContinuousMap.const A x₀) (ContinuousMap.const B x₀)
        ⟨(default, default), rfl⟩ := by
  apply HomotopyPullback.ext
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · change ((homotopyPullbackUniqueHomeomorphPath A B x₀ x₀).symm (Path.refl x₀)).val.2.2 =
      (HomotopyPullback.fromPullback (ContinuousMap.const A x₀) (ContinuousMap.const B x₀)
        ⟨(default, default), rfl⟩).val.2.2
    rw [homotopyPullbackUniqueHomeomorphPath_symm_val, HomotopyPullback.fromPullback_val]
    rfl

/-- Agreement of `homotopyPullbackUniqueHomeomorphPath Unit PUnit.{w + 1}` with
`HomotopyPullback.homeomorphMappingPathFiber` and `TauCeti.mappingPathFiberConstHomeomorphPath`. -/
theorem homotopyPullbackUniqueHomeomorphPath_unit_eq_mappingPathFiber
    {Z : Type u} [TopologicalSpace Z] (x₀ y₀ : Z) :
    homotopyPullbackUniqueHomeomorphPath Unit PUnit.{w + 1} x₀ y₀ =
      (HomotopyPullback.homeomorphMappingPathFiber (ContinuousMap.const Unit x₀) y₀).trans
        (TauCeti.mappingPathFiberConstHomeomorphPath x₀ y₀) := by
  ext p t
  simp [HomotopyPullback.homeomorphMappingPathFiber_val,
    TauCeti.mappingPathFiberConstHomeomorphPath_apply]

/-- Symmetry compatibility of `homotopyPullbackUniqueHomeomorphPath` with
`HomotopyPullback.symmHomeomorph` and `Path.symm`. -/
theorem homotopyPullbackUniqueHomeomorphPath_symmHomeomorph {Z : Type u} [TopologicalSpace Z]
    (A : Type v) (B : Type w) [TopologicalSpace A] [TopologicalSpace B]
    [Unique A] [Unique B] (x₀ y₀ : Z)
    (p : HomotopyPullback (ContinuousMap.const A x₀) (ContinuousMap.const B y₀)) :
    homotopyPullbackUniqueHomeomorphPath B A y₀ x₀
      (HomotopyPullback.symmHomeomorph _ _ p) =
      (homotopyPullbackUniqueHomeomorphPath A B x₀ y₀ p).symm := by
  ext t
  simp [HomotopyPullback.symmHomeomorph_val_path_apply, Path.symm_apply]

/-- Inverse symmetry compatibility of `homotopyPullbackUniqueHomeomorphPath` with
`HomotopyPullback.symmHomeomorph` and `Path.symm`. -/
theorem homotopyPullbackUniqueHomeomorphPath_symm_symm {Z : Type u} [TopologicalSpace Z]
    (A : Type v) (B : Type w) [TopologicalSpace A] [TopologicalSpace B]
    [Unique A] [Unique B] (x₀ y₀ : Z) (γ : Path x₀ y₀) :
    (homotopyPullbackUniqueHomeomorphPath B A y₀ x₀).symm γ.symm =
      HomotopyPullback.symmHomeomorph (ContinuousMap.const A x₀) (ContinuousMap.const B y₀)
        ((homotopyPullbackUniqueHomeomorphPath A B x₀ y₀).symm γ) := by
  apply HomotopyPullback.ext
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · ext t
    simp [HomotopyPullback.symmHomeomorph_val_path_apply]

/-- Explicit homeomorphism from the pointed homotopy pullback over `x₀ : X` to the loop space
`Ω X x₀`. -/
def homotopyPullbackPointEquivLoopSpace {X : Type u} [TopologicalSpace X] (x₀ : X) :
    HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀) ≃ₜ Ω X x₀ :=
  homotopyPullbackUniqueHomeomorphPath PUnit.{v + 1} PUnit.{w + 1} x₀ x₀

/-- Pointwise evaluation of `homotopyPullbackPointEquivLoopSpace`. -/
@[simp, grind =]
theorem homotopyPullbackPointEquivLoopSpace_apply {X : Type u} [TopologicalSpace X]
    (x₀ : X)
    (p : HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) (t : I) :
    homotopyPullbackPointEquivLoopSpace x₀ p t = p.val.2.2 t := by
  rfl

/-- Underlying continuous map of `homotopyPullbackPointEquivLoopSpace`. -/
@[simp]
theorem homotopyPullbackPointEquivLoopSpace_toContinuousMap {X : Type u} [TopologicalSpace X]
    (x₀ : X)
    (p : HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) :
    (homotopyPullbackPointEquivLoopSpace x₀ p).toContinuousMap = p.val.2.2 := by
  rfl

/-- Underlying triple of `(homotopyPullbackPointEquivLoopSpace x₀).symm γ`. -/
@[simp, grind =]
theorem homotopyPullbackPointEquivLoopSpace_symm_val {X : Type u} [TopologicalSpace X]
    (x₀ : X) (γ : Ω X x₀) :
    ((homotopyPullbackPointEquivLoopSpace.{u, v, w} x₀).symm γ).val =
      (PUnit.unit, PUnit.unit, γ.toContinuousMap) := by
  rfl

/-- Image of `HomotopyPullback.fromPullback` under `homotopyPullbackPointEquivLoopSpace`. -/
@[grind =]
theorem homotopyPullbackPointEquivLoopSpace_fromPullback {X : Type u} [TopologicalSpace X]
    (x₀ : X)
    (p : { q : PUnit.{v + 1} × PUnit.{w + 1} //
      ContinuousMap.const PUnit.{v + 1} x₀ q.1 = ContinuousMap.const PUnit.{w + 1} x₀ q.2 }) :
    homotopyPullbackPointEquivLoopSpace x₀
      (HomotopyPullback.fromPullback (ContinuousMap.const PUnit.{v + 1} x₀)
        (ContinuousMap.const PUnit.{w + 1} x₀) p) = Path.refl x₀ :=
  homotopyPullbackUniqueHomeomorphPath_fromPullback PUnit.{v + 1} PUnit.{w + 1} x₀ p

/-- Inverse image of `Path.refl x₀` under `homotopyPullbackPointEquivLoopSpace`. -/
@[simp, grind =]
theorem homotopyPullbackPointEquivLoopSpace_symm_refl {X : Type u} [TopologicalSpace X]
    (x₀ : X) :
    (homotopyPullbackPointEquivLoopSpace.{u, v, w} x₀).symm (Path.refl x₀) =
      HomotopyPullback.fromPullback (ContinuousMap.const PUnit.{v + 1} x₀)
        (ContinuousMap.const PUnit.{w + 1} x₀) ⟨(PUnit.unit, PUnit.unit), rfl⟩ :=
  homotopyPullbackUniqueHomeomorphPath_symm_refl PUnit.{v + 1} PUnit.{w + 1} x₀

/-- Agreement of `homotopyPullbackPointEquivLoopSpace.{u, 0, w}` with
`HomotopyPullback.homeomorphMappingPathFiber` and
`TauCeti.mappingPathFiberConstHomeomorphLoopSpace`. -/
theorem homotopyPullbackPointEquivLoopSpace_eq_mappingPathFiber
    {X : Type u} [TopologicalSpace X] (x₀ : X) :
    homotopyPullbackPointEquivLoopSpace.{u, 0, w} x₀ =
      (HomotopyPullback.homeomorphMappingPathFiber (ContinuousMap.const Unit x₀) x₀).trans
        (TauCeti.mappingPathFiberConstHomeomorphLoopSpace x₀) :=
  homotopyPullbackUniqueHomeomorphPath_unit_eq_mappingPathFiber x₀ x₀

/-- Pointwise agreement of `homotopyPullbackPointEquivLoopSpace.{u, 0, w}` with the
mapping-path-fiber loop-space composition. -/
theorem homotopyPullbackPointEquivLoopSpace_apply_eq_mappingPathFiber
    {X : Type u} [TopologicalSpace X] (x₀ : X)
    (p : HomotopyPullback (ContinuousMap.const Unit x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) :
    homotopyPullbackPointEquivLoopSpace x₀ p =
      TauCeti.mappingPathFiberConstHomeomorphLoopSpace x₀
        (HomotopyPullback.homeomorphMappingPathFiber (ContinuousMap.const Unit x₀) x₀ p) :=
  congrArg (fun e ↦ e p)
    (homotopyPullbackPointEquivLoopSpace_eq_mappingPathFiber.{u, w} x₀)

/-- Inverse agreement of `homotopyPullbackPointEquivLoopSpace.{u, 0, w}` with the
mapping-path-fiber loop-space composition. -/
theorem homotopyPullbackPointEquivLoopSpace_symm_eq_mappingPathFiber
    {X : Type u} [TopologicalSpace X] (x₀ : X) (γ : Ω X x₀) :
    (homotopyPullbackPointEquivLoopSpace.{u, 0, w} x₀).symm γ =
      (HomotopyPullback.homeomorphMappingPathFiber (ContinuousMap.const Unit x₀) x₀).symm
        ((TauCeti.mappingPathFiberConstHomeomorphLoopSpace x₀).symm γ) := by
  rw [homotopyPullbackPointEquivLoopSpace_eq_mappingPathFiber]
  rfl

/-- Symmetry compatibility of `homotopyPullbackPointEquivLoopSpace` with
`HomotopyPullback.symmHomeomorph` and `Path.symm`. -/
theorem homotopyPullbackPointEquivLoopSpace_symmHomeomorph
    {X : Type u} [TopologicalSpace X] (x₀ : X)
    (p : HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) :
    homotopyPullbackPointEquivLoopSpace.{u, w, v} x₀
      (HomotopyPullback.symmHomeomorph _ _ p) =
      (homotopyPullbackPointEquivLoopSpace x₀ p).symm :=
  homotopyPullbackUniqueHomeomorphPath_symmHomeomorph PUnit.{v + 1} PUnit.{w + 1} x₀ x₀ p

/-- Inverse symmetry compatibility of `homotopyPullbackPointEquivLoopSpace` with
`HomotopyPullback.symmHomeomorph` and `Path.symm`. -/
theorem homotopyPullbackPointEquivLoopSpace_symm_symm
    {X : Type u} [TopologicalSpace X] (x₀ : X) (γ : Ω X x₀) :
    (homotopyPullbackPointEquivLoopSpace.{u, w, v} x₀).symm γ.symm =
      HomotopyPullback.symmHomeomorph (ContinuousMap.const PUnit.{v + 1} x₀)
        (ContinuousMap.const PUnit.{w + 1} x₀)
        ((homotopyPullbackPointEquivLoopSpace.{u, v, w} x₀).symm γ) :=
  homotopyPullbackUniqueHomeomorphPath_symm_symm PUnit.{v + 1} PUnit.{w + 1} x₀ x₀ γ

/-- Induced continuous map on loop spaces from a based continuous map `f : C(X, Y)`. -/
def loopSpaceMap {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) : C(Ω X x₀, Ω Y y₀) where
  toFun γ := (γ.map f.continuous).cast hf.symm hf.symm
  continuous_toFun := continuous_induced_rng.mpr (f.continuous_postcomp.comp continuous_induced_dom)

/-- Pointwise evaluation of `loopSpaceMap`. -/
@[simp, grind =]
theorem loopSpaceMap_apply {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (γ : Ω X x₀) (t : I) :
    loopSpaceMap f hf γ t = f (γ t) := by
  rfl

/-- Underlying continuous map of `loopSpaceMap f hf γ`. -/
@[simp]
theorem loopSpaceMap_toContinuousMap {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (γ : Ω X x₀) :
    (loopSpaceMap f hf γ).toContinuousMap = f.comp γ.toContinuousMap := by
  rfl

/-- `loopSpaceMap` preserves the constant loop `Path.refl`. -/
@[simp]
theorem loopSpaceMap_refl {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    loopSpaceMap f hf (Path.refl x₀) = Path.refl y₀ := by
  ext t
  simp [hf]

/-- `loopSpaceMap` commutes with loop reversal `Path.symm`. -/
@[simp]
theorem loopSpaceMap_symm {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (γ : Ω X x₀) :
    loopSpaceMap f hf γ.symm = (loopSpaceMap f hf γ).symm := by
  ext t
  simp

/-- `loopSpaceMap` preserves loop concatenation `Path.trans`. -/
@[simp]
theorem loopSpaceMap_trans {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (γ₁ γ₂ : Ω X x₀) :
    loopSpaceMap f hf (γ₁.trans γ₂) = (loopSpaceMap f hf γ₁).trans (loopSpaceMap f hf γ₂) := by
  ext t
  simp only [loopSpaceMap_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- `loopSpaceMap` of the identity map is the identity on `Ω X x₀`. -/
@[simp]
theorem loopSpaceMap_id {X : Type u} [TopologicalSpace X] {x₀ : X} (γ : Ω X x₀) :
    loopSpaceMap (y₀ := x₀) (ContinuousMap.id X) rfl γ = γ := by
  ext t
  rfl

/-- Functoriality of `loopSpaceMap` under composition of based continuous maps. -/
theorem loopSpaceMap_comp {X : Type u} {Y : Type u'} {Z : Type u''}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x₀ : X} {y₀ : Y} {z₀ : Z} (g : C(Y, Z)) (hg : g y₀ = z₀)
    (f : C(X, Y)) (hf : f x₀ = y₀) (γ : Ω X x₀) :
    loopSpaceMap (g.comp f) (by simp [hf, hg]) γ =
      loopSpaceMap g hg (loopSpaceMap f hf γ) := by
  ext t
  rfl

/-- Induced continuous map between pointed homotopy pullbacks from a based continuous map
`f : C(X, Y)`. -/
def homotopyPullbackPointMap {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
        (ContinuousMap.const PUnit.{w + 1} x₀),
      HomotopyPullback (ContinuousMap.const PUnit.{v + 1} y₀)
        (ContinuousMap.const PUnit.{w + 1} y₀)) where
  toFun p := ⟨(PUnit.unit, PUnit.unit, f.comp p.val.2.2),
    by simp [p.property.1, hf], by simp [p.property.2, hf]⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_const.prodMk (continuous_const.prodMk
      (f.continuous_postcomp.comp continuous_subtype_val.snd.snd))) _

/-- Underlying triple of `homotopyPullbackPointMap f hf p`. -/
@[simp, grind =]
theorem homotopyPullbackPointMap_val {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀)
    (p : HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) :
    (homotopyPullbackPointMap.{u, u', v, w} f hf p).val =
      (PUnit.unit, PUnit.unit, f.comp p.val.2.2) := by
  rfl

/-- Connecting path of `homotopyPullbackPointMap f hf p`. -/
theorem homotopyPullbackPointMap_path {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀)
    (p : HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) :
    HomotopyPullback.path (ContinuousMap.const PUnit.{v + 1} y₀)
      (ContinuousMap.const PUnit.{w + 1} y₀) (homotopyPullbackPointMap f hf p) =
      f.comp (HomotopyPullback.path _ _ p) := by
  rfl

/-- `homotopyPullbackPointMap` maps the strict-pullback basepoint to the target strict-pullback
basepoint. -/
theorem homotopyPullbackPointMap_fromPullback {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀)
    (p : { q : PUnit.{v + 1} × PUnit.{w + 1} //
      ContinuousMap.const PUnit.{v + 1} x₀ q.1 = ContinuousMap.const PUnit.{w + 1} x₀ q.2 }) :
    homotopyPullbackPointMap f hf
      (HomotopyPullback.fromPullback (ContinuousMap.const PUnit.{v + 1} x₀)
        (ContinuousMap.const PUnit.{w + 1} x₀) p) =
      HomotopyPullback.fromPullback (ContinuousMap.const PUnit.{v + 1} y₀)
        (ContinuousMap.const PUnit.{w + 1} y₀) ⟨(PUnit.unit, PUnit.unit), rfl⟩ := by
  apply HomotopyPullback.ext
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · ext t
    change f ((HomotopyPullback.fromPullback (ContinuousMap.const PUnit.{v + 1} x₀)
        (ContinuousMap.const PUnit.{w + 1} x₀) p).val.2.2 t) =
      (HomotopyPullback.fromPullback (ContinuousMap.const PUnit.{v + 1} y₀)
        (ContinuousMap.const PUnit.{w + 1} y₀) ⟨(PUnit.unit, PUnit.unit), rfl⟩).val.2.2 t
    rw [HomotopyPullback.fromPullback_val, HomotopyPullback.fromPullback_val]
    exact hf

/-- `homotopyPullbackPointMap` of the identity map is the identity. -/
@[simp]
theorem homotopyPullbackPointMap_id {X : Type u} [TopologicalSpace X] {x₀ : X}
    (p : HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) :
    homotopyPullbackPointMap (y₀ := x₀) (ContinuousMap.id X) rfl p = p := by
  apply HomotopyPullback.ext
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  · rfl

/-- Functoriality of `homotopyPullbackPointMap` under composition. -/
theorem homotopyPullbackPointMap_comp {X : Type u} {Y : Type u'} {Z : Type u''}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x₀ : X} {y₀ : Y} {z₀ : Z} (g : C(Y, Z)) (hg : g y₀ = z₀)
    (f : C(X, Y)) (hf : f x₀ = y₀)
    (p : HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) :
    homotopyPullbackPointMap (g.comp f) (by simp [hf, hg]) p =
      homotopyPullbackPointMap g hg (homotopyPullbackPointMap f hf p) := by
  apply HomotopyPullback.ext <;> simp

/-- Naturality of `homotopyPullbackPointEquivLoopSpace` with respect to based continuous
maps. -/
theorem homotopyPullbackPointEquivLoopSpace_natural {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀)
    (p : HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) :
    homotopyPullbackPointEquivLoopSpace y₀ (homotopyPullbackPointMap f hf p) =
      loopSpaceMap f hf (homotopyPullbackPointEquivLoopSpace x₀ p) := by
  ext t
  simp

/-- Inverse naturality of `homotopyPullbackPointEquivLoopSpace` with respect to based
continuous maps. -/
theorem homotopyPullbackPointEquivLoopSpace_symm_natural {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (γ : Ω X x₀) :
    (homotopyPullbackPointEquivLoopSpace.{u', v, w} y₀).symm (loopSpaceMap f hf γ) =
      homotopyPullbackPointMap f hf
        ((homotopyPullbackPointEquivLoopSpace.{u, v, w} x₀).symm γ) := by
  apply HomotopyPullback.ext <;> simp

end PointedPullbackAndLoopSpace

section CommHomotopyAndCongrMap

universe u v w u'

/-- Pointwise evaluation of `HomotopyPullback.commHomotopy f g` on
`HomotopyPullback.fromPullback f g p`. -/
@[simp, grind =]
theorem commHomotopy_fromPullback_apply {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Z)) (g : C(Y, Z)) (t : I) (p : { q : X × Y // f q.1 = g q.2 }) :
    HomotopyPullback.commHomotopy f g (t, HomotopyPullback.fromPullback f g p) = f p.val.1 := by
  rw [HomotopyPullback.commHomotopy_apply, HomotopyPullback.fromPullback_val]
  rfl

/-- The commuting homotopy of `HomotopyPullback.fromPullback` reduces as a continuous map on the
product cylinder to the reflexive homotopy of `f` restricted to the first projection. -/
@[simp, grind =]
theorem fromPullback_commHomotopy_refl_simp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Z)) (g : C(Y, Z)) :
    (HomotopyPullback.compCommHomotopy (HomotopyPullback.fromPullback f g)).toContinuousMap =
      (ContinuousMap.Homotopy.refl
        (f.comp ⟨fun p ↦ p.val.1, continuous_subtype_val.fst⟩)).toContinuousMap := by
  ext ⟨t, p⟩
  change HomotopyPullback.compCommHomotopy (HomotopyPullback.fromPullback f g) (t, p) = f p.val.1
  rw [HomotopyPullback.compCommHomotopy_apply, HomotopyPullback.path_fromPullback]
  rfl

/-- Pointwise evaluation of `HomotopyPullback.compCommHomotopy (HomotopyPullback.fromPullback f g)`
in terms of `f`. -/
@[simp, grind =]
theorem fromPullback_commHomotopy_apply {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Z)) (g : C(Y, Z)) (t : I) (p : { q : X × Y // f q.1 = g q.2 }) :
    HomotopyPullback.compCommHomotopy (HomotopyPullback.fromPullback f g) (t, p) = f p.val.1 := by
  rw [HomotopyPullback.compCommHomotopy_apply, HomotopyPullback.path_fromPullback]
  rfl

/-- Pointwise evaluation of `HomotopyPullback.compCommHomotopy (HomotopyPullback.fromPullback f g)`
in terms of `g`. -/
theorem fromPullback_commHomotopy_apply_right {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Z)) (g : C(Y, Z)) (t : I) (p : { q : X × Y // f q.1 = g q.2 }) :
    HomotopyPullback.compCommHomotopy (HomotopyPullback.fromPullback f g) (t, p) = g p.val.2 :=
  (fromPullback_commHomotopy_apply f g t p).trans p.property

/-- Evaluating `HomotopyPullback.compCommHomotopy Φ` at `w : W` gives the fiber path
`HomotopyPullback.path f g (Φ w)`. -/
@[simp, grind =]
theorem compCommHomotopy_evalAt {W : Type u'} {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Z)} {g : C(Y, Z)} (Φ : C(W, HomotopyPullback f g)) (w : W) (t : I) :
    (HomotopyPullback.compCommHomotopy Φ).evalAt w t = HomotopyPullback.path f g (Φ w) t :=
  HomotopyPullback.compCommHomotopy_apply Φ t w

/-- `evalAt` compatibility for `HomotopyPullback.compCommHomotopy` composed with
`HomotopyPullback.lift`. -/
@[grind =]
theorem compCommHomotopy_lift_evalAt {W : Type u'} {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Z)} {g : C(Y, Z)} (u : C(W, X)) (v : C(W, Y))
    (H : (f.comp u).Homotopy (g.comp v)) (w : W) :
    (HomotopyPullback.compCommHomotopy (HomotopyPullback.lift u v H)).evalAt w = H.evalAt w := by
  rw [HomotopyPullback.compCommHomotopy_lift]
  rfl

/-- Explicit path formula for `HomotopyPullback.congrMap F G p` as the concatenated path
`(F.evalAt p.val.1).symm.trans (γ.trans (G.evalAt p.val.2.1))` (left-associated). -/
theorem path_congrMap_eq {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f₀ f₁ : C(X, Z)} {g₀ g₁ : C(Y, Z)} (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁)
    (p : HomotopyPullback f₀ g₀) :
    HomotopyPullback.path f₁ g₁ (HomotopyPullback.congrMap F G p) =
      (((F.evalAt p.val.1).symm.trans
        (⟨p.val.2.2, p.property.1, p.property.2⟩ : Path (f₀ p.val.1) (g₀ p.val.2.1))).trans
        (G.evalAt p.val.2.1)).toContinuousMap :=
  rfl

/-- Pointwise evaluation of `HomotopyPullback.path f₁ g₁ (HomotopyPullback.congrMap F G p)`. -/
theorem path_congrMap_apply {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f₀ f₁ : C(X, Z)} {g₀ g₁ : C(Y, Z)} (F : f₀.Homotopy f₁) (G : g₀.Homotopy g₁)
    (p : HomotopyPullback f₀ g₀) (t : I) :
    HomotopyPullback.path f₁ g₁ (HomotopyPullback.congrMap F G p) t =
      (((F.evalAt p.val.1).symm.trans
        (⟨p.val.2.2, p.property.1, p.property.2⟩ : Path (f₀ p.val.1) (g₀ p.val.2.1))).trans
        (G.evalAt p.val.2.1)) t :=
  rfl

end CommHomotopyAndCongrMap

section HomotopyGroupInterop

universe u u' u'' v w

/-- Functorial action of continuous maps on `ZerothHomotopy`. -/
def zerothHomotopyMap {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : ZerothHomotopy X → ZerothHomotopy Y :=
  ZerothHomotopy.lift (fun x ↦ ZerothHomotopy.mk (f x))
    (fun _ _ p ↦ ZerothHomotopy.sound (p.map f.continuous))

/-- Evaluation of `zerothHomotopyMap` on `ZerothHomotopy.mk`. -/
@[simp, grind =]
theorem zerothHomotopyMap_mk {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    zerothHomotopyMap f (ZerothHomotopy.mk x) = ZerothHomotopy.mk (f x) :=
  ZerothHomotopy.lift_mk _ _ x

/-- `zerothHomotopyMap` of the identity map is the identity. -/
@[simp]
theorem zerothHomotopyMap_id {X : Type u} [TopologicalSpace X] (c : ZerothHomotopy X) :
    zerothHomotopyMap (ContinuousMap.id X) c = c := by
  induction c using ZerothHomotopy.rec with
  | mk x =>
    rw [zerothHomotopyMap_mk]
    rfl

/-- Functoriality of `zerothHomotopyMap` under composition. -/
@[simp]
theorem zerothHomotopyMap_comp {X : Type u} {Y : Type u'} {Z : Type u''}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (c : ZerothHomotopy X) :
    zerothHomotopyMap (g.comp f) c = zerothHomotopyMap g (zerothHomotopyMap f c) := by
  induction c using ZerothHomotopy.rec with
  | mk x => simp only [zerothHomotopyMap_mk, ContinuousMap.comp_apply]

/-- `zerothHomotopyMap` of a constant map collapses every path component to
`ZerothHomotopy.mk y`. -/
@[simp]
theorem zerothHomotopyMap_const {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] (y : Y) (c : ZerothHomotopy X) :
    zerothHomotopyMap (ContinuousMap.const X y) c = ZerothHomotopy.mk y := by
  induction c using ZerothHomotopy.rec with
  | mk x => simp only [zerothHomotopyMap_mk, ContinuousMap.const_apply]

/-- Homotopic continuous maps induce the same map on `ZerothHomotopy`. -/
theorem zerothHomotopyMap_eq_of_homotopic {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ : C(X, Y)}
    (h : f₀.Homotopic f₁) : zerothHomotopyMap f₀ = zerothHomotopyMap f₁ := by
  ext c
  induction c using ZerothHomotopy.rec with
  | mk x =>
    rcases h with ⟨H⟩
    rw [zerothHomotopyMap_mk, zerothHomotopyMap_mk]
    exact ZerothHomotopy.sound (H.evalAt x)

/-- Agreement of `zerothHomotopyMap` with `Homeomorph.zerothHomotopyCongr`. -/
@[simp]
theorem zerothHomotopyMap_homeomorph {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (c : ZerothHomotopy X) :
    zerothHomotopyMap ⟨e, e.continuous⟩ c = e.zerothHomotopyCongr c := by
  induction c using ZerothHomotopy.rec with
  | mk x =>
    rw [zerothHomotopyMap_mk, Homeomorph.zerothHomotopyCongr_mk]
    rfl

/-- Canonical equivalence between `ZerothHomotopy` of the pointed homotopy pullback over
`x₀ : X` and `FundamentalGroup X x₀`. -/
noncomputable def homotopyPullbackPointZerothEquivFundamentalGroup {X : Type u} [TopologicalSpace X]
    (x₀ : X) :
    ZerothHomotopy (HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) ≃ FundamentalGroup X x₀ :=
  (homotopyPullbackPointEquivLoopSpace x₀).zerothHomotopyCongr.trans
    HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup

/-- Evaluation of `homotopyPullbackPointZerothEquivFundamentalGroup` on `ZerothHomotopy.mk p`. -/
@[simp, grind =]
theorem homotopyPullbackPointZerothEquivFundamentalGroup_mk {X : Type u} [TopologicalSpace X]
    (x₀ : X)
    (p : HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) :
    homotopyPullbackPointZerothEquivFundamentalGroup x₀ (ZerothHomotopy.mk p) =
      FundamentalGroup.fromPath (.mk (homotopyPullbackPointEquivLoopSpace x₀ p)) := by
  rw [homotopyPullbackPointZerothEquivFundamentalGroup, Equiv.trans_apply,
    Homeomorph.zerothHomotopyCongr_mk]
  exact HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_mk _

/-- `homotopyPullbackPointZerothEquivFundamentalGroup` sends the strict-pullback basepoint
component to `1 : FundamentalGroup X x₀`. -/
theorem homotopyPullbackPointZerothEquivFundamentalGroup_fromPullback
    {X : Type u} [TopologicalSpace X] (x₀ : X)
    (p : { q : PUnit.{v + 1} × PUnit.{w + 1} //
      ContinuousMap.const PUnit.{v + 1} x₀ q.1 = ContinuousMap.const PUnit.{w + 1} x₀ q.2 }) :
    homotopyPullbackPointZerothEquivFundamentalGroup x₀
      (ZerothHomotopy.mk (HomotopyPullback.fromPullback _ _ p)) = 1 := by
  rw [homotopyPullbackPointZerothEquivFundamentalGroup_mk,
    homotopyPullbackPointEquivLoopSpace_fromPullback]
  rfl

/-- Inverse evaluation of `homotopyPullbackPointZerothEquivFundamentalGroup` on a path class. -/
@[simp]
theorem homotopyPullbackPointZerothEquivFundamentalGroup_symm_mk
    {X : Type u} [TopologicalSpace X] (x₀ : X) (γ : Ω X x₀) :
    (homotopyPullbackPointZerothEquivFundamentalGroup.{u, v, w} x₀).symm
      (FundamentalGroup.fromPath (.mk γ)) =
      ZerothHomotopy.mk ((homotopyPullbackPointEquivLoopSpace.{u, v, w} x₀).symm γ) := by
  rw [homotopyPullbackPointZerothEquivFundamentalGroup, Equiv.symm_trans_apply,
    HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_symm_mk]
  exact Homeomorph.zerothHomotopyCongr_symm_mk _ γ

/-- Inverse image of `1 : FundamentalGroup X x₀` under
`homotopyPullbackPointZerothEquivFundamentalGroup`. -/
@[simp]
theorem homotopyPullbackPointZerothEquivFundamentalGroup_symm_one
    {X : Type u} [TopologicalSpace X] (x₀ : X) :
    (homotopyPullbackPointZerothEquivFundamentalGroup.{u, v, w} x₀).symm 1 =
      ZerothHomotopy.mk (HomotopyPullback.fromPullback (ContinuousMap.const PUnit.{v + 1} x₀)
        (ContinuousMap.const PUnit.{w + 1} x₀) ⟨(PUnit.unit, PUnit.unit), rfl⟩) := by
  rw [FundamentalGroup.one_def]
  exact (homotopyPullbackPointZerothEquivFundamentalGroup_symm_mk x₀ (Path.refl x₀)).trans
    (congrArg ZerothHomotopy.mk (homotopyPullbackPointEquivLoopSpace_symm_refl x₀))

/-- Naturality of `homotopyPullbackPointZerothEquivFundamentalGroup` with respect to based
continuous maps. -/
theorem homotopyPullbackPointZerothEquivFundamentalGroup_natural
    {X : Type u} {Y : Type u'} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (c : ZerothHomotopy (HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀))) :
    FundamentalGroup.mapOfEq f hf
      (homotopyPullbackPointZerothEquivFundamentalGroup x₀ c) =
      homotopyPullbackPointZerothEquivFundamentalGroup y₀
        (zerothHomotopyMap (homotopyPullbackPointMap f hf) c) := by
  induction c using ZerothHomotopy.rec with
  | mk p =>
    simp [FundamentalGroup.mapOfEq_apply, homotopyPullbackPointEquivLoopSpace_natural]
    congr 1

/-- Equivalence `ZerothHomotopy (Ω X x₀) ≃ HomotopyGroup N X x₀` obtained by composing
`zerothHomotopyLoopSpaceEquivFundamentalGroup`, `pi1MulEquivFundamentalGroup.symm`, and
`congrEquiv e`. -/
noncomputable def zerothHomotopyLoopSpaceEquivCongr {X : Type u} [TopologicalSpace X] {x₀ : X}
    {N : Type u'} (e : Fin 1 ≃ N) :
    ZerothHomotopy (Ω X x₀) ≃ HomotopyGroup N X x₀ :=
  HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup.trans
    (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toEquiv.trans
      (HomotopyGroup.congrEquiv e))

/-- Expansion of `zerothHomotopyLoopSpaceEquivCongr` as a triple composition. -/
theorem zerothHomotopyLoopSpaceEquivCongr_apply {X : Type u} [TopologicalSpace X] {x₀ : X}
    {N : Type u'} [DecidableEq N] (e : Fin 1 ≃ N) (c : ZerothHomotopy (Ω X x₀)) :
    zerothHomotopyLoopSpaceEquivCongr e c =
      HomotopyGroup.congrMulEquiv e
        (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
          (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup c)) := by
  rw [zerothHomotopyLoopSpaceEquivCongr, Equiv.trans_apply, Equiv.trans_apply]
  exact (HomotopyGroup.congrMulEquiv_apply e _).symm

/-- `zerothHomotopyLoopSpaceEquivCongr` sends the constant-loop component to `1`. -/
@[simp]
theorem zerothHomotopyLoopSpaceEquivCongr_mk_refl {X : Type u} [TopologicalSpace X] {x₀ : X}
    {N : Type u'} [DecidableEq N] [Nonempty N] (e : Fin 1 ≃ N) :
    zerothHomotopyLoopSpaceEquivCongr e (ZerothHomotopy.mk (Path.refl x₀)) = 1 := by
  rw [zerothHomotopyLoopSpaceEquivCongr_apply]
  have h0 :
      HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup
        (ZerothHomotopy.mk (Path.refl x₀)) = 1 := by
    change HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup
        (⟦Path.refl x₀⟧ : ZerothHomotopy (Ω X x₀)) = 1
    rw [HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_mk]
    rfl
  rw [h0, map_one, map_one]

/-- Naturality of `HomotopyGroup.congrMulEquiv e ∘ HomotopyGroup.pi1MulEquivFundamentalGroup.symm
∘ HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup` with respect to based continuous
maps `f : C(X, Y)`. -/
theorem zerothLoopHomotopy_congrMulEquiv_natural {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) {N : Type w} [DecidableEq N] (e : Fin 1 ≃ N)
    (c : ZerothHomotopy (Ω X x₀)) :
    HomotopyGroup.map f hf (HomotopyGroup.congrMulEquiv e
      (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
        (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup c))) =
      HomotopyGroup.congrMulEquiv e (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
        (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup
          (zerothHomotopyMap (loopSpaceMap f hf) c))) := by
  induction c using Quotient.ind with
  | _ γ =>
    rw [ContinuousMap.map_congrMulEquiv]
    congr 1
    apply HomotopyGroup.pi1MulEquivFundamentalGroup.injective
    have hmap :
        HomotopyGroup.pi1MulEquivFundamentalGroup
          (HomotopyGroup.map f hf
            (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
              (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup (⟦γ⟧)))) =
          FundamentalGroup.mapOfEq f hf
            (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup (⟦γ⟧)) := by
      change HomotopyGroup.pi1EquivFundamentalGroup (HomotopyGroup.map f hf _) = _
      rw [HomotopyGroup.pi1EquivFundamentalGroup_map]
      congr 1
      exact HomotopyGroup.pi1MulEquivFundamentalGroup.apply_symm_apply _
    change HomotopyGroup.pi1MulEquivFundamentalGroup
        (HomotopyGroup.map f hf
          (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
            (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup (⟦γ⟧)))) =
      HomotopyGroup.pi1MulEquivFundamentalGroup
        (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
          (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup
            (zerothHomotopyMap (loopSpaceMap f hf) (⟦γ⟧))))
    rw [hmap, HomotopyGroup.pi1MulEquivFundamentalGroup.apply_symm_apply]
    have hmk2 :
        zerothHomotopyMap (loopSpaceMap f hf) (⟦γ⟧) =
          (⟦loopSpaceMap f hf γ⟧ : ZerothHomotopy (Ω Y y₀)) :=
      zerothHomotopyMap_mk (loopSpaceMap f hf) γ
    rw [hmk2, HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_mk,
      HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_mk,
      FundamentalGroup.mapOfEq_apply]
    congr 1

/-- Naturality of `zerothHomotopyLoopSpaceEquivCongr` with respect to based continuous maps. -/
theorem zerothHomotopyLoopSpaceEquivCongr_natural {X : Type u} {Y : Type u'}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) {N : Type w} (e : Fin 1 ≃ N)
    (c : ZerothHomotopy (Ω X x₀)) :
    HomotopyGroup.map f hf (zerothHomotopyLoopSpaceEquivCongr e c) =
      zerothHomotopyLoopSpaceEquivCongr e (zerothHomotopyMap (loopSpaceMap f hf) c) := by
  classical
  rw [zerothHomotopyLoopSpaceEquivCongr_apply, zerothHomotopyLoopSpaceEquivCongr_apply]
  exact zerothLoopHomotopy_congrMulEquiv_natural f hf e c

/-- Commutation of `HomotopyGroup.zerothHomotopyEquiv` with `HomotopyGroup.congrEquiv`. -/
theorem zerothHomotopyEquiv_congrEquiv_comm {M : Type v} {N : Type w} {X : Type u}
    [TopologicalSpace X] {x₀ : X} (e : M ≃ N) (c : ZerothHomotopy (Ω^ M X x₀)) :
    HomotopyGroup.congrEquiv e (HomotopyGroup.zerothHomotopyEquiv c) =
      HomotopyGroup.zerothHomotopyEquiv ((GenLoop.congr x₀ e).zerothHomotopyCongr c) := by
  induction c using Quotient.ind with
  | _ p =>
    have h2 :
        (GenLoop.congr x₀ e).zerothHomotopyCongr (ZerothHomotopy.mk p) =
          (⟦GenLoop.congr x₀ e p⟧ : ZerothHomotopy (Ω^ N X x₀)) :=
      Homeomorph.zerothHomotopyCongr_mk (GenLoop.congr x₀ e) p
    change HomotopyGroup.congrEquiv e
        (HomotopyGroup.zerothHomotopyEquiv (⟦p⟧ : ZerothHomotopy (Ω^ M X x₀))) =
      HomotopyGroup.zerothHomotopyEquiv
        ((GenLoop.congr x₀ e).zerothHomotopyCongr (ZerothHomotopy.mk p))
    rw [HomotopyGroup.zerothHomotopyEquiv_mk, HomotopyGroup.congrEquiv_mk, h2,
      HomotopyGroup.zerothHomotopyEquiv_mk]

/-- Inverse commutation of `HomotopyGroup.zerothHomotopyEquiv.symm` with
`HomotopyGroup.congrEquiv`. -/
theorem zerothHomotopyEquiv_symm_congrEquiv_comm {M : Type v} {N : Type w} {X : Type u}
    [TopologicalSpace X] {x₀ : X} (e : M ≃ N) (a : HomotopyGroup M X x₀) :
    (GenLoop.congr x₀ e).zerothHomotopyCongr (HomotopyGroup.zerothHomotopyEquiv.symm a) =
      HomotopyGroup.zerothHomotopyEquiv.symm (HomotopyGroup.congrEquiv e a) := by
  apply HomotopyGroup.zerothHomotopyEquiv.injective
  rw [← zerothHomotopyEquiv_congrEquiv_comm,
    HomotopyGroup.zerothHomotopyEquiv.apply_symm_apply,
    HomotopyGroup.zerothHomotopyEquiv.apply_symm_apply]

/-- Dimension-shifting isomorphism identifying `HomotopyGroup M` of the pointed homotopy pullback
over `x₀ : X` (based at `p₀` satisfying
`hp₀ : homotopyPullbackPointEquivLoopSpace x₀ p₀ = Path.refl x₀`)
with `HomotopyGroup (M ⊕ Fin 1) X x₀`. -/
noncomputable def homotopyPullbackPointHomotopyGroupShiftOfEq {X : Type u} [TopologicalSpace X]
    (M : Type u') [DecidableEq M] [Nonempty M] (x₀ : X)
    {p₀ : HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)}
    (hp₀ : homotopyPullbackPointEquivLoopSpace x₀ p₀ = Path.refl x₀) :
    HomotopyGroup M (HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) p₀ ≃* HomotopyGroup (M ⊕ Fin 1) X x₀ :=
  (HomotopyGroup.homeomorphMulEquivOfEq (homotopyPullbackPointEquivLoopSpace x₀) hp₀).trans
    ((HomotopyGroup.homeomorphMulEquivOfEq (GenLoop.homeomorphOfUnique (Fin 1))
      (GenLoop.homeomorphOfUnique_const (Fin 1))).symm.trans
      HomotopyGroup.loopSpaceMulEquiv)

/-- Evaluation of `homotopyPullbackPointHomotopyGroupShiftOfEq` on a generator `⟦γ⟧`. -/
theorem homotopyPullbackPointHomotopyGroupShiftOfEq_mk {X : Type u} [TopologicalSpace X]
    (M : Type u') [DecidableEq M] [Nonempty M] (x₀ : X)
    {p₀ : HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)}
    (hp₀ : homotopyPullbackPointEquivLoopSpace x₀ p₀ = Path.refl x₀)
    (γ : Ω^ M (HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀)) p₀) :
    homotopyPullbackPointHomotopyGroupShiftOfEq M x₀ hp₀
      (⟦γ⟧ : HomotopyGroup M _ p₀) =
      ⟦GenLoop.genLoopGenLoopEquiv x₀
        (GenLoop.map ⟨(GenLoop.homeomorphOfUnique (Fin 1)).symm,
            (GenLoop.homeomorphOfUnique (Fin 1)).symm.continuous⟩
          (by
            ext s
            simp [GenLoop.homeomorphOfUnique_symm_apply])
          (GenLoop.map ⟨homotopyPullbackPointEquivLoopSpace x₀,
              (homotopyPullbackPointEquivLoopSpace x₀).continuous⟩ hp₀ γ))⟧ := by
  have h1 :
      HomotopyGroup.homeomorphMulEquivOfEq (homotopyPullbackPointEquivLoopSpace x₀) hp₀
          (⟦γ⟧ : HomotopyGroup M _ p₀) =
        ⟦GenLoop.map ⟨homotopyPullbackPointEquivLoopSpace x₀,
            (homotopyPullbackPointEquivLoopSpace x₀).continuous⟩ hp₀ γ⟧ :=
    (HomotopyGroup.homeomorphMulEquivOfEq_apply _ _ _).trans (HomotopyGroup.map_mk _ _ γ)
  have h2 :
      (HomotopyGroup.homeomorphMulEquivOfEq (GenLoop.homeomorphOfUnique (Fin 1))
          (GenLoop.homeomorphOfUnique_const (Fin 1))).symm
          (HomotopyGroup.homeomorphMulEquivOfEq (homotopyPullbackPointEquivLoopSpace x₀) hp₀
            (⟦γ⟧ : HomotopyGroup M _ p₀)) =
        ⟦GenLoop.map ⟨(GenLoop.homeomorphOfUnique (Fin 1)).symm,
            (GenLoop.homeomorphOfUnique (Fin 1)).symm.continuous⟩
            ((GenLoop.homeomorphOfUnique (Fin 1)).symm_apply_eq.mpr
              (GenLoop.homeomorphOfUnique_const (Fin 1)).symm)
            (GenLoop.map ⟨homotopyPullbackPointEquivLoopSpace x₀,
              (homotopyPullbackPointEquivLoopSpace x₀).continuous⟩ hp₀ γ)⟧ :=
    (congrArg _ h1).trans <|
      (HomotopyGroup.homeomorphMulEquivOfEq_symm_apply _ _ _).trans (HomotopyGroup.map_mk _ _ _)
  exact (congrArg (fun a ↦ HomotopyGroup.loopSpaceMulEquiv a) h2).trans
    (HomotopyGroup.loopSpaceMulEquiv_mk _)

/-- Canonical dimension-shifting isomorphism `HomotopyGroup M (HomotopyPullback (const PUnit x₀)
(const PUnit x₀)) p₀ ≃* HomotopyGroup (M ⊕ Fin 1) X x₀` at the strict-pullback basepoint. -/
noncomputable def homotopyPullbackPointHomotopyGroupShift {X : Type u} [TopologicalSpace X]
    (M : Type u') [DecidableEq M] [Nonempty M] (x₀ : X) :
    HomotopyGroup M (HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀))
      (HomotopyPullback.fromPullback (ContinuousMap.const PUnit.{v + 1} x₀)
        (ContinuousMap.const PUnit.{w + 1} x₀) ⟨(PUnit.unit, PUnit.unit), rfl⟩) ≃*
      HomotopyGroup (M ⊕ Fin 1) X x₀ :=
  homotopyPullbackPointHomotopyGroupShiftOfEq M x₀
    (homotopyPullbackPointEquivLoopSpace_fromPullback.{u, v, w} x₀
      ⟨(PUnit.unit, PUnit.unit), rfl⟩)

/-- Naturality of `homotopyPullbackPointHomotopyGroupShift` with respect to based continuous
maps `f : C(X, Y)`. -/
theorem homotopyPullbackPointHomotopyGroupShift_natural {X : Type u} {Y : Type u''}
    [TopologicalSpace X] [TopologicalSpace Y] (M : Type u') [DecidableEq M] [Nonempty M]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (a : HomotopyGroup M (HomotopyPullback (ContinuousMap.const PUnit.{v + 1} x₀)
      (ContinuousMap.const PUnit.{w + 1} x₀))
      (HomotopyPullback.fromPullback (ContinuousMap.const PUnit.{v + 1} x₀)
        (ContinuousMap.const PUnit.{w + 1} x₀) ⟨(PUnit.unit, PUnit.unit), rfl⟩)) :
    HomotopyGroup.map f hf (homotopyPullbackPointHomotopyGroupShift M x₀ a) =
      homotopyPullbackPointHomotopyGroupShift M y₀
        (HomotopyGroup.map (homotopyPullbackPointMap f hf)
          (homotopyPullbackPointMap_fromPullback f hf ⟨(PUnit.unit, PUnit.unit), rfl⟩) a) := by
  induction a using Quotient.ind with
  | _ γ =>
    change HomotopyGroup.map f hf (homotopyPullbackPointHomotopyGroupShift M x₀
        (⟦γ⟧ : HomotopyGroup M _ _)) =
      homotopyPullbackPointHomotopyGroupShift M y₀
        (HomotopyGroup.map (homotopyPullbackPointMap f hf) _ (⟦γ⟧ : HomotopyGroup M _ _))
    dsimp only [homotopyPullbackPointHomotopyGroupShift]
    rw [homotopyPullbackPointHomotopyGroupShiftOfEq_mk, HomotopyGroup.map_mk,
      HomotopyGroup.map_mk, homotopyPullbackPointHomotopyGroupShiftOfEq_mk]
    congr 1
    apply GenLoop.ext
    intro t
    simp only [GenLoop.map_apply, GenLoop.genLoopGenLoopEquiv_apply, ContinuousMap.coe_mk,
      GenLoop.homeomorphOfUnique_symm_apply]
    exact congrArg (fun p : Ω Y y₀ ↦ p (t (Sum.inr default)))
      (homotopyPullbackPointEquivLoopSpace_natural f hf (γ fun m ↦ t (Sum.inl m))).symm

end HomotopyGroupInterop

section VectorBundleOrientationCompat

universe u v w uF uE uι uW

/-- Pulling back the canonical orientation on a trivial real vector bundle evaluates at every
point `x : X` to the fiber orientation `o`. -/
theorem vectorBundleOrientation_trivial_pullback {X : Type u} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Z] {F : Type uF}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type uι}
    (f : C(X, Z)) (o : Orientation ℝ F ι) (x : X) :
    (TauCeti.VectorBundleOrientation.trivial Z o).pullback f x = o := by
  rw [TauCeti.VectorBundleOrientation.pullback_apply,
    TauCeti.VectorBundleOrientation.trivial_apply]

/-- Pulling back the canonical orientation on a trivial real vector bundle agrees pointwise
with `TauCeti.VectorBundleOrientation.trivial X o`. -/
theorem vectorBundleOrientation_trivial_pullback_apply {X : Type u} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Z] {F : Type uF}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type uι}
    (f : C(X, Z)) (o : Orientation ℝ F ι) (x : X) :
    (TauCeti.VectorBundleOrientation.trivial Z o).pullback f x =
      TauCeti.VectorBundleOrientation.trivial X o x := by
  rw [vectorBundleOrientation_trivial_pullback, TauCeti.VectorBundleOrientation.trivial_apply]

/-- Global coherence of orientations on `Bundle.Trivial Z F` pulled back along
`HomotopyPullback.fst f g` and `HomotopyPullback.snd f g`. -/
theorem vectorBundleOrientation_homotopyPullback_trivial_compat
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Z)} {g : C(Y, Z)} {F : Type uF}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type uι}
    (o : TauCeti.VectorBundleOrientation F (Bundle.Trivial Z F) ι)
    (p : HomotopyPullback f g) :
    (o.pullback f).pullback (HomotopyPullback.fst f g) p =
      (o.pullback g).pullback (HomotopyPullback.snd f g) p := by
  let γ := HomotopyPullback.path f g p
  let o₀ : Orientation ℝ F ι := o (γ 0)
  let U : Set Z := { z | o z = o₀ }
  have hU_open : IsOpen U := by
    simpa [U, TauCeti.VectorBundleOrientation.trivial_apply] using
      TauCeti.VectorBundleOrientation.isOpen_setOf_eq o
        (TauCeti.VectorBundleOrientation.trivial Z o₀)
  have hU_compl_open : IsOpen Uᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    refine ⟨{ w | o w = o z }, ?_, ?_, rfl⟩
    · intro w hw hwo
      exact hz (hw.symm.trans hwo)
    · simpa [TauCeti.VectorBundleOrientation.trivial_apply] using
        TauCeti.VectorBundleOrientation.isOpen_setOf_eq o
          (TauCeti.VectorBundleOrientation.trivial Z (o z))
  have hclopen : IsClopen (γ ⁻¹' U) :=
    ⟨isOpen_compl_iff.mp
      (by simpa only [Set.preimage_compl] using hU_compl_open.preimage γ.continuous),
      hU_open.preimage γ.continuous⟩
  have huniv : γ ⁻¹' U = Set.univ := hclopen.eq_univ ⟨0, rfl⟩
  have h1 : (1 : I) ∈ γ ⁻¹' U := by
    rw [huniv]
    trivial
  have heq : o (γ 1) = o (γ 0) := h1
  dsimp only [γ] at heq
  rw [HomotopyPullback.path_apply_one, HomotopyPullback.path_apply_zero] at heq
  simp only [TauCeti.VectorBundleOrientation.pullback_apply]
  exact heq.symm

/-- Coherence of `TauCeti.VectorBundleOrientation` across `HomotopyPullback.fst f g` and
`HomotopyPullback.snd f g` in any linear atlas trivialization containing the connecting path. -/
theorem vectorBundleOrientation_homotopyPullback_compat
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Z)} {g : C(Y, Z)} {F : Type uF}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Z → Type uE} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ z, TopologicalSpace (E z)] [∀ z, AddCommGroup (E z)]
    [∀ z, Module ℝ (E z)] [FiberBundle F E] [VectorBundle ℝ F E]
    {ι : Type uι} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ F)
    (o : TauCeti.VectorBundleOrientation F E ι) (p : HomotopyPullback f g)
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → Z))
    [e.IsLinear ℝ] [MemTrivializationAtlas e]
    (hpath : ∀ t : I, HomotopyPullback.path f g p t ∈ e.baseSet) :
    e.mapOrientation ι (by rw [← HomotopyPullback.path_apply_zero]; exact hpath 0)
      ((o.pullback f).pullback (HomotopyPullback.fst f g) p) =
    e.mapOrientation ι (by rw [← HomotopyPullback.path_apply_one]; exact hpath 1)
      ((o.pullback g).pullback (HomotopyPullback.snd f g) p) := by
  have hs : IsPreconnected (Set.range (HomotopyPullback.path f g p)) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image _ (HomotopyPullback.path f g p).continuous.continuousOn
  have hse : Set.range (HomotopyPullback.path f g p) ⊆ e.baseSet := by
    rintro _ ⟨t, rfl⟩
    exact hpath t
  have hx : f (HomotopyPullback.fst f g p) ∈ Set.range (HomotopyPullback.path f g p) :=
    ⟨0, HomotopyPullback.path_apply_zero f g p⟩
  have hy : g (HomotopyPullback.snd f g p) ∈ Set.range (HomotopyPullback.path f g p) :=
    ⟨1, HomotopyPullback.path_apply_one f g p⟩
  simpa [TauCeti.VectorBundleOrientation.pullback_apply] using
    TauCeti.VectorBundleOrientation.mapOrientation_eq_of_isPreconnected hι o e hs hse hx hy

/-- Chart-level pullback coherence reading the two iterated pullback orientations in the pulled-back
trivializations `((e.pullback f).pullback (HomotopyPullback.fst f g))` and
`((e.pullback g).pullback (HomotopyPullback.snd f g))`. -/
theorem vectorBundleOrientation_homotopyPullback_chart_compat
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Z)} {g : C(Y, Z)} {F : Type uF}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Z → Type uE} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ z, TopologicalSpace (E z)] [∀ z, AddCommGroup (E z)]
    [∀ z, Module ℝ (E z)] [FiberBundle F E] [VectorBundle ℝ F E]
    {ι : Type uι} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ F)
    (o : TauCeti.VectorBundleOrientation F E ι) (p : HomotopyPullback f g)
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → Z))
    [e.IsLinear ℝ] [MemTrivializationAtlas e]
    (hpath : ∀ t : I, HomotopyPullback.path f g p t ∈ e.baseSet) :
    ((e.pullback f).pullback (HomotopyPullback.fst f g)).mapOrientation ι
      (by
        simp only [Bundle.Trivialization.pullback_baseSet, Set.mem_preimage,
          ← HomotopyPullback.path_apply_zero]
        exact hpath 0)
      ((o.pullback f).pullback (HomotopyPullback.fst f g) p) =
    ((e.pullback g).pullback (HomotopyPullback.snd f g)).mapOrientation ι
      (by
        simp only [Bundle.Trivialization.pullback_baseSet, Set.mem_preimage,
          ← HomotopyPullback.path_apply_one]
        exact hpath 1)
      ((o.pullback g).pullback (HomotopyPullback.snd f g) p) := by
  have hL1 := Bundle.Trivialization.mapOrientation_pullback (e.pullback f)
    (HomotopyPullback.fst f g)
    (by
      simp only [Bundle.Trivialization.pullback_baseSet, Set.mem_preimage,
        ← HomotopyPullback.path_apply_zero]
      exact hpath 0)
    ((o.pullback f).pullback (HomotopyPullback.fst f g) p)
  have hL2 := Bundle.Trivialization.mapOrientation_pullback e f
    (by
      simp only [Bundle.Trivialization.pullback_baseSet, Set.mem_preimage,
        ← HomotopyPullback.path_apply_zero]
      exact hpath 0)
    ((o.pullback f).pullback (HomotopyPullback.fst f g) p)
  have hR1 := Bundle.Trivialization.mapOrientation_pullback (e.pullback g)
    (HomotopyPullback.snd f g)
    (by
      simp only [Bundle.Trivialization.pullback_baseSet, Set.mem_preimage,
        ← HomotopyPullback.path_apply_one]
      exact hpath 1)
    ((o.pullback g).pullback (HomotopyPullback.snd f g) p)
  have hR2 := Bundle.Trivialization.mapOrientation_pullback e g
    (by
      simp only [Bundle.Trivialization.pullback_baseSet, Set.mem_preimage,
        ← HomotopyPullback.path_apply_one]
      exact hpath 1)
    ((o.pullback g).pullback (HomotopyPullback.snd f g) p)
  exact hL1.trans (hL2.trans ((vectorBundleOrientation_homotopyPullback_compat hι o p e hpath).trans
    (hR1.trans hR2).symm))

/-- Orientation coherence along `HomotopyPullback.commHomotopy f g` at a point
`p : HomotopyPullback f g`. -/
theorem vectorBundleOrientation_commHomotopy_compat
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Z)} {g : C(Y, Z)} {F : Type uF}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Z → Type uE} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ z, TopologicalSpace (E z)] [∀ z, AddCommGroup (E z)]
    [∀ z, Module ℝ (E z)] [FiberBundle F E] [VectorBundle ℝ F E]
    {ι : Type uι} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ F)
    (o : TauCeti.VectorBundleOrientation F E ι) (p : HomotopyPullback f g)
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → Z))
    [e.IsLinear ℝ] [MemTrivializationAtlas e]
    (hH : ∀ t : I, HomotopyPullback.commHomotopy f g (t, p) ∈ e.baseSet) :
    e.mapOrientation ι
      (by
        simp only [← ContinuousMap.comp_apply,
          ← (HomotopyPullback.commHomotopy f g).apply_zero p]
        exact hH 0)
      ((o.pullback f).pullback (HomotopyPullback.fst f g) p) =
    e.mapOrientation ι
      (by
        simp only [← ContinuousMap.comp_apply,
          ← (HomotopyPullback.commHomotopy f g).apply_one p]
        exact hH 1)
      ((o.pullback g).pullback (HomotopyPullback.snd f g) p) :=
  vectorBundleOrientation_homotopyPullback_compat hι o p e fun t ↦ hH t

/-- Orientation coherence along `HomotopyPullback.compCommHomotopy Φ` for any test map
`Φ : C(W, HomotopyPullback f g)`. -/
theorem vectorBundleOrientation_homotopyPullback_commHomotopy_compat
    {W : Type uW} {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Z)} {g : C(Y, Z)} {F : Type uF}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Z → Type uE} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ z, TopologicalSpace (E z)] [∀ z, AddCommGroup (E z)]
    [∀ z, Module ℝ (E z)] [FiberBundle F E] [VectorBundle ℝ F E]
    {ι : Type uι} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ F)
    (o : TauCeti.VectorBundleOrientation F E ι)
    (Φ : C(W, HomotopyPullback f g)) (w : W)
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → Z))
    [e.IsLinear ℝ] [MemTrivializationAtlas e]
    (hH : ∀ t : I, HomotopyPullback.compCommHomotopy Φ (t, w) ∈ e.baseSet) :
    e.mapOrientation ι
      (by
        simp only [ContinuousMap.comp_apply, ← HomotopyPullback.path_apply_zero,
          ← HomotopyPullback.compCommHomotopy_apply]
        exact hH 0)
      ((o.pullback f).pullback ((HomotopyPullback.fst f g).comp Φ) w) =
    e.mapOrientation ι
      (by
        simp only [ContinuousMap.comp_apply, ← HomotopyPullback.path_apply_one,
          ← HomotopyPullback.compCommHomotopy_apply]
        exact hH 1)
      ((o.pullback g).pullback ((HomotopyPullback.snd f g).comp Φ) w) := by
  have hpath : ∀ t : I, HomotopyPullback.path f g (Φ w) t ∈ e.baseSet := fun t ↦ hH t
  have hcompat := vectorBundleOrientation_homotopyPullback_compat hι o (Φ w) e hpath
  simp only [TauCeti.VectorBundleOrientation.pullback_apply, ContinuousMap.comp_apply]
    at hcompat ⊢
  exact hcompat

/-- Orientation coherence for `HomotopyPullback.lift u v H` along a homotopy
`H : (f.comp u).Homotopy (g.comp v)`. -/
theorem vectorBundleOrientation_homotopyPullback_lift_compat
    {W : Type uW} {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Z)} {g : C(Y, Z)} {F : Type uF}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Z → Type uE} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ z, TopologicalSpace (E z)] [∀ z, AddCommGroup (E z)]
    [∀ z, Module ℝ (E z)] [FiberBundle F E] [VectorBundle ℝ F E]
    {ι : Type uι} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ F)
    (o : TauCeti.VectorBundleOrientation F E ι)
    (u : C(W, X)) (v : C(W, Y)) (H : (f.comp u).Homotopy (g.comp v)) (w : W)
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → Z))
    [e.IsLinear ℝ] [MemTrivializationAtlas e]
    (hH : ∀ t : I, H (t, w) ∈ e.baseSet) :
    e.mapOrientation ι
      (by simp only [← ContinuousMap.comp_apply, ← H.apply_zero w]; exact hH 0)
      ((o.pullback f).pullback u w) =
    e.mapOrientation ι
      (by simp only [← ContinuousMap.comp_apply, ← H.apply_one w]; exact hH 1)
      ((o.pullback g).pullback v w) := by
  have hcomm := vectorBundleOrientation_homotopyPullback_commHomotopy_compat
    hι o (HomotopyPullback.lift u v H) w e (fun t ↦ by
      rw [HomotopyPullback.compCommHomotopy_lift]
      exact hH t)
  exact hcomm

/-- Orientation coherence on strict pullback points via `HomotopyPullback.fromPullback`. -/
theorem vectorBundleOrientation_fromPullback_compat
    {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Z)} {g : C(Y, Z)} {F : Type uF}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Z → Type uE} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ z, TopologicalSpace (E z)] [∀ z, AddCommGroup (E z)]
    [∀ z, Module ℝ (E z)] [FiberBundle F E] [VectorBundle ℝ F E]
    {ι : Type uι} [Fintype ι] (hι : Fintype.card ι = Module.finrank ℝ F)
    (o : TauCeti.VectorBundleOrientation F E ι)
    (p : { q : X × Y // f q.1 = g q.2 })
    (e : Bundle.Trivialization F (Bundle.TotalSpace.proj : Bundle.TotalSpace F E → Z))
    [e.IsLinear ℝ] [MemTrivializationAtlas e] (hp : f p.val.1 ∈ e.baseSet) :
    e.mapOrientation ι
      (by simp only [HomotopyPullback.fst_fromPullback]; exact hp)
      ((o.pullback f).pullback (HomotopyPullback.fst f g)
        (HomotopyPullback.fromPullback f g p)) =
    e.mapOrientation ι
      (by simp only [HomotopyPullback.snd_fromPullback, ← p.property]; exact hp)
      ((o.pullback g).pullback (HomotopyPullback.snd f g)
        (HomotopyPullback.fromPullback f g p)) :=
  vectorBundleOrientation_homotopyPullback_compat hι o (HomotopyPullback.fromPullback f g p) e
    (fun t ↦ by simp only [HomotopyPullback.path_fromPullback, ContinuousMap.const_apply]; exact hp)

end VectorBundleOrientationCompat

section UnitAddCircleApplications

universe v w

/-- Standard winding-number-one loop `t ↦ (t : UnitAddCircle)` in `Ω UnitAddCircle 0`. -/
@[expose]
def unitAddCircleWindingOneLoop : Ω UnitAddCircle (0 : UnitAddCircle) where
  toContinuousMap :=
    ⟨fun t ↦ ((t : ℝ) : UnitAddCircle),
      (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val⟩
  source' := by simp
  target' := by simp [AddCircle.coe_period]

/-- Pointwise formula for `unitAddCircleWindingOneLoop`. -/
@[simp]
theorem unitAddCircleWindingOneLoop_apply (t : I) :
    unitAddCircleWindingOneLoop t = ((t : ℝ) : UnitAddCircle) :=
  rfl

private theorem fundamentalGroup_unitAddCircleWindingOneLoop_eq :
    AddCircle.fundamentalGroupMulEquivZero (1 : ℝ) one_ne_zero
      (FundamentalGroup.fromPath (.mk unitAddCircleWindingOneLoop)) = Multiplicative.ofAdd 1 := by
  rw [AddCircle.fundamentalGroupMulEquivZero_apply_eq_iff]
  let Γ : C(I, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hmono :
      ((hcov.monodromy (.mk unitAddCircleWindingOneLoop) ⟨(0 : ℝ), by simp⟩ :
        ((↑) : ℝ → UnitAddCircle) ⁻¹' {0}) : ℝ) = 1 :=
    hcov.monodromy_eq_apply_one (Γ := Γ) (by ext t; rfl) (by simp [Γ])
  rw [hmono]
  simp

/-- The winding-number-one loop on `UnitAddCircle` represents a nontrivial element of
`FundamentalGroup UnitAddCircle 0`. -/
theorem fundamentalGroup_unitAddCircleWindingOneLoop_ne_one :
    FundamentalGroup.fromPath (.mk unitAddCircleWindingOneLoop) ≠ 1 := by
  intro h
  have h1 := congrArg (AddCircle.fundamentalGroupMulEquivZero (1 : ℝ) one_ne_zero) h
  rw [fundamentalGroup_unitAddCircleWindingOneLoop_eq,
    (AddCircle.fundamentalGroupMulEquivZero (1 : ℝ) one_ne_zero).map_one] at h1
  have h2 : (1 : ℤ) = 0 := congrArg Multiplicative.toAdd h1
  exact one_ne_zero h2

private theorem exists_nontrivial_homotopyPullback_zerothHomotopy_unitAddCircle :
    ∃ p₀ p₁ : HomotopyPullback (ContinuousMap.const PUnit.{v + 1} (0 : UnitAddCircle))
      (ContinuousMap.const PUnit.{w + 1} (0 : UnitAddCircle)),
      homotopyPullbackPointEquivLoopSpace (0 : UnitAddCircle) p₀ = Path.refl 0 ∧
      (∀ t : I, homotopyPullbackPointEquivLoopSpace (0 : UnitAddCircle) p₁ t =
        ((t : ℝ) : UnitAddCircle)) ∧
      ZerothHomotopy.mk p₀ ≠ ZerothHomotopy.mk p₁ := by
  refine ⟨(homotopyPullbackPointEquivLoopSpace (0 : UnitAddCircle)).symm (Path.refl 0),
    (homotopyPullbackPointEquivLoopSpace (0 : UnitAddCircle)).symm
      unitAddCircleWindingOneLoop,
    (homotopyPullbackPointEquivLoopSpace (0 : UnitAddCircle)).apply_symm_apply _, ?_, ?_⟩
  · intro t
    simp [Homeomorph.apply_symm_apply]
  · intro h
    have hfg := congrArg (homotopyPullbackPointZerothEquivFundamentalGroup (0 : UnitAddCircle)) h
    rw [homotopyPullbackPointZerothEquivFundamentalGroup_mk,
      homotopyPullbackPointZerothEquivFundamentalGroup_mk] at hfg
    simp only [Homeomorph.apply_symm_apply] at hfg
    change (1 : FundamentalGroup UnitAddCircle 0) =
      FundamentalGroup.fromPath (.mk unitAddCircleWindingOneLoop) at hfg
    exact fundamentalGroup_unitAddCircleWindingOneLoop_ne_one hfg.symm

/-- `ZerothHomotopy` of the pointed homotopy pullback over `UnitAddCircle` is `Nontrivial`. -/
theorem nontrivial_homotopyPullback_zerothHomotopy_unitAddCircle :
    Nontrivial (ZerothHomotopy (HomotopyPullback
      (ContinuousMap.const PUnit.{v + 1} (0 : UnitAddCircle))
      (ContinuousMap.const PUnit.{w + 1} (0 : UnitAddCircle)))) := by
  rcases exists_nontrivial_homotopyPullback_zerothHomotopy_unitAddCircle.{v, w} with
    ⟨p₀, p₁, _, _, hne⟩
  exact ⟨⟨ZerothHomotopy.mk p₀, ZerothHomotopy.mk p₁, hne⟩⟩

example :
    ∃ o : TauCeti.VectorBundleOrientation (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) (Fin 2),
      o ≠ -o ∧
      (let f : C(PUnit.{v + 1}, UnitAddCircle) := ContinuousMap.const PUnit.{v + 1} 0
       let g : C(PUnit.{w + 1}, UnitAddCircle) := ContinuousMap.const PUnit.{w + 1} 0
       (o.pullback f).pullback (HomotopyPullback.fst f g) ≠
         -(o.pullback f).pullback (HomotopyPullback.fst f g) ∧
       (∀ p : HomotopyPullback f g,
         (o.pullback f).pullback (HomotopyPullback.fst f g) p =
           (o.pullback g).pullback (HomotopyPullback.snd f g) p) ∧
       ∀ p : HomotopyPullback f g,
         (Bundle.Trivial.trivialization UnitAddCircle (EuclideanSpace ℝ (Fin 2))).mapOrientation
           (Fin 2) (Set.mem_univ (f (HomotopyPullback.fst f g p)))
           ((o.pullback f).pullback (HomotopyPullback.fst f g) p) =
         (Bundle.Trivial.trivialization UnitAddCircle (EuclideanSpace ℝ (Fin 2))).mapOrientation
           (Fin 2) (Set.mem_univ (g (HomotopyPullback.snd f g p)))
           ((o.pullback g).pullback (HomotopyPullback.snd f g) p)) := by
  let o : TauCeti.VectorBundleOrientation (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) (Fin 2) :=
    TauCeti.VectorBundleOrientation.trivial UnitAddCircle
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  refine ⟨o, TauCeti.VectorBundleOrientation.ne_neg o, ?_⟩
  let f : C(PUnit.{v + 1}, UnitAddCircle) := ContinuousMap.const PUnit.{v + 1} 0
  let g : C(PUnit.{w + 1}, UnitAddCircle) := ContinuousMap.const PUnit.{w + 1} 0
  have : Nonempty (HomotopyPullback f g) :=
    ⟨HomotopyPullback.fromPullback f g ⟨(PUnit.unit, PUnit.unit), rfl⟩⟩
  refine ⟨TauCeti.VectorBundleOrientation.ne_neg _,
    fun p ↦ vectorBundleOrientation_homotopyPullback_trivial_compat o p, ?_⟩
  intro p
  let e := trivializationAt (EuclideanSpace ℝ (Fin 2))
    (Bundle.Trivial UnitAddCircle (EuclideanSpace ℝ (Fin 2))) (0 : UnitAddCircle)
  have hcard : Fintype.card (Fin 2) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    simp
  exact vectorBundleOrientation_homotopyPullback_compat hcard o p e
    (fun _ ↦ Set.mem_univ _)

end UnitAddCircleApplications

end PaperLib.Topology.LoopCechGroupoidInterop
