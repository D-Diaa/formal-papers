module

public import PaperLib.AlgebraicTopology.Homotopy.ReducedSuspensionAdjunction
public import TauCeti.Topology.PathSpace.Moore.Comparison.FreeLoop
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FreeLoop
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.Hurewicz
public import TauCeti.AlgebraicTopology.Homotopy.LoopSpace.FirstHomology
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import PaperLib.AlgebraicTopology.Homotopy.PointedHomotopySet
import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Exactness
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.PathSpace.Moore.Comparison.Trans
import TauCeti.Topology.PathSpace.Moore.Comparison.FundamentalGroup
import TauCeti.Topology.MappingSpace.Sphere.Moore
import TauCeti.Topology.Homotopy.SerreFibration.Section
import TauCeti.Topology.PathSpace.Loop
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Moore Loop Spaces, Free Loops, and Reduced Suspension Interoperability

This module bridges the reduced-suspension / loop adjunction infrastructure on CW complexes
with based and free Moore loop spaces, singular homology Hurewicz isomorphisms, first-homology
(`H₁`) loop-space identifications, and the split exact sequence on homotopy groups of the
contractible component of the free loop space.

## Main Results

- `reducedSuspensionBoolHomeomorphCircle`: canonical homeomorphism `Σ Bool ≃ₜ Circle`.
- `basedCircleSuspensionCurryMulEquiv`, `basedCircle_suspensionCurry_mulEquiv`: `MulEquiv` on
  `π_{m+1}` induced by the reduced suspension adjunction `Σ Bool ⊣ Ω`, matching
  `TauCeti.basedMapCircleHomotopyGroupMulEquiv`.
- `suspensionAdjunction_pathLoopHurewicz_compat`: natural compatibility diagram unifying the
  Hurewicz equivalences on `BasedMap (ReducedSuspension Bool false) X (basepoint false) x`,
  `LoopSpace X x`, and `MooreLoopSpace X x`.
- `mooreDoubleLoop_firstHomology_comm`: commuting `H₁` diagram for `MooreLoopSpace (MooreLoopSpace
  X x) 1` and `LoopSpace (LoopSpace X x) (Path.refl x)` together with strict associativity and
  naturality.
- `freeLoop_contractibleComponent_exact`: split short exact sequence and unique product
  factorization on `π_{m+1}` of the contractible free-loop component, together with Moore
  comparison and basepoint-change transport.
- `compactImage_basedLoop_factorization`: compact-image lifting, compact-open factorization,
  and topological embedding of `BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀` into
  `C(I × X, Z)`.

All results are proved under standard Lean axioms.
-/

namespace PaperLib.AlgebraicTopology.MooreLoopSuspensionInterop

open scoped Topology unitInterval
open Topology TauCeti

public section

section ReducedSuspensionCircle

private noncomputable def reducedSuspensionBoolToCircle :
    C(TauCeti.ReducedSuspension Bool false, Circle) :=
  TauCeti.ReducedSuspension.lift
    ⟨fun p : I × Bool => cond p.2 (TauCeti.unitToCircle p.1) (1 : Circle),
      continuous_iff_continuousAt.2 fun ⟨t, b⟩ => by
        cases b
        · have heq :
              (fun p : I × Bool => cond p.2 (TauCeti.unitToCircle p.1) (1 : Circle)) =ᶠ[𝓝
                  (t, false)]
                fun _ => (1 : Circle) := by
            filter_upwards [continuousAt_snd.preimage_mem_nhds
              ((isOpen_discrete {false}).mem_nhds rfl)] with p hp
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
            simp [hp]
          exact continuousAt_const.congr heq.symm
        · have heq :
              (fun p : I × Bool => cond p.2 (TauCeti.unitToCircle p.1) (1 : Circle)) =ᶠ[𝓝
                  (t, true)]
                fun p : I × Bool => TauCeti.unitToCircle p.1 := by
            filter_upwards [continuousAt_snd.preimage_mem_nhds
              ((isOpen_discrete {true}).mem_nhds rfl)] with p hp
            simp only [Set.mem_preimage, Set.mem_singleton_iff] at hp
            simp [hp]
          exact (TauCeti.unitToCircle.continuous.comp continuous_fst).continuousAt.congr heq.symm⟩
    1
    (fun b => by cases b <;> simp [TauCeti.unitToCircle_zero])
    (fun b => by cases b <;> simp [TauCeti.unitToCircle_one])
    (fun _ => rfl)

private noncomputable def circleToReducedSuspensionBoolPath :
    Path (TauCeti.ReducedSuspension.basepoint false)
      (TauCeti.ReducedSuspension.basepoint false) where
  toFun t := TauCeti.ReducedSuspension.mk false (t, true)
  continuous_toFun :=
    (TauCeti.ReducedSuspension.mk false).continuous.comp
      (Continuous.prodMk continuous_id continuous_const)
  source' := TauCeti.ReducedSuspension.mk_zero false true
  target' := TauCeti.ReducedSuspension.mk_one false true

/-- Canonical homeomorphism identifying the reduced suspension of `Bool` (based at `false`)
with `Circle` (based at `1`). -/
noncomputable def reducedSuspensionBoolHomeomorphCircle :
    TauCeti.ReducedSuspension Bool false ≃ₜ Circle where
  toFun := reducedSuspensionBoolToCircle
  invFun := circleToReducedSuspensionBoolPath.toCircle
  left_inv s := by
    induction s using TauCeti.ReducedSuspension.ind with
    | hmk p =>
      rcases p with ⟨t, b⟩
      cases b
      · rw [reducedSuspensionBoolToCircle, TauCeti.ReducedSuspension.lift_mk]
        simp [Path.toCircle_one, TauCeti.ReducedSuspension.mk_basepoint]
      · rw [reducedSuspensionBoolToCircle, TauCeti.ReducedSuspension.lift_mk]
        simp only [ContinuousMap.coe_mk, Bool.cond_true]
        exact Path.toCircle_unitToCircle circleToReducedSuspensionBoolPath t
  right_inv z := by
    obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z
    rw [Path.toCircle_unitToCircle]
    change reducedSuspensionBoolToCircle (TauCeti.ReducedSuspension.mk false (t, true)) =
      TauCeti.unitToCircle t
    rw [reducedSuspensionBoolToCircle, TauCeti.ReducedSuspension.lift_mk]
    simp
  continuous_toFun := reducedSuspensionBoolToCircle.continuous
  continuous_invFun := circleToReducedSuspensionBoolPath.toCircle.continuous

@[simp]
theorem reducedSuspensionBoolHomeomorphCircle_mk_true (t : I) :
    reducedSuspensionBoolHomeomorphCircle (TauCeti.ReducedSuspension.mk false (t, true)) =
      TauCeti.unitToCircle t := by
  change reducedSuspensionBoolToCircle (TauCeti.ReducedSuspension.mk false (t, true)) =
    TauCeti.unitToCircle t
  rw [reducedSuspensionBoolToCircle, TauCeti.ReducedSuspension.lift_mk]
  simp

@[simp]
theorem reducedSuspensionBoolHomeomorphCircle_basepoint :
    reducedSuspensionBoolHomeomorphCircle (TauCeti.ReducedSuspension.basepoint false) = 1 := by
  change reducedSuspensionBoolToCircle (TauCeti.ReducedSuspension.basepoint false) = 1
  rw [reducedSuspensionBoolToCircle, TauCeti.ReducedSuspension.lift_basepoint]

@[simp]
theorem reducedSuspensionBoolHomeomorphCircle_symm_unitToCircle (t : I) :
    reducedSuspensionBoolHomeomorphCircle.symm (TauCeti.unitToCircle t) =
      TauCeti.ReducedSuspension.mk false (t, true) := by
  change circleToReducedSuspensionBoolPath.toCircle (TauCeti.unitToCircle t) =
    TauCeti.ReducedSuspension.mk false (t, true)
  exact Path.toCircle_unitToCircle circleToReducedSuspensionBoolPath t

@[simp]
theorem reducedSuspensionBoolHomeomorphCircle_symm_one :
    reducedSuspensionBoolHomeomorphCircle.symm 1 =
      TauCeti.ReducedSuspension.basepoint false := by
  change circleToReducedSuspensionBoolPath.toCircle 1 = TauCeti.ReducedSuspension.basepoint false
  exact Path.toCircle_one circleToReducedSuspensionBoolPath

/-- Precomposition along `reducedSuspensionBoolHomeomorphCircle` identifies based maps from
`Circle` (based at `1`) with based maps from `ReducedSuspension Bool false`. -/
noncomputable def basedCircleHomeomorphSuspensionBasedMap
    (X : Type*) [TopologicalSpace X] (x : X) :
    TauCeti.BasedMap Circle X 1 x ≃ₜ
      TauCeti.BasedMap (TauCeti.ReducedSuspension Bool false) X
        (TauCeti.ReducedSuspension.basepoint false) x where
  toFun γ :=
    ⟨γ.1.comp ⟨reducedSuspensionBoolHomeomorphCircle,
        reducedSuspensionBoolHomeomorphCircle.continuous⟩, by
      change γ.1
          (reducedSuspensionBoolHomeomorphCircle (TauCeti.ReducedSuspension.basepoint false)) = x
      rw [reducedSuspensionBoolHomeomorphCircle_basepoint]
      exact γ.2⟩
  invFun Φ :=
    ⟨Φ.1.comp ⟨reducedSuspensionBoolHomeomorphCircle.symm,
        reducedSuspensionBoolHomeomorphCircle.symm.continuous⟩, by
      change Φ.1 (reducedSuspensionBoolHomeomorphCircle.symm 1) = x
      rw [reducedSuspensionBoolHomeomorphCircle_symm_one]
      exact Φ.2⟩
  left_inv γ := by
    ext z
    simp
  right_inv Φ := by
    ext s
    simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (ContinuousMap.continuous_precomp
      ⟨reducedSuspensionBoolHomeomorphCircle,
        reducedSuspensionBoolHomeomorphCircle.continuous⟩).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (ContinuousMap.continuous_precomp
      ⟨reducedSuspensionBoolHomeomorphCircle.symm,
        reducedSuspensionBoolHomeomorphCircle.symm.continuous⟩).comp continuous_subtype_val

@[simp]
theorem basedCircleHomeomorphSuspensionBasedMap_apply {X : Type*} [TopologicalSpace X] {x : X}
    (γ : TauCeti.BasedMap Circle X 1 x) (s : TauCeti.ReducedSuspension Bool false) :
    (basedCircleHomeomorphSuspensionBasedMap X x γ).1 s =
      γ.1 (reducedSuspensionBoolHomeomorphCircle s) := by
  rw [basedCircleHomeomorphSuspensionBasedMap]
  rfl

@[simp]
theorem basedCircleHomeomorphSuspensionBasedMap_symm_apply {X : Type*} [TopologicalSpace X]
    {x : X}
    (Φ : TauCeti.BasedMap (TauCeti.ReducedSuspension Bool false) X
      (TauCeti.ReducedSuspension.basepoint false) x)
    (z : Circle) :
    ((basedCircleHomeomorphSuspensionBasedMap X x).symm Φ).1 z =
      Φ.1 (reducedSuspensionBoolHomeomorphCircle.symm z) := by
  rw [basedCircleHomeomorphSuspensionBasedMap]
  rfl

/-- Canonical homeomorphism `BasedMap (ReducedSuspension Bool false) X (basepoint false) x ≃ₜ
LoopSpace X x` obtained by composing the CW reduced-suspension currying homeomorphism
`TauCeti.ReducedSuspension.basedMapCurryHomeomorph` with `TauCeti.BasedMap.boolHomeomorph`. -/
noncomputable def suspensionCurryPathHomeomorph (X : Type*) [TopologicalSpace X] (x : X) :
    TauCeti.BasedMap (TauCeti.ReducedSuspension Bool false) X
      (TauCeti.ReducedSuspension.basepoint false) x ≃ₜ LoopSpace X x :=
  (TauCeti.ReducedSuspension.basedMapCurryHomeomorph Bool false X x).trans
    (TauCeti.BasedMap.boolHomeomorph (LoopSpace X x) (Path.refl x))

@[simp]
theorem suspensionCurryPathHomeomorph_apply {X : Type*} [TopologicalSpace X] {x : X}
    (Φ : TauCeti.BasedMap (TauCeti.ReducedSuspension Bool false) X
      (TauCeti.ReducedSuspension.basepoint false) x) (t : I) :
    suspensionCurryPathHomeomorph X x Φ t =
      Φ.1 (TauCeti.ReducedSuspension.mk false (t, true)) := by
  rw [suspensionCurryPathHomeomorph]
  simp [TauCeti.ReducedSuspension.basedMapCurryHomeomorph_apply,
    TauCeti.BasedMap.boolHomeomorph_apply, TauCeti.ReducedSuspension.curry_apply]

theorem suspensionCurryPathHomeomorph_postcomp {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y)
    (Φ : TauCeti.BasedMap (TauCeti.ReducedSuspension Bool false) X
      (TauCeti.ReducedSuspension.basepoint false) x) :
    suspensionCurryPathHomeomorph Y y (TauCeti.BasedMap.map f hf Φ) =
      f.loopMap hf (suspensionCurryPathHomeomorph X x Φ) := by
  ext t
  rw [suspensionCurryPathHomeomorph_apply, TauCeti.BasedMap.map_apply,
    ContinuousMap.loopMap_apply, suspensionCurryPathHomeomorph_apply]

theorem suspensionCurryPathHomeomorph_comp_basedCircle {X : Type*} [TopologicalSpace X] (x : X)
    (γ : TauCeti.BasedMap Circle X 1 x) :
    suspensionCurryPathHomeomorph X x (basedCircleHomeomorphSuspensionBasedMap X x γ) =
      TauCeti.basedMapCircleOneHomeomorphPath x γ := by
  ext t
  simp [TauCeti.basedMapCircleOneHomeomorphPath_apply]

end ReducedSuspensionCircle

section SuspensionCurryHomotopyGroup

/-- Basepoint compatibility for `basedCircleSuspensionCurryMulEquiv`. -/
theorem basedCircle_suspensionCurry_basepoint (X : Type*) [TopologicalSpace X] (x : X) :
    ((basedCircleHomeomorphSuspensionBasedMap X x).trans
        (TauCeti.ReducedSuspension.basedMapCurryHomeomorph Bool false X x))
      ⟨ContinuousMap.const Circle x, ContinuousMap.const_apply x 1⟩ =
      ⟨ContinuousMap.const Bool (Path.refl x), ContinuousMap.const_apply (Path.refl x) false⟩ := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro b
  ext t
  rw [Homeomorph.trans_apply, TauCeti.ReducedSuspension.basedMapCurryHomeomorph_apply,
    TauCeti.ReducedSuspension.curry_apply, basedCircleHomeomorphSuspensionBasedMap_apply]
  rfl

/-- The reduced-suspension currying homeomorphism `Σ Bool ⊣ Ω` induces a canonical group
isomorphism between `π_{m+1}(BasedMap Circle X 1 x)` and
`π_{m+1}(BasedMap Bool (LoopSpace X x) false (Path.refl x))`. -/
noncomputable def basedCircleSuspensionCurryMulEquiv
    (X : Type*) [TopologicalSpace X] (x : X) (m : ℕ) :
    π_ (m + 1) (TauCeti.BasedMap Circle X 1 x)
        ⟨ContinuousMap.const Circle x, ContinuousMap.const_apply x 1⟩ ≃*
      π_ (m + 1) (TauCeti.BasedMap Bool (LoopSpace X x) false (Path.refl x))
        ⟨ContinuousMap.const Bool (Path.refl x), ContinuousMap.const_apply (Path.refl x) false⟩ :=
  HomotopyGroup.homeomorphMulEquivOfEq
    ((basedCircleHomeomorphSuspensionBasedMap X x).trans
      (TauCeti.ReducedSuspension.basedMapCurryHomeomorph Bool false X x))
    (basedCircle_suspensionCurry_basepoint X x)

@[simp]
theorem basedCircleSuspensionCurryMulEquiv_apply (X : Type*) [TopologicalSpace X] (x : X)
    (m : ℕ)
    (a : π_ (m + 1) (TauCeti.BasedMap Circle X 1 x)
      ⟨ContinuousMap.const Circle x, ContinuousMap.const_apply x 1⟩) :
    basedCircleSuspensionCurryMulEquiv X x m a =
      HomotopyGroup.map
        ⟨((basedCircleHomeomorphSuspensionBasedMap X x).trans
            (TauCeti.ReducedSuspension.basedMapCurryHomeomorph Bool false X x)),
          ((basedCircleHomeomorphSuspensionBasedMap X x).trans
            (TauCeti.ReducedSuspension.basedMapCurryHomeomorph Bool false X x)).continuous⟩
        (basedCircle_suspensionCurry_basepoint X x)
        a := by
  rw [basedCircleSuspensionCurryMulEquiv, HomotopyGroup.homeomorphMulEquivOfEq_apply]

/-- Composing `basedCircleSuspensionCurryMulEquiv` with `BasedMap.boolHomeomorph` and
`HomotopyGroup.pathLoopSpaceMulEquiv` equals `TauCeti.basedMapCircleHomotopyGroupMulEquiv`. -/
theorem basedCircle_suspensionCurry_mulEquiv
    (X : Type*) [TopologicalSpace X] (x : X) (m : ℕ) :
    (basedCircleSuspensionCurryMulEquiv X x m).trans
        ((HomotopyGroup.homeomorphMulEquivOfEq
            (TauCeti.BasedMap.boolHomeomorph (LoopSpace X x) (Path.refl x))
            (by
              ext t
              simp [TauCeti.BasedMap.boolHomeomorph_apply])).trans
          (HomotopyGroup.pathLoopSpaceMulEquiv m)) =
      TauCeti.basedMapCircleHomotopyGroupMulEquiv x m := by
  ext a
  simp only [MulEquiv.trans_apply, basedCircleSuspensionCurryMulEquiv_apply,
    HomotopyGroup.homeomorphMulEquivOfEq_apply,
    TauCeti.basedMapCircleHomotopyGroupMulEquiv_apply]
  congr 1
  rw [HomotopyGroup.map_comp_apply]
  refine HomotopyGroup.map_congr ?_ _ _ a
  ext γ t
  simp [TauCeti.ReducedSuspension.basedMapCurryHomeomorph_apply,
    TauCeti.ReducedSuspension.curry_apply, TauCeti.BasedMap.boolHomeomorph_apply,
    TauCeti.basedMapCircleOneHomeomorphPath_apply]

/-- Naturality of `basedCircleSuspensionCurryMulEquiv` under pointed continuous maps
`f : C(X, Y)`. -/
theorem basedCircleSuspensionCurryMulEquiv_naturality
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : C(X, Y)) (hf : f x = y) (m : ℕ)
    (a : π_ (m + 1) (TauCeti.BasedMap Circle X 1 x)
      ⟨ContinuousMap.const Circle x, ContinuousMap.const_apply x 1⟩) :
    basedCircleSuspensionCurryMulEquiv Y y m
        (HomotopyGroup.map
          ⟨TauCeti.BasedMap.map f hf, TauCeti.BasedMap.continuous_map f hf⟩
          (by
            apply Subtype.ext
            apply ContinuousMap.ext
            intro z
            change (TauCeti.BasedMap.map f hf _).1 z = y
            rw [TauCeti.BasedMap.map_apply]
            exact hf) a) =
      HomotopyGroup.map
        ⟨TauCeti.BasedMap.map (f.loopMap hf) (f.loopMap_refl hf),
          TauCeti.BasedMap.continuous_map _ _⟩
        (by
          apply Subtype.ext
          apply ContinuousMap.ext
          intro b
          ext t
          change ((TauCeti.BasedMap.map (f.loopMap hf) (f.loopMap_refl hf)
            ⟨ContinuousMap.const Bool (Path.refl x),
              ContinuousMap.const_apply (Path.refl x) false⟩).1 b) t = (Path.refl y) t
          rw [TauCeti.BasedMap.map_apply, ContinuousMap.const_apply,
            ContinuousMap.loopMap_apply, Path.refl_apply, Path.refl_apply, hf])
        (basedCircleSuspensionCurryMulEquiv X x m a) := by
  simp only [basedCircleSuspensionCurryMulEquiv_apply]
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  refine HomotopyGroup.map_congr ?_ _ _ a
  ext γ b t
  simp [TauCeti.ReducedSuspension.basedMapCurryHomeomorph_apply,
    TauCeti.ReducedSuspension.curry_apply, TauCeti.BasedMap.map_apply,
    ContinuousMap.loopMap_apply]

/-- Compatibility on `π₀` / pointed homotopy sets connecting `Σ Bool ⊣ Ω` adjunction
isomorphisms with `FundamentalGroup`. -/
theorem boolSuspension_loopAdjunction_fundamentalGroup_compat
    (X : Type*) [TopologicalSpace X] (x : X)
    (Φ : TauCeti.BasedMap (TauCeti.ReducedSuspension Bool false) X
      (TauCeti.ReducedSuspension.basepoint false) x) :
    TauCeti.PointedHomotopySet.boolLoopMulEquivFundamentalGroup X x
        (TauCeti.PointedHomotopySet.suspensionLoopMulEquiv Bool false X x
          (TauCeti.PointedHomotopySet.mk Φ)) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (suspensionCurryPathHomeomorph X x Φ).symm) := by
  rw [TauCeti.PointedHomotopySet.suspensionLoopMulEquiv_apply,
    TauCeti.ReducedSuspension.loopAdjunctionEquiv_mk,
    TauCeti.PointedHomotopySet.boolLoopMulEquivFundamentalGroup_mk]
  congr 2
  ext t
  simp [TauCeti.ReducedSuspension.curry_apply]

end SuspensionCurryHomotopyGroup

section IteratedSuspensionAndHurewicz

/-- Iterated reduced-suspension currying equivalence for an arbitrary pointed space `(W, w₀)`. -/
noncomputable def doubleSuspensionCurryEquiv (W : Type*) [TopologicalSpace W] (w₀ : W)
    (Z : Type*) [TopologicalSpace Z] (z₀ : Z) :
    TauCeti.BasedMap
        (TauCeti.ReducedSuspension (TauCeti.ReducedSuspension W w₀)
          (TauCeti.ReducedSuspension.basepoint w₀))
        Z (TauCeti.ReducedSuspension.basepoint (TauCeti.ReducedSuspension.basepoint w₀)) z₀ ≃
      TauCeti.BasedMap W (LoopSpace (LoopSpace Z z₀) (Path.refl z₀)) w₀
        (Path.refl (Path.refl z₀)) :=
  (TauCeti.ReducedSuspension.basedMapCurryEquiv
    (TauCeti.ReducedSuspension W w₀) (TauCeti.ReducedSuspension.basepoint w₀) Z z₀).trans
    (TauCeti.ReducedSuspension.basedMapCurryEquiv W w₀ (LoopSpace Z z₀) (Path.refl z₀))

@[simp]
theorem doubleSuspensionCurryEquiv_apply (W : Type*) [TopologicalSpace W] (w₀ : W)
    (Z : Type*) [TopologicalSpace Z] (z₀ : Z)
    (Φ : TauCeti.BasedMap
      (TauCeti.ReducedSuspension (TauCeti.ReducedSuspension W w₀)
        (TauCeti.ReducedSuspension.basepoint w₀))
      Z (TauCeti.ReducedSuspension.basepoint (TauCeti.ReducedSuspension.basepoint w₀)) z₀)
    (w : W) (s t : I) :
    ((doubleSuspensionCurryEquiv W w₀ Z z₀ Φ).1 w s) t =
      Φ.1 (TauCeti.ReducedSuspension.mk (TauCeti.ReducedSuspension.basepoint w₀)
        (t, TauCeti.ReducedSuspension.mk w₀ (s, w))) := by
  rw [doubleSuspensionCurryEquiv]
  simp [TauCeti.ReducedSuspension.basedMapCurryEquiv_apply,
    TauCeti.ReducedSuspension.curry_apply]

/-- Iterated `Σ ⊣ Ω` transposition coherence: double currying on `PointedHomotopySet` commutes
with postcomposition by any pointed continuous map and agrees with
`doubleSuspensionDoubleLoopMulEquiv`. -/
theorem iterated_suspensionAdjunction_coherence (W : Type*) [TopologicalSpace W] (w₀ : W)
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y₀ : Y} {z₀ : Z}
    (g : C(Y, Z)) (hg : g y₀ = z₀)
    (Φ : TauCeti.BasedMap
      (TauCeti.ReducedSuspension (TauCeti.ReducedSuspension W w₀)
        (TauCeti.ReducedSuspension.basepoint w₀))
      Y (TauCeti.ReducedSuspension.basepoint (TauCeti.ReducedSuspension.basepoint w₀)) y₀) :
    doubleSuspensionCurryEquiv W w₀ Z z₀ (TauCeti.BasedMap.map g hg Φ) =
        TauCeti.BasedMap.map ((g.loopMap hg).loopMap (g.loopMap_refl hg))
          ((g.loopMap hg).loopMap_refl (g.loopMap_refl hg))
          (doubleSuspensionCurryEquiv W w₀ Y y₀ Φ) ∧
      TauCeti.PointedHomotopySet.doubleSuspensionDoubleLoopMulEquiv W w₀ Z z₀
          (TauCeti.PointedHomotopySet.mk (TauCeti.BasedMap.map g hg Φ)) =
        TauCeti.PointedHomotopySet.mk
          (doubleSuspensionCurryEquiv W w₀ Z z₀ (TauCeti.BasedMap.map g hg Φ)) := by
  refine ⟨?_, ?_⟩
  · ext w s t
    rw [doubleSuspensionCurryEquiv_apply, TauCeti.BasedMap.map_apply,
      TauCeti.BasedMap.map_apply, ContinuousMap.loopMap_apply,
      ContinuousMap.loopMap_apply, doubleSuspensionCurryEquiv_apply]
  · rw [TauCeti.PointedHomotopySet.doubleSuspensionDoubleLoopMulEquiv_apply]
    simp only [TauCeti.ReducedSuspension.loopAdjunctionEquiv_mk]
    congr 1
    ext w s t
    simp [TauCeti.ReducedSuspension.curry_apply]

/-- Singular homology Hurewicz isomorphism for `BasedMap (ReducedSuspension Bool false) X _ x`
via `suspensionCurryPathHomeomorph`. -/
noncomputable def reducedSuspensionBoolHomologyAddEquiv {X : Type} [TopologicalSpace X] (x : X)
    (n : ℕ) (hX : ∀ k < n + 2, Subsingleton (π_ (k + 1) X x)) :
    Additive (π_ (n + 3) X x) ≃+
      ((singularChains ℤ).obj (TopCat.of
        (TauCeti.BasedMap (TauCeti.ReducedSuspension Bool false) X
          (TauCeti.ReducedSuspension.basepoint false) x))).homology (n + 2) :=
  (TauCeti.pathLoopSpaceHomologyAddEquiv x n hX).trans
    ((suspensionCurryPathHomeomorph X x).symm.toHomotopyEquiv.singularHomologyIso
      (ModuleCat.of ℤ ℤ) (n + 2)).toLinearEquiv.toAddEquiv

theorem pathLoopSpaceHomologyAddEquiv_naturality {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (π_ (k + 1) X x))
    (hY : ∀ k < n + 2, Subsingleton (π_ (k + 1) Y y))
    (a : Additive (π_ (n + 3) X x)) :
    ContinuousMap.singularHomologyMap ℤ (n + 2) (f.loopMap hf)
        (TauCeti.pathLoopSpaceHomologyAddEquiv x n hX a) =
      TauCeti.pathLoopSpaceHomologyAddEquiv y n hY
        (Additive.ofMul (HomotopyGroup.map f hf (Additive.toMul a))) := by
  rw [TauCeti.pathLoopSpaceHomologyAddEquiv_apply, TauCeti.pathLoopSpaceHomologyAddEquiv_apply]
  have hnat := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv_naturality
    (fun k hk => (TauCeti.subsingleton_homotopyGroup_loopSpace_iff x k).2 (hX k hk))
    (fun k hk => (TauCeti.subsingleton_homotopyGroup_loopSpace_iff y k).2 (hY k hk))
    (f.loopMap hf) (f.loopMap_refl hf)
    (Additive.ofMul ((HomotopyGroup.pathLoopSpaceMulEquiv (n + 1)).symm (Additive.toMul a)))
  change ContinuousMap.singularHomologyMap ℤ (n + 2) (f.loopMap hf) _ = _ at hnat
  rw [hnat]
  congr 1
  have hmap := ContinuousMap.pathLoopSpaceMulEquiv_map f hf (f.loopMap hf)
    (fun γ t => ContinuousMap.loopMap_apply f hf γ t) (n + 1)
    ((HomotopyGroup.pathLoopSpaceMulEquiv (n + 1)).symm (Additive.toMul a))
  rw [MulEquiv.apply_symm_apply] at hmap
  change Additive.ofMul (HomotopyGroup.map (f.loopMap hf) (f.loopMap_refl hf)
      ((HomotopyGroup.pathLoopSpaceMulEquiv (n + 1)).symm (Additive.toMul a))) =
    Additive.ofMul ((HomotopyGroup.pathLoopSpaceMulEquiv (n + 1)).symm
      (HomotopyGroup.map f hf (Additive.toMul a)))
  exact congrArg Additive.ofMul ((MulEquiv.eq_symm_apply _).2 hmap)

theorem mooreLoopSpace_homologyAddEquiv_comm {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (π_ (k + 1) X x))
    (a : Additive (π_ (n + 3) X x)) :
    ContinuousMap.singularHomologyMap ℤ (n + 2)
        (TauCeti.MooreLoopSpace.homotopyEquivPath x).toFun
        (TauCeti.MooreLoopSpace.homologyAddEquiv x n hX a) =
      TauCeti.pathLoopSpaceHomologyAddEquiv x n hX a := by
  rw [TauCeti.MooreLoopSpace.homologyAddEquiv_apply, TauCeti.pathLoopSpaceHomologyAddEquiv_apply]
  have hnat := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv_naturality
    (fun k hk => (TauCeti.MooreLoopSpace.subsingleton_homotopyGroup_iff x k).2 (hX k hk))
    (fun k hk => (TauCeti.subsingleton_homotopyGroup_loopSpace_iff x k).2 (hX k hk))
    (TauCeti.MooreLoopSpace.homotopyEquivPath x).toFun
    (by simp [TauCeti.MooreLoopSpace.homotopyEquivPath_apply,
      TauCeti.MooreLoopSpace.toPath_one])
    (Additive.ofMul ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x (n + 1)).symm
      (Additive.toMul a)))
  change ContinuousMap.singularHomologyMap ℤ (n + 2)
      (TauCeti.MooreLoopSpace.homotopyEquivPath x).toFun _ = _ at hnat
  rw [hnat]
  congr 1
  have hdef := TauCeti.MooreLoopSpace.homotopyGroupMulEquiv_apply x (n + 1)
    ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x (n + 1)).symm (Additive.toMul a))
  rw [MulEquiv.apply_symm_apply] at hdef
  exact congrArg Additive.ofMul
    ((MulEquiv.eq_symm_apply (HomotopyGroup.pathLoopSpaceMulEquiv (n + 1))).2
      (by simpa using hdef.symm))

private theorem reducedSuspensionBoolHomologyAddEquiv_apply_eq
    {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (π_ (k + 1) X x))
    (a : Additive (π_ (n + 3) X x)) :
    reducedSuspensionBoolHomologyAddEquiv x n hX a =
      ContinuousMap.singularHomologyMap ℤ (n + 2)
        ⟨(suspensionCurryPathHomeomorph X x).symm,
          (suspensionCurryPathHomeomorph X x).symm.continuous⟩
        (TauCeti.pathLoopSpaceHomologyAddEquiv x n hX a) := by
  change (ModuleCat.Hom.hom
      (((suspensionCurryPathHomeomorph X x).symm.toHomotopyEquiv.singularHomologyIso
        (ModuleCat.of ℤ ℤ) (n + 2)).hom))
      (TauCeti.pathLoopSpaceHomologyAddEquiv x n hX a) = _
  rw [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom]
  rfl

/-- Natural compatibility diagram unifying the Hurewicz isomorphisms across
`BasedMap (ReducedSuspension Bool false) X (basepoint false) x`, `LoopSpace X x`, and
`MooreLoopSpace X x` via `ReducedSuspension.basedMapCurryHomeomorph` and
`MooreLoopSpace.homotopyEquivPath`, naturally in `f : C(X, Y)`. -/
theorem suspensionAdjunction_pathLoopHurewicz_compat
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : C(X, Y)) (hf : f x = y) (n : ℕ)
    (hX : ∀ k < n + 2, Subsingleton (π_ (k + 1) X x))
    (hY : ∀ k < n + 2, Subsingleton (π_ (k + 1) Y y))
    (a : Additive (π_ (n + 3) X x)) :
    ContinuousMap.singularHomologyMap ℤ (n + 2)
          ⟨suspensionCurryPathHomeomorph X x,
            (suspensionCurryPathHomeomorph X x).continuous⟩
          (reducedSuspensionBoolHomologyAddEquiv x n hX a) =
        TauCeti.pathLoopSpaceHomologyAddEquiv x n hX a ∧
      ContinuousMap.singularHomologyMap ℤ (n + 2)
          (TauCeti.MooreLoopSpace.homotopyEquivPath x).toFun
          (TauCeti.MooreLoopSpace.homologyAddEquiv x n hX a) =
        TauCeti.pathLoopSpaceHomologyAddEquiv x n hX a ∧
      ContinuousMap.singularHomologyMap ℤ (n + 2)
          ({ toFun := TauCeti.BasedMap.map f hf,
             continuous_toFun := TauCeti.BasedMap.continuous_map f hf } :
            C(TauCeti.BasedMap (TauCeti.ReducedSuspension Bool false) X
                (TauCeti.ReducedSuspension.basepoint false) x,
              TauCeti.BasedMap (TauCeti.ReducedSuspension Bool false) Y
                (TauCeti.ReducedSuspension.basepoint false) y))
          (reducedSuspensionBoolHomologyAddEquiv x n hX a) =
        reducedSuspensionBoolHomologyAddEquiv y n hY
          (Additive.ofMul (HomotopyGroup.map f hf (Additive.toMul a))) := by
  refine ⟨?_, mooreLoopSpace_homologyAddEquiv_comm x n hX a, ?_⟩
  · rw [reducedSuspensionBoolHomologyAddEquiv_apply_eq, ← ContinuousMap.singularHomologyMap_comp]
    have hid :
        (⟨suspensionCurryPathHomeomorph X x,
            (suspensionCurryPathHomeomorph X x).continuous⟩ :
          C(_, _)).comp
            ⟨(suspensionCurryPathHomeomorph X x).symm,
              (suspensionCurryPathHomeomorph X x).symm.continuous⟩ =
          ContinuousMap.id _ := by
      ext γ t
      simp
    rw [hid, ContinuousMap.singularHomologyMap_id]
  · rw [reducedSuspensionBoolHomologyAddEquiv_apply_eq,
      reducedSuspensionBoolHomologyAddEquiv_apply_eq,
      ← ContinuousMap.singularHomologyMap_comp]
    have hsq :
        ({ toFun := TauCeti.BasedMap.map f hf,
           continuous_toFun := TauCeti.BasedMap.continuous_map f hf } :
          C(TauCeti.BasedMap (TauCeti.ReducedSuspension Bool false) X
              (TauCeti.ReducedSuspension.basepoint false) x,
            TauCeti.BasedMap (TauCeti.ReducedSuspension Bool false) Y
              (TauCeti.ReducedSuspension.basepoint false) y)).comp
            ⟨(suspensionCurryPathHomeomorph X x).symm,
              (suspensionCurryPathHomeomorph X x).symm.continuous⟩ =
          (⟨(suspensionCurryPathHomeomorph Y y).symm,
            (suspensionCurryPathHomeomorph Y y).symm.continuous⟩ : C(_, _)).comp
            (f.loopMap hf) := by
      apply ContinuousMap.ext
      intro γ
      apply Subtype.ext
      apply ContinuousMap.ext
      intro s
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply]
      change (TauCeti.BasedMap.map f hf ((suspensionCurryPathHomeomorph X x).symm γ)).1 s =
        ((suspensionCurryPathHomeomorph Y y).symm (f.loopMap hf γ)).1 s
      have heq : TauCeti.BasedMap.map f hf ((suspensionCurryPathHomeomorph X x).symm γ) =
          (suspensionCurryPathHomeomorph Y y).symm (f.loopMap hf γ) := by
        rw [eq_comm, Homeomorph.symm_apply_eq]
        rw [suspensionCurryPathHomeomorph_postcomp]
        simp
      exact congrArg (fun u : _ => u.1 s) heq
    rw [hsq, ContinuousMap.singularHomologyMap_comp,
      pathLoopSpaceHomologyAddEquiv_naturality f hf n hX hY a]

end IteratedSuspensionAndHurewicz

section MooreDoubleLoopFirstHomology

/-- First homology (`H₁`) equivalence for the double path-loop space
`LoopSpace (LoopSpace X x) (Path.refl x)`. -/
noncomputable def doubleLoopSpaceFirstHomologyAddEquiv {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] :
    Additive (π_ 3 X x) ≃+
      ((singularChains ℤ).obj (TopCat.of (LoopSpace (LoopSpace X x) (Path.refl x)))).homology 1 :=
  have : PathConnectedSpace (LoopSpace (LoopSpace X x) (Path.refl x)) :=
    (TauCeti.pathConnectedSpace_doubleLoopSpace_iff x).2 inferInstance
  (MulEquiv.toAdditive (HomotopyGroup.pathLoopSpaceMulEquiv 1).symm).trans
    (TauCeti.pathLoopSpaceFirstHomologyAddEquiv (Path.refl x))

/-- Naturality of `HurewiczOne.hurewiczHomologyAddEquiv` under pointed continuous maps
`g : C(A, B)`. -/
theorem singularHomologyMap_one_hurewicz {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] [PathConnectedSpace A] [PathConnectedSpace B]
    {a₀ : A} {b₀ : B} (g : C(A, B)) (hg : g a₀ = b₀)
    (u : Additive (Group.Abelianization (FundamentalGroup A a₀))) :
    ContinuousMap.singularHomologyMap ℤ 1 g
        (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv a₀ u) =
      TauCeti.HurewiczOne.hurewiczHomologyAddEquiv b₀
        (Additive.ofMul (Group.Abelianization.map (FundamentalGroup.mapOfEq g hg)
          (Additive.toMul u))) := by
  induction u using Additive.rec with | ofMul x =>
  induction x using Quot.inductionOn with | _ p =>
  rw [Group.Abelianization.mk_eq_of, ← FundamentalGroup.fromPath_mk_out p]
  set γ : Path a₀ a₀ := Quotient.out (FundamentalGroup.toPath p)
  rw [TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk]
  have hmap : FundamentalGroup.mapOfEq g hg
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((γ.map g.continuous).cast hg.symm hg.symm)) := by
    rw [FundamentalGroup.mapOfEq_apply]
    rfl
  change _ = TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (X := TopCat.of B) b₀
      (Additive.ofMul (Group.Abelianization.map (FundamentalGroup.mapOfEq g hg)
        (Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))))
  rw [Group.Abelianization.map_of, hmap,
    TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk]
  exact (ContinuousMap.singularHomologyMap_loopClass g γ).trans
    (congrArg (TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of B))
      (TauCeti.HurewiczOne.loopClass_eq_of_apply_eq _ _ fun _ => rfl))

/-- Strict associativity of the Moore loop monoid and additivity / identity normalization of
`loopClass` in `H₁(MooreLoopSpace X x)`. -/
theorem mooreLoop_strictAssoc_firstHomology {X : Type} [TopologicalSpace X] (x : X)
    (γ₁ γ₂ γ₃ : MooreLoopSpace X x)
    (α β : Path (1 : MooreLoopSpace X x) 1) :
    (γ₁ * γ₂) * γ₃ = γ₁ * (γ₂ * γ₃) ∧
      TauCeti.HurewiczOne.loopClass (X := TopCat.of (MooreLoopSpace X x)) (α.trans β) =
        TauCeti.HurewiczOne.loopClass (X := TopCat.of (MooreLoopSpace X x)) α +
          TauCeti.HurewiczOne.loopClass (X := TopCat.of (MooreLoopSpace X x)) β ∧
      TauCeti.HurewiczOne.loopClass
          (X := TopCat.of (MooreLoopSpace X x))
          (Path.refl (1 : MooreLoopSpace X x)) = 0 :=
  ⟨mul_assoc γ₁ γ₂ γ₃,
    TauCeti.HurewiczOne.loopClass_trans (X := TopCat.of (MooreLoopSpace X x)) α β,
    TauCeti.HurewiczOne.loopClass_refl (X := TopCat.of (MooreLoopSpace X x)) 1⟩

private theorem doubleFirstHomology_def_eq {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] (a : Additive (π_ 3 X x)) :
    TauCeti.MooreLoopSpace.doubleFirstHomologyAddEquiv x a =
      @TauCeti.MooreLoopSpace.firstHomologyAddEquiv _ _ (1 : MooreLoopSpace X x)
        (TauCeti.MooreLoopSpace.pathConnectedSpace_double x)
        (Additive.ofMul ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x 1).symm
          (Additive.toMul a))) := by
  have hpc : PathConnectedSpace (MooreLoopSpace (MooreLoopSpace X x) 1) :=
    TauCeti.MooreLoopSpace.pathConnectedSpace_double x
  have hinj : Function.Injective
      (TauCeti.MooreLoopSpace.doubleFirstHomologyAddEquiv x).symm :=
    (TauCeti.MooreLoopSpace.doubleFirstHomologyAddEquiv x).symm.injective
  apply hinj
  rw [AddEquiv.symm_apply_apply]
  rw [TauCeti.MooreLoopSpace.doubleFirstHomologyAddEquiv_symm_apply]
  convert
    (show a = MulEquiv.toAdditive (TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x 1)
        ((@TauCeti.MooreLoopSpace.firstHomologyAddEquiv _ _ (1 : MooreLoopSpace X x) hpc).symm
          ((@TauCeti.MooreLoopSpace.firstHomologyAddEquiv _ _ (1 : MooreLoopSpace X x) hpc)
            (Additive.ofMul ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x 1).symm
              (Additive.toMul a))))) by
      rw [AddEquiv.symm_apply_apply]
      simp)

theorem pathLoopSpaceFirstHomologyAddEquiv_naturality {A B : Type} [TopologicalSpace A]
    [TopologicalSpace B] {a₀ : A} {b₀ : B}
    [PathConnectedSpace (LoopSpace A a₀)] [PathConnectedSpace (LoopSpace B b₀)]
    (g : C(A, B)) (hg : g a₀ = b₀) (u : Additive (π_ 2 A a₀)) :
    ContinuousMap.singularHomologyMap ℤ 1 (g.loopMap hg)
        (TauCeti.pathLoopSpaceFirstHomologyAddEquiv a₀ u) =
      TauCeti.pathLoopSpaceFirstHomologyAddEquiv b₀
        (Additive.ofMul (HomotopyGroup.map g hg (Additive.toMul u))) := by
  let lhsHom : ((singularChains ℤ).obj (TopCat.of (LoopSpace A a₀))).homology 1 →+
      Additive (π_ 2 B b₀) :=
    (TauCeti.pathLoopSpaceFirstHomologyAddEquiv b₀).symm.toAddMonoidHom.comp
      (ContinuousMap.singularHomologyMap ℤ 1 (g.loopMap hg)).toAddMonoidHom
  let rhsHom : ((singularChains ℤ).obj (TopCat.of (LoopSpace A a₀))).homology 1 →+
      Additive (π_ 2 B b₀) :=
    (MonoidHom.toAdditive (HomotopyGroup.mapHom g hg)).comp
      (TauCeti.pathLoopSpaceFirstHomologyAddEquiv a₀).symm.toAddMonoidHom
  have hfun : lhsHom = rhsHom := by
    have hcomp :
        lhsHom.comp (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (Path.refl a₀)).toAddMonoidHom =
          rhsHom.comp
            (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (Path.refl a₀)).toAddMonoidHom := by
      apply AddMonoidHom.ext
      intro v
      induction v using Additive.rec with | ofMul x =>
      induction x using Quot.inductionOn with | _ p =>
      change lhsHom (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (Path.refl a₀)
          (Additive.ofMul (Quot.mk _ p))) =
        rhsHom (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv (Path.refl a₀)
          (Additive.ofMul (Quot.mk _ p)))
      rw [Group.Abelianization.mk_eq_of, ← FundamentalGroup.fromPath_mk_out p]
      set γ : Path (Path.refl a₀) (Path.refl a₀) := Quotient.out (FundamentalGroup.toPath p)
      rw [TauCeti.HurewiczOne.hurewiczHomologyAddEquiv_ofMul_of_mk]
      dsimp only [lhsHom, rhsHom, AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
        AddEquiv.coe_toAddMonoidHom, LinearMap.toAddMonoidHom_coe]
      have hsing :
          ContinuousMap.singularHomologyMap ℤ 1 (g.loopMap hg)
              (TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of (LoopSpace A a₀))
                (TauCeti.HurewiczOne.loopClass γ)) =
            TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of (LoopSpace B b₀))
              (TauCeti.HurewiczOne.loopClass
                ((γ.map (g.loopMap hg).continuous).cast (g.loopMap_refl hg).symm
                  (g.loopMap_refl hg).symm)) :=
        (ContinuousMap.singularHomologyMap_loopClass (g.loopMap hg) γ).trans
          (congrArg (TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of (LoopSpace B b₀)))
            (TauCeti.HurewiczOne.loopClass_eq_of_apply_eq _ _ fun _ => rfl))
      change (TauCeti.pathLoopSpaceFirstHomologyAddEquiv b₀).symm
          (ContinuousMap.singularHomologyMap ℤ 1 (g.loopMap hg)
            (TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of (LoopSpace A a₀))
              (TauCeti.HurewiczOne.loopClass γ))) =
        MonoidHom.toAdditive (HomotopyGroup.mapHom g hg)
          ((TauCeti.pathLoopSpaceFirstHomologyAddEquiv a₀).symm
            (TauCeti.HurewiczOne.H₁AddEquivHomology (TopCat.of (LoopSpace A a₀))
              (TauCeti.HurewiczOne.loopClass γ)))
      rw [hsing, TauCeti.pathLoopSpaceFirstHomologyAddEquiv_symm_loopClass,
        TauCeti.pathLoopSpaceFirstHomologyAddEquiv_symm_loopClass]
      change Additive.ofMul
          ((HomotopyGroup.pathLoopSpaceMulEquiv 0)
            (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
                ((γ.map (g.loopMap hg).continuous).cast (g.loopMap_refl hg).symm
                  (g.loopMap_refl hg).symm))))) =
        Additive.ofMul (HomotopyGroup.mapHom (N := Fin 2) g hg
          ((HomotopyGroup.pathLoopSpaceMulEquiv 0)
            (HomotopyGroup.pi1MulEquivFundamentalGroup.symm
              (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))))
      rw [HomotopyGroup.mapHom_apply,
        ← ContinuousMap.pathLoopSpaceMulEquiv_map g hg (g.loopMap hg)
          (fun δ t => ContinuousMap.loopMap_apply g hg δ t) 0]
      congr 2
      change (⟦(genLoopEquivOfUnique (Fin 1)).symm
          ((γ.map (g.loopMap hg).continuous).cast (g.loopMap_refl hg).symm
            (g.loopMap_refl hg).symm)⟧ : π_ 1 (LoopSpace B b₀) (Path.refl b₀)) =
        HomotopyGroup.map (g.loopMap hg) (g.loopMap_refl hg)
          (⟦(genLoopEquivOfUnique (Fin 1)).symm γ⟧ : π_ 1 (LoopSpace A a₀) (Path.refl a₀))
      rw [HomotopyGroup.map_mk]
      congr 1
      ext z t
      rw [GenLoop.map_apply]
      rfl
    have hsurj :
        Function.Surjective
          (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv
            (X := TopCat.of (LoopSpace A a₀)) (Path.refl a₀)).toAddMonoidHom :=
      fun z =>
        (TauCeti.HurewiczOne.hurewiczHomologyAddEquiv
          (X := TopCat.of (LoopSpace A a₀)) (Path.refl a₀)).surjective z
    exact (AddMonoidHom.cancel_right hsurj).1 hcomp
  have hc := DFunLike.congr_fun hfun (TauCeti.pathLoopSpaceFirstHomologyAddEquiv a₀ u)
  change (TauCeti.pathLoopSpaceFirstHomologyAddEquiv b₀).symm
      (ContinuousMap.singularHomologyMap ℤ 1 (g.loopMap hg)
        (TauCeti.pathLoopSpaceFirstHomologyAddEquiv a₀ u)) =
    MonoidHom.toAdditive (HomotopyGroup.mapHom g hg)
      ((TauCeti.pathLoopSpaceFirstHomologyAddEquiv a₀).symm
        (TauCeti.pathLoopSpaceFirstHomologyAddEquiv a₀ u)) at hc
  rw [AddEquiv.symm_apply_apply] at hc
  change (TauCeti.pathLoopSpaceFirstHomologyAddEquiv b₀).symm _ =
    Additive.ofMul (HomotopyGroup.mapHom g hg (Additive.toMul u)) at hc
  rw [HomotopyGroup.mapHom_apply] at hc
  exact ((TauCeti.pathLoopSpaceFirstHomologyAddEquiv b₀).symm_apply_eq.1 hc)

/-- Commuting `H₁` comparison diagram between `MooreLoopSpace (MooreLoopSpace X x) 1` and
`LoopSpace (LoopSpace X x) (Path.refl x)`, unifying `MooreLoopSpace.doubleFirstHomologyAddEquiv`,
`MooreLoopSpace.firstHomologyAddEquiv`, and `doubleLoopSpaceFirstHomologyAddEquiv`. -/
theorem mooreDoubleLoop_firstHomology_comm {X : Type} [TopologicalSpace X] (x : X)
    [Subsingleton (π_ 2 X x)] (a : Additive (π_ 3 X x)) :
    ContinuousMap.singularHomologyMap ℤ 1
          (((TauCeti.MooreLoopSpace.homotopyEquivPath x).toFun.loopMap
              (by simp [TauCeti.MooreLoopSpace.homotopyEquivPath_apply,
                TauCeti.MooreLoopSpace.toPath_one])).comp
            (TauCeti.MooreLoopSpace.homotopyEquivPath (1 : MooreLoopSpace X x)).toFun)
          (TauCeti.MooreLoopSpace.doubleFirstHomologyAddEquiv x a) =
        doubleLoopSpaceFirstHomologyAddEquiv x a ∧
      TauCeti.MooreLoopSpace.doubleFirstHomologyAddEquiv x a =
        @TauCeti.MooreLoopSpace.firstHomologyAddEquiv _ _ (1 : MooreLoopSpace X x)
          (TauCeti.MooreLoopSpace.pathConnectedSpace_double x)
          (Additive.ofMul ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x 1).symm
            (Additive.toMul a))) := by
  refine ⟨?_, doubleFirstHomology_def_eq x a⟩
  have hpc : PathConnectedSpace (LoopSpace (LoopSpace X x) (Path.refl x)) :=
    (TauCeti.pathConnectedSpace_doubleLoopSpace_iff x).2 inferInstance
  have hpcM : PathConnectedSpace (MooreLoopSpace (MooreLoopSpace X x) 1) :=
    TauCeti.MooreLoopSpace.pathConnectedSpace_double x
  have hpcΩM : PathConnectedSpace (LoopSpace (MooreLoopSpace X x) 1) :=
    (TauCeti.pathConnectedSpace_loopSpace_iff_subsingleton_pi1 (1 : MooreLoopSpace X x)).2
      ((TauCeti.MooreLoopSpace.subsingleton_homotopyGroup_iff x 1).2 inferInstance)
  have hfirst := doubleFirstHomology_def_eq x a
  rw [hfirst, ContinuousMap.singularHomologyMap_comp]
  have he1 :
      ContinuousMap.singularHomologyMap ℤ 1
          (TauCeti.MooreLoopSpace.homotopyEquivPath (1 : MooreLoopSpace X x)).toFun
          (@TauCeti.MooreLoopSpace.firstHomologyAddEquiv _ _ (1 : MooreLoopSpace X x) hpcM
            (Additive.ofMul ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x 1).symm
              (Additive.toMul a)))) =
        @TauCeti.pathLoopSpaceFirstHomologyAddEquiv _ _ (1 : MooreLoopSpace X x) hpcΩM
          (Additive.ofMul ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x 1).symm
            (Additive.toMul a))) := by
    have hsymm := TauCeti.MooreLoopSpace.firstHomologyAddEquiv_symm_apply
      (1 : MooreLoopSpace X x)
      (@TauCeti.MooreLoopSpace.firstHomologyAddEquiv _ _ (1 : MooreLoopSpace X x) hpcM
        (Additive.ofMul ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x 1).symm
          (Additive.toMul a))))
    rw [AddEquiv.symm_apply_apply,
      ContinuousMap.HomotopyEquiv.singularHomologyIso_hom] at hsymm
    exact (TauCeti.pathLoopSpaceFirstHomologyAddEquiv (1 : MooreLoopSpace X x)).symm_apply_eq.1
      hsymm.symm
  rw [he1]
  have hnat := @pathLoopSpaceFirstHomologyAddEquiv_naturality _ _ _ _
    (1 : MooreLoopSpace X x) (Path.refl x) hpcΩM hpc
    (TauCeti.MooreLoopSpace.homotopyEquivPath x).toFun
    (by simp [TauCeti.MooreLoopSpace.homotopyEquivPath_apply, TauCeti.MooreLoopSpace.toPath_one])
    (Additive.ofMul ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x 1).symm
      (Additive.toMul a)))
  rw [hnat]
  have hdef := TauCeti.MooreLoopSpace.homotopyGroupMulEquiv_apply x 1
    ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x 1).symm (Additive.toMul a))
  rw [MulEquiv.apply_symm_apply] at hdef
  have hgrp :
      HomotopyGroup.map (TauCeti.MooreLoopSpace.homotopyEquivPath x).toFun
          (by simp [TauCeti.MooreLoopSpace.homotopyEquivPath_apply,
            TauCeti.MooreLoopSpace.toPath_one])
          ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x 1).symm (Additive.toMul a)) =
        (HomotopyGroup.pathLoopSpaceMulEquiv 1).symm (Additive.toMul a) :=
    (MulEquiv.eq_symm_apply (HomotopyGroup.pathLoopSpaceMulEquiv 1)).2 hdef.symm
  change (TauCeti.pathLoopSpaceFirstHomologyAddEquiv (Path.refl x))
      (Additive.ofMul (HomotopyGroup.map (TauCeti.MooreLoopSpace.homotopyEquivPath x).toFun _
        ((TauCeti.MooreLoopSpace.homotopyGroupMulEquiv x 1).symm (Additive.toMul a)))) = _
  rw [hgrp]
  rfl

end MooreDoubleLoopFirstHomology

section FreeLoopContractibleComponent

/-- Split short exact sequence and unique product factorization for `π_{m+1}` of the
contractible component `TauCeti.contractibleLoops Q` of the free loop space `C(Circle, Q)`. -/
theorem freeLoop_contractibleComponent_exact (Q : Type*) [TopologicalSpace Q] (x : Q) (m : ℕ) :
    let i := TauCeti.contractibleLoopHomotopyGroupHom x m
    let p := HomotopyGroup.mapHom (N := Fin (m + 1)) (TauCeti.basepointContractibleLoop (Q := Q))
      (TauCeti.basepointContractibleLoop_constContractibleLoop x)
    let s := HomotopyGroup.mapHom (N := Fin (m + 1)) (TauCeti.constContractibleLoop (Q := Q)) rfl
    Function.Injective i ∧
      i.range = p.ker ∧
      p.comp s = MonoidHom.id (π_ (m + 1) Q x) ∧
      Function.Surjective p ∧
      Function.Injective s ∧
      ∀ a : π_ (m + 1) (TauCeti.contractibleLoops Q) (TauCeti.constContractibleLoop x),
        ∃! b : π_ (m + 2) Q x, a = i b * s (p a) := by
  intro i p s
  have hinj : Function.Injective i := TauCeti.injective_contractibleLoopHomotopyGroupHom x m
  have hrange : i.range = p.ker := TauCeti.range_contractibleLoopHomotopyGroupHom x m
  have hsplit : p.comp s = MonoidHom.id (π_ (m + 1) Q x) :=
    TauCeti.mapHom_basepointContractibleLoop_comp_mapHom_constContractibleLoop x
  have hsurj : Function.Surjective p := by
    intro c
    refine ⟨s c, ?_⟩
    simpa [MonoidHom.comp_apply] using DFunLike.congr_fun hsplit c
  have hsinj : Function.Injective s := by
    intro c₁ c₂ h
    have h1 := congrArg p h
    calc
      c₁ = (p.comp s) c₁ := by rw [hsplit]; rfl
      _ = p (s c₁) := rfl
      _ = p (s c₂) := h1
      _ = (p.comp s) c₂ := rfl
      _ = c₂ := by rw [hsplit]; rfl
  refine ⟨hinj, hrange, hsplit, hsurj, hsinj, ?_⟩
  intro a
  have hker : a * (s (p a))⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    have hps : p (s (p a)) = p a := by
      simpa [MonoidHom.comp_apply] using DFunLike.congr_fun hsplit (p a)
    rw [hps, mul_inv_cancel]
  rw [← hrange] at hker
  rcases hker with ⟨b, hb⟩
  refine ⟨b, ?_, ?_⟩
  · have := congrArg (· * s (p a)) hb
    simpa [mul_assoc] using this.symm
  · intro b' hb'
    apply hinj
    have hmul : i b' * s (p a) = i b * s (p a) := hb'.symm.trans (by
      have := congrArg (· * s (p a)) hb
      simpa [mul_assoc] using this.symm)
    exact mul_right_cancel hmul

/-- Transport of the contractible-component split exact sequence to
`MooreFreeLoopSpace.contractibleLoops`. -/
theorem mooreFreeLoop_contractibleComponent_exact (Q : Type*) [TopologicalSpace Q]
    (x : Q) (m : ℕ) :
    let e := TauCeti.MooreFreeLoopSpace.homotopyEquivContractibleLoops Q
    let he : e.toFun (TauCeti.MooreFreeLoopSpace.constContractible x) =
      TauCeti.constContractibleLoop x := by
      change (TauCeti.MooreFreeLoopSpace.homotopyEquivContractibleLoops Q)
          (TauCeti.MooreFreeLoopSpace.constContractible x) =
        TauCeti.constContractibleLoop x
      rw [TauCeti.MooreFreeLoopSpace.homotopyEquivContractibleLoops_apply,
        TauCeti.MooreFreeLoopSpace.toCircleMapContractible_constContractible]
    Function.Bijective
      (HomotopyGroup.map (N := Fin (m + 1)) e.toFun he) := by
  intro e he
  have hgeneral : ∀ (y : TauCeti.contractibleLoops Q)
      (hy : e.toFun (TauCeti.MooreFreeLoopSpace.constContractible x) = y),
      Function.Bijective (HomotopyGroup.map (N := Fin (m + 1)) e.toFun hy) := by
    rintro y rfl
    exact HomotopyGroup.map_bijective_of_homotopyEquiv (N := Fin (m + 1)) e
      (TauCeti.MooreFreeLoopSpace.constContractible x)
  exact hgeneral _ he

private theorem map_homotopyGroupEquivOfPath_of_eq {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {a₀ a₁ : A} {b₀ b₁ : B} (F : C(A, B)) (p : Path a₀ a₁)
    (hx : F a₀ = b₀) (hy : F a₁ = b₁) (m : ℕ) (u : π_ (m + 1) A a₀) :
    HomotopyGroup.map F hy (TauCeti.homotopyGroupEquivOfPath p u) =
      TauCeti.homotopyGroupEquivOfPath ((p.map F.continuous).cast hx.symm hy.symm)
        (HomotopyGroup.map F hx u) := by
  subst hx
  subst hy
  exact TauCeti.map_homotopyGroupEquivOfPath F p u

/-- Basepoint-change transport along a path `γ : Path x y` commutes with the free-loop
contractible-component splitting and fiber inclusion. -/
theorem freeLoop_fiberTransport_compat (Q : Type*) [TopologicalSpace Q] {x y : Q}
    (γ : Path x y) (m : ℕ) :
    let γL : Path (TauCeti.constContractibleLoop x) (TauCeti.constContractibleLoop y) :=
      γ.map TauCeti.constContractibleLoop.continuous
    (∀ a : π_ (m + 1) (TauCeti.contractibleLoops Q) (TauCeti.constContractibleLoop x),
        HomotopyGroup.map TauCeti.basepointContractibleLoop
          (TauCeti.basepointContractibleLoop_constContractibleLoop y)
          (TauCeti.homotopyGroupMulEquivOfPath γL a) =
        TauCeti.homotopyGroupMulEquivOfPath
          ((γL.map TauCeti.basepointContractibleLoop.continuous).cast
            (TauCeti.basepointContractibleLoop_constContractibleLoop x).symm
            (TauCeti.basepointContractibleLoop_constContractibleLoop y).symm)
          (HomotopyGroup.map TauCeti.basepointContractibleLoop
            (TauCeti.basepointContractibleLoop_constContractibleLoop x) a)) ∧
      (∀ c : π_ (m + 1) Q x,
        HomotopyGroup.map TauCeti.constContractibleLoop rfl
          (TauCeti.homotopyGroupMulEquivOfPath γ c) =
        TauCeti.homotopyGroupMulEquivOfPath γL
          (HomotopyGroup.map TauCeti.constContractibleLoop rfl c)) := by
  intro γL
  refine ⟨?_, ?_⟩
  · intro a
    simp only [TauCeti.homotopyGroupMulEquivOfPath_apply,
      ← TauCeti.homotopyGroupEquivOfPath_apply]
    exact map_homotopyGroupEquivOfPath_of_eq TauCeti.basepointContractibleLoop γL
      (TauCeti.basepointContractibleLoop_constContractibleLoop x)
      (TauCeti.basepointContractibleLoop_constContractibleLoop y) m a
  · intro c
    simp only [TauCeti.homotopyGroupMulEquivOfPath_apply]
    have hnat := TauCeti.map_homotopyGroupEquivOfPath (N := Fin (m + 1))
      TauCeti.constContractibleLoop γ c
    simpa [TauCeti.homotopyGroupEquivOfPath_apply, γL] using hnat

end FreeLoopContractibleComponent

section CompactImageFactorization

/-- Unrolling `BasedMap (ReducedSuspension X x₀) Z (basepoint x₀) z₀` to `C(I × X, Z)` by
precomposing with the quotient map `ReducedSuspension.mk x₀` is a topological embedding. -/
theorem isEmbedding_basedSuspensionUnroll (X : Type*) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] (x₀ : X) (Z : Type*) [TopologicalSpace Z] (z₀ : Z) :
    Topology.IsEmbedding
      (fun Φ : TauCeti.BasedMap (TauCeti.ReducedSuspension X x₀) Z
          (TauCeti.ReducedSuspension.basepoint x₀) z₀ =>
        Φ.1.comp (TauCeti.ReducedSuspension.mk x₀)) :=
  (TauCeti.ReducedSuspension.isEmbedding_precomp_mk x₀).comp
    Topology.IsEmbedding.subtypeVal

/-- Exact characterization of the image of `isEmbedding_basedSuspensionUnroll`. -/
theorem range_basedSuspensionUnroll (X : Type*) [TopologicalSpace X]
    (x₀ : X) (Z : Type*) [TopologicalSpace Z] (z₀ : Z) :
    Set.range
        (fun Φ : TauCeti.BasedMap (TauCeti.ReducedSuspension X x₀) Z
            (TauCeti.ReducedSuspension.basepoint x₀) z₀ =>
          Φ.1.comp (TauCeti.ReducedSuspension.mk x₀)) =
      {g : C(I × X, Z) |
        (∀ x, g (0, x) = z₀) ∧ (∀ x, g (1, x) = z₀) ∧ (∀ t, g (t, x₀) = z₀)} := by
  ext g
  constructor
  · rintro ⟨Φ, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x
      simpa [TauCeti.ReducedSuspension.mk_zero] using Φ.2
    · intro x
      simpa [TauCeti.ReducedSuspension.mk_one] using Φ.2
    · intro t
      simpa [TauCeti.ReducedSuspension.mk_basepoint] using Φ.2
  · rintro ⟨h0, h1, hx⟩
    refine ⟨⟨TauCeti.ReducedSuspension.lift g z₀ h0 h1 hx,
      TauCeti.ReducedSuspension.lift_basepoint g z₀ h0 h1 hx⟩, ?_⟩
    ext ⟨t, x⟩
    exact TauCeti.ReducedSuspension.lift_mk g z₀ h0 h1 hx (t, x)

/-- Compact-image lifting and based-loop factorization for `ReducedSuspension X x₀`:
every compact subset `K ⊆ Σ X` lifts to a compact subset `C ⊆ I × X`, matching compact-open
neighborhoods under `basedMapCurryHomeomorph` and embedding `Map_*(Σ X, Z)` into `C(I × X, Z)`. -/
theorem compactImage_basedLoop_factorization (X : Type*) [TopologicalSpace X] [T2Space X]
    [CWComplex (Set.univ : Set X)] (x₀ : X) (Z : Type*) [TopologicalSpace Z] (z₀ : Z) :
    Topology.IsEmbedding
        (fun Φ : TauCeti.BasedMap (TauCeti.ReducedSuspension X x₀) Z
            (TauCeti.ReducedSuspension.basepoint x₀) z₀ =>
          Φ.1.comp (TauCeti.ReducedSuspension.mk x₀)) ∧
      (∀ {K : Set (TauCeti.ReducedSuspension X x₀)}, IsCompact K →
        ∃ C : Set (I × X), IsCompact C ∧ TauCeti.ReducedSuspension.mk x₀ '' C = K ∧
          ∀ (U : Set Z)
            (Φ : TauCeti.BasedMap (TauCeti.ReducedSuspension X x₀) Z
              (TauCeti.ReducedSuspension.basepoint x₀) z₀),
            Φ.1 '' K ⊆ U ↔
              ∀ p ∈ C,
                ((TauCeti.ReducedSuspension.basedMapCurryHomeomorph X x₀ Z z₀ Φ).1 p.2) p.1 ∈
                  U) ∧
      (∀ (g : C(I × X, Z)),
        (∀ x, g (0, x) = z₀) → (∀ x, g (1, x) = z₀) → (∀ t, g (t, x₀) = z₀) →
        ∃! Ψ : TauCeti.BasedMap X (LoopSpace Z z₀) x₀ (Path.refl z₀),
          ∀ (t : I) (x : X), (Ψ.1 x) t = g (t, x)) := by
  refine ⟨isEmbedding_basedSuspensionUnroll X x₀ Z z₀, ?_, ?_⟩
  · intro K hK
    obtain ⟨C, hC, hmk⟩ := TauCeti.ReducedSuspension.exists_isCompact_image_eq x₀ hK
    refine ⟨C, hC, hmk, fun U Φ => ?_⟩
    rw [← hmk]
    constructor
    · intro hsub p hp
      have hmem : TauCeti.ReducedSuspension.mk x₀ p ∈ TauCeti.ReducedSuspension.mk x₀ '' C :=
        ⟨p, hp, rfl⟩
      have hu := hsub ⟨_, hmem, rfl⟩
      simpa [TauCeti.ReducedSuspension.basedMapCurryHomeomorph_apply,
        TauCeti.ReducedSuspension.curry_apply] using hu
    · intro hCsub y hy
      rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      simpa [TauCeti.ReducedSuspension.basedMapCurryHomeomorph_apply,
        TauCeti.ReducedSuspension.curry_apply] using hCsub p hp
  · intro g h0 h1 hx
    let Φ : TauCeti.BasedMap (TauCeti.ReducedSuspension X x₀) Z
        (TauCeti.ReducedSuspension.basepoint x₀) z₀ :=
      ⟨TauCeti.ReducedSuspension.lift g z₀ h0 h1 hx,
        TauCeti.ReducedSuspension.lift_basepoint g z₀ h0 h1 hx⟩
    refine ⟨TauCeti.ReducedSuspension.basedMapCurryHomeomorph X x₀ Z z₀ Φ, ?_, ?_⟩
    · intro t x
      simp [Φ, TauCeti.ReducedSuspension.basedMapCurryHomeomorph_apply,
        TauCeti.ReducedSuspension.curry_apply, TauCeti.ReducedSuspension.lift_mk]
    · intro Ψ hΨ
      ext x t
      simp [Φ, TauCeti.ReducedSuspension.basedMapCurryHomeomorph_apply,
        TauCeti.ReducedSuspension.curry_apply, TauCeti.ReducedSuspension.lift_mk, hΨ t x]

end CompactImageFactorization

section Witnesses

/-- Non-degenerate witness on `Circle`: `Σ Bool ≃ₜ Circle` has nontrivial `π₁` and
`BasedMap Circle Circle 1 1` has nontrivial `π₀`. -/
private theorem witness_basedCircle_suspensionCurry_circle :
    Nontrivial (TauCeti.ReducedSuspension Bool false) ∧
      Nonempty (FundamentalGroup (TauCeti.ReducedSuspension Bool false)
        (TauCeti.ReducedSuspension.basepoint false) ≃* Multiplicative ℤ) := by
  refine ⟨TauCeti.instNontrivialReducedSuspensionBool, ⟨?_⟩⟩
  exact (FundamentalGroup.homeomorphMulEquivOfEq
    reducedSuspensionBoolHomeomorphCircle reducedSuspensionBoolHomeomorphCircle_basepoint).trans
    (Circle.fundamentalGroupMulEquiv 1)

/-- Non-degenerate witness on `S³`: `Subsingleton (π_ 2 S³ x)` and `Nontrivial (π_ 3 S³ x)`
hold simultaneously, giving a nontrivial Hurewicz `H₁(Ω²_M S³) ≃+ ℤ`. -/
private theorem witness_sphere3_hurewicz_and_firstHomology {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis (Fin 4) ℝ E) (x : Metric.sphere (0 : E) 1) :
    Subsingleton (π_ 2 (Metric.sphere (0 : E) 1) x) ∧
      Nontrivial (π_ 3 (Metric.sphere (0 : E) 1) x) ∧
      Nonempty (((singularChains ℤ).obj (TopCat.of
        (MooreLoopSpace (MooreLoopSpace (Metric.sphere (0 : E) 1) x) 1))).homology 1 ≃+ ℤ) := by
  have hfin : Module.finrank ℝ E = 4 := by
    rw [b.toBasis.equivFun.finrank_eq]
    simp
  have hsub : Subsingleton (π_ 2 (Metric.sphere (0 : E) 1) x) := by
    have h := TauCeti.subsingleton_homotopyGroup_sphere_of_lt (E := E) (n := 3) hfin
      (N := Fin 2) (by simp) x
    simpa [HomotopyGroup] using h
  have hnt : Nontrivial (π_ 3 (Metric.sphere (0 : E) 1) x) :=
    TauCeti.nontrivial_homotopyGroup_sphere (E := E) (n := 1) hfin x
  exact ⟨hsub, hnt, ⟨TauCeti.MooreLoopSpace.doubleFirstHomologySphereAddEquiv b x⟩⟩

/-- Non-degenerate witness for `freeLoop_contractibleComponent_exact` on `Circle` (nontrivial
base `π₁(Circle, 1)`). -/
private theorem witness_circle_freeLoop_nontrivial_section :
    Nontrivial (π_ 1 (TauCeti.contractibleLoops Circle) (TauCeti.constContractibleLoop 1)) := by
  have hs := (freeLoop_contractibleComponent_exact Circle (1 : Circle) 0).2.2.2.2.1
  have hnt : Nontrivial (π_ 1 Circle (1 : Circle)) := by
    let e := (HomotopyGroup.pi1MulEquivFundamentalGroup (X := Circle) (x := 1)).trans
      (Circle.fundamentalGroupMulEquiv 1)
    exact e.symm.injective.nontrivial
  exact hs.nontrivial

end Witnesses

end

end PaperLib.AlgebraicTopology.MooreLoopSuspensionInterop
