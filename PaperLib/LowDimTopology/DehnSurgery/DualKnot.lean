module

public import PaperLib.LowDimTopology.DehnSurgery.SlopeDistance
public import TauCeti.LowDimTopology.DehnSurgery.Orientation
public import TauCeti.LowDimTopology.DehnSurgery.Unknot

import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Circle.TorusHomotopy
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Dual Knots and Reversibility of Dehn Surgery

Let `h : IsSolidTorusNeighborhood f Φ` be a solid-torus neighbourhood of a knot `f : Circle → X` in
a Hausdorff space `X`, and let `F : DehnFilling h s Y` be a Dehn filling of the exterior of `Φ`
along a slope `s` inside a topological space `Y`.

1. **The dual knot and dual solid-torus neighbourhood**: the core circle
   `F.dualKnot : z ↦ F.solidTorusEmbedding (0, z)` of the filling solid torus is a closedly
   embedded knot in `Y`, and `F.solidTorusEmbedding` is a solid-torus neighbourhood of `F.dualKnot`
   whose open tube is `(range F.exteriorEmbedding)ᶜ` and whose closed exterior is
   `range F.exteriorEmbedding`, homeomorphic to `knotExterior (Φ := Φ)` via
   `F.dualExteriorHomeomorph` (and on open exteriors via `F.dualOpenExteriorHomeomorph` when `Y` is
   Hausdorff).
2. **Topological transfer across Dehn surgery**: `Y` is compact if and only if `X` is compact,
   connected if and only if `X` (or `knotExterior (Φ := Φ)`) is connected, and path-connected
   whenever `knotExterior (Φ := Φ)` is path-connected.
3. **Reversibility of Dehn surgery and symmetric orientation compatibility**: when `Y` is Hausdorff,
   drilling `F.solidTorusEmbedding` out of `Y` and refilling along the dual slope
   `F.dualSlope = hDual.fillingSlope F.gluing.symm` via `F.gluing.symm` recovers `X` as a Dehn
   filling `F.dualDehnFilling` with dual knot `f`. On the common boundary torus, the induced
   first-homology isomorphism `F.dualBoundaryHomologyEquiv` sends the meridian of `h` to
   `F.dualSlope` and the surgery slope `s` to the meridian of `hDual`, double dualization recovers
   the original solid-torus embedding, gluing, dual knot, and exterior embedding, and homological
   orientation compatibility is symmetric between `F` and `F.dualDehnFilling`.

## Main declarations

* `TauCeti.DehnFilling.dualKnot`: the core knot `z ↦ F.solidTorusEmbedding (0, z)` in `Y`.
* `TauCeti.DehnFilling.isSolidTorusNeighborhood_solidTorusEmbedding`: the filling solid torus as a
  solid-torus neighbourhood of `F.dualKnot`.
* `TauCeti.DehnFilling.dualExteriorHomeomorph`,
  `TauCeti.DehnFilling.dualOpenExteriorHomeomorph`: homeomorphisms between the original and dual
  closed and open knot exteriors.
* `TauCeti.DehnFilling.compactSpace_iff`,
  `TauCeti.DehnFilling.connectedSpace_of_connectedSpace_exterior`,
  `TauCeti.DehnFilling.pathConnectedSpace_of_pathConnectedSpace_exterior`: transfer of compactness,
  connectedness, and path-connectedness across Dehn filling.
* `TauCeti.DehnFilling.dualSlope`, `TauCeti.DehnFilling.dualDehnFilling`: the dual surgery slope and
  reverse Dehn filling recovering `X` from `Y`.
* `TauCeti.DehnFilling.dualFrontierHomeomorph`,
  `TauCeti.DehnFilling.dualBoundaryHomologyEquiv`,
  `TauCeti.DehnFilling.congr_dualBoundaryHomologyEquiv_meridian`,
  `TauCeti.DehnFilling.congr_dualBoundaryHomologyEquiv_slope`,
  `TauCeti.DehnFilling.distance_meridian_dualSlope`: boundary-torus homeomorphism, first singular
  homology isomorphism, meridian-slope exchange formulas, and meridian-slope distance invariance.
* `TauCeti.DehnFilling.isOrientationCompatible_dualDehnFilling_iff`: symmetry of homological
  orientation compatibility under dual-knot drilling.
-/

public section

noncomputable section

open CategoryTheory Metric Module Set Function Topology
open ContinuousMap (singularHomologyMap singularHomologyMap_comp singularHomologyMap_id
  singularHomologyMap_eq_of_homotopic singularHomologyMap_torusClass)

namespace TauCeti

/-! ### 1. Dual knot and dual solid-torus neighbourhood -/

namespace DehnFilling

section General

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}
  {h : IsSolidTorusNeighborhood f Φ} {s : Slope h.framedBoundaryTorus.H}
  {Y : Type*} [TopologicalSpace Y]

/-- The **dual knot** (or surgery core) of a Dehn filling `F`: the core circle
`z ↦ F.solidTorusEmbedding (0, z)` of the attached solid torus inside the filled space `Y`. -/
def dualKnot (F : DehnFilling h s Y) : Circle → Y := fun z ↦ F.solidTorusEmbedding (0, z)

/-- Definitional unfolding of `TauCeti.DehnFilling.dualKnot`. -/
theorem dualKnot_def (F : DehnFilling h s Y) :
    F.dualKnot = fun z ↦ F.solidTorusEmbedding (0, z) := (rfl)

/-- Evaluating `F.dualKnot` at `z : Circle` yields `F.solidTorusEmbedding (0, z)`. -/
@[simp, grind =] theorem dualKnot_apply (F : DehnFilling h s Y) (z : Circle) :
    F.dualKnot z = F.solidTorusEmbedding (0, z) := (rfl)

/-- Transporting a Dehn filling along a homeomorphism composes the dual knot with that
homeomorphism. -/
@[simp] theorem transHomeomorph_dualKnot (F : DehnFilling h s Y) {Y' : Type*} [TopologicalSpace Y']
    (e : Y ≃ₜ Y') : (F.transHomeomorph e).dualKnot = e ∘ F.dualKnot := by
  ext z
  rw [dualKnot_apply, F.transHomeomorph_solidTorusEmbedding, Function.comp_apply,
    Function.comp_apply, dualKnot_apply]

/-- The dual knot of a Dehn filling is continuous. -/
theorem continuous_dualKnot (F : DehnFilling h s Y) : Continuous F.dualKnot :=
  F.isClosedEmbedding_solidTorusEmbedding.continuous.comp
    (continuous_const.prodMk continuous_id)

/-- The dual knot of a Dehn filling is a closed topological embedding into `Y`, without any
separation assumption on `Y`. -/
theorem isClosedEmbedding_dualKnot (F : DehnFilling h s Y) : IsClosedEmbedding F.dualKnot :=
  F.isClosedEmbedding_solidTorusEmbedding.comp <|
    (continuous_const.prodMk continuous_id).isClosedEmbedding fun _ _ hz ↦ congrArg Prod.snd hz

/-- The dual knot of a Dehn filling is a topological embedding into `Y`. -/
theorem isEmbedding_dualKnot (F : DehnFilling h s Y) : IsEmbedding F.dualKnot :=
  F.isClosedEmbedding_dualKnot.isEmbedding

/-- The dual knot of a Dehn filling is injective. -/
theorem dualKnot_injective (F : DehnFilling h s Y) : Injective F.dualKnot :=
  F.isClosedEmbedding_dualKnot.injective

/-- The image of the dual knot is the core `{0} × S¹` inside the filling solid torus. -/
theorem range_dualKnot (F : DehnFilling h s Y) :
    range F.dualKnot = F.solidTorusEmbedding '' {p : SolidTorus | (p.1 : ℂ) = 0} := by
  ext y
  refine ⟨?_, fun ⟨p, hp, hy⟩ ↦ ⟨p.2, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(0, z), by simp, rfl⟩
  · rw [← hy, dualKnot_apply]
    exact congrArg F.solidTorusEmbedding (Prod.ext (Subtype.ext hp.symm) rfl)

/-- **Complement of the knot exterior in a Dehn filling.** The open filling solid torus is the
exact complement of the embedded closed knot exterior inside `Y`. -/
theorem image_solidTorusEmbedding_setOf_norm_lt_one (F : DehnFilling h s Y) :
    F.solidTorusEmbedding '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} =
      (range F.exteriorEmbedding)ᶜ := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩ ⟨x, hx⟩
    obtain ⟨q, rfl, -⟩ := F.exteriorEmbedding_eq_solidTorusEmbedding_iff.1 hx
    rw [mem_ofPred_eq, SolidTorus.coe_boundaryInclusion_fst, Circle.norm_coe] at hp
    exact lt_irrefl (1 : ℝ) hp
  · intro hy
    obtain ⟨p, rfl⟩ := (eq_univ_iff_forall.1 F.range_union_range y).resolve_left hy
    refine ⟨p, (mem_closedBall_zero_iff.mp p.1.2).lt_of_ne fun hnorm ↦ hy ?_, rfl⟩
    have hp : p ∈ range SolidTorus.boundaryInclusion := by
      rw [SolidTorus.range_boundaryInclusion]; exact hnorm
    obtain ⟨q, rfl⟩ := hp
    exact ⟨h.exteriorBoundaryInclusion (F.gluing q),
      F.exteriorEmbedding_exteriorBoundaryInclusion q⟩

/-- The open filling solid torus is open in the filled space `Y`. -/
theorem isOpen_image_solidTorusEmbedding (F : DehnFilling h s Y) :
    IsOpen (F.solidTorusEmbedding '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1}) := by
  rw [F.image_solidTorusEmbedding_setOf_norm_lt_one]
  exact F.isClosedEmbedding_exteriorEmbedding.isClosed_range.isOpen_compl

/-- **Dual solid-torus neighbourhood.** The filling solid-torus embedding `F.solidTorusEmbedding`
is a solid-torus neighbourhood of the dual knot `F.dualKnot` in `Y`. -/
theorem isSolidTorusNeighborhood_solidTorusEmbedding (F : DehnFilling h s Y) :
    IsSolidTorusNeighborhood F.dualKnot F.solidTorusEmbedding where
  isEmbedding := F.isClosedEmbedding_solidTorusEmbedding.isEmbedding
  apply_zero _ := rfl
  isOpen_image := F.isOpen_image_solidTorusEmbedding

/-- The closed knot exterior of the dual solid-torus neighbourhood in `Y` is the image of the
original knot exterior under `F.exteriorEmbedding`. -/
@[simp] theorem knotExterior_solidTorusEmbedding (F : DehnFilling h s Y) :
    knotExterior (Φ := F.solidTorusEmbedding) = range F.exteriorEmbedding := by
  ext y
  rw [mem_knotExterior, F.image_solidTorusEmbedding_setOf_norm_lt_one, mem_compl_iff, not_not]

/-- **Homeomorphism between the original and dual closed knot exteriors.** Restricting
`F.exteriorEmbedding` onto its range identifies `knotExterior (Φ := Φ)` homeomorphically with the
exterior `knotExterior (Φ := F.solidTorusEmbedding)` of the dual knot in `Y`. -/
def dualExteriorHomeomorph (F : DehnFilling h s Y) :
    knotExterior (Φ := Φ) ≃ₜ knotExterior (Φ := F.solidTorusEmbedding) :=
  F.isClosedEmbedding_exteriorEmbedding.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr F.knotExterior_solidTorusEmbedding.symm)

/-- As a point of `Y`, `F.dualExteriorHomeomorph x` coincides with `F.exteriorEmbedding x`. -/
@[simp] theorem coe_dualExteriorHomeomorph_apply (F : DehnFilling h s Y)
    (x : knotExterior (Φ := Φ)) :
    (F.dualExteriorHomeomorph x : Y) = F.exteriorEmbedding x := by
  simp only [dualExteriorHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    IsEmbedding.toHomeomorph_apply_coe]

/-- Applying `F.exteriorEmbedding` after `F.dualExteriorHomeomorph.symm` recovers the subtype
coercion to `Y`. -/
@[simp] theorem exteriorEmbedding_dualExteriorHomeomorph_symm_apply (F : DehnFilling h s Y)
    (y : knotExterior (Φ := F.solidTorusEmbedding)) :
    F.exteriorEmbedding (F.dualExteriorHomeomorph.symm y) = (y : Y) := by
  rw [← F.coe_dualExteriorHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- On the parametrized boundary torus, `F.dualExteriorHomeomorph` acts by `F.gluing.symm`. -/
@[simp] theorem dualExteriorHomeomorph_exteriorBoundaryInclusion (F : DehnFilling h s Y)
    (q : Circle × Circle) :
    F.dualExteriorHomeomorph (h.exteriorBoundaryInclusion q) =
      F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorBoundaryInclusion
        (F.gluing.symm q) := by
  apply Subtype.ext
  rw [F.coe_dualExteriorHomeomorph_apply,
    IsSolidTorusNeighborhood.coe_exteriorBoundaryInclusion_apply,
    ← F.exteriorEmbedding_exteriorBoundaryInclusion, Homeomorph.apply_symm_apply]

/-- On the parametrized dual boundary torus, `F.dualExteriorHomeomorph.symm` acts by `F.gluing`. -/
@[simp] theorem dualExteriorHomeomorph_symm_exteriorBoundaryInclusion (F : DehnFilling h s Y)
    (q : Circle × Circle) :
    F.dualExteriorHomeomorph.symm
        (F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorBoundaryInclusion q) =
      h.exteriorBoundaryInclusion (F.gluing q) := by
  rw [Homeomorph.symm_apply_eq, F.dualExteriorHomeomorph_exteriorBoundaryInclusion,
    Homeomorph.symm_apply_apply]

end General

section OpenExterior

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}
  {h : IsSolidTorusNeighborhood f Φ} {s : Slope h.framedBoundaryTorus.H}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y]

private theorem openExteriorEmbedding_mem_openExterior (F : DehnFilling h s Y)
    (x : h.openExterior) :
    F.openExteriorEmbedding x ∈
      (F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior : Set Y) := by
  rw [F.isSolidTorusNeighborhood_solidTorusEmbedding.coe_openExterior,
    ← F.range_openExteriorEmbedding]
  exact mem_range_self x

private theorem dualExteriorHomeomorph_symm_mem_openExterior (F : DehnFilling h s Y)
    (y : F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior) :
    (F.dualExteriorHomeomorph.symm
        ⟨y, F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior_subset_knotExterior y.2⟩ :
      X) ∈ (h.openExterior : Set X) := by
  rw [h.coe_openExterior, mem_compl_iff]
  rintro ⟨p, hp⟩
  set y' : knotExterior (Φ := F.solidTorusEmbedding) :=
    ⟨y, F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior_subset_knotExterior y.2⟩
  have hz : Φ p ∈ knotExterior (Φ := Φ) := hp ▸ (F.dualExteriorHomeomorph.symm y').2
  have hpB : p ∈ range SolidTorus.boundaryInclusion := by
    rw [SolidTorus.range_boundaryInclusion]
    exact le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
      (not_lt.mp fun hlt ↦ mem_knotExterior.mp hz ⟨p, hlt, rfl⟩)
  obtain ⟨q, rfl⟩ := hpB
  have hsymm : F.dualExteriorHomeomorph.symm y' = h.exteriorBoundaryInclusion q :=
    Subtype.ext (by rw [h.coe_exteriorBoundaryInclusion_apply]; exact hp.symm)
  have hy' : y' =
      F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorBoundaryInclusion
        (F.gluing.symm q) := by
    rw [← F.dualExteriorHomeomorph.apply_symm_apply y', hsymm,
      F.dualExteriorHomeomorph_exteriorBoundaryInclusion]
  have hyval : (y : Y) =
      F.solidTorusEmbedding (SolidTorus.boundaryInclusion (F.gluing.symm q)) := by
    have hval := congrArg Subtype.val hy'
    rwa [IsSolidTorusNeighborhood.coe_exteriorBoundaryInclusion_apply] at hval
  exact F.isSolidTorusNeighborhood_solidTorusEmbedding.mem_openExterior.mp y.2
    ⟨SolidTorus.boundaryInclusion (F.gluing.symm q), hyval.symm⟩

/-- **Homeomorphism between the original and dual open knot exteriors.** When `Y` is Hausdorff,
`F.openExteriorEmbedding` restricts to a homeomorphism between `h.openExterior` and the open
exterior of the dual solid-torus neighbourhood in `Y`. -/
def dualOpenExteriorHomeomorph (F : DehnFilling h s Y) :
    h.openExterior ≃ₜ F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior where
  toFun x := ⟨F.openExteriorEmbedding x, F.openExteriorEmbedding_mem_openExterior x⟩
  invFun y := ⟨(F.dualExteriorHomeomorph.symm
    ⟨y, F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior_subset_knotExterior y.2⟩ : X),
    F.dualExteriorHomeomorph_symm_mem_openExterior y⟩
  left_inv x := by
    have hx : (⟨F.openExteriorEmbedding x,
        F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior_subset_knotExterior
          (F.openExteriorEmbedding_mem_openExterior x)⟩ :
          knotExterior (Φ := F.solidTorusEmbedding)) =
        F.dualExteriorHomeomorph ⟨x, h.openExterior_subset_knotExterior x.2⟩ :=
      Subtype.ext ((F.openExteriorEmbedding_apply x).trans
        (F.coe_dualExteriorHomeomorph_apply ⟨x, h.openExterior_subset_knotExterior x.2⟩).symm)
    exact SetCoe.ext (congrArg (Subtype.val (p := (· ∈ knotExterior (Φ := Φ))))
      ((congrArg F.dualExteriorHomeomorph.symm hx).trans
        (F.dualExteriorHomeomorph.symm_apply_apply _)))
  right_inv y := SetCoe.ext <| by
    change F.openExteriorEmbedding ⟨(F.dualExteriorHomeomorph.symm
      ⟨y, F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior_subset_knotExterior y.2⟩ : X),
      F.dualExteriorHomeomorph_symm_mem_openExterior y⟩ = (y : Y)
    rw [F.openExteriorEmbedding_apply]
    exact F.exteriorEmbedding_dualExteriorHomeomorph_symm_apply
      ⟨y, F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior_subset_knotExterior y.2⟩
  continuous_toFun := F.isOpenEmbedding_openExteriorEmbedding.continuous.subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp
      (F.dualExteriorHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _

/-- As a point of `Y`, `F.dualOpenExteriorHomeomorph x` agrees with `F.openExteriorEmbedding x`. -/
@[simp]
theorem coe_dualOpenExteriorHomeomorph_apply (F : DehnFilling h s Y) (x : h.openExterior) :
    (F.dualOpenExteriorHomeomorph x : Y) = F.openExteriorEmbedding x := (rfl)

/-- As a point of `X`, `F.dualOpenExteriorHomeomorph.symm y` agrees with
`F.dualExteriorHomeomorph.symm y`. -/
@[simp]
theorem coe_dualOpenExteriorHomeomorph_symm_apply (F : DehnFilling h s Y)
    (y : F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior) :
    (F.dualOpenExteriorHomeomorph.symm y : X) =
      (F.dualExteriorHomeomorph.symm
        ⟨y,
          F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior_subset_knotExterior y.2⟩ :
        X) := (rfl)

end OpenExterior

end DehnFilling

namespace IsSolidTorusNeighborhood

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}

/-- The dual knot of the trivial meridional Dehn filling is the original knot `f`. -/
@[simp]
theorem meridianDehnFilling_dualKnot (h : IsSolidTorusNeighborhood f Φ) :
    h.meridianDehnFilling.dualKnot = f := by
  ext z; rw [DehnFilling.dualKnot_apply, h.meridianDehnFilling_solidTorusEmbedding, h.apply_zero]

/-- A point on the frontier torus of the exterior of a solid-torus neighbourhood lies in the closed
knot exterior. -/
theorem frontier_compl_mem_knotExterior {Z : Type} [TopologicalSpace Z] {g : Circle → Z}
    {Ψ : SolidTorus → Z} (hΨ : IsSolidTorusNeighborhood g Ψ)
    {z : Z} (hz : z ∈ frontier (Ψ '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ) :
    z ∈ knotExterior (Φ := Ψ) := by
  rw [frontier_compl, hΨ.isOpen_image.frontier_eq] at hz
  exact mem_knotExterior.mpr hz.2

end IsSolidTorusNeighborhood

/-! ### 2. Topological transfer across Dehn surgery -/

namespace DehnFilling

section Transfer

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}
  {h : IsSolidTorusNeighborhood f Φ} {s : Slope h.framedBoundaryTorus.H}
  {Y : Type*} [TopologicalSpace Y]

private theorem isPathConnected_univ_circle : IsPathConnected (univ : Set Circle) :=
  Circle.exp_surjective.range_eq ▸ isPathConnected_range Circle.exp.continuous

private theorem pathConnectedSpace_solidTorus : PathConnectedSpace SolidTorus := by
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  have : PathConnectedSpace Circle := pathConnectedSpace_iff_univ.mpr isPathConnected_univ_circle
  infer_instance

private theorem connectedSpace_circle_prod_circle : ConnectedSpace (Circle × Circle) := by
  have : PathConnectedSpace Circle := pathConnectedSpace_iff_univ.mpr isPathConnected_univ_circle
  infer_instance

/-- **Compactness invariance under Dehn surgery.** The filled space `Y` of a Dehn filling is
compact if and only if the ambient space `X` of the original knot is compact. -/
theorem compactSpace_iff (F : DehnFilling h s Y) : CompactSpace Y ↔ CompactSpace X := by
  constructor
  · intro hY
    have : CompactSpace (knotExterior (Φ := F.solidTorusEmbedding)) :=
      isCompact_iff_compactSpace.mp
        F.isSolidTorusNeighborhood_solidTorusEmbedding.isCompact_exterior
    have : CompactSpace (knotExterior (Φ := Φ)) := F.dualExteriorHomeomorph.symm.compactSpace
    refine ⟨?_⟩
    rw [← h.meridianDehnFilling.range_union_range]
    exact (isCompact_range
      h.meridianDehnFilling.isClosedEmbedding_exteriorEmbedding.continuous).union
      (isCompact_range h.meridianDehnFilling.isClosedEmbedding_solidTorusEmbedding.continuous)
  · intro hX
    have : CompactSpace (knotExterior (Φ := Φ)) :=
      isCompact_iff_compactSpace.mp h.isCompact_exterior
    refine ⟨?_⟩
    rw [← F.range_union_range]
    exact (isCompact_range F.isClosedEmbedding_exteriorEmbedding.continuous).union
      (isCompact_range F.isClosedEmbedding_solidTorusEmbedding.continuous)

/-- **Connectedness from the knot exterior.** If the closed knot exterior `knotExterior (Φ := Φ)`
is connected, then any Dehn filling `Y` of it is connected. -/
theorem connectedSpace_of_connectedSpace_exterior [ConnectedSpace (knotExterior (Φ := Φ))]
    (F : DehnFilling h s Y) : ConnectedSpace Y := by
  have : PathConnectedSpace SolidTorus := pathConnectedSpace_solidTorus
  refine connectedSpace_iff_univ.mpr ⟨⟨F.solidTorusEmbedding (0, 1), trivial⟩, ?_⟩
  rw [← F.range_union_range]
  exact IsPreconnected.union (F.solidTorusEmbedding (SolidTorus.boundaryInclusion (1, 1)))
    ⟨h.exteriorBoundaryInclusion (F.gluing (1, 1)),
      F.exteriorEmbedding_exteriorBoundaryInclusion (1, 1)⟩
    (mem_range_self _)
    (isPreconnected_range F.isClosedEmbedding_exteriorEmbedding.continuous)
    (isPreconnected_range F.isClosedEmbedding_solidTorusEmbedding.continuous)

/-- **Path-connectedness from the knot exterior.** If the closed knot exterior
`knotExterior (Φ := Φ)` is path-connected, then any Dehn filling `Y` of it is path-connected. -/
theorem pathConnectedSpace_of_pathConnectedSpace_exterior
    [PathConnectedSpace (knotExterior (Φ := Φ))] (F : DehnFilling h s Y) :
    PathConnectedSpace Y := by
  have : PathConnectedSpace SolidTorus := pathConnectedSpace_solidTorus
  refine pathConnectedSpace_iff_univ.mpr ?_
  rw [← F.range_union_range]
  exact (isPathConnected_range F.isClosedEmbedding_exteriorEmbedding.continuous).union
    (isPathConnected_range F.isClosedEmbedding_solidTorusEmbedding.continuous)
    ⟨F.solidTorusEmbedding (SolidTorus.boundaryInclusion (1, 1)),
      ⟨h.exteriorBoundaryInclusion (F.gluing (1, 1)),
        F.exteriorEmbedding_exteriorBoundaryInclusion (1, 1)⟩,
      mem_range_self _⟩

/-- A Dehn filling `Y` is connected if and only if the closed knot exterior is connected. -/
theorem connectedSpace_iff_connectedSpace_exterior (F : DehnFilling h s Y) :
    ConnectedSpace Y ↔ ConnectedSpace (knotExterior (Φ := Φ)) := by
  refine ⟨fun hY ↦ ?_, fun hE ↦ F.connectedSpace_of_connectedSpace_exterior⟩
  have : ConnectedSpace (Circle × Circle) := connectedSpace_circle_prod_circle
  have : Nonempty (knotExterior (Φ := Φ)) := ⟨h.exteriorBoundaryInclusion (1, 1)⟩
  have : PreconnectedSpace (knotExterior (Φ := Φ)) := by
    refine preconnectedSpace_of_forall_constant fun c hc x₁ x₂ ↦ ?_
    let a : C(knotExterior (Φ := Φ), Bool) := ⟨c, hc⟩
    let b : C(SolidTorus, Bool) := ContinuousMap.const SolidTorus
      (c (h.exteriorBoundaryInclusion (F.gluing (1, 1))))
    have hab (q : Circle × Circle) :
        a (h.exteriorBoundaryInclusion (F.gluing q)) = b (SolidTorus.boundaryInclusion q) :=
      isPreconnected_univ.constant
        (hc.comp (h.isEmbedding_exteriorBoundaryInclusion.continuous.comp
          F.gluing.continuous)).continuousOn
        trivial trivial
    have hconst : (F.desc a b hab) (F.exteriorEmbedding x₁) =
        (F.desc a b hab) (F.exteriorEmbedding x₂) :=
      isPreconnected_univ.constant (F.desc a b hab).continuous.continuousOn trivial trivial
    rwa [F.desc_exteriorEmbedding, F.desc_exteriorEmbedding] at hconst
  exact ⟨inferInstance⟩

/-- **Connectedness invariance under Dehn surgery.** The filled space `Y` is connected if and only
if the ambient space `X` is connected. -/
theorem connectedSpace_iff (F : DehnFilling h s Y) : ConnectedSpace Y ↔ ConnectedSpace X :=
  F.connectedSpace_iff_connectedSpace_exterior.trans
    h.meridianDehnFilling.connectedSpace_iff_connectedSpace_exterior.symm

end Transfer

/-! ### 3. Reversibility of Dehn surgery via dual-knot drilling -/

section Reversibility

variable {X : Type} [TopologicalSpace X] [T2Space X] {f : Circle → X} {Φ : SolidTorus → X}
  {h : IsSolidTorusNeighborhood f Φ} {s : Slope h.framedBoundaryTorus.H}
  {Y : Type} [TopologicalSpace Y] [T2Space Y]

/-- The **dual surgery slope** of a Dehn filling `F`: the filling slope on the boundary torus of
the dual knot exterior in `Y` determined by the inverse gluing `F.gluing.symm`. -/
def dualSlope (F : DehnFilling h s Y) :
    Slope F.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus.H :=
  F.isSolidTorusNeighborhood_solidTorusEmbedding.fillingSlope F.gluing.symm

/-- Definitional unfolding of `TauCeti.DehnFilling.dualSlope`. -/
theorem dualSlope_def (F : DehnFilling h s Y) :
    F.dualSlope = F.isSolidTorusNeighborhood_solidTorusEmbedding.fillingSlope F.gluing.symm :=
  (rfl)

/-- **Reverse Dehn filling by drilling the dual knot.** Drilling the filling solid torus
`F.solidTorusEmbedding` out of `Y` and gluing `Φ` back along `F.gluing.symm` exhibits the original
ambient space `X` as a Dehn filling of the dual knot exterior along `F.dualSlope`. -/
def dualDehnFilling (F : DehnFilling h s Y) :
    DehnFilling F.isSolidTorusNeighborhood_solidTorusEmbedding F.dualSlope X where
  exteriorEmbedding := Subtype.val ∘ F.dualExteriorHomeomorph.symm
  isClosedEmbedding_exteriorEmbedding :=
    h.isClosed_exterior.isClosedEmbedding_subtypeVal.comp
      F.dualExteriorHomeomorph.symm.isClosedEmbedding
  solidTorusEmbedding := Φ
  isClosedEmbedding_solidTorusEmbedding := h.isClosedEmbedding
  gluing := F.gluing.symm
  exteriorEmbedding_exteriorBoundaryInclusion q := by
    rw [Function.comp_apply, F.dualExteriorHomeomorph_symm_exteriorBoundaryInclusion,
      Homeomorph.apply_symm_apply, h.coe_exteriorBoundaryInclusion_apply]
  range_union_range := by
    simpa only [F.dualExteriorHomeomorph.symm.surjective.range_comp,
      h.meridianDehnFilling_exteriorEmbedding, h.meridianDehnFilling_solidTorusEmbedding] using
      h.meridianDehnFilling.range_union_range
  range_inter_range_subset := by
    simpa only [F.dualExteriorHomeomorph.symm.surjective.range_comp,
      h.meridianDehnFilling_exteriorEmbedding, h.meridianDehnFilling_solidTorusEmbedding] using
      h.meridianDehnFilling.range_inter_range_subset
  fillingSlope_gluing := rfl

/-- The exterior embedding of `F.dualDehnFilling` is
`Subtype.val ∘ F.dualExteriorHomeomorph.symm`. -/
theorem dualDehnFilling_exteriorEmbedding (F : DehnFilling h s Y) :
    F.dualDehnFilling.exteriorEmbedding = Subtype.val ∘ F.dualExteriorHomeomorph.symm := (rfl)

/-- Pointwise evaluation of `F.dualDehnFilling.exteriorEmbedding`. -/
@[simp]
theorem dualDehnFilling_exteriorEmbedding_apply (F : DehnFilling h s Y)
    (y : knotExterior (Φ := F.solidTorusEmbedding)) :
    F.dualDehnFilling.exteriorEmbedding y = (F.dualExteriorHomeomorph.symm y : X) := (rfl)

/-- The solid-torus embedding of `F.dualDehnFilling` is the original neighbourhood `Φ`. -/
@[simp]
theorem dualDehnFilling_solidTorusEmbedding (F : DehnFilling h s Y) :
    F.dualDehnFilling.solidTorusEmbedding = Φ := (rfl)

/-- The boundary gluing of `F.dualDehnFilling` is `F.gluing.symm`. -/
@[simp]
theorem dualDehnFilling_gluing (F : DehnFilling h s Y) :
    F.dualDehnFilling.gluing = F.gluing.symm := (rfl)

/-- The dual knot of the reverse Dehn filling `F.dualDehnFilling` is the original knot `f`. -/
@[simp]
theorem dualDehnFilling_dualKnot (F : DehnFilling h s Y) :
    F.dualDehnFilling.dualKnot = f := by
  ext z; rw [dualKnot_apply, dualDehnFilling_solidTorusEmbedding, h.apply_zero]

/-- Pointwise evaluation of `F.dualDehnFilling.openExteriorEmbedding`. -/
theorem dualDehnFilling_openExteriorEmbedding_apply (F : DehnFilling h s Y)
    (y : F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior) :
    F.dualDehnFilling.openExteriorEmbedding y = (F.dualOpenExteriorHomeomorph.symm y : X) := by
  rw [openExteriorEmbedding_apply, dualDehnFilling_exteriorEmbedding_apply,
    coe_dualOpenExteriorHomeomorph_symm_apply]

/-- **Homeomorphism between the original and dual boundary tori.** Comparing the frontier
parametrizations through `F.gluing.symm` identifies the boundary torus of `h` in `X` with the
boundary torus of `F.isSolidTorusNeighborhood_solidTorusEmbedding` in `Y`, acting on ambient points
as `F.exteriorEmbedding`. -/
def dualFrontierHomeomorph (F : DehnFilling h s Y) :
    h.framedBoundaryTorus.torus.carrier ≃ₜ
      F.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus.torus.carrier :=
  h.exteriorFrontierHomeomorph.symm.trans
    (F.gluing.symm.trans
      F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph)

/-- Definitional unfolding of `TauCeti.DehnFilling.dualFrontierHomeomorph`. -/
theorem dualFrontierHomeomorph_def (F : DehnFilling h s Y) :
    F.dualFrontierHomeomorph =
      h.exteriorFrontierHomeomorph.symm.trans
        (F.gluing.symm.trans
          F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph) := (rfl)

/-- `F.dualFrontierHomeomorph` intertwines the exterior frontier parametrizations via
`F.gluing.symm`. -/
@[simp]
theorem dualFrontierHomeomorph_exteriorFrontierHomeomorph (F : DehnFilling h s Y)
    (q : Circle × Circle) :
    F.dualFrontierHomeomorph (h.exteriorFrontierHomeomorph q) =
      F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph
        (F.gluing.symm q) := by
  change (h.exteriorFrontierHomeomorph.symm.trans
    (F.gluing.symm.trans
      F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph))
    (h.exteriorFrontierHomeomorph q) = _
  rw [Homeomorph.trans_apply, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]

/-- `F.dualFrontierHomeomorph.symm` intertwines the dual and original frontier parametrizations
via `F.gluing`. -/
@[simp]
theorem dualFrontierHomeomorph_symm_exteriorFrontierHomeomorph (F : DehnFilling h s Y)
    (q : Circle × Circle) :
    F.dualFrontierHomeomorph.symm
        (F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph q) =
      h.exteriorFrontierHomeomorph (F.gluing q) := by
  apply F.dualFrontierHomeomorph.injective
  have h1 :
      F.dualFrontierHomeomorph
          (F.dualFrontierHomeomorph.symm
            (F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph q)) =
        F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph q :=
    F.dualFrontierHomeomorph.apply_symm_apply _
  rw [h1, F.dualFrontierHomeomorph_exteriorFrontierHomeomorph, Homeomorph.symm_apply_apply]

/-- On ambient points of the frontier torus, `F.dualFrontierHomeomorph` agrees with
`F.exteriorEmbedding`. -/
@[simp]
theorem coe_dualFrontierHomeomorph_apply (F : DehnFilling h s Y)
    (z : h.framedBoundaryTorus.torus.carrier) :
    Subtype.val (p := fun y : Y ↦ y ∈ frontier (F.solidTorusEmbedding '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ)
        (F.dualFrontierHomeomorph z) =
      F.exteriorEmbedding ⟨z.1, h.frontier_compl_mem_knotExterior z.2⟩ := by
  set z' : frontier (Φ '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ := z
  set q := h.exteriorFrontierHomeomorph.symm z'
  have hqz : h.exteriorFrontierHomeomorph q = z' := h.exteriorFrontierHomeomorph.apply_symm_apply z'
  have hx :
      (⟨z.1, h.frontier_compl_mem_knotExterior z.2⟩ : knotExterior (Φ := Φ)) =
        h.exteriorBoundaryInclusion q := by
    apply Subtype.ext
    change (z' : X) = (h.exteriorBoundaryInclusion q : X)
    rw [← hqz, h.coe_exteriorFrontierHomeomorph_apply, h.coe_exteriorBoundaryInclusion_apply]
  have hcalc :
      Subtype.val (p := fun y : Y ↦ y ∈ frontier (F.solidTorusEmbedding '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ)
          (F.dualFrontierHomeomorph (h.exteriorFrontierHomeomorph q)) =
        F.exteriorEmbedding (h.exteriorBoundaryInclusion q) := by
    rw [F.dualFrontierHomeomorph_exteriorFrontierHomeomorph,
      IsSolidTorusNeighborhood.coe_exteriorFrontierHomeomorph_apply,
      ← F.exteriorEmbedding_exteriorBoundaryInclusion, Homeomorph.apply_symm_apply]
  rw [hx, ← hcalc]
  exact congrArg
    (Subtype.val (p := fun y : Y ↦ y ∈ frontier (F.solidTorusEmbedding '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ))
    (congrArg F.dualFrontierHomeomorph hqz.symm)

/-- On ambient points of the dual frontier torus, `F.dualFrontierHomeomorph.symm` agrees with
`F.dualDehnFilling.exteriorEmbedding`. -/
@[simp]
theorem coe_dualFrontierHomeomorph_symm_apply (F : DehnFilling h s Y)
    (w : F.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus.torus.carrier) :
    Subtype.val (p := fun x : X ↦ x ∈ frontier (Φ '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ)
        (F.dualFrontierHomeomorph.symm w) =
      F.dualDehnFilling.exteriorEmbedding
        ⟨w.1,
          F.isSolidTorusNeighborhood_solidTorusEmbedding.frontier_compl_mem_knotExterior w.2⟩ := by
  set w' : frontier (F.solidTorusEmbedding '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ := w
  set q := F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph.symm w'
  have hqw :
      F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph q = w' :=
    F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph.apply_symm_apply w'
  have hw :
      (⟨w.1,
          F.isSolidTorusNeighborhood_solidTorusEmbedding.frontier_compl_mem_knotExterior w.2⟩ :
        knotExterior (Φ := F.solidTorusEmbedding)) =
      F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorBoundaryInclusion q := by
    apply Subtype.ext
    change (w' : Y) =
      (F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorBoundaryInclusion q : Y)
    rw [← hqw, IsSolidTorusNeighborhood.coe_exteriorFrontierHomeomorph_apply,
      IsSolidTorusNeighborhood.coe_exteriorBoundaryInclusion_apply]
  have hcalc :
      Subtype.val (p := fun x : X ↦ x ∈ frontier (Φ '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ)
          (F.dualFrontierHomeomorph.symm
            (F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph q)) =
        F.dualDehnFilling.exteriorEmbedding
          (F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorBoundaryInclusion q) := by
    rw [F.dualFrontierHomeomorph_symm_exteriorFrontierHomeomorph,
      h.coe_exteriorFrontierHomeomorph_apply, F.dualDehnFilling_exteriorEmbedding_apply,
      F.dualExteriorHomeomorph_symm_exteriorBoundaryInclusion,
      h.coe_exteriorBoundaryInclusion_apply]
  rw [hw, ← hcalc]
  exact congrArg (Subtype.val (p := fun x : X ↦ x ∈ frontier (Φ '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ))
    (congrArg F.dualFrontierHomeomorph.symm hqw.symm)

/-- **First-homology isomorphism between the original and dual boundary tori.** The boundary-torus
homeomorphism `F.dualFrontierHomeomorph` induces a `ℤ`-linear equivalence on degree-one singular
homology. -/
def dualBoundaryHomologyEquiv (F : DehnFilling h s Y) :
    h.framedBoundaryTorus.H ≃ₗ[ℤ]
      F.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus.H :=
  (HomologicalComplex.homologyMapIso
    ((singularChains ℤ).mapIso (TopCat.isoOfHomeo F.dualFrontierHomeomorph)) 1).toLinearEquiv

/-- Evaluating `F.dualBoundaryHomologyEquiv` gives the degree-one singular homology map induced
by `F.dualFrontierHomeomorph`. -/
@[simp]
theorem dualBoundaryHomologyEquiv_apply (F : DehnFilling h s Y) (x : h.framedBoundaryTorus.H) :
    F.dualBoundaryHomologyEquiv x =
      singularHomologyMap ℤ 1 (ContinuousMap.ofClass F.dualFrontierHomeomorph) x := (rfl)

/-- Evaluating `F.dualBoundaryHomologyEquiv.symm` gives the degree-one singular homology map
induced by `F.dualFrontierHomeomorph.symm`. -/
@[simp]
theorem dualBoundaryHomologyEquiv_symm_apply (F : DehnFilling h s Y)
    (y : F.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus.H) :
    F.dualBoundaryHomologyEquiv.symm y =
      singularHomologyMap ℤ 1 (ContinuousMap.ofClass F.dualFrontierHomeomorph.symm) y := (rfl)

private theorem homotopic_symm_torusHomeomorph_inv {g : Circle × Circle ≃ₜ Circle × Circle}
    {A : GL (Fin 2) ℤ}
    (hA : (ContinuousMap.ofClass g).Homotopic (ContinuousMap.ofClass A.torusHomeomorph)) :
    (ContinuousMap.ofClass g.symm).Homotopic (ContinuousMap.ofClass A⁻¹.torusHomeomorph) := by
  rw [← Matrix.GeneralLinearGroup.symm_torusHomeomorph]
  have h₁ :
      ((ContinuousMap.ofClass g.symm).comp (ContinuousMap.ofClass A.torusHomeomorph)).Homotopic
        (ContinuousMap.id (Circle × Circle)) := by
    rw [← Homeomorph.symm_comp_toContinuousMap g]
    exact (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass g.symm)).comp hA.symm
  have h₂ := h₁.comp (ContinuousMap.Homotopic.refl (ContinuousMap.ofClass A.torusHomeomorph.symm))
  rwa [ContinuousMap.comp_assoc, Homeomorph.toContinuousMap_comp_symm, ContinuousMap.comp_id,
    ContinuousMap.id_comp] at h₂

private theorem dualBoundaryHomologyEquiv_torusCurveClass (F : DehnFilling h s Y)
    {A : GL (Fin 2) ℤ}
    (hA : (ContinuousMap.ofClass F.gluing).Homotopic (ContinuousMap.ofClass A.torusHomeomorph))
    (p q : ℤ) :
    F.dualBoundaryHomologyEquiv
        (FramedBoundaryTorus.torusCurveClass h.exteriorFrontierHomeomorph p q) =
      FramedBoundaryTorus.torusCurveClass
        F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph
        (A⁻¹ 0 0 * p + A⁻¹ 0 1 * q) (A⁻¹ 1 0 * p + A⁻¹ 1 1 * q) := by
  let fFront :
      C(frontier (Φ '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ,
        frontier (F.solidTorusEmbedding '' {p | ‖(p.1 : ℂ)‖ < 1})ᶜ) :=
    ContinuousMap.ofClass F.dualFrontierHomeomorph
  have hcomp :
      fFront.comp (ContinuousMap.ofClass h.exteriorFrontierHomeomorph) =
        (ContinuousMap.ofClass
          F.isSolidTorusNeighborhood_solidTorusEmbedding.exteriorFrontierHomeomorph).comp
          (ContinuousMap.ofClass F.gluing.symm) := by
    ext q'
    exact congrArg Subtype.val (F.dualFrontierHomeomorph_exteriorFrontierHomeomorph q')
  have hcurve :
      singularHomologyMap ℤ 1 (ContinuousMap.ofClass A⁻¹.torusHomeomorph) (torusClass p q) =
        torusClass (A⁻¹ 0 0 * p + A⁻¹ 0 1 * q) (A⁻¹ 1 0 * p + A⁻¹ 1 1 * q) := by
    rw [singularHomologyMap_torusClass, torusClass_def]
    exact congrArg _ (HurewiczOne.loopClass_eq_of_apply_eq _ _ fun t ↦
      A⁻¹.torusHomeomorph_torusCurve p q t)
  change singularHomologyMap ℤ 1 fFront
      (FramedBoundaryTorus.torusCurveClass h.exteriorFrontierHomeomorph p q) = _
  rw [FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
    ← singularHomologyMap_comp, hcomp, singularHomologyMap_comp,
    singularHomologyMap_eq_of_homotopic ℤ 1 (homotopic_symm_torusHomeomorph_inv hA), hcurve,
    ← FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap]

private theorem meridian_eq_mk_torusCurveClass {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {g : Circle → Z} {Ψ : SolidTorus → Z} (hΨ : IsSolidTorusNeighborhood g Ψ) :
    hΨ.framedBoundaryTorus.meridian =
      Slope.mk (FramedBoundaryTorus.torusCurveClass hΨ.exteriorFrontierHomeomorph 1 0)
        ((FramedBoundaryTorus.isPrimitive_torusCurveClass_iff _ 1 0).2 isCoprime_one_left) := by
  rw [← hΨ.fillingSlope_refl, ← Matrix.GeneralLinearGroup.torusHomeomorph_one,
    hΨ.fillingSlope_torusHomeomorph]; rfl

/-- **The meridian of the original knot becomes the dual surgery slope.** Under the boundary-torus
homology isomorphism `F.dualBoundaryHomologyEquiv`, the meridian slope of `h` maps to
`F.dualSlope`. -/
@[simp]
theorem congr_dualBoundaryHomologyEquiv_meridian (F : DehnFilling h s Y) :
    Slope.congr F.dualBoundaryHomologyEquiv h.framedBoundaryTorus.meridian = F.dualSlope := by
  obtain ⟨A, hA, -⟩ := F.gluing.existsUnique_homotopic_torusHomeomorph
  rw [meridian_eq_mk_torusCurveClass h, Slope.congr_mk, dualSlope_def,
    F.isSolidTorusNeighborhood_solidTorusEmbedding.fillingSlope_eq_of_homotopic
      (homotopic_symm_torusHomeomorph_inv hA),
    F.isSolidTorusNeighborhood_solidTorusEmbedding.fillingSlope_torusHomeomorph]
  refine Slope.mk_eq_mk _ _ (Or.inl ?_)
  rw [F.dualBoundaryHomologyEquiv_torusCurveClass hA 1 0]; simp

/-- **The original surgery slope becomes the meridian of the dual knot.** Under the boundary-torus
homology isomorphism `F.dualBoundaryHomologyEquiv`, the surgery slope `s` maps to the meridian
slope of `F.isSolidTorusNeighborhood_solidTorusEmbedding`. -/
@[simp]
theorem congr_dualBoundaryHomologyEquiv_slope (F : DehnFilling h s Y) :
    Slope.congr F.dualBoundaryHomologyEquiv s =
      F.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus.meridian := by
  obtain ⟨A, hA, -⟩ := F.gluing.existsUnique_homotopic_torusHomeomorph
  have hs : s = h.fillingSlope A.torusHomeomorph :=
    F.fillingSlope_gluing.symm.trans (h.fillingSlope_eq_of_homotopic hA)
  have hmul₀ : A⁻¹ 0 0 * A 0 0 + A⁻¹ 0 1 * A 1 0 = 1 := by
    have h00 : ((A⁻¹ * A : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by simp
    rwa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hmul₁ : A⁻¹ 1 0 * A 0 0 + A⁻¹ 1 1 * A 1 0 = 0 := by
    have h10 : ((A⁻¹ * A : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by simp
    rwa [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at h10
  calc
    Slope.congr F.dualBoundaryHomologyEquiv s
      = Slope.congr F.dualBoundaryHomologyEquiv (h.fillingSlope A.torusHomeomorph) :=
          congrArg (Slope.congr F.dualBoundaryHomologyEquiv) hs
    _ = F.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus.meridian := by
          rw [h.fillingSlope_torusHomeomorph, Slope.congr_mk,
            meridian_eq_mk_torusCurveClass F.isSolidTorusNeighborhood_solidTorusEmbedding]
          refine Slope.mk_eq_mk _ _ (Or.inl ?_)
          rw [F.dualBoundaryHomologyEquiv_torusCurveClass hA (A 0 0) (A 1 0), hmul₀, hmul₁]

/-- The inverse boundary-torus homology isomorphism sends `F.dualSlope` back to the meridian of
`h`. -/
@[simp]
theorem congr_dualBoundaryHomologyEquiv_symm_dualSlope (F : DehnFilling h s Y) :
    Slope.congr F.dualBoundaryHomologyEquiv.symm F.dualSlope = h.framedBoundaryTorus.meridian := by
  rw [← Slope.congr_symm, Equiv.symm_apply_eq, F.congr_dualBoundaryHomologyEquiv_meridian]

/-- The inverse boundary-torus homology isomorphism sends the dual meridian back to the original
surgery slope `s`. -/
@[simp]
theorem congr_dualBoundaryHomologyEquiv_symm_meridian (F : DehnFilling h s Y) :
    Slope.congr F.dualBoundaryHomologyEquiv.symm
        F.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus.meridian =
      s := by
  rw [← Slope.congr_symm, Equiv.symm_apply_eq, F.congr_dualBoundaryHomologyEquiv_slope]

/-- The geometric intersection distance between the dual meridian and dual filling slope equals
the geometric intersection distance between the original meridian and filling slope. -/
theorem distance_meridian_dualSlope (F : DehnFilling h s Y) :
    F.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus.distance
        F.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus.meridian
        F.dualSlope =
      h.framedBoundaryTorus.distance h.framedBoundaryTorus.meridian s := by
  let T₂ := F.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus
  have hcongr (x : Slope h.framedBoundaryTorus.H) :
      Slope.congr T₂.coord (Slope.congr F.dualBoundaryHomologyEquiv x) =
        Slope.congr (F.dualBoundaryHomologyEquiv.trans T₂.coord) x := by
    induction x using Slope.induction_on with | h v hv =>
    rw [Slope.congr_mk, Slope.congr_mk, Slope.congr_mk]
    exact Slope.mk_eq_mk _ _ (Or.inl rfl)
  rw [FramedBoundaryTorus.distance_def, FramedBoundaryTorus.distance_def,
    ← F.congr_dualBoundaryHomologyEquiv_slope, ← F.congr_dualBoundaryHomologyEquiv_meridian]
  change Slope.distance (Slope.congr T₂.coord (Slope.congr F.dualBoundaryHomologyEquiv s))
      (Slope.congr T₂.coord
        (Slope.congr F.dualBoundaryHomologyEquiv h.framedBoundaryTorus.meridian)) = _
  rw [hcongr s, hcongr h.framedBoundaryTorus.meridian,
    Slope.distance_comm (Slope.congr (F.dualBoundaryHomologyEquiv.trans T₂.coord) s)]
  exact Slope.distance_congr_eq (F.dualBoundaryHomologyEquiv.trans T₂.coord)
    h.framedBoundaryTorus.coord h.framedBoundaryTorus.meridian s

/-! ### Double-dual identities -/

/-- Double dualization of a Dehn filling recovers the original filling solid-torus embedding. -/
theorem dualDehnFilling_dualDehnFilling_solidTorusEmbedding (F : DehnFilling h s Y) :
    F.dualDehnFilling.dualDehnFilling.solidTorusEmbedding = F.solidTorusEmbedding := (rfl)

/-- Double dualization of a Dehn filling recovers the original boundary-torus gluing. -/
theorem dualDehnFilling_dualDehnFilling_gluing (F : DehnFilling h s Y) :
    F.dualDehnFilling.dualDehnFilling.gluing = F.gluing := (rfl)

/-- Double dualization of a Dehn filling recovers the dual knot `F.dualKnot`. -/
theorem dualDehnFilling_dualDehnFilling_dualKnot (F : DehnFilling h s Y) :
    F.dualDehnFilling.dualDehnFilling.dualKnot = F.dualKnot := (rfl)

/-- Double dualization of a Dehn filling recovers the original exterior embedding pointwise. -/
theorem dualDehnFilling_dualDehnFilling_exteriorEmbedding_apply (F : DehnFilling h s Y)
    (x : knotExterior (Φ := F.dualDehnFilling.solidTorusEmbedding)) :
    F.dualDehnFilling.dualDehnFilling.exteriorEmbedding x =
      F.exteriorEmbedding (Homeomorph.setCongr
        (congrArg (fun Ψ ↦ knotExterior (Φ := Ψ)) F.dualDehnFilling_solidTorusEmbedding) x) := by
  rw [dualDehnFilling_exteriorEmbedding_apply]
  set y := F.dualDehnFilling.dualExteriorHomeomorph.symm x
  have hyx : (F.dualDehnFilling.dualExteriorHomeomorph y : X) = (x : X) :=
    congrArg Subtype.val (F.dualDehnFilling.dualExteriorHomeomorph.apply_symm_apply x)
  rw [F.dualDehnFilling.coe_dualExteriorHomeomorph_apply,
    F.dualDehnFilling_exteriorEmbedding_apply] at hyx
  have hy : y = F.dualExteriorHomeomorph
      (Homeomorph.setCongr
        (congrArg (fun Ψ ↦ knotExterior (Φ := Ψ)) F.dualDehnFilling_solidTorusEmbedding) x) := by
    rw [← Homeomorph.symm_apply_eq]
    exact Subtype.ext (by rw [Homeomorph.setCongr_apply]; exact hyx)
  rw [hy, F.coe_dualExteriorHomeomorph_apply]

/-! ### Symmetric orientation compatibility -/

section Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [ChartedSpace E Y] {d : ℕ}

/-- **Symmetry of homological orientation compatibility under dual-knot drilling.** An orientation
`oX` of `X` is compatible with `oY` on `Y` along the reverse Dehn filling `F.dualDehnFilling` if
and only if `oY` is compatible with `oX` along `F`. -/
@[simp]
theorem isOrientationCompatible_dualDehnFilling_iff (F : DehnFilling h s Y)
    (oX : HomologicalOrientation X E d) (oY : HomologicalOrientation Y E d) :
    F.dualDehnFilling.IsOrientationCompatible oY oX ↔ F.IsOrientationCompatible oX oY := by
  let e := F.dualOpenExteriorHomeomorph
  have hcompX : F.dualDehnFilling.openExteriorEmbedding ∘ e = Subtype.val := by
    ext x; rw [Function.comp_apply, F.dualDehnFilling_openExteriorEmbedding_apply,
      Homeomorph.symm_apply_apply]
  have hcompY :
      (Subtype.val :
          F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior → Y) ∘ e =
        F.openExteriorEmbedding := funext F.coe_dualOpenExteriorHomeomorph_apply
  rw [isOrientationCompatible_iff, isOrientationCompatible_iff]
  constructor
  · intro hdual
    have hpull :
        (oX.comap F.dualDehnFilling.isOpenEmbedding_openExteriorEmbedding).comap
            e.isOpenEmbedding =
          (oY.comap
            F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior.isOpenEmbedding').comap
            e.isOpenEmbedding :=
      congrArg (fun o ↦ o.comap e.isOpenEmbedding) hdual
    rw [HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap,
      oX.comap_congr _ h.openExterior.isOpenEmbedding' hcompX,
      oY.comap_congr _ F.isOpenEmbedding_openExteriorEmbedding hcompY] at hpull
    exact hpull.symm
  · intro horig
    have hcompX' :
        (Subtype.val : h.openExterior → X) ∘ e.symm =
          F.dualDehnFilling.openExteriorEmbedding := by
      ext y; rw [Function.comp_apply, F.dualDehnFilling_openExteriorEmbedding_apply]
    have hcompY' : F.openExteriorEmbedding ∘ e.symm = Subtype.val := by
      ext y; rw [Function.comp_apply, ← F.coe_dualOpenExteriorHomeomorph_apply,
        Homeomorph.apply_symm_apply]
    have hpull :
        (oY.comap F.isOpenEmbedding_openExteriorEmbedding).comap e.symm.isOpenEmbedding =
          (oX.comap h.openExterior.isOpenEmbedding').comap e.symm.isOpenEmbedding :=
      congrArg (fun o ↦ o.comap e.symm.isOpenEmbedding) horig
    rw [HomologicalOrientation.comap_comap, HomologicalOrientation.comap_comap,
      oY.comap_congr _
        F.isSolidTorusNeighborhood_solidTorusEmbedding.openExterior.isOpenEmbedding' hcompY',
      oX.comap_congr _ F.dualDehnFilling.isOpenEmbedding_openExteriorEmbedding hcompX'] at hpull
    exact hpull.symm

/-- Forward transport of homological orientation compatibility to the reverse Dehn filling. -/
theorem IsOrientationCompatible.dualDehnFilling {F : DehnFilling h s Y}
    {oX : HomologicalOrientation X E d} {oY : HomologicalOrientation Y E d}
    (hF : F.IsOrientationCompatible oX oY) :
    F.dualDehnFilling.IsOrientationCompatible oY oX :=
  (F.isOrientationCompatible_dualDehnFilling_iff oX oY).2 hF

end Orientation

end Reversibility

end DehnFilling

/-! ### 4. Concrete `3`-manifold witnesses -/

section Witnesses

/-- In `0`-surgery on the unknot (`S³` to `S¹ × S²`), the dual knot is the core circle over the
south pole of `S²`. -/
theorem unknotZeroDehnFilling_dualKnot_apply (z : Circle) :
    unknotZeroDehnFilling.dualKnot z = (z, hemisphereGraph (c := -1) (by norm_num) 0) := by
  rw [DehnFilling.dualKnot_apply, unknotZeroDehnFilling_solidTorusEmbedding_apply]

/-- In `0`-surgery on the unknot, the dual surgery slope in `S¹ × S²` is the longitude of the
filling solid torus (so `0`-surgery on the dual knot in `S¹ × S²` recovers `S³`). -/
@[simp] theorem unknotZeroDehnFilling_dualSlope :
    unknotZeroDehnFilling.dualSlope =
      FramedBoundaryTorus.longitude
        unknotZeroDehnFilling.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus := by
  have hcomm : (Homeomorph.prodComm Circle Circle).symm = Homeomorph.prodComm Circle Circle :=
    Homeomorph.ext fun _ ↦ rfl
  rw [DehnFilling.dualSlope_def, unknotZeroDehnFilling_gluing, hcomm,
    IsSolidTorusNeighborhood.fillingSlope_prodComm]

/-- The dual surgery slope of `0`-surgery on the unknot is distinct from the dual meridian slope
(witnessing a genuinely non-meridional reverse surgery from `S¹ × S²` back to `S³`). -/
theorem unknotZeroDehnFilling_dualSlope_ne_meridian :
    unknotZeroDehnFilling.dualSlope ≠
      FramedBoundaryTorus.meridian
        unknotZeroDehnFilling.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus := by
  intro heq
  have hval := congrArg
    unknotZeroDehnFilling.isSolidTorusNeighborhood_solidTorusEmbedding.framedBoundaryTorus.value heq
  rw [unknotZeroDehnFilling_dualSlope, FramedBoundaryTorus.value_longitude,
    FramedBoundaryTorus.value_meridian] at hval
  exact OnePoint.coe_ne_infty (0 : ℚ) hval

/-- In `-1 / n`-surgery on the unknot in `S³`, the dual knot is the unknot itself. -/
@[simp] theorem unknotInvIntDehnFilling_dualKnot (n : ℤ) :
    (unknotInvIntDehnFilling n).dualKnot = unknot := by
  ext z; rw [DehnFilling.dualKnot_apply, unknotInvIntDehnFilling_solidTorusEmbedding,
    isSolidTorusNeighborhood_unknotSolidTorus.apply_zero]

/-- Concrete `3`-manifold orientation witnesses on `S³`: `S³` admits a homological orientation
`o` for which the dual Dehn filling of the meridional surgery on the unknot is compatible with `o`
(positive witness) and incompatible with `-o` (negative witness). -/
theorem exists_homologicalOrientation_sphere_dualDehnFilling_compatible_and_incompatible :
    ∃ o : HomologicalOrientation (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (EuclideanSpace ℝ (Fin 3)) 3,
      DehnFilling.IsOrientationCompatible
        isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling.dualDehnFilling o o ∧
      ¬ DehnFilling.IsOrientationCompatible
        isSolidTorusNeighborhood_unknotSolidTorus.meridianDehnFilling.dualDehnFilling (-o) o := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by decide)
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨o⟩ :=
    HomologicalOrientation.nonempty_of_simplyConnectedSpace
      (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (E := EuclideanSpace ℝ (Fin 3)) (d := 3) hd
  refine ⟨o, ?_, ?_⟩
  · rw [DehnFilling.isOrientationCompatible_dualDehnFilling_iff]
    exact isSolidTorusNeighborhood_unknotSolidTorus.isOrientationCompatible_meridianDehnFilling o
  · rw [DehnFilling.isOrientationCompatible_dualDehnFilling_iff]
    intro hneg
    have hpos :=
      isSolidTorusNeighborhood_unknotSolidTorus.isOrientationCompatible_meridianDehnFilling o
    let x₀ : isSolidTorusNeighborhood_unknotSolidTorus.openExterior :=
      ⟨unknotExteriorHomeomorph.symm (0, 1), by
        rw [isSolidTorusNeighborhood_unknotSolidTorus.mem_openExterior]
        rintro ⟨p, hp⟩
        have hpB : p ∈ range SolidTorus.boundaryInclusion := by
          rw [SolidTorus.range_boundaryInclusion]
          exact le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
            (not_lt.mp fun hlt ↦
              mem_knotExterior.mp (unknotExteriorHomeomorph.symm (0, 1)).2 ⟨p, hlt, hp⟩)
        obtain ⟨q, rfl⟩ := hpB
        have hsub :
            unknotExteriorHomeomorph.symm (0, 1) =
              isSolidTorusNeighborhood_unknotSolidTorus.exteriorBoundaryInclusion q :=
          Subtype.ext
            (by rw [isSolidTorusNeighborhood_unknotSolidTorus.coe_exteriorBoundaryInclusion_apply]
                exact hp.symm)
        have hbdry :
            unknotExteriorHomeomorph (unknotExteriorHomeomorph.symm (0, 1)) =
              SolidTorus.boundaryInclusion q.swap := by
          rw [hsub, unknotExteriorHomeomorph_exteriorBoundaryInclusion]
        rw [Homeomorph.apply_symm_apply] at hbdry
        have hzero : (((0, 1) : SolidTorus).1 : ℂ) = (SolidTorus.boundaryInclusion q.swap).1 :=
          congrArg (fun r : SolidTorus ↦ (r.1 : ℂ)) hbdry
        simp only [Metric.unitClosedBall.coe_zero, SolidTorus.coe_boundaryInclusion_fst,
          Prod.fst_swap] at hzero
        exact Circle.coe_ne_zero q.2 hzero.symm⟩
    exact o.neg_ne hd (hneg.unique hpos x₀)

end Witnesses

end TauCeti
