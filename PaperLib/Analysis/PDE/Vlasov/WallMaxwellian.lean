module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Wall Maxwellian and Horizontally-Periodic Half-Space Geometry for Kinetic Transport

This module defines the canonical three-dimensional horizontally-periodic half-space geometry,
outgoing and incoming boundary velocity hemispheres, universal-cover lattice shifts,
diffuse-boundary wall Maxwellians, non-isothermal wall temperature profiles, and global
gravitational Maxwellians used in half-space Vlasov and Boltzmann kinetic transport.

## Main declarations

- `KineticTransport.Pos3`, `KineticTransport.Vel3`, `KineticTransport.PeriodicBoundary`,
  `KineticTransport.PeriodicHalfSpace`, `KineticTransport.halfSpaceInterior`,
  `KineticTransport.halfSpaceClosure`, `KineticTransport.outwardNormal3`,
  `KineticTransport.outgoingVelSet`, `KineticTransport.incomingVelSet`,
  `KineticTransport.outgoingPhaseBdry`, `KineticTransport.incomingPhaseBdry`
- `KineticTransport.projToBoundary`, `KineticTransport.projToHalfSpace`,
  `KineticTransport.latticeShift`, `KineticTransport.boundaryLift`,
  `KineticTransport.unitSquare`, `KineticTransport.torusLift`,
  `KineticTransport.volume_periodicBoundary`,
  `KineticTransport.integral_periodicBoundary_eq_integral_unitSquare`,
  `KineticTransport.integral_halfSpaceInterior_eq_integral_unitSquare`
- `KineticTransport.wallMaxwellian`,
  `KineticTransport.integrableOn_outgoingVelSet_wallMaxwellian_mul`,
  `KineticTransport.integral_outgoingVelSet_wallMaxwellian_mul`,
  `KineticTransport.integral_incomingVelSet_wallMaxwellian_mul`
- `KineticTransport.IsWallTemperature`,
  `KineticTransport.wallMaxwellian_le_of_bounds`,
  `KineticTransport.wallMaxwellian_ge_of_bounds`,
  `KineticTransport.integrableOn_outgoingVelSet_wallMaxwellian_comp`,
  `KineticTransport.integral_outgoingVelSet_wallMaxwellian_comp_le`,
  `KineticTransport.integral_outgoingVelSet_wallMaxwellian_comp_ge`
- `KineticTransport.integrableOn_exp_mul_wallMaxwellian_outgoing`,
  `KineticTransport.integrable_exp_norm_sq_mul_wallMaxwellian`,
  `KineticTransport.globalGravMaxwellian`,
  `KineticTransport.integrableOn_globalGravMaxwellian`,
  `KineticTransport.sampleWallTemp`
-/

public section

open MeasureTheory Set Filter
open scoped Topology Real

namespace KineticTransport

/-! ### 1. Horizontally-Periodic Half-Space Geometry -/

/-- Three-dimensional Euclidean position space `ℝ³`. -/
public abbrev Pos3 := EuclideanSpace ℝ (Fin 3)

/-- Three-dimensional Euclidean velocity space `ℝ³`. -/
public abbrev Vel3 := EuclideanSpace ℝ (Fin 3)

/-- Horizontally-periodic flat two-torus boundary `𝕋² = (ℝ / ℤ)²`. -/
public abbrev PeriodicBoundary := UnitAddTorus (Fin 2)

/-- Ambient product space `𝕋² × ℝ` containing the horizontally-periodic half-space. -/
public abbrev PeriodicHalfSpace := UnitAddTorus (Fin 2) × ℝ

/-- Open upper half-space `𝕋² × (0, ∞)`. -/
public def halfSpaceInterior : Set PeriodicHalfSpace := {x | 0 < x.2}

/-- Definitional characterization of `halfSpaceInterior`. -/
theorem halfSpaceInterior_def :
    halfSpaceInterior = {x : PeriodicHalfSpace | 0 < x.2} := by rfl

@[simp]
theorem mem_halfSpaceInterior_iff (x : PeriodicHalfSpace) :
    x ∈ halfSpaceInterior ↔ 0 < x.2 := by rfl

/-- `halfSpaceInterior` is an open subset of `PeriodicHalfSpace`. -/
theorem isOpen_halfSpaceInterior : IsOpen halfSpaceInterior := by
  rw [halfSpaceInterior_def]
  exact isOpen_lt continuous_const continuous_snd

/-- `halfSpaceInterior` is measurable. -/
theorem measurableSet_halfSpaceInterior : MeasurableSet halfSpaceInterior :=
  isOpen_halfSpaceInterior.measurableSet

/-- Closed upper half-space `𝕋² × [0, ∞)`. -/
public def halfSpaceClosure : Set PeriodicHalfSpace := {x | 0 ≤ x.2}

/-- Definitional characterization of `halfSpaceClosure`. -/
theorem halfSpaceClosure_def :
    halfSpaceClosure = {x : PeriodicHalfSpace | 0 ≤ x.2} := by rfl

@[simp]
theorem mem_halfSpaceClosure_iff (x : PeriodicHalfSpace) :
    x ∈ halfSpaceClosure ↔ 0 ≤ x.2 := by rfl

/-- `halfSpaceClosure` is a closed subset of `PeriodicHalfSpace`. -/
theorem isClosed_halfSpaceClosure : IsClosed halfSpaceClosure := by
  rw [halfSpaceClosure_def]
  exact isClosed_le continuous_const continuous_snd

/-- `halfSpaceClosure` is measurable. -/
theorem measurableSet_halfSpaceClosure : MeasurableSet halfSpaceClosure :=
  isClosed_halfSpaceClosure.measurableSet

/-- Unit outward normal `(0, 0, -1)` at the bottom boundary `{x₃ = 0}` of the upper half-space. -/
public def outwardNormal3 : Vel3 := WithLp.toLp 2 ![0, 0, -1]

/-- Definitional characterization of `outwardNormal3`. -/
theorem outwardNormal3_def :
    outwardNormal3 = WithLp.toLp 2 ![0, 0, -1] := by rfl

@[simp]
theorem outwardNormal3_apply (i : Fin 3) :
    outwardNormal3 i = (![0, 0, -1] : Fin 3 → ℝ) i := by rfl

@[simp]
theorem inner_outwardNormal3 (v : Vel3) :
    inner ℝ outwardNormal3 v = -v 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, outwardNormal3_apply]

@[simp]
theorem norm_outwardNormal3 : ‖outwardNormal3‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, outwardNormal3_apply]

/-- Outgoing velocity hemisphere `{v ∈ ℝ³ : n · v > 0} = {v ∈ ℝ³ : v₃ < 0}` at `{x₃ = 0}`. -/
public def outgoingVelSet : Set Vel3 := {v | 0 < inner ℝ outwardNormal3 v}

/-- Definitional characterization of `outgoingVelSet`. -/
theorem outgoingVelSet_def :
    outgoingVelSet = {v : Vel3 | 0 < inner ℝ outwardNormal3 v} := by rfl

@[simp]
theorem mem_outgoingVelSet_iff (v : Vel3) :
    v ∈ outgoingVelSet ↔ v 2 < 0 := by
  simp [outgoingVelSet_def]

/-- `outgoingVelSet` is open in `Vel3`. -/
theorem isOpen_outgoingVelSet : IsOpen outgoingVelSet := by
  rw [outgoingVelSet_def]
  exact isOpen_lt continuous_const (continuous_const.inner continuous_id)

/-- `outgoingVelSet` is measurable. -/
theorem measurableSet_outgoingVelSet : MeasurableSet outgoingVelSet :=
  isOpen_outgoingVelSet.measurableSet

/-- Incoming velocity hemisphere `{v ∈ ℝ³ : n · v < 0} = {v ∈ ℝ³ : v₃ > 0}` at `{x₃ = 0}`. -/
public def incomingVelSet : Set Vel3 := {v | inner ℝ outwardNormal3 v < 0}

/-- Definitional characterization of `incomingVelSet`. -/
theorem incomingVelSet_def :
    incomingVelSet = {v : Vel3 | inner ℝ outwardNormal3 v < 0} := by rfl

@[simp]
theorem mem_incomingVelSet_iff (v : Vel3) :
    v ∈ incomingVelSet ↔ 0 < v 2 := by
  simp [incomingVelSet_def]

/-- `incomingVelSet` is open in `Vel3`. -/
theorem isOpen_incomingVelSet : IsOpen incomingVelSet := by
  rw [incomingVelSet_def]
  exact isOpen_lt (continuous_const.inner continuous_id) continuous_const

/-- `incomingVelSet` is measurable. -/
theorem measurableSet_incomingVelSet : MeasurableSet incomingVelSet :=
  isOpen_incomingVelSet.measurableSet

/-- Outgoing phase-space boundary `γ₊ = 𝕋² × {v : n · v > 0}`. -/
public def outgoingPhaseBdry : Set (PeriodicBoundary × Vel3) := Set.univ ×ˢ outgoingVelSet

/-- Definitional characterization of `outgoingPhaseBdry`. -/
theorem outgoingPhaseBdry_def :
    outgoingPhaseBdry = Set.univ ×ˢ outgoingVelSet := by rfl

@[simp]
theorem mem_outgoingPhaseBdry_iff (p : PeriodicBoundary × Vel3) :
    p ∈ outgoingPhaseBdry ↔ p.2 2 < 0 := by
  simp [outgoingPhaseBdry_def]

/-- `outgoingPhaseBdry` is measurable. -/
theorem measurableSet_outgoingPhaseBdry : MeasurableSet outgoingPhaseBdry := by
  rw [outgoingPhaseBdry_def]
  exact MeasurableSet.univ.prod measurableSet_outgoingVelSet

/-- Incoming phase-space boundary `γ₋ = 𝕋² × {v : n · v < 0}`. -/
public def incomingPhaseBdry : Set (PeriodicBoundary × Vel3) := Set.univ ×ˢ incomingVelSet

/-- Definitional characterization of `incomingPhaseBdry`. -/
theorem incomingPhaseBdry_def :
    incomingPhaseBdry = Set.univ ×ˢ incomingVelSet := by rfl

@[simp]
theorem mem_incomingPhaseBdry_iff (p : PeriodicBoundary × Vel3) :
    p ∈ incomingPhaseBdry ↔ 0 < p.2 2 := by
  simp [incomingPhaseBdry_def]

/-- `incomingPhaseBdry` is measurable. -/
theorem measurableSet_incomingPhaseBdry : MeasurableSet incomingPhaseBdry := by
  rw [incomingPhaseBdry_def]
  exact MeasurableSet.univ.prod measurableSet_incomingVelSet

/-! ### 2. Universal-Cover Projection, Lattice Shifts, and Fundamental Domain Integration -/

/-- Projection from Euclidean position space `ℝ³` to the horizontal periodic boundary `𝕋²`. -/
public def projToBoundary (x : Pos3) : PeriodicBoundary :=
  fun i : Fin 2 ↦ (x ⟨i.1, by omega⟩ : AddCircle (1 : ℝ))

/-- Definitional characterization of `projToBoundary`. -/
theorem projToBoundary_def :
    projToBoundary = fun x : Pos3 ↦ fun i : Fin 2 ↦ (x ⟨i.1, by omega⟩ : AddCircle (1 : ℝ)) := by
  rfl

@[simp]
theorem projToBoundary_apply (x : Pos3) (i : Fin 2) :
    projToBoundary x i = (x ⟨i.1, by omega⟩ : AddCircle (1 : ℝ)) := by rfl

/-- Projection from `ℝ³` to the horizontally-periodic half-space carrier `𝕋² × ℝ`. -/
public def projToHalfSpace (x : Pos3) : PeriodicHalfSpace :=
  (projToBoundary x, x 2)

/-- Definitional characterization of `projToHalfSpace`. -/
theorem projToHalfSpace_def :
    projToHalfSpace = fun x : Pos3 ↦ (projToBoundary x, x 2) := by rfl

@[simp]
theorem projToHalfSpace_apply (x : Pos3) :
    projToHalfSpace x = (projToBoundary x, x 2) := by rfl

/-- Integer horizontal lattice translation `(x₀, x₁, x₂) ↦ (x₀ + m, x₁ + n, x₂)`. -/
public def latticeShift (m n : ℤ) (x : Pos3) : Pos3 :=
  WithLp.toLp 2 ![x 0 + m, x 1 + n, x 2]

/-- Definitional characterization of `latticeShift`. -/
theorem latticeShift_def :
    latticeShift = fun (m n : ℤ) (x : Pos3) ↦ WithLp.toLp 2 ![x 0 + m, x 1 + n, x 2] := by rfl

@[simp]
theorem latticeShift_apply (m n : ℤ) (x : Pos3) (i : Fin 3) :
    latticeShift m n x i = (![x 0 + m, x 1 + n, x 2] : Fin 3 → ℝ) i := by rfl

/-- Lift of a planar coordinate `u ∈ ℝ²` to the bottom boundary plane `{x₃ = 0}` in `ℝ³`. -/
public def boundaryLift (u : Fin 2 → ℝ) : Pos3 :=
  WithLp.toLp 2 ![u 0, u 1, 0]

/-- Definitional characterization of `boundaryLift`. -/
theorem boundaryLift_def :
    boundaryLift = fun u : Fin 2 → ℝ ↦ WithLp.toLp 2 ![u 0, u 1, 0] := by rfl

@[simp]
theorem boundaryLift_apply (u : Fin 2 → ℝ) (i : Fin 3) :
    boundaryLift u i = (![u 0, u 1, 0] : Fin 3 → ℝ) i := by rfl

/-- Fundamental unit square `[0, 1)²` in `ℝ²`. -/
public def unitSquare : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Ico (0 : ℝ) 1)

/-- Definitional characterization of `unitSquare`. -/
theorem unitSquare_def :
    unitSquare = Set.pi Set.univ (fun _ ↦ Set.Ico (0 : ℝ) 1) := by rfl

@[simp]
theorem mem_unitSquare_iff (u : Fin 2 → ℝ) :
    u ∈ unitSquare ↔ ∀ i : Fin 2, 0 ≤ u i ∧ u i < 1 := by
  simp [unitSquare_def]

/-- `unitSquare` is measurable. -/
theorem measurableSet_unitSquare : MeasurableSet unitSquare := by
  rw [unitSquare_def]
  exact MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ico)

/-- Canonical lift from the periodic boundary `𝕋²` to the fundamental square `[0, 1)²`. -/
public noncomputable def torusLift (y : PeriodicBoundary) : Fin 2 → ℝ :=
  fun i ↦ ((AddCircle.equivIco (1 : ℝ) 0) (y i) : ℝ)

/-- Definitional characterization of `torusLift`. -/
theorem torusLift_def :
    torusLift = fun y : PeriodicBoundary ↦ fun i ↦ ((AddCircle.equivIco (1 : ℝ) 0) (y i) : ℝ) := by
  rfl

@[simp]
theorem torusLift_apply (y : PeriodicBoundary) (i : Fin 2) :
    torusLift y i = ((AddCircle.equivIco (1 : ℝ) 0) (y i) : ℝ) := by rfl

/-- Horizontal integer lattice shifts do not change the boundary projection. -/
theorem projToBoundary_latticeShift (m n : ℤ) (x : Pos3) :
    projToBoundary (latticeShift m n x) = projToBoundary x := by
  ext i
  fin_cases i
  · change ((x 0 + m : ℝ) : AddCircle (1 : ℝ)) = (x 0 : AddCircle (1 : ℝ))
    have h : ((m : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [show (m : ℝ) = m • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, zsmul_zero]
    rw [QuotientAddGroup.mk_add, h, add_zero]
  · change ((x 1 + n : ℝ) : AddCircle (1 : ℝ)) = (x 1 : AddCircle (1 : ℝ))
    have h : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [show (n : ℝ) = n • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, zsmul_zero]
    rw [QuotientAddGroup.mk_add, h, add_zero]

/-- Horizontal integer lattice shifts do not change the half-space projection. -/
theorem projToHalfSpace_latticeShift (m n : ℤ) (x : Pos3) :
    projToHalfSpace (latticeShift m n x) = projToHalfSpace x := by
  simp [projToHalfSpace_apply, projToBoundary_latticeShift]

/-- Projecting the lifted representative of a boundary point recovers the point. -/
theorem projToBoundary_boundaryLift_torusLift (y : PeriodicBoundary) :
    projToBoundary (boundaryLift (torusLift y)) = y := by
  ext i
  fin_cases i
  · simp [projToBoundary_apply, boundaryLift_apply, torusLift_apply]
  · simp [projToBoundary_apply, boundaryLift_apply, torusLift_apply]

/-- Every lifted boundary point lies in the fundamental unit square `[0, 1)²`. -/
theorem torusLift_mem_unitSquare (y : PeriodicBoundary) :
    torusLift y ∈ unitSquare := by
  rw [mem_unitSquare_iff]
  intro i
  have h := ((AddCircle.equivIco (1 : ℝ) 0) (y i)).2
  simpa [torusLift_apply] using h

/-- Shifting by `(0, 0)` is the identity. -/
@[simp]
theorem latticeShift_zero (x : Pos3) : latticeShift 0 0 x = x := by
  ext i
  fin_cases i <;> simp [latticeShift_apply]

/-- Composition of two horizontal lattice shifts adds the integer offsets. -/
theorem latticeShift_add (m₁ n₁ m₂ n₂ : ℤ) (x : Pos3) :
    latticeShift (m₁ + m₂) (n₁ + n₂) x = latticeShift m₁ n₁ (latticeShift m₂ n₂ x) := by
  ext i
  fin_cases i <;> simp [latticeShift_apply] <;> ring

/-- `projToBoundary` is continuous. -/
theorem continuous_projToBoundary : Continuous projToBoundary := by
  rw [projToBoundary_def]
  refine continuous_pi fun i ↦ ?_
  exact continuous_quot_mk.comp (EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin 3)).continuous

/-- `projToHalfSpace` is continuous. -/
theorem continuous_projToHalfSpace : Continuous projToHalfSpace := by
  rw [projToHalfSpace_def]
  exact continuous_projToBoundary.prodMk (EuclideanSpace.proj (2 : Fin 3)).continuous

/-- `projToBoundary` is measurable. -/
theorem measurable_projToBoundary : Measurable projToBoundary :=
  continuous_projToBoundary.measurable

/-- `projToHalfSpace` is measurable. -/
theorem measurable_projToHalfSpace : Measurable projToHalfSpace :=
  continuous_projToHalfSpace.measurable

/-- The horizontally-periodic boundary `𝕋²` has total Haar/Lebesgue volume `1`. -/
theorem volume_periodicBoundary :
    volume (Set.univ : Set PeriodicBoundary) = 1 := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  simp

private noncomputable def torusIocEmbed : PeriodicBoundary → Fin 2 → ℝ :=
  fun y ↦ (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm
    (((AddCircle.measurableEquivIoc (1 : ℝ) 0) (y 0) : ℝ),
      ((AddCircle.measurableEquivIoc (1 : ℝ) 0) (y 1) : ℝ))

private theorem measurableEmbedding_torusIocEmbed :
    MeasurableEmbedding torusIocEmbed := by
  let e1 : UnitAddCircle ≃ᵐ ↑(Set.Ioc (0 : ℝ) (0 + 1)) := AddCircle.measurableEquivIoc (1 : ℝ) 0
  let e2 : PeriodicBoundary ≃ᵐ ↑(Set.Ioc (0 : ℝ) (0 + 1)) × ↑(Set.Ioc (0 : ℝ) (0 + 1)) :=
    (MeasurableEquiv.finTwoArrow : PeriodicBoundary ≃ᵐ UnitAddCircle × UnitAddCircle).trans
      (e1.prodCongr e1)
  have hsub : MeasurableEmbedding (Prod.map (Subtype.val : ↑(Set.Ioc (0 : ℝ) (0 + 1)) → ℝ)
      (Subtype.val : ↑(Set.Ioc (0 : ℝ) (0 + 1)) → ℝ)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).prodMap
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc)
  have hcomp : MeasurableEmbedding
      ((MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm ∘
        (Prod.map Subtype.val Subtype.val ∘ e2)) :=
    (MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).comp
      (hsub.comp e2.measurableEmbedding)
  exact hcomp

private theorem measurePreserving_torusIocEmbed :
    MeasurePreserving torusIocEmbed (volume : Measure PeriodicBoundary)
      (volume.restrict unitSquare) := by
  let e1 : UnitAddCircle ≃ᵐ ↑(Set.Ioc (0 : ℝ) (0 + 1)) := AddCircle.measurableEquivIoc (1 : ℝ) 0
  have h1 : MeasurePreserving e1 (volume : Measure UnitAddCircle)
      (Measure.comap Subtype.val volume) :=
    AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)
  have : IsFiniteMeasure
      (Measure.comap (Subtype.val : ↑(Set.Ioc (0 : ℝ) (0 + 1)) → ℝ) volume) := by
    rw [← h1.map_eq]
    infer_instance
  have h2 : MeasurePreserving
      ((MeasurableEquiv.finTwoArrow : PeriodicBoundary ≃ᵐ UnitAddCircle × UnitAddCircle).trans
        (e1.prodCongr e1))
      volume ((Measure.comap Subtype.val volume).prod (Measure.comap Subtype.val volume)) :=
    (h1.prod h1).comp (MeasureTheory.volume_preserving_finTwoArrow UnitAddCircle)
  have hsub : MeasurePreserving
      (Prod.map (Subtype.val : ↑(Set.Ioc (0 : ℝ) (0 + 1)) → ℝ)
        (Subtype.val : ↑(Set.Ioc (0 : ℝ) (0 + 1)) → ℝ))
      ((Measure.comap Subtype.val volume).prod (Measure.comap Subtype.val volume))
      ((volume.restrict (Set.Ioc (0 : ℝ) (0 + 1))).prod
        (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1)))) :=
    (measurePreserving_subtype_coe measurableSet_Ioc).prod
      (measurePreserving_subtype_coe measurableSet_Ioc)
  have hIoc_eq : (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (0 + 1)) =
      (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1) := by
    rw [zero_add]
    exact Measure.restrict_congr_set Ico_ae_eq_Ioc.symm
  have hprod_eq :
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (0 + 1))).prod
        ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (0 + 1))) =
        (volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) := by
    rw [hIoc_eq, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hpre : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm ⁻¹' unitSquare =
      Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
    ext p
    simp [mem_unitSquare_iff, Fin.forall_fin_two, MeasurableEquiv.finTwoArrow]
  have hfin : MeasurePreserving
      (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).symm
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1))
      (volume.restrict unitSquare) := by
    rw [← hpre]
    exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm.restrict_preimage
      measurableSet_unitSquare
  rw [hprod_eq] at hsub
  exact hfin.comp (hsub.comp h2)

private theorem mk_torusIocEmbed (y : PeriodicBoundary) :
    (fun i : Fin 2 ↦ (torusIocEmbed y i : AddCircle (1 : ℝ))) = y := by
  ext i
  fin_cases i
  · exact (AddCircle.equivIoc (1 : ℝ) 0).symm_apply_apply (y 0)
  · exact (AddCircle.equivIoc (1 : ℝ) 0).symm_apply_apply (y 1)

/-- The quotient map from the fundamental square `[0, 1)²` to `𝕋²` preserves Lebesgue volume. -/
theorem measurePreserving_unitSquare_to_periodicBoundary :
    MeasurePreserving (fun u : Fin 2 → ℝ ↦ (fun i ↦ (u i : AddCircle (1 : ℝ)) : PeriodicBoundary))
      (volume.restrict unitSquare) volume := by
  have hmeas : Measurable
      (fun u : Fin 2 → ℝ ↦ (fun i : Fin 2 ↦ (u i : AddCircle (1 : ℝ)) : PeriodicBoundary)) :=
    Measurable.of_eval fun i ↦ AddCircle.measurable_mk'.comp (measurable_pi_apply i)
  refine ⟨hmeas, ?_⟩
  rw [← measurePreserving_torusIocEmbed.map_eq,
    Measure.map_map hmeas measurableEmbedding_torusIocEmbed.measurable]
  have hcomp : (fun u : Fin 2 → ℝ ↦ (fun i : Fin 2 ↦ (u i : AddCircle (1 : ℝ)))) ∘
      torusIocEmbed = id := by
    ext y i
    exact congrFun (mk_torusIocEmbed y) i
  rw [hcomp, Measure.map_id]

/-- Integration over `𝕋²` equals integration over the fundamental square `[0, 1)²`. -/
theorem integral_periodicBoundary_eq_integral_unitSquare (f : PeriodicBoundary → ℝ) :
    ∫ y : PeriodicBoundary, f y =
      ∫ u in unitSquare, f (fun i ↦ (u i : AddCircle (1 : ℝ))) := by
  have h := measurePreserving_torusIocEmbed.integral_comp measurableEmbedding_torusIocEmbed
    (fun u ↦ f (fun i ↦ (u i : AddCircle (1 : ℝ))))
  simpa [mk_torusIocEmbed] using h

/-- Integration over the open half-space `𝕋² × (0, ∞)` equals integration over
`[0, 1)² × (0, ∞)`. -/
theorem integral_halfSpaceInterior_eq_integral_unitSquare (g : PeriodicHalfSpace → ℝ) :
    ∫ x in halfSpaceInterior, g x =
      ∫ p in unitSquare ×ˢ Set.Ioi (0 : ℝ), g ((fun i ↦ (p.1 i : AddCircle (1 : ℝ))), p.2) := by
  have hmp : MeasurePreserving (Prod.map torusIocEmbed id)
      ((volume : Measure PeriodicBoundary).prod (volume.restrict (Set.Ioi (0 : ℝ))))
      ((volume.restrict unitSquare).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    measurePreserving_torusIocEmbed.prod
      (MeasurePreserving.id (volume.restrict (Set.Ioi (0 : ℝ))))
  have hdom :
      (volume : Measure PeriodicBoundary).prod (volume.restrict (Set.Ioi (0 : ℝ))) =
        volume.restrict halfSpaceInterior := by
    have hset : halfSpaceInterior = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
      ext x; simp [halfSpaceInterior_def]
    rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hcod :
      (volume.restrict unitSquare).prod (volume.restrict (Set.Ioi (0 : ℝ))) =
        volume.restrict (unitSquare ×ˢ Set.Ioi (0 : ℝ)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hdom, hcod] at hmp
  have hemb : MeasurableEmbedding (Prod.map torusIocEmbed (id : ℝ → ℝ)) :=
    measurableEmbedding_torusIocEmbed.prodMap MeasurableEmbedding.id
  have h := hmp.integral_comp hemb (fun p ↦ g ((fun i ↦ (p.1 i : AddCircle (1 : ℝ))), p.2))
  simpa [mk_torusIocEmbed] using h

/-! ### 3. Wall Maxwellian and Exact 3D Flux Normalization -/

/-- Three-dimensional diffuse-reflection wall Maxwellian at temperature `θ > 0`:
`M_θ(v) = (2 π θ²)⁻¹ exp(-‖v‖² / (2 θ))`. -/
public noncomputable def wallMaxwellian (θ : ℝ) (v : Vel3) : ℝ :=
  (2 * Real.pi * θ ^ 2)⁻¹ * Real.exp (-(‖v‖ ^ 2 / (2 * θ)))

/-- Definitional characterization of `wallMaxwellian`. -/
theorem wallMaxwellian_def (θ : ℝ) :
    wallMaxwellian θ = fun v : Vel3 ↦
      (2 * Real.pi * θ ^ 2)⁻¹ * Real.exp (-(‖v‖ ^ 2 / (2 * θ))) := by rfl

@[simp]
theorem wallMaxwellian_apply (θ : ℝ) (v : Vel3) :
    wallMaxwellian θ v = (2 * Real.pi * θ ^ 2)⁻¹ * Real.exp (-(‖v‖ ^ 2 / (2 * θ))) := by rfl

/-- For positive temperature `θ > 0`, the wall Maxwellian is strictly positive everywhere. -/
theorem wallMaxwellian_pos {θ : ℝ} (hθ : 0 < θ) (v : Vel3) :
    0 < wallMaxwellian θ v := by
  rw [wallMaxwellian_apply]
  positivity

/-- The wall Maxwellian is nonnegative for all temperatures and velocities. -/
theorem wallMaxwellian_nonneg (θ : ℝ) (v : Vel3) :
    0 ≤ wallMaxwellian θ v := by
  rw [wallMaxwellian_apply]
  positivity

/-- Radial symmetry of the wall Maxwellian in velocity. -/
theorem wallMaxwellian_eq_of_norm_eq (θ : ℝ) {v w : Vel3} (h : ‖v‖ = ‖w‖) :
    wallMaxwellian θ v = wallMaxwellian θ w := by
  simp [wallMaxwellian_apply, h]

/-- The wall Maxwellian is continuous in velocity. -/
theorem continuous_wallMaxwellian (θ : ℝ) : Continuous (wallMaxwellian θ) := by
  rw [wallMaxwellian_def]
  fun_prop

/-- The wall Maxwellian is measurable in velocity. -/
theorem measurable_wallMaxwellian (θ : ℝ) : Measurable (wallMaxwellian θ) :=
  (continuous_wallMaxwellian θ).measurable

private theorem hasDerivAt_neg_inv_two_mul_exp {a : ℝ} (ha : 0 < a) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(2 * a)⁻¹ * Real.exp (-a * t ^ 2))
      (u * Real.exp (-a * u ^ 2)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-2 * a * u) u := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    convert hsq.const_mul (-a) using 1
    ring
  have h2 := h1.exp.const_mul (-(2 * a)⁻¹)
  convert h2 using 1
  field_simp [ha.ne']

private theorem tendsto_neg_inv_two_mul_exp {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ -(2 * a)⁻¹ * Real.exp (-a * t ^ 2)) atTop (𝓝 0) := by
  have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hquad : Tendsto (fun t : ℝ ↦ -a * t ^ 2) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) ht2
  simpa using (Real.tendsto_exp_atBot.comp hquad).const_mul (-(2 * a)⁻¹)

private theorem integrableOn_mul_exp_neg_mul_sq_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-a * u ^ 2)) (Set.Ioi (0 : ℝ)) := by
  refine integrableOn_Ioi_deriv_of_nonneg (a := 0) (l := 0)
    (g := fun t : ℝ ↦ -(2 * a)⁻¹ * Real.exp (-a * t ^ 2))
    (g' := fun u : ℝ ↦ u * Real.exp (-a * u ^ 2)) ?_ ?_ ?_ (tendsto_neg_inv_two_mul_exp ha)
  · exact (by fun_prop : Continuous fun t : ℝ ↦
      -(2 * a)⁻¹ * Real.exp (-a * t ^ 2)).continuousWithinAt
  · intro u _
    exact hasDerivAt_neg_inv_two_mul_exp ha u
  · intro u hu
    exact mul_nonneg (le_of_lt hu) (Real.exp_nonneg _)

private theorem integral_mul_exp_neg_mul_sq_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-a * u ^ 2) = (2 * a)⁻¹ := by
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t : ℝ ↦ -(2 * a)⁻¹ * Real.exp (-a * t ^ 2))
    (f' := fun u : ℝ ↦ u * Real.exp (-a * u ^ 2))
    (fun u _ ↦ hasDerivAt_neg_inv_two_mul_exp ha u)
    (integrableOn_mul_exp_neg_mul_sq_Ioi ha)
    (tendsto_neg_inv_two_mul_exp ha)
  have h0 : (0 : ℝ) - -(2 * a)⁻¹ * Real.exp (-a * (0 : ℝ) ^ 2) = (2 * a)⁻¹ := by
    simp
  rw [hval, h0]

private noncomputable def vel3ToProdEquiv : Vel3 ≃ᵐ (ℝ × ℝ) × ℝ :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)).trans
    ((MeasurableEquiv.prodComm).trans
      ((MeasurableEquiv.finTwoArrow).prodCongr (MeasurableEquiv.refl ℝ)))

private theorem measurePreserving_vel3ToProdEquiv :
    MeasurePreserving vel3ToProdEquiv volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)
      volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  have h3 : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) × ℝ)
      volume volume :=
    MeasureTheory.Measure.measurePreserving_swap
  have h4 : MeasurePreserving
      ((MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ).prodCongr (MeasurableEquiv.refl ℝ))
      volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).prod (MeasurePreserving.id volume)
  exact h4.comp (h3.comp (h2.comp h1))

private theorem vel3ToProdEquiv_apply (v : Vel3) :
    vel3ToProdEquiv v = ((v 0, v 1), v 2) := by
  rfl

private theorem norm_sq_vel3 (v : Vel3) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- The outgoing wall-Maxwellian flux integrand `M_θ(v) (n · v)` is integrable on
`outgoingVelSet`. -/
theorem integrableOn_outgoingVelSet_wallMaxwellian_mul {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (fun v ↦ wallMaxwellian θ v * inner ℝ outwardNormal3 v) outgoingVelSet := by
  set a : ℝ := (2 * θ)⁻¹
  have ha : 0 < a := inv_pos.mpr (by linarith)
  have hg : Integrable (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) :=
    integrable_exp_neg_mul_sq ha
  have h2d : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-a * p.1 ^ 2) * Real.exp (-a * p.2 ^ 2)) :=
    hg.mul_prod hg
  have hz_pos : IntegrableOn (fun u : ℝ ↦ u * Real.exp (-a * u ^ 2)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_mul_exp_neg_mul_sq_Ioi ha
  have hz_neg : IntegrableOn (fun z : ℝ ↦ (-z) * Real.exp (-a * z ^ 2)) (Set.Iio (0 : ℝ)) := by
    have hpre : (fun z : ℝ ↦ -z) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
      ext z; simp
    have hmp : MeasurePreserving (fun z : ℝ ↦ -z) (volume.restrict (Set.Iio (0 : ℝ)))
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      rw [← hpre]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
        measurableSet_Ioi
    have hcomp := hmp.integrable_comp_of_integrable hz_pos
    refine hcomp.congr (Eventually.of_forall fun z ↦ ?_)
    simp
  have h3d : IntegrableOn
      (fun q : (ℝ × ℝ) × ℝ ↦
        (2 * Real.pi * θ ^ 2)⁻¹ *
          ((Real.exp (-a * q.1.1 ^ 2) * Real.exp (-a * q.1.2 ^ 2)) *
            ((-q.2) * Real.exp (-a * q.2 ^ 2))))
      (Set.univ ×ˢ Set.Iio (0 : ℝ)) := by
    have hprod : Integrable
        (fun q : (ℝ × ℝ) × ℝ ↦
          (Real.exp (-a * q.1.1 ^ 2) * Real.exp (-a * q.1.2 ^ 2)) *
            ((-q.2) * Real.exp (-a * q.2 ^ 2)))
        (volume.prod (volume.restrict (Set.Iio (0 : ℝ)))) :=
      h2d.mul_prod hz_neg
    have hres : volume.prod (volume.restrict (Set.Iio (0 : ℝ))) =
        (volume : Measure ((ℝ × ℝ) × ℝ)).restrict (Set.univ ×ˢ Set.Iio (0 : ℝ)) := by
      rw [Measure.volume_eq_prod (ℝ × ℝ) ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hres] at hprod
    exact hprod.const_mul _
  have hpre : vel3ToProdEquiv ⁻¹' (Set.univ ×ˢ Set.Iio (0 : ℝ)) = outgoingVelSet := by
    ext v
    simp [vel3ToProdEquiv_apply, mem_outgoingVelSet_iff]
  have hmp_res : MeasurePreserving vel3ToProdEquiv (volume.restrict outgoingVelSet)
      (volume.restrict (Set.univ ×ˢ Set.Iio (0 : ℝ))) := by
    rw [← hpre]
    exact measurePreserving_vel3ToProdEquiv.restrict_preimage
      (MeasurableSet.univ.prod measurableSet_Iio)
  have hcomp := hmp_res.integrable_comp_of_integrable h3d
  refine hcomp.congr (Eventually.of_forall fun v ↦ ?_)
  simp only [Function.comp_def, vel3ToProdEquiv_apply, wallMaxwellian_apply,
    inner_outwardNormal3, norm_sq_vel3]
  have hexp :
      Real.exp (-((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / (2 * θ))) =
        Real.exp (-a * v 0 ^ 2) * Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [a]
    ring
  rw [hexp]
  ring

/-- Exact 3D flux normalization of the wall Maxwellian on the outgoing hemisphere:
`∫_{v : n·v > 0} M_θ(v) (n · v) dv = 1`. -/
theorem integral_outgoingVelSet_wallMaxwellian_mul {θ : ℝ} (hθ : 0 < θ) :
    ∫ v in outgoingVelSet, wallMaxwellian θ v * inner ℝ outwardNormal3 v = 1 := by
  set a : ℝ := (2 * θ)⁻¹
  have ha : 0 < a := inv_pos.mpr (by linarith)
  have hpre : vel3ToProdEquiv ⁻¹' (Set.univ ×ˢ Set.Iio (0 : ℝ)) = outgoingVelSet := by
    ext v
    simp [vel3ToProdEquiv_apply, mem_outgoingVelSet_iff]
  have hmp_res : MeasurePreserving vel3ToProdEquiv (volume.restrict outgoingVelSet)
      (volume.restrict (Set.univ ×ˢ Set.Iio (0 : ℝ))) := by
    rw [← hpre]
    exact measurePreserving_vel3ToProdEquiv.restrict_preimage
      (MeasurableSet.univ.prod measurableSet_Iio)
  let F : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
    (2 * Real.pi * θ ^ 2)⁻¹ *
      ((Real.exp (-a * q.1.1 ^ 2) * Real.exp (-a * q.1.2 ^ 2)) *
        ((-q.2) * Real.exp (-a * q.2 ^ 2)))
  have hEq : ∀ v : Vel3,
      wallMaxwellian θ v * inner ℝ outwardNormal3 v = F (vel3ToProdEquiv v) := by
    intro v
    simp only [F, vel3ToProdEquiv_apply, wallMaxwellian_apply,
      inner_outwardNormal3, norm_sq_vel3]
    have hexp :
        Real.exp (-((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / (2 * θ))) =
          Real.exp (-a * v 0 ^ 2) * Real.exp (-a * v 1 ^ 2) * Real.exp (-a * v 2 ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      simp only [a]
      ring
    rw [hexp]
    ring
  simp_rw [hEq]
  rw [hmp_res.integral_comp' F]
  have hres : (volume : Measure ((ℝ × ℝ) × ℝ)).restrict (Set.univ ×ˢ Set.Iio (0 : ℝ)) =
      volume.prod (volume.restrict (Set.Iio (0 : ℝ))) := by
    rw [Measure.volume_eq_prod (ℝ × ℝ) ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hres]
  simp only [F, integral_const_mul]
  rw [integral_prod_mul (f := fun p : ℝ × ℝ ↦ Real.exp (-a * p.1 ^ 2) * Real.exp (-a * p.2 ^ 2))
    (g := fun z : ℝ ↦ (-z) * Real.exp (-a * z ^ 2))]
  rw [Measure.volume_eq_prod ℝ ℝ,
    integral_prod_mul (f := fun x : ℝ ↦ Real.exp (-a * x ^ 2))
      (g := fun y : ℝ ↦ Real.exp (-a * y ^ 2))]
  rw [integral_gaussian a]
  have hz : ∫ z in Set.Iio (0 : ℝ), (-z) * Real.exp (-a * z ^ 2) = (2 * a)⁻¹ := by
    rw [← integral_Iic_eq_integral_Iio]
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ ↦ (-t) * Real.exp (-a * t ^ 2))
    simp only [neg_zero, neg_neg, neg_sq] at hneg
    rw [← hneg]
    exact integral_mul_exp_neg_mul_sq_Ioi ha
  rw [hz]
  have hsq : Real.sqrt (Real.pi / a) * Real.sqrt (Real.pi / a) = Real.pi / a :=
    Real.mul_self_sqrt (by positivity)
  rw [hsq]
  simp only [a]
  field_simp [hθ.ne', Real.pi_ne_zero]

/-- Exact 3D flux normalization of the wall Maxwellian on the incoming hemisphere:
`∫_{v : n·v < 0} M_θ(v) |n · v| dv = 1`. -/
theorem integral_incomingVelSet_wallMaxwellian_mul {θ : ℝ} (hθ : 0 < θ) :
    ∫ v in incomingVelSet, wallMaxwellian θ v * |inner ℝ outwardNormal3 v| = 1 := by
  have hmp : MeasurePreserving (MeasurableEquiv.neg Vel3) (volume.restrict incomingVelSet)
      (volume.restrict outgoingVelSet) := by
    have hpre : (MeasurableEquiv.neg Vel3) ⁻¹' outgoingVelSet = incomingVelSet := by
      ext v
      simp [mem_outgoingVelSet_iff, mem_incomingVelSet_iff]
    rw [← hpre]
    exact (Measure.measurePreserving_neg (volume : Measure Vel3)).restrict_preimage
      measurableSet_outgoingVelSet
  have hcongr :
      ∫ v in incomingVelSet, wallMaxwellian θ v * |inner ℝ outwardNormal3 v| =
        ∫ v in incomingVelSet,
          wallMaxwellian θ (MeasurableEquiv.neg Vel3 v) *
            inner ℝ outwardNormal3 (MeasurableEquiv.neg Vel3 v) := by
    refine setIntegral_congr_fun measurableSet_incomingVelSet fun v hv ↦ ?_
    rw [mem_incomingVelSet_iff] at hv
    have hnorm : ‖-v‖ = ‖v‖ := norm_neg v
    simp only [MeasurableEquiv.neg_apply]
    rw [wallMaxwellian_eq_of_norm_eq θ hnorm]
    simp only [inner_outwardNormal3, PiLp.neg_apply, neg_neg, abs_neg, abs_of_pos hv]
  rw [hcongr]
  rw [hmp.integral_comp' (fun w ↦ wallMaxwellian θ w * inner ℝ outwardNormal3 w)]
  exact integral_outgoingVelSet_wallMaxwellian_mul hθ

/-! ### 4. Non-Isothermal Wall Temperature and Measure Sandwich Bounds -/

/-- A boundary wall temperature profile `Θ : PeriodicBoundary → ℝ` is continuous and uniformly
bounded between `0 < a` and `b`. -/
public def IsWallTemperature (Θ : PeriodicBoundary → ℝ) (a b : ℝ) : Prop :=
  Continuous Θ ∧ 0 < a ∧ ∀ x, a ≤ Θ x ∧ Θ x ≤ b

/-- Definitional characterization of `IsWallTemperature`. -/
theorem isWallTemperature_iff (Θ : PeriodicBoundary → ℝ) (a b : ℝ) :
    IsWallTemperature Θ a b ↔ Continuous Θ ∧ 0 < a ∧ ∀ x, a ≤ Θ x ∧ Θ x ≤ b := Iff.rfl

/-- Continuity of a wall temperature profile. -/
theorem IsWallTemperature.continuous {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) : Continuous Θ := hΘ.1

/-- Strict positivity of the lower temperature bound. -/
theorem IsWallTemperature.lower_pos {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) : 0 < a := hΘ.2.1

/-- Pointwise lower bound `a ≤ Θ(x)`. -/
theorem IsWallTemperature.lower_le {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) (x : PeriodicBoundary) : a ≤ Θ x := (hΘ.2.2 x).1

/-- Pointwise upper bound `Θ(x) ≤ b`. -/
theorem IsWallTemperature.le_upper {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) (x : PeriodicBoundary) : Θ x ≤ b := (hΘ.2.2 x).2

/-- The lower temperature bound does not exceed the upper bound. -/
theorem IsWallTemperature.lower_le_upper {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) : a ≤ b :=
  (hΘ.lower_le 0).trans (hΘ.le_upper 0)

/-- The upper temperature bound is strictly positive. -/
theorem IsWallTemperature.upper_pos {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) : 0 < b :=
  lt_of_lt_of_le hΘ.lower_pos hΘ.lower_le_upper

/-- The wall temperature is strictly positive at every boundary point. -/
theorem IsWallTemperature.temp_pos {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) (x : PeriodicBoundary) : 0 < Θ x :=
  lt_of_lt_of_le hΘ.lower_pos (hΘ.lower_le x)

/-- The wall temperature field is measurable. -/
theorem IsWallTemperature.measurable {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) : Measurable Θ :=
  hΘ.continuous.measurable

/-- Upper pointwise Maxwellian sandwich bound for temperatures `0 < a ≤ θ ≤ b`. -/
theorem wallMaxwellian_le_of_bounds {a b θ : ℝ} (ha : 0 < a) (hab : a ≤ θ) (hθb : θ ≤ b)
    (v : Vel3) :
    wallMaxwellian θ v ≤ (b ^ 2 / a ^ 2) * wallMaxwellian b v := by
  have hθ : 0 < θ := lt_of_lt_of_le ha hab
  have hb : 0 < b := lt_of_lt_of_le hθ hθb
  rw [wallMaxwellian_apply, wallMaxwellian_apply]
  have hcoeff : (2 * Real.pi * θ ^ 2)⁻¹ ≤ (b ^ 2 / a ^ 2) * (2 * Real.pi * b ^ 2)⁻¹ := by
    have hrewrite : (b ^ 2 / a ^ 2) * (2 * Real.pi * b ^ 2)⁻¹ = (2 * Real.pi * a ^ 2)⁻¹ := by
      field_simp [ha.ne', hb.ne', Real.pi_ne_zero]
    rw [hrewrite]
    gcongr
  have hexp : Real.exp (-(‖v‖ ^ 2 / (2 * θ))) ≤ Real.exp (-(‖v‖ ^ 2 / (2 * b))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    gcongr
  calc
    (2 * Real.pi * θ ^ 2)⁻¹ * Real.exp (-(‖v‖ ^ 2 / (2 * θ)))
        ≤ ((b ^ 2 / a ^ 2) * (2 * Real.pi * b ^ 2)⁻¹) * Real.exp (-(‖v‖ ^ 2 / (2 * b))) := by
          gcongr
    _ = (b ^ 2 / a ^ 2) * ((2 * Real.pi * b ^ 2)⁻¹ * Real.exp (-(‖v‖ ^ 2 / (2 * b)))) := by
          ring

/-- Lower pointwise Maxwellian sandwich bound for temperatures `0 < a ≤ θ ≤ b`. -/
theorem wallMaxwellian_ge_of_bounds {a b θ : ℝ} (ha : 0 < a) (hab : a ≤ θ) (hθb : θ ≤ b)
    (v : Vel3) :
    (a ^ 2 / b ^ 2) * wallMaxwellian a v ≤ wallMaxwellian θ v := by
  have hθ : 0 < θ := lt_of_lt_of_le ha hab
  have hb : 0 < b := lt_of_lt_of_le hθ hθb
  rw [wallMaxwellian_apply, wallMaxwellian_apply]
  have hcoeff : (a ^ 2 / b ^ 2) * (2 * Real.pi * a ^ 2)⁻¹ ≤ (2 * Real.pi * θ ^ 2)⁻¹ := by
    have hrewrite : (a ^ 2 / b ^ 2) * (2 * Real.pi * a ^ 2)⁻¹ = (2 * Real.pi * b ^ 2)⁻¹ := by
      field_simp [ha.ne', hb.ne', Real.pi_ne_zero]
    rw [hrewrite]
    gcongr
  have hexp : Real.exp (-(‖v‖ ^ 2 / (2 * a))) ≤ Real.exp (-(‖v‖ ^ 2 / (2 * θ))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    gcongr
  calc
    (a ^ 2 / b ^ 2) * ((2 * Real.pi * a ^ 2)⁻¹ * Real.exp (-(‖v‖ ^ 2 / (2 * a))))
        = ((a ^ 2 / b ^ 2) * (2 * Real.pi * a ^ 2)⁻¹) * Real.exp (-(‖v‖ ^ 2 / (2 * a))) := by
          ring
    _ ≤ (2 * Real.pi * θ ^ 2)⁻¹ * Real.exp (-(‖v‖ ^ 2 / (2 * θ))) := by
          gcongr

/-- Outgoing wall-Maxwellian flux integrand composed with any measurable boundary map `y` is
integrable on `outgoingVelSet`. -/
theorem integrableOn_outgoingVelSet_wallMaxwellian_comp {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) {y : Vel3 → PeriodicBoundary} (hy : Measurable y) :
    IntegrableOn (fun v ↦ wallMaxwellian (Θ (y v)) v * inner ℝ outwardNormal3 v)
      outgoingVelSet := by
  have hdom : IntegrableOn
      (fun v ↦ (b ^ 2 / a ^ 2) *
        (wallMaxwellian b v * inner ℝ outwardNormal3 v))
      outgoingVelSet :=
    (integrableOn_outgoingVelSet_wallMaxwellian_mul hΘ.upper_pos).const_mul _
  have hmeas : Measurable (fun v ↦ wallMaxwellian (Θ (y v)) v * inner ℝ outwardNormal3 v) := by
    have ht : Measurable (fun v ↦ Θ (y v)) := hΘ.measurable.comp hy
    have hn : Measurable (fun v : Vel3 ↦ ‖v‖) := continuous_norm.measurable
    have hin : Measurable (fun v : Vel3 ↦ inner ℝ outwardNormal3 v) :=
      (continuous_const.inner continuous_id).measurable
    simp only [wallMaxwellian_apply]
    exact (((measurable_const.mul (ht.pow_const 2)).inv).mul
      (Real.measurable_exp.comp (((hn.pow_const 2).div (measurable_const.mul ht)).neg))).mul hin
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_outgoingVelSet] with v hv
  have hnv : 0 < inner ℝ outwardNormal3 v := by
    simpa [outgoingVelSet_def] using hv
  have hnonneg : 0 ≤ wallMaxwellian (Θ (y v)) v * inner ℝ outwardNormal3 v :=
    mul_nonneg (wallMaxwellian_nonneg _ v) (le_of_lt hnv)
  rw [Real.norm_of_nonneg hnonneg]
  have hle := wallMaxwellian_le_of_bounds hΘ.lower_pos (hΘ.lower_le (y v)) (hΘ.le_upper (y v)) v
  calc
    wallMaxwellian (Θ (y v)) v * inner ℝ outwardNormal3 v
        ≤ ((b ^ 2 / a ^ 2) * wallMaxwellian b v) *
            inner ℝ outwardNormal3 v := by gcongr
    _ = (b ^ 2 / a ^ 2) *
          (wallMaxwellian b v * inner ℝ outwardNormal3 v) := by ring

/-- Upper sandwich bound on the outgoing flux integral for a variable boundary temperature
evaluated along any measurable map `y : Vel3 → PeriodicBoundary`. -/
theorem integral_outgoingVelSet_wallMaxwellian_comp_le {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) {y : Vel3 → PeriodicBoundary} (hy : Measurable y) :
    ∫ v in outgoingVelSet, wallMaxwellian (Θ (y v)) v * inner ℝ outwardNormal3 v ≤
      b ^ 2 / a ^ 2 := by
  have hdom : IntegrableOn
      (fun v ↦ (b ^ 2 / a ^ 2) *
        (wallMaxwellian b v * inner ℝ outwardNormal3 v))
      outgoingVelSet :=
    (integrableOn_outgoingVelSet_wallMaxwellian_mul hΘ.upper_pos).const_mul _
  have hmono :
      ∫ v in outgoingVelSet, wallMaxwellian (Θ (y v)) v * inner ℝ outwardNormal3 v ≤
        ∫ v in outgoingVelSet,
          (b ^ 2 / a ^ 2) *
            (wallMaxwellian b v * inner ℝ outwardNormal3 v) := by
    refine setIntegral_mono_on (integrableOn_outgoingVelSet_wallMaxwellian_comp hΘ hy) hdom
      measurableSet_outgoingVelSet fun v hv ↦ ?_
    have hnv : 0 < inner ℝ outwardNormal3 v := by simpa [outgoingVelSet_def] using hv
    have hle := wallMaxwellian_le_of_bounds hΘ.lower_pos (hΘ.lower_le (y v)) (hΘ.le_upper (y v)) v
    calc
      wallMaxwellian (Θ (y v)) v * inner ℝ outwardNormal3 v
          ≤ ((b ^ 2 / a ^ 2) * wallMaxwellian b v) *
              inner ℝ outwardNormal3 v := by gcongr
      _ = (b ^ 2 / a ^ 2) *
            (wallMaxwellian b v * inner ℝ outwardNormal3 v) := by ring
  calc
    ∫ v in outgoingVelSet, wallMaxwellian (Θ (y v)) v * inner ℝ outwardNormal3 v
        ≤ ∫ v in outgoingVelSet,
            (b ^ 2 / a ^ 2) *
              (wallMaxwellian b v * inner ℝ outwardNormal3 v) := hmono
    _ = (b ^ 2 / a ^ 2) *
          ∫ v in outgoingVelSet, wallMaxwellian b v * inner ℝ outwardNormal3 v :=
          integral_const_mul _ _
    _ = b ^ 2 / a ^ 2 := by
          rw [integral_outgoingVelSet_wallMaxwellian_mul hΘ.upper_pos, mul_one]

/-- Lower sandwich bound on the outgoing flux integral for a variable boundary temperature
evaluated along any measurable map `y : Vel3 → PeriodicBoundary`. -/
theorem integral_outgoingVelSet_wallMaxwellian_comp_ge {Θ : PeriodicBoundary → ℝ} {a b : ℝ}
    (hΘ : IsWallTemperature Θ a b) {y : Vel3 → PeriodicBoundary} (hy : Measurable y) :
    a ^ 2 / b ^ 2 ≤
      ∫ v in outgoingVelSet, wallMaxwellian (Θ (y v)) v * inner ℝ outwardNormal3 v := by
  have hlow : IntegrableOn
      (fun v ↦ (a ^ 2 / b ^ 2) *
        (wallMaxwellian a v * inner ℝ outwardNormal3 v))
      outgoingVelSet :=
    (integrableOn_outgoingVelSet_wallMaxwellian_mul hΘ.lower_pos).const_mul _
  have hmono :
      ∫ v in outgoingVelSet,
          (a ^ 2 / b ^ 2) *
            (wallMaxwellian a v * inner ℝ outwardNormal3 v) ≤
        ∫ v in outgoingVelSet, wallMaxwellian (Θ (y v)) v * inner ℝ outwardNormal3 v := by
    refine setIntegral_mono_on hlow (integrableOn_outgoingVelSet_wallMaxwellian_comp hΘ hy)
      measurableSet_outgoingVelSet fun v hv ↦ ?_
    have hnv : 0 < inner ℝ outwardNormal3 v := by simpa [outgoingVelSet_def] using hv
    have hge := wallMaxwellian_ge_of_bounds hΘ.lower_pos (hΘ.lower_le (y v)) (hΘ.le_upper (y v)) v
    calc
      (a ^ 2 / b ^ 2) *
            (wallMaxwellian a v * inner ℝ outwardNormal3 v)
          = ((a ^ 2 / b ^ 2) * wallMaxwellian a v) *
              inner ℝ outwardNormal3 v := by ring
      _ ≤ wallMaxwellian (Θ (y v)) v * inner ℝ outwardNormal3 v := by gcongr
  calc
    a ^ 2 / b ^ 2
        = (a ^ 2 / b ^ 2) *
            ∫ v in outgoingVelSet, wallMaxwellian a v * inner ℝ outwardNormal3 v := by
          rw [integral_outgoingVelSet_wallMaxwellian_mul hΘ.lower_pos, mul_one]
    _ = ∫ v in outgoingVelSet,
          (a ^ 2 / b ^ 2) *
            (wallMaxwellian a v * inner ℝ outwardNormal3 v) :=
          (integral_const_mul _ _).symm
    _ ≤ ∫ v in outgoingVelSet, wallMaxwellian (Θ (y v)) v * inner ℝ outwardNormal3 v :=
          hmono

/-! ### 5. Exponential Moment Integrability and Global Gravitational Maxwellian -/

/-- For any vertical exponential weight `δ : ℝ` and positive temperature `θ > 0`,
`exp(δ |v₃|) M_θ(v) (n · v)` is integrable on `outgoingVelSet`. -/
theorem integrableOn_exp_mul_wallMaxwellian_outgoing {θ : ℝ} (hθ : 0 < θ) (δ : ℝ) :
    IntegrableOn
      (fun v ↦ Real.exp (δ * |v 2|) * wallMaxwellian θ v * inner ℝ outwardNormal3 v)
      outgoingVelSet := by
  have h2θ : 0 < 2 * θ := by linarith
  have hdom : IntegrableOn
      (fun v ↦ (4 * Real.exp (θ * δ ^ 2)) *
        (wallMaxwellian (2 * θ) v * inner ℝ outwardNormal3 v))
      outgoingVelSet :=
    (integrableOn_outgoingVelSet_wallMaxwellian_mul h2θ).const_mul _
  have hcont : Continuous
      (fun v : Vel3 ↦ Real.exp (δ * |v 2|) * wallMaxwellian θ v * inner ℝ outwardNormal3 v) := by
    have hv2 : Continuous (fun v : Vel3 ↦ v 2) := (EuclideanSpace.proj (2 : Fin 3)).continuous
    have hin : Continuous (fun v : Vel3 ↦ inner ℝ outwardNormal3 v) :=
      continuous_const.inner continuous_id
    exact ((Real.continuous_exp.comp (continuous_const.mul hv2.abs)).mul
      (continuous_wallMaxwellian θ)).mul hin
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_outgoingVelSet] with v hv
  have hnv : 0 < inner ℝ outwardNormal3 v := by simpa [outgoingVelSet_def] using hv
  have hnonneg : 0 ≤ Real.exp (δ * |v 2|) * wallMaxwellian θ v * inner ℝ outwardNormal3 v :=
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (wallMaxwellian_nonneg θ v)) (le_of_lt hnv)
  rw [Real.norm_of_nonneg hnonneg]
  have hv2_le : |v 2| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, norm_sq_vel3]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hexp_arg :
      δ * |v 2| + -(‖v‖ ^ 2 / (2 * θ)) ≤ θ * δ ^ 2 + -(‖v‖ ^ 2 / (2 * (2 * θ))) := by
    have hsq : 0 ≤ (|v 2| / (2 * θ) - δ) ^ 2 * θ := by positivity
    have h1 : δ * |v 2| - |v 2| ^ 2 / (4 * θ) ≤ θ * δ ^ 2 := by
      have hident : (|v 2| / (2 * θ) - δ) ^ 2 * θ =
          |v 2| ^ 2 / (4 * θ) - δ * |v 2| + θ * δ ^ 2 := by
        field_simp [hθ.ne']
        ring
      linarith
    have h2 : |v 2| ^ 2 / (4 * θ) ≤ ‖v‖ ^ 2 / (4 * θ) := by gcongr
    have h3 : ‖v‖ ^ 2 / (2 * θ) - ‖v‖ ^ 2 / (2 * (2 * θ)) = ‖v‖ ^ 2 / (4 * θ) := by
      field_simp [hθ.ne']
      ring
    linarith
  have hpt : Real.exp (δ * |v 2|) * wallMaxwellian θ v ≤
      (4 * Real.exp (θ * δ ^ 2)) * wallMaxwellian (2 * θ) v := by
    rw [wallMaxwellian_apply, wallMaxwellian_apply]
    have hcoeff : (2 * Real.pi * θ ^ 2)⁻¹ = 4 * (2 * Real.pi * (2 * θ) ^ 2)⁻¹ := by
      field_simp [hθ.ne', Real.pi_ne_zero]
      ring
    have hexp :
        Real.exp (δ * |v 2|) * Real.exp (-(‖v‖ ^ 2 / (2 * θ))) ≤
          Real.exp (θ * δ ^ 2) * Real.exp (-(‖v‖ ^ 2 / (2 * (2 * θ)))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hexp_arg
    calc
      Real.exp (δ * |v 2|) * ((2 * Real.pi * θ ^ 2)⁻¹ * Real.exp (-(‖v‖ ^ 2 / (2 * θ))))
          = (2 * Real.pi * θ ^ 2)⁻¹ *
              (Real.exp (δ * |v 2|) * Real.exp (-(‖v‖ ^ 2 / (2 * θ)))) := by ring
      _ ≤ (4 * (2 * Real.pi * (2 * θ) ^ 2)⁻¹) *
            (Real.exp (θ * δ ^ 2) * Real.exp (-(‖v‖ ^ 2 / (2 * (2 * θ))))) := by
            rw [← hcoeff]
            gcongr
      _ = (4 * Real.exp (θ * δ ^ 2)) *
            ((2 * Real.pi * (2 * θ) ^ 2)⁻¹ * Real.exp (-(‖v‖ ^ 2 / (2 * (2 * θ))))) := by
            ring
  calc
    Real.exp (δ * |v 2|) * wallMaxwellian θ v * inner ℝ outwardNormal3 v
        ≤ ((4 * Real.exp (θ * δ ^ 2)) * wallMaxwellian (2 * θ) v) *
            inner ℝ outwardNormal3 v := by gcongr
    _ = (4 * Real.exp (θ * δ ^ 2)) *
          (wallMaxwellian (2 * θ) v * inner ℝ outwardNormal3 v) := by ring

/-- Quadratic exponential moment integrability of the wall Maxwellian whenever `α < (2 θ)⁻¹`. -/
theorem integrable_exp_norm_sq_mul_wallMaxwellian {θ α : ℝ} (hθ : 0 < θ)
    (hα : α < (2 * θ)⁻¹) :
    Integrable (fun v : Vel3 ↦ Real.exp (α * ‖v‖ ^ 2) * wallMaxwellian θ v) := by
  set c : ℝ := (2 * θ)⁻¹ - α
  have hc : 0 < c := sub_pos.mpr hα
  have hg : Integrable (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) :=
    integrable_exp_neg_mul_sq hc
  have h3d : Integrable
      (fun q : (ℝ × ℝ) × ℝ ↦
        (2 * Real.pi * θ ^ 2)⁻¹ *
          ((Real.exp (-c * q.1.1 ^ 2) * Real.exp (-c * q.1.2 ^ 2)) *
            Real.exp (-c * q.2 ^ 2))) :=
    ((hg.mul_prod hg).mul_prod hg).const_mul _
  have hcomp := measurePreserving_vel3ToProdEquiv.integrable_comp_of_integrable h3d
  refine hcomp.congr (Eventually.of_forall fun v ↦ ?_)
  simp only [Function.comp_def, vel3ToProdEquiv_apply, wallMaxwellian_apply, norm_sq_vel3]
  have hexp :
      Real.exp (α * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) *
          Real.exp (-((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / (2 * θ))) =
        Real.exp (-c * v 0 ^ 2) * Real.exp (-c * v 1 ^ 2) * Real.exp (-c * v 2 ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [c]
    field_simp [hθ.ne']
    ring
  calc
    (2 * Real.pi * θ ^ 2)⁻¹ *
        (Real.exp (-c * v 0 ^ 2) * Real.exp (-c * v 1 ^ 2) * Real.exp (-c * v 2 ^ 2))
        = (2 * Real.pi * θ ^ 2)⁻¹ *
            (Real.exp (α * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) *
              Real.exp (-((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / (2 * θ)))) := by rw [hexp]
    _ = Real.exp (α * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) *
          ((2 * Real.pi * θ ^ 2)⁻¹ *
            Real.exp (-((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / (2 * θ)))) := by ring

/-- Global gravitational equilibrium Maxwellian `M_Φ(x, v) = (2 π)⁻¹ exp(-‖v‖² / 2 - Φ(x))`. -/
public noncomputable def globalGravMaxwellian (Φ : PeriodicHalfSpace → ℝ) (x : PeriodicHalfSpace)
    (v : Vel3) : ℝ :=
  (2 * Real.pi)⁻¹ * Real.exp (-(‖v‖ ^ 2 / 2) - Φ x)

/-- Definitional characterization of `globalGravMaxwellian`. -/
theorem globalGravMaxwellian_def (Φ : PeriodicHalfSpace → ℝ) :
    globalGravMaxwellian Φ = fun x v ↦
      (2 * Real.pi)⁻¹ * Real.exp (-(‖v‖ ^ 2 / 2) - Φ x) := by rfl

@[simp]
theorem globalGravMaxwellian_apply (Φ : PeriodicHalfSpace → ℝ) (x : PeriodicHalfSpace)
    (v : Vel3) :
    globalGravMaxwellian Φ x v = (2 * Real.pi)⁻¹ * Real.exp (-(‖v‖ ^ 2 / 2) - Φ x) := by rfl

/-- The global gravitational Maxwellian is strictly positive everywhere. -/
theorem globalGravMaxwellian_pos (Φ : PeriodicHalfSpace → ℝ) (x : PeriodicHalfSpace)
    (v : Vel3) :
    0 < globalGravMaxwellian Φ x v := by
  rw [globalGravMaxwellian_apply]
  positivity

/-- The global gravitational Maxwellian is integrable on the half-space phase domain
`halfSpaceInterior × ℝ³` whenever `Φ` is measurable and grows at least linearly in height `x₃`. -/
theorem integrableOn_globalGravMaxwellian {Φ : PeriodicHalfSpace → ℝ} (hΦ : Measurable Φ)
    (hgrow : ∃ c > 0, ∀ x ∈ halfSpaceInterior, c * x.2 ≤ Φ x) :
    IntegrableOn (fun p : PeriodicHalfSpace × Vel3 ↦ globalGravMaxwellian Φ p.1 p.2)
      (halfSpaceInterior ×ˢ Set.univ) := by
  rcases hgrow with ⟨c, hc, hΦc⟩
  have hbdry : Integrable (fun _ : PeriodicBoundary ↦ (1 : ℝ)) := by
    have : IsFiniteMeasure (volume : Measure PeriodicBoundary) := by
      constructor
      rw [volume_periodicBoundary]
      exact ENNReal.one_lt_top
    exact integrable_const (1 : ℝ)
  have hz : IntegrableOn (fun z : ℝ ↦ Real.exp (-c * z)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have hx : IntegrableOn (fun x : PeriodicHalfSpace ↦ Real.exp (-c * x.2)) halfSpaceInterior := by
    have hprod : Integrable (fun x : PeriodicHalfSpace ↦ (1 : ℝ) * Real.exp (-c * x.2))
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      hbdry.mul_prod hz
    have hset : halfSpaceInterior = Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
      ext x; simp [halfSpaceInterior_def]
    have hres : volume.prod (volume.restrict (Set.Ioi (0 : ℝ))) =
        (volume : Measure PeriodicHalfSpace).restrict halfSpaceInterior := by
      rw [hset, Measure.volume_eq_prod PeriodicBoundary ℝ, ← Measure.prod_restrict,
        Measure.restrict_univ]
    rw [hres] at hprod
    change Integrable (fun x : PeriodicHalfSpace ↦ Real.exp (-c * x.2))
      (volume.restrict halfSpaceInterior)
    simpa [one_mul] using hprod
  have hv : Integrable (fun v : Vel3 ↦ wallMaxwellian 1 v) := by
    have h := integrable_exp_norm_sq_mul_wallMaxwellian (θ := 1) (α := 0) one_pos (by norm_num)
    simpa using h
  have hdom : IntegrableOn
      (fun p : PeriodicHalfSpace × Vel3 ↦ Real.exp (-c * p.1.2) * wallMaxwellian 1 p.2)
      (halfSpaceInterior ×ˢ Set.univ) := by
    have hprod : Integrable
        (fun p : PeriodicHalfSpace × Vel3 ↦ Real.exp (-c * p.1.2) * wallMaxwellian 1 p.2)
        ((volume.restrict halfSpaceInterior).prod (volume : Measure Vel3)) :=
      hx.mul_prod hv
    have hres : (volume.restrict halfSpaceInterior).prod (volume : Measure Vel3) =
        (volume : Measure (PeriodicHalfSpace × Vel3)).restrict (halfSpaceInterior ×ˢ Set.univ) := by
      rw [Measure.volume_eq_prod PeriodicHalfSpace Vel3, ← Measure.prod_restrict,
        Measure.restrict_univ]
    rw [hres] at hprod
    exact hprod
  have hmeas : Measurable
      (fun p : PeriodicHalfSpace × Vel3 ↦ globalGravMaxwellian Φ p.1 p.2) := by
    simp only [globalGravMaxwellian_apply]
    have hvnorm : Measurable (fun p : PeriodicHalfSpace × Vel3 ↦ ‖p.2‖) :=
      (continuous_norm.comp continuous_snd).measurable
    exact measurable_const.mul
      (Real.measurable_exp.comp
        ((((hvnorm.pow_const 2).div_const 2).neg).sub (hΦ.comp measurable_fst)))
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_halfSpaceInterior.prod MeasurableSet.univ)]
    with p hp
  have hp1 : p.1 ∈ halfSpaceInterior := hp.1
  rw [Real.norm_of_nonneg (le_of_lt (globalGravMaxwellian_pos Φ p.1 p.2))]
  simp only [globalGravMaxwellian_apply, wallMaxwellian_apply, one_pow, mul_one]
  have hle : -(‖p.2‖ ^ 2 / 2) - Φ p.1 ≤ -c * p.1.2 + -(‖p.2‖ ^ 2 / 2) := by
    have hΦp := hΦc p.1 hp1
    linarith
  calc
    (2 * Real.pi)⁻¹ * Real.exp (-(‖p.2‖ ^ 2 / 2) - Φ p.1)
        ≤ (2 * Real.pi)⁻¹ * Real.exp (-c * p.1.2 + -(‖p.2‖ ^ 2 / 2)) := by
          gcongr
    _ = Real.exp (-c * p.1.2) * ((2 * Real.pi)⁻¹ * Real.exp (-(‖p.2‖ ^ 2 / 2))) := by
          rw [Real.exp_add]
          ring

/-! ### 6. Concrete Non-Constant Wall Temperature Witness -/

/-- Concrete non-constant continuous wall temperature profile on `𝕋²`:
`θ(x₀, x₁) = 2 + Re(exp(2 π i x₀)) ∈ [1, 3]`. -/
public noncomputable def sampleWallTemp (x : PeriodicBoundary) : ℝ :=
  2 + ((AddCircle.toCircle (x 0) : ℂ).re)

/-- Definitional characterization of `sampleWallTemp`. -/
theorem sampleWallTemp_def :
    sampleWallTemp = fun x : PeriodicBoundary ↦ 2 + ((AddCircle.toCircle (x 0) : ℂ).re) := by rfl

@[simp]
theorem sampleWallTemp_apply (x : PeriodicBoundary) :
    sampleWallTemp x = 2 + ((AddCircle.toCircle (x 0) : ℂ).re) := by rfl

/-- `sampleWallTemp` satisfies `IsWallTemperature` with uniform bounds `1` and `3`. -/
theorem isWallTemperature_sampleWallTemp : IsWallTemperature sampleWallTemp 1 3 := by
  refine ⟨?_, by norm_num, fun x ↦ ⟨?_, ?_⟩⟩
  · have h0 : Continuous (fun x : PeriodicBoundary ↦ x 0) := continuous_apply 0
    have h1 : Continuous (fun x : PeriodicBoundary ↦ AddCircle.toCircle (x 0)) :=
      AddCircle.continuous_toCircle.comp h0
    have h2 : Continuous (fun x : PeriodicBoundary ↦ ((AddCircle.toCircle (x 0) : Circle) : ℂ)) :=
      continuous_subtype_val.comp h1
    exact continuous_const.add (Complex.continuous_re.comp h2)
  · have habs : |((AddCircle.toCircle (x 0) : ℂ).re)| ≤ 1 := by
      calc
        |((AddCircle.toCircle (x 0) : ℂ).re)|
            ≤ ‖(AddCircle.toCircle (x 0) : ℂ)‖ := Complex.abs_re_le_norm _
        _ = 1 := by simp
    have hre : -1 ≤ ((AddCircle.toCircle (x 0) : ℂ).re) := (abs_le.mp habs).1
    simp only [sampleWallTemp_apply]
    linarith
  · have habs : |((AddCircle.toCircle (x 0) : ℂ).re)| ≤ 1 := by
      calc
        |((AddCircle.toCircle (x 0) : ℂ).re)|
            ≤ ‖(AddCircle.toCircle (x 0) : ℂ)‖ := Complex.abs_re_le_norm _
        _ = 1 := by simp
    have hre : ((AddCircle.toCircle (x 0) : ℂ).re) ≤ 1 := (abs_le.mp habs).2
    simp only [sampleWallTemp_apply]
    linarith

/-- `sampleWallTemp` is genuinely non-constant on the periodic boundary `𝕋²`. -/
theorem sampleWallTemp_nonconstant :
    sampleWallTemp 0 ≠
      sampleWallTemp (fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)) := by
  have h0 : sampleWallTemp 0 = 3 := by
    simp [sampleWallTemp_apply]
    norm_num
  have hhalf : sampleWallTemp (fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)) = 1 := by
    change 2 + ((AddCircle.toCircle ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : ℂ).re) = 1
    rw [AddCircle.toCircle_apply_mk]
    have harg : (2 * Real.pi / (1 : ℝ) * (1 / 2 : ℝ)) = Real.pi := by ring
    rw [harg]
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
    norm_num
  rw [h0, hhalf]
  norm_num

end KineticTransport
