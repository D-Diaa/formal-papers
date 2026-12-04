module

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.Sobolev.PeriodicBox.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The Periodic Unfolding Operator on Euclidean Domains

This module develops the periodic unfolding operator $\mathcal{T}_\varepsilon$ of
Cioranescu–Damlamian–Griso (2008) on `EuclideanSpace ℝ (Fin d)`:

- Reference unit cell `unitCell L`, half-open cell `halfOpenUnitCell L`, closed cell
  `closedUnitCell L`, scaled cell geometry `scaledClosedCell ε L ζ` and `scaledOpenCell ε L ζ`,
  admissible cell index set `unfoldingIndexSet Ω ε L`, tiled union `unfoldingUnion Ω ε L`, and
  interior unfolded domain `unfoldingDomain Ω ε L` ($\hat{\Omega}^\varepsilon$).
- Lattice floor–remainder decomposition `cellFloorIdx L z`, `cellFloor L z`, `cellRemainder L z`
  satisfying `cellFloor L z + cellRemainder L z = z` with `cellRemainder L z ∈ halfOpenUnitCell L`.
- The periodic unfolding operator `periodicUnfold Ω ε L v : EuclideanSpace ℝ (Fin d) →
  EuclideanSpace ℝ (Fin d) → α` for universe-polymorphic codomain `α`, with pointwise evaluation,
  linearity, scalar multiplication, and multiplicativity laws.
- The exact Bochner integral unfolding identity
  `(PeriodicBox.boxVol L)⁻¹ • ∫ p in Ω ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 =
  ∫ x in unfoldingDomain Ω ε L, v x` (and iterated Fubini and real-valued forms) for any bounded
  domain `Ω` with `0 < ε` and `∀ i, 0 < L i`, together with full-tiling and partial-cell witnesses.

## Main declarations

- Cell geometry and lattice decomposition: `PeriodicUnfolding.unitCell`,
  `PeriodicUnfolding.halfOpenUnitCell`, `PeriodicUnfolding.closedUnitCell`,
  `PeriodicUnfolding.volume_unitCell`, `PeriodicUnfolding.volume_real_unitCell`,
  `PeriodicUnfolding.latticeShift`, `PeriodicUnfolding.scaledCellMap`,
  `PeriodicUnfolding.scaledClosedCell`, `PeriodicUnfolding.scaledOpenCell`,
  `PeriodicUnfolding.volume_real_scaledOpenCell`, `PeriodicUnfolding.unfoldingIndexSet`,
  `PeriodicUnfolding.unfoldingUnion`, `PeriodicUnfolding.unfoldingDomain`,
  `PeriodicUnfolding.cellFloorIdx`, `PeriodicUnfolding.cellFloor`,
  `PeriodicUnfolding.cellRemainder`, `PeriodicUnfolding.cellFloor_add_cellRemainder`,
  `PeriodicUnfolding.cellRemainder_mem_halfOpenUnitCell`,
  `PeriodicUnfolding.eq_cellFloorIdx_of_add_mem_halfOpenUnitCell`,
  `PeriodicUnfolding.finite_unfoldingIndexSet_of_isBounded`.
- Unfolding operator and integration formula: `PeriodicUnfolding.unfoldPoint`,
  `PeriodicUnfolding.periodicUnfold`, `PeriodicUnfolding.periodicUnfold_add`,
  `PeriodicUnfolding.periodicUnfold_sub`, `PeriodicUnfolding.periodicUnfold_neg`,
  `PeriodicUnfolding.periodicUnfold_smul`, `PeriodicUnfolding.periodicUnfold_mul`,
  `PeriodicUnfolding.integral_scaledOpenCell_eq`,
  `PeriodicUnfolding.integrableOn_periodicUnfold_of_integrableOn`,
  `PeriodicUnfolding.integral_periodicUnfold_eq`,
  `PeriodicUnfolding.integral_periodicUnfold_iterated_eq`,
  `PeriodicUnfolding.integral_periodicUnfold_real_eq`.
- Witnesses: `PeriodicUnfolding.unfoldingDomain_closedUnitBox_two_eq`,
  `PeriodicUnfolding.unfoldingDomain_partialInterval_strict_ssubset`.
-/

@[expose] public section

noncomputable section

namespace PeriodicUnfolding

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### 1. Periodic Cell Geometry and Tiled Domain -/

section CellGeometry

variable {d : ℕ}

/-- The open reference periodic cell `∏ i, (0, L i)` inside `EuclideanSpace ℝ (Fin d)`. -/
def unitCell (L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, 0 < y i ∧ y i < L i}

theorem unitCell_def (L : Fin d → ℝ) :
    unitCell L = {y | ∀ i, 0 < y i ∧ y i < L i} := rfl

@[simp, grind =]
theorem mem_unitCell_iff {L : Fin d → ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ unitCell L ↔ ∀ i, 0 < y i ∧ y i < L i := Iff.rfl

/-- The half-open fundamental periodic cell `∏ i, [0, L i)` inside `EuclideanSpace ℝ (Fin d)`. -/
def halfOpenUnitCell (L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i, 0 ≤ y i ∧ y i < L i}

theorem halfOpenUnitCell_def (L : Fin d → ℝ) :
    halfOpenUnitCell L = {y | ∀ i, 0 ≤ y i ∧ y i < L i} := rfl

@[simp, grind =]
theorem mem_halfOpenUnitCell_iff {L : Fin d → ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ halfOpenUnitCell L ↔ ∀ i, 0 ≤ y i ∧ y i < L i := Iff.rfl

/-- The open unit cell is contained in the half-open unit cell. -/
theorem unitCell_subset_halfOpenUnitCell (L : Fin d → ℝ) :
    unitCell L ⊆ halfOpenUnitCell L :=
  fun _ hy i ↦ ⟨(hy i).1.le, (hy i).2⟩

/-- The closed reference periodic cell `∏ i, [0, L i]` inside `EuclideanSpace ℝ (Fin d)`. -/
def closedUnitCell (L : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  PaperLib.Analysis.PDE.euclideanBox 0 (WithLp.toLp 2 L)

theorem closedUnitCell_def (L : Fin d → ℝ) :
    closedUnitCell L = PaperLib.Analysis.PDE.euclideanBox 0 (WithLp.toLp 2 L) := rfl

@[simp, grind =]
theorem mem_closedUnitCell_iff {L : Fin d → ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ closedUnitCell L ↔ ∀ i, 0 ≤ y i ∧ y i ≤ L i := by
  simp [closedUnitCell_def, PaperLib.Analysis.PDE.mem_euclideanBox_iff]

/-- The half-open unit cell is contained in the closed unit cell. -/
theorem halfOpenUnitCell_subset_closedUnitCell (L : Fin d → ℝ) :
    halfOpenUnitCell L ⊆ closedUnitCell L :=
  fun _ hy i ↦ ⟨(hy i).1, (hy i).2.le⟩

/-- The interior of the closed unit cell coincides with `unitCell L`. -/
theorem interior_closedUnitCell (L : Fin d → ℝ) :
    interior (closedUnitCell L) = unitCell L := by
  rw [closedUnitCell_def, PaperLib.Analysis.PDE.interior_euclideanBox]; rfl

/-- `unitCell L` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_unitCell (L : Fin d → ℝ) : IsOpen (unitCell L) := by
  rw [← interior_closedUnitCell L]; exact isOpen_interior

/-- `unitCell L` is measurable. -/
theorem measurableSet_unitCell (L : Fin d → ℝ) : MeasurableSet (unitCell L) :=
  (isOpen_unitCell L).measurableSet

/-- `halfOpenUnitCell L` is measurable. -/
theorem measurableSet_halfOpenUnitCell (L : Fin d → ℝ) : MeasurableSet (halfOpenUnitCell L) := by
  let eL : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have hpre : halfOpenUnitCell L = eL ⁻¹' (Set.univ.pi fun i ↦ Set.Ico 0 (L i)) := by
    ext y; simp [eL]
  rw [hpre]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico).preimage eL.continuous.measurable

/-- `closedUnitCell L` is closed. -/
theorem isClosed_closedUnitCell (L : Fin d → ℝ) : IsClosed (closedUnitCell L) :=
  PaperLib.Analysis.PDE.isClosed_euclideanBox _ _

/-- `closedUnitCell L` is compact. -/
theorem isCompact_closedUnitCell (L : Fin d → ℝ) : IsCompact (closedUnitCell L) :=
  PaperLib.Analysis.PDE.isCompact_euclideanBox _ _

/-- Bridge connecting `unitCell L` to `PeriodicBox.boxDomain 0 L`. -/
theorem unitCell_eq_preimage_boxDomain (L : Fin d → ℝ) :
    unitCell L = (EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' PeriodicBox.boxDomain 0 L := by
  ext y; simp [EuclideanSpace.equiv]

/-- Lebesgue measure of `unitCell L` when all side lengths are strictly positive. -/
theorem volume_unitCell {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    volume (unitCell L) = ENNReal.ofReal (PeriodicBox.boxVol L) := by
  rw [unitCell_eq_preimage_boxDomain]
  have heq : volume ((EuclideanSpace.equiv (Fin d) ℝ) ⁻¹' PeriodicBox.boxDomain 0 L) =
      volume (PeriodicBox.boxDomain 0 L) :=
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (PeriodicBox.measurableSet_boxDomain 0 L).nullMeasurableSet
  have hL0 : ∀ j : Fin d, (0 : Fin d → ℝ) j < L j := fun j ↦ hL j
  rw [heq, PeriodicBox.volume_boxDomain hL0, PeriodicBox.boxVol_eq_prod hL]
  simp

/-- Real-valued Lebesgue volume of `unitCell L` equals `PeriodicBox.boxVol L` when
`∀ i, 0 < L i`. -/
theorem volume_real_unitCell {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    volume.real (unitCell L) = PeriodicBox.boxVol L := by
  rw [measureReal_def, volume_unitCell hL, ENNReal.toReal_ofReal (PeriodicBox.boxVol_pos L).le]

/-- Lattice period vector `(ζ 0 * L 0, ..., ζ (d - 1) * L (d - 1))` in `EuclideanSpace ℝ (Fin d)`.
-/
def latticeShift (L : Fin d → ℝ) (ζ : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (ζ i : ℝ) * L i

theorem latticeShift_def (L : Fin d → ℝ) (ζ : Fin d → ℤ) :
    latticeShift L ζ = WithLp.toLp 2 fun i ↦ (ζ i : ℝ) * L i := rfl

@[simp, grind =]
theorem latticeShift_apply (L : Fin d → ℝ) (ζ : Fin d → ℤ) (i : Fin d) :
    latticeShift L ζ i = (ζ i : ℝ) * L i := rfl

@[simp]
theorem latticeShift_zero (L : Fin d → ℝ) : latticeShift L 0 = 0 := by
  ext i; simp

/-- `latticeShift L` is additive in the integer lattice index `ζ`. -/
theorem latticeShift_add (L : Fin d → ℝ) (ζ η : Fin d → ℤ) :
    latticeShift L (ζ + η) = latticeShift L ζ + latticeShift L η := by
  ext i; simp [add_mul]

/-- Affine cell parameterization `y ↦ ε • (latticeShift L ζ + y)`. -/
def scaledCellMap (ε : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ε • (latticeShift L ζ + y)

theorem scaledCellMap_def (ε : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    scaledCellMap ε L ζ y = ε • (latticeShift L ζ + y) := rfl

@[simp, grind =]
theorem scaledCellMap_apply (ε : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    scaledCellMap ε L ζ y i = ε * ((ζ i : ℝ) * L i + y i) := rfl

/-- Closed scaled cell `Y_ζ^ε = ε (closedUnitCell L + latticeShift L ζ)`. -/
def scaledClosedCell (ε : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  PaperLib.Analysis.PDE.euclideanBox (ε • latticeShift L ζ) (ε • (latticeShift L ζ +
    WithLp.toLp 2 L))

theorem scaledClosedCell_def (ε : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℤ) :
    scaledClosedCell ε L ζ =
      PaperLib.Analysis.PDE.euclideanBox (ε • latticeShift L ζ)
        (ε • (latticeShift L ζ + WithLp.toLp 2 L)) := rfl

@[simp, grind =]
theorem mem_scaledClosedCell_iff {ε : ℝ} {L : Fin d → ℝ} {ζ : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ scaledClosedCell ε L ζ ↔
      ∀ i, ε * ((ζ i : ℝ) * L i) ≤ x i ∧ x i ≤ ε * ((ζ i : ℝ) * L i + L i) := by
  simp [scaledClosedCell_def, PaperLib.Analysis.PDE.mem_euclideanBox_iff, mul_add]

/-- `scaledClosedCell ε L ζ` is closed. -/
theorem isClosed_scaledClosedCell (ε : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℤ) :
    IsClosed (scaledClosedCell ε L ζ) :=
  PaperLib.Analysis.PDE.isClosed_euclideanBox _ _

/-- `scaledClosedCell ε L ζ` is compact. -/
theorem isCompact_scaledClosedCell (ε : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℤ) :
    IsCompact (scaledClosedCell ε L ζ) :=
  PaperLib.Analysis.PDE.isCompact_euclideanBox _ _

/-- Open scaled cell `interior (scaledClosedCell ε L ζ)`. -/
def scaledOpenCell (ε : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  interior (scaledClosedCell ε L ζ)

theorem scaledOpenCell_def (ε : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℤ) :
    scaledOpenCell ε L ζ = interior (scaledClosedCell ε L ζ) := rfl

@[simp, grind =]
theorem mem_scaledOpenCell_iff {ε : ℝ} {L : Fin d → ℝ} {ζ : Fin d → ℤ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ scaledOpenCell ε L ζ ↔
      ∀ i, ε * ((ζ i : ℝ) * L i) < x i ∧ x i < ε * ((ζ i : ℝ) * L i + L i) := by
  rw [scaledOpenCell_def, scaledClosedCell_def, PaperLib.Analysis.PDE.interior_euclideanBox]
  simp [mul_add]

/-- `scaledOpenCell ε L ζ` is open. -/
theorem isOpen_scaledOpenCell (ε : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℤ) :
    IsOpen (scaledOpenCell ε L ζ) := isOpen_interior

/-- `scaledOpenCell ε L ζ` is measurable. -/
theorem measurableSet_scaledOpenCell (ε : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℤ) :
    MeasurableSet (scaledOpenCell ε L ζ) := (isOpen_scaledOpenCell ε L ζ).measurableSet

/-- Image characterization of `scaledClosedCell` under `scaledCellMap` for `0 < ε`. -/
theorem scaledClosedCell_eq_image {ε : ℝ} (hε : 0 < ε) (L : Fin d → ℝ) (ζ : Fin d → ℤ) :
    scaledClosedCell ε L ζ = scaledCellMap ε L ζ '' closedUnitCell L := by
  ext x
  rw [mem_scaledClosedCell_iff]
  refine ⟨fun hx ↦ ⟨ε⁻¹ • x - latticeShift L ζ, ?_, ?_⟩, ?_⟩
  · rw [mem_closedUnitCell_iff]
    intro i
    have hxi := hx i
    have h1 : (ζ i : ℝ) * L i ≤ ε⁻¹ * x i := by
      calc (ζ i : ℝ) * L i = ε⁻¹ * (ε * ((ζ i : ℝ) * L i)) := by field_simp [hε.ne']
        _ ≤ ε⁻¹ * x i := mul_le_mul_of_nonneg_left hxi.1 (inv_nonneg.2 hε.le)
    have h2 : ε⁻¹ * x i ≤ (ζ i : ℝ) * L i + L i := by
      calc ε⁻¹ * x i ≤ ε⁻¹ * (ε * ((ζ i : ℝ) * L i + L i)) :=
          mul_le_mul_of_nonneg_left hxi.2 (inv_nonneg.2 hε.le)
        _ = (ζ i : ℝ) * L i + L i := by field_simp [hε.ne']
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, latticeShift_apply]
    constructor <;> linarith
  · ext i
    simp only [scaledCellMap_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      latticeShift_apply]
    field_simp [hε.ne']
    ring
  · rintro ⟨y, hy, rfl⟩ i
    rw [mem_closedUnitCell_iff] at hy
    rw [scaledCellMap_apply]
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [(hy i).1]) hε.le,
      mul_le_mul_of_nonneg_left (by linarith [(hy i).2]) hε.le⟩

/-- Image characterization of `scaledOpenCell` under `scaledCellMap` for `0 < ε`. -/
theorem scaledOpenCell_eq_image {ε : ℝ} (hε : 0 < ε) (L : Fin d → ℝ) (ζ : Fin d → ℤ) :
    scaledOpenCell ε L ζ = scaledCellMap ε L ζ '' unitCell L := by
  ext x
  rw [mem_scaledOpenCell_iff]
  refine ⟨fun hx ↦ ⟨ε⁻¹ • x - latticeShift L ζ, ?_, ?_⟩, ?_⟩
  · rw [mem_unitCell_iff]
    intro i
    have hxi := hx i
    have h1 : (ζ i : ℝ) * L i < ε⁻¹ * x i := by
      calc (ζ i : ℝ) * L i = ε⁻¹ * (ε * ((ζ i : ℝ) * L i)) := by field_simp [hε.ne']
        _ < ε⁻¹ * x i := mul_lt_mul_of_pos_left hxi.1 (inv_pos.2 hε)
    have h2 : ε⁻¹ * x i < (ζ i : ℝ) * L i + L i := by
      calc ε⁻¹ * x i < ε⁻¹ * (ε * ((ζ i : ℝ) * L i + L i)) :=
          mul_lt_mul_of_pos_left hxi.2 (inv_pos.2 hε)
        _ = (ζ i : ℝ) * L i + L i := by field_simp [hε.ne']
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, latticeShift_apply]
    constructor <;> linarith
  · ext i
    simp only [scaledCellMap_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      latticeShift_apply]
    field_simp [hε.ne']
    ring
  · rintro ⟨y, hy, rfl⟩ i
    rw [mem_unitCell_iff] at hy
    rw [scaledCellMap_apply]
    exact ⟨mul_lt_mul_of_pos_left (by linarith [(hy i).1]) hε,
      mul_lt_mul_of_pos_left (by linarith [(hy i).2]) hε⟩

/-- Open scaled cells corresponding to distinct lattice indices are pairwise disjoint whenever
`0 < ε` and `∀ i, 0 < L i`. -/
theorem pairwise_disjoint_scaledOpenCell {ε : ℝ} (hε : 0 < ε) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) :
    Set.Pairwise (Set.univ : Set (Fin d → ℤ))
      (fun ζ₁ ζ₂ ↦ Disjoint (scaledOpenCell ε L ζ₁) (scaledOpenCell ε L ζ₂)) := by
  intro ζ₁ _ ζ₂ _ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne; ext i
  have h1 := mem_scaledOpenCell_iff.1 hx₁ i
  have h2 := mem_scaledOpenCell_iff.1 hx₂ i
  have h1' : (ζ₁ i : ℝ) * L i < ε⁻¹ * x i ∧ ε⁻¹ * x i < ((ζ₁ i : ℝ) + 1) * L i := by
    have ha := mul_lt_mul_of_pos_left h1.1 (inv_pos.2 hε)
    have hb := mul_lt_mul_of_pos_left h1.2 (inv_pos.2 hε)
    rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at ha hb
    exact ⟨ha, by linarith⟩
  have h2' : (ζ₂ i : ℝ) * L i < ε⁻¹ * x i ∧ ε⁻¹ * x i < ((ζ₂ i : ℝ) + 1) * L i := by
    have ha := mul_lt_mul_of_pos_left h2.1 (inv_pos.2 hε)
    have hb := mul_lt_mul_of_pos_left h2.2 (inv_pos.2 hε)
    rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at ha hb
    exact ⟨ha, by linarith⟩
  have hLi := hL i
  have hlt1 : (ζ₁ i : ℝ) < (ζ₂ i : ℝ) + 1 := by
    nlinarith [h1'.1, h2'.2]
  have hlt2 : (ζ₂ i : ℝ) < (ζ₁ i : ℝ) + 1 := by
    nlinarith [h2'.1, h1'.2]
  have hlt1z : ζ₁ i < ζ₂ i + 1 := by exact_mod_cast hlt1
  have hlt2z : ζ₂ i < ζ₁ i + 1 := by exact_mod_cast hlt2
  omega

/-- Index set `Ξ^ε = {ζ ∈ ℤᵈ | scaledClosedCell ε L ζ ⊆ Ω}` of complete cells inside `Ω`. -/
def unfoldingIndexSet (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ) :
    Set (Fin d → ℤ) :=
  {ζ | scaledClosedCell ε L ζ ⊆ Ω}

theorem unfoldingIndexSet_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ) :
    unfoldingIndexSet Ω ε L = {ζ | scaledClosedCell ε L ζ ⊆ Ω} := rfl

@[simp, grind =]
theorem mem_unfoldingIndexSet_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ} {L : Fin d → ℝ}
    {ζ : Fin d → ℤ} :
    ζ ∈ unfoldingIndexSet Ω ε L ↔ scaledClosedCell ε L ζ ⊆ Ω := Iff.rfl

/-- Union of all complete scaled closed cells contained in `Ω`. -/
def unfoldingUnion (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ ζ ∈ unfoldingIndexSet Ω ε L, scaledClosedCell ε L ζ

theorem unfoldingUnion_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ) :
    unfoldingUnion Ω ε L = ⋃ ζ ∈ unfoldingIndexSet Ω ε L, scaledClosedCell ε L ζ := rfl

@[simp, grind =]
theorem mem_unfoldingUnion_iff {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ} {L : Fin d → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unfoldingUnion Ω ε L ↔ ∃ ζ ∈ unfoldingIndexSet Ω ε L, x ∈ scaledClosedCell ε L ζ := by
  simp [unfoldingUnion_def]

/-- `unfoldingUnion Ω ε L` is always a subset of `Ω`. -/
theorem unfoldingUnion_subset (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ) :
    unfoldingUnion Ω ε L ⊆ Ω := by
  intro x hx
  rcases mem_unfoldingUnion_iff.1 hx with ⟨ζ, hζ, hxζ⟩
  exact (mem_unfoldingIndexSet_iff.1 hζ) hxζ

/-- The unfolded domain `Ω̂^ε = interior (⋃_{ζ ∈ Ξ^ε} Y_ζ^ε)` containing whole `εY` cells. -/
def unfoldingDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  interior (unfoldingUnion Ω ε L)

theorem unfoldingDomain_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ) :
    unfoldingDomain Ω ε L = interior (unfoldingUnion Ω ε L) := rfl

/-- `unfoldingDomain Ω ε L` is open. -/
theorem isOpen_unfoldingDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ) :
    IsOpen (unfoldingDomain Ω ε L) := isOpen_interior

/-- `unfoldingDomain Ω ε L` is measurable. -/
theorem measurableSet_unfoldingDomain (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ) :
    MeasurableSet (unfoldingDomain Ω ε L) := (isOpen_unfoldingDomain Ω ε L).measurableSet

/-- `unfoldingDomain Ω ε L` is contained in `unfoldingUnion Ω ε L`. -/
theorem unfoldingDomain_subset_unfoldingUnion (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (L : Fin d → ℝ) : unfoldingDomain Ω ε L ⊆ unfoldingUnion Ω ε L :=
  interior_subset

/-- `unfoldingDomain Ω ε L` is contained in `Ω`. -/
theorem unfoldingDomain_subset (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ) :
    unfoldingDomain Ω ε L ⊆ Ω :=
  (unfoldingDomain_subset_unfoldingUnion Ω ε L).trans (unfoldingUnion_subset Ω ε L)

/-- Every open cell indexed by `ζ ∈ unfoldingIndexSet Ω ε L` is contained in `unfoldingDomain`. -/
theorem scaledOpenCell_subset_unfoldingDomain {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {L : Fin d → ℝ} {ζ : Fin d → ℤ} (hζ : ζ ∈ unfoldingIndexSet Ω ε L) :
    scaledOpenCell ε L ζ ⊆ unfoldingDomain Ω ε L :=
  interior_mono (subset_biUnion_of_mem hζ)

/-- Finiteness of `unfoldingIndexSet Ω ε L` when `Ω` is bounded, `0 < ε`, and `∀ i, 0 < L i`. -/
theorem finite_unfoldingIndexSet_of_isBounded {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) {ε : ℝ} (hε : 0 < ε) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    (unfoldingIndexSet Ω ε L).Finite := by
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hsub : unfoldingIndexSet Ω ε L ⊆
      Set.univ.pi fun i : Fin d ↦ Set.Icc ⌈-R / (ε * L i)⌉ ⌊R / (ε * L i)⌋ := by
    intro ζ hζ i _
    have hpt : ε • latticeShift L ζ ∈ scaledClosedCell ε L ζ := by
      rw [mem_scaledClosedCell_iff]
      intro j
      exact ⟨le_rfl, mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hL j).le) hε.le⟩
    have hnorm : ‖ε • latticeShift L ζ‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hR (hζ hpt)
    have hcoord : |ε * ((ζ i : ℝ) * L i)| ≤ R := by
      have hcomp := PiLp.norm_apply_le (ε • latticeShift L ζ) i
      simpa only [Real.norm_eq_abs, PiLp.smul_apply, smul_eq_mul, latticeShift_apply] using
        hcomp.trans hnorm
    have heL : 0 < ε * L i := mul_pos hε (hL i)
    rw [abs_le] at hcoord
    constructor
    · rw [Int.ceil_le, div_le_iff₀ heL]
      nlinarith [hcoord.1]
    · rw [Int.le_floor, le_div_iff₀ heL]
      nlinarith [hcoord.2]
  have hsub' : unfoldingIndexSet Ω ε L ⊆
      {f : Fin d → ℤ | ∀ i : Fin d, f i ∈ Set.Icc ⌈-R / (ε * L i)⌉ ⌊R / (ε * L i)⌋} :=
    fun ζ hζ i ↦ hsub hζ i trivial
  exact ((Set.Finite.pi' fun i ↦ Set.finite_Icc ⌈-R / (ε * L i)⌉ ⌊R / (ε * L i)⌋)).subset hsub'

end CellGeometry

/-! ### 2. Lattice Floor–Remainder Decomposition and Unfolding Operator -/

section LatticeDecomposition

variable {d : ℕ}

/-- Lattice integer floor index `[z]_L ∈ ℤᵈ` defined componentwise by `⌊z i / safeLen (L i)⌋`. -/
def cellFloorIdx (L : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun i ↦ ⌊z i / PeriodicBox.safeLen (L i)⌋

theorem cellFloorIdx_def (L : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    cellFloorIdx L z = fun i ↦ ⌊z i / PeriodicBox.safeLen (L i)⌋ := rfl

@[simp, grind =]
theorem cellFloorIdx_apply (L : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cellFloorIdx L z i = ⌊z i / PeriodicBox.safeLen (L i)⌋ := rfl

/-- Lattice floor vector `[z]_L = latticeShift L (cellFloorIdx L z)`. -/
def cellFloor (L : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  latticeShift L (cellFloorIdx L z)

theorem cellFloor_def (L : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    cellFloor L z = latticeShift L (cellFloorIdx L z) := rfl

@[simp, grind =]
theorem cellFloor_apply (L : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cellFloor L z i = (⌊z i / PeriodicBox.safeLen (L i)⌋ : ℝ) * L i := rfl

/-- Periodic remainder `{z}_L = z - cellFloor L z`. -/
def cellRemainder (L : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  z - cellFloor L z

theorem cellRemainder_def (L : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    cellRemainder L z = z - cellFloor L z := rfl

@[simp, grind =]
theorem cellRemainder_apply (L : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    cellRemainder L z i = z i - cellFloor L z i := rfl

/-- Additive floor–remainder decomposition `cellFloor L z + cellRemainder L z = z`. -/
theorem cellFloor_add_cellRemainder (L : Fin d → ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    cellFloor L z + cellRemainder L z = z :=
  add_sub_cancel _ _

/-- When `∀ i, 0 < L i`, the remainder `cellRemainder L z` lies in `halfOpenUnitCell L`. -/
theorem cellRemainder_mem_halfOpenUnitCell {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (z : EuclideanSpace ℝ (Fin d)) : cellRemainder L z ∈ halfOpenUnitCell L := by
  rw [mem_halfOpenUnitCell_iff]
  intro i
  have hLi : 0 < L i := hL i
  have hs : PeriodicBox.safeLen (L i) = L i := PeriodicBox.safeLen_of_pos hLi
  rw [cellRemainder_apply, cellFloor_apply, hs]
  have h1 : (⌊z i / L i⌋ : ℝ) ≤ z i / L i := Int.floor_le (z i / L i)
  have h2 : z i / L i < (⌊z i / L i⌋ : ℝ) + 1 := Int.lt_floor_add_one (z i / L i)
  have h1' : (⌊z i / L i⌋ : ℝ) * L i ≤ z i := (le_div_iff₀ hLi).1 h1
  have h2' : z i < ((⌊z i / L i⌋ : ℝ) + 1) * L i := (div_lt_iff₀ hLi).1 h2
  constructor <;> linarith

/-- Uniqueness of the lattice decomposition `z = latticeShift L ζ + y` with
`y ∈ halfOpenUnitCell L`. -/
theorem eq_cellFloorIdx_of_add_mem_halfOpenUnitCell {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {ζ : Fin d → ℤ} {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ halfOpenUnitCell L) :
    cellFloorIdx L (latticeShift L ζ + y) = ζ := by
  ext i
  have hLi : 0 < L i := hL i
  rw [cellFloorIdx_apply, PeriodicBox.safeLen_of_pos hLi, PiLp.add_apply, latticeShift_apply]
  have hdiv : ((ζ i : ℝ) * L i + y i) / L i = (ζ i : ℝ) + y i / L i := by
    field_simp [hLi.ne']
  rw [hdiv]
  refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
  · have hy0 : 0 ≤ y i / L i := div_nonneg (hy i).1 hLi.le
    linarith
  · have hy1 : y i / L i < 1 := (div_lt_one hLi).2 (hy i).2
    linarith

/-- On an open scaled cell `scaledOpenCell ε L ζ`, the rescaled lattice floor index
`cellFloorIdx L (ε⁻¹ • x)` is constantly equal to `ζ`. -/
theorem cellFloorIdx_smul_inv_scaledOpenCell {ε : ℝ} (hε : 0 < ε) {L : Fin d → ℝ}
    (hL : ∀ i, 0 < L i) {ζ : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ scaledOpenCell ε L ζ) :
    cellFloorIdx L (ε⁻¹ • x) = ζ := by
  rw [scaledOpenCell_eq_image hε L ζ] at hx
  rcases hx with ⟨y, hy, rfl⟩
  have heq : ε⁻¹ • scaledCellMap ε L ζ y = latticeShift L ζ + y := by
    ext i
    simp only [PiLp.smul_apply, smul_eq_mul, scaledCellMap_apply, PiLp.add_apply,
      latticeShift_apply]
    field_simp [hε.ne']
  rw [heq]
  exact eq_cellFloorIdx_of_add_mem_halfOpenUnitCell hL (unitCell_subset_halfOpenUnitCell L hy)

end LatticeDecomposition

section UnfoldingOperator

variable {d : ℕ} {α : Type*}

/-- The two-scale evaluation point `ε • cellFloor L (ε⁻¹ • x) + ε • y`. -/
def unfoldPoint (ε : ℝ) (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ε • cellFloor L (ε⁻¹ • x) + ε • y

theorem unfoldPoint_def (ε : ℝ) (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    unfoldPoint ε L x y = ε • cellFloor L (ε⁻¹ • x) + ε • y := rfl

@[simp, grind =]
theorem unfoldPoint_apply (ε : ℝ) (L : Fin d → ℝ) (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    unfoldPoint ε L x y i = ε * cellFloor L (ε⁻¹ • x) i + ε * y i := rfl

/-- On `scaledOpenCell ε L ζ`, `unfoldPoint ε L x y` reduces to `scaledCellMap ε L ζ y`. -/
theorem unfoldPoint_eq_scaledCellMap {ε : ℝ} (hε : 0 < ε) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {ζ : Fin d → ℤ} {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ scaledOpenCell ε L ζ) :
    unfoldPoint ε L x y = scaledCellMap ε L ζ y := by
  rw [unfoldPoint_def, cellFloor_def, cellFloorIdx_smul_inv_scaledOpenCell hε hL hx,
    scaledCellMap_def, smul_add]

/-- The **periodic unfolding operator** `periodicUnfold Ω ε L v` (`𝒯_ε(v)`): maps `v : ℝᵈ → α` to
`(x, y) ↦ v (ε [x / ε]_L + ε y)` for `x ∈ unfoldingDomain Ω ε L` and `y ∈ unitCell L`, and `0`
otherwise. -/
def periodicUnfold [Zero α] (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → α) (x y : EuclideanSpace ℝ (Fin d)) : α :=
  (unfoldingDomain Ω ε L ×ˢ unitCell L).indicator
    (fun p ↦ v (unfoldPoint ε L p.1 p.2)) (x, y)

theorem periodicUnfold_def [Zero α] (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → α) (x y : EuclideanSpace ℝ (Fin d)) :
    periodicUnfold Ω ε L v x y =
      (unfoldingDomain Ω ε L ×ˢ unitCell L).indicator
        (fun p ↦ v (unfoldPoint ε L p.1 p.2)) (x, y) := rfl

@[simp, grind =]
theorem periodicUnfold_apply_of_mem [Zero α] {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {L : Fin d → ℝ} (v : EuclideanSpace ℝ (Fin d) → α) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unfoldingDomain Ω ε L) (hy : y ∈ unitCell L) :
    periodicUnfold Ω ε L v x y = v (unfoldPoint ε L x y) :=
  Set.indicator_of_mem (Set.mk_mem_prod hx hy) _

/-- Outside `unfoldingDomain Ω ε L ×ˢ unitCell L`, `periodicUnfold` evaluates to `0`. -/
theorem periodicUnfold_of_not_mem [Zero α] {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {L : Fin d → ℝ} (v : EuclideanSpace ℝ (Fin d) → α) {x y : EuclideanSpace ℝ (Fin d)}
    (h : ¬ (x ∈ unfoldingDomain Ω ε L ∧ y ∈ unitCell L)) :
    periodicUnfold Ω ε L v x y = 0 :=
  Set.indicator_of_notMem h _

@[simp]
theorem periodicUnfold_zero [Zero α] (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    periodicUnfold Ω ε L (0 : EuclideanSpace ℝ (Fin d) → α) x y = 0 := by
  rw [periodicUnfold_def]
  exact congrFun (Set.indicator_zero' _) (x, y)

/-- Additivity of `periodicUnfold`. -/
theorem periodicUnfold_add [AddZeroClass α] (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (L : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d) → α) (x y : EuclideanSpace ℝ (Fin d)) :
    periodicUnfold Ω ε L (fun z ↦ u z + v z) x y =
      periodicUnfold Ω ε L u x y + periodicUnfold Ω ε L v x y := by
  rw [periodicUnfold_def, periodicUnfold_def, periodicUnfold_def]
  exact congrFun (Set.indicator_add _ _ _) (x, y)

/-- Negation law for `periodicUnfold`. -/
theorem periodicUnfold_neg [AddGroup α] (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (L : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin d) → α) (x y : EuclideanSpace ℝ (Fin d)) :
    periodicUnfold Ω ε L (fun z ↦ -v z) x y = -periodicUnfold Ω ε L v x y := by
  rw [periodicUnfold_def, periodicUnfold_def]
  exact congrFun (Set.indicator_neg _ _) (x, y)

/-- Subtraction law for `periodicUnfold`. -/
theorem periodicUnfold_sub [AddGroup α] (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (L : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d) → α) (x y : EuclideanSpace ℝ (Fin d)) :
    periodicUnfold Ω ε L (fun z ↦ u z - v z) x y =
      periodicUnfold Ω ε L u x y - periodicUnfold Ω ε L v x y := by
  rw [periodicUnfold_def, periodicUnfold_def, periodicUnfold_def]
  exact congrFun (Set.indicator_sub _ _ _) (x, y)

/-- Scalar multiplication equivariance of `periodicUnfold`. -/
theorem periodicUnfold_smul {R : Type*} [Zero α] [SMulZeroClass R α]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) (L : Fin d → ℝ) (c : R)
    (v : EuclideanSpace ℝ (Fin d) → α) (x y : EuclideanSpace ℝ (Fin d)) :
    periodicUnfold Ω ε L (fun z ↦ c • v z) x y = c • periodicUnfold Ω ε L v x y := by
  classical
  by_cases hp : (x, y) ∈ unfoldingDomain Ω ε L ×ˢ unitCell L
  · simp [periodicUnfold_def, hp]
  · simp [periodicUnfold_def, hp]

/-- Multiplicativity of `periodicUnfold`. -/
theorem periodicUnfold_mul [MulZeroClass α] (Ω : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ)
    (L : Fin d → ℝ) (u v : EuclideanSpace ℝ (Fin d) → α) (x y : EuclideanSpace ℝ (Fin d)) :
    periodicUnfold Ω ε L (fun z ↦ u z * v z) x y =
      periodicUnfold Ω ε L u x y * periodicUnfold Ω ε L v x y := by
  classical
  by_cases hp : (x, y) ∈ unfoldingDomain Ω ε L ×ˢ unitCell L
  · simp [periodicUnfold_def, hp]
  · simp [periodicUnfold_def, hp]

/-- Constant evaluation of `periodicUnfold` inside `unfoldingDomain Ω ε L ×ˢ unitCell L`. -/
theorem periodicUnfold_const_of_mem [Zero α] {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {L : Fin d → ℝ} (c : α) {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unfoldingDomain Ω ε L)
    (hy : y ∈ unitCell L) :
    periodicUnfold Ω ε L (fun _ ↦ c) x y = c := by
  simp [hx, hy]

/-- Evaluation of `periodicUnfold Ω ε L v x y` for `x ∈ scaledOpenCell ε L ζ` with
`ζ ∈ unfoldingIndexSet Ω ε L` and `y ∈ unitCell L`. -/
theorem periodicUnfold_eqOn_scaledOpenCell [Zero α] {Ω : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hε : 0 < ε) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (v : EuclideanSpace ℝ (Fin d) → α)
    {ζ : Fin d → ℤ} (hζ : ζ ∈ unfoldingIndexSet Ω ε L) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ scaledOpenCell ε L ζ) (hy : y ∈ unitCell L) :
    periodicUnfold Ω ε L v x y = v (scaledCellMap ε L ζ y) := by
  rw [periodicUnfold_apply_of_mem v (scaledOpenCell_subset_unfoldingDomain hζ hx) hy,
    unfoldPoint_eq_scaledCellMap hε hL hx]

end UnfoldingOperator

/-! ### 3. Measure-Preserving Integration Formula -/

section UnfoldingIntegral

variable {d : ℕ}

private lemma volume_euclideanSpace_coord_eq_zero (i : Fin d) (c : ℝ) :
    volume ({x : EuclideanSpace ℝ (Fin d) | x i = c}) = 0 := by
  have hpre : {x : EuclideanSpace ℝ (Fin d) | x i = c} =
      WithLp.ofLp ⁻¹' {y : Fin d → ℝ | y i = c} := rfl
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    ((measurableSet_eq_fun (measurable_pi_apply i) measurable_const).nullMeasurableSet)]
  let A : AffineSubspace ℝ (Fin d → ℝ) :=
    ⟨{y : Fin d → ℝ | y i = c}, fun r _ _ _ hp hq hz ↦ by
      simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul] at hp hq hz ⊢
      rw [hp, hq, hz]; ring⟩
  have hne : (A : Set (Fin d → ℝ)).Nonempty := ⟨fun _ ↦ c, rfl⟩
  have hproper : A ≠ ⊤ := by
    intro htop
    have hmem : (fun _ : Fin d ↦ c + 1) ∈ (A : Set (Fin d → ℝ)) := by rw [htop]; trivial
    change c + 1 = c at hmem
    linarith
  exact Measure.addHaar_affineSubspace volume A hproper

private lemma volume_scaledClosedCell_sdiff_scaledOpenCell (ε : ℝ) (L : Fin d → ℝ)
    (ζ : Fin d → ℤ) :
    volume (scaledClosedCell ε L ζ \ scaledOpenCell ε L ζ) = 0 := by
  have hsub : scaledClosedCell ε L ζ \ scaledOpenCell ε L ζ ⊆
      ⋃ i : Fin d,
        ({x : EuclideanSpace ℝ (Fin d) | x i = ε * ((ζ i : ℝ) * L i)} ∪
         {x : EuclideanSpace ℝ (Fin d) | x i = ε * ((ζ i : ℝ) * L i + L i)}) := by
    intro x ⟨hc, ho⟩
    rw [mem_scaledOpenCell_iff, not_forall] at ho
    obtain ⟨i, hi⟩ := ho
    have hci := mem_scaledClosedCell_iff.1 hc i
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    by_cases hlt : ε * ((ζ i : ℝ) * L i) < x i
    · right; exact le_antisymm hci.2 (not_lt.1 fun h ↦ hi ⟨hlt, h⟩)
    · left; exact le_antisymm (not_lt.1 hlt) hci.1
  refine measure_mono_null hsub (measure_iUnion_null fun i ↦ ?_)
  exact measure_union_null (volume_euclideanSpace_coord_eq_zero i _)
    (volume_euclideanSpace_coord_eq_zero i _)

private lemma hasFDerivWithinAt_scaledCellMap (ε : ℝ) (L : Fin d → ℝ) (ζ : Fin d → ℤ)
    (s : Set (EuclideanSpace ℝ (Fin d))) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivWithinAt (scaledCellMap ε L ζ)
      (ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) s y := by
  have hadd : (fun z : EuclideanSpace ℝ (Fin d) ↦ ε • latticeShift L ζ + ε • z) =
      scaledCellMap ε L ζ := by
    ext z i; simp [scaledCellMap_apply, mul_add]
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ε • latticeShift L ζ + ε • z)
      ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) +
        ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) y :=
    (hasFDerivAt_const (𝕜 := ℝ) (ε • latticeShift L ζ) y).add
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul ε)
  rw [hadd, zero_add] at hf
  exact hf.hasFDerivWithinAt

private lemma injOn_scaledCellMap {ε : ℝ} (hε : 0 < ε) (L : Fin d → ℝ) (ζ : Fin d → ℤ)
    (s : Set (EuclideanSpace ℝ (Fin d))) : Set.InjOn (scaledCellMap ε L ζ) s := by
  intro y₁ _ y₂ _ h
  have h1 : ε⁻¹ • scaledCellMap ε L ζ y₁ = ε⁻¹ • scaledCellMap ε L ζ y₂ := congrArg (ε⁻¹ • ·) h
  simp only [scaledCellMap_def, smul_smul, inv_mul_cancel₀ hε.ne', one_smul] at h1
  exact add_left_cancel h1

private lemma abs_det_smul_id_euclideanSpace {ε : ℝ} (hε : 0 < ε) :
    |((ε • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))).det| = ε ^ d := by
  change |(ε • LinearMap.id :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).det| = ε ^ d
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos hε d)]

private lemma unfoldingDomain_ae_eq_iUnion {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) {ε : ℝ} (hε : 0 < ε) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    (⋃ ζ ∈ (finite_unfoldingIndexSet_of_isBounded hΩ hε hL).toFinset, scaledOpenCell ε L ζ)
      =ᵐ[volume] unfoldingDomain Ω ε L := by
  let S := (finite_unfoldingIndexSet_of_isBounded hΩ hε hL).toFinset
  have hsub : (⋃ ζ ∈ S, scaledOpenCell ε L ζ) ⊆ unfoldingDomain Ω ε L := by
    intro x hx
    rcases Set.mem_iUnion₂.1 hx with ⟨ζ, hζ, hxζ⟩
    exact scaledOpenCell_subset_unfoldingDomain ((Set.Finite.mem_toFinset _).1 hζ) hxζ
  have hsdiff : unfoldingDomain Ω ε L \ (⋃ ζ ∈ S, scaledOpenCell ε L ζ) ⊆
      ⋃ ζ ∈ S, (scaledClosedCell ε L ζ \ scaledOpenCell ε L ζ) := by
    intro x ⟨hxdom, hxn⟩
    rcases mem_unfoldingUnion_iff.1 (unfoldingDomain_subset_unfoldingUnion Ω ε L hxdom) with
      ⟨ζ, hζ, hxζ⟩
    have hζS : ζ ∈ S := (Set.Finite.mem_toFinset _).2 hζ
    refine Set.mem_iUnion₂.2 ⟨ζ, hζS, hxζ, fun hxo ↦ hxn ?_⟩
    exact Set.mem_iUnion₂.2 ⟨ζ, hζS, hxo⟩
  have hnull : volume (unfoldingDomain Ω ε L \ (⋃ ζ ∈ S, scaledOpenCell ε L ζ)) = 0 := by
    refine measure_mono_null hsdiff ?_
    exact (measure_biUnion_null_iff S.countable_toSet).2 fun ζ _ ↦
      volume_scaledClosedCell_sdiff_scaledOpenCell ε L ζ
  rw [ae_eq_set]
  exact ⟨by rw [Set.sdiff_eq_empty.2 hsub, measure_empty], hnull⟩

private lemma prod_iUnion_ae_eq_unfoldingDomain_prod {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) {ε : ℝ} (hε : 0 < ε) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) :
    (⋃ ζ ∈ (finite_unfoldingIndexSet_of_isBounded hΩ hε hL).toFinset,
        scaledOpenCell ε L ζ ×ˢ unitCell L)
      =ᵐ[volume] unfoldingDomain Ω ε L ×ˢ unitCell L := by
  let S := (finite_unfoldingIndexSet_of_isBounded hΩ hε hL).toFinset
  have hunion : (⋃ ζ ∈ S, scaledOpenCell ε L ζ ×ˢ unitCell L) =
      (⋃ ζ ∈ S, scaledOpenCell ε L ζ) ×ˢ unitCell L := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_prod, exists_prop]
    exact ⟨fun ⟨ζ, hζ, hx, hy⟩ ↦ ⟨⟨ζ, hζ, hx⟩, hy⟩,
      fun ⟨⟨ζ, hζ, hx⟩, hy⟩ ↦ ⟨ζ, hζ, hx, hy⟩⟩
  rw [hunion]
  have hsub : (⋃ ζ ∈ S, scaledOpenCell ε L ζ) ×ˢ unitCell L ⊆
      unfoldingDomain Ω ε L ×ˢ unitCell L := by
    intro ⟨x, y⟩ ⟨hx, hy⟩
    rcases Set.mem_iUnion₂.1 hx with ⟨ζ, hζ, hxζ⟩
    exact ⟨scaledOpenCell_subset_unfoldingDomain ((Set.Finite.mem_toFinset _).1 hζ) hxζ, hy⟩
  have hsdiff_sub : (unfoldingDomain Ω ε L ×ˢ unitCell L) \
      ((⋃ ζ ∈ S, scaledOpenCell ε L ζ) ×ˢ unitCell L) ⊆
      (unfoldingDomain Ω ε L \ (⋃ ζ ∈ S, scaledOpenCell ε L ζ)) ×ˢ unitCell L := by
    intro ⟨x, y⟩ ⟨⟨hx1, hy1⟩, hn⟩
    exact ⟨⟨hx1, fun hx2 ↦ hn ⟨hx2, hy1⟩⟩, hy1⟩
  have hnull_dom : volume (unfoldingDomain Ω ε L \ (⋃ ζ ∈ S, scaledOpenCell ε L ζ)) = 0 :=
    (ae_eq_set.1 (unfoldingDomain_ae_eq_iUnion hΩ hε hL)).2
  have hnull : volume ((unfoldingDomain Ω ε L ×ˢ unitCell L) \
      ((⋃ ζ ∈ S, scaledOpenCell ε L ζ) ×ˢ unitCell L)) = 0 := by
    refine measure_mono_null hsdiff_sub ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod, hnull_dom, zero_mul]
  rw [ae_eq_set]
  exact ⟨by rw [Set.sdiff_eq_empty.2 hsub, measure_empty], hnull⟩

/-- Lebesgue volume of an open scaled cell `scaledOpenCell ε L ζ` is `ε ^ d * boxVol L` when
`0 < ε` and `∀ i, 0 < L i`. -/
theorem volume_real_scaledOpenCell {ε : ℝ} (hε : 0 < ε) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (ζ : Fin d → ℤ) :
    volume.real (scaledOpenCell ε L ζ) = ε ^ d * PeriodicBox.boxVol L := by
  have hvol : volume (scaledOpenCell ε L ζ) = ENNReal.ofReal (ε ^ d) * volume (unitCell L) := by
    rw [scaledOpenCell_eq_image hε L ζ, ← setLIntegral_one,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_unitCell L)
        (fun y _ ↦ hasFDerivWithinAt_scaledCellMap ε L ζ (unitCell L) y)
        (injOn_scaledCellMap hε L ζ (unitCell L))]
    simp [abs_det_smul_id_euclideanSpace hε, lintegral_const]
  rw [measureReal_def, hvol, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hε.le d), ← measureReal_def, volume_real_unitCell hL]

/-- Change-of-variables formula on a single scaled open cell:
`∫ x in scaledOpenCell ε L ζ, v x = ε ^ d • ∫ y in unitCell L, v (scaledCellMap ε L ζ y)`. -/
theorem integral_scaledOpenCell_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε : ℝ} (hε : 0 < ε) (L : Fin d → ℝ) (ζ : Fin d → ℤ)
    (v : EuclideanSpace ℝ (Fin d) → F) :
    ∫ x in scaledOpenCell ε L ζ, v x = ε ^ d • ∫ y in unitCell L, v (scaledCellMap ε L ζ y) := by
  rw [scaledOpenCell_eq_image hε L ζ,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_unitCell L)
      (fun y _ ↦ hasFDerivWithinAt_scaledCellMap ε L ζ (unitCell L) y)
      (injOn_scaledCellMap hε L ζ (unitCell L))]
  simp_rw [abs_det_smul_id_euclideanSpace hε]
  exact integral_smul (ε ^ d) (fun y ↦ v (scaledCellMap ε L ζ y))

/-- Integrability of `v` on `unfoldingDomain Ω ε L` implies integrability of its periodic unfolding
`periodicUnfold Ω ε L v` on `Ω ×ˢ unitCell L`. -/
theorem integrableOn_periodicUnfold_of_integrableOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {ε : ℝ} (hε : 0 < ε) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : IntegrableOn v (unfoldingDomain Ω ε L)) :
    IntegrableOn (fun p ↦ periodicUnfold Ω ε L v p.1 p.2) (Ω ×ˢ unitCell L) := by
  classical
  let S := (finite_unfoldingIndexSet_of_isBounded hΩ hε hL).toFinset
  have hcell : ∀ ζ ∈ S,
      IntegrableOn (fun p ↦ periodicUnfold Ω ε L v p.1 p.2)
        (scaledOpenCell ε L ζ ×ˢ unitCell L) := by
    intro ζ hζ
    have hζ' : ζ ∈ unfoldingIndexSet Ω ε L := (Set.Finite.mem_toFinset _).1 hζ
    have hvζ : IntegrableOn v (scaledOpenCell ε L ζ) :=
      hv.mono_set (scaledOpenCell_subset_unfoldingDomain hζ')
    rw [scaledOpenCell_eq_image hε L ζ] at hvζ
    have hpull : IntegrableOn (fun y ↦ ε ^ d • v (scaledCellMap ε L ζ y)) (unitCell L) := by
      have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
        (measurableSet_unitCell L)
        (fun y _ ↦ hasFDerivWithinAt_scaledCellMap ε L ζ (unitCell L) y)
        (injOn_scaledCellMap hε L ζ (unitCell L)) v).1 hvζ
      simpa only [abs_det_smul_id_euclideanSpace hε] using hi
    have hy : IntegrableOn (fun y ↦ v (scaledCellMap ε L ζ y)) (unitCell L) := by
      refine (hpull.integrable.smul (ε ^ d)⁻¹).congr (Eventually.of_forall fun y ↦ ?_)
      simp [smul_smul, inv_mul_cancel₀ (pow_pos hε d).ne']
    have hfin : volume (scaledOpenCell ε L ζ) < ⊤ := by
      have : volume (scaledOpenCell ε L ζ) =
          ENNReal.ofReal (ε ^ d) * ENNReal.ofReal (PeriodicBox.boxVol L) := by
        have hvol : volume (scaledOpenCell ε L ζ) =
            ENNReal.ofReal (ε ^ d) * volume (unitCell L) := by
          rw [scaledOpenCell_eq_image hε L ζ, ← setLIntegral_one,
            lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_unitCell L)
              (fun y _ ↦ hasFDerivWithinAt_scaledCellMap ε L ζ (unitCell L) y)
              (injOn_scaledCellMap hε L ζ (unitCell L))]
          simp [abs_det_smul_id_euclideanSpace hε, lintegral_const]
        rw [hvol, volume_unitCell hL]
      rw [this]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
        (scaledOpenCell ε L ζ) := integrableOn_const hfin.ne
    have hprod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 : ℝ) • v (scaledCellMap ε L ζ p.2)) (scaledOpenCell ε L ζ ×ˢ unitCell L) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hconst.integrable.smul_prod hy.integrable
    refine hprod.congr_fun ?_ ((measurableSet_scaledOpenCell ε L ζ).prod (measurableSet_unitCell L))
    intro p hp
    simp only [one_smul]
    exact (periodicUnfold_eqOn_scaledOpenCell hε hL v hζ' hp.1 hp.2).symm
  have hdom : IntegrableOn (fun p ↦ periodicUnfold Ω ε L v p.1 p.2)
      (unfoldingDomain Ω ε L ×ˢ unitCell L) := by
    refine (integrableOn_finset_iUnion.2 hcell).congr_set_ae ?_
    exact (prod_iUnion_ae_eq_unfoldingDomain_prod hΩ hε hL).symm
  rw [IntegrableOn, ← Measure.restrict_toMeasurable_of_sfinite (Ω ×ˢ unitCell L)]
  have hsub : unfoldingDomain Ω ε L ×ˢ unitCell L ⊆ toMeasurable volume (Ω ×ˢ unitCell L) :=
    (Set.prod_mono_left (unfoldingDomain_subset Ω ε L)).trans (subset_toMeasurable _ _)
  exact hdom.of_ae_sdiff_eq_zero (measurableSet_toMeasurable _ _).nullMeasurableSet
    (Eventually.of_forall fun p ⟨_, hpn⟩ ↦ periodicUnfold_of_not_mem v hpn)

/-- Fundamental Bochner integral identity for periodic unfolding on bounded domains:
`(PeriodicBox.boxVol L)⁻¹ • ∫ p in Ω ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 =
∫ x in unfoldingDomain Ω ε L, v x`. -/
theorem integral_periodicUnfold_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {ε : ℝ} (hε : 0 < ε) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : IntegrableOn v (unfoldingDomain Ω ε L)) :
    (PeriodicBox.boxVol L)⁻¹ •
        ∫ p in Ω ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 =
      ∫ x in unfoldingDomain Ω ε L, v x := by
  classical
  let S := (finite_unfoldingIndexSet_of_isBounded hΩ hε hL).toFinset
  have hpw_dom : Set.Pairwise (↑S : Set (Fin d → ℤ))
      (fun ζ₁ ζ₂ ↦ Disjoint (scaledOpenCell ε L ζ₁) (scaledOpenCell ε L ζ₂)) :=
    fun ζ₁ _ ζ₂ _ hne ↦ pairwise_disjoint_scaledOpenCell hε hL trivial trivial hne
  have hpw_prod : Set.Pairwise (↑S : Set (Fin d → ℤ))
      (fun ζ₁ ζ₂ ↦ Disjoint (scaledOpenCell ε L ζ₁ ×ˢ unitCell L)
        (scaledOpenCell ε L ζ₂ ×ˢ unitCell L)) := by
    intro ζ₁ h₁ ζ₂ h₂ hne
    exact Set.disjoint_left.2 fun ⟨x, _⟩ ⟨hx₁, _⟩ ⟨hx₂, _⟩ ↦
      Set.disjoint_left.1 (hpw_dom h₁ h₂ hne) hx₁ hx₂
  have hunfold_dom : ∫ p in Ω ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 =
      ∫ p in unfoldingDomain Ω ε L ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 := by
    have hmeas : volume.restrict (toMeasurable volume (Ω ×ˢ unitCell L)) =
        volume.restrict (Ω ×ˢ unitCell L) := Measure.restrict_toMeasurable_of_sfinite _
    rw [show ∫ p in Ω ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 =
        ∫ p in toMeasurable volume (Ω ×ˢ unitCell L), periodicUnfold Ω ε L v p.1 p.2 by
      simp only [hmeas]]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_toMeasurable _ _)
      ((Set.prod_mono_left (unfoldingDomain_subset Ω ε L)).trans (subset_toMeasurable _ _))
      fun p ⟨_, hpn⟩ ↦ periodicUnfold_of_not_mem v hpn
  have hcell_int : ∀ ζ ∈ S,
      ∫ p in scaledOpenCell ε L ζ ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 =
        PeriodicBox.boxVol L • ∫ x in scaledOpenCell ε L ζ, v x := by
    intro ζ hζ
    have hζ' : ζ ∈ unfoldingIndexSet Ω ε L := (Set.Finite.mem_toFinset _).1 hζ
    have hcongr : ∫ p in scaledOpenCell ε L ζ ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 =
        ∫ p in scaledOpenCell ε L ζ ×ˢ unitCell L, v (scaledCellMap ε L ζ p.2) := by
      refine setIntegral_congr_fun
        ((measurableSet_scaledOpenCell ε L ζ).prod (measurableSet_unitCell L)) fun p hp ↦ ?_
      exact periodicUnfold_eqOn_scaledOpenCell hε hL v hζ' hp.1 hp.2
    rw [hcongr, Measure.volume_eq_prod, ← Measure.prod_restrict,
      integral_fun_snd (fun y ↦ v (scaledCellMap ε L ζ y))]
    have hvol_univ : (volume.restrict (scaledOpenCell ε L ζ)).real Set.univ =
        volume.real (scaledOpenCell ε L ζ) := by
      rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        ← measureReal_def]
    rw [hvol_univ, volume_real_scaledOpenCell hε hL ζ, mul_comm, mul_smul,
      ← integral_scaledOpenCell_eq hε L ζ v]
  have hint_prod : IntegrableOn (fun p ↦ periodicUnfold Ω ε L v p.1 p.2)
      (unfoldingDomain Ω ε L ×ˢ unitCell L) :=
    (integrableOn_periodicUnfold_of_integrableOn hΩ hε hL hv).mono_set
      (Set.prod_mono_left (unfoldingDomain_subset Ω ε L))
  have hcell_integrable : ∀ ζ ∈ S,
      IntegrableOn (fun p ↦ periodicUnfold Ω ε L v p.1 p.2)
        (scaledOpenCell ε L ζ ×ˢ unitCell L) := fun ζ hζ ↦
    hint_prod.mono_set (Set.prod_mono_left (scaledOpenCell_subset_unfoldingDomain
      ((Set.Finite.mem_toFinset _).1 hζ)))
  have hv_cell_integrable : ∀ ζ ∈ S, IntegrableOn v (scaledOpenCell ε L ζ) := fun ζ hζ ↦
    hv.mono_set (scaledOpenCell_subset_unfoldingDomain ((Set.Finite.mem_toFinset _).1 hζ))
  have hsum_prod : ∫ p in unfoldingDomain Ω ε L ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 =
      PeriodicBox.boxVol L • ∫ x in unfoldingDomain Ω ε L, v x := by
    rw [setIntegral_congr_set (prod_iUnion_ae_eq_unfoldingDomain_prod hΩ hε hL).symm,
      integral_biUnion_finset S (fun ζ _ ↦ (measurableSet_scaledOpenCell ε L ζ).prod
        (measurableSet_unitCell L)) hpw_prod hcell_integrable]
    rw [Finset.sum_congr rfl fun ζ hζ ↦ hcell_int ζ hζ, ← Finset.smul_sum,
      ← integral_biUnion_finset S (fun ζ _ ↦ measurableSet_scaledOpenCell ε L ζ)
        hpw_dom hv_cell_integrable,
      ← setIntegral_congr_set (unfoldingDomain_ae_eq_iUnion hΩ hε hL).symm]
  rw [hunfold_dom, hsum_prod, inv_smul_smul₀ (PeriodicBox.boxVol_pos L).ne']

/-- Iterated Fubini integral form of the periodic unfolding formula:
`(PeriodicBox.boxVol L)⁻¹ • ∫ x in Ω, ∫ y in unitCell L, periodicUnfold Ω ε L v x y =
∫ x in unfoldingDomain Ω ε L, v x`. -/
theorem integral_periodicUnfold_iterated_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Bornology.IsBounded Ω)
    {ε : ℝ} (hε : 0 < ε) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {v : EuclideanSpace ℝ (Fin d) → F} (hv : IntegrableOn v (unfoldingDomain Ω ε L)) :
    (PeriodicBox.boxVol L)⁻¹ •
        ∫ x in Ω, ∫ y in unitCell L, periodicUnfold Ω ε L v x y =
      ∫ x in unfoldingDomain Ω ε L, v x := by
  have hint_dom : IntegrableOn (fun p ↦ periodicUnfold Ω ε L v p.1 p.2)
      (unfoldingDomain Ω ε L ×ˢ unitCell L) :=
    (integrableOn_periodicUnfold_of_integrableOn hΩ hε hL hv).mono_set
      (Set.prod_mono_left (unfoldingDomain_subset Ω ε L))
  have hfub : ∫ x in unfoldingDomain Ω ε L, ∫ y in unitCell L, periodicUnfold Ω ε L v x y =
      ∫ p in unfoldingDomain Ω ε L ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 := by
    rw [Measure.volume_eq_prod] at hint_dom ⊢
    exact (setIntegral_prod (fun p ↦ periodicUnfold Ω ε L v p.1 p.2) hint_dom).symm
  have houter : ∫ x in Ω, ∫ y in unitCell L, periodicUnfold Ω ε L v x y =
      ∫ x in unfoldingDomain Ω ε L, ∫ y in unitCell L, periodicUnfold Ω ε L v x y := by
    have hmeas : volume.restrict (toMeasurable volume Ω) = volume.restrict Ω :=
      Measure.restrict_toMeasurable_of_sfinite Ω
    rw [show ∫ x in Ω, ∫ y in unitCell L, periodicUnfold Ω ε L v x y =
        ∫ x in toMeasurable volume Ω, ∫ y in unitCell L, periodicUnfold Ω ε L v x y by
      simp only [hmeas]]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_toMeasurable _ _)
      ((unfoldingDomain_subset Ω ε L).trans (subset_toMeasurable _ _)) fun x ⟨_, hxn⟩ ↦ ?_
    have hzero : ∫ y in unitCell L, periodicUnfold Ω ε L v x y =
        ∫ _ in unitCell L, (0 : F) :=
      setIntegral_congr_fun (measurableSet_unitCell L) fun y _ ↦
        periodicUnfold_of_not_mem v (fun h ↦ hxn h.1)
    rw [hzero, integral_zero]
  have hprod_eq : ∫ p in unfoldingDomain Ω ε L ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 =
      ∫ p in Ω ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 := by
    have hmeas : volume.restrict (toMeasurable volume (Ω ×ˢ unitCell L)) =
        volume.restrict (Ω ×ˢ unitCell L) := Measure.restrict_toMeasurable_of_sfinite _
    rw [show ∫ p in Ω ×ˢ unitCell L, periodicUnfold Ω ε L v p.1 p.2 =
        ∫ p in toMeasurable volume (Ω ×ˢ unitCell L), periodicUnfold Ω ε L v p.1 p.2 by
      simp only [hmeas]]
    exact (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_toMeasurable _ _)
      ((Set.prod_mono_left (unfoldingDomain_subset Ω ε L)).trans (subset_toMeasurable _ _))
      fun p ⟨_, hpn⟩ ↦ periodicUnfold_of_not_mem v hpn).symm
  rw [houter, hfub, hprod_eq]
  exact integral_periodicUnfold_eq hΩ hε hL hv

/-- Real-valued scalar unfolding identity:
`(∫ x in Ω, ∫ y in unitCell L, periodicUnfold Ω ε L v x y) / PeriodicBox.boxVol L =
∫ x in unfoldingDomain Ω ε L, v x`. -/
theorem integral_periodicUnfold_real_eq {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) {ε : ℝ} (hε : 0 < ε) {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : IntegrableOn v (unfoldingDomain Ω ε L)) :
    (∫ x in Ω, ∫ y in unitCell L, periodicUnfold Ω ε L v x y) / PeriodicBox.boxVol L =
      ∫ x in unfoldingDomain Ω ε L, v x := by
  rw [div_eq_inv_mul, ← smul_eq_mul]
  exact integral_periodicUnfold_iterated_eq hΩ hε hL hv

end UnfoldingIntegral

/-! ### 4. Geometric Full-Tiling and Partial-Cell Witnesses -/

section Witnesses

/-- Full-tiling witness: on the closed unit cube `[0, 1]^d` with `L = 1` and dyadic step
`ε = 1 / 2`, the union of complete cells equals `[0, 1]^d` and `unfoldingDomain` equals `(0, 1)^d`.
-/
theorem unfoldingDomain_closedUnitBox_two_eq (d : ℕ) :
    unfoldingDomain (closedUnitCell (fun _ : Fin d ↦ (1 : ℝ))) (1 / 2 : ℝ)
        (fun _ : Fin d ↦ (1 : ℝ)) =
      unitCell (fun _ : Fin d ↦ (1 : ℝ)) := by
  let L : Fin d → ℝ := fun _ ↦ 1
  let Ω := closedUnitCell L
  have hunion : unfoldingUnion Ω (1 / 2 : ℝ) L = Ω := by
    refine Set.Subset.antisymm (unfoldingUnion_subset Ω (1 / 2 : ℝ) L) fun x hx ↦ ?_
    rw [mem_closedUnitCell_iff] at hx
    let ζ : Fin d → ℤ := fun i ↦ if x i ≤ 1 / 2 then 0 else 1
    refine mem_unfoldingUnion_iff.2 ⟨ζ, ?_, ?_⟩
    · intro y hy
      rw [mem_scaledClosedCell_iff] at hy
      rw [mem_closedUnitCell_iff]
      intro i
      have hyi := hy i
      dsimp [ζ, L] at hyi ⊢
      split_ifs at hyi <;> constructor <;> linarith
    · rw [mem_scaledClosedCell_iff]
      intro i
      have hxi := hx i
      dsimp [ζ, L] at hxi ⊢
      split_ifs with h <;> constructor <;> linarith
  rw [unfoldingDomain_def, hunion, interior_closedUnitCell]

/-- Partial-cell boundary witness: for `Ω = (0, 1)` in `ℝ¹`, `L = 1`, and step `ε = 2 / 5`, the
unfolded domain is nonempty (`3 / 5` lies inside) yet strictly smaller than `Ω` (`1 / 5` belongs to
the boundary strip `Ω \ unfoldingDomain`). -/
theorem unfoldingDomain_partialInterval_strict_ssubset :
    (unfoldingDomain (unitCell (fun _ : Fin 1 ↦ (1 : ℝ))) (2 / 5 : ℝ)
        (fun _ : Fin 1 ↦ (1 : ℝ))).Nonempty ∧
      unfoldingDomain (unitCell (fun _ : Fin 1 ↦ (1 : ℝ))) (2 / 5 : ℝ)
          (fun _ : Fin 1 ↦ (1 : ℝ)) ⊂
        unitCell (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  let L : Fin 1 → ℝ := fun _ ↦ 1
  let Ω := unitCell L
  let ζ₁ : Fin 1 → ℤ := fun _ ↦ 1
  have hζ₁ : ζ₁ ∈ unfoldingIndexSet Ω (2 / 5 : ℝ) L := by
    intro y hy
    rw [mem_scaledClosedCell_iff] at hy
    rw [mem_unitCell_iff]
    intro i
    have hyi := hy i
    simp only [ζ₁, L, Int.cast_one, mul_one] at hyi
    constructor <;> linarith
  have h35_open : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 / 5 : ℝ))) ∈
      scaledOpenCell (2 / 5 : ℝ) L ζ₁ := by
    rw [mem_scaledOpenCell_iff]
    intro i
    simp only [ζ₁, L, Int.cast_one, mul_one]
    constructor <;> norm_num
  have h35 : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 / 5 : ℝ))) ∈
      unfoldingDomain Ω (2 / 5 : ℝ) L :=
    scaledOpenCell_subset_unfoldingDomain hζ₁ h35_open
  have h15_in : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 5 : ℝ))) ∈ Ω := by
    rw [mem_unitCell_iff]
    intro i
    dsimp [L]
    constructor <;> norm_num
  have h15_out : (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 5 : ℝ))) ∉
      unfoldingDomain Ω (2 / 5 : ℝ) L := by
    intro hmem
    rcases mem_unfoldingUnion_iff.1 (unfoldingDomain_subset_unfoldingUnion Ω (2 / 5 : ℝ) L hmem)
      with ⟨ζ, hζ, hx⟩
    have hx0 := mem_scaledClosedCell_iff.1 hx 0
    have hpt : WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 / 5 : ℝ) * ((ζ 0 : ℝ) * 1)) ∈
        scaledClosedCell (2 / 5 : ℝ) L ζ := by
      rw [mem_scaledClosedCell_iff]
      intro i
      rw [Fin.eq_zero i]
      dsimp [L]
      exact ⟨le_rfl, by linarith⟩
    have hpt_in := (mem_unitCell_iff.1 ((mem_unfoldingIndexSet_iff.1 hζ) hpt) 0).1
    dsimp [L] at hx0 hpt_in
    have hz1 : (0 : ℤ) < ζ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < (ζ 0 : ℝ))
    have hz3 : ζ 0 < 1 := by exact_mod_cast (by linarith : (ζ 0 : ℝ) < 1)
    omega
  exact ⟨⟨_, h35⟩, Set.ssubset_iff_subset_ne.2 ⟨unfoldingDomain_subset Ω _ L, fun heq ↦
    h15_out (heq ▸ h15_in)⟩⟩

end Witnesses

end PeriodicUnfolding
