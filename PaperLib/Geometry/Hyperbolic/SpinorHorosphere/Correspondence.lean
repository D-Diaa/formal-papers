module

public import PaperLib.Geometry.Hyperbolic.SpinorHorosphere.Horosphere
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spinor–Horosphere Correspondence in Hyperbolic Upper Half-Space

Paper-independent foundational correspondence between nonzero complex two-spinors
`{α : ℂ × ℂ // α ≠ 0}` and spin-decorated horospheres `SpinDecoratedHorosphere` in
three-dimensional hyperbolic upper half-space `Metric.PoincareHalfSpace ℂ`:

1. **Spinor bilinear form and `SL(2, ℂ)` action**: skew-symmetric bilinear form `spinorForm`
   with its Plücker identity and explicit left `SL(2, ℂ)` action `spinorAct` /
   `spinorActNonzero` preserving `spinorForm`.
2. **Spin-decorated horospheres**: orthonormal inward reference frames `baseInwardFrame`, the
   structure `SpinDecoratedHorosphere` pairing a horosphere with a tangent circle direction and
   an `SU(2)` spin lift, outward spin `SpinDecoratedHorosphere.outwardSpin`, extracted phase
   `SpinDecoratedHorosphere.spinUnit`, and uniqueness up to `(horosphere, spinUnit)`.
3. **Spin cocycle and `SL(2, ℂ)` action**: unitary cocycle `spinFactor` and induced left
   `MulAction` of `SL(2, ℂ)` on `SpinDecoratedHorosphere`, negation sign flip, and compatibility
   with the tangent differential via `su2ToSO3`.
4. **Smooth `SL(2, ℂ)`-equivariant bijection and planar reduction**: explicit maps
   `spinorToHorosphere` and `horosphereToSpinor` forming an `SL(2, ℂ)`-equivariant equivalence
   `spinorEquivHorosphere`, `ContDiffOn ℝ ∞` smoothness on the standard two-chart open cover
   of `ℂ × ℂ \ {0}`, and planar reduction characterizing real spinors and double decorations.

## Main declarations

- `HyperbolicGeometry.UpperHalfSpace.spinorForm`,
  `HyperbolicGeometry.UpperHalfSpace.spinorForm_plucker`,
  `HyperbolicGeometry.UpperHalfSpace.spinorAct`,
  `HyperbolicGeometry.UpperHalfSpace.spinorActNonzero`,
  `HyperbolicGeometry.UpperHalfSpace.spinorForm_spinorAct`
- `HyperbolicGeometry.UpperHalfSpace.baseInwardFrame`,
  `HyperbolicGeometry.UpperHalfSpace.SpinDecoratedHorosphere`,
  `HyperbolicGeometry.UpperHalfSpace.SpinDecoratedHorosphere.spinUnit`,
  `HyperbolicGeometry.UpperHalfSpace.SpinDecoratedHorosphere.eq_iff_horosphere_and_spinUnit`
- `HyperbolicGeometry.UpperHalfSpace.spinFactor`,
  `HyperbolicGeometry.UpperHalfSpace.SpinDecoratedHorosphere.instMulActionSL2`,
  `HyperbolicGeometry.UpperHalfSpace.SpinDecoratedHorosphere.neg_smul_spinDecoratedHorosphere`,
  `HyperbolicGeometry.UpperHalfSpace.SpinDecoratedHorosphere.toSL_su2Rot_smul_ref`
- `HyperbolicGeometry.UpperHalfSpace.spinorToHorosphere`,
  `HyperbolicGeometry.UpperHalfSpace.horosphereToSpinor`,
  `HyperbolicGeometry.UpperHalfSpace.spinorEquivHorosphere`,
  `HyperbolicGeometry.UpperHalfSpace.spinorToHorosphere_smul`,
  `HyperbolicGeometry.UpperHalfSpace.horosphereToSpinor_smul`,
  `HyperbolicGeometry.UpperHalfSpace.contDiffOn_finiteChart_spinorToHorosphere`,
  `HyperbolicGeometry.UpperHalfSpace.IsPlanarHorocycle`,
  `HyperbolicGeometry.UpperHalfSpace.isPlanarHorocycle_spinorToHorosphere_iff`,
  `HyperbolicGeometry.UpperHalfSpace.exists_two_planar_decorations`
-/

public section

open scoped ComplexConjugate Matrix MatrixGroups Matrix.Norms.Elementwise
open Metric Metric.PoincareHalfSpace OnePoint

namespace HyperbolicGeometry.UpperHalfSpace

private lemma sl2_det_eq_one (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe; rwa [Matrix.det_fin_two] at h

private lemma sl2_inv_entry_zero_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g⁻¹ 0 0 = g 1 1 := by rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp

private lemma sl2_inv_entry_zero_one (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g⁻¹ 0 1 = -g 0 1 := by rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp

private lemma sl2_inv_entry_one_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g⁻¹ 1 0 = -g 1 0 := by rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp

private lemma sl2_inv_entry_one_one (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    g⁻¹ 1 1 = g 0 0 := by rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; simp

private lemma sl2_mul_entry (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (i j : Fin 2) :
    (g₁ * g₂) i j = g₁ i 0 * g₂ 0 j + g₁ i 1 * g₂ 1 j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

private lemma complex_div_norm_mem_sphere {z : ℂ} (hz : z ≠ 0) :
    z / (‖z‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
  change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz)]

private lemma circle_sq_eq_one_iff_im_eq_zero (u : Circle) :
    (u : ℂ) ^ 2 = 1 ↔ (u : ℂ).im = 0 := by
  have hns : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
  constructor
  · intro h
    rcases sq_eq_one_iff.mp h with hu | hu <;> simp [hu]
  · intro him
    have hre : (u : ℂ).re ^ 2 = 1 := by nlinarith [him]
    rcases sq_eq_one_iff.mp hre with h1 | h1
    · have hu : (u : ℂ) = 1 := Complex.ext h1 him
      simp [hu]
    · have hu : (u : ℂ) = -1 := Complex.ext h1 (by simpa using him)
      simp [hu]

/-! ### Spinor bilinear form and `SL(2, ℂ)` action on `ℂ × ℂ` -/

/-- Skew-symmetric complex bilinear form `α.1 * β.2 - α.2 * β.1` on two-component spinors
`ℂ × ℂ`. -/
def spinorForm (α β : ℂ × ℂ) : ℂ :=
  α.1 * β.2 - α.2 * β.1

/-- Definitional formula for `spinorForm`. -/
theorem spinorForm_def : spinorForm = fun α β ↦ α.1 * β.2 - α.2 * β.1 := (rfl)

/-- Componentwise evaluation of `spinorForm`. -/
@[simp, grind =] theorem spinorForm_apply (α β : ℂ × ℂ) :
    spinorForm α β = α.1 * β.2 - α.2 * β.1 := (rfl)

/-- Skew-symmetry of `spinorForm`. -/
theorem spinorForm_antisymm (α β : ℂ × ℂ) : spinorForm α β = -spinorForm β α := by simp; ring

/-- Vanishing of `spinorForm` on the diagonal. -/
theorem spinorForm_self (α : ℂ × ℂ) : spinorForm α α = 0 := by simp; ring

/-- Left additivity of `spinorForm`. -/
theorem spinorForm_add_left (α₁ α₂ β : ℂ × ℂ) :
    spinorForm (α₁ + α₂) β = spinorForm α₁ β + spinorForm α₂ β := by simp; ring

/-- Right additivity of `spinorForm`. -/
theorem spinorForm_add_right (α β₁ β₂ : ℂ × ℂ) :
    spinorForm α (β₁ + β₂) = spinorForm α β₁ + spinorForm α β₂ := by simp; ring

/-- Left scalar linearity of `spinorForm`. -/
theorem spinorForm_smul_left (c : ℂ) (α β : ℂ × ℂ) :
    spinorForm (c • α) β = c * spinorForm α β := by simp; ring

/-- Right scalar linearity of `spinorForm`. -/
theorem spinorForm_smul_right (c : ℂ) (α β : ℂ × ℂ) :
    spinorForm α (c • β) = c * spinorForm α β := by simp; ring

/-- Left negation of `spinorForm`. -/
theorem spinorForm_neg_left (α β : ℂ × ℂ) : spinorForm (-α) β = -spinorForm α β := by simp; ring

/-- Right negation of `spinorForm`. -/
theorem spinorForm_neg_right (α β : ℂ × ℂ) : spinorForm α (-β) = -spinorForm α β := by simp; ring

/-- Left zero evaluation of `spinorForm`. -/
theorem spinorForm_zero_left (β : ℂ × ℂ) : spinorForm 0 β = 0 := by simp

/-- Right zero evaluation of `spinorForm`. -/
theorem spinorForm_zero_right (α : ℂ × ℂ) : spinorForm α 0 = 0 := by simp

/-- Plücker identity for `spinorForm`:
`spinorForm α₁ α₂ * spinorForm α₃ α₄ + spinorForm α₂ α₃ * spinorForm α₁ α₄ =
spinorForm α₁ α₃ * spinorForm α₂ α₄`. -/
theorem spinorForm_plucker (α₁ α₂ α₃ α₄ : ℂ × ℂ) :
    spinorForm α₁ α₂ * spinorForm α₃ α₄ + spinorForm α₂ α₃ * spinorForm α₁ α₄ =
      spinorForm α₁ α₃ * spinorForm α₂ α₄ := by
  simp [spinorForm_apply]; ring

/-- Standard left linear action of `SL(2, ℂ)` on two-component spinors `ℂ × ℂ`. -/
def spinorAct (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (α : ℂ × ℂ) : ℂ × ℂ :=
  (g 0 0 * α.1 + g 0 1 * α.2, g 1 0 * α.1 + g 1 1 * α.2)

/-- Definitional formula for `spinorAct`. -/
theorem spinorAct_def :
    spinorAct = fun g α ↦ (g 0 0 * α.1 + g 0 1 * α.2, g 1 0 * α.1 + g 1 1 * α.2) := (rfl)

/-- Componentwise evaluation of `spinorAct`. -/
theorem spinorAct_apply (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (α : ℂ × ℂ) :
    spinorAct g α = (g 0 0 * α.1 + g 0 1 * α.2, g 1 0 * α.1 + g 1 1 * α.2) := (rfl)

/-- The identity matrix acts trivially under `spinorAct`. -/
@[simp, grind =] theorem spinorAct_one (α : ℂ × ℂ) : spinorAct 1 α = α := by
  simp [spinorAct_apply]

/-- Multiplication law for `spinorAct`. -/
theorem spinorAct_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (α : ℂ × ℂ) :
    spinorAct (g₁ * g₂) α = spinorAct g₁ (spinorAct g₂ α) := by
  simp only [spinorAct_apply, sl2_mul_entry, Fin.isValue]
  ext <;> ring

/-- Negation law for `spinorAct`. -/
theorem spinorAct_neg (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (α : ℂ × ℂ) :
    spinorAct (-g) α = -spinorAct g α := by
  simp only [spinorAct_apply, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  ext <;> simp <;> ring

/-- `spinorAct g` preserves `0`. -/
@[simp, grind =] theorem spinorAct_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    spinorAct g 0 = 0 := by
  simp [spinorAct_apply]

/-- `spinorAct g α ≠ 0` if and only if `α ≠ 0`. -/
@[simp] theorem spinorAct_ne_zero_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (α : ℂ × ℂ) :
    spinorAct g α ≠ 0 ↔ α ≠ 0 := by
  constructor
  · intro h h0
    subst h0
    exact h (spinorAct_zero g)
  · intro h h0
    apply h
    calc α = spinorAct 1 α := (spinorAct_one α).symm
      _ = spinorAct (g⁻¹ * g) α := by rw [inv_mul_cancel]
      _ = spinorAct g⁻¹ (spinorAct g α) := spinorAct_mul g⁻¹ g α
      _ = 0 := by rw [h0, spinorAct_zero]

/-- `SL(2, ℂ)` preserves `spinorForm` under `spinorAct`. -/
@[grind =] theorem spinorForm_spinorAct (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (α β : ℂ × ℂ) : spinorForm (spinorAct g α) (spinorAct g β) = spinorForm α β := by
  have hdet := sl2_det_eq_one g
  simp only [spinorForm_apply, spinorAct_apply]
  linear_combination (α.1 * β.2 - α.2 * β.1) * hdet

/-- Action of `rotSL2 (π / 2)` on `(ξ, η)`. -/
theorem spinorAct_rotSL2_pi_div_two (ξ η : ℂ) :
    spinorAct (rotSL2 (Real.pi / 2)) (ξ, η) = (-η, ξ) := by
  simp [spinorAct_apply, coe_rotSL2]

/-- Action of `diagSL2 u` on `(ξ, η)`. -/
theorem spinorAct_diagSL2 (u : ℂˣ) (ξ η : ℂ) :
    spinorAct (diagSL2 u) (ξ, η) = ((u : ℂ) * ξ, ((u⁻¹ : ℂˣ) : ℂ) * η) := by
  simp [spinorAct_apply]

/-- Left action of `SL(2, ℂ)` restricted to nonzero spinors `{α : ℂ × ℂ // α ≠ 0}`. -/
def spinorActNonzero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (α : {α : ℂ × ℂ // α ≠ 0}) : {α : ℂ × ℂ // α ≠ 0} :=
  ⟨spinorAct g α.1, (spinorAct_ne_zero_iff g α.1).mpr α.2⟩

/-- Definitional formula for `spinorActNonzero`. -/
theorem spinorActNonzero_def :
    spinorActNonzero = fun g α ↦ ⟨spinorAct g α.1, (spinorAct_ne_zero_iff g α.1).mpr α.2⟩ :=
  (rfl)

/-- Underlying pair of `spinorActNonzero g α`. -/
@[simp, grind =] theorem coe_spinorActNonzero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (α : {α : ℂ × ℂ // α ≠ 0}) : (spinorActNonzero g α : ℂ × ℂ) = spinorAct g α.1 := (rfl)

/-- Identity law for `spinorActNonzero`. -/
@[simp, grind =] theorem spinorActNonzero_one (α : {α : ℂ × ℂ // α ≠ 0}) :
    spinorActNonzero 1 α = α := Subtype.ext (spinorAct_one α.1)

/-- Multiplication law for `spinorActNonzero`. -/
theorem spinorActNonzero_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (α : {α : ℂ × ℂ // α ≠ 0}) :
    spinorActNonzero (g₁ * g₂) α = spinorActNonzero g₁ (spinorActNonzero g₂ α) :=
  Subtype.ext (spinorAct_mul g₁ g₂ α.1)

/-- Negation law for `spinorActNonzero` on the underlying pair in `ℂ × ℂ`. -/
theorem spinorActNonzero_neg (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (α : {α : ℂ × ℂ // α ≠ 0}) :
    (spinorActNonzero (-g) α : ℂ × ℂ) = -(spinorActNonzero g α : ℂ × ℂ) :=
  spinorAct_neg g α.1

/-! ### Spin-decorated horospheres, frames, and outward spin -/

private lemma baseInwardFrame_infty_mem_SO3 (dir : Circle) :
    Matrix.of ![![0, (dir : ℂ).re, (dir : ℂ).im],
      ![0, (dir : ℂ).im, -(dir : ℂ).re], ![-1, 0, 0]] ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hns : (dir : ℂ).re ^ 2 + (dir : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe dir
  have h1 : (dir : ℂ).re * (dir : ℂ).re + (dir : ℂ).im * (dir : ℂ).im = 1 := by
    linear_combination hns
  have h2 : (dir : ℂ).im * (dir : ℂ).im + (dir : ℂ).re * (dir : ℂ).re = 1 := by
    linear_combination hns
  have hcm : (dir : ℂ).im * (dir : ℂ).re = (dir : ℂ).re * (dir : ℂ).im := mul_comm _ _
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, h1, h2, hcm]
  · simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hns

private lemma baseInwardFrame_coe_mem_SO3 (dir : Circle) :
    Matrix.of ![![0, (dir : ℂ).re, -(dir : ℂ).im],
      ![0, (dir : ℂ).im, (dir : ℂ).re], ![1, 0, 0]] ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hns : (dir : ℂ).re ^ 2 + (dir : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe dir
  have h1 : (dir : ℂ).re * (dir : ℂ).re + (dir : ℂ).im * (dir : ℂ).im = 1 := by
    linear_combination hns
  have h2 : (dir : ℂ).im * (dir : ℂ).im + (dir : ℂ).re * (dir : ℂ).re = 1 := by
    linear_combination hns
  have hcm : (dir : ℂ).im * (dir : ℂ).re = (dir : ℂ).re * (dir : ℂ).im := mul_comm _ _
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, h1, h2, hcm]
  · simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hns

/-- Orthonormal frame in `SO(3)` at the canonical basepoint of a horosphere with boundary center
`center` and tangent decoration direction `dir : Circle`. -/
noncomputable def baseInwardFrame (center : OnePoint ℂ) (dir : Circle) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  OnePoint.rec
    ⟨Matrix.of ![![0, (dir : ℂ).re, (dir : ℂ).im],
        ![0, (dir : ℂ).im, -(dir : ℂ).re], ![-1, 0, 0]],
      by exact baseInwardFrame_infty_mem_SO3 dir⟩
    (fun _ ↦ ⟨Matrix.of ![![0, (dir : ℂ).re, -(dir : ℂ).im],
        ![0, (dir : ℂ).im, (dir : ℂ).re], ![1, 0, 0]],
      by exact baseInwardFrame_coe_mem_SO3 dir⟩)
    center

/-- Underlying `SO(3)` matrix of `baseInwardFrame ∞ dir`. -/
@[simp, grind =] theorem coe_baseInwardFrame_infty (dir : Circle) :
    (baseInwardFrame ∞ dir : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![0, (dir : ℂ).re, (dir : ℂ).im],
        ![0, (dir : ℂ).im, -(dir : ℂ).re], ![-1, 0, 0]] := (rfl)

/-- Underlying `SO(3)` matrix of `baseInwardFrame (c : OnePoint ℂ) dir`. -/
@[simp, grind =] theorem coe_baseInwardFrame_coe (c : ℂ) (dir : Circle) :
    (baseInwardFrame (c : OnePoint ℂ) dir : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![0, (dir : ℂ).re, -(dir : ℂ).im],
        ![0, (dir : ℂ).im, (dir : ℂ).re], ![1, 0, 0]] := (rfl)

/-- A horosphere in `Metric.PoincareHalfSpace ℂ` equipped with a tangent unit direction
`decorationDir : Circle` and a compatible `SU(2)` spin frame `inwardSpin` lifting
`baseInwardFrame horosphere.center decorationDir`. -/
@[ext] structure SpinDecoratedHorosphere where
  /-- Underlying horosphere in hyperbolic upper half-space. -/
  horosphere : Horosphere
  /-- Tangent unit complex direction along the horosphere. -/
  decorationDir : Circle
  /-- `SU(2)` spin lift of the base inward orthonormal frame. -/
  inwardSpin : Matrix.specialUnitaryGroup (Fin 2) ℂ
  /-- Compatibility of `inwardSpin` under the spin double cover `su2ToSO3`. -/
  su2ToSO3_inwardSpin :
    su2ToSO3 inwardSpin = baseInwardFrame horosphere.center decorationDir

namespace SpinDecoratedHorosphere

/-- Underlying horosphere projection of `SpinDecoratedHorosphere.mk`. -/
@[simp] theorem horosphere_mk (H : Horosphere) (d : Circle)
    (s : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hs : su2ToSO3 s = baseInwardFrame H.center d) :
    (SpinDecoratedHorosphere.mk H d s hs).horosphere = H := (rfl)

/-- Tangent direction projection of `SpinDecoratedHorosphere.mk`. -/
@[simp] theorem decorationDir_mk (H : Horosphere) (d : Circle)
    (s : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hs : su2ToSO3 s = baseInwardFrame H.center d) :
    (SpinDecoratedHorosphere.mk H d s hs).decorationDir = d := (rfl)

/-- Spin lift projection of `SpinDecoratedHorosphere.mk`. -/
@[simp] theorem inwardSpin_mk (H : Horosphere) (d : Circle)
    (s : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hs : su2ToSO3 s = baseInwardFrame H.center d) :
    (SpinDecoratedHorosphere.mk H d s hs).inwardSpin = s := (rfl)

/-- Reference-normalized `SU(2)` lift obtained by undoing the `π / 2` rotation when
`D.horosphere.center` is finite. -/
noncomputable def refLift (D : SpinDecoratedHorosphere) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  OnePoint.rec 1 (fun _ ↦ (su2Rot (Real.pi / 2))⁻¹) D.horosphere.center * D.inwardSpin

/-- Definitional formula for `SpinDecoratedHorosphere.refLift`. -/
theorem refLift_def (D : SpinDecoratedHorosphere) :
    D.refLift =
      OnePoint.rec 1 (fun _ ↦ (su2Rot (Real.pi / 2))⁻¹) D.horosphere.center * D.inwardSpin :=
  (rfl)

/-- Evaluation of `D.refLift` when `D.horosphere.center = ∞`. -/
theorem refLift_of_center_infty {D : SpinDecoratedHorosphere} (hc : D.horosphere.center = ∞) :
    D.refLift = D.inwardSpin := by
  rw [refLift_def, hc]
  change 1 * D.inwardSpin = D.inwardSpin
  exact one_mul _

/-- Evaluation of `D.refLift` when `D.horosphere.center = (c : OnePoint ℂ)`. -/
theorem refLift_of_center_coe {D : SpinDecoratedHorosphere} {c : ℂ}
    (hc : D.horosphere.center = (c : OnePoint ℂ)) :
    D.refLift = (su2Rot (Real.pi / 2))⁻¹ * D.inwardSpin := by
  rw [refLift_def, hc]; rfl

/-- Outward spin frame `D.inwardSpin * su2Rot (-(π / 2))` obtained by reversing the first and
third frame vectors. -/
noncomputable def outwardSpin (D : SpinDecoratedHorosphere) :
    Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  D.inwardSpin * su2Rot (-(Real.pi / 2))

/-- Definitional formula for `SpinDecoratedHorosphere.outwardSpin`. -/
theorem outwardSpin_def (D : SpinDecoratedHorosphere) :
    D.outwardSpin = D.inwardSpin * su2Rot (-(Real.pi / 2)) := (rfl)

/-- `SO(3)` projection of `D.outwardSpin` when `D.horosphere.center = ∞`. -/
theorem su2ToSO3_outwardSpin_of_center_infty {D : SpinDecoratedHorosphere}
    (hc : D.horosphere.center = ∞) :
    (su2ToSO3 D.outwardSpin : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![0, (D.decorationDir : ℂ).re, -(D.decorationDir : ℂ).im],
        ![0, (D.decorationDir : ℂ).im, (D.decorationDir : ℂ).re], ![1, 0, 0]] := by
  rw [outwardSpin_def, map_mul, MulMemClass.coe_mul, D.su2ToSO3_inwardSpin,
    hc, coe_baseInwardFrame_infty, su2ToSO3_su2Rot]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, show (2 : ℝ) * -(Real.pi / 2) =
      -Real.pi by ring]

/-- `SO(3)` projection of `D.outwardSpin` when `D.horosphere.center = (c : OnePoint ℂ)`. -/
theorem su2ToSO3_outwardSpin_of_center_coe {D : SpinDecoratedHorosphere} {c : ℂ}
    (hc : D.horosphere.center = (c : OnePoint ℂ)) :
    (su2ToSO3 D.outwardSpin : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![0, (D.decorationDir : ℂ).re, (D.decorationDir : ℂ).im],
        ![0, (D.decorationDir : ℂ).im, -(D.decorationDir : ℂ).re], ![-1, 0, 0]] := by
  rw [outwardSpin_def, map_mul, MulMemClass.coe_mul, D.su2ToSO3_inwardSpin,
    hc, coe_baseInwardFrame_coe, su2ToSO3_su2Rot]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, show (2 : ℝ) * -(Real.pi / 2) =
      -Real.pi by ring]

private lemma su2ToSO3_refLift_row_two (D : SpinDecoratedHorosphere) (j : Fin 3) :
    (su2ToSO3 D.refLift : Matrix (Fin 3) (Fin 3) ℝ) 2 j = if j = 0 then -1 else 0 := by
  cases hc : D.horosphere.center using OnePoint.rec with
  | infty =>
    rw [refLift_of_center_infty hc, D.su2ToSO3_inwardSpin, hc, coe_baseInwardFrame_infty]
    fin_cases j <;> simp
  | coe c =>
    rw [refLift_of_center_coe hc, map_mul, ← su2Rot_neg, MulMemClass.coe_mul,
      D.su2ToSO3_inwardSpin, hc, coe_baseInwardFrame_coe, su2ToSO3_su2Rot]
    fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
        show (2 : ℝ) * -(Real.pi / 2) = -Real.pi by ring]

private lemma refLift_mul_inv_su2Rot_exists_diag (D : SpinDecoratedHorosphere) :
    ∃ u : Circle, D.refLift * (su2Rot (Real.pi / 4))⁻¹ = su2Diag u := by
  rw [← su2ToSO3_apply_two_two_eq_one_iff]
  rw [map_mul, ← su2Rot_neg, MulMemClass.coe_mul, su2ToSO3_su2Rot]
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, su2ToSO3_refLift_row_two, ↓reduceIte,
    show (1 : Fin 3) = 0 ↔ False by decide,
    show (2 : Fin 3) = 0 ↔ False by decide, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val,
    show (2 : ℝ) * -(Real.pi / 4) = -(Real.pi / 2) by ring, Real.cos_neg,
    Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

private lemma refLift_mul_inv_su2Rot_entry_mem_sphere (D : SpinDecoratedHorosphere) :
    ((D.refLift * (su2Rot (Real.pi / 4))⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 0 ∈ Submonoid.unitSphere ℂ := by
  obtain ⟨u, hu⟩ := refLift_mul_inv_su2Rot_exists_diag D
  rw [hu, su2Diag_apply_zero_zero]
  exact u.2

/-- Canonical phase in `Circle` parametrizing the spin decoration of `D`. -/
noncomputable def spinUnit (D : SpinDecoratedHorosphere) : Circle :=
  ⟨((D.refLift * (su2Rot (Real.pi / 4))⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) 0 0,
    by exact refLift_mul_inv_su2Rot_entry_mem_sphere D⟩

/-- Definitional expression for `(D.spinUnit : ℂ)`. -/
theorem coe_spinUnit_def (D : SpinDecoratedHorosphere) :
    (D.spinUnit : ℂ) =
      ((D.refLift * (su2Rot (Real.pi / 4))⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) 0 0 := (rfl)

/-- Diagonal `SU(2)` factorization of `D.refLift * (su2Rot (π / 4))⁻¹`. -/
theorem refLift_mul_inv_su2Rot_eq (D : SpinDecoratedHorosphere) :
    D.refLift * (su2Rot (Real.pi / 4))⁻¹ = su2Diag D.spinUnit := by
  obtain ⟨u, hu⟩ := refLift_mul_inv_su2Rot_exists_diag D
  have hval : (D.spinUnit : ℂ) = (u : ℂ) := by
    rw [coe_spinUnit_def, hu, su2Diag_apply_zero_zero]
  rw [Subtype.ext hval, hu]

/-- Factorization `D.refLift = su2Diag D.spinUnit * su2Rot (π / 4)`. -/
theorem refLift_eq (D : SpinDecoratedHorosphere) :
    D.refLift = su2Diag D.spinUnit * su2Rot (Real.pi / 4) := by
  rw [← refLift_mul_inv_su2Rot_eq, mul_assoc, inv_mul_cancel, mul_one]

/-- Formula for `D.inwardSpin` when `D.horosphere.center = ∞`. -/
theorem inwardSpin_eq_of_center_infty {D : SpinDecoratedHorosphere}
    (hc : D.horosphere.center = ∞) :
    D.inwardSpin = su2Diag D.spinUnit * su2Rot (Real.pi / 4) := by
  rw [← refLift_of_center_infty hc, refLift_eq]

/-- Formula for `D.inwardSpin` when `D.horosphere.center = (c : OnePoint ℂ)`. -/
theorem inwardSpin_eq_of_center_coe {D : SpinDecoratedHorosphere} {c : ℂ}
    (hc : D.horosphere.center = (c : OnePoint ℂ)) :
    D.inwardSpin = su2Rot (Real.pi / 2) * su2Diag D.spinUnit * su2Rot (Real.pi / 4) := by
  have h := D.refLift_eq
  rw [refLift_of_center_coe hc] at h
  calc D.inwardSpin = su2Rot (Real.pi / 2) * ((su2Rot (Real.pi / 2))⁻¹ * D.inwardSpin) := by
        rw [← mul_assoc, mul_inv_cancel, one_mul]
    _ = su2Rot (Real.pi / 2) * (su2Diag D.spinUnit * su2Rot (Real.pi / 4)) := by rw [h]
    _ = su2Rot (Real.pi / 2) * su2Diag D.spinUnit * su2Rot (Real.pi / 4) := (mul_assoc _ _ _).symm

/-- Tangent direction formula `(D.decorationDir : ℂ) = Complex.I * (D.spinUnit : ℂ) ^ 2`
when `D.horosphere.center = ∞`. -/
theorem decorationDir_eq_of_center_infty {D : SpinDecoratedHorosphere}
    (hc : D.horosphere.center = ∞) :
    (D.decorationDir : ℂ) = Complex.I * (D.spinUnit : ℂ) ^ 2 := by
  have hso := congrArg Subtype.val D.su2ToSO3_inwardSpin
  rw [inwardSpin_eq_of_center_infty hc, map_mul, MulMemClass.coe_mul,
    su2ToSO3_su2Diag, su2ToSO3_su2Rot, hc, coe_baseInwardFrame_infty] at hso
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) hso
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) hso
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at h01 h11
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    linarith [h01]
  · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul]
    linarith [h11]

/-- Tangent direction formula `(D.decorationDir : ℂ) = Complex.I * star ((D.spinUnit : ℂ) ^ 2)`
when `D.horosphere.center = (c : OnePoint ℂ)`. -/
theorem decorationDir_eq_of_center_coe {D : SpinDecoratedHorosphere} {c : ℂ}
    (hc : D.horosphere.center = (c : OnePoint ℂ)) :
    (D.decorationDir : ℂ) = Complex.I * star ((D.spinUnit : ℂ) ^ 2) := by
  have hso := congrArg Subtype.val D.su2ToSO3_inwardSpin
  rw [inwardSpin_eq_of_center_coe hc, map_mul, map_mul, MulMemClass.coe_mul,
    MulMemClass.coe_mul, su2ToSO3_su2Rot, su2ToSO3_su2Diag, su2ToSO3_su2Rot,
    hc, coe_baseInwardFrame_coe] at hso
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) hso
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 1) hso
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
    show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at h01 h11
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, zero_mul, one_mul, zero_sub, neg_neg]
    linarith [h01]
  · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, zero_mul, one_mul]
    linarith [h11]

/-- A `SpinDecoratedHorosphere` is uniquely determined by its underlying `horosphere` and its
phase `spinUnit`. -/
theorem eq_iff_horosphere_and_spinUnit (D₁ D₂ : SpinDecoratedHorosphere) :
    D₁ = D₂ ↔ D₁.horosphere = D₂.horosphere ∧ D₁.spinUnit = D₂.spinUnit := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hH, hu⟩
    ext1
    · exact hH
    · apply Subtype.ext
      cases hc₁ : D₁.horosphere.center using OnePoint.rec with
      | infty =>
        have hc₂ : D₂.horosphere.center = ∞ := by rw [← hH, hc₁]
        rw [decorationDir_eq_of_center_infty hc₁, decorationDir_eq_of_center_infty hc₂, hu]
      | coe c =>
        have hc₂ : D₂.horosphere.center = (c : OnePoint ℂ) := by rw [← hH, hc₁]
        rw [decorationDir_eq_of_center_coe hc₁, decorationDir_eq_of_center_coe hc₂, hu]
    · cases hc₁ : D₁.horosphere.center using OnePoint.rec with
      | infty =>
        have hc₂ : D₂.horosphere.center = ∞ := by rw [← hH, hc₁]
        rw [inwardSpin_eq_of_center_infty hc₁, inwardSpin_eq_of_center_infty hc₂, hu]
      | coe c =>
        have hc₂ : D₂.horosphere.center = (c : OnePoint ℂ) := by rw [← hH, hc₁]
        rw [inwardSpin_eq_of_center_coe hc₁, inwardSpin_eq_of_center_coe hc₂, hu]

private lemma complex_I_mul_sq_mem_sphere (u : Circle) :
    Complex.I * (u : ℂ) ^ 2 ∈ Submonoid.unitSphere ℂ := by
  change Complex.I * (u : ℂ) ^ 2 ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_I, norm_pow, Circle.norm_coe,
    one_pow, mul_one]

private lemma complex_I_mul_star_sq_mem_sphere (u : Circle) :
    Complex.I * star ((u : ℂ) ^ 2) ∈ Submonoid.unitSphere ℂ := by
  change Complex.I * star ((u : ℂ) ^ 2) ∈ Metric.sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_I, norm_star, norm_pow,
    Circle.norm_coe, one_pow, mul_one]

private lemma su2ToSO3_diag_rot_infty (u : Circle) :
    su2ToSO3 (su2Diag u * su2Rot (Real.pi / 4)) =
      baseInwardFrame ∞ ⟨Complex.I * (u : ℂ) ^ 2, complex_I_mul_sq_mem_sphere u⟩ := by
  apply Subtype.ext
  rw [map_mul, MulMemClass.coe_mul, su2ToSO3_su2Diag, su2ToSO3_su2Rot,
    coe_baseInwardFrame_infty ⟨_, complex_I_mul_sq_mem_sphere u⟩]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring]

private lemma su2ToSO3_rot_diag_rot_coe (c : ℂ) (u : Circle) :
    su2ToSO3 (su2Rot (Real.pi / 2) * su2Diag u * su2Rot (Real.pi / 4)) =
      baseInwardFrame (c : OnePoint ℂ)
        ⟨Complex.I * star ((u : ℂ) ^ 2), complex_I_mul_star_sq_mem_sphere u⟩ := by
  apply Subtype.ext
  rw [map_mul, map_mul, MulMemClass.coe_mul, MulMemClass.coe_mul, su2ToSO3_su2Rot,
    su2ToSO3_su2Diag, su2ToSO3_su2Rot,
    coe_baseInwardFrame_coe c ⟨_, complex_I_mul_star_sq_mem_sphere u⟩]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-star_pow, -map_pow, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
      show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring,
      show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring]

/-- Canonical constructor of a `SpinDecoratedHorosphere` from `(H : Horosphere)` and
`u : Circle`. -/
noncomputable def ofHorosphereUnit (H : Horosphere) (u : Circle) : SpinDecoratedHorosphere where
  horosphere := H
  decorationDir :=
    OnePoint.rec
      ⟨Complex.I * (u : ℂ) ^ 2, complex_I_mul_sq_mem_sphere u⟩
      (fun _ ↦ ⟨Complex.I * star ((u : ℂ) ^ 2), complex_I_mul_star_sq_mem_sphere u⟩)
      H.center
  inwardSpin :=
    OnePoint.rec
      (su2Diag u * su2Rot (Real.pi / 4))
      (fun _ ↦ su2Rot (Real.pi / 2) * su2Diag u * su2Rot (Real.pi / 4))
      H.center
  su2ToSO3_inwardSpin := by
    cases hc : H.center using OnePoint.rec with
    | infty => exact su2ToSO3_diag_rot_infty u
    | coe c => exact su2ToSO3_rot_diag_rot_coe c u

/-- Underlying horosphere of `ofHorosphereUnit H u`. -/
@[simp, grind =] theorem horosphere_ofHorosphereUnit (H : Horosphere) (u : Circle) :
    (ofHorosphereUnit H u).horosphere = H := (rfl)

/-- Spin unit of `ofHorosphereUnit H u`. -/
@[simp, grind =] theorem spinUnit_ofHorosphereUnit (H : Horosphere) (u : Circle) :
    (ofHorosphereUnit H u).spinUnit = u := by
  apply Subtype.ext
  rw [coe_spinUnit_def]
  cases hc : H.center using OnePoint.rec with
  | infty =>
    have hc' : (ofHorosphereUnit H u).horosphere.center = ∞ := hc
    have hin : (ofHorosphereUnit H u).inwardSpin = su2Diag u * su2Rot (Real.pi / 4) := by
      have h0 : (ofHorosphereUnit H u).inwardSpin =
          OnePoint.rec (su2Diag u * su2Rot (Real.pi / 4))
            (fun _ ↦ su2Rot (Real.pi / 2) * su2Diag u * su2Rot (Real.pi / 4)) H.center := rfl
      rw [h0, hc]; rfl
    have hrl : (ofHorosphereUnit H u).refLift = su2Diag u * su2Rot (Real.pi / 4) := by
      rw [refLift_of_center_infty hc', hin]
    rw [hrl, mul_assoc, mul_inv_cancel, mul_one, su2Diag_apply_zero_zero]
  | coe c =>
    have hc' : (ofHorosphereUnit H u).horosphere.center = (c : OnePoint ℂ) := hc
    have hin : (ofHorosphereUnit H u).inwardSpin =
        su2Rot (Real.pi / 2) * su2Diag u * su2Rot (Real.pi / 4) := by
      have h0 : (ofHorosphereUnit H u).inwardSpin =
          OnePoint.rec (su2Diag u * su2Rot (Real.pi / 4))
            (fun _ ↦ su2Rot (Real.pi / 2) * su2Diag u * su2Rot (Real.pi / 4)) H.center := rfl
      rw [h0, hc]; rfl
    have hrl : (ofHorosphereUnit H u).refLift = su2Diag u * su2Rot (Real.pi / 4) := by
      rw [refLift_of_center_coe hc', hin, mul_assoc (su2Rot (Real.pi / 2)),
        ← mul_assoc (su2Rot (Real.pi / 2))⁻¹, inv_mul_cancel, one_mul]
    rw [hrl, mul_assoc, mul_inv_cancel, mul_one, su2Diag_apply_zero_zero]

/-- Reconstructing `D` from `(D.horosphere, D.spinUnit)`. -/
@[simp, grind =] theorem ofHorosphereUnit_horosphere_spinUnit (D : SpinDecoratedHorosphere) :
    ofHorosphereUnit D.horosphere D.spinUnit = D :=
  (eq_iff_horosphere_and_spinUnit _ D).mpr ⟨rfl, spinUnit_ofHorosphereUnit _ _⟩

private lemma complex_I_mem_unitSphere : Complex.I ∈ Submonoid.unitSphere ℂ := by
  change Complex.I ∈ Metric.sphere (0 : ℂ) 1
  simp

/-- Reference spin-decorated horosphere over `Horosphere.ref` with tangent direction `I` and
inward spin `su2Rot (π / 4)`. -/
noncomputable def ref : SpinDecoratedHorosphere where
  horosphere := Horosphere.ref
  decorationDir := ⟨Complex.I, complex_I_mem_unitSphere⟩
  inwardSpin := su2Rot (Real.pi / 4)
  su2ToSO3_inwardSpin := by
    apply Subtype.ext
    rw [coe_su2ToSO3, Horosphere.ref_center,
      coe_baseInwardFrame_infty ⟨Complex.I, complex_I_mem_unitSphere⟩]
    rw [← coe_su2ToSO3, su2ToSO3_su2Rot]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [show (2 : ℝ) * (Real.pi / 4) = Real.pi / 2 by ring]

/-- Underlying horosphere of `SpinDecoratedHorosphere.ref`. -/
@[simp, grind =] theorem horosphere_ref : ref.horosphere = Horosphere.ref := (rfl)

/-- Decoration direction of `SpinDecoratedHorosphere.ref`. -/
@[simp, grind =] theorem decorationDir_ref : (ref.decorationDir : ℂ) = Complex.I := (rfl)

/-- Inward spin of `SpinDecoratedHorosphere.ref`. -/
@[simp, grind =] theorem inwardSpin_ref : ref.inwardSpin = su2Rot (Real.pi / 4) := (rfl)

/-- Spin unit of `SpinDecoratedHorosphere.ref` is `1`. -/
@[simp, grind =] theorem spinUnit_ref : ref.spinUnit = 1 := by
  apply Subtype.ext
  rw [coe_spinUnit_def, refLift_of_center_infty (by simp), inwardSpin_ref, mul_inv_cancel]
  simp

end SpinDecoratedHorosphere

/-! ### Spin cocycle `spinFactor` and `SL(2, ℂ)` action on `SpinDecoratedHorosphere` -/

private lemma conj_baseLift_smul_ref (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (H : Horosphere) :
    ((g • H).baseLift⁻¹ * g * H.baseLift) • Horosphere.ref = Horosphere.ref := by
  calc ((g • H).baseLift⁻¹ * g * H.baseLift) • Horosphere.ref
      = (g • H).baseLift⁻¹ • (g • (H.baseLift • Horosphere.ref)) := by
          rw [mul_smul, mul_smul]
    _ = (g • H).baseLift⁻¹ • (g • H) := by rw [Horosphere.baseLift_smul_ref]
    _ = (g • H).baseLift⁻¹ • ((g • H).baseLift • Horosphere.ref) := by
          rw [Horosphere.baseLift_smul_ref]
    _ = Horosphere.ref := inv_smul_smul _ _

private lemma conj_baseLift_entry_one_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (H : Horosphere) :
    ((g • H).baseLift⁻¹ * g * H.baseLift) 1 0 = 0 := by
  let B := (g • H).baseLift⁻¹ * g * H.baseLift
  have hcenter : moebiusBoundary B ∞ = ∞ := by
    calc moebiusBoundary B ∞
        = (B • Horosphere.ref).center := by rw [Horosphere.smul_center, Horosphere.ref_center]
      _ = Horosphere.ref.center := by rw [conj_baseLift_smul_ref]
      _ = ∞ := Horosphere.ref_center
  by_contra h10
  rw [moebiusBoundary_infty, ite_eq_right_iff.mpr fun h ↦ False.elim (h10 h)] at hcenter
  exact OnePoint.coe_ne_infty _ hcenter

private lemma conj_baseLift_entry_zero_zero_mem_sphere
    (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (H : Horosphere) :
    ((g • H).baseLift⁻¹ * g * H.baseLift) 0 0 ∈ Submonoid.unitSphere ℂ := by
  change ((g • H).baseLift⁻¹ * g * H.baseLift) 0 0 ∈ Metric.sphere (0 : ℂ) 1
  let B := (g • H).baseLift⁻¹ * g * H.baseLift
  have h10 : B 1 0 = 0 := conj_baseLift_entry_one_zero g H
  have hscale : (B • Horosphere.ref).scale = Horosphere.ref.scale :=
    congrArg Horosphere.scale (conj_baseLift_smul_ref g H)
  rw [Horosphere.smul_scale_infty_of_eq_zero Horosphere.ref_center h10,
    Horosphere.ref_scale, one_mul] at hscale
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  exact hscale

/-- Unitary `Circle`-valued spin cocycle `(0, 0)`-entry of
`(g • H).baseLift⁻¹ * g * H.baseLift`. -/
noncomputable def spinFactor (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (H : Horosphere) : Circle :=
  ⟨((g • H).baseLift⁻¹ * g * H.baseLift) 0 0,
    by exact conj_baseLift_entry_zero_zero_mem_sphere g H⟩

/-- Definitional formula for `(spinFactor g H : ℂ)`. -/
theorem spinFactor_def (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (H : Horosphere) :
    (spinFactor g H : ℂ) = ((g • H).baseLift⁻¹ * g * H.baseLift) 0 0 := (rfl)

/-- Cocycle identity evaluation at `1`. -/
@[simp, grind =] theorem spinFactor_one (H : Horosphere) : spinFactor 1 H = 1 := by
  apply Subtype.ext
  rw [spinFactor_def, one_smul, mul_one, inv_mul_cancel]
  simp

/-- Cocycle negation law: `spinFactor (-g) H = -spinFactor g H`. -/
@[simp, grind =] theorem spinFactor_neg (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (H : Horosphere) : spinFactor (-g) H = -spinFactor g H := by
  apply Subtype.ext
  rw [Circle.coe_neg, spinFactor_def, spinFactor_def, Horosphere.neg_smul_horosphere,
    mul_neg, neg_mul]
  simp

/-- Cocycle multiplication law:
`spinFactor (g₁ * g₂) H = spinFactor g₁ (g₂ • H) * spinFactor g₂ H`. -/
theorem spinFactor_mul (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (H : Horosphere) :
    spinFactor (g₁ * g₂) H = spinFactor g₁ (g₂ • H) * spinFactor g₂ H := by
  apply Subtype.ext
  rw [Circle.coe_mul, spinFactor_def, spinFactor_def, spinFactor_def]
  let B₁ := (g₁ • (g₂ • H)).baseLift⁻¹ * g₁ * (g₂ • H).baseLift
  let B₂ := (g₂ • H).baseLift⁻¹ * g₂ * H.baseLift
  have hB₂_10 : B₂ 1 0 = 0 := conj_baseLift_entry_one_zero g₂ H
  have hmul : ((g₁ * g₂) • H).baseLift⁻¹ * (g₁ * g₂) * H.baseLift = B₁ * B₂ := by
    rw [mul_smul]
    simp only [B₁, B₂, mul_assoc]
    rw [mul_inv_cancel_left]
  rw [hmul, sl2_mul_entry, hB₂_10, mul_zero, add_zero]

/-- `spinFactor H.baseLift Horosphere.ref = 1`. -/
@[simp, grind =] theorem spinFactor_baseLift (H : Horosphere) :
    spinFactor H.baseLift Horosphere.ref = 1 := by
  apply Subtype.ext
  rw [spinFactor_def, Horosphere.baseLift_smul_ref, Horosphere.baseLift_ref, mul_one,
    inv_mul_cancel]
  simp

/-- Explicit formula for `(spinFactor g Horosphere.ref : ℂ)`. -/
theorem coe_spinFactor_ref (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (spinFactor g Horosphere.ref : ℂ) =
      if g 1 0 = 0 then g 0 0 / (‖g 0 0‖ : ℂ) else g 1 0 / (‖g 1 0‖ : ℂ) := by
  rw [spinFactor_def, Horosphere.baseLift_ref, mul_one]
  by_cases hc : g 1 0 = 0
  · simp only [hc, ↓reduceIte]
    have had : g 0 0 * g 1 1 = 1 := by simpa [hc] using sl2_det_eq_one g
    have ha0 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had
    have hcenter : (g • Horosphere.ref).center = ∞ := by simp [hc]
    have hscale : (g • Horosphere.ref).scale = ‖g 0 0‖ ^ 2 := by
      simpa using Horosphere.smul_scale_infty_of_eq_zero Horosphere.ref_center hc
    have hsqrt : Real.sqrt (g • Horosphere.ref).scale = ‖g 0 0‖ := by
      rw [hscale, Real.sqrt_sq (norm_nonneg _)]
    have hlift : (g • Horosphere.ref).baseLift = borelSL2 (g • Horosphere.ref).basePoint :=
      Horosphere.baseLift_of_center_eq_infty hcenter
    rw [hlift, sl2_mul_entry, sl2_inv_entry_zero_zero, sl2_inv_entry_zero_one,
      borelSL2_apply_one_one, borelSL2_apply_zero_one, Horosphere.basePoint_height, hsqrt]
    simp [hc, div_eq_mul_inv, mul_comm]
  · simp only [hc, ↓reduceIte]
    have hcenter : (g • Horosphere.ref).center = ((g 0 0 / g 1 0 : ℂ) : OnePoint ℂ) := by
      simp [hc]
    have hscale : (g • Horosphere.ref).scale = (‖g 1 0‖ ^ 2)⁻¹ := by
      simpa using Horosphere.smul_scale_infty_of_ne_zero Horosphere.ref_center hc
    have hsqrt : Real.sqrt (g • Horosphere.ref).scale = (‖g 1 0‖)⁻¹ := by
      rw [hscale, Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _)]
    have hlift : (g • Horosphere.ref).baseLift =
        borelSL2 (g • Horosphere.ref).basePoint * rotSL2 (Real.pi / 2) :=
      Horosphere.baseLift_of_center_eq_coe hcenter
    rw [hlift, mul_inv_rev, mul_assoc, sl2_mul_entry, sl2_mul_entry, sl2_mul_entry]
    have hrot_inv00 : (rotSL2 (Real.pi / 2))⁻¹ 0 0 = 0 := by
      rw [← rotSL2_neg, coe_rotSL2, su2Rot_apply_zero_zero, Real.cos_neg, Real.cos_pi_div_two]
      simp
    have hrot_inv01 : (rotSL2 (Real.pi / 2))⁻¹ 0 1 = 1 := by
      rw [← rotSL2_neg, coe_rotSL2, su2Rot_apply_zero_one, Real.sin_neg, Real.sin_pi_div_two]
      simp
    have hinv10 : (borelSL2 (g • Horosphere.ref).basePoint)⁻¹ 1 0 = 0 := by
      rw [sl2_inv_entry_one_zero, borelSL2_apply_one_zero, neg_zero]
    have hinv11 : (borelSL2 (g • Horosphere.ref).basePoint)⁻¹ 1 1 = (‖g 1 0‖ : ℂ)⁻¹ := by
      rw [sl2_inv_entry_one_one, borelSL2_apply_zero_zero, Horosphere.basePoint_height, hsqrt]
      simp
    rw [hrot_inv00, hrot_inv01, hinv10, hinv11]
    simp [div_eq_mul_inv, mul_comm]

namespace SpinDecoratedHorosphere

/-- Left `SL(2, ℂ)` action on `SpinDecoratedHorosphere` acting on `horosphere` via `g • H` and
twisting `spinUnit` by `spinFactor g H`. -/
noncomputable instance instSMulSL2 :
    SMul (Matrix.SpecialLinearGroup (Fin 2) ℂ) SpinDecoratedHorosphere where
  smul g D :=
    ofHorosphereUnit (g • D.horosphere) (spinFactor g D.horosphere * D.spinUnit)

/-- Horosphere projection of `g • D`. -/
@[simp, grind =] theorem smul_horosphere (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (D : SpinDecoratedHorosphere) : (g • D).horosphere = g • D.horosphere := (rfl)

/-- Spin unit projection of `g • D`. -/
@[simp, grind =] theorem smul_spinUnit (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (D : SpinDecoratedHorosphere) : (g • D).spinUnit = spinFactor g D.horosphere * D.spinUnit :=
  spinUnit_ofHorosphereUnit _ _

/-- Left `MulAction` of `SL(2, ℂ)` on `SpinDecoratedHorosphere`. -/
noncomputable instance instMulActionSL2 :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) SpinDecoratedHorosphere where
  one_smul D := by
    rw [eq_iff_horosphere_and_spinUnit, smul_horosphere, smul_spinUnit, one_smul,
      spinFactor_one, one_mul]
    exact ⟨rfl, rfl⟩
  mul_smul g₁ g₂ D := by
    rw [eq_iff_horosphere_and_spinUnit, smul_horosphere, smul_horosphere, smul_horosphere,
      smul_spinUnit, smul_spinUnit, smul_spinUnit, mul_smul, spinFactor_mul, mul_assoc]
    exact ⟨rfl, rfl⟩

/-- Negating `g ∈ SL(2, ℂ)` leaves `(g • D).horosphere` unchanged. -/
theorem neg_smul_horosphere (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (D : SpinDecoratedHorosphere) : ((-g) • D).horosphere = (g • D).horosphere := by
  simp [Horosphere.neg_smul_horosphere]

/-- Negating `g ∈ SL(2, ℂ)` leaves `(g • D).decorationDir` unchanged. -/
@[simp, grind =] theorem neg_smul_decorationDir (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (D : SpinDecoratedHorosphere) : ((-g) • D).decorationDir = (g • D).decorationDir := by
  apply Subtype.ext
  have hneg : ((-g) • D).spinUnit = -(g • D).spinUnit := by
    simp [spinFactor_neg, neg_mul]
  cases hc : (g • D).horosphere.center using OnePoint.rec with
  | infty =>
    have hc' : ((-g) • D).horosphere.center = ∞ := by rw [neg_smul_horosphere, hc]
    rw [decorationDir_eq_of_center_infty hc', decorationDir_eq_of_center_infty hc, hneg,
      Circle.coe_neg, neg_sq]
  | coe c =>
    have hc' : ((-g) • D).horosphere.center = (c : OnePoint ℂ) := by
      rw [neg_smul_horosphere, hc]
    rw [decorationDir_eq_of_center_coe hc', decorationDir_eq_of_center_coe hc, hneg,
      Circle.coe_neg, neg_sq]

/-- Negating `g ∈ SL(2, ℂ)` negates `(g • D).inwardSpin` as a complex matrix. -/
theorem coe_neg_smul_inwardSpin (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (D : SpinDecoratedHorosphere) :
    (((-g) • D).inwardSpin : Matrix (Fin 2) (Fin 2) ℂ) =
      -((g • D).inwardSpin : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hneg : ((-g) • D).spinUnit = -(g • D).spinUnit := by
    simp [spinFactor_neg, neg_mul]
  have hdiag : (su2Diag (-(g • D).spinUnit) : Matrix (Fin 2) (Fin 2) ℂ) =
      -(su2Diag (g • D).spinUnit : Matrix (Fin 2) (Fin 2) ℂ) := by
    set u := (g • D).spinUnit
    ext i j; fin_cases i <;> fin_cases j <;> simp
  cases hc : (g • D).horosphere.center using OnePoint.rec with
  | infty =>
    have hc' : ((-g) • D).horosphere.center = ∞ := by rw [neg_smul_horosphere, hc]
    rw [inwardSpin_eq_of_center_infty hc', inwardSpin_eq_of_center_infty hc, hneg]
    simp only [MulMemClass.coe_mul, hdiag, Matrix.neg_mul]
  | coe c =>
    have hc' : ((-g) • D).horosphere.center = (c : OnePoint ℂ) := by
      rw [neg_smul_horosphere, hc]
    rw [inwardSpin_eq_of_center_coe hc', inwardSpin_eq_of_center_coe hc, hneg]
    simp only [MulMemClass.coe_mul, hdiag, Matrix.mul_neg, Matrix.neg_mul]

/-- Effect of negating `g ∈ SL(2, ℂ)` on `g • D`: fixed `horosphere` and `decorationDir`,
negated `inwardSpin` matrix. -/
theorem neg_smul_spinDecoratedHorosphere (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (D : SpinDecoratedHorosphere) :
    ((-g) • D).horosphere = (g • D).horosphere ∧
      ((-g) • D).decorationDir = (g • D).decorationDir ∧
      (((-g) • D).inwardSpin : Matrix (Fin 2) (Fin 2) ℂ) =
        -((g • D).inwardSpin : Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨neg_smul_horosphere g D, neg_smul_decorationDir g D, coe_neg_smul_inwardSpin g D⟩

/-- Action of `toSL (su2Rot (π / 2))` on `SpinDecoratedHorosphere.ref` and its differential
compatibility with `su2ToSO3`. -/
theorem toSL_su2Rot_smul_ref :
    (Matrix.specialUnitaryGroup.toSL (su2Rot (Real.pi / 2)) • ref).horosphere =
        rotSL2 (Real.pi / 2) • Horosphere.ref ∧
      (Matrix.specialUnitaryGroup.toSL (su2Rot (Real.pi / 2)) • ref).inwardSpin =
        su2Rot (Real.pi / 2) * ref.inwardSpin ∧
      su2ToSO3 (Matrix.specialUnitaryGroup.toSL (su2Rot (Real.pi / 2)) • ref).inwardSpin =
        su2ToSO3 (su2Rot (Real.pi / 2)) * su2ToSO3 ref.inwardSpin := by
  have hrot : Matrix.specialUnitaryGroup.toSL (su2Rot (Real.pi / 2)) = rotSL2 (Real.pi / 2) := by
    rw [rotSL2_def]
  have hsf : spinFactor (rotSL2 (Real.pi / 2)) Horosphere.ref = 1 := by
    apply Subtype.ext
    rw [coe_spinFactor_ref, coe_rotSL2, su2Rot_apply_one_zero, Real.sin_pi_div_two]
    simp
  have hin : (Matrix.specialUnitaryGroup.toSL (su2Rot (Real.pi / 2)) • ref).inwardSpin =
      su2Rot (Real.pi / 2) * ref.inwardSpin := by
    rw [inwardSpin_eq_of_center_coe (c := 0) (by simp [hrot]), smul_spinUnit, hrot,
      horosphere_ref, hsf, spinUnit_ref, one_mul, su2Diag_one, mul_one, inwardSpin_ref]
  refine ⟨by rw [smul_horosphere, horosphere_ref, hrot], hin, ?_⟩
  rw [hin, map_mul]

/-- Tangent differential compatibility at `quatOrigin`: `su2TangentCLM (su2Rot (π / 2))` maps each
frame vector of `ref.inwardSpin` to the corresponding frame vector of
`toSL (su2Rot (π / 2)) • ref`. -/
theorem su2TangentCLM_toSL_su2Rot_smul_ref (j : Fin 3) :
    su2TangentCLM (su2Rot (Real.pi / 2))
        (WithLp.toLp 2 fun i ↦ (su2ToSO3 ref.inwardSpin : Matrix (Fin 3) (Fin 3) ℝ) i j) =
      WithLp.toLp 2 fun i ↦
        (su2ToSO3 (Matrix.specialUnitaryGroup.toSL (su2Rot (Real.pi / 2)) • ref).inwardSpin :
          Matrix (Fin 3) (Fin 3) ℝ) i j := by
  ext i
  rw [su2TangentCLM_apply, toSL_su2Rot_smul_ref.2.2, MulMemClass.coe_mul]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

end SpinDecoratedHorosphere

/-! ### Explicit, smooth, bijective, `SL(2, ℂ)`-equivariant correspondence -/

private lemma spinor_snd_normSq_inv_pos {η : ℂ} (hη : η ≠ 0) :
    0 < (‖η‖ ^ 2)⁻¹ :=
  inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hη))

private lemma spinor_scale_pos (α : {α : ℂ × ℂ // α ≠ 0}) :
    0 < if α.1.2 = 0 then ‖α.1.1‖ ^ 2 else (‖α.1.2‖ ^ 2)⁻¹ := by
  split_ifs with h
  · have h1 : α.1.1 ≠ 0 := fun h0 ↦ α.2 (Prod.ext h0 h)
    exact sq_pos_of_pos (norm_pos_iff.mpr h1)
  · exact spinor_snd_normSq_inv_pos h

private noncomputable def circleUnit (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), complex_div_norm_mem_sphere hz⟩

private lemma coe_circleUnit (z : ℂ) (hz : z ≠ 0) :
    (circleUnit z hz : ℂ) = z / (‖z‖ : ℂ) := (rfl)

/-- Explicit forward map sending a nonzero spinor `α : {α : ℂ × ℂ // α ≠ 0}` to its
spin-decorated horosphere `SpinDecoratedHorosphere`. -/
noncomputable def spinorToHorosphere (α : {α : ℂ × ℂ // α ≠ 0}) : SpinDecoratedHorosphere :=
  SpinDecoratedHorosphere.ofHorosphereUnit
    ⟨if α.1.2 = 0 then ∞ else ((α.1.1 / α.1.2 : ℂ) : OnePoint ℂ),
      if α.1.2 = 0 then ‖α.1.1‖ ^ 2 else (‖α.1.2‖ ^ 2)⁻¹,
      by exact spinor_scale_pos α⟩
    (if h : α.1.2 = 0 then circleUnit α.1.1 (fun h0 ↦ α.2 (Prod.ext h0 h))
    else circleUnit α.1.2 h)

/-- Boundary center of `spinorToHorosphere α`. -/
@[simp, grind =] theorem spinorToHorosphere_center (α : {α : ℂ × ℂ // α ≠ 0}) :
    (spinorToHorosphere α).horosphere.center =
      if α.1.2 = 0 then ∞ else ((α.1.1 / α.1.2 : ℂ) : OnePoint ℂ) := (rfl)

/-- Scale of `spinorToHorosphere α`. -/
@[simp, grind =] theorem spinorToHorosphere_scale (α : {α : ℂ × ℂ // α ≠ 0}) :
    (spinorToHorosphere α).horosphere.scale =
      if α.1.2 = 0 then ‖α.1.1‖ ^ 2 else (‖α.1.2‖ ^ 2)⁻¹ := (rfl)

/-- Spin unit of `spinorToHorosphere α` when `α.1.2 = 0`. -/
theorem spinorToHorosphere_spinUnit_of_snd_eq_zero {α : {α : ℂ × ℂ // α ≠ 0}}
    (h : α.1.2 = 0) :
    ((spinorToHorosphere α).spinUnit : ℂ) = α.1.1 / (‖α.1.1‖ : ℂ) := by
  have hsu : (spinorToHorosphere α).spinUnit =
      if h₀ : α.1.2 = 0 then circleUnit α.1.1 (fun h0 ↦ α.2 (Prod.ext h0 h₀))
      else circleUnit α.1.2 h₀ :=
    SpinDecoratedHorosphere.spinUnit_ofHorosphereUnit _ _
  rw [hsu, dite_eq_left_of_eq_true (eq_true h), coe_circleUnit]

/-- Spin unit of `spinorToHorosphere α` when `α.1.2 ≠ 0`. -/
theorem spinorToHorosphere_spinUnit_of_snd_ne_zero {α : {α : ℂ × ℂ // α ≠ 0}}
    (h : α.1.2 ≠ 0) :
    ((spinorToHorosphere α).spinUnit : ℂ) = α.1.2 / (‖α.1.2‖ : ℂ) := by
  have hsu : (spinorToHorosphere α).spinUnit =
      if h₀ : α.1.2 = 0 then circleUnit α.1.1 (fun h0 ↦ α.2 (Prod.ext h0 h₀))
      else circleUnit α.1.2 h₀ :=
    SpinDecoratedHorosphere.spinUnit_ofHorosphereUnit _ _
  rw [hsu, dite_eq_right_of_eq_false (eq_false h), coe_circleUnit]

/-- Basepoint normalization sending the standard spinor `(1, 0)` to
`SpinDecoratedHorosphere.ref`. -/
@[simp, grind =] theorem spinorToHorosphere_one_zero :
    spinorToHorosphere ⟨(1, 0), by simp⟩ = SpinDecoratedHorosphere.ref := by
  rw [SpinDecoratedHorosphere.eq_iff_horosphere_and_spinUnit]
  refine ⟨by ext <;> simp, Subtype.ext ?_⟩
  rw [spinorToHorosphere_spinUnit_of_snd_eq_zero rfl, SpinDecoratedHorosphere.spinUnit_ref]
  simp

private lemma horosphereToSpinor_ne_zero (D : SpinDecoratedHorosphere) :
    spinorAct D.horosphere.baseLift ((D.spinUnit : ℂ), 0) ≠ 0 := by
  rw [spinorAct_ne_zero_iff]
  intro h0
  exact Circle.coe_ne_zero D.spinUnit (congrArg Prod.fst h0)

/-- Explicit inverse map sending `D : SpinDecoratedHorosphere` to a nonzero spinor
`spinorAct D.horosphere.baseLift ((D.spinUnit : ℂ), 0)`. -/
noncomputable def horosphereToSpinor (D : SpinDecoratedHorosphere) :
    {α : ℂ × ℂ // α ≠ 0} :=
  ⟨spinorAct D.horosphere.baseLift ((D.spinUnit : ℂ), 0),
    by exact horosphereToSpinor_ne_zero D⟩

/-- Definitional formula for `(horosphereToSpinor D : ℂ × ℂ)`. -/
theorem coe_horosphereToSpinor (D : SpinDecoratedHorosphere) :
    (horosphereToSpinor D : ℂ × ℂ) = spinorAct D.horosphere.baseLift ((D.spinUnit : ℂ), 0) :=
  (rfl)

/-- Right inverse identity `spinorToHorosphere (horosphereToSpinor D) = D`. -/
@[simp, grind =] theorem spinorToHorosphere_horosphereToSpinor (D : SpinDecoratedHorosphere) :
    spinorToHorosphere (horosphereToSpinor D) = D := by
  rw [SpinDecoratedHorosphere.eq_iff_horosphere_and_spinUnit]
  cases hc : D.horosphere.center using OnePoint.rec with
  | infty =>
    have hsqrt_pos := Real.sqrt_pos.mpr D.horosphere.scale_pos
    have hact : (horosphereToSpinor D : ℂ × ℂ) =
        ((Real.sqrt D.horosphere.scale : ℂ) * (D.spinUnit : ℂ), 0) := by
      rw [coe_horosphereToSpinor, Horosphere.baseLift_of_center_eq_infty hc, spinorAct_apply,
        borelSL2_apply_zero_zero, borelSL2_apply_one_zero, Horosphere.basePoint_height]
      simp
    have hsnd : (horosphereToSpinor D).1.2 = 0 := congrArg Prod.snd hact
    have hfst := congrArg Prod.fst hact
    have hnorm : ‖(horosphereToSpinor D).1.1‖ = Real.sqrt D.horosphere.scale := by
      rw [hfst, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
        Circle.norm_coe, mul_one]
    have hnorm_c := congrArg ((↑) : ℝ → ℂ) hnorm
    refine ⟨Horosphere.ext ?_ ?_, Subtype.ext ?_⟩
    · rw [spinorToHorosphere_center, ite_eq_left_iff.mpr fun h ↦ False.elim (h hsnd), hc]
    · rw [spinorToHorosphere_scale, ite_eq_left_iff.mpr fun h ↦ False.elim (h hsnd), hnorm,
        Real.sq_sqrt D.horosphere.scale_pos.le]
    · rw [spinorToHorosphere_spinUnit_of_snd_eq_zero hsnd, hnorm_c, hfst]
      have hne : (Real.sqrt D.horosphere.scale : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
      field_simp [hne]
  | coe c =>
    have hsqrt_pos := Real.sqrt_pos.mpr D.horosphere.scale_pos
    have hsqrt_ne : (Real.sqrt D.horosphere.scale : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
    have hact : (horosphereToSpinor D : ℂ × ℂ) =
        (c / (Real.sqrt D.horosphere.scale : ℂ) * (D.spinUnit : ℂ),
          (1 / (Real.sqrt D.horosphere.scale : ℂ)) * (D.spinUnit : ℂ)) := by
      rw [coe_horosphereToSpinor, Horosphere.baseLift_of_center_eq_coe hc, spinorAct_mul,
        spinorAct_rotSL2_pi_div_two, spinorAct_apply, borelSL2_apply_zero_one,
        borelSL2_apply_one_one, Horosphere.basePoint_height,
        Horosphere.basePoint_fst_of_center_eq_coe hc]
      simp
    have hfst := congrArg Prod.fst hact
    have hsnd := congrArg Prod.snd hact
    have hsnd_ne : (horosphereToSpinor D).1.2 ≠ 0 := by
      rw [hsnd]; exact mul_ne_zero (one_div_ne_zero hsqrt_ne) (Circle.coe_ne_zero D.spinUnit)
    have hnorm : ‖(horosphereToSpinor D).1.2‖ = (Real.sqrt D.horosphere.scale)⁻¹ := by
      rw [hsnd, norm_mul, one_div, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hsqrt_pos.le, Circle.norm_coe, mul_one]
    have hnorm_c : (‖(horosphereToSpinor D).1.2‖ : ℂ) =
        ((Real.sqrt D.horosphere.scale : ℂ)⁻¹) := by
      simpa [Complex.ofReal_inv] using congrArg ((↑) : ℝ → ℂ) hnorm
    refine ⟨Horosphere.ext ?_ ?_, Subtype.ext ?_⟩
    · rw [spinorToHorosphere_center, ite_eq_right_iff.mpr fun h ↦ False.elim (hsnd_ne h),
        hfst, hsnd, hc]
      have hu := Circle.coe_ne_zero D.spinUnit
      congr 1; field_simp [hsqrt_ne, hu]
    · rw [spinorToHorosphere_scale, ite_eq_right_iff.mpr fun h ↦ False.elim (hsnd_ne h),
        hnorm, inv_pow, inv_inv, Real.sq_sqrt D.horosphere.scale_pos.le]
    · rw [spinorToHorosphere_spinUnit_of_snd_ne_zero hsnd_ne, hnorm_c, hsnd]
      field_simp [hsqrt_ne]

/-- Left inverse identity `horosphereToSpinor (spinorToHorosphere α) = α`. -/
@[simp, grind =] theorem horosphereToSpinor_spinorToHorosphere (α : {α : ℂ × ℂ // α ≠ 0}) :
    horosphereToSpinor (spinorToHorosphere α) = α := by
  apply Subtype.ext
  by_cases hη : α.1.2 = 0
  · have hξ : α.1.1 ≠ 0 := fun h0 ↦ α.2 (Prod.ext h0 hη)
    have hnorm_ne : (‖α.1.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
    have hc : (spinorToHorosphere α).horosphere.center = ∞ := by simp [hη]
    have hs : (spinorToHorosphere α).horosphere.scale = ‖α.1.1‖ ^ 2 := by simp [hη]
    have hsqrt : Real.sqrt (spinorToHorosphere α).horosphere.scale = ‖α.1.1‖ := by
      rw [hs, Real.sqrt_sq (norm_nonneg _)]
    rw [coe_horosphereToSpinor, Horosphere.baseLift_of_center_eq_infty hc, spinorAct_apply,
      borelSL2_apply_zero_zero, borelSL2_apply_one_zero, Horosphere.basePoint_height, hsqrt,
      spinorToHorosphere_spinUnit_of_snd_eq_zero hη]
    ext
    · simp; field_simp [hnorm_ne]
    · simp [hη]
  · have hnorm_ne : (‖α.1.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hη)
    have hc : (spinorToHorosphere α).horosphere.center = ((α.1.1 / α.1.2 : ℂ) : OnePoint ℂ) := by
      simp [hη]
    have hs : (spinorToHorosphere α).horosphere.scale = (‖α.1.2‖ ^ 2)⁻¹ := by simp [hη]
    have hsqrt : Real.sqrt (spinorToHorosphere α).horosphere.scale = (‖α.1.2‖)⁻¹ := by
      rw [hs, Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _)]
    rw [coe_horosphereToSpinor, Horosphere.baseLift_of_center_eq_coe hc, spinorAct_mul,
      spinorAct_rotSL2_pi_div_two, spinorAct_apply, borelSL2_apply_zero_one,
      borelSL2_apply_one_one, Horosphere.basePoint_height,
      Horosphere.basePoint_fst_of_center_eq_coe hc, hsqrt,
      spinorToHorosphere_spinUnit_of_snd_ne_zero hη]
    ext <;> simp <;> field_simp [hη, hnorm_ne]

/-- Explicit bijection between nonzero spinors `{α : ℂ × ℂ // α ≠ 0}` and
`SpinDecoratedHorosphere`. -/
noncomputable def spinorEquivHorosphere :
    {α : ℂ × ℂ // α ≠ 0} ≃ SpinDecoratedHorosphere where
  toFun := spinorToHorosphere
  invFun := horosphereToSpinor
  left_inv := horosphereToSpinor_spinorToHorosphere
  right_inv := spinorToHorosphere_horosphereToSpinor

/-- `SL(2, ℂ)`-equivariance of `horosphereToSpinor`. -/
theorem horosphereToSpinor_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (D : SpinDecoratedHorosphere) :
    horosphereToSpinor (g • D) = spinorActNonzero g (horosphereToSpinor D) := by
  apply Subtype.ext
  rw [coe_spinorActNonzero, coe_horosphereToSpinor, coe_horosphereToSpinor,
    SpinDecoratedHorosphere.smul_horosphere, SpinDecoratedHorosphere.smul_spinUnit,
    Circle.coe_mul, ← spinorAct_mul]
  let B : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
    (g • D.horosphere).baseLift⁻¹ * g * D.horosphere.baseLift
  have hB_10 : B 1 0 = 0 := conj_baseLift_entry_one_zero g D.horosphere
  have hB_00 : B 0 0 = (spinFactor g D.horosphere : ℂ) := rfl
  have hfactor : g * D.horosphere.baseLift = (g • D.horosphere).baseLift * B := by
    simp [B, mul_assoc]
  rw [hfactor, spinorAct_mul]
  congr 1
  rw [spinorAct_apply, hB_00, hB_10]
  simp

/-- `SL(2, ℂ)`-equivariance of `spinorToHorosphere`. -/
theorem spinorToHorosphere_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (α : {α : ℂ × ℂ // α ≠ 0}) :
    spinorToHorosphere (spinorActNonzero g α) = g • spinorToHorosphere α := by
  calc spinorToHorosphere (spinorActNonzero g α)
      = spinorToHorosphere (spinorActNonzero g (horosphereToSpinor (spinorToHorosphere α))) := by
          rw [horosphereToSpinor_spinorToHorosphere]
    _ = spinorToHorosphere (horosphereToSpinor (g • spinorToHorosphere α)) := by
          rw [horosphereToSpinor_smul]
    _ = g • spinorToHorosphere α := spinorToHorosphere_horosphereToSpinor _

/-! ### Smoothness on the standard two-chart open cover -/

/-- Finite chart coordinate projection `(center_ℂ, scale, decorationDir, inwardSpin)` of a
spin-decorated horosphere, mapping `∞` to `0` on the boundary component. -/
noncomputable def SpinDecoratedHorosphere.finiteChart (D : SpinDecoratedHorosphere) :
    ℂ × ℝ × ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
  (OnePoint.rec 0 id D.horosphere.center, D.horosphere.scale,
    (D.decorationDir : ℂ), (D.inwardSpin : Matrix (Fin 2) (Fin 2) ℂ))

/-- Definitional formula for `SpinDecoratedHorosphere.finiteChart`. -/
theorem SpinDecoratedHorosphere.finiteChart_def (D : SpinDecoratedHorosphere) :
    D.finiteChart =
      (OnePoint.rec 0 id D.horosphere.center, D.horosphere.scale,
        (D.decorationDir : ℂ), (D.inwardSpin : Matrix (Fin 2) (Fin 2) ℂ)) := (rfl)

/-- Explicit smooth expression agreeing with `(spinorToHorosphere α).finiteChart` on the open
chart `{α : ℂ × ℂ | α.2 ≠ 0}`. -/
noncomputable def spinorFiniteChart (α : ℂ × ℂ) :
    ℂ × ℝ × ℂ × Matrix (Fin 2) (Fin 2) ℂ :=
  let u : ℂ := α.2 * ((‖α.2‖ : ℂ)⁻¹)
  (α.1 * α.2⁻¹, (‖α.2‖ ^ 2)⁻¹, Complex.I * star (u ^ 2),
    (su2Rot (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal ![u, star u] *
      (su2Rot (Real.pi / 4) : Matrix (Fin 2) (Fin 2) ℂ))

/-- Agreement of `(spinorToHorosphere α).finiteChart` with `spinorFiniteChart α.1` whenever
`α.1.2 ≠ 0`. -/
theorem finiteChart_spinorToHorosphere_eq_of_snd_ne_zero {α : {α : ℂ × ℂ // α ≠ 0}}
    (h : α.1.2 ≠ 0) :
    (spinorToHorosphere α).finiteChart = spinorFiniteChart α.1 := by
  have hc : (spinorToHorosphere α).horosphere.center = ((α.1.1 / α.1.2 : ℂ) : OnePoint ℂ) := by
    simp [h]
  have hs : (spinorToHorosphere α).horosphere.scale = (‖α.1.2‖ ^ 2)⁻¹ := by simp [h]
  have hu : ((spinorToHorosphere α).spinUnit : ℂ) = α.1.2 * ((‖α.1.2‖ : ℂ)⁻¹) := by
    rw [spinorToHorosphere_spinUnit_of_snd_ne_zero h, div_eq_mul_inv]
  have hdir : ((spinorToHorosphere α).decorationDir : ℂ) =
      Complex.I * star ((α.1.2 * ((‖α.1.2‖ : ℂ)⁻¹)) ^ 2) := by
    rw [SpinDecoratedHorosphere.decorationDir_eq_of_center_coe hc, hu]
  have hin : ((spinorToHorosphere α).inwardSpin : Matrix (Fin 2) (Fin 2) ℂ) =
      (su2Rot (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal ![α.1.2 * ((‖α.1.2‖ : ℂ)⁻¹), star (α.1.2 * ((‖α.1.2‖ : ℂ)⁻¹))] *
        (su2Rot (Real.pi / 4) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [SpinDecoratedHorosphere.inwardSpin_eq_of_center_coe hc, MulMemClass.coe_mul,
      MulMemClass.coe_mul, coe_su2Diag, hu]
  rw [SpinDecoratedHorosphere.finiteChart_def, hc, hs, hdir, hin]
  change (α.1.1 / α.1.2, (‖α.1.2‖ ^ 2)⁻¹, _, _) = spinorFiniteChart α.1
  simp [spinorFiniteChart, div_eq_mul_inv]

/-- Smoothness (`C^∞`) of `spinorFiniteChart` on `{α : ℂ × ℂ | α.2 ≠ 0}`. -/
theorem contDiffOn_spinorFiniteChart :
    ContDiffOn ℝ (⊤ : ℕ∞) spinorFiniteChart {α : ℂ × ℂ | α.2 ≠ 0} := by
  let U : Set (ℂ × ℂ) := {α : ℂ × ℂ | α.2 ≠ 0}
  have hfst : ContDiffOn ℝ (⊤ : ℕ∞) (fun α : ℂ × ℂ ↦ α.1) U :=
    (ContinuousLinearMap.fst ℝ ℂ ℂ).contDiff.contDiffOn
  have hsnd : ContDiffOn ℝ (⊤ : ℕ∞) (fun α : ℂ × ℂ ↦ α.2) U :=
    (ContinuousLinearMap.snd ℝ ℂ ℂ).contDiff.contDiffOn
  have hcenter := hfst.mul (hsnd.inv fun _ hα ↦ hα)
  have hnorm := hsnd.norm ℝ fun _ hα ↦ hα
  have hscale := (hnorm.pow 2).inv fun _ hα ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)
  have hnorm_c := Complex.ofRealCLM.contDiff.comp_contDiffOn hnorm
  have hu :=
    hsnd.mul (hnorm_c.inv fun _ hα ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hα))
  have hstar_u := Complex.conjCLE.contDiff.comp_contDiffOn hu
  have hdir : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun α : ℂ × ℂ ↦ Complex.I * star ((α.2 * (‖α.2‖ : ℂ)⁻¹) ^ 2)) U :=
    contDiffOn_const.mul (Complex.conjCLE.contDiff.comp_contDiffOn (hu.pow 2))
  have hin : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun α : ℂ × ℂ ↦
        (su2Rot (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.diagonal ![α.2 * (‖α.2‖ : ℂ)⁻¹, star (α.2 * (‖α.2‖ : ℂ)⁻¹)] *
          (su2Rot (Real.pi / 4) : Matrix (Fin 2) (Fin 2) ℂ)) U := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun α : ℂ × ℂ ↦ fun i j : Fin 2 ↦
        ((su2Rot (Real.pi / 2) : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.diagonal ![α.2 * (‖α.2‖ : ℂ)⁻¹, star (α.2 * (‖α.2‖ : ℂ)⁻¹)] *
          (su2Rot (Real.pi / 4) : Matrix (Fin 2) (Fin 2) ℂ)) i j) U
    rw [contDiffOn_pi]; refine fun i ↦ contDiffOn_pi.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
        zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add] <;>
      exact ((contDiffOn_const.mul hu).mul contDiffOn_const).add
        ((contDiffOn_const.mul hstar_u).mul contDiffOn_const)
  exact hcenter.prodMk (hscale.prodMk (hdir.prodMk hin))

/-- `ContDiffOn ℝ (⊤ : ℕ∞)` smoothness (`C^∞`) of the finite chart coordinates of
`spinorToHorosphere` on the open set `{α : ℂ × ℂ | α.2 ≠ 0}`. -/
theorem contDiffOn_finiteChart_spinorToHorosphere :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun α : ℂ × ℂ ↦
        if h : α ≠ 0 then (spinorToHorosphere ⟨α, h⟩).finiteChart else 0)
      {α : ℂ × ℂ | α.2 ≠ 0} := by
  refine contDiffOn_spinorFiniteChart.congr fun α hα ↦ ?_
  have hne : α ≠ 0 := fun h0 ↦ hα (congrArg Prod.snd h0)
  rw [dite_eq_left_of_eq_true (eq_true hne), finiteChart_spinorToHorosphere_eq_of_snd_ne_zero hα]

/-- Smoothness (`C^∞`) of the finite chart coordinates of
`rotSL2 (π / 2) • spinorToHorosphere α` on the complementary open chart
`{α : ℂ × ℂ | α.1 ≠ 0}`. -/
theorem contDiffOn_finiteChart_rotSL2_spinorToHorosphere :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun α : ℂ × ℂ ↦
        if h : α ≠ 0 then
          (rotSL2 (Real.pi / 2) • spinorToHorosphere ⟨α, h⟩).finiteChart
        else 0)
      {α : ℂ × ℂ | α.1 ≠ 0} := by
  let rotMap : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (-ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)
  have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun α : ℂ × ℂ ↦ spinorFiniteChart (rotMap α))
      {α : ℂ × ℂ | α.1 ≠ 0} :=
    contDiffOn_spinorFiniteChart.comp rotMap.contDiff.contDiffOn fun α hα ↦ by
      simpa [rotMap] using hα
  refine hcomp.congr fun α hα ↦ ?_
  have hne : α ≠ 0 := fun h0 ↦ hα (congrArg Prod.fst h0)
  rw [dite_eq_left_of_eq_true (eq_true hne), ← spinorToHorosphere_smul]
  have hact : (spinorActNonzero (rotSL2 (Real.pi / 2)) ⟨α, hne⟩).1 = rotMap α := by
    change spinorAct (rotSL2 (Real.pi / 2)) (α.1, α.2) = (-α.2, α.1)
    exact spinorAct_rotSL2_pi_div_two α.1 α.2
  have hsnd : (spinorActNonzero (rotSL2 (Real.pi / 2)) ⟨α, hne⟩).1.2 ≠ 0 := by
    rw [hact]; simpa [rotMap] using hα
  rw [finiteChart_spinorToHorosphere_eq_of_snd_ne_zero hsnd, hact]

/-- Openness of `{α : ℂ × ℂ | α.2 ≠ 0}` in `ℂ × ℂ`. -/
theorem isOpen_spinorChart_snd : IsOpen {α : ℂ × ℂ | α.2 ≠ 0} :=
  isOpen_ne.preimage continuous_snd

/-- Openness of `{α : ℂ × ℂ | α.1 ≠ 0}` in `ℂ × ℂ`. -/
theorem isOpen_spinorChart_fst : IsOpen {α : ℂ × ℂ | α.1 ≠ 0} :=
  isOpen_ne.preimage continuous_fst

/-- The two coordinate charts `{α : ℂ × ℂ | α.2 ≠ 0}` and `{α : ℂ × ℂ | α.1 ≠ 0}` cover
`ℂ × ℂ \ {0}`. -/
theorem spinorChart_union_eq :
    {α : ℂ × ℂ | α.2 ≠ 0} ∪ {α : ℂ × ℂ | α.1 ≠ 0} = {α : ℂ × ℂ | α ≠ 0} := by
  ext α; simp only [Set.mem_union, Set.mem_ofPred_eq, ne_eq, Prod.ext_iff, not_and]; tauto

/-! ### Planar reduction: real horocycles and double spin decorations -/

/-- A spin-decorated horosphere is a planar horocycle when its center lies on `ℝ ∪ {∞}` and its
tangent decoration vector is `Complex.I`. -/
def IsPlanarHorocycle (D : SpinDecoratedHorosphere) : Prop :=
  (D.horosphere.center = ∞ ∨ ∃ x : ℝ, D.horosphere.center = ((x : ℂ) : OnePoint ℂ)) ∧
    (D.decorationDir : ℂ) = Complex.I

/-- Definitional characterization of `IsPlanarHorocycle`. -/
theorem isPlanarHorocycle_def (D : SpinDecoratedHorosphere) :
    IsPlanarHorocycle D ↔
      (D.horosphere.center = ∞ ∨ ∃ x : ℝ, D.horosphere.center = ((x : ℂ) : OnePoint ℂ)) ∧
        (D.decorationDir : ℂ) = Complex.I := Iff.rfl

/-- A spin-decorated horosphere `spinorToHorosphere α` is a planar horocycle if and only if
both components of `α` are real. -/
theorem isPlanarHorocycle_spinorToHorosphere_iff (α : {α : ℂ × ℂ // α ≠ 0}) :
    IsPlanarHorocycle (spinorToHorosphere α) ↔ α.1.1.im = 0 ∧ α.1.2.im = 0 := by
  rw [isPlanarHorocycle_def]
  by_cases hη : α.1.2 = 0
  · have hξ : α.1.1 ≠ 0 := fun h0 ↦ α.2 (Prod.ext h0 hη)
    have hη_im : α.1.2.im = 0 := by simp [hη]
    have hc : (spinorToHorosphere α).horosphere.center = ∞ := by simp [hη]
    have hu := spinorToHorosphere_spinUnit_of_snd_eq_zero hη
    rw [SpinDecoratedHorosphere.decorationDir_eq_of_center_infty hc, hc]
    constructor
    · rintro ⟨-, hdir⟩
      have hsq : ((spinorToHorosphere α).spinUnit : ℂ) ^ 2 = 1 :=
        mul_left_cancel₀ Complex.I_ne_zero (by simpa [mul_one] using hdir)
      have him := (circle_sq_eq_one_iff_im_eq_zero _).mp hsq
      rw [hu] at him
      have hnorm : ‖α.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr hξ
      exact ⟨by simpa [Complex.div_ofReal_im, hnorm] using him, hη_im⟩
    · rintro ⟨hξ_im, -⟩
      refine ⟨Or.inl rfl, ?_⟩
      have him : ((spinorToHorosphere α).spinUnit : ℂ).im = 0 := by
        rw [hu]; simp [Complex.div_ofReal_im, hξ_im]
      rw [(circle_sq_eq_one_iff_im_eq_zero _).mpr him, mul_one]
  · have hc : (spinorToHorosphere α).horosphere.center = ((α.1.1 / α.1.2 : ℂ) : OnePoint ℂ) := by
      simp [hη]
    have hu := spinorToHorosphere_spinUnit_of_snd_ne_zero hη
    rw [SpinDecoratedHorosphere.decorationDir_eq_of_center_coe hc, hc]
    constructor
    · rintro ⟨hc_real, hdir⟩
      have hstar : star (((spinorToHorosphere α).spinUnit : ℂ) ^ 2) = 1 :=
        mul_left_cancel₀ Complex.I_ne_zero (by simpa [mul_one] using hdir)
      have hsq : ((spinorToHorosphere α).spinUnit : ℂ) ^ 2 = 1 := by
        simpa using congrArg star hstar
      have him := (circle_sq_eq_one_iff_im_eq_zero _).mp hsq
      rw [hu] at him
      have hnorm : ‖α.1.2‖ ≠ 0 := norm_ne_zero_iff.mpr hη
      have hη_im : α.1.2.im = 0 := by simpa [Complex.div_ofReal_im, hnorm] using him
      have hdiv_im : (α.1.1 / α.1.2).im = 0 := by
        rcases hc_real with hinf | ⟨x, hx⟩
        · exact absurd hinf (OnePoint.coe_ne_infty _)
        · simp [OnePoint.coe_eq_coe.mp hx]
      have hη_coe : α.1.2 = (α.1.2.re : ℂ) := Complex.ext rfl hη_im
      have hη_re : α.1.2.re ≠ 0 := fun hre ↦ hη (by rw [hη_coe, hre]; simp)
      have hξ_im : α.1.1.im = 0 := by
        rw [hη_coe, Complex.div_ofReal_im, div_eq_zero_iff] at hdiv_im
        exact hdiv_im.resolve_right hη_re
      exact ⟨hξ_im, hη_im⟩
    · rintro ⟨hξ_im, hη_im⟩
      have hξ_coe : α.1.1 = (α.1.1.re : ℂ) := Complex.ext rfl hξ_im
      have hη_coe : α.1.2 = (α.1.2.re : ℂ) := Complex.ext rfl hη_im
      refine ⟨Or.inr ⟨α.1.1.re / α.1.2.re, ?_⟩, ?_⟩
      · congr 1
        rw [hξ_coe, hη_coe, Complex.ofReal_div]
        simp
      · have him : ((spinorToHorosphere α).spinUnit : ℂ).im = 0 := by
          rw [hu]; simp [Complex.div_ofReal_im, hη_im]
        rw [(circle_sq_eq_one_iff_im_eq_zero _).mpr him, star_one, mul_one]

/-- Every horosphere `H` centered on `ℝ ∪ {∞}` admits exactly two planar spin decorations,
namely `D` and `(-1 : SL(2, ℂ)) • D`, with `D ≠ (-1 : SL(2, ℂ)) • D`. -/
theorem exists_two_planar_decorations {H : Horosphere}
    (hc : H.center = ∞ ∨ ∃ x : ℝ, H.center = ((x : ℂ) : OnePoint ℂ)) :
    ∃ D : SpinDecoratedHorosphere,
      D.horosphere = H ∧
      IsPlanarHorocycle D ∧
      D ≠ (-1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) • D ∧
      ∀ E : SpinDecoratedHorosphere,
        E.horosphere = H → IsPlanarHorocycle E →
          E = D ∨ E = (-1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) • D := by
  let D : SpinDecoratedHorosphere := SpinDecoratedHorosphere.ofHorosphereUnit H 1
  have hD_dir : (D.decorationDir : ℂ) = Complex.I := by
    cases h : H.center using OnePoint.rec with
    | infty =>
      rw [SpinDecoratedHorosphere.decorationDir_eq_of_center_infty (by simpa [D] using h)]
      simp [D]
    | coe c =>
      rw [SpinDecoratedHorosphere.decorationDir_eq_of_center_coe (by simpa [D] using h)]
      simp [D]
  have hD_neg_unit : ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) • D).spinUnit = -1 := by
    simp [D, spinFactor_neg]
  have hD_neg_H : ((-1 : Matrix.SpecialLinearGroup (Fin 2) ℂ) • D).horosphere = H := by simp [D]
  refine ⟨D, rfl, ⟨hc, hD_dir⟩, fun heq ↦ ?_, fun E hEH hEp ↦ ?_⟩
  · have hu := congrArg SpinDecoratedHorosphere.spinUnit heq
    rw [SpinDecoratedHorosphere.spinUnit_ofHorosphereUnit, hD_neg_unit] at hu
    have h1 : (1 : ℂ) = -1 := congrArg Subtype.val hu
    norm_num at h1
  · have hE_sq : (E.spinUnit : ℂ) ^ 2 = 1 := by
      cases h : H.center using OnePoint.rec with
      | infty =>
        have hdir := hEp.2
        rw [SpinDecoratedHorosphere.decorationDir_eq_of_center_infty (hEH ▸ h)] at hdir
        exact mul_left_cancel₀ Complex.I_ne_zero (by simpa [mul_one] using hdir)
      | coe c =>
        have hdir := hEp.2
        rw [SpinDecoratedHorosphere.decorationDir_eq_of_center_coe (hEH ▸ h)] at hdir
        have hstar : star ((E.spinUnit : ℂ) ^ 2) = 1 :=
          mul_left_cancel₀ Complex.I_ne_zero (by simpa [mul_one] using hdir)
        simpa using congrArg star hstar
    rcases sq_eq_one_iff.mp hE_sq with hu | hu
    · left; rw [SpinDecoratedHorosphere.eq_iff_horosphere_and_spinUnit]
      exact ⟨hEH, Subtype.ext (by simp [D, hu])⟩
    · right; rw [SpinDecoratedHorosphere.eq_iff_horosphere_and_spinUnit]
      exact ⟨hEH.trans hD_neg_H.symm, Subtype.ext (by simp [hD_neg_unit, hu])⟩

end HyperbolicGeometry.UpperHalfSpace

end
