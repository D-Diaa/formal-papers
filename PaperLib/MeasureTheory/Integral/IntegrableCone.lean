module

public import PaperLib.MeasureTheory.Integral.MeasurableCone
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Integrable Cones, Gelfand--Pettis Cone Integrals, and Their Category

This module develops Gelfand--Pettis cone integration on measurable cones over a measurability
context `MeasureTheory.MeasurabilityBase`, together with the category of integrable cones and
canonical universe-polymorphic instances. All definitions and results are universe-polymorphic and
proved under standard Lean axioms.

## Main declarations

- `MeasureTheory.HasConeIntegral`: weak Gelfand--Pettis cone-integral predicate characterizing an
  element `x : B` whose pairing with every arity-zero measurability test equals the Lebesgue
  integral of the test composed with a measurable path `β`.
- `MeasureTheory.IsIntegrableCone`, `MeasureTheory.IntegrableCone`,
  `MeasureTheory.IntegrableCone.coneIntegral`: measurable cones in which every measurable path
  integrates against every finite measure, together with the canonical integral operator.
- `MeasureTheory.IntegrableConeHom`, `MeasureTheory.instCategoryIntegrableCone`,
  `MeasureTheory.IntegrableCone.forgetToMeasurableCone`: integral-preserving morphisms, the
  category of integrable cones, and its forgetful functor to measurable cones.
- `MeasureTheory.unitIntegrableCone`, `MeasureTheory.zeroIntegrableCone`,
  `MeasureTheory.unitIntegrableCone_coneIntegral_eq`,
  `MeasureTheory.unitIntegrableCone_coneIntegral_const_dirac`: canonical universe-polymorphic
  instances and concrete non-vacuity witnesses.
-/

public section

open CategoryTheory
open Order.PositiveCone
open scoped NNReal ENNReal

namespace MeasureTheory

universe u

/-! ### 1. Gelfand--Pettis Cone Integral Predicate -/

section HasConeIntegralSection
variable {Ctx : MeasurabilityBase.{u}}

/-- An element `x : B` is the Gelfand--Pettis cone integral of `β` against `μ` if every arity-zero
test satisfies `(m default x : ℝ≥0∞) = ∫⁻ r, (m default (β r) : ℝ≥0∞) ∂μ`. -/
def HasConeIntegral (B : MeasurableCone Ctx) {X : Ctx.Obj} (β : MeasurablePath B X)
    (μ : Measure (Ctx.Carrier X)) (x : B) : Prop :=
  ∀ m ∈ B.ms.tests Ctx.zero, (m default x : ℝ≥0∞) = ∫⁻ r, (m default (β r) : ℝ≥0∞) ∂μ

/-- Unfolding identity for `MeasureTheory.HasConeIntegral`. -/
theorem hasConeIntegral_def (B : MeasurableCone Ctx) {X : Ctx.Obj} (β : MeasurablePath B X)
    (μ : Measure (Ctx.Carrier X)) (x : B) :
    HasConeIntegral B β μ x =
      (∀ m ∈ B.ms.tests Ctx.zero, (m default x : ℝ≥0∞) = ∫⁻ r, (m default (β r) : ℝ≥0∞) ∂μ) := by
  rfl

/-- Characterization of `MeasureTheory.HasConeIntegral`. -/
theorem hasConeIntegral_iff {B : MeasurableCone Ctx} {X : Ctx.Obj} {β : MeasurablePath B X}
    {μ : Measure (Ctx.Carrier X)} {x : B} :
    HasConeIntegral B β μ x ↔
      ∀ m ∈ B.ms.tests Ctx.zero, (m default x : ℝ≥0∞) = ∫⁻ r, (m default (β r) : ℝ≥0∞) ∂μ :=
  Iff.rfl

namespace HasConeIntegral

variable {B : MeasurableCone Ctx} {X Y : Ctx.Obj}

/-- Evaluating an arity-zero test on a cone integral equals the Lebesgue integral of the test. -/
theorem apply_eq {β : MeasurablePath B X} {μ : Measure (Ctx.Carrier X)} {x : B}
    (hx : HasConeIntegral B β μ x) {m : Ctx.Carrier Ctx.zero → Order.ConeDual B}
    (hm : m ∈ B.ms.tests Ctx.zero) :
    (m default x : ℝ≥0∞) = ∫⁻ r, (m default (β r) : ℝ≥0∞) ∂μ :=
  hx m hm

/-- Uniqueness of the cone integral, deduced from separation by arity-zero tests. -/
theorem unique {β : MeasurablePath B X} {μ : Measure (Ctx.Carrier X)} {x₁ x₂ : B}
    (h₁ : HasConeIntegral B β μ x₁) (h₂ : HasConeIntegral B β μ x₂) : x₁ = x₂ :=
  B.ms.sep x₁ x₂ fun m hm ↦ ENNReal.coe_inj.mp ((h₁ m hm).trans (h₂ m hm).symm)

/-- Existence of a cone integral implies unique existence. -/
theorem existsUnique {β : MeasurablePath B X} {μ : Measure (Ctx.Carrier X)} {x : B}
    (hx : HasConeIntegral B β μ x) : ∃! y : B, HasConeIntegral B β μ y :=
  ⟨x, hx, fun _ hy ↦ hy.unique hx⟩

/-- Norm bound for the cone integral against a finite measure. -/
theorem coneNorm_le {β : MeasurablePath B X} {μ : Measure (Ctx.Carrier X)}
    [IsFiniteMeasure μ] {x : B} (hx : HasConeIntegral B β μ x) :
    coneNorm x ≤ β.pathNorm * (μ Set.univ).toNNReal := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases B.ms.norm_le_div_add_of_pos hx0 hε with ⟨m, hm, h0, hnorm⟩
    have hb := B.ms.bddAbove_image_unitBall hm default
    have hpos : 0 < Order.coneDualNorm (m default) := Order.coneDualNorm_pos_of_ne_zero hb h0
    have hle_enn :
        (m default x : ℝ≥0∞) ≤
          ((Order.coneDualNorm (m default) * β.pathNorm * (μ Set.univ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      calc
        (m default x : ℝ≥0∞) = ∫⁻ r, (m default (β r) : ℝ≥0∞) ∂μ := hx m hm
        _ ≤ ∫⁻ _, ((Order.coneDualNorm (m default) * β.pathNorm : ℝ≥0) : ℝ≥0∞) ∂μ := by
          refine lintegral_mono fun r ↦ ENNReal.coe_le_coe.mpr ?_
          exact (Order.apply_le_coneDualNorm_mul hb (β r)).trans
            (mul_le_mul_right (β.coneNorm_apply_le_pathNorm r) _)
        _ = ((Order.coneDualNorm (m default) * β.pathNorm : ℝ≥0) : ℝ≥0∞) * μ Set.univ :=
          lintegral_const _
        _ = ((Order.coneDualNorm (m default) * β.pathNorm *
              (μ Set.univ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
          simp [ENNReal.coe_toNNReal (measure_ne_top μ Set.univ)]
    have hle : m default x ≤ Order.coneDualNorm (m default) * β.pathNorm * (μ Set.univ).toNNReal :=
      ENNReal.coe_le_coe.mp hle_enn
    have hdiv : m default x / Order.coneDualNorm (m default) ≤
        β.pathNorm * (μ Set.univ).toNNReal := by
      rw [div_le_iff₀ hpos]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hle
    exact hnorm.trans (add_le_add_left hdiv ε)

/-- Extended nonnegative real norm bound for the cone integral against an arbitrary measure. -/
theorem ennreal_coneNorm_le {β : MeasurablePath B X} {μ : Measure (Ctx.Carrier X)} {x : B}
    (hx : HasConeIntegral B β μ x) :
    (coneNorm x : ℝ≥0∞) ≤ (β.pathNorm : ℝ≥0∞) * μ Set.univ := by
  by_cases hfin : μ Set.univ = ⊤
  · by_cases hβ : β.pathNorm = 0
    · have hzero : x = 0 := by
        refine B.ms.sep x 0 fun m hm ↦ ?_
        have hpt : ∀ r : Ctx.Carrier X, m default (β r) = 0 := fun r ↦ by
          have hc : coneNorm (β r) = 0 :=
            le_antisymm ((β.coneNorm_apply_le_pathNorm r).trans hβ.le) zero_le
          rw [Order.coneNorm_eq_zero_iff.mp hc, (m default).map_zero]
        have hint : (m default x : ℝ≥0∞) = 0 := by rw [hx m hm]; simp [hpt]
        rw [(m default).map_zero]
        exact ENNReal.coe_inj.mp hint
      subst hzero; simp
    · rw [hfin, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hβ)]; exact le_top
  · have : IsFiniteMeasure μ := ⟨Ne.lt_top hfin⟩
    calc
      (coneNorm x : ℝ≥0∞) ≤ ((β.pathNorm * (μ Set.univ).toNNReal : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr hx.coneNorm_le
      _ = (β.pathNorm : ℝ≥0∞) * μ Set.univ := by
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hfin]

/-- Integrating any measurable path against the zero measure yields `0`. -/
theorem zero_measure (B : MeasurableCone Ctx) {X : Ctx.Obj} (β : MeasurablePath B X) :
    HasConeIntegral B β (0 : Measure (Ctx.Carrier X)) 0 := by
  intro _ _; simp

/-- Integrating a constant path at `x` against a finite measure `μ` yields
`(μ Set.univ).toNNReal • x`. -/
theorem const (B : MeasurableCone Ctx) (X : Ctx.Obj) (x : B) (μ : Measure (Ctx.Carrier X))
    [IsFiniteMeasure μ] :
    HasConeIntegral B (MeasurablePath.const B X x) μ ((μ Set.univ).toNNReal • x) := by
  intro m _
  simp only [MeasurablePath.const_apply, lintegral_const]
  rw [(m default).map_smul, smul_eq_mul, ENNReal.coe_mul,
    ENNReal.coe_toNNReal (measure_ne_top μ Set.univ), mul_comm]

/-- Integrating a measurable path against the Dirac measure at `r` evaluates the path at `r`. -/
theorem dirac (B : MeasurableCone Ctx) {X : Ctx.Obj} (β : MeasurablePath B X)
    (r : Ctx.Carrier X) :
    HasConeIntegral B β (Measure.dirac r) (β r) := fun _ hm ↦
  (lintegral_dirac' r ((β.measurable_test_comp hm).coe_nnreal_ennreal)).symm

/-- Pointwise addition of measurable paths preserves cone integrals. -/
theorem add {β₁ β₂ : MeasurablePath B X} {μ : Measure (Ctx.Carrier X)} {x₁ x₂ : B}
    (h₁ : HasConeIntegral B β₁ μ x₁) (h₂ : HasConeIntegral B β₂ μ x₂) :
    HasConeIntegral B ⟨fun r ↦ β₁ r + β₂ r, β₁.isMeasurablePath.add β₂.isMeasurablePath⟩
      μ (x₁ + x₂) := by
  intro m hm
  change (m default (x₁ + x₂) : ℝ≥0∞) = ∫⁻ r, (m default (β₁ r + β₂ r) : ℝ≥0∞) ∂μ
  calc
    (m default (x₁ + x₂) : ℝ≥0∞) = (m default x₁ : ℝ≥0∞) + (m default x₂ : ℝ≥0∞) := by
      rw [(m default).map_add, ENNReal.coe_add]
    _ = (∫⁻ r, (m default (β₁ r) : ℝ≥0∞) ∂μ) + (∫⁻ r, (m default (β₂ r) : ℝ≥0∞) ∂μ) := by
      rw [h₁ m hm, h₂ m hm]
    _ = ∫⁻ r, ((m default (β₁ r) : ℝ≥0∞) + (m default (β₂ r) : ℝ≥0∞)) ∂μ :=
      (lintegral_add_left ((β₁.measurable_test_comp hm).coe_nnreal_ennreal) _).symm
    _ = ∫⁻ r, (m default (β₁ r + β₂ r) : ℝ≥0∞) ∂μ :=
      lintegral_congr fun r ↦ by rw [(m default).map_add, ENNReal.coe_add]

/-- Pointwise `ℝ≥0`-scaling of measurable paths preserves cone integrals. -/
theorem smul {β : MeasurablePath B X} {μ : Measure (Ctx.Carrier X)} {x : B}
    (a : ℝ≥0) (hx : HasConeIntegral B β μ x) :
    HasConeIntegral B ⟨fun r ↦ a • β r, β.isMeasurablePath.smul a⟩ μ (a • x) := by
  intro m hm
  change (m default (a • x) : ℝ≥0∞) = ∫⁻ r, (m default (a • β r) : ℝ≥0∞) ∂μ
  calc
    (m default (a • x) : ℝ≥0∞) = (a : ℝ≥0∞) * (m default x : ℝ≥0∞) := by
      rw [(m default).map_smul, smul_eq_mul, ENNReal.coe_mul]
    _ = (a : ℝ≥0∞) * ∫⁻ r, (m default (β r) : ℝ≥0∞) ∂μ := by rw [hx m hm]
    _ = ∫⁻ r, (a : ℝ≥0∞) * (m default (β r) : ℝ≥0∞) ∂μ :=
      (lintegral_const_mul _ ((β.measurable_test_comp hm).coe_nnreal_ennreal)).symm
    _ = ∫⁻ r, (m default (a • β r) : ℝ≥0∞) ∂μ :=
      lintegral_congr fun r ↦ by rw [(m default).map_smul, smul_eq_mul, ENNReal.coe_mul]

/-- Cone integrals are additive in the integrating measure. -/
theorem add_measure {β : MeasurablePath B X} {μ₁ μ₂ : Measure (Ctx.Carrier X)} {x₁ x₂ : B}
    (h₁ : HasConeIntegral B β μ₁ x₁) (h₂ : HasConeIntegral B β μ₂ x₂) :
    HasConeIntegral B β (μ₁ + μ₂) (x₁ + x₂) := fun m hm ↦ by
  rw [(m default).map_add, ENNReal.coe_add, h₁ m hm, h₂ m hm, lintegral_add_measure]

/-- Cone integrals are positively homogeneous in the integrating measure. -/
theorem smul_measure {β : MeasurablePath B X} {μ : Measure (Ctx.Carrier X)} {x : B}
    (a : ℝ≥0) (hx : HasConeIntegral B β μ x) :
    HasConeIntegral B β ((a : ℝ≥0∞) • μ) (a • x) := fun m hm ↦ by
  rw [(m default).map_smul, smul_eq_mul, ENNReal.coe_mul, hx m hm, lintegral_smul_measure,
    smul_eq_mul]

/-- Change-of-variables formula for cone integrals under pushforward measures. -/
theorem map {β : MeasurablePath B X} {φ : Ctx.Carrier Y → Ctx.Carrier X} (hφ : Measurable φ)
    {ν : Measure (Ctx.Carrier Y)} {x : B}
    (hx : HasConeIntegral B (β.precomp φ hφ) ν x) :
    HasConeIntegral B β (Measure.map φ ν) x := fun m hm ↦ by
  rw [lintegral_map ((β.measurable_test_comp hm).coe_nnreal_ennreal) hφ]
  exact hx m hm

end HasConeIntegral

end HasConeIntegralSection

/-! ### 2. Integrability Predicate and Bundled Integrable Cones -/

section IntegrableConeSection
variable {Ctx : MeasurabilityBase.{u}}

/-- A measurable cone `B` is integrable if every measurable path into `B` admits a cone integral
with respect to every finite measure. -/
def IsIntegrableCone (B : MeasurableCone Ctx) : Prop :=
  ∀ (X : Ctx.Obj) (β : MeasurablePath B X) (μ : Measure (Ctx.Carrier X)),
    [IsFiniteMeasure μ] → ∃ x : B, HasConeIntegral B β μ x

/-- Unfolding identity for `MeasureTheory.IsIntegrableCone`. -/
theorem isIntegrableCone_def (B : MeasurableCone Ctx) :
    IsIntegrableCone B =
      (∀ (X : Ctx.Obj) (β : MeasurablePath B X) (μ : Measure (Ctx.Carrier X)),
        [IsFiniteMeasure μ] → ∃ x : B, HasConeIntegral B β μ x) := by
  rfl

/-- Characterization of `MeasureTheory.IsIntegrableCone`. -/
theorem isIntegrableCone_iff {B : MeasurableCone Ctx} :
    IsIntegrableCone B ↔
      ∀ (X : Ctx.Obj) (β : MeasurablePath B X) (μ : Measure (Ctx.Carrier X)),
        [IsFiniteMeasure μ] → ∃ x : B, HasConeIntegral B β μ x :=
  Iff.rfl

/-- A bundled integrable cone over a measurability context `Ctx`. -/
structure IntegrableCone (Ctx : MeasurabilityBase.{u}) : Type (u + 1) extends
    MeasurableCone Ctx where
  /-- Every measurable path integrates against every finite measure. -/
  isIntegrable : IsIntegrableCone toMeasurableCone

/-- Coercion from an `IntegrableCone` to its underlying carrier type. -/
instance instCoeSortIntegrableCone (Ctx : MeasurabilityBase.{u}) :
    CoeSort (IntegrableCone Ctx) (Type u) :=
  ⟨fun B ↦ B.carrier⟩

/-- The `Order.PositiveCone` instance on the carrier of an `IntegrableCone`. -/
instance instPositiveConeIntegrableCone (B : IntegrableCone Ctx) : Order.PositiveCone B := B.cone

namespace IntegrableCone

/-- Construct a bundled `IntegrableCone` from a measurable cone and an integrability proof. -/
@[expose] def of (B : MeasurableCone Ctx) (hB : IsIntegrableCone B) : IntegrableCone Ctx := ⟨B, hB⟩

/-- Unfolding identity for `IntegrableCone.of`. -/
theorem of_def (B : MeasurableCone Ctx) (hB : IsIntegrableCone B) :
    IntegrableCone.of B hB = ⟨B, hB⟩ := rfl

/-- The underlying type of `IntegrableCone.of B hB` is `B`. -/
@[simp] theorem coe_of (B : MeasurableCone Ctx) (hB : IsIntegrableCone B) :
    (IntegrableCone.of B hB : Type u) = B := rfl

/-- The underlying `MeasurableCone` of `IntegrableCone.of B hB` is `B`. -/
@[simp] theorem toMeasurableCone_of (B : MeasurableCone Ctx) (hB : IsIntegrableCone B) :
    (IntegrableCone.of B hB).toMeasurableCone = B := rfl

section IntegralApi
variable (B : IntegrableCone Ctx)

/-- The unique cone integral of a measurable path `β` against a finite measure `μ` in `B`. -/
noncomputable def coneIntegral {X : Ctx.Obj} (β : MeasurablePath B.toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] : B :=
  Classical.choose ((isIntegrableCone_iff.mp B.isIntegrable) X β μ)

/-- Unfolding identity for `IntegrableCone.coneIntegral`. -/
theorem coneIntegral_def {X : Ctx.Obj} (β : MeasurablePath B.toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    B.coneIntegral β μ = Classical.choose ((isIntegrableCone_iff.mp B.isIntegrable) X β μ) := by
  rfl

/-- `B.coneIntegral β μ` satisfies the defining `HasConeIntegral` predicate. -/
theorem hasConeIntegral_coneIntegral {X : Ctx.Obj} (β : MeasurablePath B.toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    HasConeIntegral B.toMeasurableCone β μ (B.coneIntegral β μ) :=
  Classical.choose_spec ((isIntegrableCone_iff.mp B.isIntegrable) X β μ)

/-- Any element satisfying `HasConeIntegral` equals `B.coneIntegral β μ`. -/
theorem coneIntegral_eq_of_hasConeIntegral {X : Ctx.Obj}
    {β : MeasurablePath B.toMeasurableCone X} {μ : Measure (Ctx.Carrier X)}
    [IsFiniteMeasure μ] {x : B} (hx : HasConeIntegral B.toMeasurableCone β μ x) :
    B.coneIntegral β μ = x :=
  (B.hasConeIntegral_coneIntegral β μ).unique hx

/-- Evaluating an arity-zero test on `B.coneIntegral β μ` gives the Lebesgue integral of `m ∘ β`. -/
theorem test_coneIntegral {X : Ctx.Obj} (β : MeasurablePath B.toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ]
    {m : Ctx.Carrier Ctx.zero → Order.ConeDual B.toMeasurableCone}
    (hm : m ∈ B.ms.tests Ctx.zero) :
    (m default (B.coneIntegral β μ) : ℝ≥0∞) = ∫⁻ r, (m default (β r) : ℝ≥0∞) ∂μ :=
  (B.hasConeIntegral_coneIntegral β μ).apply_eq hm

/-- Norm bound for `IntegrableCone.coneIntegral`. -/
theorem coneNorm_coneIntegral_le {X : Ctx.Obj} (β : MeasurablePath B.toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    coneNorm (B.coneIntegral β μ) ≤ β.pathNorm * (μ Set.univ).toNNReal :=
  (B.hasConeIntegral_coneIntegral β μ).coneNorm_le

/-- The cone integral against the zero measure is `0`. -/
@[simp] theorem coneIntegral_zero_measure {X : Ctx.Obj} (β : MeasurablePath B.toMeasurableCone X) :
    B.coneIntegral β (0 : Measure (Ctx.Carrier X)) = 0 :=
  B.coneIntegral_eq_of_hasConeIntegral (HasConeIntegral.zero_measure B.toMeasurableCone β)

/-- The cone integral of a constant path at `x` against `μ` is `(μ Set.univ).toNNReal • x`. -/
@[simp] theorem coneIntegral_const (X : Ctx.Obj) (x : B) (μ : Measure (Ctx.Carrier X))
    [IsFiniteMeasure μ] :
    B.coneIntegral (MeasurablePath.const B.toMeasurableCone X x) μ = (μ Set.univ).toNNReal • x :=
  B.coneIntegral_eq_of_hasConeIntegral (HasConeIntegral.const B.toMeasurableCone X x μ)

/-- The cone integral against a Dirac measure evaluates the path at the atom. -/
@[simp] theorem coneIntegral_dirac {X : Ctx.Obj} (β : MeasurablePath B.toMeasurableCone X)
    (r : Ctx.Carrier X) :
    B.coneIntegral β (Measure.dirac r) = β r :=
  B.coneIntegral_eq_of_hasConeIntegral (HasConeIntegral.dirac B.toMeasurableCone β r)

/-- Cone integration is additive in the measurable path. -/
theorem coneIntegral_add {X : Ctx.Obj} (β₁ β₂ : MeasurablePath B.toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    B.coneIntegral ⟨fun r ↦ β₁ r + β₂ r, β₁.isMeasurablePath.add β₂.isMeasurablePath⟩ μ =
      B.coneIntegral β₁ μ + B.coneIntegral β₂ μ :=
  B.coneIntegral_eq_of_hasConeIntegral
    ((B.hasConeIntegral_coneIntegral β₁ μ).add (B.hasConeIntegral_coneIntegral β₂ μ))

/-- Cone integration is positively homogeneous in the measurable path. -/
theorem coneIntegral_smul {X : Ctx.Obj} (a : ℝ≥0) (β : MeasurablePath B.toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    B.coneIntegral ⟨fun r ↦ a • β r, β.isMeasurablePath.smul a⟩ μ = a • B.coneIntegral β μ :=
  B.coneIntegral_eq_of_hasConeIntegral ((B.hasConeIntegral_coneIntegral β μ).smul a)

/-- Cone integration is additive in the finite measure. -/
theorem coneIntegral_add_measure {X : Ctx.Obj} (β : MeasurablePath B.toMeasurableCone X)
    (μ₁ μ₂ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    B.coneIntegral β (μ₁ + μ₂) = B.coneIntegral β μ₁ + B.coneIntegral β μ₂ :=
  B.coneIntegral_eq_of_hasConeIntegral
    ((B.hasConeIntegral_coneIntegral β μ₁).add_measure (B.hasConeIntegral_coneIntegral β μ₂))

/-- Cone integration is positively homogeneous in the finite measure. -/
theorem coneIntegral_smul_measure {X : Ctx.Obj} (a : ℝ≥0) (β : MeasurablePath B.toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    B.coneIntegral β (a • μ) = a • B.coneIntegral β μ :=
  B.coneIntegral_eq_of_hasConeIntegral
    (by
      have h : a • μ = (a : ℝ≥0∞) • μ := rfl
      rw [h]
      exact (B.hasConeIntegral_coneIntegral β μ).smul_measure a)

/-- Change-of-variables formula for `IntegrableCone.coneIntegral` under pushforward measures. -/
theorem coneIntegral_map {X Y : Ctx.Obj} (β : MeasurablePath B.toMeasurableCone X)
    (φ : Ctx.Carrier Y → Ctx.Carrier X) (hφ : Measurable φ) (ν : Measure (Ctx.Carrier Y))
    [IsFiniteMeasure ν] :
    B.coneIntegral β (Measure.map φ ν) = B.coneIntegral (β.precomp φ hφ) ν :=
  B.coneIntegral_eq_of_hasConeIntegral
    ((B.hasConeIntegral_coneIntegral (β.precomp φ hφ) ν).map hφ)

end IntegralApi

end IntegrableCone

end IntegrableConeSection

/-! ### 3. Morphisms and Category of Integrable Cones -/

/-- A morphism of integrable cones is a morphism of underlying measurable cones that commutes with
cone integration against every finite measure. -/
structure IntegrableConeHom {Ctx : MeasurabilityBase.{u}} (B C : IntegrableCone Ctx)
    extends MeasurableConeHom B.toMeasurableCone C.toMeasurableCone where
  /-- Post-composition commutes with cone integration against finite measures. -/
  map_coneIntegral' :
    ∀ (X : Ctx.Obj) (β : MeasurablePath B.toMeasurableCone X) (μ : Measure (Ctx.Carrier X))
      [IsFiniteMeasure μ],
      toFun (B.coneIntegral β μ) = C.coneIntegral (toMeasurableConeHom.mapPath β) μ

/-- `FunLike` instance for `MeasureTheory.IntegrableConeHom`. -/
instance instFunLikeIntegrableConeHom {Ctx : MeasurabilityBase.{u}}
    {B C : IntegrableCone Ctx} : FunLike (IntegrableConeHom B C) B C where
  coe f := f.toMeasurableConeHom.toConeHom.toConeLinearMap.toFun
  coe_injective f g h := by
    cases f with
    | mk f' hf =>
      cases g with
      | mk g' hg =>
        have hfg : f' = g' := DFunLike.coe_injective h
        subst hfg; rfl

namespace IntegrableConeHom

section Basic
variable {Ctx : MeasurabilityBase.{u}} {B C D : IntegrableCone Ctx}

/-- Extensionality for `MeasureTheory.IntegrableConeHom`. -/
@[ext] theorem ext {f g : IntegrableConeHom B C} (h : ∀ x : B, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion through `toMeasurableConeHom` agrees with direct coercion. -/
@[simp] theorem coe_toMeasurableConeHom (f : IntegrableConeHom B C) :
    (f.toMeasurableConeHom : B → C) = f := rfl

/-- Evaluation of a constructed `MeasureTheory.IntegrableConeHom`. -/
@[simp] theorem coe_mk (f : MeasurableConeHom B.toMeasurableCone C.toMeasurableCone)
    (hint : ∀ (X : Ctx.Obj) (β : MeasurablePath B.toMeasurableCone X)
      (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ],
      f (B.coneIntegral β μ) = C.coneIntegral (f.mapPath β) μ) :
    ((⟨f, hint⟩ : IntegrableConeHom B C) : B → C) = f := rfl

/-- An integrable cone morphism preserves `0`. -/
@[simp] theorem map_zero (f : IntegrableConeHom B C) : f 0 = 0 := f.toMeasurableConeHom.map_zero

/-- An integrable cone morphism preserves addition. -/
@[simp] theorem map_add (f : IntegrableConeHom B C) (x y : B) : f (x + y) = f x + f y :=
  f.toMeasurableConeHom.map_add x y

/-- An integrable cone morphism preserves `ℝ≥0`-scalar multiplication. -/
@[simp] theorem map_smul (f : IntegrableConeHom B C) (a : ℝ≥0) (x : B) : f (a • x) = a • f x :=
  f.toMeasurableConeHom.map_smul a x

/-- Every `MeasureTheory.IntegrableConeHom` is $\omega$-continuous. -/
theorem omegaContinuous (f : IntegrableConeHom B C) : Order.IsOmegaContinuous f :=
  f.toMeasurableConeHom.omegaContinuous

/-- Every `MeasureTheory.IntegrableConeHom` is monotone. -/
theorem monotone (f : IntegrableConeHom B C) : Monotone f := f.toMeasurableConeHom.monotone

/-- Every `MeasureTheory.IntegrableConeHom` is norm-contractive. -/
theorem coneNorm_le (f : IntegrableConeHom B C) (x : B) : coneNorm (f x) ≤ coneNorm x :=
  f.toMeasurableConeHom.coneNorm_le x

/-- Every `MeasureTheory.IntegrableConeHom` preserves measurable paths. -/
theorem map_isMeasurablePath (f : IntegrableConeHom B C) {X : Ctx.Obj}
    {γ : Ctx.Carrier X → B} (hγ : IsMeasurablePath B.toMeasurableCone X γ) :
    IsMeasurablePath C.toMeasurableCone X (f ∘ γ) :=
  f.toMeasurableConeHom.map_isMeasurablePath hγ

/-- Every `MeasureTheory.IntegrableConeHom` commutes with `IntegrableCone.coneIntegral`. -/
theorem map_coneIntegral (f : IntegrableConeHom B C) {X : Ctx.Obj}
    (β : MeasurablePath B.toMeasurableCone X) (μ : Measure (Ctx.Carrier X))
    [IsFiniteMeasure μ] :
    f (B.coneIntegral β μ) = C.coneIntegral (f.toMeasurableConeHom.mapPath β) μ :=
  f.map_coneIntegral' X β μ

/-- Every `MeasureTheory.IntegrableConeHom` preserves `HasConeIntegral` for finite measures. -/
theorem map_hasConeIntegral (f : IntegrableConeHom B C) {X : Ctx.Obj}
    {β : MeasurablePath B.toMeasurableCone X} {μ : Measure (Ctx.Carrier X)}
    [IsFiniteMeasure μ] {x : B} (hx : HasConeIntegral B.toMeasurableCone β μ x) :
    HasConeIntegral C.toMeasurableCone (f.toMeasurableConeHom.mapPath β) μ (f x) := by
  rw [← B.coneIntegral_eq_of_hasConeIntegral hx, f.map_coneIntegral β μ]
  exact C.hasConeIntegral_coneIntegral (f.toMeasurableConeHom.mapPath β) μ

end Basic

/-- The identity morphism on an integrable cone `B`. -/
@[expose] def id {Ctx : MeasurabilityBase.{u}} (B : IntegrableCone Ctx) :
    IntegrableConeHom B B where
  toMeasurableConeHom := MeasurableConeHom.id B.toMeasurableCone
  map_coneIntegral' _ β _ _ := by
    have hpath : (MeasurableConeHom.id B.toMeasurableCone).mapPath β = β :=
      MeasurablePath.ext fun _ ↦ rfl
    rw [hpath]; rfl

/-- Unfolding identity for `IntegrableConeHom.id`. -/
theorem id_def {Ctx : MeasurabilityBase.{u}} (B : IntegrableCone Ctx) :
    (IntegrableConeHom.id B).toMeasurableConeHom = MeasurableConeHom.id B.toMeasurableCone := rfl

section Comp
variable {Ctx : MeasurabilityBase.{u}} {B C D E : IntegrableCone Ctx}

/-- Evaluation of `IntegrableConeHom.id`. -/
@[simp] theorem id_apply (x : B) : IntegrableConeHom.id B x = x := rfl

/-- Composition of morphisms of integrable cones. -/
@[expose] def comp (g : IntegrableConeHom C D) (f : IntegrableConeHom B C) :
    IntegrableConeHom B D where
  toMeasurableConeHom := g.toMeasurableConeHom.comp f.toMeasurableConeHom
  map_coneIntegral' _ β μ _ := by
    have hpath :
        (g.toMeasurableConeHom.comp f.toMeasurableConeHom).mapPath β =
          g.toMeasurableConeHom.mapPath (f.toMeasurableConeHom.mapPath β) :=
      MeasurablePath.ext fun _ ↦ rfl
    change g (f (B.coneIntegral β μ)) =
      D.coneIntegral ((g.toMeasurableConeHom.comp f.toMeasurableConeHom).mapPath β) μ
    rw [hpath, f.map_coneIntegral β μ, g.map_coneIntegral (f.toMeasurableConeHom.mapPath β) μ]

/-- Unfolding identity for `IntegrableConeHom.comp`. -/
theorem comp_def (g : IntegrableConeHom C D) (f : IntegrableConeHom B C) :
    (g.comp f).toMeasurableConeHom = g.toMeasurableConeHom.comp f.toMeasurableConeHom := rfl

/-- Evaluation of `IntegrableConeHom.comp`. -/
@[simp] theorem comp_apply (g : IntegrableConeHom C D) (f : IntegrableConeHom B C) (x : B) :
    g.comp f x = g (f x) := rfl

/-- Composing with `id` on the right is the identity. -/
@[simp] theorem comp_id (f : IntegrableConeHom B C) :
    f.comp (IntegrableConeHom.id B) = f := by ext x; rfl

/-- Composing with `id` on the left is the identity. -/
@[simp] theorem id_comp (f : IntegrableConeHom B C) :
    (IntegrableConeHom.id C).comp f = f := by ext x; rfl

/-- Composition of `MeasureTheory.IntegrableConeHom`s is associative. -/
theorem comp_assoc (h : IntegrableConeHom D E) (g : IntegrableConeHom C D)
    (f : IntegrableConeHom B C) : (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl

end Comp

/-- The zero morphism between integrable cones. -/
@[expose] def zero {Ctx : MeasurabilityBase.{u}} (B C : IntegrableCone Ctx) :
    IntegrableConeHom B C where
  toMeasurableConeHom := MeasurableConeHom.zero B.toMeasurableCone C.toMeasurableCone
  map_coneIntegral' X β μ _ := by
    have hpath :
        (MeasurableConeHom.zero B.toMeasurableCone C.toMeasurableCone).mapPath β =
          MeasurablePath.const C.toMeasurableCone X 0 :=
      MeasurablePath.ext fun _ ↦ rfl
    change (0 : C) =
      C.coneIntegral ((MeasurableConeHom.zero B.toMeasurableCone C.toMeasurableCone).mapPath β) μ
    rw [hpath, C.coneIntegral_const, smul_zero]

/-- Unfolding identity for `IntegrableConeHom.zero`. -/
theorem zero_def {Ctx : MeasurabilityBase.{u}} (B C : IntegrableCone Ctx) :
    (IntegrableConeHom.zero B C).toMeasurableConeHom =
      MeasurableConeHom.zero B.toMeasurableCone C.toMeasurableCone := rfl

section ZeroApi
variable {Ctx : MeasurabilityBase.{u}} {B C : IntegrableCone Ctx}

/-- Evaluation of `IntegrableConeHom.zero`. -/
@[simp] theorem zero_apply (x : B) : IntegrableConeHom.zero B C x = 0 := rfl

/-- `Zero` instance on `MeasureTheory.IntegrableConeHom`. -/
instance instZero : Zero (IntegrableConeHom B C) := ⟨IntegrableConeHom.zero B C⟩

/-- Evaluation of `0 : IntegrableConeHom B C`. -/
@[simp] theorem zero_coe_apply (x : B) : (0 : IntegrableConeHom B C) x = 0 := rfl

end ZeroApi

end IntegrableConeHom

/-- Category structure on `IntegrableCone Ctx` with `IntegrableConeHom` as morphisms. -/
instance instCategoryIntegrableCone (Ctx : MeasurabilityBase.{u}) :
    Category.{u} (IntegrableCone Ctx) where
  Hom B C := IntegrableConeHom B C
  id B := IntegrableConeHom.id B
  comp f g := g.comp f
  id_comp _ := IntegrableConeHom.comp_id _
  comp_id _ := IntegrableConeHom.id_comp _
  assoc _ _ _ := (IntegrableConeHom.comp_assoc _ _ _).symm

namespace IntegrableCone

variable {Ctx : MeasurabilityBase.{u}}

/-- Evaluation of the identity morphism in `IntegrableCone Ctx`. -/
@[simp] theorem id_coe_apply (B : IntegrableCone Ctx) (x : B) :
    DFunLike.coe (F := IntegrableConeHom B B) (𝟙 B) x = x := rfl

/-- Evaluation of a composite morphism in `IntegrableCone Ctx`. -/
@[simp] theorem comp_coe_apply {B C D : IntegrableCone Ctx} (f : B ⟶ C) (g : C ⟶ D) (x : B) :
    DFunLike.coe (F := IntegrableConeHom B D) (f ≫ g) x =
      DFunLike.coe (F := IntegrableConeHom C D) g
        (DFunLike.coe (F := IntegrableConeHom B C) f x) := rfl

/-- Pointwise extensionality for morphisms in `IntegrableCone Ctx`. -/
theorem hom_ext {B C : IntegrableCone Ctx} {f g : B ⟶ C}
    (h : ∀ x : B,
      DFunLike.coe (F := IntegrableConeHom B C) f x =
        DFunLike.coe (F := IntegrableConeHom B C) g x) : f = g :=
  IntegrableConeHom.ext h

/-- The forgetful functor from integrable cones to measurable cones over `Ctx`. -/
@[expose] def forgetToMeasurableCone (Ctx : MeasurabilityBase.{u}) :
    IntegrableCone Ctx ⥤ MeasurableCone Ctx where
  obj B := B.toMeasurableCone
  map f := f.toMeasurableConeHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Unfolding identity for `IntegrableCone.forgetToMeasurableCone`. -/
theorem forgetToMeasurableCone_def (Ctx : MeasurabilityBase.{u}) :
    forgetToMeasurableCone Ctx =
      { obj := fun B ↦ B.toMeasurableCone
        map := fun f ↦ f.toMeasurableConeHom
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl } := rfl

/-- Action of `IntegrableCone.forgetToMeasurableCone` on objects. -/
@[simp] theorem forgetToMeasurableCone_obj (Ctx : MeasurabilityBase.{u}) (B : IntegrableCone Ctx) :
    (forgetToMeasurableCone Ctx).obj B = B.toMeasurableCone := rfl

/-- Action of `IntegrableCone.forgetToMeasurableCone` on morphisms. -/
@[simp] theorem forgetToMeasurableCone_map {B C : IntegrableCone Ctx} (f : B ⟶ C) :
    (forgetToMeasurableCone Ctx).map f = f.toMeasurableConeHom := rfl

end IntegrableCone

/-! ### 4. Canonical Universe-Polymorphic Instances and Non-Vacuity Witnesses -/

private theorem unitMeasurableCone_lintegral_ne_top {Ctx : MeasurabilityBase.{u}} {X : Ctx.Obj}
    (β : MeasurablePath (unitMeasurableCone Ctx) X) (μ : Measure (Ctx.Carrier X))
    [IsFiniteMeasure μ] :
    (∫⁻ r, ((β r).down : ℝ≥0∞) ∂μ) ≠ ⊤ := by
  have hle : (∫⁻ r, ((β r).down : ℝ≥0∞) ∂μ) ≤ (β.pathNorm : ℝ≥0∞) * μ Set.univ := by
    calc
      ∫⁻ r, ((β r).down : ℝ≥0∞) ∂μ ≤ ∫⁻ _, (β.pathNorm : ℝ≥0∞) ∂μ :=
        lintegral_mono fun r ↦ ENNReal.coe_le_coe.mpr (β.coneNorm_apply_le_pathNorm r)
      _ = (β.pathNorm : ℝ≥0∞) * μ Set.univ := lintegral_const _
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ Set.univ)) hle

private theorem hasConeIntegral_unitMeasurableCone (Ctx : MeasurabilityBase.{u}) {X : Ctx.Obj}
    (β : MeasurablePath (unitMeasurableCone Ctx) X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    HasConeIntegral (unitMeasurableCone Ctx) β μ
      (Order.ULiftCone.up (∫⁻ r, ((β r).down : ℝ≥0∞) ∂μ).toNNReal) := by
  intro m hm
  change m ∈ (unitMeasurabilityStructure Ctx).tests Ctx.zero at hm
  rw [unitMeasurabilityStructure_tests] at hm
  rcases Set.mem_singleton_iff.mp hm with rfl
  change ((uliftNNRealEval.{u}
      (Order.ULiftCone.up (∫⁻ r, ((β r).down : ℝ≥0∞) ∂μ).toNNReal) : ℝ≥0) : ℝ≥0∞) =
    ∫⁻ r, ((uliftNNRealEval.{u} (β r) : ℝ≥0) : ℝ≥0∞) ∂μ
  rw [uliftNNRealEval_apply, ENNReal.coe_toNNReal (unitMeasurableCone_lintegral_ne_top β μ)]
  exact lintegral_congr fun r ↦ congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (uliftNNRealEval_apply (β r)).symm

/-- The unit measurable cone `MeasureTheory.unitMeasurableCone Ctx` is integrable. -/
theorem isIntegrableCone_unitMeasurableCone (Ctx : MeasurabilityBase.{u}) :
    IsIntegrableCone (unitMeasurableCone Ctx) := fun _ β μ _ ↦
  ⟨_, hasConeIntegral_unitMeasurableCone Ctx β μ⟩

/-- The canonical unit integrable cone on `Order.ULiftCone.{u} ℝ≥0` over `Ctx`. -/
@[expose] def unitIntegrableCone (Ctx : MeasurabilityBase.{u}) : IntegrableCone Ctx :=
  IntegrableCone.of (unitMeasurableCone Ctx) (isIntegrableCone_unitMeasurableCone Ctx)

/-- Unfolding identity for `MeasureTheory.unitIntegrableCone`. -/
theorem unitIntegrableCone_def (Ctx : MeasurabilityBase.{u}) :
    unitIntegrableCone Ctx =
      IntegrableCone.of (unitMeasurableCone Ctx) (isIntegrableCone_unitMeasurableCone Ctx) := rfl

/-- The underlying type of `MeasureTheory.unitIntegrableCone Ctx` is `Order.ULiftCone.{u} ℝ≥0`. -/
@[simp] theorem unitIntegrableCone_carrier (Ctx : MeasurabilityBase.{u}) :
    (unitIntegrableCone Ctx : Type u) = Order.ULiftCone.{u} ℝ≥0 := rfl

/-- The underlying measurable cone of `MeasureTheory.unitIntegrableCone Ctx`. -/
@[simp] theorem unitIntegrableCone_toMeasurableCone (Ctx : MeasurabilityBase.{u}) :
    (unitIntegrableCone Ctx).toMeasurableCone = unitMeasurableCone Ctx := rfl

/-- The zero measurable cone `MeasureTheory.zeroMeasurableCone Ctx` is integrable. -/
theorem isIntegrableCone_zeroMeasurableCone (Ctx : MeasurabilityBase.{u}) :
    IsIntegrableCone (zeroMeasurableCone Ctx) := by
  intro _ _ _ _
  refine ⟨0, fun m hm ↦ ?_⟩
  change m ∈ (zeroMeasurabilityStructure Ctx).tests Ctx.zero at hm
  rw [zeroMeasurabilityStructure_tests] at hm
  exact False.elim hm

/-- The canonical zero integrable cone on `Order.ZeroCone.{u}` over `Ctx`. -/
@[expose] def zeroIntegrableCone (Ctx : MeasurabilityBase.{u}) : IntegrableCone Ctx :=
  IntegrableCone.of (zeroMeasurableCone Ctx) (isIntegrableCone_zeroMeasurableCone Ctx)

/-- Unfolding identity for `MeasureTheory.zeroIntegrableCone`. -/
theorem zeroIntegrableCone_def (Ctx : MeasurabilityBase.{u}) :
    zeroIntegrableCone Ctx =
      IntegrableCone.of (zeroMeasurableCone Ctx) (isIntegrableCone_zeroMeasurableCone Ctx) := rfl

/-- The underlying type of `MeasureTheory.zeroIntegrableCone Ctx` is `Order.ZeroCone.{u}`. -/
@[simp] theorem zeroIntegrableCone_carrier (Ctx : MeasurabilityBase.{u}) :
    (zeroIntegrableCone Ctx : Type u) = Order.ZeroCone.{u} := rfl

/-- The underlying measurable cone of `MeasureTheory.zeroIntegrableCone Ctx`. -/
@[simp] theorem zeroIntegrableCone_toMeasurableCone (Ctx : MeasurabilityBase.{u}) :
    (zeroIntegrableCone Ctx).toMeasurableCone = zeroMeasurableCone Ctx := rfl

/-- Explicit formula for cone integration in `MeasureTheory.unitIntegrableCone Ctx`. -/
theorem unitIntegrableCone_coneIntegral_eq (Ctx : MeasurabilityBase.{u}) {X : Ctx.Obj}
    (β : MeasurablePath (unitIntegrableCone Ctx).toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    (unitIntegrableCone Ctx).coneIntegral β μ =
      Order.ULiftCone.up (∫⁻ r, ((β r).down : ℝ≥0∞) ∂μ).toNNReal :=
  (unitIntegrableCone Ctx).coneIntegral_eq_of_hasConeIntegral
    (hasConeIntegral_unitMeasurableCone Ctx β μ)

/-- Non-vacuity witness: integrating the constant path at `ULiftCone.up 1` in
`MeasureTheory.unitIntegrableCone Ctx` against `Measure.dirac r₀` yields `ULiftCone.up 1 ≠ 0`. -/
theorem unitIntegrableCone_coneIntegral_const_dirac (Ctx : MeasurabilityBase.{u})
    (X : Ctx.Obj) (r₀ : Ctx.Carrier X) :
    (unitIntegrableCone Ctx).coneIntegral
        (MeasurablePath.const (unitIntegrableCone Ctx).toMeasurableCone X
          (Order.ULiftCone.up (1 : ℝ≥0))) (Measure.dirac r₀) =
      Order.ULiftCone.up (1 : ℝ≥0) ∧
      (Order.ULiftCone.up (1 : ℝ≥0) : unitIntegrableCone Ctx) ≠ 0 :=
  ⟨IntegrableCone.coneIntegral_dirac (unitIntegrableCone Ctx)
      (MeasurablePath.const (unitIntegrableCone Ctx).toMeasurableCone X
        (Order.ULiftCone.up (1 : ℝ≥0))) r₀,
    (unitMeasurableCone_one_ne_zero Ctx).1⟩

end MeasureTheory
