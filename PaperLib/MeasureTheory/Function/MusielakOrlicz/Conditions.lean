module

public import PaperLib.MeasureTheory.Function.MusielakOrlicz.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Conditions `(A0)` and `(A2)`, Asymptotic Profile Characterization, and `(aInc)_p` Jensen

This module develops the spatial regularity conditions `(A0)` and `(A2)` for generalized
`Φ`-functions in Musielak--Orlicz spaces, the single-set upgrade via rational essential infima
without `σ`-finiteness, the threshold reduction to `s = 1`, the asymptotic weak `Φ`-function
characterization of `(A2)`, a uniform-constant Jensen-type inequality for `(aInc)_p` profiles,
and concrete sharpness examples on `(ℝ, volume)`.

## Main definitions

* `PaperLib.MeasureTheory.HasMusielakA0With`, `PaperLib.MeasureTheory.HasMusielakA0`: uniform
  unit-scale normalization condition `(A0)` on `(α, μ)`.
* `PaperLib.MeasureTheory.HasMusielakA2At`, `PaperLib.MeasureTheory.HasMusielakA2`: two-measure
  small-value decay condition `(A2)` at threshold `s > 0` and uniformly over all `s > 0` with
  respect to `(μ, ν)`.
* `PaperLib.MeasureTheory.doublePhaseDecayPhi`,
  `PaperLib.MeasureTheory.coerciveWeightedPowerPhi`, `PaperLib.MeasureTheory.stepExponentPhi`:
  concrete double-phase, coercively weighted power, and step-exponent profiles on `(ℝ, volume)`.

## Main results

* `PaperLib.MeasureTheory.HasMusielakA0.mono_ac`,
  `PaperLib.MeasureTheory.HasMusielakA0.of_phiProfileAEEquiv`,
  `PaperLib.MeasureTheory.IsWeakPhiFunction.hasMusielakA0`: stability of `(A0)` under absolute
  continuity, almost-everywhere scale equivalence, and spatially constant weak `Φ`-functions.
* `PaperLib.MeasureTheory.HasMusielakA2At.exists_single_set_upgrade`: upgrades an
  almost-everywhere pair of quantifiers in `(A2)` to hold simultaneously for all `x, y ∈ S` on a
  single measurable full-measure set `S` without requiring `σ`-finiteness of `μ`.
* `PaperLib.MeasureTheory.hasMusielakA2_iff_at_one`: reduces `(A2)` across all thresholds
  `s > 0` to the single threshold `s = 1` under `(aInc)_1`.
* `PaperLib.MeasureTheory.hasMusielakA2_iff_exists_weakPhi`: characterizes
  `HasMusielakA2 μ ν φ` when `ν ≪ μ` and `IsGenWeakPhiFunction μ φ` via two-sided unit-level
  comparison with a single-variable weak `Φ`-function `φ_∞`.
* `PaperLib.MeasureTheory.HasAlmostIncQuotientWith.rpow_inv_setLAverage_le`: uniform-constant
  Jensen-type inequality for `(aInc)_p` profiles with scale factor `β_J = (2 * a ^ (2 / p))⁻¹`.
* `PaperLib.MeasureTheory.hasMusielakA0_doublePhaseDecayPhi`,
  `PaperLib.MeasureTheory.hasMusielakA2_doublePhaseDecayPhi`,
  `PaperLib.MeasureTheory.not_hasMusielakA0_coerciveWeightedPowerPhi`,
  `PaperLib.MeasureTheory.not_hasMusielakA2_stepExponentPhi`: concrete witnesses and
  counterexamples on `(ℝ, volume)` separating `IsGenConvexPhiFunction`, `HasMusielakA0`, and
  `HasMusielakA2`.

## References

* P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Lecture Notes in
  Mathematics 2236, Springer, 2019, `doi:10.1007/978-3-030-15100-3`.
* L. Diening, *Maximal function on Musielak–Orlicz spaces and generalized Lebesgue spaces*,
  Bulletin des Sciences Mathématiques (2005), `doi:10.1016/j.bulsci.2003.10.003`.
* L. Diening, P. Harjulehto, P. Hästö, and M. Růžička, *Lebesgue and Sobolev Spaces with Variable
  Exponents*, Lecture Notes in Mathematics 2017, Springer, 2011, `doi:10.1007/978-3-642-18363-8`.
* J. Musielak, *Orlicz Spaces and Modular Spaces*, Lecture Notes in Mathematics 1034, Springer,
  1983, `doi:10.1007/bfb0072210`.
-/

public noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section ConditionA0

/-- Uniform normalization `(A0)` on `(α, μ)` with explicit constant `β₀ ∈ (0, 1]`:
`φ x β₀ ≤ 1 ≤ φ x β₀⁻¹` for `μ`-almost every `x`. -/
@[expose] def HasMusielakA0With {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (β₀ : ℝ≥0) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  0 < β₀ ∧ β₀ ≤ 1 ∧ ∀ᵐ x ∂μ, φ x β₀ ≤ 1 ∧ 1 ≤ φ x β₀⁻¹

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasMusielakA0With`. -/
theorem hasMusielakA0With_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (β₀ : ℝ≥0) (φ : α → ℝ≥0 → ℝ≥0∞) :
    HasMusielakA0With μ β₀ φ ↔
      0 < β₀ ∧ β₀ ≤ 1 ∧ ∀ᵐ x ∂μ, φ x β₀ ≤ 1 ∧ 1 ≤ φ x β₀⁻¹ := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.HasMusielakA0With`. -/
@[grind =] theorem hasMusielakA0With_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {β₀ : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasMusielakA0With μ β₀ φ ↔
      0 < β₀ ∧ β₀ ≤ 1 ∧ ∀ᵐ x ∂μ, φ x β₀ ≤ 1 ∧ 1 ≤ φ x β₀⁻¹ := Iff.rfl

/-- Positivity of the `(A0)` constant `β₀`. -/
theorem HasMusielakA0With.pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {β₀ : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (h : HasMusielakA0With μ β₀ φ) :
    0 < β₀ := h.1

/-- Upper bound `β₀ ≤ 1` of the `(A0)` constant. -/
theorem HasMusielakA0With.le_one {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {β₀ : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (h : HasMusielakA0With μ β₀ φ) :
    β₀ ≤ 1 := h.2.1

/-- Almost-everywhere unit-scale bounds extracted from `HasMusielakA0With`. -/
theorem HasMusielakA0With.ae_bounds {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {β₀ : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (h : HasMusielakA0With μ β₀ φ) :
    ∀ᵐ x ∂μ, φ x β₀ ≤ 1 ∧ 1 ≤ φ x β₀⁻¹ := h.2.2

/-- Uniform normalization `(A0)` on `(α, μ)`: there exists `β₀ ∈ (0, 1]` such that
`φ x β₀ ≤ 1 ≤ φ x β₀⁻¹` for `μ`-almost every `x`. -/
@[expose] def HasMusielakA0 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ β₀ : ℝ≥0, HasMusielakA0With μ β₀ φ

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasMusielakA0`. -/
theorem hasMusielakA0_def {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (φ : α → ℝ≥0 → ℝ≥0∞) :
    HasMusielakA0 μ φ ↔ ∃ β₀ : ℝ≥0, HasMusielakA0With μ β₀ φ := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.HasMusielakA0`. -/
@[grind =] theorem hasMusielakA0_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasMusielakA0 μ φ ↔ ∃ β₀ : ℝ≥0, HasMusielakA0With μ β₀ φ := Iff.rfl

/-- Existential projection from `HasMusielakA0With` to `HasMusielakA0`. -/
theorem HasMusielakA0With.hasMusielakA0 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {β₀ : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (h : HasMusielakA0With μ β₀ φ) :
    HasMusielakA0 μ φ := ⟨β₀, h⟩

/-- Transfer of `HasMusielakA0With` along `ν ≪ μ` preserving the constant `β₀`. -/
theorem HasMusielakA0With.mono_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {β₀ : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : HasMusielakA0With μ β₀ φ) (hνμ : ν ≪ μ) : HasMusielakA0With ν β₀ φ :=
  ⟨h.1, h.2.1, hνμ.ae_le h.2.2⟩

/-- Transfer of `HasMusielakA0` along `ν ≪ μ`. -/
theorem HasMusielakA0.mono_ac {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : HasMusielakA0 μ φ) (hνμ : ν ≪ μ) : HasMusielakA0 ν φ :=
  let ⟨β₀, hβ₀⟩ := h; ⟨β₀, hβ₀.mono_ac hνμ⟩

/-- Stability of `HasMusielakA0With` under `μ`-almost-everywhere two-sided scale equivalence. -/
theorem HasMusielakA0With.of_phiProfileAEEquivWith {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {β₀ L : ℝ≥0} {φ ψ : α → ℝ≥0 → ℝ≥0∞}
    (hψ : HasMusielakA0With μ β₀ ψ) (heq : PhiProfileAEEquivWith μ L φ ψ) :
    HasMusielakA0With μ (β₀ / L) φ := by
  have hL_pos : 0 < L := zero_lt_one.trans_le heq.1
  have hL_ne0 : L ≠ 0 := hL_pos.ne'
  refine ⟨div_pos hψ.1 hL_pos,
    div_le_one_of_le₀ (hψ.2.1.trans heq.1) (zero_le : (0 : ℝ≥0) ≤ L), ?_⟩
  filter_upwards [hψ.2.2, heq.2] with x ⟨hx₁, hx₂⟩ hxeq
  refine ⟨?_, ?_⟩
  · have h1 := (hxeq (β₀ / L)).2
    rw [mul_div_cancel₀ β₀ hL_ne0] at h1
    exact h1.trans hx₁
  · have h2 := (hxeq (β₀ / L)⁻¹).1
    have hmul : L⁻¹ * (β₀ / L)⁻¹ = β₀⁻¹ := by
      rw [div_eq_mul_inv, mul_inv, inv_inv, mul_left_comm, inv_mul_cancel₀ hL_ne0, mul_one]
    rw [hmul] at h2
    exact hx₂.trans h2

/-- Stability of `HasMusielakA0` under `μ`-almost-everywhere two-sided scale equivalence. -/
theorem HasMusielakA0.of_phiProfileAEEquiv {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ ψ : α → ℝ≥0 → ℝ≥0∞}
    (hψ : HasMusielakA0 μ ψ) (heq : PhiProfileAEEquiv μ φ ψ) :
    HasMusielakA0 μ φ :=
  let ⟨β₀, hβ₀⟩ := hψ; let ⟨L, hL⟩ := heq; ⟨β₀ / L, hβ₀.of_phiProfileAEEquivWith hL⟩

/-- Every spatially constant weak `Φ`-function satisfies `(A0)` on `(α, μ)`. -/
theorem IsWeakPhiFunction.hasMusielakA0 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {ψ : ℝ≥0 → ℝ≥0∞} (hψ : IsWeakPhiFunction ψ) :
    HasMusielakA0 μ (fun _ ↦ ψ) := by
  obtain ⟨_, hpre, _⟩ := hψ
  have hlt : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, ψ t < 1 :=
    hpre.tendsto_nhdsGT_zero.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨t₁, ht₁_lt, ht₁_pos⟩ := (hlt.and self_mem_nhdsWithin).exists
  have hgt : ∀ᶠ t : ℝ≥0 in atTop, (1 : ℝ≥0∞) < ψ t :=
    hpre.tendsto_atTop.eventually (Ioi_mem_nhds ENNReal.coe_lt_top)
  obtain ⟨t₂, ht₂_pos, ht₂_gt⟩ := ((eventually_gt_atTop (0 : ℝ≥0)).and hgt).exists
  set β₀ : ℝ≥0 := min 1 (min t₁ t₂⁻¹)
  have hβ₀_pos : 0 < β₀ := lt_min zero_lt_one (lt_min ht₁_pos (inv_pos.2 ht₂_pos))
  have hβ₀_le_one : β₀ ≤ 1 := min_le_left _ _
  have hβ₀_le_t₁ : β₀ ≤ t₁ := (min_le_right _ _).trans (min_le_left _ _)
  have ht₂_le_inv : t₂ ≤ β₀⁻¹ := by
    have hle : β₀ ≤ t₂⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
    calc t₂ = (t₂⁻¹)⁻¹ := (inv_inv t₂).symm
      _ ≤ β₀⁻¹ := inv_anti₀ hβ₀_pos hle
  refine ⟨β₀, hβ₀_pos, hβ₀_le_one, Eventually.of_forall fun _ ↦ ⟨?_, ?_⟩⟩
  · exact (hpre.monotone hβ₀_le_t₁).trans ht₁_lt.le
  · exact ht₂_gt.le.trans (hpre.monotone ht₂_le_inv)

end ConditionA0

section ConditionA2

/-- Two-measure decay condition `(A2)` at threshold `s > 0` with respect to `(μ, ν)`: there exist
`β₂ ∈ (0, 1]` and an `AEMeasurable` error function `h : α → ℝ≥0` in `L¹(ν) ∩ L∞(μ)` such that
for `μ`-almost every `x`, for `μ`-almost every `y`, and for all `t : ℝ≥0` with `φ y t ≤ s`,
`φ x (β₂ * t) ≤ φ y t + h x + h y`. -/
@[expose] def HasMusielakA2At {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    (s : ℝ≥0) (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  0 < s ∧ ∃ β₂ : ℝ≥0, 0 < β₂ ∧ β₂ ≤ 1 ∧
    ∃ h : α → ℝ≥0, AEMeasurable h μ ∧ ∫⁻ x, (h x : ℝ≥0∞) ∂ν < ∞ ∧
      eLpNorm (fun x ↦ (h x : ℝ≥0∞)) ∞ μ < ∞ ∧
      ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ t : ℝ≥0, φ y t ≤ s →
        φ x (β₂ * t) ≤ φ y t + (h x : ℝ≥0∞) + (h y : ℝ≥0∞)

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasMusielakA2At`. -/
theorem hasMusielakA2At_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    (s : ℝ≥0) (φ : α → ℝ≥0 → ℝ≥0∞) :
    HasMusielakA2At μ ν s φ ↔
      0 < s ∧ ∃ β₂ : ℝ≥0, 0 < β₂ ∧ β₂ ≤ 1 ∧
        ∃ h : α → ℝ≥0, AEMeasurable h μ ∧ ∫⁻ x, (h x : ℝ≥0∞) ∂ν < ∞ ∧
          eLpNorm (fun x ↦ (h x : ℝ≥0∞)) ∞ μ < ∞ ∧
          ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ t : ℝ≥0, φ y t ≤ s →
            φ x (β₂ * t) ≤ φ y t + (h x : ℝ≥0∞) + (h y : ℝ≥0∞) := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.HasMusielakA2At`. -/
@[grind =] theorem hasMusielakA2At_iff {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {s : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasMusielakA2At μ ν s φ ↔
      0 < s ∧ ∃ β₂ : ℝ≥0, 0 < β₂ ∧ β₂ ≤ 1 ∧
        ∃ h : α → ℝ≥0, AEMeasurable h μ ∧ ∫⁻ x, (h x : ℝ≥0∞) ∂ν < ∞ ∧
          eLpNorm (fun x ↦ (h x : ℝ≥0∞)) ∞ μ < ∞ ∧
          ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ t : ℝ≥0, φ y t ≤ s →
            φ x (β₂ * t) ≤ φ y t + (h x : ℝ≥0∞) + (h y : ℝ≥0∞) := Iff.rfl

/-- Positivity of the threshold `s` in `HasMusielakA2At`. -/
theorem HasMusielakA2At.pos {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {s : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞} (h : HasMusielakA2At μ ν s φ) :
    0 < s := h.1

/-- Monotonicity of `HasMusielakA2At` downward in the threshold `0 < s₁ ≤ s₂`. -/
theorem HasMusielakA2At.of_le {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {s₁ s₂ : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (h : HasMusielakA2At μ ν s₂ φ) (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) :
    HasMusielakA2At μ ν s₁ φ := by
  obtain ⟨_, β₂, hβ₀, hβ₁, f, hf_meas, hf_int, hf_top, hae⟩ := h
  refine ⟨hs₁, β₂, hβ₀, hβ₁, f, hf_meas, hf_int, hf_top, ?_⟩
  refine hae.mono fun _ hx ↦ hx.mono fun _ hy t ht ↦ ?_
  exact hy t (ht.trans (ENNReal.coe_le_coe.2 hs))

/-- Two-measure decay condition `(A2)` with respect to `(μ, ν)`: `HasMusielakA2At μ ν s φ` holds
for every threshold `s > 0`. -/
@[expose] def HasMusielakA2 {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    (φ : α → ℝ≥0 → ℝ≥0∞) : Prop :=
  ∀ s : ℝ≥0, 0 < s → HasMusielakA2At μ ν s φ

/-- Definitional unfolding of `PaperLib.MeasureTheory.HasMusielakA2`. -/
theorem hasMusielakA2_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α)
    (φ : α → ℝ≥0 → ℝ≥0∞) :
    HasMusielakA2 μ ν φ ↔ ∀ s : ℝ≥0, 0 < s → HasMusielakA2At μ ν s φ := Iff.rfl

/-- Equivalence characterization of `PaperLib.MeasureTheory.HasMusielakA2`. -/
@[grind =] theorem hasMusielakA2_iff {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} :
    HasMusielakA2 μ ν φ ↔ ∀ s : ℝ≥0, 0 < s → HasMusielakA2At μ ν s φ := Iff.rfl

/-- Specializing `HasMusielakA2` to a positive threshold `s > 0`. -/
theorem HasMusielakA2.hasMusielakA2At {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (h : HasMusielakA2 μ ν φ)
    {s : ℝ≥0} (hs : 0 < s) : HasMusielakA2At μ ν s φ := h s hs

/-- Specializing `HasMusielakA2` to the unit threshold `s = 1`. -/
theorem HasMusielakA2.hasMusielakA2At_one {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (h : HasMusielakA2 μ ν φ) :
    HasMusielakA2At μ ν 1 φ := h 1 zero_lt_one

/-- **Single-set almost-everywhere upgrade without `σ`-finiteness**: given `HasMusielakA2At μ ν s φ`
where `μ`-almost every section is monotone and vanishes at `0`, for any `θ < 1` there exists a
single measurable full-measure set `S` (`μ Sᶜ = 0`) on which `φ x (θ * β₂ * t) ≤ φ y t + h x + h y`
holds simultaneously for all `x, y ∈ S` and all `t : ℝ≥0` with `φ y t ≤ s`. -/
theorem HasMusielakA2At.exists_single_set_upgrade {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {s : ℝ≥0} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : HasMusielakA2At μ ν s φ) (hmono : ∀ᵐ z ∂μ, Monotone (φ z))
    (h0 : ∀ᵐ z ∂μ, φ z 0 = 0) {θ : ℝ≥0} (hθ₁ : θ < 1) :
    ∃ β₂ : ℝ≥0, 0 < β₂ ∧ β₂ ≤ 1 ∧
      ∃ h : α → ℝ≥0, AEMeasurable h μ ∧ ∫⁻ x, (h x : ℝ≥0∞) ∂ν < ∞ ∧
        eLpNorm (fun x ↦ (h x : ℝ≥0∞)) ∞ μ < ∞ ∧
        ∃ S : Set α, MeasurableSet S ∧ μ Sᶜ = 0 ∧
          ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ≥0, φ y t ≤ s →
            φ x (θ * β₂ * t) ≤ φ y t + (h x : ℝ≥0∞) + (h y : ℝ≥0∞) := by
  obtain ⟨_, β₂, hβ₀, hβ₁, h, hh_meas, hh_int, hh_top, hae⟩ := hφ
  let g : ℚ≥0 → α → ℝ≥0∞ := fun q y ↦
    if φ y (q : ℝ≥0) ≤ s then φ y (q : ℝ≥0) + (h y : ℝ≥0∞) else ∞
  let m : ℚ≥0 → ℝ≥0∞ := fun q ↦ essInf (g q) μ
  have hm_le : ∀ q : ℚ≥0, ∀ᵐ y ∂μ, m q ≤ g q y := fun _ ↦ ae_essInf_le
  have hall_q : ∀ᵐ y ∂μ, ∀ q : ℚ≥0, m q ≤ g q y := ae_all_iff.2 hm_le
  have hle_m : ∀ᵐ x ∂μ, ∀ q : ℚ≥0, φ x (β₂ * (q : ℝ≥0)) ≤ m q + (h x : ℝ≥0∞) := by
    refine hae.mono fun x hx q ↦ ?_
    rcases le_or_gt (φ x (β₂ * (q : ℝ≥0))) (h x : ℝ≥0∞) with hle | _
    · exact hle.trans le_add_self
    · have hae_sub : ∀ᵐ y ∂μ, φ x (β₂ * (q : ℝ≥0)) - (h x : ℝ≥0∞) ≤ g q y := by
        refine hx.mono fun y hy ↦ ?_
        dsimp only [g]
        split_ifs with hqs
        · rw [tsub_le_iff_right]
          exact (hy (q : ℝ≥0) hqs).trans_eq (add_right_comm _ _ _)
        · exact le_top
      have hsub_le : φ x (β₂ * (q : ℝ≥0)) - (h x : ℝ≥0∞) ≤ m q :=
        le_essInf_of_ae_le _ hae_sub
      exact tsub_le_iff_right.1 hsub_le
  have hgood : ∀ᵐ z ∂μ,
      Monotone (φ z) ∧ φ z 0 = 0 ∧
        (∀ q : ℚ≥0, φ z (β₂ * (q : ℝ≥0)) ≤ m q + (h z : ℝ≥0∞)) ∧
        (∀ q : ℚ≥0, m q ≤ g q z) :=
    hmono.and (h0.and (hle_m.and hall_q))
  let bad : Set α := {z : α | ¬ (Monotone (φ z) ∧ φ z 0 = 0 ∧
    (∀ q : ℚ≥0, φ z (β₂ * (q : ℝ≥0)) ≤ m q + (h z : ℝ≥0∞)) ∧
    (∀ q : ℚ≥0, m q ≤ g q z))}
  have hbad_meas : μ (toMeasurable μ bad) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hgood
  refine ⟨β₂, hβ₀, hβ₁, h, hh_meas, hh_int, hh_top, (toMeasurable μ bad)ᶜ,
    (measurableSet_toMeasurable μ bad).compl, by simpa using hbad_meas, ?_⟩
  intro x hx y hy t ht
  have hx' : Monotone (φ x) ∧ φ x 0 = 0 ∧
      (∀ q : ℚ≥0, φ x (β₂ * (q : ℝ≥0)) ≤ m q + (h x : ℝ≥0∞)) ∧
      (∀ q : ℚ≥0, m q ≤ g q x) := by
    by_contra hnx
    exact hx (subset_toMeasurable μ bad hnx)
  have hy' : Monotone (φ y) ∧ φ y 0 = 0 ∧
      (∀ q : ℚ≥0, φ y (β₂ * (q : ℝ≥0)) ≤ m q + (h y : ℝ≥0∞)) ∧
      (∀ q : ℚ≥0, m q ≤ g q y) := by
    by_contra hny
    exact hy (subset_toMeasurable μ bad hny)
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [hx'.2.1]
  have ht_pos : 0 < t := pos_iff_ne_zero.2 ht0
  have hθt_lt : ((θ * t : ℝ≥0) : ℝ) < (t : ℝ) := by
    exact_mod_cast mul_lt_of_lt_one_left ht_pos hθ₁
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn hθt_lt
  have hr_nonneg : 0 ≤ r := by
    have h0r : (0 : ℝ) ≤ r := le_trans (NNReal.coe_nonneg _) hr_gt.le
    exact Rat.cast_nonneg.1 h0r
  let q : ℚ≥0 := ⟨r, hr_nonneg⟩
  have hθt_le_q : θ * t ≤ (q : ℝ≥0) := by
    exact_mod_cast hr_gt.le
  have hq_le_t : (q : ℝ≥0) ≤ t := by
    exact_mod_cast hr_lt.le
  have harg : θ * β₂ * t ≤ β₂ * (q : ℝ≥0) := by
    calc θ * β₂ * t = β₂ * (θ * t) := by ring
      _ ≤ β₂ * (q : ℝ≥0) := mul_le_mul_of_nonneg_left hθt_le_q (zero_le : (0 : ℝ≥0) ≤ β₂)
  have hφy_q : φ y (q : ℝ≥0) ≤ s := (hy'.1 hq_le_t).trans ht
  have hg_q : g q y = φ y (q : ℝ≥0) + (h y : ℝ≥0∞) := by
    dsimp only [g]
    exact ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hφy_q)
  calc φ x (θ * β₂ * t)
      ≤ φ x (β₂ * (q : ℝ≥0)) := hx'.1 harg
    _ ≤ m q + (h x : ℝ≥0∞) := hx'.2.2.1 q
    _ ≤ g q y + (h x : ℝ≥0∞) := add_le_add_left (hy'.2.2.2 q) _
    _ = φ y (q : ℝ≥0) + (h y : ℝ≥0∞) + (h x : ℝ≥0∞) := by rw [hg_q]
    _ ≤ φ y t + (h y : ℝ≥0∞) + (h x : ℝ≥0∞) :=
        add_le_add_left (add_le_add_left (hy'.1 hq_le_t) _) _
    _ = φ y t + (h x : ℝ≥0∞) + (h y : ℝ≥0∞) := add_right_comm _ _ _

/-- **Reduction to unit threshold `s = 1`**: under `(aInc)_1` and `μ`-almost-everywhere
monotonicity and vanishing at `0`, `HasMusielakA2 μ ν φ` holds across all thresholds `s > 0` if
and only if `HasMusielakA2At μ ν 1 φ` holds at `s = 1`. -/
theorem hasMusielakA2_iff_at_one {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hmono : ∀ᵐ z ∂μ, Monotone (φ z)) (h0 : ∀ᵐ z ∂μ, φ z 0 = 0)
    (hainc : HasAlmostIncQuotientOn μ 1 φ) :
    HasMusielakA2 μ ν φ ↔ HasMusielakA2At μ ν 1 φ := by
  refine ⟨fun h ↦ h.hasMusielakA2At_one, fun h1 s hs ↦ ?_⟩
  rcases le_or_gt s 1 with hs1 | hs1
  · exact h1.of_le hs hs1
  obtain ⟨_, β₁, hβ₁_pos, hβ₁_le, h, hh_meas, hh_int, hh_top, hae₁⟩ := h1
  obtain ⟨a, ha⟩ := hainc
  obtain ⟨ha₁, hae_inc⟩ := hasAlmostIncQuotientOnWith_iff_ae.1 ha
  have ha_pos : 0 < a := zero_lt_one.trans_le ha₁
  set lam : ℝ≥0 := (a * s)⁻¹
  have hlam_pos : 0 < lam := inv_pos.2 (mul_pos ha_pos hs)
  have hlam_le : lam ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul ha₁ hs1.le)
  have hβlam_le : β₁ * lam ≤ 1 := (mul_le_mul' hβ₁_le hlam_le).trans_eq (one_mul 1)
  refine ⟨hs, β₁ * lam, mul_pos hβ₁_pos hlam_pos, hβlam_le, h, hh_meas, hh_int, hh_top, ?_⟩
  filter_upwards [hae₁] with x hx
  filter_upwards [hx, hmono, h0, hae_inc] with y hy hymono hy0 hyinc t ht
  have hφy_lam : φ y (lam * t) ≤ 1 := by
    have hmul := hyinc.map_mul_le hy0 hlam_le t
    simp only [ENNReal.rpow_one] at hmul
    have hs_ne0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hs.ne'
    have hs_top : (s : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    have ha_ne0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha_pos.ne'
    have ha_top : (a : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    calc φ y (lam * t)
        ≤ (a : ℝ≥0∞) * (lam : ℝ≥0∞) * φ y t := hmul
      _ ≤ (a : ℝ≥0∞) * (lam : ℝ≥0∞) * (s : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left ht zero_le
      _ = 1 := by
          dsimp only [lam]
          rw [ENNReal.coe_inv (mul_ne_zero ha_pos.ne' hs.ne'), ENNReal.coe_mul,
            ENNReal.mul_inv (Or.inl ha_ne0) (Or.inl ha_top)]
          calc (a : ℝ≥0∞) * ((a : ℝ≥0∞)⁻¹ * (s : ℝ≥0∞)⁻¹) * (s : ℝ≥0∞)
              = ((a : ℝ≥0∞) * (a : ℝ≥0∞)⁻¹) * ((s : ℝ≥0∞)⁻¹ * (s : ℝ≥0∞)) := by ring
            _ = 1 := by
                rw [ENNReal.mul_inv_cancel ha_ne0 ha_top,
                  ENNReal.inv_mul_cancel hs_ne0 hs_top, mul_one]
  calc φ x (β₁ * lam * t)
      = φ x (β₁ * (lam * t)) := by rw [mul_assoc]
    _ ≤ φ y (lam * t) + (h x : ℝ≥0∞) + (h y : ℝ≥0∞) := hy (lam * t) hφy_lam
    _ ≤ φ y t + (h x : ℝ≥0∞) + (h y : ℝ≥0∞) :=
        add_le_add_left (add_le_add_left (hymono (mul_le_of_le_one_left (zero_le : (0 : ℝ≥0) ≤ t)
          hlam_le)) _) _

/-- Corollary of `hasMusielakA2_iff_at_one` for generalized weak `Φ`-functions. -/
theorem IsGenWeakPhiFunction.hasMusielakA2_iff_at_one {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞} (hφ : IsGenWeakPhiFunction μ φ) :
    HasMusielakA2 μ ν φ ↔ HasMusielakA2At μ ν 1 φ :=
  PaperLib.MeasureTheory.hasMusielakA2_iff_at_one
    (hφ.isGenPhiPrefunction.ae_isPhiPrefunction.mono fun _ hx ↦ hx.monotone)
    (hφ.isGenPhiPrefunction.ae_isPhiPrefunction.mono fun _ hx ↦ hx.map_zero)
    hφ.hasAlmostIncQuotientOn

end ConditionA2

section AsymptoticCharacterization

private lemma isConvexPhiFunction_coe : IsConvexPhiFunction (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) := by
  refine ⟨⟨1, ⟨⟨fun _ _ h ↦ ENNReal.coe_le_coe.2 h, rfl, ?_, ?_⟩,
    le_rfl, fun {s t} hs hst ↦ ?_⟩⟩,
    fun t ↦ ENNReal.continuous_coe.continuousAt.continuousWithinAt,
    fun a b t₁ t₂ _ ↦ ?_⟩
  · exact (ENNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
  · exact ENNReal.tendsto_coe_nhds_top.2 tendsto_id
  · have hs0 : (s : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hs.ne'
    have ht0 : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (hs.trans hst).ne'
    simp [ENNReal.div_self hs0 ENNReal.coe_ne_top, ENNReal.div_self ht0 ENNReal.coe_ne_top]
  · simp [ENNReal.coe_add, ENNReal.coe_mul]

private lemma atTop_limsup_add_geom_le {u : ℕ → ℝ≥0∞} {c : ℝ≥0∞} :
    atTop.limsup (fun k ↦ u k + (1 / 2 : ℝ≥0∞) ^ (k + 1) + c) ≤ atTop.limsup u + c := by
  rcases eq_or_ne c ∞ with rfl | hc
  · simp
  have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (k + 1)) atTop (𝓝 0) := by
    have hlt : (1 / 2 : ℝ≥0∞) < 1 := by norm_num
    exact (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt).comp (tendsto_add_atTop_nat 1)
  by_contra hnot
  push Not at hnot
  obtain ⟨b, hb₁, hb₂⟩ := exists_between hnot
  obtain ⟨d, hd₁, hd₂⟩ := exists_between hb₁
  have hsub : atTop.limsup u < d - c :=
    (ENNReal.add_lt_add_iff_right hc).1
      (by rwa [tsub_add_cancel_of_le (le_add_self.trans hd₁.le)])
  have hev_u : ∀ᶠ k in atTop, u k < d - c := eventually_lt_of_limsup_lt hsub
  have hbd_pos : 0 < b - d := tsub_pos_of_lt hd₂
  have hev_g : ∀ᶠ k in atTop, (1 / 2 : ℝ≥0∞) ^ (k + 1) < b - d :=
    hgeom.eventually (gt_mem_nhds hbd_pos)
  have hlim_le : atTop.limsup (fun k ↦ u k + (1 / 2 : ℝ≥0∞) ^ (k + 1) + c) ≤ b := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_u, hev_g] with k hku hkg
    have hd_ge_c : c ≤ d := le_add_self.trans hd₁.le
    have huc : u k + c ≤ d := (add_le_add_left hku.le c).trans (tsub_add_cancel_of_le hd_ge_c).le
    calc u k + (1 / 2 : ℝ≥0∞) ^ (k + 1) + c
        = (u k + c) + (1 / 2 : ℝ≥0∞) ^ (k + 1) := by ac_rfl
      _ ≤ d + (b - d) := add_le_add huc hkg.le
      _ = b := add_tsub_cancel_of_le hd₂.le
  exact not_lt_of_ge hlim_le hb₂

/-- **Asymptotic weak `Φ`-function characterization of `(A2)`**: when `ν ≪ μ` and `φ` is a
generalized weak `Φ`-function on `(α, μ)`, `HasMusielakA2 μ ν φ` holds if and only if there exist a
single-variable weak `Φ`-function `φInf`, an `AEMeasurable` error function `h : α → ℝ≥0` in
`L¹(ν) ∩ L∞(μ)`, and `β ∈ (0, 1]` such that for `μ`-almost every `x` and all `t : ℝ≥0`,
`φInf t ≤ 1 → φ x (β * t) ≤ φInf t + h x` and `φ x t ≤ 1 → φInf (β * t) ≤ φ x t + h x`. -/
theorem hasMusielakA2_iff_exists_weakPhi {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (hνμ : ν ≪ μ) {φ : α → ℝ≥0 → ℝ≥0∞}
    (hφ : IsGenWeakPhiFunction μ φ) :
    HasMusielakA2 μ ν φ ↔
      ∃ φInf : ℝ≥0 → ℝ≥0∞, IsWeakPhiFunction φInf ∧
        ∃ h : α → ℝ≥0, AEMeasurable h μ ∧ ∫⁻ x, (h x : ℝ≥0∞) ∂ν < ∞ ∧
          eLpNorm (fun x ↦ (h x : ℝ≥0∞)) ∞ μ < ∞ ∧
          ∃ β : ℝ≥0, 0 < β ∧ β ≤ 1 ∧
            ∀ᵐ x ∂μ, ∀ t : ℝ≥0,
              (φInf t ≤ 1 → φ x (β * t) ≤ φInf t + (h x : ℝ≥0∞)) ∧
              (φ x t ≤ 1 → φInf (β * t) ≤ φ x t + (h x : ℝ≥0∞)) := by
  constructor
  · intro hA2
    by_cases hμ0 : μ = 0
    · refine ⟨fun t : ℝ≥0 ↦ (t : ℝ≥0∞), isConvexPhiFunction_coe.isWeakPhiFunction,
        0, aemeasurable_const, ?_, ?_, 1, zero_lt_one, le_rfl, ?_⟩
      · simp
      · simp [hμ0]
      · simp [hμ0]
    by_cases hν_fin : ν univ < ∞
    · obtain ⟨β₁, hβ₁_pos, hβ₁_le, h₁, hh₁_meas, hh₁_int, hh₁_top,
          S, _hS_meas, hS_compl, hS_bound⟩ :=
        (hA2 1 zero_lt_one).exists_single_set_upgrade
          (hφ.isGenPhiPrefunction.ae_isPhiPrefunction.mono fun _ hx ↦ hx.monotone)
          (hφ.isGenPhiPrefunction.ae_isPhiPrefunction.mono fun _ hx ↦ hx.map_zero)
          (by norm_num : (1 / 2 : ℝ≥0) < 1)
      obtain ⟨a, ha⟩ := hφ
      have hh₁_ae_meas : AEStronglyMeasurable (fun x ↦ (h₁ x : ℝ≥0∞)) μ :=
        (ENNReal.continuous_coe.measurable.comp_aemeasurable hh₁_meas).aestronglyMeasurable
      have hh₁_essSup_lt : essSup (fun x ↦ (h₁ x : ℝ≥0∞)) μ < ∞ := by
        simpa [eLpNorm_exponent_top hh₁_ae_meas, eLpNormEssSup_eq_essSup_eNorm] using hh₁_top
      have hh₁_ae_le : ∀ᵐ x ∂μ, (h₁ x : ℝ≥0∞) ≤ essSup (fun x ↦ (h₁ x : ℝ≥0∞)) μ :=
        ENNReal.ae_le_essSup _
      have hae_good : ∀ᵐ z ∂μ, z ∈ S ∧ IsWeakPhiFunctionWith a (φ z) ∧
          (h₁ z : ℝ≥0∞) ≤ essSup (fun x ↦ (h₁ x : ℝ≥0∞)) μ := by
        have hS_ae : ∀ᵐ z ∂μ, z ∈ S := mem_ae_iff.2 hS_compl
        have hφ_ae : ∀ᵐ z ∂μ, IsWeakPhiFunctionWith a (φ z) := by
          filter_upwards [ha.1.1, (hasAlmostIncQuotientOnWith_iff_ae.1 ha.2).2] with z hz₁ hz₂
          exact ⟨hz₁, hz₂⟩
        exact hS_ae.and (hφ_ae.and hh₁_ae_le)
      have hex_y₀ : ∃ y₀, y₀ ∈ S ∧ IsWeakPhiFunctionWith a (φ y₀) ∧
          (h₁ y₀ : ℝ≥0∞) ≤ essSup (fun x ↦ (h₁ x : ℝ≥0∞)) μ := by
        by_contra hnone
        push Not at hnone
        have hnull : ∀ᵐ _z ∂μ, False :=
          hae_good.mono fun z ⟨hzS, hzφ, hzh⟩ ↦ not_lt_of_ge hzh (hnone z hzS hzφ)
        exact hμ0 (by simpa using hnull)
      obtain ⟨y₀, hy₀S, hy₀φ, hy₀_le⟩ := hex_y₀
      have hy₀_fin : (h₁ y₀ : ℝ≥0∞) < ∞ := hy₀_le.trans_lt hh₁_essSup_lt
      let h : α → ℝ≥0 := fun x ↦ h₁ x + h₁ y₀
      have hh_meas : AEMeasurable h μ := hh₁_meas.add aemeasurable_const
      have hh_int : ∫⁻ x, (h x : ℝ≥0∞) ∂ν < ∞ := by
        have hsum : (fun x ↦ (h x : ℝ≥0∞)) =
            fun x ↦ (h₁ x : ℝ≥0∞) + (h₁ y₀ : ℝ≥0∞) := by
          ext x; simp [h, ENNReal.coe_add]
        rw [hsum, lintegral_add_right _ measurable_const, lintegral_const]
        exact ENNReal.add_lt_top.2 ⟨hh₁_int, ENNReal.mul_lt_top hy₀_fin hν_fin⟩
      have hh_top : eLpNorm (fun x ↦ (h x : ℝ≥0∞)) ∞ μ < ∞ := by
        have hh_ae_meas : AEStronglyMeasurable (fun x ↦ (h x : ℝ≥0∞)) μ :=
          (ENNReal.continuous_coe.measurable.comp_aemeasurable hh_meas).aestronglyMeasurable
        rw [eLpNorm_exponent_top hh_ae_meas, eLpNormEssSup_eq_essSup_eNorm]
        simp only [eNorm_eq_self]
        have hsum : (fun x ↦ (h x : ℝ≥0∞)) =
            fun x ↦ (h₁ x : ℝ≥0∞) + (h₁ y₀ : ℝ≥0∞) := by
          ext x; simp [h, ENNReal.coe_add]
        rw [hsum]
        refine (ENNReal.essSup_add_le _ _).trans_lt ?_
        have hconst_le : essSup (fun _ : α ↦ (h₁ y₀ : ℝ≥0∞)) μ ≤ (h₁ y₀ : ℝ≥0∞) :=
          essSup_le_of_ae_le _ (Eventually.of_forall fun _ ↦ le_rfl)
        exact ENNReal.add_lt_top.2 ⟨hh₁_essSup_lt, hconst_le.trans_lt hy₀_fin⟩
      have hβ_le : 1 / 2 * β₁ ≤ 1 :=
        (mul_le_mul' (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) hβ₁_le).trans_eq (one_mul 1)
      refine ⟨φ y₀, ⟨a, hy₀φ⟩, h, hh_meas, hh_int, hh_top,
        1 / 2 * β₁, mul_pos (by norm_num) hβ₁_pos, hβ_le, ?_⟩
      filter_upwards [mem_ae_iff.2 hS_compl] with x hxS t
      refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
      · have hb := hS_bound x hxS y₀ hy₀S t ht
        simpa [h, ENNReal.coe_add, add_assoc] using hb
      · have hb := hS_bound y₀ hy₀S x hxS t ht
        calc φ y₀ (1 / 2 * β₁ * t)
            ≤ φ x t + (h₁ y₀ : ℝ≥0∞) + (h₁ x : ℝ≥0∞) := hb
          _ = φ x t + (h x : ℝ≥0∞) := by
              simp only [h, ENNReal.coe_add]
              ac_rfl
    · push Not at hν_fin
      have hν_univ : ν univ = ∞ := top_unique hν_fin
      obtain ⟨β₂, hβ₂_pos, hβ₂_le, h₁, hh₁_meas, hh₁_int, hh₁_top,
          S, hS_meas, hS_compl, hS_bound⟩ :=
        (hA2 2 (by norm_num)).exists_single_set_upgrade
          (hφ.isGenPhiPrefunction.ae_isPhiPrefunction.mono fun _ hx ↦ hx.monotone)
          (hφ.isGenPhiPrefunction.ae_isPhiPrefunction.mono fun _ hx ↦ hx.map_zero)
          (by norm_num : (1 / 2 : ℝ≥0) < 1)
      obtain ⟨a, ha⟩ := hφ
      have hae_weak : ∀ᵐ z ∂μ, IsWeakPhiFunctionWith a (φ z) := by
        filter_upwards [ha.1.1, (hasAlmostIncQuotientOnWith_iff_ae.1 ha.2).2] with z hz₁ hz₂
        exact ⟨hz₁, hz₂⟩
      let badW : Set α := toMeasurable μ {z : α | ¬ IsWeakPhiFunctionWith a (φ z)}
      have hbadW_meas : MeasurableSet badW := measurableSet_toMeasurable _ _
      have hbadW_null : μ badW = 0 := by
        rw [measure_toMeasurable]
        exact ae_iff.1 hae_weak
      let S' : Set α := S \ badW
      have hS'_meas : MeasurableSet S' := hS_meas.diff hbadW_meas
      have hS'_compl : μ S'ᶜ = 0 := by
        have hsub : S'ᶜ ⊆ Sᶜ ∪ badW := by
          intro z hz
          by_cases hzS : z ∈ S
          · exact Or.inr (Classical.not_not.1 fun hnb ↦ hz ⟨hzS, hnb⟩)
          · exact Or.inl hzS
        exact measure_mono_null hsub (measure_union_null hS_compl hbadW_null)
      have hν_S'_compl : ν S'ᶜ = 0 := hνμ hS'_compl
      have hν_S' : ν S' = ∞ := by
        have huniv : ν univ ≤ ν S' + ν S'ᶜ := by
          calc ν univ = ν (S' ∪ S'ᶜ) := by rw [union_compl_self]
            _ ≤ ν S' + ν S'ᶜ := measure_union_le _ _
        rw [hν_univ, hν_S'_compl, add_zero] at huniv
        exact top_unique huniv
      have hex_yk : ∀ k : ℕ, ∃ yk : α, yk ∈ S' ∧
          (h₁ yk : ℝ≥0∞) ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
        intro k
        by_contra hnone
        push Not at hnone
        set c : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) ^ (k + 1)
        have hc_ne0 : c ≠ 0 :=
          pow_ne_zero _ (ENNReal.div_ne_zero.2 ⟨one_ne_zero, ENNReal.coe_ne_top⟩)
        have hle_int : c * ν S' ≤ ∫⁻ y, (h₁ y : ℝ≥0∞) ∂ν := by
          calc c * ν S'
              = ∫⁻ _ in S', c ∂ν := by rw [setLIntegral_const]
            _ ≤ ∫⁻ y in S', (h₁ y : ℝ≥0∞) ∂ν :=
                setLIntegral_mono' hS'_meas fun y hy ↦ (hnone y hy).le
            _ ≤ ∫⁻ y, (h₁ y : ℝ≥0∞) ∂ν := setLIntegral_le_lintegral _ _
        rw [hν_S', ENNReal.mul_top hc_ne0] at hle_int
        exact not_top_lt (hle_int.trans_lt hh₁_int)
      choose y hy_mem hy_bound using hex_yk
      set ψInf : ℝ≥0 → ℝ≥0∞ := fun t ↦ atTop.limsup (fun k : ℕ ↦ φ (y k) t) with hψInf_def
      have hy_weak : ∀ k : ℕ, IsWeakPhiFunctionWith a (φ (y k)) := by
        intro k
        by_contra hnw
        exact (hy_mem k).2 (subset_toMeasurable _ _ hnw)
      have hψ_mono : Monotone ψInf := fun s t hst ↦
        limsup_le_limsup (Eventually.of_forall fun k ↦ (hy_weak k).1.monotone hst)
          (by isBoundedDefault) (by isBoundedDefault)
      have hψ_zero : ψInf 0 = 0 := by
        rw [hψInf_def]
        simp [fun k ↦ (hy_weak k).1.map_zero]
      have hψ_ainc : HasAlmostIncQuotientWith 1 a ψInf := by
        refine ⟨ha.2.1, fun {s t} hs hst ↦ ?_⟩
        simp only [ENNReal.rpow_one]
        have hstep : ∀ k : ℕ,
            φ (y k) s / (s : ℝ≥0∞) ≤ (a : ℝ≥0∞) * (φ (y k) t / (t : ℝ≥0∞)) := fun k ↦ by
          simpa using (hy_weak k).2.2 hs hst
        have hlim : atTop.limsup (fun k : ℕ ↦ φ (y k) s / (s : ℝ≥0∞)) ≤
            atTop.limsup (fun k : ℕ ↦ (a : ℝ≥0∞) * (φ (y k) t / (t : ℝ≥0∞))) :=
          limsup_le_limsup (Eventually.of_forall hstep)
            (by isBoundedDefault) (by isBoundedDefault)
        have hmul_s : atTop.limsup (fun k : ℕ ↦ φ (y k) s / (s : ℝ≥0∞)) =
            atTop.limsup (fun k : ℕ ↦ φ (y k) s) / (s : ℝ≥0∞) := by
          simp_rw [div_eq_mul_inv, mul_comm _ ((s : ℝ≥0∞)⁻¹)]
          exact ENNReal.limsup_const_mul_of_ne_top
            (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 hs.ne'))
        have hmul_t : atTop.limsup (fun k : ℕ ↦ (a : ℝ≥0∞) * (φ (y k) t / (t : ℝ≥0∞))) =
            (a : ℝ≥0∞) * (atTop.limsup (fun k : ℕ ↦ φ (y k) t) / (t : ℝ≥0∞)) := by
          simp_rw [div_eq_mul_inv, mul_comm _ ((t : ℝ≥0∞)⁻¹), ← mul_assoc]
          exact ENNReal.limsup_const_mul_of_ne_top
            (ENNReal.mul_ne_top ENNReal.coe_ne_top
              (ENNReal.inv_ne_top.2 (ENNReal.coe_ne_zero.2 (hs.trans hst).ne')))
        rwa [hmul_s, hmul_t] at hlim
      set β : ℝ≥0 := 1 / 2 * β₂
      have hcmp : ∀ x ∈ S', ∀ t : ℝ≥0,
          (ψInf t ≤ 1 → φ x (β * t) ≤ ψInf t + (h₁ x : ℝ≥0∞)) ∧
          (φ x t ≤ 1 → ψInf (β * t) ≤ φ x t + (h₁ x : ℝ≥0∞)) := by
        intro x hx t
        refine ⟨fun hψt ↦ ?_, fun hφt ↦ ?_⟩
        · rw [hψInf_def] at hψt ⊢
          have hlt2 : atTop.limsup (fun k : ℕ ↦ φ (y k) t) < 2 := hψt.trans_lt ENNReal.one_lt_two
          have hev2 : ∀ᶠ k in atTop, φ (y k) t < 2 := eventually_lt_of_limsup_lt hlt2
          have hbound_k : ∀ᶠ k in atTop,
              φ x (β * t) ≤ φ (y k) t + (1 / 2 : ℝ≥0∞) ^ (k + 1) + (h₁ x : ℝ≥0∞) := by
            refine hev2.mono fun k hk ↦ ?_
            have hb := hS_bound x hx.1 (y k) (hy_mem k).1 t hk.le
            calc φ x (β * t)
                ≤ φ (y k) t + (h₁ x : ℝ≥0∞) + (h₁ (y k) : ℝ≥0∞) := hb
              _ ≤ φ (y k) t + (h₁ x : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) ^ (k + 1) :=
                  add_le_add_right (hy_bound k) _
              _ = φ (y k) t + (1 / 2 : ℝ≥0∞) ^ (k + 1) + (h₁ x : ℝ≥0∞) := by ac_rfl
          have hlim_const : atTop.limsup (fun _ : ℕ ↦ φ x (β * t)) = φ x (β * t) := limsup_const _
          rw [← hlim_const]
          exact (limsup_le_limsup hbound_k (by isBoundedDefault) (by isBoundedDefault)).trans
            atTop_limsup_add_geom_le
        · rw [hψInf_def]
          have hbound_k : ∀ k : ℕ,
              φ (y k) (β * t) ≤ φ x t + (1 / 2 : ℝ≥0∞) ^ (k + 1) + (h₁ x : ℝ≥0∞) := by
            intro k
            have hb := hS_bound (y k) (hy_mem k).1 x hx.1 t (hφt.trans one_le_two)
            calc φ (y k) (β * t)
                ≤ φ x t + (h₁ (y k) : ℝ≥0∞) + (h₁ x : ℝ≥0∞) := hb
              _ ≤ φ x t + (1 / 2 : ℝ≥0∞) ^ (k + 1) + (h₁ x : ℝ≥0∞) := by
                  gcongr
                  exact hy_bound k
          have hlim_rhs : atTop.limsup
              (fun k : ℕ ↦ φ x t + (1 / 2 : ℝ≥0∞) ^ (k + 1) + (h₁ x : ℝ≥0∞)) ≤
              φ x t + (h₁ x : ℝ≥0∞) := by
            have h1 := atTop_limsup_add_geom_le (u := fun _ : ℕ ↦ φ x t) (c := (h₁ x : ℝ≥0∞))
            rwa [limsup_const] at h1
          exact (limsup_le_limsup (Eventually.of_forall hbound_k)
            (by isBoundedDefault) (by isBoundedDefault)).trans hlim_rhs
      have hψ_nd : IsNondegeneratePhi ψInf := by
        refine ⟨?_, ?_⟩
        · have hlt : ∀ᶠ u : ℝ≥0 in 𝓝[>] 0, φ (y 0) u < 1 :=
            (hy_weak 0).1.tendsto_nhdsGT_zero.eventually (Iio_mem_nhds zero_lt_one)
          obtain ⟨u₀, hu₀_lt, hu₀_pos⟩ := (hlt.and self_mem_nhdsWithin).exists
          have hβ_pos : 0 < β := mul_pos (by norm_num) hβ₂_pos
          refine ⟨β * u₀, mul_pos hβ_pos hu₀_pos, ?_⟩
          have h2 := (hcmp (y 0) (hy_mem 0) u₀).2 hu₀_lt.le
          exact h2.trans_lt (ENNReal.add_lt_top.2
            ⟨hu₀_lt.trans ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩)
        · by_contra hzero
          push Not at hzero
          have hβ_pos : 0 < β := mul_pos (by norm_num) hβ₂_pos
          have hgt : ∀ᶠ r : ℝ≥0 in atTop, (2 : ℝ≥0∞) < φ (y 0) r :=
            (hy_weak 0).1.tendsto_atTop.eventually (Ioi_mem_nhds ENNReal.coe_lt_top)
          obtain ⟨r, hr_pos, hr_gt⟩ := ((eventually_gt_atTop (0 : ℝ≥0)).and hgt).exists
          have ht_pos : 0 < β⁻¹ * r := mul_pos (inv_pos.2 hβ_pos) hr_pos
          have hψ_eq0 : ψInf (β⁻¹ * r) = 0 := le_antisymm (hzero _ ht_pos) zero_le
          have h1 := (hcmp (y 0) (hy_mem 0) (β⁻¹ * r)).1 (by simp [hψ_eq0])
          rw [mul_inv_cancel_left₀ hβ_pos.ne', hψ_eq0, zero_add] at h1
          have hy0_le : (h₁ (y 0) : ℝ≥0∞) ≤ 1 :=
            (hy_bound 0).trans (by norm_num)
          exact not_lt_of_ge (h1.trans hy0_le) (ENNReal.one_lt_two.trans hr_gt)
      have hψ_weak : IsWeakPhiFunction ψInf :=
        ⟨a, (isWeakPhiFunctionWith_iff_isNondegeneratePhi hψ_mono hψ_zero hψ_ainc).2 hψ_nd⟩
      have hβ_le : 1 / 2 * β₂ ≤ 1 :=
        (mul_le_mul' (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) hβ₂_le).trans_eq (one_mul 1)
      exact ⟨ψInf, hψ_weak, h₁, hh₁_meas, hh₁_int, hh₁_top,
        β, mul_pos (by norm_num) hβ₂_pos, hβ_le,
        Filter.Eventually.mono (mem_ae_iff.2 hS'_compl) fun x hxS' ↦ hcmp x hxS'⟩
  · rintro ⟨φInf, ⟨aInf, haInf⟩, h, hh_meas, hh_int, hh_top, β, hβ_pos, hβ_le, hae⟩
    refine (hφ.hasMusielakA2_iff_at_one).2 ?_
    have hh_ae_meas : AEStronglyMeasurable (fun x ↦ (h x : ℝ≥0∞)) μ :=
      (ENNReal.continuous_coe.measurable.comp_aemeasurable hh_meas).aestronglyMeasurable
    have hh_essSup_lt : essSup (fun x ↦ (h x : ℝ≥0∞)) μ < ∞ := by
      simpa [eLpNorm_exponent_top hh_ae_meas, eLpNormEssSup_eq_essSup_eNorm] using hh_top
    set H : ℝ≥0 := (essSup (fun x ↦ (h x : ℝ≥0∞)) μ).toNNReal
    have hH_coe : (H : ℝ≥0∞) = essSup (fun x ↦ (h x : ℝ≥0∞)) μ :=
      ENNReal.coe_toNNReal hh_essSup_lt.ne
    have hh_ae_le : ∀ᵐ x ∂μ, (h x : ℝ≥0∞) ≤ (H : ℝ≥0∞) := by
      rw [hH_coe]
      exact ENNReal.ae_le_essSup _
    set M : ℝ≥0 := 1 + H
    have hM_ge1 : 1 ≤ M := le_self_add
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
    have ha_pos : 0 < aInf := zero_lt_one.trans_le haInf.2.1
    set γ : ℝ≥0 := (aInf * M)⁻¹
    have hγ_pos : 0 < γ := inv_pos.2 (mul_pos ha_pos hM_pos)
    have hγ_le : γ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul haInf.2.1 hM_ge1)
    set β₂ : ℝ≥0 := β * (β * γ)
    have hβ₂_le : β₂ ≤ 1 := by
      have h1 : β * γ ≤ 1 := (mul_le_mul' hβ_le hγ_le).trans_eq (one_mul 1)
      exact (mul_le_mul' hβ_le h1).trans_eq (one_mul 1)
    refine ⟨zero_lt_one, β₂, mul_pos hβ_pos (mul_pos hβ_pos hγ_pos), hβ₂_le,
      h, hh_meas, hh_int, hh_top, ?_⟩
    have hae_both : ∀ᵐ z ∂μ,
        (∀ t : ℝ≥0, (φInf t ≤ 1 → φ z (β * t) ≤ φInf t + (h z : ℝ≥0∞)) ∧
          (φ z t ≤ 1 → φInf (β * t) ≤ φ z t + (h z : ℝ≥0∞))) ∧
        (h z : ℝ≥0∞) ≤ (H : ℝ≥0∞) := hae.and hh_ae_le
    filter_upwards [hae_both] with x ⟨hx, _⟩
    filter_upwards [hae_both] with y ⟨hy, hyH⟩ t ht
    have hφInf_βt : φInf (β * t) ≤ (M : ℝ≥0∞) := by
      calc φInf (β * t)
          ≤ φ y t + (h y : ℝ≥0∞) := (hy t).2 ht
        _ ≤ 1 + (H : ℝ≥0∞) := add_le_add ht hyH
        _ = (M : ℝ≥0∞) := by simp [M, ENNReal.coe_add]
    have hφInf_u_le1 : φInf (γ * (β * t)) ≤ 1 := by
      have hmul := haInf.2.map_mul_le haInf.1.map_zero hγ_le (β * t)
      simp only [ENNReal.rpow_one] at hmul
      have ha_ne0 : (aInf : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha_pos.ne'
      have ha_top : (aInf : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
      have hM_ne0 : (M : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hM_pos.ne'
      have hM_top : (M : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
      calc φInf (γ * (β * t))
          ≤ (aInf : ℝ≥0∞) * (γ : ℝ≥0∞) * φInf (β * t) := hmul
        _ ≤ (aInf : ℝ≥0∞) * (γ : ℝ≥0∞) * (M : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_left hφInf_βt zero_le
        _ = 1 := by
            dsimp only [γ]
            rw [ENNReal.coe_inv (mul_ne_zero ha_pos.ne' hM_pos.ne'), ENNReal.coe_mul,
              ENNReal.mul_inv (Or.inl ha_ne0) (Or.inl ha_top)]
            calc (aInf : ℝ≥0∞) * ((aInf : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹) * (M : ℝ≥0∞)
                = ((aInf : ℝ≥0∞) * (aInf : ℝ≥0∞)⁻¹) * ((M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)) := by ring
              _ = 1 := by
                  rw [ENNReal.mul_inv_cancel ha_ne0 ha_top,
                    ENNReal.inv_mul_cancel hM_ne0 hM_top, mul_one]
    have hφInf_u_le : φInf (γ * (β * t)) ≤ φ y t + (h y : ℝ≥0∞) :=
      (haInf.1.monotone (mul_le_of_le_one_left (zero_le : (0 : ℝ≥0) ≤ β * t) hγ_le)).trans
        ((hy t).2 ht)
    calc φ x (β₂ * t)
        = φ x (β * (γ * (β * t))) := by
            dsimp only [β₂]
            ring_nf
      _ ≤ φInf (γ * (β * t)) + (h x : ℝ≥0∞) := (hx (γ * (β * t))).1 hφInf_u_le1
      _ ≤ φ y t + (h y : ℝ≥0∞) + (h x : ℝ≥0∞) := add_le_add_left hφInf_u_le _
      _ = φ y t + (h x : ℝ≥0∞) + (h y : ℝ≥0∞) := add_right_comm _ _ _

end AsymptoticCharacterization

section JensenInequality

/-- **Uniform-constant Jensen-type inequality for `(aInc)_p` profiles**: for `p > 0`, `a ≥ 1`,
a monotone profile `ψ : ℝ≥0 → ℝ≥0∞` satisfying `ψ 0 = 0` and `HasAlmostIncQuotientWith p a ψ`,
a measurable set `U` of finite positive measure, and `f : α → F` with `μ|_U`-integrable enorm,
`(ψ ((2 * a ^ (2 / p))⁻¹ * (⨍⁻ x in U, ‖f x‖ₑ ∂μ).toNNReal)) ^ (1 / p) ≤
⨍⁻ x in U, (extendPhi ψ ‖f x‖ₑ) ^ (1 / p) ∂μ`. -/
theorem HasAlmostIncQuotientWith.rpow_inv_setLAverage_le
    {α F : Type*} [MeasurableSpace α] [ENorm F]
    {μ : Measure α} {U : Set α} (_hU : MeasurableSet U)
    (hU_pos : 0 < μ U) (hU_fin : μ U < ∞)
    {p : ℝ} (hp : 0 < p) {a : ℝ≥0} {ψ : ℝ≥0 → ℝ≥0∞}
    (hψ : HasAlmostIncQuotientWith p a ψ) (hmono : Monotone ψ) (h0 : ψ 0 = 0)
    {f : α → F} (hf_meas : AEMeasurable (fun x ↦ ‖f x‖ₑ) (μ.restrict U))
    (hf_int : ∫⁻ x in U, ‖f x‖ₑ ∂μ < ∞) :
    (ψ ((2 * a ^ (2 / p))⁻¹ * (⨍⁻ x in U, ‖f x‖ₑ ∂μ).toNNReal)) ^ (1 / p) ≤
      ⨍⁻ x in U, (extendPhi ψ ‖f x‖ₑ) ^ (1 / p) ∂μ := by
  have hp_ne0 : p ≠ 0 := hp.ne'
  have hp_inv_pos : 0 < 1 / p := one_div_pos.2 hp
  have ha_pos : 0 < a := zero_lt_one.trans_le hψ.1
  let σ : Measure α := μ.restrict U
  have hσ_univ : σ univ = μ U := Measure.restrict_apply_univ U
  have hμU_ne0 : μ U ≠ 0 := hU_pos.ne'
  have hμU_top : μ U ≠ ∞ := hU_fin.ne
  have havg_lt_top : ⨍⁻ x in U, ‖f x‖ₑ ∂μ < ∞ := setLAverage_lt_top hf_int.ne
  set m : ℝ≥0 := (⨍⁻ x in U, ‖f x‖ₑ ∂μ).toNNReal
  have hm_coe : (m : ℝ≥0∞) = ⨍⁻ x in U, ‖f x‖ₑ ∂μ := ENNReal.coe_toNNReal havg_lt_top.ne
  rcases eq_or_ne m 0 with hm0 | hm_ne0
  · simp only [hm0, mul_zero, h0, ENNReal.zero_rpow_of_pos hp_inv_pos]
    exact zero_le
  have hm_pos : 0 < m := pos_iff_ne_zero.2 hm_ne0
  let g : α → ℝ≥0∞ := hf_meas.mk (fun x ↦ ‖f x‖ₑ)
  have hg_meas : Measurable g := hf_meas.measurable_mk
  have hg_ae : (fun x ↦ ‖f x‖ₑ) =ᵐ[σ] g := hf_meas.ae_eq_mk
  have hint_g : ∫⁻ x, g x ∂σ = (m : ℝ≥0∞) * μ U := by
    rw [← lintegral_congr_ae hg_ae]
    have hset : ∫⁻ x, ‖f x‖ₑ ∂σ = ∫⁻ x in U, ‖f x‖ₑ ∂μ := rfl
    rw [hset, ← ENNReal.div_mul_cancel (b := ∫⁻ x in U, ‖f x‖ₑ ∂μ) hμU_ne0 hμU_top,
      ← setLAverage_eq, ← hm_coe]
  have hint_g_lt_top : ∫⁻ x, g x ∂σ < ∞ := by
    rw [hint_g]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hU_fin
  have havg_rhs : ⨍⁻ x in U, (extendPhi ψ ‖f x‖ₑ) ^ (1 / p) ∂μ =
      ⨍⁻ x in U, (extendPhi ψ (g x)) ^ (1 / p) ∂μ := by
    refine laverage_congr ?_
    exact hg_ae.mono fun _ hx ↦ congrArg (fun u ↦ extendPhi ψ u ^ (1 / p)) hx
  rw [havg_rhs]
  let m2 : ℝ≥0 := m / 2
  have hm2_pos : 0 < m2 := half_pos hm_pos
  have hm2_add : (m2 : ℝ≥0∞) + (m2 : ℝ≥0∞) = (m : ℝ≥0∞) := by
    rw [← ENNReal.coe_add]
    congr 1
    exact add_halves m
  let E : Set α := {x : α | (m2 : ℝ≥0∞) < g x}
  have hE_meas : MeasurableSet E := measurableSet_lt measurable_const hg_meas
  have hint_Ec : ∫⁻ x in Eᶜ, g x ∂σ ≤ (m2 : ℝ≥0∞) * μ U := by
    calc ∫⁻ x in Eᶜ, g x ∂σ
        ≤ ∫⁻ _ in Eᶜ, (m2 : ℝ≥0∞) ∂σ :=
          setLIntegral_mono' hE_meas.compl fun x hx ↦ not_lt.1 hx
      _ = (m2 : ℝ≥0∞) * σ Eᶜ := setLIntegral_const _ _
      _ ≤ (m2 : ℝ≥0∞) * σ univ := mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) zero_le
      _ = (m2 : ℝ≥0∞) * μ U := by rw [hσ_univ]
  have hint_sum : ∫⁻ x in E, g x ∂σ + ∫⁻ x in Eᶜ, g x ∂σ =
      (m2 : ℝ≥0∞) * μ U + (m2 : ℝ≥0∞) * μ U := by
    rw [lintegral_add_compl g hE_meas, hint_g, ← hm2_add, add_mul]
  have hint_E : (m2 : ℝ≥0∞) * μ U ≤ ∫⁻ x in E, g x ∂σ := by
    have hle : (m2 : ℝ≥0∞) * μ U + ∫⁻ x in Eᶜ, g x ∂σ ≤
        ∫⁻ x in E, g x ∂σ + ∫⁻ x in Eᶜ, g x ∂σ := by
      rw [hint_sum]
      exact add_le_add_right hint_Ec _
    have hEc_fin : ∫⁻ x in Eᶜ, g x ∂σ ≠ ∞ :=
      (hint_Ec.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hU_fin)).ne
    exact (ENNReal.add_le_add_iff_right hEc_fin).1 hle
  set lam : ℝ≥0 := (a ^ (2 / p))⁻¹
  have hlam_pos : 0 < lam := inv_pos.2 (NNReal.rpow_pos ha_pos)
  have hlam_le : lam ≤ 1 := inv_le_one_of_one_le₀ (NNReal.one_le_rpow hψ.1 (by positivity))
  have harg_eq : (2 * a ^ (2 / p))⁻¹ * m = lam * m2 := by
    dsimp only [lam, m2]
    rw [mul_inv, div_eq_mul_inv]
    ring
  rw [harg_eq]
  have hdil : ψ (lam * m2) ≤ (a : ℝ≥0∞)⁻¹ * ψ m2 := by
    have hmul := hψ.map_mul_le h0 hlam_le m2
    have hlam_p : (lam : ℝ≥0∞) ^ p = ((a : ℝ≥0∞)⁻¹) ^ (2 : ℝ) := by
      rw [← ENNReal.coe_rpow_of_ne_zero hlam_pos.ne']
      dsimp only [lam]
      rw [NNReal.inv_rpow, ← NNReal.rpow_mul, div_mul_cancel₀ _ hp_ne0,
        ENNReal.coe_inv (NNReal.rpow_pos ha_pos).ne',
        ENNReal.coe_rpow_of_ne_zero ha_pos.ne', ENNReal.rpow_two, ENNReal.inv_pow,
        ENNReal.rpow_two]
    have ha_ne0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ha_pos.ne'
    have ha_top : (a : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    calc ψ (lam * m2)
        ≤ (a : ℝ≥0∞) * (lam : ℝ≥0∞) ^ p * ψ m2 := hmul
      _ = ((a : ℝ≥0∞) * (((a : ℝ≥0∞)⁻¹) * ((a : ℝ≥0∞)⁻¹))) * ψ m2 := by
          rw [hlam_p, ENNReal.rpow_two, sq]
      _ = (a : ℝ≥0∞)⁻¹ * ψ m2 := by
          rw [← mul_assoc (a : ℝ≥0∞), ENNReal.mul_inv_cancel ha_ne0 ha_top, one_mul]
  rcases eq_or_ne (ψ (lam * m2)) ∞ with htop | hfin
  · have hσE_pos : 0 < σ E := by
      by_contra h0E
      push Not at h0E
      have h0E' : σ E = 0 := le_antisymm h0E zero_le
      have hzero_int : ∫⁻ x in E, g x ∂σ = 0 := by
        rw [show σ.restrict E = 0 by simp [h0E'], lintegral_zero_measure]
      rw [hzero_int] at hint_E
      exact not_lt_of_ge hint_E (ENNReal.mul_pos (ENNReal.coe_ne_zero.2 hm2_pos.ne') hμU_ne0)
    have hE_top : ∀ x ∈ E, (extendPhi ψ (g x)) ^ (1 / p) = ∞ := by
      intro x hxE
      have hle : ((lam * m2 : ℝ≥0) : ℝ≥0∞) ≤ g x := by
        calc ((lam * m2 : ℝ≥0) : ℝ≥0∞)
            ≤ (m2 : ℝ≥0∞) :=
              ENNReal.coe_le_coe.2 (mul_le_of_le_one_left (zero_le : (0 : ℝ≥0) ≤ m2) hlam_le)
          _ ≤ g x := hxE.le
      have hext : ∞ ≤ extendPhi ψ (g x) := by
        calc ∞ = extendPhi ψ (lam * m2) := htop.symm
          _ ≤ extendPhi ψ (g x) := Monotone.extendPhi hmono hle
      rw [top_unique hext, ENNReal.top_rpow_of_pos hp_inv_pos]
    have hrhs_top : ⨍⁻ x in U, (extendPhi ψ (g x)) ^ (1 / p) ∂μ = ∞ := by
      rw [setLAverage_eq]
      have hle_int : ∞ ≤ ∫⁻ x in U, (extendPhi ψ (g x)) ^ (1 / p) ∂μ := by
        calc ∞ = ∞ * σ E := (ENNReal.top_mul hσE_pos.ne').symm
          _ = ∫⁻ _ in E, (∞ : ℝ≥0∞) ∂σ := (setLIntegral_const _ _).symm
          _ = ∫⁻ x in E, (extendPhi ψ (g x)) ^ (1 / p) ∂σ :=
              setLIntegral_congr_fun hE_meas fun x hxE ↦ (hE_top x hxE).symm
          _ ≤ ∫⁻ x, (extendPhi ψ (g x)) ^ (1 / p) ∂σ := setLIntegral_le_lintegral _ _
      rw [top_unique hle_int, ENNReal.top_div]
      simp [hμU_top]
    rw [hrhs_top]
    exact le_top
  · have hψ_rpow_lt_top : (ψ (lam * m2)) ^ (1 / p) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hp_inv_pos.le hfin
    have hae_fin : ∀ᵐ x ∂σ, g x < ∞ := ae_lt_top hg_meas hint_g_lt_top.ne
    have hae_E : ∀ᵐ x ∂(σ.restrict E),
        (ψ (lam * m2)) ^ (1 / p) / (m2 : ℝ≥0∞) * g x ≤ (extendPhi ψ (g x)) ^ (1 / p) := by
      rw [ae_restrict_iff' hE_meas]
      filter_upwards [hae_fin] with x hx_fin hxE
      have hm2_lt_gx : (m2 : ℝ≥0∞) < g x := hxE
      lift g x to ℝ≥0 using hx_fin.ne with t ht
      have hm2_lt_t : m2 < t := ENNReal.coe_lt_coe.1 hm2_lt_gx
      have ht_pos : 0 < t := hm2_pos.trans hm2_lt_t
      have hq := hψ.2 hm2_pos hm2_lt_t
      have hq_rpow : (ψ m2) ^ (1 / p) / (m2 : ℝ≥0∞) ≤
          (a : ℝ≥0∞) ^ (1 / p) * ((ψ t) ^ (1 / p) / (t : ℝ≥0∞)) := by
        have h1 := ENNReal.rpow_le_rpow hq hp_inv_pos.le
        rw [ENNReal.div_rpow_of_nonneg _ _ hp_inv_pos.le,
          ENNReal.mul_rpow_of_nonneg _ _ hp_inv_pos.le,
          ENNReal.div_rpow_of_nonneg _ _ hp_inv_pos.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp_ne0, ENNReal.rpow_one, ENNReal.rpow_one] at h1
        exact h1
      have hdil_rpow : (ψ (lam * m2)) ^ (1 / p) ≤
          ((a : ℝ≥0∞)⁻¹) ^ (1 / p) * (ψ m2) ^ (1 / p) := by
        have h1 := ENNReal.rpow_le_rpow hdil hp_inv_pos.le
        rwa [ENNReal.mul_rpow_of_nonneg _ _ hp_inv_pos.le] at h1
      have ha_rpow_ne0 : (a : ℝ≥0∞) ^ (1 / p) ≠ 0 := by
        rw [← ENNReal.coe_rpow_of_ne_zero ha_pos.ne']
        exact ENNReal.coe_ne_zero.2 (NNReal.rpow_pos ha_pos).ne'
      have ha_rpow_top : (a : ℝ≥0∞) ^ (1 / p) ≠ ∞ := by
        rw [← ENNReal.coe_rpow_of_ne_zero ha_pos.ne']
        exact ENNReal.coe_ne_top
      have hcomb : (ψ (lam * m2)) ^ (1 / p) / (m2 : ℝ≥0∞) ≤ (ψ t) ^ (1 / p) / (t : ℝ≥0∞) := by
        calc (ψ (lam * m2)) ^ (1 / p) / (m2 : ℝ≥0∞)
            ≤ (((a : ℝ≥0∞)⁻¹) ^ (1 / p) * (ψ m2) ^ (1 / p)) / (m2 : ℝ≥0∞) :=
              ENNReal.div_le_div_right hdil_rpow _
          _ = ((a : ℝ≥0∞)⁻¹) ^ (1 / p) * ((ψ m2) ^ (1 / p) / (m2 : ℝ≥0∞)) :=
              mul_div_assoc _ _ _
          _ ≤ ((a : ℝ≥0∞)⁻¹) ^ (1 / p) *
                ((a : ℝ≥0∞) ^ (1 / p) * ((ψ t) ^ (1 / p) / (t : ℝ≥0∞))) :=
              mul_le_mul_of_nonneg_left hq_rpow zero_le
          _ = (((a : ℝ≥0∞) ^ (1 / p))⁻¹ * (a : ℝ≥0∞) ^ (1 / p)) *
                ((ψ t) ^ (1 / p) / (t : ℝ≥0∞)) := by
              rw [ENNReal.inv_rpow, mul_assoc]
          _ = (ψ t) ^ (1 / p) / (t : ℝ≥0∞) := by
              rw [ENNReal.inv_mul_cancel ha_rpow_ne0 ha_rpow_top, one_mul]
      have ht_ne0' : (t : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 ht_pos.ne'
      calc (ψ (lam * m2)) ^ (1 / p) / (m2 : ℝ≥0∞) * (t : ℝ≥0∞)
          ≤ ((ψ t) ^ (1 / p) / (t : ℝ≥0∞)) * (t : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_right hcomb zero_le
        _ = (extendPhi ψ t) ^ (1 / p) := by
            rw [extendPhi_coe, ENNReal.div_mul_cancel ht_ne0' ENNReal.coe_ne_top]
    have hc_top : (ψ (lam * m2)) ^ (1 / p) / (m2 : ℝ≥0∞) ≠ ∞ :=
      ENNReal.div_ne_top hψ_rpow_lt_top.ne (ENNReal.coe_ne_zero.2 hm2_pos.ne')
    have hm2_ne0' : (m2 : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hm2_pos.ne'
    have hint_le : (ψ (lam * m2)) ^ (1 / p) * μ U ≤
        ∫⁻ x, (extendPhi ψ (g x)) ^ (1 / p) ∂σ := by
      calc (ψ (lam * m2)) ^ (1 / p) * μ U
          = ((ψ (lam * m2)) ^ (1 / p) / (m2 : ℝ≥0∞)) * ((m2 : ℝ≥0∞) * μ U) := by
            rw [← mul_assoc, ENNReal.div_mul_cancel hm2_ne0' ENNReal.coe_ne_top]
        _ ≤ ((ψ (lam * m2)) ^ (1 / p) / (m2 : ℝ≥0∞)) * ∫⁻ x in E, g x ∂σ :=
            mul_le_mul_of_nonneg_left hint_E zero_le
        _ = ∫⁻ x in E, ((ψ (lam * m2)) ^ (1 / p) / (m2 : ℝ≥0∞) * g x) ∂σ :=
            (lintegral_const_mul' _ _ hc_top).symm
        _ ≤ ∫⁻ x in E, (extendPhi ψ (g x)) ^ (1 / p) ∂σ := lintegral_mono_ae hae_E
        _ ≤ ∫⁻ x, (extendPhi ψ (g x)) ^ (1 / p) ∂σ := setLIntegral_le_lintegral _ _
    rw [setLAverage_eq, ENNReal.le_div_iff_mul_le (Or.inl hμU_ne0) (Or.inl hμU_top)]
    exact hint_le

end JensenInequality

section ConcreteWitnesses

private lemma sq_convex_nnreal (a b t₁ t₂ : ℝ≥0) (ht : t₁ + t₂ = 1) :
    (t₁ * a + t₂ * b) ^ (2 : ℕ) ≤ t₁ * a ^ (2 : ℕ) + t₂ * b ^ (2 : ℕ) := by
  rw [← NNReal.coe_le_coe]
  push_cast
  have htR : (t₁ : ℝ) + (t₂ : ℝ) = 1 := by exact_mod_cast ht
  have hsq : 0 ≤ (t₁ : ℝ) * (t₂ : ℝ) * ((a : ℝ) - (b : ℝ)) ^ 2 := by positivity
  nlinarith

private lemma sq_isConvexPhiFunction :
    IsConvexPhiFunction (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ (2 : ℕ)) := by
  have h0 : ((0 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) = 0 := by simp
  have hconv : ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
      ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) ≤
        (t₁ : ℝ≥0∞) * (a : ℝ≥0∞) ^ (2 : ℕ) + (t₂ : ℝ≥0∞) * (b : ℝ≥0∞) ^ (2 : ℕ) := by
    intro a b t₁ t₂ ht
    have h := ENNReal.coe_le_coe.2 (sq_convex_nnreal a b t₁ t₂ ht)
    simpa [ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_mul] using h
  have hinc : HasIncQuotient 1 (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ (2 : ℕ)) :=
    hasIncQuotient_one_of_convex_of_map_zero h0 hconv
  have hcont : Continuous (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ (2 : ℕ)) := by fun_prop
  have htop : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ (2 : ℕ)) atTop (𝓝 ∞) := by
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]
    intro M
    filter_upwards [eventually_gt_atTop (max 1 M)] with t ht
    have ht1 : 1 < t := (le_max_left 1 M).trans_lt ht
    have htM : M < t := (le_max_right 1 M).trans_lt ht
    have hsq : t < t ^ (2 : ℕ) := by
      rw [sq]
      exact lt_mul_of_one_lt_left (zero_lt_one.trans ht1) ht1
    exact ENNReal.coe_lt_coe.2 (htM.trans hsq)
  refine ⟨⟨1, ⟨⟨fun _ _ hst ↦ pow_le_pow_left' (ENNReal.coe_le_coe.2 hst) 2, h0,
    by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds, htop⟩,
    hinc.hasAlmostIncQuotientWith⟩⟩, fun t ↦ hcont.continuousAt.continuousWithinAt, hconv⟩

private lemma isGenConvexPhiFunction_of_forall {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0 → ℝ≥0∞}
    (hsec : ∀ x : α, IsConvexPhiFunction (φ x))
    (hmeas : ∀ g : α → ℝ≥0, AEMeasurable g μ → AEMeasurable (fun x ↦ φ x (g x)) μ) :
    IsGenConvexPhiFunction μ φ :=
  ⟨⟨1, ⟨Eventually.of_forall fun x ↦ (hsec x).1.isPhiPrefunction, hmeas⟩,
    ⟨le_rfl, Eventually.of_forall fun x ↦ (hsec x).hasIncQuotient_one.hasAlmostIncQuotientWith.2⟩⟩,
    Eventually.of_forall fun x ↦
      ⟨(hsec x).continuousWithinAt_Iic, fun _ _ _ _ ht ↦ (hsec x).convex_le ht⟩⟩

/-- Double-phase Musielak--Orlicz profile `φ(x, t) = t ^ 2 + t / (1 + x ^ 2)` on `ℝ`. -/
@[expose] def doublePhaseDecayPhi (x : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  (t : ℝ≥0∞) ^ (2 : ℕ) + (t : ℝ≥0∞) / ENNReal.ofReal (1 + x ^ 2)

/-- Pointwise evaluation of `PaperLib.MeasureTheory.doublePhaseDecayPhi`. -/
@[simp, grind =] theorem doublePhaseDecayPhi_apply (x : ℝ) (t : ℝ≥0) :
    doublePhaseDecayPhi x t =
      (t : ℝ≥0∞) ^ (2 : ℕ) + (t : ℝ≥0∞) / ENNReal.ofReal (1 + x ^ 2) := rfl

/-- `doublePhaseDecayPhi` is a generalized convex `Φ`-function on `(ℝ, volume)`. -/
theorem isGenConvexPhiFunction_doublePhaseDecayPhi :
    IsGenConvexPhiFunction volume doublePhaseDecayPhi := by
  have hsq := sq_isConvexPhiFunction
  have hsec : ∀ x : ℝ, IsConvexPhiFunction (doublePhaseDecayPhi x) := by
    intro x
    set c : ℝ≥0∞ := ENNReal.ofReal (1 + x ^ 2)
    have h0 : doublePhaseDecayPhi x 0 = 0 := by simp [doublePhaseDecayPhi]
    have hconv : ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
        doublePhaseDecayPhi x (t₁ * a + t₂ * b) ≤
          (t₁ : ℝ≥0∞) * doublePhaseDecayPhi x a + (t₂ : ℝ≥0∞) * doublePhaseDecayPhi x b := by
      intro a b t₁ t₂ ht
      have h1 := hsq.convex_le ht (a := a) (b := b)
      have h2 : ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞) / c =
          (t₁ : ℝ≥0∞) * ((a : ℝ≥0∞) / c) + (t₂ : ℝ≥0∞) * ((b : ℝ≥0∞) / c) := by
        simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.add_div, mul_div_assoc]
      calc doublePhaseDecayPhi x (t₁ * a + t₂ * b)
          = ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) +
              ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞) / c := rfl
        _ ≤ ((t₁ : ℝ≥0∞) * (a : ℝ≥0∞) ^ (2 : ℕ) + (t₂ : ℝ≥0∞) * (b : ℝ≥0∞) ^ (2 : ℕ)) +
              ((t₁ : ℝ≥0∞) * ((a : ℝ≥0∞) / c) + (t₂ : ℝ≥0∞) * ((b : ℝ≥0∞) / c)) :=
            add_le_add h1 h2.le
        _ = (t₁ : ℝ≥0∞) * doublePhaseDecayPhi x a + (t₂ : ℝ≥0∞) * doublePhaseDecayPhi x b := by
            dsimp only [doublePhaseDecayPhi, c]
            ring
    have hinc : HasIncQuotient 1 (doublePhaseDecayPhi x) :=
      hasIncQuotient_one_of_convex_of_map_zero h0 hconv
    have hmono : Monotone (doublePhaseDecayPhi x) := fun _ _ hst ↦
      add_le_add (pow_le_pow_left' (ENNReal.coe_le_coe.2 hst) 2)
        (ENNReal.div_le_div_right (ENNReal.coe_le_coe.2 hst) _)
    let c₀ : ℝ≥0 := ⟨1 + x ^ 2, by positivity⟩
    have hc₀_pos : 0 < c₀ := by
      rw [← NNReal.coe_pos]
      exact (by positivity : (0 : ℝ) < 1 + x ^ 2)
    have hcont : Continuous (doublePhaseDecayPhi x) := by
      have heq : doublePhaseDecayPhi x =
          fun t : ℝ≥0 ↦ ((t ^ (2 : ℕ) + t / c₀ : ℝ≥0) : ℝ≥0∞) := by
        ext t
        have hc_coe : (c₀ : ℝ≥0∞) = ENNReal.ofReal (1 + x ^ 2) := ENNReal.ofReal_coe_nnreal.symm
        simp only [doublePhaseDecayPhi_apply, ENNReal.coe_add, ENNReal.coe_pow,
          ENNReal.coe_div hc₀_pos.ne', hc_coe]
      rw [heq]
      exact ENNReal.continuous_coe.comp (by fun_prop)
    have htop : Tendsto (doublePhaseDecayPhi x) atTop (𝓝 ∞) := by
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      filter_upwards [hsq.1.isPhiPrefunction.tendsto_atTop.eventually
        (Ioi_mem_nhds ENNReal.coe_lt_top)] with t ht
      exact ht.trans_le le_self_add
    refine ⟨⟨1, ⟨⟨hmono, h0, by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds, htop⟩,
      hinc.hasAlmostIncQuotientWith⟩⟩,
      fun t ↦ hcont.continuousAt.continuousWithinAt, fun a b t₁ t₂ ht ↦ hconv a b t₁ t₂ ht⟩
  refine isGenConvexPhiFunction_of_forall hsec fun g hg ↦ ?_
  have hg_coe : AEMeasurable (fun x : ℝ ↦ (g x : ℝ≥0∞)) volume :=
    ENNReal.continuous_coe.measurable.comp_aemeasurable hg
  have hc_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (1 + x ^ 2)) := by fun_prop
  exact (hg_coe.pow_const 2).add (hg_coe.div hc_meas.aemeasurable)

/-- `doublePhaseDecayPhi` satisfies `(A0)` on `(ℝ, volume)` with `β₀ = 1 / 2`. -/
theorem hasMusielakA0_doublePhaseDecayPhi :
    HasMusielakA0 volume doublePhaseDecayPhi := by
  refine ⟨1 / 2, by norm_num, by norm_num, Eventually.of_forall fun x ↦ ⟨?_, ?_⟩⟩
  · have hc_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + x ^ 2) :=
      ENNReal.one_le_ofReal.2 (by nlinarith [sq_nonneg x])
    have hdiv_le : ((1 / 2 : ℝ≥0) : ℝ≥0∞) / ENNReal.ofReal (1 + x ^ 2) ≤ (1 / 2 : ℝ≥0∞) := by
      calc ((1 / 2 : ℝ≥0) : ℝ≥0∞) / ENNReal.ofReal (1 + x ^ 2)
          ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) / 1 := ENNReal.div_le_div_left hc_ge1 _
        _ = (1 / 2 : ℝ≥0∞) := by norm_num
    have hsq_le : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) ≤ (1 / 4 : ℝ≥0∞) := by
      calc ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ)
          = (((1 / 2 : ℝ≥0) ^ (2 : ℕ) : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_pow _ 2).symm
        _ ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 (by norm_num)
        _ = (1 / 4 : ℝ≥0∞) := by norm_num
    have h34 : (1 / 4 + 1 / 2 : ℝ≥0) ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      push_cast
      norm_num
    calc doublePhaseDecayPhi x (1 / 2)
        = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) +
            ((1 / 2 : ℝ≥0) : ℝ≥0∞) / ENNReal.ofReal (1 + x ^ 2) := rfl
      _ ≤ (1 / 4 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) := add_le_add hsq_le hdiv_le
      _ = (((1 / 4 + 1 / 2 : ℝ≥0)) : ℝ≥0∞) := by simp [ENNReal.coe_add]
      _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.2 h34
  · have hinv : (1 / 2 : ℝ≥0)⁻¹ = 2 := by norm_num
    rw [hinv, doublePhaseDecayPhi_apply]
    calc (1 : ℝ≥0∞) ≤ ((2 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) := by norm_num
      _ ≤ ((2 : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) +
            ((2 : ℝ≥0) : ℝ≥0∞) / ENNReal.ofReal (1 + x ^ 2) := le_self_add

/-- `doublePhaseDecayPhi` satisfies `(A2)` on `(ℝ, volume)`. -/
theorem hasMusielakA2_doublePhaseDecayPhi :
    HasMusielakA2 volume volume doublePhaseDecayPhi := by
  intro s hs
  let h : ℝ → ℝ≥0 := fun x ↦ ⟨Real.sqrt (s : ℝ) / (1 + x ^ 2), by positivity⟩
  have hh_meas : Measurable h := by
    refine Measurable.subtype_mk ?_
    fun_prop
  have hh_coe : ∀ x : ℝ, (h x : ℝ≥0∞) =
      ENNReal.ofReal (Real.sqrt (s : ℝ)) / ENNReal.ofReal (1 + x ^ 2) := by
    intro x
    have hpos : 0 < 1 + x ^ 2 := by positivity
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (Real.sqrt (s : ℝ) / (1 + x ^ 2)) = _
    rw [ENNReal.ofReal_div_of_pos hpos]
  have hh_int : ∫⁻ x : ℝ, (h x : ℝ≥0∞) ∂volume < ∞ := by
    have hfun : (fun x : ℝ ↦ (h x : ℝ≥0∞)) =
        fun x : ℝ ↦ ENNReal.ofReal (Real.sqrt (s : ℝ) * (1 + x ^ 2)⁻¹) := by
      ext x
      rw [hh_coe, ← ENNReal.ofReal_div_of_pos (by positivity : 0 < 1 + x ^ 2), div_eq_mul_inv]
    rw [hfun]
    have hintR : Integrable (fun x : ℝ ↦ Real.sqrt (s : ℝ) * (1 + x ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hintR
      (Eventually.of_forall fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  have hh_top : eLpNorm (fun x : ℝ ↦ (h x : ℝ≥0∞)) ∞ volume < ∞ := by
    have hh_ae : AEStronglyMeasurable (fun x : ℝ ↦ (h x : ℝ≥0∞)) volume :=
      (ENNReal.continuous_coe.measurable.comp hh_meas).aestronglyMeasurable
    rw [eLpNorm_exponent_top hh_ae, eLpNormEssSup_eq_essSup_eNorm]
    simp only [eNorm_eq_self]
    refine essSup_le_iSup.trans_lt ?_
    refine iSup_lt_iff.2 ⟨ENNReal.ofReal (Real.sqrt (s : ℝ)), ENNReal.ofReal_lt_top, fun x ↦ ?_⟩
    rw [hh_coe]
    have hc_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + x ^ 2) :=
      ENNReal.one_le_ofReal.2 (by nlinarith [sq_nonneg x])
    calc ENNReal.ofReal (Real.sqrt (s : ℝ)) / ENNReal.ofReal (1 + x ^ 2)
        ≤ ENNReal.ofReal (Real.sqrt (s : ℝ)) / 1 := ENNReal.div_le_div_left hc_ge1 _
      _ = ENNReal.ofReal (Real.sqrt (s : ℝ)) := div_one _
  refine ⟨hs, 1, zero_lt_one, le_rfl, h, hh_meas.aemeasurable, hh_int, hh_top,
    Eventually.of_forall fun x ↦ Eventually.of_forall fun y t ht ↦ ?_⟩
  rw [one_mul]
  have ht_sq : ((t ^ (2 : ℕ) : ℝ≥0) : ℝ≥0∞) ≤ (s : ℝ≥0∞) := by
    have hle : ((t : ℝ≥0∞) ^ (2 : ℕ)) ≤ (s : ℝ≥0∞) := le_self_add.trans ht
    simpa [ENNReal.coe_pow] using hle
  have ht_le_sqrt : (t : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt (s : ℝ)) := by
    have htR : (t : ℝ) ≤ Real.sqrt (s : ℝ) := by
      have htsqR : (t : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast ENNReal.coe_le_coe.1 ht_sq
      exact Real.le_sqrt_of_sq_le htsqR
    calc (t : ℝ≥0∞) = ENNReal.ofReal (t : ℝ) := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (Real.sqrt (s : ℝ)) := ENNReal.ofReal_le_ofReal htR
  calc doublePhaseDecayPhi x t
      = (t : ℝ≥0∞) ^ (2 : ℕ) + (t : ℝ≥0∞) / ENNReal.ofReal (1 + x ^ 2) := rfl
    _ ≤ (t : ℝ≥0∞) ^ (2 : ℕ) + (h x : ℝ≥0∞) := by
        rw [hh_coe]
        exact add_le_add_right (ENNReal.div_le_div_right ht_le_sqrt _) _
    _ ≤ doublePhaseDecayPhi y t + (h x : ℝ≥0∞) + (h y : ℝ≥0∞) := by
        dsimp only [doublePhaseDecayPhi]
        exact (add_le_add_left (le_self_add : (t : ℝ≥0∞) ^ (2 : ℕ) ≤ _) _).trans le_self_add

/-- Coercively weighted Musielak--Orlicz profile `φ(x, t) = (1 + |x|) * t ^ 2` on `ℝ`. -/
@[expose] def coerciveWeightedPowerPhi (x : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + |x|) * (t : ℝ≥0∞) ^ (2 : ℕ)

/-- Pointwise evaluation of `PaperLib.MeasureTheory.coerciveWeightedPowerPhi`. -/
@[simp, grind =] theorem coerciveWeightedPowerPhi_apply (x : ℝ) (t : ℝ≥0) :
    coerciveWeightedPowerPhi x t = ENNReal.ofReal (1 + |x|) * (t : ℝ≥0∞) ^ (2 : ℕ) := rfl

/-- `coerciveWeightedPowerPhi` is a generalized convex `Φ`-function on `(ℝ, volume)`. -/
theorem isGenConvexPhiFunction_coerciveWeightedPowerPhi :
    IsGenConvexPhiFunction volume coerciveWeightedPowerPhi := by
  have hsq := sq_isConvexPhiFunction
  have hsec : ∀ x : ℝ, IsConvexPhiFunction (coerciveWeightedPowerPhi x) := by
    intro x
    set w : ℝ≥0∞ := ENNReal.ofReal (1 + |x|)
    have hw_pos : 0 < w := ENNReal.ofReal_pos.2 (by positivity)
    have hw_ne0 : w ≠ 0 := hw_pos.ne'
    have h0 : coerciveWeightedPowerPhi x 0 = 0 := by simp [coerciveWeightedPowerPhi]
    have hconv : ∀ a b t₁ t₂ : ℝ≥0, t₁ + t₂ = 1 →
        coerciveWeightedPowerPhi x (t₁ * a + t₂ * b) ≤
          (t₁ : ℝ≥0∞) * coerciveWeightedPowerPhi x a +
            (t₂ : ℝ≥0∞) * coerciveWeightedPowerPhi x b := by
      intro a b t₁ t₂ ht
      calc coerciveWeightedPowerPhi x (t₁ * a + t₂ * b)
          = w * ((t₁ * a + t₂ * b : ℝ≥0) : ℝ≥0∞) ^ (2 : ℕ) := rfl
        _ ≤ w * ((t₁ : ℝ≥0∞) * (a : ℝ≥0∞) ^ (2 : ℕ) + (t₂ : ℝ≥0∞) * (b : ℝ≥0∞) ^ (2 : ℕ)) :=
            mul_le_mul_of_nonneg_left (hsq.convex_le ht) zero_le
        _ = (t₁ : ℝ≥0∞) * coerciveWeightedPowerPhi x a +
              (t₂ : ℝ≥0∞) * coerciveWeightedPowerPhi x b := by
            dsimp only [coerciveWeightedPowerPhi, w]
            ring
    have hinc : HasIncQuotient 1 (coerciveWeightedPowerPhi x) :=
      hasIncQuotient_one_of_convex_of_map_zero h0 hconv
    have hmono : Monotone (coerciveWeightedPowerPhi x) := fun _ _ hst ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left' (ENNReal.coe_le_coe.2 hst) 2) zero_le
    let w₀ : ℝ≥0 := ⟨1 + |x|, by positivity⟩
    have hcont : Continuous (coerciveWeightedPowerPhi x) := by
      have heq : coerciveWeightedPowerPhi x =
          fun t : ℝ≥0 ↦ ((w₀ * t ^ (2 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
        ext t
        have hw_coe : (w₀ : ℝ≥0∞) = ENNReal.ofReal (1 + |x|) := ENNReal.ofReal_coe_nnreal.symm
        simp only [coerciveWeightedPowerPhi_apply, ENNReal.coe_mul, ENNReal.coe_pow, hw_coe]
      rw [heq]
      exact ENNReal.continuous_coe.comp (by fun_prop)
    have htop : Tendsto (coerciveWeightedPowerPhi x) atTop (𝓝 ∞) := by
      have hw_top : w ≠ ∞ := ENNReal.ofReal_ne_top
      have h1 : Tendsto (fun t : ℝ≥0 ↦ w * (t : ℝ≥0∞) ^ (2 : ℕ)) atTop (𝓝 (w * ∞)) :=
        ENNReal.Tendsto.const_mul hsq.1.isPhiPrefunction.tendsto_atTop (Or.inr hw_top)
      have heq_w : coerciveWeightedPowerPhi x = fun t : ℝ≥0 ↦ w * (t : ℝ≥0∞) ^ (2 : ℕ) := rfl
      rw [heq_w, ← ENNReal.mul_top hw_ne0]
      exact h1
    refine ⟨⟨1, ⟨⟨hmono, h0, by simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds, htop⟩,
      hinc.hasAlmostIncQuotientWith⟩⟩,
      fun t ↦ hcont.continuousAt.continuousWithinAt, fun a b t₁ t₂ ht ↦ hconv a b t₁ t₂ ht⟩
  refine isGenConvexPhiFunction_of_forall hsec fun g hg ↦ ?_
  have hg_coe : AEMeasurable (fun x : ℝ ↦ (g x : ℝ≥0∞)) volume :=
    ENNReal.continuous_coe.measurable.comp_aemeasurable hg
  have hw_meas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (1 + |x|)) := by fun_prop
  exact hw_meas.aemeasurable.mul (hg_coe.pow_const 2)

/-- `coerciveWeightedPowerPhi` fails `(A0)` on `(ℝ, volume)`. -/
theorem not_hasMusielakA0_coerciveWeightedPowerPhi :
    ¬ HasMusielakA0 volume coerciveWeightedPowerPhi := by
  rintro ⟨β₀, hβ₀_pos, _, hae⟩
  set R : ℝ := ((β₀ : ℝ)⁻¹) ^ (2 : ℕ)
  have hvol_ne0 : volume (Ioi R) ≠ 0 := by
    rw [Real.volume_Ioi]
    exact ENNReal.top_ne_zero
  have hgt : ∀ x ∈ Ioi R, (1 : ℝ≥0∞) < coerciveWeightedPowerPhi x β₀ := by
    intro x hx
    have hR_nonneg : 0 ≤ R := sq_nonneg _
    have hx_pos : 0 < x := hR_nonneg.trans_lt hx
    have hβR_ne0 : (β₀ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hβ₀_pos.ne'
    have hreal : (1 : ℝ) < (1 + |x|) * (β₀ : ℝ) ^ (2 : ℕ) := by
      rw [abs_of_pos hx_pos]
      have hRx : ((β₀ : ℝ)⁻¹) ^ (2 : ℕ) < x := hx
      have hmul : (((β₀ : ℝ)⁻¹) ^ (2 : ℕ)) * (β₀ : ℝ) ^ (2 : ℕ) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hβR_ne0, one_pow]
      nlinarith [sq_pos_of_ne_zero hβR_ne0]
    have henn : (1 : ℝ≥0∞) < ENNReal.ofReal ((1 + |x|) * (β₀ : ℝ) ^ (2 : ℕ)) :=
      ENNReal.one_lt_ofReal.2 hreal
    rw [ENNReal.ofReal_mul (by positivity)] at henn
    simpa [coerciveWeightedPowerPhi, ENNReal.ofReal_coe_nnreal] using henn
  have hae_Ioi : ∀ᵐ x ∂volume, x ∈ Ioi R → False := by
    filter_upwards [hae] with x ⟨hx₁, _⟩ hxR
    exact not_lt_of_ge hx₁ (hgt x hxR)
  have hsub : Ioi R ⊆ {x : ℝ | ¬ (x ∈ Ioi R → False)} := fun x hx h ↦ h hx
  exact hvol_ne0 (measure_mono_null hsub (ae_iff.1 hae_Ioi))

/-- Two-regime step-exponent Musielak--Orlicz profile equal to `t` for `x < 0` and `t ^ 2` for
`0 ≤ x`. -/
@[expose] def stepExponentPhi (x : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  if x < 0 then (t : ℝ≥0∞) else (t : ℝ≥0∞) ^ (2 : ℕ)

/-- Pointwise evaluation of `PaperLib.MeasureTheory.stepExponentPhi`. -/
@[simp, grind =] theorem stepExponentPhi_apply (x : ℝ) (t : ℝ≥0) :
    stepExponentPhi x t = if x < 0 then (t : ℝ≥0∞) else (t : ℝ≥0∞) ^ (2 : ℕ) := rfl

/-- `stepExponentPhi` is a generalized convex `Φ`-function on `(ℝ, volume)`. -/
theorem isGenConvexPhiFunction_stepExponentPhi :
    IsGenConvexPhiFunction volume stepExponentPhi := by
  have hlin := isConvexPhiFunction_coe
  have hsq := sq_isConvexPhiFunction
  have hsec : ∀ x : ℝ, IsConvexPhiFunction (stepExponentPhi x) := by
    intro x
    by_cases hx : x < 0
    · have heq : stepExponentPhi x = fun t : ℝ≥0 ↦ (t : ℝ≥0∞) := by
        ext t; simp [stepExponentPhi, hx]
      rwa [heq]
    · have heq : stepExponentPhi x = fun t : ℝ≥0 ↦ (t : ℝ≥0∞) ^ (2 : ℕ) := by
        ext t; simp [stepExponentPhi, hx]
      rwa [heq]
  refine isGenConvexPhiFunction_of_forall hsec fun g hg ↦ ?_
  have hg_coe : AEMeasurable (fun x : ℝ ↦ (g x : ℝ≥0∞)) volume :=
    ENNReal.continuous_coe.measurable.comp_aemeasurable hg
  have hfun : (fun x : ℝ ↦ stepExponentPhi x (g x)) =
      fun x : ℝ ↦ if x ∈ Iio (0 : ℝ) then (g x : ℝ≥0∞) else (g x : ℝ≥0∞) ^ (2 : ℕ) := rfl
  rw [hfun]
  have hmeas_ite : Measurable (fun x : ℝ ↦
      if x ∈ Iio (0 : ℝ) then hg_coe.mk _ x else (hg_coe.mk _ x) ^ (2 : ℕ)) :=
    Measurable.ite measurableSet_Iio hg_coe.measurable_mk (hg_coe.measurable_mk.pow_const 2)
  refine hmeas_ite.aemeasurable.congr ?_
  filter_upwards [hg_coe.ae_eq_mk] with x hx
  by_cases hlt : x ∈ Iio (0 : ℝ) <;> simp [hlt, hx]

/-- `stepExponentPhi` satisfies `(Inc)_1` on `(ℝ, volume)`. -/
theorem hasIncQuotientOn_stepExponentPhi :
    HasIncQuotientOn volume 1 stepExponentPhi :=
  IsGenConvexPhiFunction.hasIncQuotientOn_one isGenConvexPhiFunction_stepExponentPhi

/-- `stepExponentPhi` satisfies `(A0)` on `(ℝ, volume)` with `β₀ = 1`. -/
theorem hasMusielakA0_stepExponentPhi :
    HasMusielakA0 volume stepExponentPhi := by
  refine ⟨1, zero_lt_one, le_rfl, Eventually.of_forall fun x ↦ ?_⟩
  by_cases hx : x < 0 <;> simp [stepExponentPhi, hx]

/-- `stepExponentPhi` fails `(A2)` on `(ℝ, volume)`. -/
theorem not_hasMusielakA2_stepExponentPhi :
    ¬ HasMusielakA2 volume volume stepExponentPhi := by
  intro hA2
  have hgen := isGenConvexPhiFunction_stepExponentPhi
  obtain ⟨β₂, hβ₂_pos, hβ₂_le, h, hh_meas, hh_int, _, S, _hS_meas, hS_compl, hS_bound⟩ :=
    (hA2 1 zero_lt_one).exists_single_set_upgrade
      (hgen.1.isGenPhiPrefunction.ae_isPhiPrefunction.mono fun _ hx ↦ hx.monotone)
      (hgen.1.isGenPhiPrefunction.ae_isPhiPrefunction.mono fun _ hx ↦ hx.map_zero)
      (by norm_num : (1 / 2 : ℝ≥0) < 1)
  set b : ℝ≥0 := 1 / 2 * β₂
  have hb_pos : 0 < b := mul_pos (by norm_num) hβ₂_pos
  have hb_le : b ≤ 1 / 2 := mul_le_of_le_one_right (by norm_num) hβ₂_le
  set t₀ : ℝ≥0 := 1 / 2 * b
  have ht₀_pos : 0 < t₀ := mul_pos (by norm_num) hb_pos
  have ht₀_le1 : t₀ ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    have hbR : (b : ℝ) ≤ 1 / 2 := by exact_mod_cast hb_le
    change (1 / 2 : ℝ) * (b : ℝ) ≤ 1
    linarith
  set ε : ℝ≥0 := (1 / 3) * t₀ ^ (2 : ℕ)
  have hε_pos : 0 < ε := mul_pos (by norm_num) (pow_pos ht₀_pos 2)
  have hε_ne0 : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε_pos.ne'
  let big : Set ℝ := {x : ℝ | (ε : ℝ≥0∞) ≤ (h x : ℝ≥0∞)}
  have hbig_fin : volume big < ∞ := by
    have hmarkov := mul_meas_ge_le_lintegral₀
      (ENNReal.continuous_coe.measurable.comp_aemeasurable hh_meas) (ε : ℝ≥0∞)
    have hmul_lt : (ε : ℝ≥0∞) * volume big < ∞ := hmarkov.trans_lt hh_int
    rcases ENNReal.mul_lt_top_iff.1 hmul_lt with ⟨_, hfin⟩ | h0 | h0
    · exact hfin
    · exact absurd h0 hε_ne0
    · simp [h0]
  have hex_x₀ : ∃ x₀ : ℝ, x₀ < 0 ∧ x₀ ∈ S ∧ (h x₀ : ℝ≥0∞) < (ε : ℝ≥0∞) := by
    have hsub : Iio (0 : ℝ) ⊆ ((Iio (0 : ℝ) ∩ S) \ big) ∪ Sᶜ ∪ big := by
      intro x hx
      by_cases hxS : x ∈ S
      · by_cases hxB : x ∈ big
        · exact Or.inr hxB
        · exact Or.inl (Or.inl ⟨⟨hx, hxS⟩, hxB⟩)
      · exact Or.inl (Or.inr hxS)
    have hne : ((Iio (0 : ℝ) ∩ S) \ big).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      have hle : volume (Iio (0 : ℝ)) ≤ volume big := by
        calc volume (Iio (0 : ℝ))
            ≤ volume (((Iio (0 : ℝ) ∩ S) \ big) ∪ Sᶜ ∪ big) := measure_mono (μ := volume) hsub
          _ = volume (Sᶜ ∪ big) := by rw [hemp, empty_union]
          _ ≤ volume Sᶜ + volume big := measure_union_le _ _
          _ = volume big := by rw [hS_compl, zero_add]
      rw [Real.volume_Iio] at hle
      exact not_lt_of_ge hle hbig_fin
    obtain ⟨x₀, ⟨hx₀_neg, hx₀_S⟩, hx₀_nB⟩ := hne
    exact ⟨x₀, hx₀_neg, hx₀_S, not_le.1 hx₀_nB⟩
  have hex_y₀ : ∃ y₀ : ℝ, 0 ≤ y₀ ∧ y₀ ∈ S ∧ (h y₀ : ℝ≥0∞) < (ε : ℝ≥0∞) := by
    have hsub : Ici (0 : ℝ) ⊆ ((Ici (0 : ℝ) ∩ S) \ big) ∪ Sᶜ ∪ big := by
      intro y hy
      by_cases hyS : y ∈ S
      · by_cases hyB : y ∈ big
        · exact Or.inr hyB
        · exact Or.inl (Or.inl ⟨⟨hy, hyS⟩, hyB⟩)
      · exact Or.inl (Or.inr hyS)
    have hne : ((Ici (0 : ℝ) ∩ S) \ big).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      have hle : volume (Ici (0 : ℝ)) ≤ volume big := by
        calc volume (Ici (0 : ℝ))
            ≤ volume (((Ici (0 : ℝ) ∩ S) \ big) ∪ Sᶜ ∪ big) := measure_mono (μ := volume) hsub
          _ = volume (Sᶜ ∪ big) := by rw [hemp, empty_union]
          _ ≤ volume Sᶜ + volume big := measure_union_le _ _
          _ = volume big := by rw [hS_compl, zero_add]
      rw [Real.volume_Ici] at hle
      exact not_lt_of_ge hle hbig_fin
    obtain ⟨y₀, ⟨hy₀_nonneg, hy₀_S⟩, hy₀_nB⟩ := hne
    exact ⟨y₀, hy₀_nonneg, hy₀_S, not_le.1 hy₀_nB⟩
  obtain ⟨x₀, hx₀_neg, hx₀_S, hx₀_h⟩ := hex_x₀
  obtain ⟨y₀, hy₀_nonneg, hy₀_S, hy₀_h⟩ := hex_y₀
  have hy₀_le1 : stepExponentPhi y₀ t₀ ≤ 1 := by
    have hy₀_eq : stepExponentPhi y₀ t₀ = (t₀ : ℝ≥0∞) ^ (2 : ℕ) := by
      dsimp only [stepExponentPhi]
      exact ite_eq_right_iff.2 fun hlt ↦ False.elim (not_lt.2 hy₀_nonneg hlt)
    rw [hy₀_eq]
    have hpow : t₀ ^ (2 : ℕ) ≤ 1 := pow_le_one₀ (zero_le : (0 : ℝ≥0) ≤ t₀) ht₀_le1
    exact_mod_cast hpow
  have hbound := hS_bound x₀ hx₀_S y₀ hy₀_S t₀ hy₀_le1
  have hx₀_eq : stepExponentPhi x₀ (b * t₀) = ((b * t₀ : ℝ≥0) : ℝ≥0∞) := by
    dsimp only [stepExponentPhi]
    exact ite_eq_left_iff.2 fun hnot ↦ False.elim (hnot hx₀_neg)
  have hy₀_eq' : stepExponentPhi y₀ t₀ = (t₀ : ℝ≥0∞) ^ (2 : ℕ) := by
    dsimp only [stepExponentPhi]
    exact ite_eq_right_iff.2 fun hlt ↦ False.elim (not_lt.2 hy₀_nonneg hlt)
  rw [hx₀_eq, hy₀_eq'] at hbound
  have hbt₀ : b * t₀ = 2 * t₀ ^ (2 : ℕ) := by
    dsimp only [t₀]
    ring
  rw [hbt₀] at hbound
  have hstrict :
      ((t₀ : ℝ≥0∞) ^ (2 : ℕ) + (h x₀ : ℝ≥0∞) + (h y₀ : ℝ≥0∞)) <
        ((2 * t₀ ^ (2 : ℕ) : ℝ≥0) : ℝ≥0∞) := by
    have hsum_lt : ((t₀ : ℝ≥0∞) ^ (2 : ℕ) + (h x₀ : ℝ≥0∞) + (h y₀ : ℝ≥0∞)) <
        ((t₀ : ℝ≥0∞) ^ (2 : ℕ) + (ε : ℝ≥0∞) + (ε : ℝ≥0∞)) := by
      have h1 : (t₀ : ℝ≥0∞) ^ (2 : ℕ) + (h x₀ : ℝ≥0∞) ≤
          (t₀ : ℝ≥0∞) ^ (2 : ℕ) + (ε : ℝ≥0∞) := add_le_add_right hx₀_h.le _
      exact ENNReal.add_lt_add_of_le_of_lt
        (ENNReal.add_lt_top.2 ⟨ENNReal.pow_lt_top ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩).ne
        h1 hy₀_h
    have hrhs_eq : ((t₀ : ℝ≥0∞) ^ (2 : ℕ) + (ε : ℝ≥0∞) + (ε : ℝ≥0∞)) =
        (((t₀ ^ (2 : ℕ) + ε + ε : ℝ≥0)) : ℝ≥0∞) := by
      simp [ENNReal.coe_add, ENNReal.coe_pow]
    rw [hrhs_eq] at hsum_lt
    refine hsum_lt.trans_le (ENNReal.coe_le_coe.2 ?_)
    rw [← NNReal.coe_le_coe]
    push_cast
    dsimp only [ε]
    push_cast
    have ht₀_sq_pos : 0 < (t₀ : ℝ) ^ (2 : ℕ) := pow_pos (NNReal.coe_pos.2 ht₀_pos) 2
    nlinarith
  exact not_lt_of_ge hbound hstrict

end ConcreteWitnesses

end PaperLib.MeasureTheory
