module

public import PaperLib.Probability.ParabolicSPDE.ShigaLimit

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Canonical Limit Tempered Field, Global Good Event, Continuity, and Adaptedness

This module constructs the canonical nonnegative tempered field `shigaLimU` on `ShigaPathSpace`
and establishes its deterministic, almost-sure, adaptedness, and moment properties under any
Prokhorov weak limit measure `P`:

1. **Box coordinates and slice regularity**: `shigaTimeCoord`, `shigaTimeScale`, `shigaSpaceCoord`,
   `shigaSliceT`, `shigaSliceR`, and the `shigaFiltration t`-measurable slice event
   `shigaSliceGood t`.
2. **Deterministic pathwise regularity**: `shigaLimU` is everywhere nonnegative, satisfies
   `shigaLimU u₀ 0 z x = u₀ x`, is spatially continuous and tempered at every `(t, z)`, and is
   `shigaFiltration t`-measurable at every `(t, x)`.
3. **Global good event and joint continuity**: `shigaGlobalGood u₀` holds `P`-almost surely,
   identifies `shigaLimU` with every box coordinate `(T, k)`, yields `P`-a.s. joint space-time
   continuity, and provides continuous `L^{26}` box-norm envelopes `shigaBoxDom`.
4. **Adaptedness and integrability**: `shigaFiltration t`-strong measurability of compactly
   supported spatial pairings, plus `L^p` / integrability bounds for pairings and drift integrals.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset MeasureTheory ProbabilityTheory Real Set Topology
open TauCeti
open scoped ENNReal NNReal Topology unitInterval

namespace ProbabilityTheory.Shiga

/-! ### Section 1: Box Coordinates and Canonical Tempered Field `shigaLimU` -/

section BoxCoordinatesAndField

/-- Rescaled unit-interval time coordinate `projIcc 0 1 (t / (T + 1))`. -/
def shigaTimeCoord (T : ℕ) (t : ℝ≥0) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((t : ℝ) / ((T + 1 : ℕ) : ℝ))

@[simp] lemma shigaTimeCoord_zero (T : ℕ) : shigaTimeCoord T 0 = 0 := by
  apply Subtype.ext
  change (Set.projIcc (0 : ℝ) 1 zero_le_one ((0 : ℝ) / ((T + 1 : ℕ) : ℝ)) : ℝ) = 0
  rw [zero_div, Set.projIcc_left]

lemma shigaTimeCoord_coe_of_le {T : ℕ} {t : ℝ≥0} (ht : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) :
    (shigaTimeCoord T t : ℝ) = (t : ℝ) / ((T + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hmem : (t : ℝ) / ((T + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg t.2 hpos.le, (div_le_one hpos).2 ht⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

lemma mul_shigaTimeCoord_of_le {T : ℕ} {t : ℝ≥0} (ht : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ)) :
    ((T + 1 : ℕ) : ℝ) * (shigaTimeCoord T t : ℝ) = (t : ℝ) := by
  have hpos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  rw [shigaTimeCoord_coe_of_le ht, mul_div_cancel₀ _ hpos.ne']

lemma continuous_shigaTimeCoord (T : ℕ) : Continuous (shigaTimeCoord T) :=
  continuous_projIcc.comp ((NNReal.continuous_coe).div_const ((T + 1 : ℕ) : ℝ))

/-- Rescaling of unit-interval time from horizon `T₁ + 1` into horizon `T₂ + 1`. -/
def shigaTimeScale (T₁ T₂ : ℕ) (r : unitInterval) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one
    (((T₁ + 1 : ℕ) : ℝ) / ((T₂ + 1 : ℕ) : ℝ) * (r : ℝ))

lemma shigaTimeScale_coe_of_le {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (r : unitInterval) :
    (shigaTimeScale T₁ T₂ r : ℝ) =
      ((T₁ + 1 : ℕ) : ℝ) / ((T₂ + 1 : ℕ) : ℝ) * (r : ℝ) := by
  have hpos2 : (0 : ℝ) < ((T₂ + 1 : ℕ) : ℝ) := by positivity
  have hle1 : ((T₁ + 1 : ℕ) : ℝ) / ((T₂ + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one hpos2]
    exact_mod_cast Nat.add_le_add_right hT 1
  have hmem :
      ((T₁ + 1 : ℕ) : ℝ) / ((T₂ + 1 : ℕ) : ℝ) * (r : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) hpos2.le) r.2.1,
      (mul_le_mul hle1 r.2.2 r.2.1 zero_le_one).trans (by norm_num)⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

lemma mul_shigaTimeScale_of_le {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (r : unitInterval) :
    ((T₂ + 1 : ℕ) : ℝ) * (shigaTimeScale T₁ T₂ r : ℝ) =
      ((T₁ + 1 : ℕ) : ℝ) * (r : ℝ) := by
  have hpos2 : (0 : ℝ) < ((T₂ + 1 : ℕ) : ℝ) := by positivity
  rw [shigaTimeScale_coe_of_le hT, ← mul_assoc, mul_div_cancel₀ _ hpos2.ne']

/-- Fractional spatial coordinate `x - ⌊x⌋` in `unitInterval`. -/
def shigaSpaceCoord (x : ℝ) : unitInterval :=
  Set.projIcc (0 : ℝ) 1 zero_le_one (x - (⌊x⌋ : ℝ))

lemma shigaSpaceCoord_coe (x : ℝ) : (shigaSpaceCoord x : ℝ) = x - (⌊x⌋ : ℝ) := by
  have hmem : x - (⌊x⌋ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Int.floor_le x), by linarith [Int.lt_floor_add_one x]⟩
  exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)

lemma int_floor_add_shigaSpaceCoord (x : ℝ) :
    (⌊x⌋ : ℝ) + (shigaSpaceCoord x : ℝ) = x := by
  rw [shigaSpaceCoord_coe]; ring

@[simp] lemma shigaSpaceCoord_int (k : ℤ) : shigaSpaceCoord (k : ℝ) = 0 := by
  apply Subtype.ext
  change (shigaSpaceCoord (k : ℝ) : ℝ) = 0
  rw [shigaSpaceCoord_coe, Int.floor_intCast, sub_self]

lemma shigaSpaceCoord_add_of_lt_one (k : ℤ) {y : unitInterval} (hy : (y : ℝ) < 1) :
    ⌊(k : ℝ) + (y : ℝ)⌋ = k ∧ shigaSpaceCoord ((k : ℝ) + (y : ℝ)) = y := by
  have hfl : ⌊(k : ℝ) + (y : ℝ)⌋ = k := by
    rw [Int.floor_eq_iff]
    exact ⟨by linarith [y.2.1], by linarith⟩
  refine ⟨hfl, ?_⟩
  apply Subtype.ext
  rw [shigaSpaceCoord_coe, hfl]
  ring

/-- Canonical horizon index `⌊t⌋₊` used for the slice definition at time `t`. -/
def shigaSliceT (t : ℝ≥0) : ℕ := ⌊(t : ℝ)⌋₊

/-- Canonical unit-interval time coordinate at time `t` inside horizon `shigaSliceT t + 1`. -/
def shigaSliceR (t : ℝ≥0) : unitInterval := shigaTimeCoord (shigaSliceT t) t

@[simp] lemma shigaSliceT_zero : shigaSliceT 0 = 0 := by
  simp [shigaSliceT]

@[simp] lemma shigaSliceR_zero : shigaSliceR 0 = 0 := by
  simp [shigaSliceR]

lemma le_shigaSliceT_add_one (t : ℝ≥0) : (t : ℝ) ≤ ((shigaSliceT t + 1 : ℕ) : ℝ) := by
  push_cast [shigaSliceT]
  exact (Nat.lt_floor_add_one (t : ℝ)).le

lemma mul_shigaSliceR (t : ℝ≥0) :
    ((shigaSliceT t + 1 : ℕ) : ℝ) * (shigaSliceR t : ℝ) = (t : ℝ) :=
  mul_shigaTimeCoord_of_le (le_shigaSliceT_add_one t)

lemma tendsto_dyadicCoord_floor (y : unitInterval) :
    Tendsto (fun d : ℕ ↦ dyadicCoord d (dyadicFloorIdx d y)) atTop (𝓝 y) := by
  have h := (continuous_snd.tendsto ((0 : unitInterval), y)).comp
    (tendsto_dyadicFloor ((0 : unitInterval), y))
  exact h

/-- `shigaFiltration t`-measurable slice regularity event on `ShigaPathSpace`. -/
def shigaSliceGood (t : ℝ≥0) : Set ShigaPathSpace :=
  {z |
    (∀ k : ℤ, z.1 (shigaSliceT t, k) (shigaSliceR t, 1) =
        z.1 (shigaSliceT t, k + 1) (shigaSliceR t, 0)) ∧
    (t = 0 → ∀ (k : ℤ) (d i : ℕ), z.1 (0, k) (0, dyadicCoord d i) = 0) ∧
    (∀ m : ℕ, ∃ C : ℕ, ∀ (k : ℤ) (d i : ℕ),
      |z.1 (shigaSliceT t, k) (shigaSliceR t, dyadicCoord d i)| *
        exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|) ≤ (C : ℝ))}

lemma measurable_shigaSliceEval (t : ℝ≥0) (k : ℤ) (y : unitInterval) :
    Measurable[shigaFiltration t]
      (fun z : ShigaPathSpace ↦ z.1 (shigaSliceT t, k) (shigaSliceR t, y)) :=
  measurable_shigaPastEval_filtration
    (.box (shigaSliceT t) k (shigaSliceR t) y (mul_shigaSliceR t).le)

lemma measurableSet_shigaSliceGood (t : ℝ≥0) :
    MeasurableSet[shigaFiltration t] (shigaSliceGood t) := by
  have h1 : MeasurableSet[shigaFiltration t]
      {z : ShigaPathSpace | ∀ k : ℤ, z.1 (shigaSliceT t, k) (shigaSliceR t, 1) =
        z.1 (shigaSliceT t, k + 1) (shigaSliceR t, 0)} := by
    have heq : {z : ShigaPathSpace | ∀ k : ℤ, z.1 (shigaSliceT t, k) (shigaSliceR t, 1) =
          z.1 (shigaSliceT t, k + 1) (shigaSliceR t, 0)} =
        ⋂ k : ℤ, (fun z : ShigaPathSpace ↦ z.1 (shigaSliceT t, k) (shigaSliceR t, 1) -
          z.1 (shigaSliceT t, k + 1) (shigaSliceR t, 0)) ⁻¹' {0} := by
      ext z; simp [sub_eq_zero]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ ?_
    exact ((measurable_shigaSliceEval t k 1).sub
      (measurable_shigaSliceEval t (k + 1) 0)) (measurableSet_singleton 0)
  have h2 : MeasurableSet[shigaFiltration t]
      {z : ShigaPathSpace | t = 0 → ∀ (k : ℤ) (d i : ℕ),
        z.1 (0, k) (0, dyadicCoord d i) = 0} := by
    by_cases ht : t = 0
    · subst ht
      have heq : {z : ShigaPathSpace | (0 : ℝ≥0) = 0 → ∀ (k : ℤ) (d i : ℕ),
            z.1 (0, k) (0, dyadicCoord d i) = 0} =
          ⋂ (k : ℤ) (d : ℕ) (i : ℕ),
            (fun z : ShigaPathSpace ↦ z.1 (0, k) (0, dyadicCoord d i)) ⁻¹' {0} := by
        ext z; simp
      rw [heq]
      refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun d ↦
        MeasurableSet.iInter fun i ↦ ?_
      exact (measurable_shigaPastEval_filtration
        (.box 0 k 0 (dyadicCoord d i) (by simp))) (measurableSet_singleton 0)
    · have heq : {z : ShigaPathSpace | t = 0 → ∀ (k : ℤ) (d i : ℕ),
            z.1 (0, k) (0, dyadicCoord d i) = 0} = Set.univ := by
        ext z; simp [ht]
      rw [heq]
      exact MeasurableSet.univ
  have h3 : MeasurableSet[shigaFiltration t]
      {z : ShigaPathSpace | ∀ m : ℕ, ∃ C : ℕ, ∀ (k : ℤ) (d i : ℕ),
        |z.1 (shigaSliceT t, k) (shigaSliceR t, dyadicCoord d i)| *
          exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|) ≤ (C : ℝ)} := by
    have heq : {z : ShigaPathSpace | ∀ m : ℕ, ∃ C : ℕ, ∀ (k : ℤ) (d i : ℕ),
          |z.1 (shigaSliceT t, k) (shigaSliceR t, dyadicCoord d i)| *
            exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|) ≤ (C : ℝ)} =
        ⋂ m : ℕ, ⋃ C : ℕ, ⋂ (k : ℤ) (d : ℕ) (i : ℕ),
          (fun z : ShigaPathSpace ↦
            |z.1 (shigaSliceT t, k) (shigaSliceR t, dyadicCoord d i)| *
              exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|)) ⁻¹' Set.Iic (C : ℝ) := by
      ext z; simp
    rw [heq]
    refine MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun C ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun d ↦
      MeasurableSet.iInter fun i ↦ ?_
    exact ((continuous_abs.measurable.comp
      (measurable_shigaSliceEval t k (dyadicCoord d i))).mul_const _) measurableSet_Iic
  exact h1.inter (h2.inter h3)

/-- Canonical nonnegative tempered limit field on `ShigaPathSpace`. -/
def shigaLimU (u₀ : ℝ → ℝ) (t : ℝ≥0) (z : ShigaPathSpace) (x : ℝ) : ℝ :=
  @ite ℝ (z ∈ shigaSliceGood t) (Classical.propDecidable _)
    (max 0 (shigaHeatFlow (t : ℝ) u₀ x +
      z.1 (shigaSliceT t, ⌊x⌋) (shigaSliceR t, shigaSpaceCoord x)))
    (shigaHeatFlow (t : ℝ) u₀ x)

lemma shigaLimU_nonneg {u₀ : ℝ → ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (t : ℝ≥0) (z : ShigaPathSpace) (x : ℝ) :
    0 ≤ shigaLimU u₀ t z x := by
  unfold shigaLimU
  split_ifs
  · exact le_max_left _ _
  · exact shigaHeatFlow_nonneg hu₀_nn (t := (t : ℝ)) x

lemma shigaLimU_zero {u₀ : ℝ → ℝ} (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (z : ShigaPathSpace) (x : ℝ) :
    shigaLimU u₀ 0 z x = u₀ x := by
  unfold shigaLimU
  split_ifs with hz
  · have hdyad : ∀ d : ℕ,
        z.1 (0, ⌊x⌋) (0, dyadicCoord d (dyadicFloorIdx d (shigaSpaceCoord x))) = 0 :=
      fun d ↦ hz.2.1 rfl ⌊x⌋ d (dyadicFloorIdx d (shigaSpaceCoord x))
    have hcont : Continuous (fun y : unitInterval ↦ z.1 (0, ⌊x⌋) (0, y)) :=
      (z.1 (0, ⌊x⌋)).continuous.comp (continuous_const.prodMk continuous_id)
    have hlim := (hcont.tendsto (shigaSpaceCoord x)).comp
      (tendsto_dyadicCoord_floor (shigaSpaceCoord x))
    have hconst : Tendsto
        (fun d : ℕ ↦ z.1 (0, ⌊x⌋) (0, dyadicCoord d (dyadicFloorIdx d (shigaSpaceCoord x))))
        atTop (𝓝 (0 : ℝ)) := by
      simp_rw [hdyad]; exact tendsto_const_nhds
    have hz0 : z.1 (0, ⌊x⌋) (0, shigaSpaceCoord x) = 0 :=
      tendsto_nhds_unique hlim hconst
    simp only [shigaSliceT_zero, shigaSliceR_zero, NNReal.coe_zero, shigaHeatFlow_zero,
      hz0, add_zero, max_eq_right (hu₀_nn x)]
  · simp [shigaHeatFlow_zero]

lemma measurable_shigaLimU_eval (u₀ : ℝ → ℝ) (t : ℝ≥0) (x : ℝ) :
    Measurable[shigaFiltration t] (fun z : ShigaPathSpace ↦ shigaLimU u₀ t z x) := by
  classical
  have hbranch : Measurable[shigaFiltration t]
      (fun z : ShigaPathSpace ↦ max (0 : ℝ) (shigaHeatFlow (t : ℝ) u₀ x +
        z.1 (shigaSliceT t, ⌊x⌋) (shigaSliceR t, shigaSpaceCoord x))) :=
    measurable_const.max (measurable_const.add
      (measurable_shigaSliceEval t ⌊x⌋ (shigaSpaceCoord x)))
  exact Measurable.ite (measurableSet_shigaSliceGood t) hbranch measurable_const

/-- Spatial continuity of `x ↦ shigaLimU u₀ t z x` for EVERY `t : ℝ≥0` and EVERY `z`. -/
lemma continuous_shigaLimU_space {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (t : ℝ≥0) (z : ShigaPathSpace) :
    Continuous (shigaLimU u₀ t z) := by
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  have hheat : Continuous (fun x : ℝ ↦ shigaHeatFlow (t : ℝ) u₀ x) :=
    (continuous_shigaHeatFlow_of_tempered hu₀_cont hChalf).comp
      (continuous_const.prodMk continuous_id)
  unfold shigaLimU
  split_ifs with hz
  · refine continuous_const.max (hheat.add ?_)
    let g : ℝ → ℝ := fun x ↦ z.1 (shigaSliceT t, ⌊x⌋) (shigaSliceR t, shigaSpaceCoord x)
    change Continuous g
    let piece : ℤ → ℝ → ℝ := fun k x ↦
      z.1 (shigaSliceT t, k) (shigaSliceR t, Set.projIcc (0 : ℝ) 1 zero_le_one (x - (k : ℝ)))
    have hpiece_cont : ∀ k : ℤ, Continuous (piece k) := fun k ↦
      (z.1 (shigaSliceT t, k)).continuous.comp
        (continuous_const.prodMk (continuous_projIcc.comp (continuous_id.sub continuous_const)))
    have hpiece_eq : ∀ (k : ℤ) {x : ℝ}, (k : ℝ) ≤ x → x ≤ (k : ℝ) + 1 →
        g x = piece k x := by
      intro k x hlo hhi
      rcases lt_or_eq_of_le hhi with hlt | rfl
      · have hfl : ⌊x⌋ = k := Int.floor_eq_iff.2 ⟨hlo, hlt⟩
        simp only [g, piece, hfl, shigaSpaceCoord]
      · have hfl : ⌊(k : ℝ) + 1⌋ = k + 1 := by
          rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
        have hsc : shigaSpaceCoord ((k : ℝ) + 1) = 0 := by
          rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, shigaSpaceCoord_int]
        have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) + 1 - (k : ℝ)) = 1 := by
          apply Subtype.ext
          change (Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) + 1 - (k : ℝ)) : ℝ) = 1
          rw [show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, Set.projIcc_right]
        simp only [g, piece, hfl, hsc, hp1]
        exact (hz.1 k).symm
    rw [continuous_iff_continuousAt]
    intro x₀
    let k : ℤ := ⌊x₀⌋
    have hk_le : (k : ℝ) ≤ x₀ := Int.floor_le x₀
    have hk_lt : x₀ < (k : ℝ) + 1 := Int.lt_floor_add_one x₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    rcases eq_or_lt_of_le hk_le with hkx | hkx
    · obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1
        ((hpiece_cont (k - 1)).continuousAt (x := x₀)) ε hε
      obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1
        ((hpiece_cont k).continuousAt (x := x₀)) ε hε
      refine ⟨min 1 (min δ₁ δ₂),
        lt_min zero_lt_one (lt_min hδ₁ hδ₂), fun x hx ↦ ?_⟩
      have hx1 : |x - x₀| < 1 := by
        simpa [Real.dist_eq] using lt_of_lt_of_le hx (min_le_left _ _)
      have hxd1 : dist x x₀ < δ₁ :=
        lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
      have hxd2 : dist x x₀ < δ₂ :=
        lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
      rw [abs_lt] at hx1
      rcases le_total x x₀ with hle | hge
      · have hge_prev : ((k - 1 : ℤ) : ℝ) ≤ x := by push_cast; linarith
        have hle_prev : x ≤ ((k - 1 : ℤ) : ℝ) + 1 := by push_cast; linarith
        have hx0_prev : ((k - 1 : ℤ) : ℝ) ≤ x₀ ∧ x₀ ≤ ((k - 1 : ℤ) : ℝ) + 1 := by
          push_cast; constructor <;> linarith
        rw [hpiece_eq (k - 1) hge_prev hle_prev, hpiece_eq (k - 1) hx0_prev.1 hx0_prev.2]
        exact h₁ hxd1
      · have hle_cur : x ≤ (k : ℝ) + 1 := by linarith
        rw [hpiece_eq k (by linarith) hle_cur, hpiece_eq k hk_le hk_lt.le]
        exact h₂ hxd2
    · obtain ⟨δ₀, hδ₀, h₀⟩ := Metric.continuousAt_iff.1
        ((hpiece_cont k).continuousAt (x := x₀)) ε hε
      let δ : ℝ := min δ₀ (min (x₀ - (k : ℝ)) ((k : ℝ) + 1 - x₀))
      have hδ : 0 < δ := lt_min hδ₀ (lt_min (by linarith) (by linarith))
      refine ⟨δ, hδ, fun x hx ↦ ?_⟩
      have hx0 : dist x x₀ < δ₀ := lt_of_lt_of_le hx (min_le_left _ _)
      have hx_lo : |x - x₀| < x₀ - (k : ℝ) := by
        simpa [Real.dist_eq] using
          lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
      have hx_hi : |x - x₀| < (k : ℝ) + 1 - x₀ := by
        simpa [Real.dist_eq] using
          lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _))
      rw [abs_lt] at hx_lo hx_hi
      rw [hpiece_eq k (by linarith) (by linarith), hpiece_eq k hk_le hk_lt.le]
      exact h₀ hx0
  · exact hheat

/-- Everywhere tempered exponential growth bound for `shigaLimU u₀ t z`. -/
lemma tempered_shigaLimU {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (t : ℝ≥0) (z : ShigaPathSpace) {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ x : ℝ, |shigaLimU u₀ t z x| * exp (-lam * |x|) ≤ C := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_exp_bound_of_tempered hu₀_tem hlam
  have hheat_bd : ∀ x : ℝ,
      |shigaHeatFlow (t : ℝ) u₀ x| * exp (-lam * |x|) ≤
        2 * C₀ * exp (lam ^ 2 * (t : ℝ)) := fun x ↦ by
    have h1 := abs_shigaHeatFlow_le_of_exp_bound t.2 hu₀_cont.aestronglyMeasurable
      hlam.le hC₀0 hC₀ x
    have hmul := mul_le_mul_of_nonneg_right h1 (exp_pos (-lam * |x|)).le
    have hcan : exp (lam * |x|) * exp (-lam * |x|) = 1 := by
      rw [← exp_add]; simp
    calc |shigaHeatFlow (t : ℝ) u₀ x| * exp (-lam * |x|)
        ≤ (2 * C₀ * exp (lam ^ 2 * (t : ℝ)) * exp (lam * |x|)) * exp (-lam * |x|) := hmul
      _ = 2 * C₀ * exp (lam ^ 2 * (t : ℝ)) * (exp (lam * |x|) * exp (-lam * |x|)) := by ring
      _ = 2 * C₀ * exp (lam ^ 2 * (t : ℝ)) := by rw [hcan, mul_one]
  unfold shigaLimU
  split_ifs with hz
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hlam
    have hm_le : 1 / ((m + 1 : ℕ) : ℝ) ≤ lam := by
      simpa [Nat.cast_add, Nat.cast_one] using hm.le
    obtain ⟨C, hC⟩ := hz.2.2 m
    refine ⟨2 * C₀ * exp (lam ^ 2 * (t : ℝ)) + exp 1 * (C : ℝ), fun x ↦ ?_⟩
    set k : ℤ := ⌊x⌋
    set y : unitInterval := shigaSpaceCoord x
    have hzy_bd : |z.1 (shigaSliceT t, k) (shigaSliceR t, y)| *
        exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|) ≤ (C : ℝ) := by
      have hcont : Continuous (fun u : unitInterval ↦
          |z.1 (shigaSliceT t, k) (shigaSliceR t, u)| *
            exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|)) :=
        (continuous_abs.comp ((z.1 (shigaSliceT t, k)).continuous.comp
          (continuous_const.prodMk continuous_id))).mul continuous_const
      have hlim := (hcont.tendsto y).comp (tendsto_dyadicCoord_floor y)
      exact le_of_tendsto hlim (.of_forall fun d ↦ hC k d (dyadicFloorIdx d y))
    have hexp_le : exp (-lam * |x|) ≤
        exp 1 * exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|) := by
      rw [← exp_add, exp_le_exp]
      have hk_abs : |(k : ℝ)| ≤ |x| + 1 := by
        have hkx : (k : ℝ) = x - (y : ℝ) := by linarith [int_floor_add_shigaSpaceCoord x]
        rw [hkx]
        calc |x - (y : ℝ)| ≤ |x| + |(y : ℝ)| := abs_sub _ _
          _ = |x| + (y : ℝ) := by rw [abs_of_nonneg y.2.1]
          _ ≤ |x| + 1 := by linarith [y.2.2]
      have hm_le1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos m
      have hm_pos : 0 < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      have h1 : -lam * |x| ≤ -(1 / ((m + 1 : ℕ) : ℝ)) * |x| := by
        nlinarith [abs_nonneg x]
      nlinarith
    have hz_term : |z.1 (shigaSliceT t, k) (shigaSliceR t, y)| * exp (-lam * |x|) ≤
        exp 1 * (C : ℝ) := by
      calc |z.1 (shigaSliceT t, k) (shigaSliceR t, y)| * exp (-lam * |x|)
          ≤ |z.1 (shigaSliceT t, k) (shigaSliceR t, y)| *
              (exp 1 * exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|)) :=
            mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
        _ = exp 1 * (|z.1 (shigaSliceT t, k) (shigaSliceR t, y)| *
              exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|)) := by ring
        _ ≤ exp 1 * (C : ℝ) := mul_le_mul_of_nonneg_left hzy_bd (exp_pos _).le
    have hmax : |max (0 : ℝ) (shigaHeatFlow (t : ℝ) u₀ x +
          z.1 (shigaSliceT t, k) (shigaSliceR t, y))| ≤
        |shigaHeatFlow (t : ℝ) u₀ x| + |z.1 (shigaSliceT t, k) (shigaSliceR t, y)| := by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
        ((le_abs_self _).trans (abs_add_le _ _))
    calc |max (0 : ℝ) (shigaHeatFlow (t : ℝ) u₀ x +
            z.1 (shigaSliceT t, k) (shigaSliceR t, y))| * exp (-lam * |x|)
        ≤ (|shigaHeatFlow (t : ℝ) u₀ x| + |z.1 (shigaSliceT t, k) (shigaSliceR t, y)|) *
            exp (-lam * |x|) := mul_le_mul_of_nonneg_right hmax (exp_pos _).le
      _ = |shigaHeatFlow (t : ℝ) u₀ x| * exp (-lam * |x|) +
            |z.1 (shigaSliceT t, k) (shigaSliceR t, y)| * exp (-lam * |x|) := add_mul _ _ _
      _ ≤ 2 * C₀ * exp (lam ^ 2 * (t : ℝ)) + exp 1 * (C : ℝ) :=
          add_le_add (hheat_bd x) hz_term
  · exact ⟨2 * C₀ * exp (lam ^ 2 * (t : ℝ)), hheat_bd⟩

end BoxCoordinatesAndField

/-! ### Section 2: Global Good Event, Joint Continuity, and Box-Norm Envelopes -/

section GlobalGoodEvent

/-- Global full-measure regularity event on `ShigaPathSpace` ensuring box spatial/temporal
consistency, initial zero condition, nonnegativity, and global temperedness. -/
def shigaGlobalGood (u₀ : ℝ → ℝ) : Set ShigaPathSpace :=
  {z |
    (∀ (T : ℕ) (k : ℤ) (r : unitInterval), z.1 (T, k) (r, 1) = z.1 (T, k + 1) (r, 0)) ∧
    (∀ (T₁ T₂ : ℕ), T₁ ≤ T₂ → ∀ (k : ℤ) (r y : unitInterval),
      z.1 (T₁, k) (r, y) = z.1 (T₂, k) (shigaTimeScale T₁ T₂ r, y)) ∧
    (∀ (T : ℕ) (k : ℤ) (y : unitInterval), z.1 (T, k) (0, y) = 0) ∧
    (∀ (T : ℕ) (k : ℤ) (p : unitInterval × unitInterval),
      0 ≤ shigaHeatFlow (((T + 1 : ℕ) : ℝ) * (p.1 : ℝ)) u₀ ((k : ℝ) + (p.2 : ℝ)) +
        z.1 (T, k) p) ∧
    (∀ (T m : ℕ), ∃ C : ℕ, ∀ k : ℤ,
      ‖z.1 (T, k)‖ * exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|) ≤ (C : ℝ))}

lemma mem_shigaSliceGood_of_mem_globalGood {u₀ : ℝ → ℝ} {z : ShigaPathSpace}
    (hz : z ∈ shigaGlobalGood u₀) (t : ℝ≥0) : z ∈ shigaSliceGood t := by
  refine ⟨fun k ↦ hz.1 (shigaSliceT t) k (shigaSliceR t),
    fun _ k d i ↦ hz.2.2.1 0 k (dyadicCoord d i), fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hz.2.2.2.2 (shigaSliceT t) m
  refine ⟨C, fun k d i ↦ ?_⟩
  have hle : |z.1 (shigaSliceT t, k) (shigaSliceR t, dyadicCoord d i)| ≤
      ‖z.1 (shigaSliceT t, k)‖ := by
    simpa [Real.norm_eq_abs] using (z.1 (shigaSliceT t, k)).norm_coe_le_norm _
  exact (mul_le_mul_of_nonneg_right hle (exp_pos _).le).trans (hC k)

lemma shigaGlobalGood_time_eq {u₀ : ℝ → ℝ} {z : ShigaPathSpace}
    (hz : z ∈ shigaGlobalGood u₀) {T₁ T₂ : ℕ} {k : ℤ} {r₁ r₂ y : unitInterval}
    (heq : ((T₁ + 1 : ℕ) : ℝ) * (r₁ : ℝ) = ((T₂ + 1 : ℕ) : ℝ) * (r₂ : ℝ)) :
    z.1 (T₁, k) (r₁, y) = z.1 (T₂, k) (r₂, y) := by
  rcases le_total T₁ T₂ with h12 | h21
  · have hr : shigaTimeScale T₁ T₂ r₁ = r₂ := by
      apply Subtype.ext
      have hpos : (0 : ℝ) < ((T₂ + 1 : ℕ) : ℝ) := by positivity
      have hmul : ((T₂ + 1 : ℕ) : ℝ) * (shigaTimeScale T₁ T₂ r₁ : ℝ) =
          ((T₂ + 1 : ℕ) : ℝ) * (r₂ : ℝ) := by
        rw [mul_shigaTimeScale_of_le h12, heq]
      exact mul_left_cancel₀ hpos.ne' hmul
    rw [← hr]
    exact hz.2.1 T₁ T₂ h12 k r₁ y
  · have hr : shigaTimeScale T₂ T₁ r₂ = r₁ := by
      apply Subtype.ext
      have hpos : (0 : ℝ) < ((T₁ + 1 : ℕ) : ℝ) := by positivity
      have hmul : ((T₁ + 1 : ℕ) : ℝ) * (shigaTimeScale T₂ T₁ r₂ : ℝ) =
          ((T₁ + 1 : ℕ) : ℝ) * (r₁ : ℝ) := by
        rw [mul_shigaTimeScale_of_le h21, heq]
      exact mul_left_cancel₀ hpos.ne' hmul
    rw [← hr]
    exact (hz.2.1 T₂ T₁ h21 k r₂ y).symm

/-- On `shigaGlobalGood u₀`, `shigaLimU` agrees identically with every covering box `(T, k)`. -/
lemma shigaLimU_eq_box_of_mem_globalGood {u₀ : ℝ → ℝ} {z : ShigaPathSpace}
    (hz : z ∈ shigaGlobalGood u₀) {T : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ))
    (k : ℤ) (y : unitInterval) :
    shigaLimU u₀ t z ((k : ℝ) + (y : ℝ)) =
      shigaHeatFlow (t : ℝ) u₀ ((k : ℝ) + (y : ℝ)) +
        z.1 (T, k) (shigaTimeCoord T t, y) := by
  have hslice := mem_shigaSliceGood_of_mem_globalGood hz t
  unfold shigaLimU
  simp only [hslice, ↓reduceIte]
  have htime : ∀ (j : ℤ) (v : unitInterval),
      z.1 (shigaSliceT t, j) (shigaSliceR t, v) = z.1 (T, j) (shigaTimeCoord T t, v) :=
    fun j v ↦ shigaGlobalGood_time_eq hz (by rw [mul_shigaSliceR, mul_shigaTimeCoord_of_le ht])
  have hZ : z.1 (shigaSliceT t, ⌊(k : ℝ) + (y : ℝ)⌋)
        (shigaSliceR t, shigaSpaceCoord ((k : ℝ) + (y : ℝ))) =
      z.1 (T, k) (shigaTimeCoord T t, y) := by
    rcases lt_or_eq_of_le y.2.2 with hlt | hy1
    · obtain ⟨hfl, hsc⟩ := shigaSpaceCoord_add_of_lt_one k hlt
      rw [hfl, hsc, htime]
    · have hy_eq : y = 1 := Subtype.ext hy1
      subst hy_eq
      have hone : ((1 : unitInterval) : ℝ) = 1 := rfl
      have hfl : ⌊(k : ℝ) + ((1 : unitInterval) : ℝ)⌋ = k + 1 := by
        rw [hone, show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
      have hsc : shigaSpaceCoord ((k : ℝ) + ((1 : unitInterval) : ℝ)) = 0 := by
        rw [hone, show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring,
          shigaSpaceCoord_int]
      rw [hfl, hsc, htime, ← hz.1 T k (shigaTimeCoord T t)]
  rw [hZ]
  have hnn : 0 ≤ shigaHeatFlow (t : ℝ) u₀ ((k : ℝ) + (y : ℝ)) +
      z.1 (T, k) (shigaTimeCoord T t, y) := by
    have h := hz.2.2.2.1 T k (shigaTimeCoord T t, y)
    rwa [mul_shigaTimeCoord_of_le ht] at h
  exact max_eq_right hnn

lemma shigaLimU_eq_max_box_of_mem_globalGood {u₀ : ℝ → ℝ} {z : ShigaPathSpace}
    (hz : z ∈ shigaGlobalGood u₀) {T : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ))
    (k : ℤ) (y : unitInterval) :
    shigaLimU u₀ t z ((k : ℝ) + (y : ℝ)) =
      max 0 (shigaHeatFlow (t : ℝ) u₀ ((k : ℝ) + (y : ℝ)) +
        z.1 (T, k) (shigaTimeCoord T t, y)) := by
  rw [shigaLimU_eq_box_of_mem_globalGood hz ht k y]
  have h := hz.2.2.2.1 T k (shigaTimeCoord T t, y)
  rw [mul_shigaTimeCoord_of_le ht] at h
  exact (max_eq_right h).symm

/-- Joint space-time continuity of `(t, x) ↦ shigaLimU u₀ t z x` on `shigaGlobalGood u₀`. -/
lemma continuous_shigaLimU_joint_of_mem_globalGood {u₀ : ℝ → ℝ}
    (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {z : ShigaPathSpace} (hz : z ∈ shigaGlobalGood u₀) :
    Continuous (fun p : ℝ≥0 × ℝ ↦ shigaLimU u₀ p.1 z p.2) := by
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  have hheat : Continuous (fun p : ℝ≥0 × ℝ ↦ shigaHeatFlow (p.1 : ℝ) u₀ p.2) :=
    continuous_shigaHeatFlow_of_tempered hu₀_cont hChalf
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  set T : ℕ := ⌊(t₀ : ℝ)⌋₊ + 1
  have ht0_lt : (t₀ : ℝ) < ((T + 1 : ℕ) : ℝ) := by
    push_cast [T]
    linarith [Nat.lt_floor_add_one (t₀ : ℝ)]
  let piece : ℤ → ℝ≥0 × ℝ → ℝ := fun k p ↦
    shigaHeatFlow (p.1 : ℝ) u₀ p.2 +
      z.1 (T, k) (shigaTimeCoord T p.1,
        Set.projIcc (0 : ℝ) 1 zero_le_one (p.2 - (k : ℝ)))
  have hpiece_cont : ∀ k : ℤ, Continuous (piece k) := fun k ↦
    hheat.add ((z.1 (T, k)).continuous.comp
      ((continuous_shigaTimeCoord T |>.comp continuous_fst).prodMk
        (continuous_projIcc.comp (continuous_snd.sub continuous_const))))
  have hpiece_eq : ∀ (k : ℤ) {p : ℝ≥0 × ℝ}, (p.1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) →
      (k : ℝ) ≤ p.2 → p.2 ≤ (k : ℝ) + 1 →
      shigaLimU u₀ p.1 z p.2 = piece k p := by
    intro k p ht hlo hhi
    let y : unitInterval := Set.projIcc (0 : ℝ) 1 zero_le_one (p.2 - (k : ℝ))
    have hy_coe : (y : ℝ) = p.2 - (k : ℝ) :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩)
    have hpx : (k : ℝ) + (y : ℝ) = p.2 := by linarith
    have h := shigaLimU_eq_box_of_mem_globalGood hz ht k y
    rw [hpx] at h
    exact h
  set k : ℤ := ⌊x₀⌋
  have hk_le : (k : ℝ) ≤ x₀ := Int.floor_le x₀
  have hk_lt : x₀ < (k : ℝ) + 1 := Int.lt_floor_add_one x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases eq_or_lt_of_le hk_le with hkx | hkx
  · obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.1
      ((hpiece_cont (k - 1)).continuousAt (x := (t₀, x₀))) ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.1
      ((hpiece_cont k).continuousAt (x := (t₀, x₀))) ε hε
    let δ : ℝ := min (min (((T + 1 : ℕ) : ℝ) - (t₀ : ℝ)) 1) (min δ₁ δ₂)
    have hδ : 0 < δ := lt_min (lt_min (by linarith) zero_lt_one) (lt_min hδ₁ hδ₂)
    refine ⟨δ, hδ, fun p hp ↦ ?_⟩
    have hpt : (p.1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
      have hdt : dist p.1 t₀ < ((T + 1 : ℕ) : ℝ) - (t₀ : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _)
          (lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_left _ _)))
      rw [NNReal.dist_eq, abs_lt] at hdt; linarith
    have hpx1 : |p.2 - x₀| < 1 := by
      have hdx : dist p.2 x₀ < 1 :=
        lt_of_le_of_lt (le_max_right _ _)
          (lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_right _ _)))
      simpa [Real.dist_eq] using hdx
    have hpd1 : dist p (t₀, x₀) < δ₁ :=
      lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
    have hpd2 : dist p (t₀, x₀) < δ₂ :=
      lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_lt] at hpx1
    rcases le_total p.2 x₀ with hle | hge
    · rw [hpiece_eq (k - 1) hpt (by push_cast; linarith) (by push_cast; linarith),
        hpiece_eq (k - 1) ht0_lt.le (by push_cast; linarith) (by push_cast; linarith)]
      exact h₁ hpd1
    · rw [hpiece_eq k hpt (by linarith) (by linarith),
        hpiece_eq k ht0_lt.le hk_le hk_lt.le]
      exact h₂ hpd2
  · obtain ⟨δ₀, hδ₀, h₀⟩ := Metric.continuousAt_iff.1
      ((hpiece_cont k).continuousAt (x := (t₀, x₀))) ε hε
    let δ : ℝ := min (min (((T + 1 : ℕ) : ℝ) - (t₀ : ℝ)) δ₀)
      (min (x₀ - (k : ℝ)) ((k : ℝ) + 1 - x₀))
    have hδ : 0 < δ :=
      lt_min (lt_min (by linarith) hδ₀) (lt_min (by linarith) (by linarith))
    refine ⟨δ, hδ, fun p hp ↦ ?_⟩
    have hpt : (p.1 : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
      have hdt : dist p.1 t₀ < ((T + 1 : ℕ) : ℝ) - (t₀ : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _)
          (lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_left _ _)))
      rw [NNReal.dist_eq, abs_lt] at hdt; linarith
    have hpd0 : dist p (t₀, x₀) < δ₀ :=
      lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_right _ _))
    have hlo : |p.2 - x₀| < x₀ - (k : ℝ) := by
      have hdx : dist p.2 x₀ < x₀ - (k : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _)
          (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _)))
      simpa [Real.dist_eq] using hdx
    have hhi : |p.2 - x₀| < (k : ℝ) + 1 - x₀ := by
      have hdx : dist p.2 x₀ < (k : ℝ) + 1 - x₀ :=
        lt_of_le_of_lt (le_max_right _ _)
          (lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _)))
      simpa [Real.dist_eq] using hdx
    rw [abs_lt] at hlo hhi
    rw [hpiece_eq k hpt (by linarith) (by linarith),
      hpiece_eq k ht0_lt.le hk_le hk_lt.le]
    exact h₀ hpd0

private lemma summable_int_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℤ ↦ exp (-a * |(k : ℝ)|)) := by
  have hlt : exp (-a) < 1 := exp_lt_one_iff.2 (by linarith)
  have hgeom : Summable (fun n : ℕ ↦ (exp (-a)) ^ n) :=
    summable_geometric_of_lt_one (exp_pos _).le hlt
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hgeom.congr fun n ↦ ?_
    rw [← exp_nat_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
    congr 1; ring
  · refine hgeom.congr fun n ↦ ?_
    rw [← exp_nat_mul, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg n)]
    congr 1; ring

/-- The global regularity event `shigaGlobalGood u₀` has probability `1` under any weak limit `P`
satisfying the uniform `L^{26}` box-norm bounds from `exists_shigaLimitMeasure`. -/
theorem ae_mem_shigaGlobalGood
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hφ_mono : StrictMono φ_sub)
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j),
        inferInstance⟩) atTop (𝓝 P))
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|))) :
    ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀ := by
  have hprob_of_ae : ∀ {F : Set ShigaPathSpace}, IsClosed F →
      (∀ᶠ j in atTop, ∀ ω : ShigaCoin,
        shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j) ω ∈ F) →
      ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ F := by
    intro F hF hev
    have hP1 : (P : Measure ShigaPathSpace) F = 1 := by
      refine measure_isClosed_eq_one_of_tendsto_prob hweak hF ?_
      filter_upwards [hev] with j hj
      change (shigaCoinMeasure.map
        (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j))) F = 1
      rw [Measure.map_apply
        (measurable_shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j))
        hF.measurableSet]
      have huniv :
          shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j) ⁻¹' F =
          Set.univ := Set.eq_univ_iff_forall.2 hj
      rw [huniv, measure_univ]
    rw [ae_iff]
    have hcompl : (P : Measure ShigaPathSpace) Fᶜ = 0 := by
      rw [prob_compl_eq_one_sub hF.measurableSet, hP1, tsub_self]
    exact hcompl
  -- Part 1: spatial junction across all boxes
  have h1 : ∀ᵐ z ∂(P : Measure ShigaPathSpace),
      ∀ (T : ℕ) (k : ℤ) (r : unitInterval),
        z.1 (T, k) (r, 1) = z.1 (T, k + 1) (r, 0) := by
    rw [ae_all_iff]; intro T
    rw [ae_all_iff]; intro k
    let F : Set ShigaPathSpace :=
      {z | ∀ r : unitInterval, z.1 (T, k) (r, 1) = z.1 (T, k + 1) (r, 0)}
    have hF_closed : IsClosed F := by
      have heq : F = ⋂ r : unitInterval,
          {z : ShigaPathSpace | z.1 (T, k) (r, 1) = z.1 (T, k + 1) (r, 0)} := by
        ext z; simp [F]
      rw [heq]
      refine isClosed_iInter fun r ↦ isClosed_eq
        ((continuous_eval_const (r, (1 : unitInterval))).comp
          ((continuous_apply (T, k)).comp continuous_fst))
        ((continuous_eval_const (r, (0 : unitInterval))).comp
          ((continuous_apply (T, k + 1)).comp continuous_fst))
    refine hprob_of_ae hF_closed (.of_forall fun j ω r ↦ ?_)
    have hone : ((1 : unitInterval) : ℝ) = 1 := rfl
    have hzero : ((0 : unitInterval) : ℝ) = 0 := rfl
    simp only [shigaCanonMap_fst, shigaBoxMap_apply, hone, hzero]
    congr 1; push_cast; ring
  -- Part 2: temporal consistency across all boxes T₁ ≤ T₂
  have h2 : ∀ᵐ z ∂(P : Measure ShigaPathSpace),
      ∀ (T₁ T₂ : ℕ), T₁ ≤ T₂ → ∀ (k : ℤ) (r y : unitInterval),
        z.1 (T₁, k) (r, y) = z.1 (T₂, k) (shigaTimeScale T₁ T₂ r, y) := by
    rw [ae_all_iff]; intro T₁
    rw [ae_all_iff]; intro T₂
    by_cases h12 : T₁ ≤ T₂
    · simp only [h12, forall_true_left]
      rw [ae_all_iff]; intro k
      let F : Set ShigaPathSpace :=
        {z | ∀ r y : unitInterval,
          z.1 (T₁, k) (r, y) = z.1 (T₂, k) (shigaTimeScale T₁ T₂ r, y)}
      have hF_closed : IsClosed F := by
        have heq : F = ⋂ (r : unitInterval) (y : unitInterval),
            {z : ShigaPathSpace |
              z.1 (T₁, k) (r, y) = z.1 (T₂, k) (shigaTimeScale T₁ T₂ r, y)} := by
          ext z; simp only [F, Set.mem_iInter, Set.mem_ofPred_eq]
        rw [heq]
        refine isClosed_iInter fun r ↦ isClosed_iInter fun y ↦ isClosed_eq
          ((continuous_eval_const (r, y)).comp
            ((continuous_apply (T₁, k)).comp continuous_fst))
          ((continuous_eval_const (shigaTimeScale T₁ T₂ r, y)).comp
            ((continuous_apply (T₂, k)).comp continuous_fst))
      refine hprob_of_ae hF_closed (.of_forall fun j ω r y ↦ ?_)
      simp only [shigaCanonMap_fst, shigaBoxMap_apply]
      have htime : (⟨((T₁ + 1 : ℕ) : ℝ) * (r : ℝ),
            mul_nonneg (Nat.cast_nonneg _) r.2.1⟩ : ℝ≥0) =
          ⟨((T₂ + 1 : ℕ) : ℝ) * (shigaTimeScale T₁ T₂ r : ℝ),
            mul_nonneg (Nat.cast_nonneg _) (shigaTimeScale T₁ T₂ r).2.1⟩ :=
        NNReal.eq (mul_shigaTimeScale_of_le h12 r).symm
      rw [htime]
    · exact .of_forall fun _ hcontra ↦ (h12 hcontra).elim
  -- Part 3: initial zero condition across all boxes
  have h3 : ∀ᵐ z ∂(P : Measure ShigaPathSpace),
      ∀ (T : ℕ) (k : ℤ) (y : unitInterval), z.1 (T, k) (0, y) = 0 := by
    rw [ae_all_iff]; intro T
    rw [ae_all_iff]; intro k
    let F : Set ShigaPathSpace := {z | ∀ y : unitInterval, z.1 (T, k) (0, y) = 0}
    have hF_closed : IsClosed F := by
      have heq : F = ⋂ y : unitInterval, {z : ShigaPathSpace | z.1 (T, k) (0, y) = 0} := by
        ext z; simp [F]
      rw [heq]
      refine isClosed_iInter fun y ↦ isClosed_eq
        ((continuous_eval_const ((0 : unitInterval), y)).comp
          ((continuous_apply (T, k)).comp continuous_fst))
        continuous_const
    refine hprob_of_ae hF_closed (.of_forall fun j ω y ↦ ?_)
    simp only [shigaCanonMap_fst, shigaBoxMap_apply]
    have ht0 : (⟨((T + 1 : ℕ) : ℝ) * ((0 : unitInterval) : ℝ),
        mul_nonneg (Nat.cast_nonneg _) (0 : unitInterval).2.1⟩ : ℝ≥0) = 0 :=
      NNReal.eq (by change ((T + 1 : ℕ) : ℝ) * 0 = 0; ring)
    rw [ht0]
    exact shigaInterpZ_zero γ u₀ b h M_h (φ_sub j) ω _
  -- Part 4: nonnegativity across all boxes
  have h4 : ∀ᵐ z ∂(P : Measure ShigaPathSpace),
      ∀ (T : ℕ) (k : ℤ) (p : unitInterval × unitInterval),
        0 ≤ shigaHeatFlow (((T + 1 : ℕ) : ℝ) * (p.1 : ℝ)) u₀ ((k : ℝ) + (p.2 : ℝ)) +
          z.1 (T, k) p := by
    obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
    rw [ae_all_iff]; intro T
    rw [ae_all_iff]; intro k
    have h4m : ∀ m : ℕ, ∀ᵐ z ∂(P : Measure ShigaPathSpace),
        ∀ p : unitInterval × unitInterval,
          -(1 / ((m + 1 : ℕ) : ℝ)) ≤
            shigaHeatFlow (((T + 1 : ℕ) : ℝ) * (p.1 : ℝ)) u₀ ((k : ℝ) + (p.2 : ℝ)) +
              z.1 (T, k) p := by
      intro m
      let F : Set ShigaPathSpace :=
        {z | ∀ p : unitInterval × unitInterval,
          -(1 / ((m + 1 : ℕ) : ℝ)) ≤
            shigaHeatFlow (((T + 1 : ℕ) : ℝ) * (p.1 : ℝ)) u₀ ((k : ℝ) + (p.2 : ℝ)) +
              z.1 (T, k) p}
      have hF_closed : IsClosed F := by
        have heq : F = ⋂ p : unitInterval × unitInterval,
            {z : ShigaPathSpace | -(1 / ((m + 1 : ℕ) : ℝ)) ≤
              shigaHeatFlow (((T + 1 : ℕ) : ℝ) * (p.1 : ℝ)) u₀ ((k : ℝ) + (p.2 : ℝ)) +
                z.1 (T, k) p} := by
          ext z; simp [F]
        rw [heq]
        refine isClosed_iInter fun p ↦ isClosed_le continuous_const
          (continuous_const.add ((continuous_eval_const p).comp
            ((continuous_apply (T, k)).comp continuous_fst)))
      obtain ⟨N₀, hN₀⟩ := shigaInterpInit_tendsto_uniform hu₀_cont hChalf b M_h (T + 1)
        (R := |(k : ℝ)| + 1) (ε := 1 / ((m + 1 : ℕ) : ℝ)) (by positivity)
      refine hprob_of_ae hF_closed ?_
      filter_upwards [Filter.eventually_ge_atTop N₀] with j hj ω p
      have hφ_ge : N₀ ≤ φ_sub j := le_trans hj (hφ_mono.id_le j)
      let t_p : ℝ≥0 := ⟨((T + 1 : ℕ) : ℝ) * (p.1 : ℝ),
        mul_nonneg (Nat.cast_nonneg _) p.1.2.1⟩
      have ht_le : (t_p : ℝ) ≤ ((T + 1 : ℕ) : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) p.1.2.2
      have hx_le : |(k : ℝ) + (p.2 : ℝ)| ≤ |(k : ℝ)| + 1 := by
        calc |(k : ℝ) + (p.2 : ℝ)| ≤ |(k : ℝ)| + |(p.2 : ℝ)| := abs_add_le _ _
          _ = |(k : ℝ)| + (p.2 : ℝ) := by rw [abs_of_nonneg p.2.2.1]
          _ ≤ |(k : ℝ)| + 1 := by linarith [p.2.2.2]
      have herr := hN₀ (φ_sub j) hφ_ge t_p ht_le ((k : ℝ) + (p.2 : ℝ)) hx_le
      have hnn := shigaInterpU_nonneg (γ := γ) hu₀_nn b hh_bdd (φ_sub j) t_p ω
        ((k : ℝ) + (p.2 : ℝ))
      have hsplit := shigaInterpU_eq_init_add_Z (γ := γ) hu₀_cont hu₀_nn b hh_meas hh_bdd
        (φ_sub j) t_p ω ((k : ℝ) + (p.2 : ℝ))
      have hbox : (shigaCanonMap γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j) ω).1
          (T, k) p = shigaInterpZ γ u₀ b h M_h (φ_sub j) t_p ω ((k : ℝ) + (p.2 : ℝ)) := by
        simp only [shigaCanonMap_fst, shigaBoxMap_apply, t_p]
        congr 1; ring
      rw [hbox]
      have hdiff : shigaInterpInit u₀ b M_h (φ_sub j) t_p ((k : ℝ) + (p.2 : ℝ)) -
          shigaHeatFlow (((T + 1 : ℕ) : ℝ) * (p.1 : ℝ)) u₀ ((k : ℝ) + (p.2 : ℝ)) <
          1 / ((m + 1 : ℕ) : ℝ) := (abs_sub_lt_iff.1 herr).1
      linarith
    have hall : ∀ᵐ z ∂(P : Measure ShigaPathSpace),
        ∀ (m : ℕ) (p : unitInterval × unitInterval),
          -(1 / ((m + 1 : ℕ) : ℝ)) ≤
            shigaHeatFlow (((T + 1 : ℕ) : ℝ) * (p.1 : ℝ)) u₀ ((k : ℝ) + (p.2 : ℝ)) +
              z.1 (T, k) p := ae_all_iff.2 h4m
    filter_upwards [hall] with z hz p
    have hlim : Tendsto (fun m : ℕ ↦ -(1 / ((m + 1 : ℕ) : ℝ))) atTop (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun m : ℕ ↦ -(1 / ((m : ℝ) + 1))) atTop (𝓝 (-(0 : ℝ))) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      simpa [Nat.cast_add, Nat.cast_one] using h0
    exact le_of_tendsto' hlim (fun m ↦ hz m p)
  -- Part 5: global temperedness of box norms
  have h5 : ∀ᵐ z ∂(P : Measure ShigaPathSpace),
      ∀ (T m : ℕ), ∃ C : ℕ, ∀ k : ℤ,
        ‖z.1 (T, k)‖ * exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|) ≤ (C : ℝ) := by
    rw [ae_all_iff]; intro T
    rw [ae_all_iff]; intro m
    set lam : ℝ := 1 / (2 * ((m + 1 : ℕ) : ℝ))
    have hlam : 0 < lam := by positivity
    obtain ⟨C_box, hCbox0, hCbox⟩ := hbox_mom T lam hlam
    let w : ℤ → ℝ := fun k ↦ exp (-(1 / ((m + 1 : ℕ) : ℝ)) * |(k : ℝ)|)
    let term : ℤ → ShigaPathSpace → ℝ≥0∞ := fun k z ↦
      (ENNReal.ofReal (‖z.1 (T, k)‖ * w k)) ^ (26 : ℕ)
    have hterm_meas : ∀ k : ℤ, Measurable (term k) := fun k ↦
      (ENNReal.measurable_ofReal.comp
        ((continuous_norm.comp ((continuous_apply (T, k)).comp continuous_fst)).measurable.mul_const
          (w k))).pow_const 26
    have hterm_le : ∀ k : ℤ, ∫⁻ z, term k z ∂(P : Measure ShigaPathSpace) ≤
        ENNReal.ofReal (C_box * exp (-(26 * lam) * |(k : ℝ)|)) := by
      intro k
      have hrew : ∀ z : ShigaPathSpace, term k z =
          ENNReal.ofReal ((w k) ^ (26 : ℕ)) *
            (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ) := by
        intro z
        dsimp only [term]
        rw [ENNReal.ofReal_mul (norm_nonneg _), mul_pow, mul_comm,
          ← ENNReal.ofReal_pow (exp_pos _).le, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
      simp_rw [hrew]
      have hf_meas : Measurable
          (fun z : ShigaPathSpace ↦ (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)) := by
        have hcont : Continuous (fun z : ShigaPathSpace ↦ ‖z.1 (T, k)‖₊) :=
          continuous_nnNorm.comp ((continuous_apply (T, k)).comp continuous_fst)
        exact (hcont.measurable.coe_nnreal_ennreal).pow_const 26
      rw [lintegral_const_mul _ hf_meas]
      have h1 := mul_le_mul_of_nonneg_left
        (a := ENNReal.ofReal ((w k) ^ (26 : ℕ))) (hCbox k) bot_le
      refine h1.trans ?_
      rw [← ENNReal.ofReal_mul (pow_nonneg (exp_pos _).le 26)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hw26 : (w k) ^ (26 : ℕ) = exp (-(26 * (1 / ((m + 1 : ℕ) : ℝ))) * |(k : ℝ)|) := by
        dsimp only [w]; rw [← exp_nat_mul]; congr 1; push_cast; ring
      rw [hw26]
      have hexp_eq : exp (-(26 * (1 / ((m + 1 : ℕ) : ℝ))) * |(k : ℝ)|) *
            (C_box * exp (26 * lam * |(k : ℝ)|)) =
          C_box * exp (-(26 * lam) * |(k : ℝ)|) := by
        have hsum : -(26 * (1 / ((m + 1 : ℕ) : ℝ))) * |(k : ℝ)| + 26 * lam * |(k : ℝ)| =
            -(26 * lam) * |(k : ℝ)| := by
          dsimp only [lam]; field_simp; ring
        calc exp (-(26 * (1 / ((m + 1 : ℕ) : ℝ))) * |(k : ℝ)|) *
              (C_box * exp (26 * lam * |(k : ℝ)|))
            = C_box * (exp (-(26 * (1 / ((m + 1 : ℕ) : ℝ))) * |(k : ℝ)|) *
                exp (26 * lam * |(k : ℝ)|)) := by ring
          _ = C_box * exp (-(26 * (1 / ((m + 1 : ℕ) : ℝ))) * |(k : ℝ)| +
                26 * lam * |(k : ℝ)|) := by rw [← exp_add]
          _ = C_box * exp (-(26 * lam) * |(k : ℝ)|) := by rw [hsum]
      rw [hexp_eq]
    have hsum_real : Summable (fun k : ℤ ↦ C_box * exp (-(26 * lam) * |(k : ℝ)|)) :=
      (summable_int_exp_neg_mul_abs (by positivity : 0 < 26 * lam)).mul_left C_box
    have hlint_lt : ∫⁻ z, ∑' k : ℤ, term k z ∂(P : Measure ShigaPathSpace) < ⊤ := by
      rw [lintegral_tsum fun k ↦ (hterm_meas k).aemeasurable]
      calc ∑' k : ℤ, ∫⁻ z, term k z ∂(P : Measure ShigaPathSpace)
          ≤ ∑' k : ℤ, ENNReal.ofReal (C_box * exp (-(26 * lam) * |(k : ℝ)|)) :=
            tsum_le_tsum hterm_le
        _ = ENNReal.ofReal (∑' k : ℤ, C_box * exp (-(26 * lam) * |(k : ℝ)|)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum_real).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    have hae_lt : ∀ᵐ z ∂(P : Measure ShigaPathSpace), ∑' k : ℤ, term k z < ⊤ :=
      ae_lt_top (Measurable.tsum hterm_meas) hlint_lt.ne
    filter_upwards [hae_lt] with z hz
    refine ⟨⌈1 + (∑' k : ℤ, term k z).toReal⌉₊, fun k ↦ ?_⟩
    set a : ℝ := ‖z.1 (T, k)‖ * w k
    have ha0 : 0 ≤ a := mul_nonneg (norm_nonneg _) (exp_pos _).le
    have hterm_le_sum : ENNReal.ofReal (a ^ (26 : ℕ)) ≤ ∑' j : ℤ, term j z := by
      rw [ENNReal.ofReal_pow ha0]
      exact le_tsum (fun j ↦ term j z) k
    have ha26 : a ^ (26 : ℕ) ≤ (∑' j : ℤ, term j z).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hz.ne).1 hterm_le_sum
    have ha_le : a ≤ 1 + a ^ (26 : ℕ) := by
      rcases le_or_gt a 1 with hle | hgt
      · linarith [pow_nonneg ha0 26]
      · have hpow : a ≤ a ^ (26 : ℕ) := by
          simpa only [pow_one] using pow_le_pow_right₀ hgt.le (by norm_num : 1 ≤ 26)
        linarith
    exact (ha_le.trans (by linarith)).trans (Nat.le_ceil _)
  filter_upwards [h1, h2, h3, h4, h5] with z hz1 hz2 hz3 hz4 hz5
  exact ⟨hz1, hz2, hz3, hz4, hz5⟩

/-- Almost-sure joint space-time continuity of `shigaLimU` under any weak limit `P`. -/
theorem ae_continuous_shigaLimU_joint
    {γ : ℝ} {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume : Measure ℝ)))
    {h : ℕ → ℝ → ℝ} {M_h : ℝ} (hh_meas : ∀ k, Measurable (h k))
    (hh_bdd : ∀ k y, |h k y| ≤ √(max M_h 0))
    {P : ProbabilityMeasure ShigaPathSpace} {φ_sub : ℕ → ℕ}
    (hφ_mono : StrictMono φ_sub)
    (hweak : Tendsto (β := ProbabilityMeasure ShigaPathSpace)
      (fun j ↦ ⟨shigaCanonLaw γ u₀ b h M_h hu₀_cont hu₀_nn hh_meas hh_bdd (φ_sub j),
        inferInstance⟩) atTop (𝓝 P))
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|))) :
    ∀ᵐ z ∂(P : Measure ShigaPathSpace),
      Continuous (fun p : ℝ≥0 × ℝ ↦ shigaLimU u₀ p.1 z p.2) :=
  (ae_mem_shigaGlobalGood hu₀_cont hu₀_nn hu₀_tem b hh_meas hh_bdd hφ_mono hweak
    hbox_mom).mono fun _ hz ↦ continuous_shigaLimU_joint_of_mem_globalGood hu₀_cont hu₀_tem hz

/-- Continuous `L^{26}` box-norm envelope on `[0, T + 1] × [-R, R]`. -/
def shigaBoxDom (T R : ℕ) (z : ShigaPathSpace) : ℝ :=
  ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ‖z.1 (T, k)‖

lemma continuous_shigaBoxDom (T R : ℕ) : Continuous (shigaBoxDom T R) :=
  continuous_finsetSum _ fun k _ ↦
    continuous_norm.comp ((continuous_apply (T, k)).comp continuous_fst)

lemma shigaBoxDom_nonneg (T R : ℕ) (z : ShigaPathSpace) : 0 ≤ shigaBoxDom T R z :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

lemma memLp_shigaBoxDom {P : ProbabilityMeasure ShigaPathSpace}
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|)))
    (T R : ℕ) {p : ℝ≥0∞} (hp : p ≤ (26 : ℝ≥0∞)) :
    MemLp (shigaBoxDom T R) p (P : Measure ShigaPathSpace) := by
  obtain ⟨C_box, _, hCbox⟩ := hbox_mom T 1 zero_lt_one
  have hterm : ∀ k : ℤ, MemLp (fun z : ShigaPathSpace ↦ ‖z.1 (T, k)‖) (26 : ℝ≥0∞)
      (P : Measure ShigaPathSpace) := fun k ↦ by
    have hcont : Continuous (fun z : ShigaPathSpace ↦ ‖z.1 (T, k)‖) :=
      continuous_norm.comp ((continuous_apply (T, k)).comp continuous_fst)
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hcont.aestronglyMeasurable]
    have hrpow : ∫⁻ z, ‖‖z.1 (T, k)‖‖ₑ ^ (26 : ℝ≥0∞).toReal
          ∂(P : Measure ShigaPathSpace) ≤
        ENNReal.ofReal (C_box * exp (26 * 1 * |(k : ℝ)|)) := by
      have hrew : ∀ z : ShigaPathSpace,
          ‖‖z.1 (T, k)‖‖ₑ ^ (26 : ℝ≥0∞).toReal =
            (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ) := by
        intro z
        rw [eNorm_norm, show ((26 : ℝ≥0∞).toReal) = ((26 : ℕ) : ℝ) by norm_num,
          ENNReal.rpow_natCast, eNorm_eq_nnNorm]
      simp_rw [hrew]
      exact hCbox k
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (lt_of_le_of_lt hrpow ENNReal.ofReal_lt_top).ne
  have hmem26 : MemLp (shigaBoxDom T R) (26 : ℝ≥0∞) (P : Measure ShigaPathSpace) := by
    change MemLp (fun z : ShigaPathSpace ↦
      ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), ‖z.1 (T, k)‖) (26 : ℝ≥0∞) _
    classical
    induction (Finset.Icc (-(R : ℤ)) (R : ℤ)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hmem26.mono_exponent hp

lemma shigaLimU_le_of_mem_globalGood {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    (T R : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {z : ShigaPathSpace}, z ∈ shigaGlobalGood u₀ →
      ∀ {t : ℝ≥0}, (t : ℝ) ≤ ((T + 1 : ℕ) : ℝ) →
        ∀ {x : ℝ}, |x| ≤ (R : ℝ) →
          shigaLimU u₀ t z x ≤ M + shigaBoxDom T R z := by
  obtain ⟨C_half, hChalf⟩ := hu₀_tem (1 / 2) (by norm_num)
  let K : Set (ℝ≥0 × ℝ) :=
    Set.Icc (0 : ℝ≥0) ⟨((T + 1 : ℕ) : ℝ), by positivity⟩ ×ˢ
      Set.Icc (-(R : ℝ)) (R : ℝ)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn
    (continuous_shigaHeatFlow_of_tempered hu₀_cont hChalf).continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, fun {z} hz {t} ht {x} hx ↦ ?_⟩
  have hmemK : (t, x) ∈ K := ⟨⟨t.2, by exact_mod_cast ht⟩, abs_le.1 hx⟩
  have hheat_le : shigaHeatFlow (t : ℝ) u₀ x ≤ max M₀ 0 :=
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ (t, x) hmemK)).trans
      (le_max_left _ _)
  have hk_mem : ⌊x⌋ ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
    rw [Finset.mem_Icc]
    have hx_bounds := abs_le.1 hx
    refine ⟨Int.le_floor.2 (by exact_mod_cast hx_bounds.1), ?_⟩
    exact Int.floor_le_iff.2 (by push_cast; linarith)
  have hU_eq : shigaLimU u₀ t z x =
      shigaHeatFlow (t : ℝ) u₀ x +
        z.1 (T, ⌊x⌋) (shigaTimeCoord T t, shigaSpaceCoord x) := by
    have h := shigaLimU_eq_box_of_mem_globalGood hz ht ⌊x⌋ (shigaSpaceCoord x)
    rwa [int_floor_add_shigaSpaceCoord x] at h
  have hZ_le : z.1 (T, ⌊x⌋) (shigaTimeCoord T t, shigaSpaceCoord x) ≤ shigaBoxDom T R z := by
    calc z.1 (T, ⌊x⌋) (shigaTimeCoord T t, shigaSpaceCoord x)
        ≤ ‖z.1 (T, ⌊x⌋)‖ :=
          (le_abs_self _).trans
            (by simpa [Real.norm_eq_abs] using (z.1 (T, ⌊x⌋)).norm_coe_le_norm _)
      _ ≤ shigaBoxDom T R z :=
          Finset.single_le_sum (f := fun k : ℤ ↦ ‖z.1 (T, k)‖)
            (fun _ _ ↦ norm_nonneg _) hk_mem
  rw [hU_eq]
  exact add_le_add hheat_le hZ_le

end GlobalGoodEvent

/-! ### Section 3: Adaptedness and `L^p` / Integrability of Spatial Pairings and Drift -/

section AdaptednessAndIntegrability

/-- Uniform left-endpoint Riemann sum convergence for continuous `f : ℝ → ℝ` on `[a, b]`. -/
lemma tendsto_riemannSum_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + 1),
        ((b - a) / ((N + 1 : ℕ) : ℝ)) *
          f (a + (i : ℝ) * ((b - a) / ((N + 1 : ℕ) : ℝ))))
      atTop (𝓝 (∫ u in a..b, f u)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [intervalIntegral.integral_same]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba : 0 < b - a := sub_pos.2 hlt
  have huc := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  set h : ℝ := (b - a) / ((N + 1 : ℕ) : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_lt : h < δ := by
    have h1 : (b - a) / δ < ((N + 1 : ℕ) : ℝ) := by
      have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hN
      push_cast; linarith
    have h2 := (div_lt_iff₀ hδ).1 h1
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
    linarith
  let x : ℕ → ℝ := fun i ↦ a + (i : ℝ) * h
  have hx0 : x 0 = a := by simp [x]
  have hxN : x (N + 1) = b := by
    dsimp only [x, h]
    rw [mul_div_cancel₀ _ (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0)]
    ring
  have hsplit : ∫ u in a..b, f u =
      ∑ i ∈ Finset.range (N + 1), ∫ u in (x i)..(x (i + 1)), f u := by
    rw [← hx0, ← hxN]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun i _ ↦ hf.intervalIntegrable _ _)).symm
  have hconst_int : ∀ i : ℕ, h * f (x i) = ∫ _u in (x i)..(x (i + 1)), f (x i) := fun i ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hstep : x (i + 1) - x i = h := by
      dsimp only [x]; push_cast; ring
    rw [hstep]
  have hdiff_eq : (∑ i ∈ Finset.range (N + 1), h * f (x i)) - ∫ u in a..b, f u =
      ∑ i ∈ Finset.range (N + 1), ∫ u in (x i)..(x (i + 1)), (f (x i) - f u) := by
    rw [hsplit, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hconst_int i, ← intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rw [Real.dist_eq, hdiff_eq]
  have hle : |∑ i ∈ Finset.range (N + 1), ∫ u in (x i)..(x (i + 1)), (f (x i) - f u)| ≤
      ε / 2 := by
    calc |∑ i ∈ Finset.range (N + 1), ∫ u in (x i)..(x (i + 1)), (f (x i) - f u)|
        ≤ ∑ i ∈ Finset.range (N + 1), |∫ u in (x i)..(x (i + 1)), (f (x i) - f u)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (N + 1), h * (ε / (2 * (b - a))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_lt : i < N + 1 := Finset.mem_range.1 hi
          have hxi_le : x i ≤ x (i + 1) := by dsimp only [x]; push_cast; nlinarith
          have hxi_mem : x i ∈ Set.Icc a b := by
            refine ⟨by dsimp only [x]; nlinarith [Nat.cast_nonneg (α := ℝ) i], ?_⟩
            have hleN : (i : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hi_lt.le
            calc x i = a + (i : ℝ) * h := rfl
              _ ≤ a + ((N + 1 : ℕ) : ℝ) * h := by nlinarith
              _ = b := hxN
          have hxi1_le_b : x (i + 1) ≤ b := by
            have hleN : ((i + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast hi_lt
            calc x (i + 1) = a + ((i + 1 : ℕ) : ℝ) * h := rfl
              _ ≤ a + ((N + 1 : ℕ) : ℝ) * h := by nlinarith
              _ = b := hxN
          have hbound : ∀ u ∈ Set.Ioc (x i) (x (i + 1)),
              ‖f (x i) - f u‖ ≤ ε / (2 * (b - a)) := by
            intro u hu
            have hu_mem : u ∈ Set.Icc a b :=
              ⟨hxi_mem.1.trans hu.1.le, hu.2.trans hxi1_le_b⟩
            have hdist : dist (x i) u < δ := by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu.1.le), neg_sub]
              have hstep : x (i + 1) - x i = h := by dsimp only [x]; push_cast; ring
              linarith [hu.2]
            have hlt_uc := hδ_uc (x i) hxi_mem u hu_mem hdist
            rw [Real.dist_eq] at hlt_uc
            simpa [Real.norm_eq_abs] using hlt_uc.le
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun u ↦ f (x i) - f u) (a := x i) (b := x (i + 1)) (C := ε / (2 * (b - a)))
            fun u hu ↦ by
              rw [Set.uIoc_of_le hxi_le] at hu
              exact hbound u hu
          have hstep : |x (i + 1) - x i| = h := by
            have : x (i + 1) - x i = h := by dsimp only [x]; push_cast; ring
            rw [this, abs_of_pos hh_pos]
          rw [Real.norm_eq_abs, hstep, mul_comm] at h1
          exact h1
      _ = ((N + 1 : ℕ) : ℝ) * (h * (ε / (2 * (b - a)))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ε / 2 := by
          dsimp only [h]
          field_simp [hba.ne', (by positivity : ((N + 1 : ℕ) : ℝ) ≠ 0)]
  linarith

/-- Extract a natural-number radius `R` containing the support of a compactly supported `g`. -/
lemma exists_nat_radius_of_hasCompactSupport {g : ℝ → ℝ} (hsupp : HasCompactSupport g) :
    ∃ R : ℕ, 0 < R ∧ ∀ x : ℝ, (R : ℝ) < |x| → g x = 0 := by
  obtain ⟨r, hr⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hsupp.isBounded
  refine ⟨⌈max r 0⌉₊ + 1, Nat.succ_pos _, fun x hx ↦ ?_⟩
  by_contra hgx
  have hmem : x ∈ Metric.closedBall (0 : ℝ) r :=
    hr (subset_tsupport g (Function.mem_support.2 hgx))
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
  have hr_le : r ≤ (⌈max r 0⌉₊ : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
  push_cast at hx
  linarith

lemma integral_eq_intervalIntegral_of_radius {f g : ℝ → ℝ} {R : ℕ}
    (hgR : ∀ x : ℝ, (R : ℝ) < |x| → g x = 0) :
    ∫ x : ℝ, f x * g x = ∫ x in (-(R : ℝ))..(R : ℝ), f x * g x := by
  have hle : (-(R : ℝ)) ≤ (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
  rw [intervalIntegral.integral_of_le hle, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x : ℝ ∂volume, x ≠ -(R : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with x hx
  by_cases hmem : x ∈ Set.Ioc (-(R : ℝ)) (R : ℝ)
  · simp [Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem]
    have hgt : (R : ℝ) < |x| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hmem
      rcases hmem with h1 | h2
      · have hlt : x < -(R : ℝ) := lt_of_le_of_ne h1 hx
        rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) R])]
        linarith
      · rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) R])]
        exact h2
    rw [hgR x hgt, mul_zero]

/-- **Adaptedness of spatial pairings**: for every continuous compactly supported `g`,
`z ↦ ∫ x, shigaLimU u₀ t z x * g x` is `shigaFiltration t`-strongly measurable. -/
theorem stronglyMeasurable_integral_shigaLimU_mul
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g) (t : ℝ≥0) :
    StronglyMeasurable[shigaFiltration t]
      (fun z : ShigaPathSpace ↦ ∫ x : ℝ, shigaLimU u₀ t z x * g x) := by
  obtain ⟨R, _, hgR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  let pt : ℕ → ℕ → ℝ := fun N i ↦
    -(R : ℝ) + (i : ℝ) * (((R : ℝ) - (-(R : ℝ))) / ((N + 1 : ℕ) : ℝ))
  let S : ℕ → ShigaPathSpace → ℝ := fun N z ↦
    ∑ i ∈ Finset.range (N + 1),
      (((R : ℝ) - (-(R : ℝ))) / ((N + 1 : ℕ) : ℝ)) *
        (shigaLimU u₀ t z (pt N i) * g (pt N i))
  have hS_sm : ∀ N : ℕ, StronglyMeasurable[shigaFiltration t] (S N) := fun N ↦ by
    refine Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_
    exact ((((measurable_shigaLimU_eval u₀ t _).mul_const _).const_mul _)).stronglyMeasurable
  have hS_lim : ∀ z : ShigaPathSpace,
      Tendsto (fun N ↦ S N z) atTop
        (𝓝 (∫ x : ℝ, shigaLimU u₀ t z x * g x)) := fun z ↦ by
    rw [integral_eq_intervalIntegral_of_radius hgR]
    exact tendsto_riemannSum_intervalIntegral
      ((continuous_shigaLimU_space hu₀_cont hu₀_tem t z).mul hg)
      (by linarith [Nat.cast_nonneg (α := ℝ) R])
  exact stronglyMeasurable_of_tendsto atTop hS_sm (tendsto_pi_nhds.2 hS_lim)

/-- `L^p` bound (`p ≤ 26`) for spatial pairings of `shigaLimU`. -/
theorem memLp_integral_shigaLimU_mul
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {P : ProbabilityMeasure ShigaPathSpace}
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|)))
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g)
    (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≤ (26 : ℝ≥0∞)) :
    MemLp (fun z : ShigaPathSpace ↦ ∫ x : ℝ, shigaLimU u₀ t z x * g x) p
      (P : Measure ShigaPathSpace) := by
  obtain ⟨R, _, hgR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  obtain ⟨Mg, hMg⟩ := hg.bounded_above_of_compact_support hsupp
  have hMg0 : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0)
  set T : ℕ := shigaSliceT t
  obtain ⟨Mu, hMu0, hMu⟩ := shigaLimU_le_of_mem_globalGood hu₀_cont hu₀_tem T R
  have hdom_mem : MemLp (fun z : ShigaPathSpace ↦
      ((2 * (R : ℝ)) * Mg) * (Mu + shigaBoxDom T R z)) p (P : Measure ShigaPathSpace) :=
    ((memLp_const Mu).add (memLp_shigaBoxDom hbox_mom T R hp)).const_mul _
  have hsm : StronglyMeasurable
      (fun z : ShigaPathSpace ↦ ∫ x : ℝ, shigaLimU u₀ t z x * g x) :=
    (stronglyMeasurable_integral_shigaLimU_mul hu₀_cont hu₀_tem hg hsupp t).mono
      (shigaFiltration.le t)
  refine hdom_mem.mono' hsm.aestronglyMeasurable ?_
  filter_upwards [hgood] with z hz
  rw [integral_eq_intervalIntegral_of_radius hgR, Real.norm_eq_abs]
  have hle : (-(R : ℝ)) ≤ (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x ↦ shigaLimU u₀ t z x * g x) (a := -(R : ℝ)) (b := (R : ℝ))
    (C := (Mu + shigaBoxDom T R z) * Mg) fun x hx ↦ by
      rw [Set.uIoc_of_le hle] at hx
      have hxabs : |x| ≤ (R : ℝ) := abs_le.2 ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (shigaLimU_nonneg hu₀_nn t z x)]
      exact mul_le_mul (hMu hz (le_shigaSliceT_add_one t) hxabs)
        (by simpa [Real.norm_eq_abs] using hMg x) (abs_nonneg _)
        (add_nonneg hMu0 (shigaBoxDom_nonneg T R z))
  rw [Real.norm_eq_abs, show |(R : ℝ) - -(R : ℝ)| = 2 * (R : ℝ) by
    rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]] at h1
  calc |∫ x in (-(R : ℝ))..(R : ℝ), shigaLimU u₀ t z x * g x|
      ≤ (Mu + shigaBoxDom T R z) * Mg * (2 * (R : ℝ)) := h1
    _ = ((2 * (R : ℝ)) * Mg) * (Mu + shigaBoxDom T R z) := by ring

/-- `L^p` bound (`p ≤ 26`) for time-integrated drift pairings of `shigaLimU`. -/
theorem memLp_drift_shigaLimU
    {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_tem : ∀ lam : ℝ, 0 < lam →
      ∃ C : ℝ, ∀ x : ℝ, |u₀ x| * exp (-lam * |x|) ≤ C)
    {P : ProbabilityMeasure ShigaPathSpace}
    (hgood : ∀ᵐ z ∂(P : Measure ShigaPathSpace), z ∈ shigaGlobalGood u₀)
    (hbox_mom : ∀ (T : ℕ) (lam : ℝ), 0 < lam →
      ∃ C_box : ℝ, 0 ≤ C_box ∧
        ∀ k : ℤ, ∫⁻ z, (‖z.1 (T, k)‖₊ : ℝ≥0∞) ^ (26 : ℕ)
            ∂(P : Measure ShigaPathSpace) ≤
          ENNReal.ofReal (C_box * exp (26 * lam * |(k : ℝ)|)))
    {g : ℝ → ℝ} (hg : Continuous g) (hsupp : HasCompactSupport g)
    (t : ℝ≥0) {p : ℝ≥0∞} (hp : p ≤ (26 : ℝ≥0∞)) :
    MemLp (fun z : ShigaPathSpace ↦
        ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x : ℝ, shigaLimU u₀ s z x * g x) ∂nnvolume)
      p (P : Measure ShigaPathSpace) := by
  obtain ⟨R, _, hgR⟩ := exists_nat_radius_of_hasCompactSupport hsupp
  obtain ⟨Mg, hMg⟩ := hg.bounded_above_of_compact_support hsupp
  have hMg0 : 0 ≤ Mg := (norm_nonneg (g 0)).trans (hMg 0)
  set T : ℕ := shigaSliceT t
  obtain ⟨Mu, hMu0, hMu⟩ := shigaLimU_le_of_mem_globalGood hu₀_cont hu₀_tem T R
  -- AEStronglyMeasurable via a.e. time Riemann-sum approximation
  let D : ℕ → ShigaPathSpace → ℝ := fun N z ↦
    ∑ i ∈ Finset.range (N + 1),
      ((t : ℝ) / ((N + 1 : ℕ) : ℝ)) *
        ∫ x : ℝ, shigaLimU u₀
          (Real.toNNReal ((i : ℝ) * ((t : ℝ) / ((N + 1 : ℕ) : ℝ)))) z x * g x
  have hD_aesm : ∀ N : ℕ,
      AEStronglyMeasurable (D N) (P : Measure ShigaPathSpace) := fun N ↦ by
    refine (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ ?_).aestronglyMeasurable
    exact (((stronglyMeasurable_integral_shigaLimU_mul hu₀_cont hu₀_tem hg hsupp _).mono
      (shigaFiltration.le _)).const_mul _)
  have hD_lim : ∀ᵐ z ∂(P : Measure ShigaPathSpace),
      Tendsto (fun N ↦ D N z) atTop
        (𝓝 (∫ s in Set.Ioc (0 : ℝ≥0) t,
          (∫ x : ℝ, shigaLimU u₀ s z x * g x) ∂nnvolume)) := by
    filter_upwards [hgood] with z hz
    rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le : (0 : ℝ≥0) ≤ t)]
    have hcont_s : Continuous
        (fun s : ℝ≥0 ↦ ∫ x : ℝ, shigaLimU u₀ s z x * g x) :=
      continuous_integral_mul_of_hasCompactSupport
        (continuous_shigaLimU_joint_of_mem_globalGood hu₀_cont hu₀_tem hz) hg hsupp
    have hcont_r : Continuous
        (fun r : ℝ ↦ ∫ x : ℝ, shigaLimU u₀ (Real.toNNReal r) z x * g x) :=
      hcont_s.comp continuous_real_toNNReal
    simpa [D] using
      tendsto_riemannSum_intervalIntegral hcont_r (show (0 : ℝ) ≤ (t : ℝ) from t.2)
  have haesm : AEStronglyMeasurable
      (fun z : ShigaPathSpace ↦
        ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ x : ℝ, shigaLimU u₀ s z x * g x) ∂nnvolume)
      (P : Measure ShigaPathSpace) :=
    aestronglyMeasurable_of_tendsto_ae atTop hD_aesm hD_lim
  have hdom_mem : MemLp (fun z : ShigaPathSpace ↦
      ((t : ℝ) * ((2 * (R : ℝ)) * Mg)) * (Mu + shigaBoxDom T R z))
      p (P : Measure ShigaPathSpace) :=
    ((memLp_const Mu).add (memLp_shigaBoxDom hbox_mom T R hp)).const_mul _
  refine hdom_mem.mono' haesm ?_
  filter_upwards [hgood] with z hz
  rw [setIntegral_Ioc_nnvolume_eq_intervalIntegral (zero_le : (0 : ℝ≥0) ≤ t),
    NNReal.coe_zero, Real.norm_eq_abs]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r : ℝ ↦ ∫ x : ℝ, shigaLimU u₀ (Real.toNNReal r) z x * g x)
    (a := (0 : ℝ)) (b := (t : ℝ))
    (C := ((2 * (R : ℝ)) * Mg) * (Mu + shigaBoxDom T R z)) fun r hr ↦ by
      rw [Set.uIoc_of_le (NNReal.coe_nonneg t)] at hr
      have hr_le : ((Real.toNNReal r : ℝ≥0) : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by
        rw [Real.coe_toNNReal _ hr.1.le]
        exact hr.2.trans (le_shigaSliceT_add_one t)
      rw [integral_eq_intervalIntegral_of_radius hgR, Real.norm_eq_abs]
      have hle : (-(R : ℝ)) ≤ (R : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) R]
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x ↦ shigaLimU u₀ (Real.toNNReal r) z x * g x)
        (a := -(R : ℝ)) (b := (R : ℝ))
        (C := (Mu + shigaBoxDom T R z) * Mg) fun x hx ↦ by
          rw [Set.uIoc_of_le hle] at hx
          have hxabs : |x| ≤ (R : ℝ) := abs_le.2 ⟨hx.1.le, hx.2⟩
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (shigaLimU_nonneg hu₀_nn _ z x)]
          exact mul_le_mul (hMu hz hr_le hxabs)
            (by simpa [Real.norm_eq_abs] using hMg x) (abs_nonneg _)
            (add_nonneg hMu0 (shigaBoxDom_nonneg T R z))
      rw [Real.norm_eq_abs, show |(R : ℝ) - -(R : ℝ)| = 2 * (R : ℝ) by
        rw [sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]] at h2
      linarith
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at h1
  linarith

end AdaptednessAndIntegrability

end ProbabilityTheory.Shiga
