/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure

/-!
# Coercive Young Measures and Weak-* Convergence

This file defines probability Young measures `PaperLib.MeasureTheory.IsProbYoungMeasure`, the
`L^∞`–`L^1` pairing `PaperLib.MeasureTheory.youngMeasureLInfL1Pairing`, weak-* convergence
`PaperLib.MeasureTheory.TendstoWeakStarYoungMeasure`, and coercive sublevel sets
`PaperLib.MeasureTheory.coerciveYoungMeasureSet` of Young measures bounded in energy on compact
sets.

## Main Definitions

* `PaperLib.MeasureTheory.IsProbYoungMeasure`: Young measures whose fibers are probability
  measures.
* `PaperLib.MeasureTheory.youngMeasureLInfL1Pairing`: the pairing
  `∫ x, youngPairing (ν x) (g x) ∂μ`.
* `PaperLib.MeasureTheory.TendstoWeakStarYoungMeasure`: weak-* convergence against Carathéodory
  test functions `g : α → E → ℝ` vanishing at infinity in `E` with integrable envelope.
* `PaperLib.MeasureTheory.coerciveYoungMeasureSet`: the set of probability Young measures `ν`
  satisfying `∫ x in K, ∫ y, ς y ∂(ν x) ∂μ ≤ C` for every compact set `K ⊆ α`.
-/

noncomputable section

public section

open MeasureTheory

namespace PaperLib.MeasureTheory

section ProbabilityYoungMeasure

variable {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]

/-- A probability Young measure is a Young measure `ν : α → Measure E` whose fibers `ν x`
are probability measures. -/
@[expose]
def IsProbYoungMeasure (ν : α → Measure E) : Prop :=
  IsYoungMeasure ν ∧ ∀ x, IsProbabilityMeasure (ν x)

theorem isProbYoungMeasure_def (ν : α → Measure E) :
    IsProbYoungMeasure ν ↔ IsYoungMeasure ν ∧ ∀ x, IsProbabilityMeasure (ν x) :=
  Iff.rfl

@[grind =]
theorem isProbYoungMeasure_iff (ν : α → Measure E) :
    IsProbYoungMeasure ν ↔ IsYoungMeasure ν ∧ ∀ x, IsProbabilityMeasure (ν x) :=
  Iff.rfl

theorem IsProbYoungMeasure.isYoungMeasure {ν : α → Measure E} (hν : IsProbYoungMeasure ν) :
    IsYoungMeasure ν :=
  hν.1

theorem IsProbYoungMeasure.isProbabilityMeasure {ν : α → Measure E}
    (hν : IsProbYoungMeasure ν) (x : α) :
    IsProbabilityMeasure (ν x) :=
  hν.2 x

theorem IsYoungMeasure.isProbYoungMeasure {ν : α → Measure E} (hν : IsYoungMeasure ν) :
    IsProbYoungMeasure ν :=
  ⟨hν, fun x ↦ hν.isProbabilityMeasure x⟩

end ProbabilityYoungMeasure

section WeakStarPairing

variable {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]

/-- The `L^∞`–`L^1` pairing of a Young measure `ν : α → Measure E` with a test function
`g : α → E → ℝ` with respect to `μ : Measure α`. -/
@[expose]
def youngMeasureLInfL1Pairing (μ : Measure α) (ν : α → Measure E) (g : α → E → ℝ) : ℝ :=
  ∫ x, youngPairing (ν x) (g x) ∂μ

theorem youngMeasureLInfL1Pairing_def (μ : Measure α) (ν : α → Measure E) (g : α → E → ℝ) :
    youngMeasureLInfL1Pairing μ ν g = ∫ x, youngPairing (ν x) (g x) ∂μ :=
  rfl

@[simp]
theorem youngMeasureLInfL1Pairing_zero_right (μ : Measure α) (ν : α → Measure E) :
    youngMeasureLInfL1Pairing μ ν 0 = 0 := by
  simp [youngMeasureLInfL1Pairing_def]

end WeakStarPairing

section WeakStarConvergence

variable {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [MeasurableSpace E]

/-- Weak-* convergence of a sequence of Young measures `νSeq : ℕ → α → Measure E` to `ν`
against Carathéodory test functions `g : α → E → ℝ` vanishing at infinity on `E` and dominated
by a `μ`-integrable envelope. -/
@[expose]
def TendstoWeakStarYoungMeasure (μ : Measure α)
    (νSeq : ℕ → α → Measure E) (ν : α → Measure E) : Prop :=
  ∀ g : α → E → ℝ, IsCaratheodoryIntegrand g →
    (∀ x, Filter.Tendsto (g x) (Filter.cocompact E) (nhds 0)) →
    (∃ M : α → ℝ, Integrable M μ ∧ ∀ x y, ‖g x y‖ ≤ M x) →
    Filter.Tendsto (fun n ↦ youngMeasureLInfL1Pairing μ (νSeq n) g)
      Filter.atTop (nhds (youngMeasureLInfL1Pairing μ ν g))

theorem tendstoWeakStarYoungMeasure_def (μ : Measure α)
    (νSeq : ℕ → α → Measure E) (ν : α → Measure E) :
    TendstoWeakStarYoungMeasure μ νSeq ν ↔
      ∀ g : α → E → ℝ, IsCaratheodoryIntegrand g →
        (∀ x, Filter.Tendsto (g x) (Filter.cocompact E) (nhds 0)) →
        (∃ M : α → ℝ, Integrable M μ ∧ ∀ x y, ‖g x y‖ ≤ M x) →
        Filter.Tendsto (fun n ↦ youngMeasureLInfL1Pairing μ (νSeq n) g)
          Filter.atTop (nhds (youngMeasureLInfL1Pairing μ ν g)) :=
  Iff.rfl

theorem tendstoWeakStarYoungMeasure_const (μ : Measure α) (ν : α → Measure E) :
    TendstoWeakStarYoungMeasure μ (fun _ ↦ ν) ν :=
  fun _ _ _ _ ↦ tendsto_const_nhds

end WeakStarConvergence

section CoerciveSet

variable {α E : Type*} [MeasurableSpace α] [TopologicalSpace α] [MeasurableSpace E]

/-- The coercive sublevel set of probability Young measures `ν : α → Measure E` whose
`ς`-energy is fiberwise integrable, integrable on every compact set `K ⊆ α`, and bounded above
by `C` on every compact set `K ⊆ α`. -/
@[expose]
def coerciveYoungMeasureSet (μ : Measure α) (ς : E → ℝ) (C : ℝ) : Set (α → Measure E) :=
  {ν | IsProbYoungMeasure ν ∧ (∀ x, Integrable ς (ν x)) ∧
    ∀ K : Set α, IsCompact K →
      IntegrableOn (fun x ↦ ∫ y, ς y ∂(ν x)) K μ ∧ ∫ x in K, ∫ y, ς y ∂(ν x) ∂μ ≤ C}

theorem coerciveYoungMeasureSet_def (μ : Measure α) (ς : E → ℝ) (C : ℝ) :
    coerciveYoungMeasureSet μ ς C =
      {ν | IsProbYoungMeasure ν ∧ (∀ x, Integrable ς (ν x)) ∧
        ∀ K : Set α, IsCompact K →
          IntegrableOn (fun x ↦ ∫ y, ς y ∂(ν x)) K μ ∧ ∫ x in K, ∫ y, ς y ∂(ν x) ∂μ ≤ C} :=
  rfl

@[grind =]
theorem mem_coerciveYoungMeasureSet_iff (μ : Measure α) (ς : E → ℝ) (C : ℝ)
    (ν : α → Measure E) :
    ν ∈ coerciveYoungMeasureSet μ ς C ↔
      IsProbYoungMeasure ν ∧ (∀ x, Integrable ς (ν x)) ∧
        ∀ K : Set α, IsCompact K →
          IntegrableOn (fun x ↦ ∫ y, ς y ∂(ν x)) K μ ∧ ∫ x in K, ∫ y, ς y ∂(ν x) ∂μ ≤ C :=
  Iff.rfl

theorem coerciveYoungMeasureSet_mono {μ : Measure α} {ς : E → ℝ} {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) :
    coerciveYoungMeasureSet μ ς C₁ ⊆ coerciveYoungMeasureSet μ ς C₂ :=
  fun _ hν ↦ ⟨hν.1, hν.2.1, fun K hK ↦ ⟨(hν.2.2 K hK).1, (hν.2.2 K hK).2.trans hC⟩⟩

theorem dirac_mem_coerciveYoungMeasureSet [MeasurableSingletonClass E]
    {μ : Measure α} {ς : E → ℝ} {C : ℝ} {u : α → E}
    (hu : Measurable u)
    (hK_int : ∀ K : Set α, IsCompact K → IntegrableOn (fun x ↦ ς (u x)) K μ)
    (hbound : ∀ K : Set α, IsCompact K → ∫ x in K, ς (u x) ∂μ ≤ C) :
    (fun x ↦ Measure.dirac (u x)) ∈ coerciveYoungMeasureSet μ ς C := by
  refine ⟨IsYoungMeasure.isProbYoungMeasure (isYoungMeasure_dirac hu),
    fun x ↦ integrable_dirac (by simp), fun K hK ↦ ?_⟩
  simpa [integral_dirac] using ⟨hK_int K hK, hbound K hK⟩

end CoerciveSet

section Witnesses

theorem const_dirac_mem_coerciveYoungMeasureSet :
    (fun _ : ℝ ↦ Measure.dirac (0 : ℝ)) ∈
      coerciveYoungMeasureSet volume (fun y : ℝ ↦ y ^ 2) 0 := by
  refine dirac_mem_coerciveYoungMeasureSet measurable_const ?_ ?_
  · intro K _
    simp
  · intro K _
    simp

theorem not_mem_coerciveYoungMeasureSet_of_large_dirac :
    (fun _ : ℝ ↦ Measure.dirac (2 : ℝ)) ∉
      coerciveYoungMeasureSet (volume : Measure ℝ) (fun y : ℝ ↦ y ^ 2) 1 := by
  intro hmem
  have hK := (hmem.2.2 (Set.Icc (0 : ℝ) 1) isCompact_Icc).2
  simp [integral_dirac, Measure.real] at hK

theorem not_mem_coerciveYoungMeasureSet_of_not_integrableOn :
    (fun x : ℝ ↦ Measure.dirac x⁻¹) ∉
      coerciveYoungMeasureSet (volume : Measure ℝ) (fun y : ℝ ↦ y ^ 2) 0 := by
  intro hmem
  have hK : IntegrableOn (fun x : ℝ ↦ ∫ y : ℝ, y ^ 2 ∂Measure.dirac x⁻¹) (Set.Icc 0 1) volume :=
    (hmem.2.2 (Set.Icc (0 : ℝ) 1) isCompact_Icc).1
  simp only [integral_dirac] at hK
  have hfin : (∫⁻ x in Set.Icc (0 : ℝ) 1, ‖(x⁻¹) ^ 2‖ₑ ∂volume) < ⊤ := hK.2
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫⁻ x in Set.Icc (0 : ℝ) 1, ‖(x⁻¹) ^ 2‖ₑ ∂volume).toReal)
  let M : ℕ := max N 1
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
  have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast le_max_right N 1
  have hsub : Set.Ioc (0 : ℝ) (1 / (M : ℝ)) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨hx.1.le, hx.2.trans (div_le_self zero_le_one hM_ge1)⟩
  have hle_on : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (M : ℝ)),
      ENNReal.ofReal ((M : ℝ) ^ 2) ≤ ‖(x⁻¹) ^ 2‖ₑ := by
    intro x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hx_inv : (M : ℝ) ≤ x⁻¹ := by
      rw [le_inv_comm₀ hM_pos hx.1]
      simpa [one_div] using hx.2
    nlinarith [sq_nonneg ((M : ℝ) - x⁻¹)]
  have hlow : ENNReal.ofReal (M : ℝ) ≤ ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖(x⁻¹) ^ 2‖ₑ ∂volume := by
    calc ENNReal.ofReal (M : ℝ)
        = ENNReal.ofReal ((M : ℝ) ^ 2) * ENNReal.ofReal (1 / (M : ℝ) - 0) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _), sub_zero]
          congr 1
          field_simp
      _ = ∫⁻ _ in Set.Ioc (0 : ℝ) (1 / (M : ℝ)), ENNReal.ofReal ((M : ℝ) ^ 2) ∂volume := by
          rw [setLIntegral_const, Real.volume_Ioc]
      _ ≤ ∫⁻ x in Set.Ioc (0 : ℝ) (1 / (M : ℝ)), ‖(x⁻¹) ^ 2‖ₑ ∂volume :=
          setLIntegral_mono_ae' measurableSet_Ioc (.of_forall hle_on)
      _ ≤ ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖(x⁻¹) ^ 2‖ₑ ∂volume :=
          lintegral_mono_set hsub
  have hle_real : (M : ℝ) ≤ (∫⁻ x in Set.Icc (0 : ℝ) 1, ‖(x⁻¹) ^ 2‖ₑ ∂volume).toReal := by
    simpa [ENNReal.toReal_ofReal hM_pos.le] using ENNReal.toReal_mono hfin.ne hlow
  have hN_le_M : (N : ℝ) ≤ M := by exact_mod_cast le_max_left N 1
  linarith

end Witnesses

end PaperLib.MeasureTheory
