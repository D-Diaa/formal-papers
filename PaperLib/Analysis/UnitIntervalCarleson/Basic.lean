module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Carleson and Vanishing Carleson Measures on `[0, 1)`

This module defines $s$-Carleson and vanishing $s$-Carleson Borel measures on the half-open unit
interval $[0, 1)$, establishes finiteness, limit characterizations at $1^-$, cone and exponent
closure laws, exponent-slackness upgrading to vanishing Carleson measures, and sharp positive and
negative witnesses.

## Main declarations

* `MeasureTheory.IsUnitCarlesonWith`, `MeasureTheory.isUnitCarlesonWith_def`,
  `MeasureTheory.isUnitCarlesonWith_iff`: explicit-constant $s$-Carleson predicate on `[0, 1)`.
* `MeasureTheory.IsUnitCarleson`, `MeasureTheory.isUnitCarleson_def`,
  `MeasureTheory.isUnitCarleson_iff`, `MeasureTheory.IsUnitCarlesonWith.isUnitCarleson`:
  existential $s$-Carleson predicate.
* `MeasureTheory.IsVanishingUnitCarleson`, `MeasureTheory.isVanishingUnitCarleson_def`,
  `MeasureTheory.isVanishingUnitCarleson_iff`: vanishing $s$-Carleson predicate on `[0, 1)`.
* `MeasureTheory.IsUnitCarlesonWith.isFiniteMeasure`,
  `MeasureTheory.IsUnitCarleson.isFiniteMeasure`,
  `MeasureTheory.IsVanishingUnitCarleson.isFiniteMeasure`: automatic total finiteness.
* `MeasureTheory.isVanishingUnitCarleson_iff_tendsto`: equivalence with
  `Tendsto (fun t : ℝ ↦ μ.real (Set.Ico t 1) / (1 - t) ^ s) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)`
  for finite measures supported on `[0, 1)`.
* `MeasureTheory.IsUnitCarlesonWith.mono`, `MeasureTheory.IsUnitCarlesonWith.anti`,
  `MeasureTheory.isUnitCarlesonWith_zero`, `MeasureTheory.IsUnitCarlesonWith.smul`,
  `MeasureTheory.IsUnitCarlesonWith.add`, `MeasureTheory.IsUnitCarleson.anti`,
  `MeasureTheory.isUnitCarleson_zero`, `MeasureTheory.IsUnitCarleson.smul`,
  `MeasureTheory.IsUnitCarleson.add`, `MeasureTheory.IsVanishingUnitCarleson.anti`,
  `MeasureTheory.isVanishingUnitCarleson_zero`, `MeasureTheory.IsVanishingUnitCarleson.smul`,
  `MeasureTheory.IsVanishingUnitCarleson.add`, `MeasureTheory.IsVanishingUnitCarleson.of_lt`:
  monotonicity, exponent anti-monotonicity, cone closure, and strict exponent-slackness upgrade.
* `MeasureTheory.isUnitCarlesonWith_dirac_zero`,
  `MeasureTheory.isVanishingUnitCarleson_dirac_zero`,
  `MeasureTheory.isUnitCarlesonWith_volume_Ico`,
  `MeasureTheory.isVanishingUnitCarleson_volume_Ico`,
  `MeasureTheory.not_isVanishingUnitCarleson_volume_Ico`,
  `MeasureTheory.not_isUnitCarleson_volume_Ico`: concrete positive and negative witnesses.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Core Definitions and Basic API (`def:uic-carleson`) -/

section Defs

/-- A Borel measure `μ` on `ℝ` is an *$s$-Carleson measure on `[0, 1)` with constant `C`*
(`C : ℝ≥0`) if `μ` is supported on `[0, 1)` (`μ (Set.Ico (0 : ℝ) 1)ᶜ = 0`) and satisfies
`μ (Set.Ico t 1) ≤ ENNReal.ofReal ((C : ℝ) * (1 - t) ^ s)` for every `t ∈ Set.Ico (0 : ℝ) 1`. -/
def IsUnitCarlesonWith (s : ℝ) (C : ℝ≥0) (μ : Measure ℝ) : Prop :=
  μ (Set.Ico (0 : ℝ) 1)ᶜ = 0 ∧
    ∀ t ∈ Set.Ico (0 : ℝ) 1, μ (Set.Ico t 1) ≤ ENNReal.ofReal ((C : ℝ) * (1 - t) ^ s)

/-- Definitional unfolding of `MeasureTheory.IsUnitCarlesonWith`. -/
theorem isUnitCarlesonWith_def (s : ℝ) (C : ℝ≥0) (μ : Measure ℝ) :
    IsUnitCarlesonWith s C μ =
      (μ (Set.Ico (0 : ℝ) 1)ᶜ = 0 ∧
        ∀ t ∈ Set.Ico (0 : ℝ) 1, μ (Set.Ico t 1) ≤ ENNReal.ofReal ((C : ℝ) * (1 - t) ^ s)) :=
  rfl

@[simp, grind =]
theorem isUnitCarlesonWith_iff {s : ℝ} {C : ℝ≥0} {μ : Measure ℝ} :
    IsUnitCarlesonWith s C μ ↔
      μ (Set.Ico (0 : ℝ) 1)ᶜ = 0 ∧
        ∀ t ∈ Set.Ico (0 : ℝ) 1, μ (Set.Ico t 1) ≤ ENNReal.ofReal ((C : ℝ) * (1 - t) ^ s) :=
  Iff.rfl

/-- Support condition extracted from `IsUnitCarlesonWith`. -/
theorem IsUnitCarlesonWith.compl_Ico {s : ℝ} {C : ℝ≥0} {μ : Measure ℝ}
    (h : IsUnitCarlesonWith s C μ) : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0 :=
  h.1

/-- Interval tail bound extracted from `IsUnitCarlesonWith`. -/
theorem IsUnitCarlesonWith.measure_Ico_le {s : ℝ} {C : ℝ≥0} {μ : Measure ℝ}
    (h : IsUnitCarlesonWith s C μ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    μ (Set.Ico t 1) ≤ ENNReal.ofReal ((C : ℝ) * (1 - t) ^ s) :=
  h.2 t ht

/-- Any measure satisfying `IsUnitCarlesonWith s C μ` is finite. -/
theorem IsUnitCarlesonWith.isFiniteMeasure {s : ℝ} {C : ℝ≥0} {μ : Measure ℝ}
    (h : IsUnitCarlesonWith s C μ) : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  rw [← measure_add_measure_compl measurableSet_Ico, h.compl_Ico, add_zero]
  exact (h.measure_Ico_le ⟨le_rfl, zero_lt_one⟩).trans_lt ENNReal.ofReal_lt_top

/-- Real-valued interval tail bound extracted from `IsUnitCarlesonWith`. -/
theorem IsUnitCarlesonWith.measureReal_Ico_le {s : ℝ} {C : ℝ≥0} {μ : Measure ℝ}
    (h : IsUnitCarlesonWith s C μ) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    μ.real (Set.Ico t 1) ≤ (C : ℝ) * (1 - t) ^ s := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  rw [Measure.real, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)]
  exact h.measure_Ico_le ht

/-- A Borel measure `μ` on `ℝ` is an *$s$-Carleson measure on `[0, 1)`* if it satisfies
`IsUnitCarlesonWith s C μ` for some `C : ℝ≥0`. -/
def IsUnitCarleson (s : ℝ) (μ : Measure ℝ) : Prop :=
  ∃ C : ℝ≥0, IsUnitCarlesonWith s C μ

/-- Definitional unfolding of `MeasureTheory.IsUnitCarleson`. -/
theorem isUnitCarleson_def (s : ℝ) (μ : Measure ℝ) :
    IsUnitCarleson s μ = ∃ C : ℝ≥0, IsUnitCarlesonWith s C μ :=
  rfl

@[simp, grind =]
theorem isUnitCarleson_iff {s : ℝ} {μ : Measure ℝ} :
    IsUnitCarleson s μ ↔ ∃ C : ℝ≥0, IsUnitCarlesonWith s C μ :=
  Iff.rfl

/-- Forgetting the explicit constant maps `IsUnitCarlesonWith s C μ` to `IsUnitCarleson s μ`. -/
theorem IsUnitCarlesonWith.isUnitCarleson {s : ℝ} {C : ℝ≥0} {μ : Measure ℝ}
    (h : IsUnitCarlesonWith s C μ) : IsUnitCarleson s μ :=
  ⟨C, h⟩

/-- Support condition extracted from `IsUnitCarleson`. -/
theorem IsUnitCarleson.compl_Ico {s : ℝ} {μ : Measure ℝ} (h : IsUnitCarleson s μ) :
    μ (Set.Ico (0 : ℝ) 1)ᶜ = 0 :=
  let ⟨_, hC⟩ := h; hC.compl_Ico

/-- Any `s`-Carleson measure on `[0, 1)` is finite. -/
theorem IsUnitCarleson.isFiniteMeasure {s : ℝ} {μ : Measure ℝ} (h : IsUnitCarleson s μ) :
    IsFiniteMeasure μ :=
  let ⟨_, hC⟩ := h; hC.isFiniteMeasure

/-- A Borel measure `μ` on `ℝ` is a *vanishing $s$-Carleson measure on `[0, 1)`* if it is
$s$-Carleson and satisfies the uniform tail condition: for every `ε > 0`, there exists
`t₀ ∈ Set.Ico (0 : ℝ) 1` such that `μ (Set.Ico t 1) ≤ ENNReal.ofReal (ε * (1 - t) ^ s)` for all
`t ∈ Set.Ico t₀ 1`. -/
def IsVanishingUnitCarleson (s : ℝ) (μ : Measure ℝ) : Prop :=
  IsUnitCarleson s μ ∧
    ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Set.Ico (0 : ℝ) 1,
      ∀ t ∈ Set.Ico t₀ 1, μ (Set.Ico t 1) ≤ ENNReal.ofReal (ε * (1 - t) ^ s)

/-- Definitional unfolding of `MeasureTheory.IsVanishingUnitCarleson`. -/
theorem isVanishingUnitCarleson_def (s : ℝ) (μ : Measure ℝ) :
    IsVanishingUnitCarleson s μ =
      (IsUnitCarleson s μ ∧
        ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Set.Ico (0 : ℝ) 1,
          ∀ t ∈ Set.Ico t₀ 1, μ (Set.Ico t 1) ≤ ENNReal.ofReal (ε * (1 - t) ^ s)) :=
  rfl

@[simp, grind =]
theorem isVanishingUnitCarleson_iff {s : ℝ} {μ : Measure ℝ} :
    IsVanishingUnitCarleson s μ ↔
      IsUnitCarleson s μ ∧
        ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Set.Ico (0 : ℝ) 1,
          ∀ t ∈ Set.Ico t₀ 1, μ (Set.Ico t 1) ≤ ENNReal.ofReal (ε * (1 - t) ^ s) :=
  Iff.rfl

/-- Every vanishing `s`-Carleson measure is `s`-Carleson. -/
theorem IsVanishingUnitCarleson.isUnitCarleson {s : ℝ} {μ : Measure ℝ}
    (h : IsVanishingUnitCarleson s μ) : IsUnitCarleson s μ :=
  h.1

/-- Support condition extracted from `IsVanishingUnitCarleson`. -/
theorem IsVanishingUnitCarleson.compl_Ico {s : ℝ} {μ : Measure ℝ}
    (h : IsVanishingUnitCarleson s μ) : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0 :=
  h.1.compl_Ico

/-- Any vanishing `s`-Carleson measure on `[0, 1)` is finite. -/
theorem IsVanishingUnitCarleson.isFiniteMeasure {s : ℝ} {μ : Measure ℝ}
    (h : IsVanishingUnitCarleson s μ) : IsFiniteMeasure μ :=
  h.1.isFiniteMeasure

end Defs

/-! ### 2. Limit Characterization at `1⁻` -/

section LimitCharacterization

/-- Any vanishing `s`-Carleson measure satisfies `μ.real (Ico t 1) / (1 - t) ^ s → 0` as
`t → 1⁻`. -/
theorem IsVanishingUnitCarleson.tendsto {s : ℝ} {μ : Measure ℝ}
    (h : IsVanishingUnitCarleson s μ) :
    Tendsto (fun t : ℝ ↦ μ.real (Set.Ico t 1) / (1 - t) ^ s) (𝓝[<] 1) (𝓝 0) := by
  have : IsFiniteMeasure μ := h.isFiniteMeasure
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨t₀, ht₀, htail⟩ := h.2 (ε / 2) (half_pos hε)
  refine ⟨1 - t₀, sub_pos.mpr ht₀.2, fun {t} ht_lt ht_dist ↦ ?_⟩
  have ht_ge : t₀ ≤ t := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)] at ht_dist
    linarith
  have h1t : 0 < 1 - t := sub_pos.mpr ht_lt
  have hpow_pos : 0 < (1 - t) ^ s := Real.rpow_pos_of_pos h1t s
  have hle : μ.real (Set.Ico t 1) ≤ (ε / 2) * (1 - t) ^ s := by
    rw [Measure.real, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) (by positivity)]
    exact htail t ⟨ht_ge, ht_lt⟩
  have hdiv : μ.real (Set.Ico t 1) / (1 - t) ^ s ≤ ε / 2 := (div_le_iff₀ hpow_pos).mpr hle
  have hnonneg : 0 ≤ μ.real (Set.Ico t 1) / (1 - t) ^ s :=
    div_nonneg ENNReal.toReal_nonneg hpow_pos.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

private lemma isUnitCarleson_of_tendsto_Iio {s : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0)
    (htend : Tendsto (fun t : ℝ ↦ μ.real (Set.Ico t 1) / (1 - t) ^ s) (𝓝[<] 1) (𝓝 0)) :
    IsUnitCarleson s μ := by
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ_pos, hδ⟩ := htend 1 one_pos
  set t₀ : ℝ := max 0 (1 - δ / 2)
  have ht₀_ge0 : 0 ≤ t₀ := le_max_left _ _
  have ht₀_lt1 : t₀ < 1 := max_lt zero_lt_one (by linarith)
  have ht₀_sub : 0 < 1 - t₀ := sub_pos.mpr ht₀_lt1
  set m : ℝ := min ((1 - t₀) ^ s) 1
  have hm_pos : 0 < m := lt_min (Real.rpow_pos_of_pos ht₀_sub s) one_pos
  set C₀ : ℝ := max 1 (μ.real (Set.Ico (0 : ℝ) 1) / m)
  have hC₀_nonneg : 0 ≤ C₀ := le_trans zero_le_one (le_max_left _ _)
  refine ⟨⟨C₀, hC₀_nonneg⟩, hsupp, fun t ht ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hpow_pos : 0 < (1 - t) ^ s := Real.rpow_pos_of_pos h1t s
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Ico t 1))]
  refine ENNReal.ofReal_le_ofReal ?_
  change μ.real (Set.Ico t 1) ≤ C₀ * (1 - t) ^ s
  by_cases htl : t₀ ≤ t
  · have hdist : dist t 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      have : 1 - δ / 2 ≤ t₀ := le_max_right _ _
      linarith
    have hlt1 := hδ ht.2 hdist
    have h1 : μ.real (Set.Ico t 1) ≤ 1 * (1 - t) ^ s := by
      rw [Real.dist_eq, sub_zero] at hlt1
      exact ((div_le_iff₀ hpow_pos).mp (abs_lt.mp hlt1).2.le).trans_eq (by ring)
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow_pos.le)
  · have hm_le : m ≤ (1 - t) ^ s := by
      rcases le_total 0 s with hs | hs
      · exact (min_le_left _ _).trans
          (Real.rpow_le_rpow ht₀_sub.le (by linarith) hs)
      · exact (min_le_right _ _).trans
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1t (by linarith [ht.1]) hs)
    have hmeas_le : μ.real (Set.Ico t 1) ≤ μ.real (Set.Ico (0 : ℝ) 1) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Set.Ico_subset_Ico_left ht.1))
    have hmul : μ.real (Set.Ico (0 : ℝ) 1) / m * m ≤ C₀ * (1 - t) ^ s :=
      mul_le_mul (le_max_right _ _) hm_le hm_pos.le hC₀_nonneg
    rw [div_mul_cancel₀ _ hm_pos.ne'] at hmul
    exact hmeas_le.trans hmul

/-- Characterization of `IsVanishingUnitCarleson s μ` as `IsUnitCarleson s μ` together with
convergence of `μ.real (Set.Ico t 1) / (1 - t) ^ s` to `0` as `t → 1⁻`. -/
theorem isVanishingUnitCarleson_iff_isUnitCarleson_and_tendsto {s : ℝ} {μ : Measure ℝ} :
    IsVanishingUnitCarleson s μ ↔
      IsUnitCarleson s μ ∧
        Tendsto (fun t : ℝ ↦ μ.real (Set.Ico t 1) / (1 - t) ^ s) (𝓝[<] 1) (𝓝 0) := by
  refine ⟨fun h ↦ ⟨h.isUnitCarleson, h.tendsto⟩, fun ⟨huc, htend⟩ ↦ ⟨huc, fun ε hε ↦ ?_⟩⟩
  have : IsFiniteMeasure μ := huc.isFiniteMeasure
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ_pos, hδ⟩ := htend ε hε
  refine ⟨max 0 (1 - δ / 2), ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩, fun t ht ↦ ?_⟩
  have ht_ge : 1 - δ / 2 ≤ t := (le_max_right 0 (1 - δ / 2)).trans ht.1
  have hdist : dist t 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
    linarith
  have hlt := hδ ht.2 hdist
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hpow_pos : 0 < (1 - t) ^ s := Real.rpow_pos_of_pos h1t s
  rw [Real.dist_eq, sub_zero] at hlt
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Ico t 1))]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hpow_pos).mp (abs_lt.mp hlt).2.le)

/-- For a finite Borel measure supported on `[0, 1)`, vanishing $s$-Carleson is equivalent to
`μ.real (Set.Ico t 1) / (1 - t) ^ s → 0` as `t → 1⁻`. -/
theorem isVanishingUnitCarleson_iff_tendsto {s : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hsupp : μ (Set.Ico (0 : ℝ) 1)ᶜ = 0) :
    IsVanishingUnitCarleson s μ ↔
      Tendsto (fun t : ℝ ↦ μ.real (Set.Ico t 1) / (1 - t) ^ s) (𝓝[<] 1) (𝓝 0) :=
  ⟨fun h ↦ h.tendsto, fun htend ↦
    isVanishingUnitCarleson_iff_isUnitCarleson_and_tendsto.mpr
      ⟨isUnitCarleson_of_tendsto_Iio hsupp htend, htend⟩⟩

end LimitCharacterization

/-! ### 3. Cone Closure, Exponent Monotonicity, and Strict Upgrade (`prop:uic-closure`) -/

section Closure

/-- Monotonicity of `IsUnitCarlesonWith` in the constant (`C₁ ≤ C₂`). -/
theorem IsUnitCarlesonWith.mono {s : ℝ} {C₁ C₂ : ℝ≥0} {μ : Measure ℝ}
    (h : IsUnitCarlesonWith s C₁ μ) (hC : C₁ ≤ C₂) : IsUnitCarlesonWith s C₂ μ := by
  refine ⟨h.compl_Ico, fun t ht ↦ (h.measure_Ico_le ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hC)
    (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) s)

/-- Antitonicity of `IsUnitCarlesonWith` in the exponent (`s₁ ≤ s₂`). -/
theorem IsUnitCarlesonWith.anti {s₁ s₂ : ℝ} {C : ℝ≥0} {μ : Measure ℝ}
    (h : IsUnitCarlesonWith s₂ C μ) (hs : s₁ ≤ s₂) : IsUnitCarlesonWith s₁ C μ := by
  refine ⟨h.compl_Ico, fun t ht ↦ (h.measure_Ico_le ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  refine mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
  exact Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht.2) (by linarith [ht.1]) hs

/-- The zero measure is `s`-Carleson with any constant `C : ℝ≥0`. -/
theorem isUnitCarlesonWith_zero (s : ℝ) (C : ℝ≥0) :
    IsUnitCarlesonWith s C (0 : Measure ℝ) :=
  ⟨by simp, fun _ _ ↦ by simp⟩

/-- Scaling `μ` by `a : ℝ≥0` scales the `s`-Carleson constant by `a`. -/
theorem IsUnitCarlesonWith.smul {s : ℝ} {C : ℝ≥0} {μ : Measure ℝ}
    (h : IsUnitCarlesonWith s C μ) (a : ℝ≥0) : IsUnitCarlesonWith s (a * C) (a • μ) := by
  refine ⟨by simp [h.compl_Ico], fun t ht ↦ ?_⟩
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
  have h1t : 0 ≤ (C : ℝ) * (1 - t) ^ s :=
    mul_nonneg C.coe_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) s)
  calc (a : ℝ≥0∞) * μ (Set.Ico t 1)
    _ ≤ (a : ℝ≥0∞) * ENNReal.ofReal ((C : ℝ) * (1 - t) ^ s) :=
      mul_le_mul_right (h.measure_Ico_le ht) _
    _ = ENNReal.ofReal (a : ℝ) * ENNReal.ofReal ((C : ℝ) * (1 - t) ^ s) := by
      simp
    _ = ENNReal.ofReal (((a * C : ℝ≥0) : ℝ) * (1 - t) ^ s) := by
      rw [← ENNReal.ofReal_mul a.coe_nonneg, NNReal.coe_mul, mul_assoc]

/-- The sum of two `s`-Carleson measures with constants `C₁` and `C₂` is `s`-Carleson with
constant `C₁ + C₂`. -/
theorem IsUnitCarlesonWith.add {s : ℝ} {C₁ C₂ : ℝ≥0} {μ₁ μ₂ : Measure ℝ}
    (h₁ : IsUnitCarlesonWith s C₁ μ₁) (h₂ : IsUnitCarlesonWith s C₂ μ₂) :
    IsUnitCarlesonWith s (C₁ + C₂) (μ₁ + μ₂) := by
  refine ⟨by simp [h₁.compl_Ico, h₂.compl_Ico], fun t ht ↦ ?_⟩
  have hpow : 0 ≤ (1 - t) ^ s := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) s
  have h1 : 0 ≤ (C₁ : ℝ) * (1 - t) ^ s := mul_nonneg C₁.coe_nonneg hpow
  have h2 : 0 ≤ (C₂ : ℝ) * (1 - t) ^ s := mul_nonneg C₂.coe_nonneg hpow
  calc (μ₁ + μ₂) (Set.Ico t 1)
    _ = μ₁ (Set.Ico t 1) + μ₂ (Set.Ico t 1) := by simp
    _ ≤ ENNReal.ofReal ((C₁ : ℝ) * (1 - t) ^ s) + ENNReal.ofReal ((C₂ : ℝ) * (1 - t) ^ s) :=
      add_le_add (h₁.measure_Ico_le ht) (h₂.measure_Ico_le ht)
    _ = ENNReal.ofReal (((C₁ + C₂ : ℝ≥0) : ℝ) * (1 - t) ^ s) := by
      rw [← ENNReal.ofReal_add h1 h2, NNReal.coe_add, add_mul]

/-- Restriction to any subset preserves `IsUnitCarlesonWith`. -/
theorem IsUnitCarlesonWith.restrict {s : ℝ} {C : ℝ≥0} {μ : Measure ℝ}
    (h : IsUnitCarlesonWith s C μ) (S : Set ℝ) :
    IsUnitCarlesonWith s C (μ.restrict S) := by
  refine ⟨?_, fun t ht ↦ (Measure.restrict_apply_le _ _).trans (h.measure_Ico_le ht)⟩
  rw [Measure.restrict_apply measurableSet_Ico.compl]
  exact measure_mono_null Set.inter_subset_left h.compl_Ico

/-- Antitonicity of `IsUnitCarleson` in the exponent (`s₁ ≤ s₂`). -/
theorem IsUnitCarleson.anti {s₁ s₂ : ℝ} {μ : Measure ℝ}
    (h : IsUnitCarleson s₂ μ) (hs : s₁ ≤ s₂) : IsUnitCarleson s₁ μ :=
  let ⟨C, hC⟩ := h; ⟨C, hC.anti hs⟩

/-- The zero measure is `s`-Carleson for every `s : ℝ`. -/
theorem isUnitCarleson_zero (s : ℝ) : IsUnitCarleson s (0 : Measure ℝ) :=
  ⟨0, isUnitCarlesonWith_zero s 0⟩

/-- Positive scalar multiples preserve `IsUnitCarleson`. -/
theorem IsUnitCarleson.smul {s : ℝ} {μ : Measure ℝ} (h : IsUnitCarleson s μ) (a : ℝ≥0) :
    IsUnitCarleson s (a • μ) :=
  let ⟨C, hC⟩ := h; ⟨a * C, hC.smul a⟩

/-- Sums preserve `IsUnitCarleson`. -/
theorem IsUnitCarleson.add {s : ℝ} {μ₁ μ₂ : Measure ℝ}
    (h₁ : IsUnitCarleson s μ₁) (h₂ : IsUnitCarleson s μ₂) : IsUnitCarleson s (μ₁ + μ₂) :=
  let ⟨C₁, hC₁⟩ := h₁; let ⟨C₂, hC₂⟩ := h₂; ⟨C₁ + C₂, hC₁.add hC₂⟩

/-- Restriction to any subset preserves `IsUnitCarleson`. -/
theorem IsUnitCarleson.restrict {s : ℝ} {μ : Measure ℝ} (h : IsUnitCarleson s μ) (S : Set ℝ) :
    IsUnitCarleson s (μ.restrict S) :=
  let ⟨C, hC⟩ := h; ⟨C, hC.restrict S⟩

/-- Antitonicity of `IsVanishingUnitCarleson` in the exponent (`s₁ ≤ s₂`). -/
theorem IsVanishingUnitCarleson.anti {s₁ s₂ : ℝ} {μ : Measure ℝ}
    (h : IsVanishingUnitCarleson s₂ μ) (hs : s₁ ≤ s₂) : IsVanishingUnitCarleson s₁ μ := by
  refine ⟨h.isUnitCarleson.anti hs, fun ε hε ↦ ?_⟩
  obtain ⟨t₀, ht₀, htail⟩ := h.2 ε hε
  refine ⟨t₀, ht₀, fun t ht ↦ (htail t ht).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht.2) (by linarith [ht₀.1, ht.1]) hs) hε.le

/-- The zero measure is vanishing `s`-Carleson for every `s : ℝ`. -/
theorem isVanishingUnitCarleson_zero (s : ℝ) : IsVanishingUnitCarleson s (0 : Measure ℝ) :=
  ⟨isUnitCarleson_zero s, fun _ _ ↦ ⟨0, ⟨le_rfl, zero_lt_one⟩, fun _ _ ↦ by simp⟩⟩

/-- Nonnegative scalar multiples preserve `IsVanishingUnitCarleson`. -/
theorem IsVanishingUnitCarleson.smul {s : ℝ} {μ : Measure ℝ}
    (h : IsVanishingUnitCarleson s μ) (a : ℝ≥0) : IsVanishingUnitCarleson s (a • μ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using isVanishingUnitCarleson_zero s
  · refine ⟨h.isUnitCarleson.smul a, fun ε hε ↦ ?_⟩
    have ha_pos : (0 : ℝ) < a := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
    obtain ⟨t₀, ht₀, htail⟩ := h.2 (ε / a) (div_pos hε ha_pos)
    refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
    have hpow : 0 ≤ (1 - t) ^ s := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) s
    calc (a : ℝ≥0∞) * μ (Set.Ico t 1)
      _ ≤ ENNReal.ofReal (a : ℝ) * ENNReal.ofReal ((ε / a) * (1 - t) ^ s) := by
        simpa using mul_le_mul_right (htail t ht) (a : ℝ≥0∞)
      _ = ENNReal.ofReal (ε * (1 - t) ^ s) := by
        rw [← ENNReal.ofReal_mul ha_pos.le]
        congr 1
        field_simp [ha_pos.ne']

/-- Sums preserve `IsVanishingUnitCarleson`. -/
theorem IsVanishingUnitCarleson.add {s : ℝ} {μ₁ μ₂ : Measure ℝ}
    (h₁ : IsVanishingUnitCarleson s μ₁) (h₂ : IsVanishingUnitCarleson s μ₂) :
    IsVanishingUnitCarleson s (μ₁ + μ₂) := by
  refine ⟨h₁.isUnitCarleson.add h₂.isUnitCarleson, fun ε hε ↦ ?_⟩
  obtain ⟨t₁, ht₁, htail₁⟩ := h₁.2 (ε / 2) (half_pos hε)
  obtain ⟨t₂, ht₂, htail₂⟩ := h₂.2 (ε / 2) (half_pos hε)
  refine ⟨max t₁ t₂, ⟨le_max_of_le_left ht₁.1, max_lt ht₁.2 ht₂.2⟩, fun t ht ↦ ?_⟩
  have ht'₁ : t ∈ Set.Ico t₁ 1 := ⟨(le_max_left t₁ t₂).trans ht.1, ht.2⟩
  have ht'₂ : t ∈ Set.Ico t₂ 1 := ⟨(le_max_right t₁ t₂).trans ht.1, ht.2⟩
  have hpow : 0 ≤ (1 - t) ^ s := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) s
  calc (μ₁ + μ₂) (Set.Ico t 1)
    _ = μ₁ (Set.Ico t 1) + μ₂ (Set.Ico t 1) := by simp
    _ ≤ ENNReal.ofReal ((ε / 2) * (1 - t) ^ s) + ENNReal.ofReal ((ε / 2) * (1 - t) ^ s) :=
      add_le_add (htail₁ t ht'₁) (htail₂ t ht'₂)
    _ = ENNReal.ofReal (ε * (1 - t) ^ s) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- Every `s₂`-Carleson measure on `[0, 1)` is automatically vanishing `s₁`-Carleson for every
strictly smaller exponent `s₁ < s₂`. -/
theorem IsVanishingUnitCarleson.of_lt {s₁ s₂ : ℝ} {μ : Measure ℝ}
    (hs : s₁ < s₂) (h : IsUnitCarleson s₂ μ) : IsVanishingUnitCarleson s₁ μ := by
  refine ⟨h.anti hs.le, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := h
  set M : ℝ := (C : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hdiff : 0 < s₂ - s₁ := sub_pos.mpr hs
  set δ : ℝ := min (1 / 2) ((ε / M) ^ (1 / (s₂ - s₁)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hε hM_pos) _)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_pow : δ ≤ (ε / M) ^ (1 / (s₂ - s₁)) := min_le_right _ _
  refine ⟨1 - δ, ⟨by linarith, by linarith⟩, fun t ht ↦ ?_⟩
  have ht0 : t ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have h1t_le : 1 - t ≤ δ := by linarith [ht.1]
  have hpow_diff : (1 - t) ^ (s₂ - s₁) ≤ ε / M := by
    calc (1 - t) ^ (s₂ - s₁)
      _ ≤ δ ^ (s₂ - s₁) := Real.rpow_le_rpow h1t.le h1t_le hdiff.le
      _ ≤ ((ε / M) ^ (1 / (s₂ - s₁))) ^ (s₂ - s₁) :=
        Real.rpow_le_rpow hδ_pos.le hδ_le_pow hdiff.le
      _ = ε / M := by
        rw [← Real.rpow_mul (div_pos hε hM_pos).le, one_div, inv_mul_cancel₀ hdiff.ne',
          Real.rpow_one]
  refine (hC.measure_Ico_le ht0).trans (ENNReal.ofReal_le_ofReal ?_)
  calc (C : ℝ) * (1 - t) ^ s₂
    _ = (C : ℝ) * (1 - t) ^ (s₂ - s₁) * (1 - t) ^ s₁ := by
      rw [mul_assoc, ← Real.rpow_add h1t, sub_add_cancel]
    _ ≤ M * (ε / M) * (1 - t) ^ s₁ := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h1t.le s₁)
      exact mul_le_mul (by linarith) hpow_diff (Real.rpow_nonneg h1t.le _) hM_pos.le
    _ = ε * (1 - t) ^ s₁ := by field_simp [hM_pos.ne']

end Closure

/-! ### 4. Positive and Negative Witnesses (`prop:uic-witnesses`) -/

section Witnesses

/-- Any Dirac mass at `x ∈ [0, 1)` is `s`-Carleson for every `s ≥ 0`. -/
theorem isUnitCarlesonWith_dirac {s : ℝ} (hs : 0 ≤ s) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    IsUnitCarlesonWith s (Real.toNNReal ((1 - x) ^ (-s))) (Measure.dirac x) := by
  refine ⟨by simp [Measure.dirac_apply' _ measurableSet_Ico.compl, hx], fun t ht ↦ ?_⟩
  classical
  rw [Measure.dirac_apply' _ measurableSet_Ico, Set.indicator_apply]
  split_ifs with hmem
  · have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hxt : 1 - x ≤ 1 - t := by linarith [hmem.1]
    have hle : (1 : ℝ) ≤ (1 - x) ^ (-s) * (1 - t) ^ s := by
      calc (1 : ℝ) = (1 - x) ^ (-s) * (1 - x) ^ s := by
            rw [← Real.rpow_add h1x, neg_add_cancel, Real.rpow_zero]
        _ ≤ (1 - x) ^ (-s) * (1 - t) ^ s :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h1x.le hxt hs)
            (Real.rpow_nonneg h1x.le _)
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg h1x.le _)]
    simpa using ENNReal.ofReal_le_ofReal hle
  · simp

/-- Any Dirac mass at `x ∈ [0, 1)` is `s`-Carleson for every `s : ℝ`. -/
theorem isUnitCarleson_dirac (s : ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    IsUnitCarleson s (Measure.dirac x) := by
  rcases le_total 0 s with hs | hs
  · exact (isUnitCarlesonWith_dirac hs hx).isUnitCarleson
  · refine ⟨1, by simp [Measure.dirac_apply' _ measurableSet_Ico.compl, hx], fun t ht ↦ ?_⟩
    classical
    rw [Measure.dirac_apply' _ measurableSet_Ico, Set.indicator_apply]
    split_ifs
    · have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hle : (1 : ℝ) ≤ (1 - t) ^ s :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos h1t (by linarith [ht.1]) hs
      simpa using ENNReal.ofReal_le_ofReal hle
    · simp

/-- Any Dirac mass at `x ∈ [0, 1)` is vanishing `s`-Carleson for every `s : ℝ`. -/
theorem isVanishingUnitCarleson_dirac (s : ℝ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    IsVanishingUnitCarleson s (Measure.dirac x) := by
  refine ⟨isUnitCarleson_dirac s hx, fun ε _ ↦ ?_⟩
  refine ⟨(x + 1) / 2, ⟨by linarith [hx.1, hx.2], by linarith [hx.2]⟩, fun t ht ↦ ?_⟩
  have hnot : x ∉ Set.Ico t 1 := fun hmem ↦ by linarith [hmem.1, ht.1, hx.2]
  simp [Measure.dirac_apply' _ measurableSet_Ico, hnot]

/-- The Dirac mass `Measure.dirac 0` is `s`-Carleson with constant `1` for every `s : ℝ`. -/
theorem isUnitCarlesonWith_dirac_zero (s : ℝ) :
    IsUnitCarlesonWith s 1 (Measure.dirac (0 : ℝ)) := by
  refine ⟨by simp [Measure.dirac_apply' _ measurableSet_Ico.compl], fun t ht ↦ ?_⟩
  classical
  rw [Measure.dirac_apply' _ measurableSet_Ico, Set.indicator_apply]
  split_ifs with hmem
  · have ht0 : t = 0 := le_antisymm hmem.1 ht.1
    simp [ht0]
  · simp

/-- The Dirac mass `Measure.dirac 0` is vanishing `s`-Carleson for every `s : ℝ`. -/
theorem isVanishingUnitCarleson_dirac_zero (s : ℝ) :
    IsVanishingUnitCarleson s (Measure.dirac (0 : ℝ)) :=
  isVanishingUnitCarleson_dirac s ⟨le_rfl, zero_lt_one⟩

/-- Restricted Lebesgue measure on `[0, 1)` is `1`-Carleson with constant `1`. -/
theorem isUnitCarlesonWith_volume_Ico :
    IsUnitCarlesonWith 1 1 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  refine ⟨by simp [Measure.restrict_apply], fun t ht ↦ ?_⟩
  rw [Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr (Set.Ico_subset_Ico_left ht.1), Real.volume_Ico]
  simp

/-- Restricted Lebesgue measure on `[0, 1)` is `1`-Carleson. -/
theorem isUnitCarleson_volume_Ico :
    IsUnitCarleson 1 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  isUnitCarlesonWith_volume_Ico.isUnitCarleson

/-- Restricted Lebesgue measure on `[0, 1)` is vanishing `s`-Carleson for every `s < 1`. -/
theorem isVanishingUnitCarleson_volume_Ico {s : ℝ} (hs : s < 1) :
    IsVanishingUnitCarleson s (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  IsVanishingUnitCarleson.of_lt hs isUnitCarleson_volume_Ico

/-- Restricted Lebesgue measure on `[0, 1)` is **not** vanishing `1`-Carleson. -/
theorem not_isVanishingUnitCarleson_volume_Ico :
    ¬ IsVanishingUnitCarleson 1 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  intro h
  obtain ⟨t₀, ht₀, htail⟩ := h.2 (1 / 2) (by norm_num)
  have hle := htail t₀ ⟨le_rfl, ht₀.2⟩
  rw [Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr (Set.Ico_subset_Ico_left ht₀.1), Real.volume_Ico,
    Real.rpow_one] at hle
  have h1t : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  linarith

/-- Restricted Lebesgue measure on `[0, 1)` is **not** `s`-Carleson for any `1 < s`. -/
theorem not_isUnitCarleson_volume_Ico {s : ℝ} (hs : 1 < s) :
    ¬ IsUnitCarleson s (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  rintro ⟨C, hC⟩
  have hdiff : 0 < s - 1 := sub_pos.mpr hs
  set M : ℝ := (C : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  set δ : ℝ := min (1 / 2) ((1 / (2 * M)) ^ (1 / (s - 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_pow : δ ≤ (1 / (2 * M)) ^ (1 / (s - 1)) := min_le_right _ _
  set t : ℝ := 1 - δ
  have ht : t ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hle := hC.measure_Ico_le ht
  rw [Measure.restrict_apply measurableSet_Ico,
    Set.inter_eq_left.mpr (Set.Ico_subset_Ico_left ht.1), Real.volume_Ico] at hle
  have hreal : 1 - t ≤ (C : ℝ) * (1 - t) ^ s :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) s))).mp hle
  have h1t_eq : 1 - t = δ := by ring
  have hpow_le : δ ^ (s - 1) ≤ 1 / (2 * M) := by
    calc δ ^ (s - 1)
      _ ≤ ((1 / (2 * M)) ^ (1 / (s - 1))) ^ (s - 1) :=
        Real.rpow_le_rpow hδ_pos.le hδ_le_pow hdiff.le
      _ = 1 / (2 * M) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne', Real.rpow_one]
  rw [h1t_eq] at hreal
  have hsplit : δ ^ s = δ ^ (s - 1) * δ := by
    rw [← Real.rpow_add_one hδ_pos.ne', sub_add_cancel]
  rw [hsplit] at hreal
  have hup : (C : ℝ) * (δ ^ (s - 1) * δ) ≤ (1 / 2) * δ := by
    calc (C : ℝ) * (δ ^ (s - 1) * δ)
      _ = ((C : ℝ) * δ ^ (s - 1)) * δ := by ring
      _ ≤ (M * (1 / (2 * M))) * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ_pos.le
        exact mul_le_mul (by linarith) hpow_le (Real.rpow_nonneg hδ_pos.le _) hM_pos.le
      _ = (1 / 2) * δ := by field_simp [hM_pos.ne']
  linarith

end Witnesses

end MeasureTheory
