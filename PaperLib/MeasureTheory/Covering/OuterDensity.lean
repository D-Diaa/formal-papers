module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Outer Regularity and the Beresnevich–Dickinson–Velani Lebesgue Density Criterion

Outer-regularity-based full-measure criterion (Beresnevich–Dickinson–Velani 2006, Lemma 6):
if `μ` is a finite Borel measure on a pseudometric space `X` and a measurable (or
`μ`-null-measurable) set `A` captures at least `f (μ.real U)` of the real measure of every open
set `U ⊆ X`, where `f : ℝ → ℝ` is monotone on `[0, ∞)` and strictly positive on `(0, ∞)`, then
`μ A = μ Set.univ` (and `μ.real A = μ.real Set.univ`).

## Main declarations

- `MeasureTheory.measure_eq_univ_of_forall_isOpen_measureReal_le`,
  `MeasureTheory.measure_eq_univ_of_forall_isOpen_measureReal_le₀`,
  `MeasureTheory.measureReal_eq_univ_of_forall_isOpen_measureReal_le`,
  `MeasureTheory.measureReal_eq_univ_of_forall_isOpen_measureReal_le₀`
- `MeasureTheory.measure_eq_univ_of_forall_isOpen_strictMonoOn`,
  `MeasureTheory.measure_eq_univ_of_forall_isOpen_strictMonoOn₀`,
  `MeasureTheory.measureReal_eq_univ_of_forall_isOpen_strictMonoOn`,
  `MeasureTheory.measureReal_eq_univ_of_forall_isOpen_strictMonoOn₀`
- `MeasureTheory.measure_eq_univ_of_forall_isOpen_le`,
  `MeasureTheory.measure_eq_univ_of_forall_isOpen_le₀`
- `MeasureTheory.measure_Icc_sdiff_singleton_eq_univ`,
  `MeasureTheory.not_measure_eq_univ_of_monotoneOn_const_zero`,
  `MeasureTheory.not_measure_eq_univ_of_infinite_measure`
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Sharp Outer-Regularity Full-Measure Criterion -/

section OuterDensity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Sharp outer-regularity density criterion**: if `μ` is a finite Borel measure on a
pseudometric space `X`, `A ⊆ X` is measurable, and `f : ℝ → ℝ` is monotone on `[0, ∞)` with
`0 < f x` for `0 < x` and satisfies `f (μ.real U) ≤ μ.real (A ∩ U)` for every open set `U`, then
`μ A = μ Set.univ`. -/
theorem measure_eq_univ_of_forall_isOpen_measureReal_le (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) {f : ℝ → ℝ} (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hU : ∀ U : Set X, IsOpen U → f (μ.real U) ≤ μ.real (A ∩ U)) :
    μ A = μ Set.univ := by
  by_contra hne
  have hcompl_ne : μ Aᶜ ≠ 0 := by
    intro hzero
    have hsum := measure_add_measure_compl (μ := μ) hA
    rw [hzero, add_zero] at hsum
    exact hne hsum
  have hcompl_real_pos : 0 < μ.real Aᶜ :=
    ENNReal.toReal_pos hcompl_ne (measure_ne_top μ Aᶜ)
  have hf_compl_pos : 0 < f (μ.real Aᶜ) := hf_pos (μ.real Aᶜ) hcompl_real_pos
  have hε_ne : ENNReal.ofReal (f (μ.real Aᶜ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hf_compl_pos).ne'
  obtain ⟨U, hAU, hU_open, -, hU_diff⟩ :=
    hA.compl.exists_isOpen_sdiff_lt (measure_ne_top μ Aᶜ) hε_ne
  have hdiff_eq : U \ Aᶜ = A ∩ U := by
    ext x
    simp [and_comm]
  rw [hdiff_eq] at hU_diff
  have hreal_lt : μ.real (A ∩ U) < f (μ.real Aᶜ) := by
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_of_lt_ofReal hU_diff)
  have hmono_le : f (μ.real Aᶜ) ≤ f (μ.real U) :=
    hf_mono (Set.mem_Ici.mpr measureReal_nonneg) (Set.mem_Ici.mpr measureReal_nonneg)
      (measureReal_mono hAU (measure_ne_top μ U))
  linarith [hU U hU_open]

/-- **Sharp outer-regularity density criterion (`NullMeasurableSet` form)**: if `μ` is a finite
Borel measure on a pseudometric space `X`, `A ⊆ X` is `μ`-null-measurable, and `f : ℝ → ℝ` is
monotone on `[0, ∞)` with `0 < f x` for `0 < x` and satisfies `f (μ.real U) ≤ μ.real (A ∩ U)` for
every open set `U`, then `μ A = μ Set.univ`. -/
theorem measure_eq_univ_of_forall_isOpen_measureReal_le₀ (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : NullMeasurableSet A μ) {f : ℝ → ℝ} (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hU : ∀ U : Set X, IsOpen U → f (μ.real U) ≤ μ.real (A ∩ U)) :
    μ A = μ Set.univ := by
  obtain ⟨B, hBA, hB_meas, hBA_ae⟩ := hA.exists_measurable_subset_ae_eq
  have hB_eq : μ B = μ Set.univ := by
    refine measure_eq_univ_of_forall_isOpen_measureReal_le μ hB_meas hf_pos hf_mono fun U hUo ↦ ?_
    have h_ae : B ∩ U =ᵐ[μ] A ∩ U := hBA_ae.inter EventuallyEqSet.rfl
    have h_meas_eq : μ.real (B ∩ U) = μ.real (A ∩ U) := by
      simp only [measureReal_def, measure_congr h_ae]
    rw [h_meas_eq]
    exact hU U hUo
  exact le_antisymm (measure_mono (subset_univ A)) (hB_eq.symm.trans_le (measure_mono hBA))

/-- Real-valued measure specialization of `measure_eq_univ_of_forall_isOpen_measureReal_le`. -/
theorem measureReal_eq_univ_of_forall_isOpen_measureReal_le (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) {f : ℝ → ℝ} (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hU : ∀ U : Set X, IsOpen U → f (μ.real U) ≤ μ.real (A ∩ U)) :
    μ.real A = μ.real Set.univ := by
  rw [measureReal_def, measure_eq_univ_of_forall_isOpen_measureReal_le μ hA hf_pos hf_mono hU,
    measureReal_def]

/-- Real-valued measure specialization of `measure_eq_univ_of_forall_isOpen_measureReal_le₀`. -/
theorem measureReal_eq_univ_of_forall_isOpen_measureReal_le₀ (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : NullMeasurableSet A μ) {f : ℝ → ℝ} (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hU : ∀ U : Set X, IsOpen U → f (μ.real U) ≤ μ.real (A ∩ U)) :
    μ.real A = μ.real Set.univ := by
  rw [measureReal_def, measure_eq_univ_of_forall_isOpen_measureReal_le₀ μ hA hf_pos hf_mono hU,
    measureReal_def]

/-! ### Beresnevich–Dickinson–Velani (BDV) Lebesgue Density Criterion -/

/-- **Beresnevich–Dickinson–Velani Lebesgue density criterion**: if `μ` is a finite Borel measure
on a pseudometric space `X`, `A ⊆ X` is measurable, and `f : ℝ → ℝ` is strictly increasing and
nonnegative on `[0, ∞)` with `f (μ.real U) ≤ μ.real (A ∩ U)` for every open set `U`, then
`μ A = μ Set.univ`. (Notice that `measure_eq_univ_of_forall_isOpen_measureReal_le` further relaxes
`StrictMonoOn` to `MonotoneOn` plus strict positivity on `(0, ∞)`.) -/
theorem measure_eq_univ_of_forall_isOpen_strictMonoOn (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) {f : ℝ → ℝ} (hf_strict : StrictMonoOn f (Set.Ici 0))
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hU : ∀ U : Set X, IsOpen U → f (μ.real U) ≤ μ.real (A ∩ U)) :
    μ A = μ Set.univ :=
  measure_eq_univ_of_forall_isOpen_measureReal_le μ hA
    (fun _ hx ↦ lt_of_le_of_lt (hf_nonneg 0 le_rfl)
      (hf_strict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx))
    hf_strict.monotoneOn hU

/-- **BDV Lebesgue density criterion (`NullMeasurableSet` form)**: extension of
`measure_eq_univ_of_forall_isOpen_strictMonoOn` to `μ`-null-measurable sets `A`. -/
theorem measure_eq_univ_of_forall_isOpen_strictMonoOn₀ (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : NullMeasurableSet A μ) {f : ℝ → ℝ} (hf_strict : StrictMonoOn f (Set.Ici 0))
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hU : ∀ U : Set X, IsOpen U → f (μ.real U) ≤ μ.real (A ∩ U)) :
    μ A = μ Set.univ :=
  measure_eq_univ_of_forall_isOpen_measureReal_le₀ μ hA
    (fun _ hx ↦ lt_of_le_of_lt (hf_nonneg 0 le_rfl)
      (hf_strict (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx))
    hf_strict.monotoneOn hU

/-- Real-valued measure specialization of `measure_eq_univ_of_forall_isOpen_strictMonoOn`. -/
theorem measureReal_eq_univ_of_forall_isOpen_strictMonoOn (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : MeasurableSet A) {f : ℝ → ℝ} (hf_strict : StrictMonoOn f (Set.Ici 0))
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hU : ∀ U : Set X, IsOpen U → f (μ.real U) ≤ μ.real (A ∩ U)) :
    μ.real A = μ.real Set.univ := by
  rw [measureReal_def,
    measure_eq_univ_of_forall_isOpen_strictMonoOn μ hA hf_strict hf_nonneg hU,
    measureReal_def]

/-- Real-valued measure specialization of `measure_eq_univ_of_forall_isOpen_strictMonoOn₀`. -/
theorem measureReal_eq_univ_of_forall_isOpen_strictMonoOn₀ (μ : Measure X) [IsFiniteMeasure μ]
    {A : Set X} (hA : NullMeasurableSet A μ) {f : ℝ → ℝ} (hf_strict : StrictMonoOn f (Set.Ici 0))
    (hf_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x)
    (hU : ∀ U : Set X, IsOpen U → f (μ.real U) ≤ μ.real (A ∩ U)) :
    μ.real A = μ.real Set.univ := by
  rw [measureReal_def,
    measure_eq_univ_of_forall_isOpen_strictMonoOn₀ μ hA hf_strict hf_nonneg hU,
    measureReal_def]

/-! ### Extended Nonnegative Real (`ENNReal`) Form -/

omit [PseudoMetricSpace X] [BorelSpace X] in
private lemma le_measureReal_of_ofReal_le {μ : Measure X} [IsFiniteMeasure μ] {s : Set X}
    {r : ℝ} (hr : ENNReal.ofReal r ≤ μ s) : r ≤ μ.real s := by
  by_cases hr0 : 0 ≤ r
  · rw [measureReal_def, ← ENNReal.toReal_ofReal hr0]
    exact ENNReal.toReal_mono (measure_ne_top μ s) hr
  · exact (le_of_not_ge hr0).trans measureReal_nonneg

/-- **Outer-regularity density criterion (`ENNReal` hypothesis form)**: under the hypotheses of
`measure_eq_univ_of_forall_isOpen_measureReal_le` with `ENNReal.ofReal (f (μ.real U)) ≤ μ (A ∩ U)`
for every open set `U`, `μ A = μ Set.univ`. -/
theorem measure_eq_univ_of_forall_isOpen_le (μ : Measure X) [IsFiniteMeasure μ] {A : Set X}
    (hA : MeasurableSet A) {f : ℝ → ℝ} (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hU : ∀ U : Set X, IsOpen U → ENNReal.ofReal (f (μ.real U)) ≤ μ (A ∩ U)) :
    μ A = μ Set.univ :=
  measure_eq_univ_of_forall_isOpen_measureReal_le μ hA hf_pos hf_mono fun U hUo ↦
    le_measureReal_of_ofReal_le (hU U hUo)

/-- **Outer-regularity density criterion (`ENNReal` hypothesis, `NullMeasurableSet` form)**:
extension of `measure_eq_univ_of_forall_isOpen_le` to `μ`-null-measurable sets `A`. -/
theorem measure_eq_univ_of_forall_isOpen_le₀ (μ : Measure X) [IsFiniteMeasure μ] {A : Set X}
    (hA : NullMeasurableSet A μ) {f : ℝ → ℝ} (hf_pos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hf_mono : MonotoneOn f (Set.Ici 0))
    (hU : ∀ U : Set X, IsOpen U → ENNReal.ofReal (f (μ.real U)) ≤ μ (A ∩ U)) :
    μ A = μ Set.univ :=
  measure_eq_univ_of_forall_isOpen_measureReal_le₀ μ hA hf_pos hf_mono fun U hUo ↦
    le_measureReal_of_ofReal_le (hU U hUo)

end OuterDensity

/-! ### Non-Vacuity Witnesses and Hypothesis-Sharpness Counterexamples -/

section Witnesses

/-- Positive non-vacuity witness: on `ℝ` equipped with `μ := volume.restrict [0, 1]`, the set
`A := [0, 1] \ {1 / 2}` and `f := id` satisfy all hypotheses of
`measure_eq_univ_of_forall_isOpen_strictMonoOn` (and hence
`measure_eq_univ_of_forall_isOpen_measureReal_le`), yielding `μ A = μ Set.univ`
(and `μ.real A = 1`). -/
theorem measure_Icc_sdiff_singleton_eq_univ :
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    let A : Set ℝ := Set.Icc (0 : ℝ) 1 \ {(1 / 2 : ℝ)}
    IsFiniteMeasure μ ∧ MeasurableSet A ∧ StrictMonoOn id (Set.Ici (0 : ℝ)) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ (id : ℝ → ℝ) x) ∧
      Filter.Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) ∧
      (∀ U : Set ℝ, IsOpen U → (id : ℝ → ℝ) (μ.real U) ≤ μ.real (A ∩ U)) ∧
      μ A = μ Set.univ ∧ μ.real A = 1 := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  let A : Set ℝ := Set.Icc (0 : ℝ) 1 \ {(1 / 2 : ℝ)}
  have hfin : IsFiniteMeasure μ := inferInstance
  have hA : MeasurableSet A := measurableSet_Icc.diff (measurableSet_singleton _)
  have hstrict : StrictMonoOn (id : ℝ → ℝ) (Set.Ici 0) := strictMono_id.strictMonoOn _
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ (id : ℝ → ℝ) x := fun _ hx ↦ hx
  have htend : Filter.Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hcompl_zero : μ Aᶜ = 0 := by
    have hsub : Aᶜ ⊆ (Set.Icc (0 : ℝ) 1)ᶜ ∪ {(1 / 2 : ℝ)} := fun x hx ↦ by
      by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
      · right; simpa [A, hxI] using hx
      · left; exact hxI
    refine le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_)) zero_le
    have h1 : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
    have h2 : μ {(1 / 2 : ℝ)} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null inter_subset_left Real.volume_singleton
    rw [h1, h2, zero_add]
  have hU : ∀ U : Set ℝ, IsOpen U → (id : ℝ → ℝ) (μ.real U) ≤ μ.real (A ∩ U) := fun U _ ↦ by
    have hsub : U ⊆ (A ∩ U) ∪ Aᶜ := fun x hxU ↦ by
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨hxA, hxU⟩
      · exact Or.inr hxA
    have hμ_le : μ U ≤ μ (A ∩ U) :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hcompl_zero, add_zero]))
    exact ENNReal.toReal_mono (measure_ne_top μ (A ∩ U)) hμ_le
  have heq : μ A = μ Set.univ :=
    measure_eq_univ_of_forall_isOpen_strictMonoOn μ hA hstrict hnonneg hU
  have hreal : μ.real A = 1 := by
    rw [measureReal_def, heq]
    simp [μ, Real.volume_Icc]
  exact ⟨hfin, hA, hstrict, hnonneg, htend, hU, heq, hreal⟩

/-- Sharpness of strict positivity `0 < f x` (and `StrictMonoOn`): with `f := fun _ ↦ 0`
(which is `MonotoneOn`, nonnegative, and tends to `0` at `0⁺`), `μ := volume.restrict [0, 1]`,
and `A := [0, 1 / 2]`, every open set `U` satisfies `f (μ.real U) ≤ μ.real (A ∩ U)`, yet
`μ A ≠ μ Set.univ`. -/
theorem not_measure_eq_univ_of_monotoneOn_const_zero :
    ∃ (μ : Measure ℝ) (A : Set ℝ) (f : ℝ → ℝ),
      IsFiniteMeasure μ ∧ MeasurableSet A ∧ MonotoneOn f (Set.Ici 0) ∧
      (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) ∧ Filter.Tendsto f (𝓝[>] 0) (𝓝 0) ∧
      (∀ U : Set ℝ, IsOpen U → f (μ.real U) ≤ μ.real (A ∩ U)) ∧
      μ A ≠ μ Set.univ := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  let A : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
  let f : ℝ → ℝ := fun _ ↦ 0
  refine ⟨μ, A, f, inferInstance, measurableSet_Icc, monotoneOn_const, fun _ _ ↦ le_rfl,
    tendsto_const_nhds, fun _ _ ↦ measureReal_nonneg, ?_⟩
  have hA : μ A = ENNReal.ofReal (1 / 2) := by
    rw [Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)), Real.volume_Icc]
    norm_num
  have huniv : μ Set.univ = 1 := by
    simp [μ, Real.volume_Icc]
  rw [hA, huniv]
  norm_num

/-- Sharpness of `[IsFiniteMeasure μ]`: for the infinite Borel measure `μ := ⊤ • Measure.dirac 0`
on `ℝ`, `A := ∅`, and `f := id`, `μ.real U = 0` for every open set `U` (by totalization
`ENNReal.toReal ⊤ = 0`), so `f (μ.real U) ≤ μ.real (A ∩ U)` holds for all open `U`, yet
`μ A = 0 ≠ ⊤ = μ Set.univ`. -/
theorem not_measure_eq_univ_of_infinite_measure :
    ∃ (μ : Measure ℝ) (A : Set ℝ) (f : ℝ → ℝ),
      ¬ IsFiniteMeasure μ ∧ MeasurableSet A ∧ (∀ x : ℝ, 0 < x → 0 < f x) ∧
      MonotoneOn f (Set.Ici 0) ∧ (∀ U : Set ℝ, IsOpen U → f (μ.real U) ≤ μ.real (A ∩ U)) ∧
      μ A ≠ μ Set.univ := by
  let μ : Measure ℝ := (⊤ : ℝ≥0∞) • Measure.dirac (0 : ℝ)
  refine ⟨μ, ∅, id, ?_, MeasurableSet.empty, fun _ hx ↦ hx, monotone_id.monotoneOn _, ?_, ?_⟩
  · intro hfin
    have htop : μ Set.univ = ⊤ := by simp [μ]
    exact (measure_lt_top μ Set.univ).ne htop
  · intro U hUo
    have hreal : μ.real U = 0 := by
      rw [measureReal_def]
      by_cases h0 : (0 : ℝ) ∈ U
      · simp [μ, Measure.dirac_apply' _ hUo.measurableSet, h0]
      · simp [μ, Measure.dirac_apply' _ hUo.measurableSet, h0]
    simp [hreal]
  · simp [μ]

end Witnesses

end MeasureTheory
