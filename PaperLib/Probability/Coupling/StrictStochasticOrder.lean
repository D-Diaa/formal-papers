module

public import PaperLib.Probability.Coupling.MonotoneCoupling

/-!
# Strict Monotone Coupling Positivity and Strict Expectation Inequalities

This module develops the strict-order theory of monotone couplings (`IsMonotoneCoupling`) and
first-order stochastic dominance (`IsStochasticallyDominated`):

* **Strict monotone coupling positivity**: for any monotone coupling `π` of distinct measures
  `μ ≠ ν` on a partially ordered measurable space `E`, the strict order event
  `{(x, y) : E × E | x < y}` carries strictly positive `π`-measure (and strictly positive real
  measure when `μ` is finite).
* **Strict expectation inequalities**: any real function `g : E → ℝ` strictly monotone on a set
  `s` carrying both marginals almost everywhere satisfies `∫ x, g x ∂μ < ∫ y, g y ∂ν` whenever
  `μ` and `ν` are distinct and admit a monotone coupling (and dually for `StrictAntiOn`).
* **Real-line and finite-poset specializations**: via Strassen's monotone coupling theorem,
  `IsStochasticallyDominated μ ν` with `μ ≠ ν` implies strict expectation separation for every
  `StrictMonoOn` / `StrictMono` integrable observable on `ℝ` (and on finite discrete posets),
  yielding the equivalence `μ ≠ ν ↔ ∫ x, g x ∂μ < ∫ y, g y ∂ν` under stochastic dominance, strict
  tail separation on second-countable Borel linear orders, and `∃ x, cdf ν x < cdf μ x` on `ℝ`.
* **Non-vacuity and sharpness witnesses**: concrete `[Nontrivial]` witnesses on `ℝ` and on general
  nontrivial discrete linear orders showing strict separation (`dirac 0` vs `dirac 1`, `x ↦ x ^ 2`
  on `Ioi 0`) and refuting the conclusion when `StrictMonoOn` is weakened to `Monotone` (`g = 0`)
  or when `μ ≠ ν` is dropped (`μ = ν = dirac 0`).

## Main declarations

* `ProbabilityTheory.IsMonotoneCoupling.measure_lt_pos_of_ne`,
  `ProbabilityTheory.IsMonotoneCoupling.measureReal_lt_pos_of_ne`: strict positivity of
  `{p : E × E | p.1 < p.2}` under a monotone coupling of distinct measures.
* `ProbabilityTheory.IsMonotoneCoupling.integral_lt_of_strictMonoOn`,
  `ProbabilityTheory.IsMonotoneCoupling.integral_lt_of_strictMono`,
  `ProbabilityTheory.IsMonotoneCoupling.ne_iff_integral_lt_of_strictMonoOn`: strict Bochner
  expectation inequalities under a monotone coupling.
* `ProbabilityTheory.exists_isMonotoneCoupling_iff_isStochasticallyDominated_of_isFiniteMeasure`,
  `ProbabilityTheory.IsStochasticallyDominated.integral_lt_of_strictMonoOn`,
  `ProbabilityTheory.IsStochasticallyDominated.integral_lt_of_strictMono`,
  `ProbabilityTheory.IsStochasticallyDominated.ne_iff_integral_lt_of_strictMonoOn`,
  `ProbabilityTheory.IsStochasticallyDominated.exists_cdf_lt_of_ne`,
  `ProbabilityTheory.IsStochasticallyDominated.ne_iff_exists_cdf_lt`: real-line strict
  stochastic-dominance expectation and CDF separation theorems.
* `ProbabilityTheory.exists_strict_monotoneCoupling_pos_real`,
  `ProbabilityTheory.exists_strictMonoOn_Ioi_integral_lt_real`,
  `ProbabilityTheory.exists_ne_isStochasticallyDominated_monotone_integral_eq`,
  `ProbabilityTheory.exists_eq_isMonotoneCoupling_measure_lt_zero`,
  `ProbabilityTheory.exists_strict_monotoneCoupling_of_nontrivial`: non-vacuity and
  hypothesis-sharpness witnesses.
-/

@[expose] public section

open MeasureTheory Set TauCeti
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Strict Positivity and Expectation Separation for Monotone Couplings -/

section MonotoneCouplingStrict

variable {E : Type*} [MeasurableSpace E] [PartialOrder E]

/-- Under a monotone coupling `π` of two distinct measures `μ ≠ ν` on a partially ordered
measurable space `E`, the strict-order event `{p : E × E | p.1 < p.2}` has strictly positive
`π`-measure. -/
theorem IsMonotoneCoupling.measure_lt_pos_of_ne {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsMonotoneCoupling π μ ν) (hne : μ ≠ ν) :
    0 < π {p : E × E | p.1 < p.2} := by
  refine pos_iff_ne_zero.2 fun h0 ↦ hne ?_
  have hnot : ∀ᵐ p ∂π, ¬ p.1 < p.2 := ae_iff.2 (by simpa only [not_not] using h0)
  have hae : ∀ᵐ p ∂π, p.1 = p.2 := by
    filter_upwards [hπ.ae_le, hnot] with p hle hlt
    exact (lt_or_eq_of_le hle).resolve_left hlt
  ext s hs
  rw [← hπ.isCoupling.measure_prod_univ hs, ← hπ.isCoupling.measure_univ_prod hs]
  refine measure_congr ?_
  filter_upwards [hae] with p hp
  simp only [mem_prod, mem_univ, and_true, true_and, hp]

/-- Under a monotone coupling `π` of two distinct measures `μ ≠ ν` with `μ` finite, the
strict-order event `{p : E × E | p.1 < p.2}` has strictly positive real measure. -/
theorem IsMonotoneCoupling.measureReal_lt_pos_of_ne {π : Measure (E × E)} {μ ν : Measure E}
    [IsFiniteMeasure μ] (hπ : IsMonotoneCoupling π μ ν) (hne : μ ≠ ν) :
    0 < π.real {p : E × E | p.1 < p.2} := by
  let _ : IsFiniteMeasure π := hπ.isCoupling.isFiniteMeasure
  rw [measureReal_def]
  exact ENNReal.toReal_pos (hπ.measure_lt_pos_of_ne hne).ne' (measure_ne_top π _)

/-- **Strict expectation inequality for monotone couplings (`StrictMonoOn`).** If `π` is a
monotone coupling of distinct measures `μ ≠ ν` both concentrated almost everywhere on `s : Set E`,
and `g : E → ℝ` is strictly monotone on `s` and integrable against both `μ` and `ν`, then
`∫ x, g x ∂μ < ∫ y, g y ∂ν`. -/
theorem IsMonotoneCoupling.integral_lt_of_strictMonoOn {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsMonotoneCoupling π μ ν) (hne : μ ≠ ν)
    {s : Set E} (hμs : ∀ᵐ x ∂μ, x ∈ s) (hνs : ∀ᵐ y ∂ν, y ∈ s)
    {g : E → ℝ} (hg_strict : StrictMonoOn g s)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) :
    ∫ x, g x ∂μ < ∫ y, g y ∂ν := by
  have hf₁ : Integrable (fun p : E × E ↦ g p.1) π := hπ.isCoupling.integrable_comp_fst hg_int_μ
  have hf₂ : Integrable (fun p : E × E ↦ g p.2) π := hπ.isCoupling.integrable_comp_snd hg_int_ν
  have hdiff_int : Integrable (fun p : E × E ↦ g p.2 - g p.1) π := hf₂.sub hf₁
  have hae₁ : ∀ᵐ p ∂π, p.1 ∈ s :=
    hπ.isCoupling.measurePreserving_fst.quasiMeasurePreserving.ae hμs
  have hae₂ : ∀ᵐ p ∂π, p.2 ∈ s :=
    hπ.isCoupling.measurePreserving_snd.quasiMeasurePreserving.ae hνs
  have hnonneg : 0 ≤ᵐ[π] (fun p : E × E ↦ g p.2 - g p.1) := by
    filter_upwards [hae₁, hae₂, hπ.ae_le] with p hp₁ hp₂ hle
    exact sub_nonneg.2 (hg_strict.monotoneOn hp₁ hp₂ hle)
  have hsupp_pos : 0 < π (Function.support fun p : E × E ↦ g p.2 - g p.1) := by
    let A : Set (E × E) := {p | p.1 < p.2}
    let B : Set (E × E) := {p | p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2}
    have hdiff_null : π (A \ B) = 0 := by
      refine measure_mono_null (t := {p : E × E | p.1 ∉ s} ∪ {p : E × E | p.2 ∉ s})
        (fun p ⟨hpA, hpB⟩ ↦ ?_) (measure_union_null (ae_iff.1 hae₁) (ae_iff.1 hae₂))
      by_contra hmem
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hmem
      exact hpB ⟨hmem.1, hmem.2, hpA⟩
    have hA_le_B : π A ≤ π B := by
      calc π A ≤ π (B ∪ (A \ B)) := measure_mono (fun p hp ↦ by
            by_cases hpB : p ∈ B
            · exact Or.inl hpB
            · exact Or.inr ⟨hp, hpB⟩)
        _ ≤ π B + π (A \ B) := measure_union_le _ _
        _ = π B := by rw [hdiff_null, add_zero]
    have hB_sub : B ⊆ Function.support fun p : E × E ↦ g p.2 - g p.1 := by
      intro p ⟨hp₁, hp₂, hlt⟩
      exact sub_ne_zero.2 (hg_strict hp₁ hp₂ hlt).ne'
    exact (hπ.measure_lt_pos_of_ne hne).trans_le (hA_le_B.trans (measure_mono hB_sub))
  have hpos : 0 < ∫ p : E × E, (g p.2 - g p.1) ∂π :=
    (integral_pos_iff_support_of_nonneg_ae hnonneg hdiff_int).2 hsupp_pos
  rw [integral_sub hf₂ hf₁, hπ.isCoupling.integral_comp_snd hg_int_ν.aestronglyMeasurable,
    hπ.isCoupling.integral_comp_fst hg_int_μ.aestronglyMeasurable] at hpos
  linarith

/-- **Strict expectation inequality for monotone couplings (`StrictMono`).** If `π` is a monotone
coupling of distinct measures `μ ≠ ν` and `g : E → ℝ` is globally strictly monotone and integrable
against both `μ` and `ν`, then `∫ x, g x ∂μ < ∫ y, g y ∂ν`. -/
theorem IsMonotoneCoupling.integral_lt_of_strictMono {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsMonotoneCoupling π μ ν) (hne : μ ≠ ν) {g : E → ℝ} (hg_strict : StrictMono g)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) :
    ∫ x, g x ∂μ < ∫ y, g y ∂ν :=
  hπ.integral_lt_of_strictMonoOn hne (.of_forall fun _ ↦ mem_univ _)
    (.of_forall fun _ ↦ mem_univ _) (hg_strict.strictMonoOn univ) hg_int_μ hg_int_ν

/-- Dual strict expectation inequality for monotone couplings and `StrictAntiOn` functions. -/
theorem IsMonotoneCoupling.integral_lt_of_strictAntiOn {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsMonotoneCoupling π μ ν) (hne : μ ≠ ν)
    {s : Set E} (hμs : ∀ᵐ x ∂μ, x ∈ s) (hνs : ∀ᵐ y ∂ν, y ∈ s)
    {g : E → ℝ} (hg_anti : StrictAntiOn g s)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) :
    ∫ y, g y ∂ν < ∫ x, g x ∂μ := by
  have hlt := hπ.integral_lt_of_strictMonoOn hne hμs hνs hg_anti.neg hg_int_μ.neg hg_int_ν.neg
  rw [integral_neg, integral_neg] at hlt
  linarith

/-- Dual strict expectation inequality for monotone couplings and `StrictAnti` functions. -/
theorem IsMonotoneCoupling.integral_lt_of_strictAnti {π : Measure (E × E)} {μ ν : Measure E}
    (hπ : IsMonotoneCoupling π μ ν) (hne : μ ≠ ν) {g : E → ℝ} (hg_anti : StrictAnti g)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) :
    ∫ y, g y ∂ν < ∫ x, g x ∂μ :=
  hπ.integral_lt_of_strictAntiOn hne (.of_forall fun _ ↦ mem_univ _)
    (.of_forall fun _ ↦ mem_univ _) (hg_anti.strictAntiOn univ) hg_int_μ hg_int_ν

/-- Under a monotone coupling `π` of `μ` and `ν`, `μ ≠ ν` holds if and only if
`∫ x, g x ∂μ < ∫ y, g y ∂ν` for any `StrictMonoOn` integrable function `g` on a full-measure set
`s`. -/
theorem IsMonotoneCoupling.ne_iff_integral_lt_of_strictMonoOn {π : Measure (E × E)}
    {μ ν : Measure E} (hπ : IsMonotoneCoupling π μ ν)
    {s : Set E} (hμs : ∀ᵐ x ∂μ, x ∈ s) (hνs : ∀ᵐ y ∂ν, y ∈ s)
    {g : E → ℝ} (hg_strict : StrictMonoOn g s)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) :
    μ ≠ ν ↔ ∫ x, g x ∂μ < ∫ y, g y ∂ν :=
  ⟨fun hne ↦ hπ.integral_lt_of_strictMonoOn hne hμs hνs hg_strict hg_int_μ hg_int_ν,
    fun hlt heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩

/-- Under a monotone coupling `π` of `μ` and `ν`, `μ ≠ ν` holds if and only if
`∫ x, g x ∂μ < ∫ y, g y ∂ν` for any globally `StrictMono` integrable function `g`. -/
theorem IsMonotoneCoupling.ne_iff_integral_lt_of_strictMono {π : Measure (E × E)}
    {μ ν : Measure E} (hπ : IsMonotoneCoupling π μ ν) {g : E → ℝ} (hg_strict : StrictMono g)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) :
    μ ≠ ν ↔ ∫ x, g x ∂μ < ∫ y, g y ∂ν :=
  hπ.ne_iff_integral_lt_of_strictMonoOn (.of_forall fun _ ↦ mem_univ _)
    (.of_forall fun _ ↦ mem_univ _) (hg_strict.strictMonoOn univ) hg_int_μ hg_int_ν

end MonotoneCouplingStrict

/-! ### Finite Poset Specializations -/

section FinitePartialOrder

variable {E : Type*} [Finite E] [MeasurableSpace E] [MeasurableSingletonClass E] [PartialOrder E]

/-- On a finite discrete partial order, if `μ` is finite, `IsStochasticallyDominated μ ν`, and
`μ ≠ ν`, then `∫ x, g x ∂μ < ∫ y, g y ∂ν` for every `g : E → ℝ` strictly monotone on an
almost-everywhere full set `s`. -/
theorem IsStochasticallyDominated.integral_lt_of_strictMonoOn_of_finite {μ ν : Measure E}
    [IsFiniteMeasure μ] (h : IsStochasticallyDominated μ ν) (hne : μ ≠ ν)
    {s : Set E} (hμs : ∀ᵐ x ∂μ, x ∈ s) (hνs : ∀ᵐ y ∂ν, y ∈ s)
    {g : E → ℝ} (hg_strict : StrictMonoOn g s) :
    ∫ x, g x ∂μ < ∫ y, g y ∂ν := by
  let _ : IsFiniteMeasure ν := h.isFiniteMeasure_right
  obtain ⟨π, hπ⟩ := exists_isMonotoneCoupling_iff_isStochasticallyDominated.2 h
  exact hπ.integral_lt_of_strictMonoOn hne hμs hνs hg_strict
    Integrable.of_finite Integrable.of_finite

/-- On a finite discrete partial order, if `μ` is finite, `IsStochasticallyDominated μ ν`, and
`μ ≠ ν`, then `∫ x, g x ∂μ < ∫ y, g y ∂ν` for every strictly monotone `g : E → ℝ`. -/
theorem IsStochasticallyDominated.integral_lt_of_strictMono_of_finite {μ ν : Measure E}
    [IsFiniteMeasure μ] (h : IsStochasticallyDominated μ ν) (hne : μ ≠ ν)
    {g : E → ℝ} (hg_strict : StrictMono g) :
    ∫ x, g x ∂μ < ∫ y, g y ∂ν :=
  h.integral_lt_of_strictMonoOn_of_finite hne (.of_forall fun _ ↦ mem_univ _)
    (.of_forall fun _ ↦ mem_univ _) (hg_strict.strictMonoOn univ)

/-- On a finite discrete partial order, under `IsStochasticallyDominated μ ν` with `μ` finite,
`μ ≠ ν` holds if and only if `∫ x, g x ∂μ < ∫ y, g y ∂ν` for any `StrictMonoOn` function `g` on
an almost-everywhere full set `s`. -/
theorem IsStochasticallyDominated.ne_iff_integral_lt_of_strictMonoOn_of_finite {μ ν : Measure E}
    [IsFiniteMeasure μ] (h : IsStochasticallyDominated μ ν)
    {s : Set E} (hμs : ∀ᵐ x ∂μ, x ∈ s) (hνs : ∀ᵐ y ∂ν, y ∈ s)
    {g : E → ℝ} (hg_strict : StrictMonoOn g s) :
    μ ≠ ν ↔ ∫ x, g x ∂μ < ∫ y, g y ∂ν :=
  ⟨fun hne ↦ h.integral_lt_of_strictMonoOn_of_finite hne hμs hνs hg_strict,
    fun hlt heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩

end FinitePartialOrder

/-! ### Real-Line Strict Stochastic Dominance and Borel Tail Separation -/

section RealLine

/-- **Finite-measure Strassen theorem on `ℝ`.** A finite Borel measure `μ` and a Borel measure `ν`
on `ℝ` admit a monotone coupling `π` on `ℝ × ℝ` if and only if `IsStochasticallyDominated μ ν`. -/
theorem exists_isMonotoneCoupling_iff_isStochasticallyDominated_of_isFiniteMeasure
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] :
    (∃ π : Measure (ℝ × ℝ), IsMonotoneCoupling π μ ν) ↔ IsStochasticallyDominated μ ν := by
  refine ⟨fun ⟨_, hπ⟩ ↦ hπ.isStochasticallyDominated, fun h ↦ ?_⟩
  let _ : IsFiniteMeasure ν := h.isFiniteMeasure_right
  set m : ℝ≥0∞ := μ univ
  have hm_top : m ≠ ⊤ := measure_ne_top μ univ
  rcases eq_or_ne m 0 with hm0 | hm0
  · rw [Measure.measure_univ_eq_zero.1 hm0,
      Measure.measure_univ_eq_zero.1 (h.measure_univ_eq.symm.trans hm0)]
    exact ⟨0, isMonotoneCoupling_zero⟩
  · let μ₀ : Measure ℝ := m⁻¹ • μ
    let ν₀ : Measure ℝ := m⁻¹ • ν
    have hinv : m⁻¹ * m = 1 := ENNReal.inv_mul_cancel hm0 hm_top
    let _ : IsProbabilityMeasure μ₀ := ⟨by simpa only [μ₀, smul_apply, smul_eq_mul] using hinv⟩
    let _ : IsProbabilityMeasure ν₀ :=
      ⟨by simpa only [ν₀, smul_apply, smul_eq_mul, ← h.measure_univ_eq] using hinv⟩
    obtain ⟨π₀, hπ₀⟩ :=
      (exists_isMonotoneCoupling_iff_isStochasticallyDominated_real μ₀ ν₀).2 (h.smul m⁻¹)
    have hmul : m * m⁻¹ = 1 := ENNReal.mul_inv_cancel hm0 hm_top
    exact ⟨m • π₀, by simpa only [μ₀, ν₀, smul_smul, hmul, one_smul] using hπ₀.smul m⟩

/-- **Strict expectation inequality under real-line stochastic dominance (`StrictMonoOn`).** If
`μ` is a finite Borel measure on `ℝ` with `IsStochasticallyDominated μ ν` and `μ ≠ ν`, then for
every set `s : Set ℝ` carrying both `μ` and `ν` almost everywhere and every function `g : ℝ → ℝ`
strictly monotone on `s` and integrable against both `μ` and `ν`,
`∫ x, g x ∂μ < ∫ y, g y ∂ν`. -/
theorem IsStochasticallyDominated.integral_lt_of_strictMonoOn {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] (h : IsStochasticallyDominated μ ν) (hne : μ ≠ ν)
    {s : Set ℝ} (hμs : ∀ᵐ x ∂μ, x ∈ s) (hνs : ∀ᵐ y ∂ν, y ∈ s)
    {g : ℝ → ℝ} (hg_strict : StrictMonoOn g s)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) :
    ∫ x, g x ∂μ < ∫ y, g y ∂ν := by
  obtain ⟨π, hπ⟩ :=
    (exists_isMonotoneCoupling_iff_isStochasticallyDominated_of_isFiniteMeasure μ ν).2 h
  exact hπ.integral_lt_of_strictMonoOn hne hμs hνs hg_strict hg_int_μ hg_int_ν

/-- **Strict expectation inequality under real-line stochastic dominance (`StrictMono`).** If `μ`
is a finite Borel measure on `ℝ` with `IsStochasticallyDominated μ ν` and `μ ≠ ν`, then for every
strictly monotone function `g : ℝ → ℝ` integrable against both `μ` and `ν`,
`∫ x, g x ∂μ < ∫ y, g y ∂ν`. -/
theorem IsStochasticallyDominated.integral_lt_of_strictMono {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] (h : IsStochasticallyDominated μ ν) (hne : μ ≠ ν)
    {g : ℝ → ℝ} (hg_strict : StrictMono g)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) :
    ∫ x, g x ∂μ < ∫ y, g y ∂ν :=
  h.integral_lt_of_strictMonoOn hne (.of_forall fun _ ↦ mem_univ _)
    (.of_forall fun _ ↦ mem_univ _) (hg_strict.strictMonoOn univ) hg_int_μ hg_int_ν

/-- Dual strict expectation inequality on `ℝ` for `StrictAntiOn` functions under stochastic
dominance. -/
theorem IsStochasticallyDominated.integral_lt_of_strictAntiOn {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] (h : IsStochasticallyDominated μ ν) (hne : μ ≠ ν)
    {s : Set ℝ} (hμs : ∀ᵐ x ∂μ, x ∈ s) (hνs : ∀ᵐ y ∂ν, y ∈ s)
    {g : ℝ → ℝ} (hg_anti : StrictAntiOn g s)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) :
    ∫ y, g y ∂ν < ∫ x, g x ∂μ := by
  have hlt := h.integral_lt_of_strictMonoOn hne hμs hνs hg_anti.neg hg_int_μ.neg hg_int_ν.neg
  rw [integral_neg, integral_neg] at hlt
  linarith

/-- Dual strict expectation inequality on `ℝ` for `StrictAnti` functions under stochastic
dominance. -/
theorem IsStochasticallyDominated.integral_lt_of_strictAnti {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] (h : IsStochasticallyDominated μ ν) (hne : μ ≠ ν)
    {g : ℝ → ℝ} (hg_anti : StrictAnti g)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) :
    ∫ y, g y ∂ν < ∫ x, g x ∂μ :=
  h.integral_lt_of_strictAntiOn hne (.of_forall fun _ ↦ mem_univ _)
    (.of_forall fun _ ↦ mem_univ _) (hg_anti.strictAntiOn univ) hg_int_μ hg_int_ν

/-- Under real-line stochastic dominance `IsStochasticallyDominated μ ν` with `μ` finite, `μ ≠ ν`
holds if and only if `∫ x, g x ∂μ < ∫ y, g y ∂ν` for any `StrictMonoOn` integrable observable `g`
on a full-measure set `s`. -/
theorem IsStochasticallyDominated.ne_iff_integral_lt_of_strictMonoOn {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] (h : IsStochasticallyDominated μ ν)
    {s : Set ℝ} (hμs : ∀ᵐ x ∂μ, x ∈ s) (hνs : ∀ᵐ y ∂ν, y ∈ s)
    {g : ℝ → ℝ} (hg_strict : StrictMonoOn g s)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) :
    μ ≠ ν ↔ ∫ x, g x ∂μ < ∫ y, g y ∂ν :=
  ⟨fun hne ↦ h.integral_lt_of_strictMonoOn hne hμs hνs hg_strict hg_int_μ hg_int_ν,
    fun hlt heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩

/-- Under real-line stochastic dominance `IsStochasticallyDominated μ ν` with `μ` finite, `μ ≠ ν`
holds if and only if `∫ x, g x ∂μ < ∫ y, g y ∂ν` for any globally `StrictMono` integrable
observable `g`. -/
theorem IsStochasticallyDominated.ne_iff_integral_lt_of_strictMono {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] (h : IsStochasticallyDominated μ ν)
    {g : ℝ → ℝ} (hg_strict : StrictMono g)
    (hg_int_μ : Integrable g μ) (hg_int_ν : Integrable g ν) :
    μ ≠ ν ↔ ∫ x, g x ∂μ < ∫ y, g y ∂ν :=
  h.ne_iff_integral_lt_of_strictMonoOn (.of_forall fun _ ↦ mem_univ _)
    (.of_forall fun _ ↦ mem_univ _) (hg_strict.strictMonoOn univ) hg_int_μ hg_int_ν

/-- Strict mean separation on `ℝ`: if `μ` is finite, `IsStochasticallyDominated μ ν`, `μ ≠ ν`,
and `id` is integrable against both `μ` and `ν`, then `∫ x, x ∂μ < ∫ x, x ∂ν`. -/
theorem IsStochasticallyDominated.integral_id_lt_of_ne {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    (h : IsStochasticallyDominated μ ν) (hne : μ ≠ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    ∫ x, x ∂μ < ∫ x, x ∂ν :=
  h.integral_lt_of_strictMono hne strictMono_id hμ hν

/-- On a second-countable Borel linear order, if `μ` is finite, `IsStochasticallyDominated μ ν`,
and `μ ≠ ν`, then `ν (Iic x) < μ (Iic x)` for some threshold `x`. -/
theorem IsStochasticallyDominated.exists_measure_Iic_lt_of_ne {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [LinearOrder E] [OrderTopology E] [MeasurableSpace E]
    [BorelSpace E] {μ ν : Measure E} [IsFiniteMeasure μ]
    (h : IsStochasticallyDominated μ ν) (hne : μ ≠ ν) :
    ∃ x : E, ν (Iic x) < μ (Iic x) := by
  by_contra! hle
  refine hne (Measure.ext_of_Iic μ ν fun x ↦ le_antisymm (hle x) ?_)
  exact h.measure_lowerSet_le measurableSet_Iic (IsLowerSet.Iic x)

/-- On a second-countable Borel linear order, if `μ` is finite, `IsStochasticallyDominated μ ν`,
and `μ ≠ ν`, then `μ (Ici x) < ν (Ici x)` for some threshold `x`. -/
theorem IsStochasticallyDominated.exists_measure_Ici_lt_of_ne {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [LinearOrder E] [OrderTopology E] [MeasurableSpace E]
    [BorelSpace E] {μ ν : Measure E} [IsFiniteMeasure μ]
    (h : IsStochasticallyDominated μ ν) (hne : μ ≠ ν) :
    ∃ x : E, μ (Ici x) < ν (Ici x) := by
  by_contra! hle
  refine hne (Measure.ext_of_Ici μ ν fun x ↦ le_antisymm ?_ (hle x))
  exact h.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici x)

/-- **Strict CDF separation on `ℝ`.** If `μ` is a Borel probability measure on `ℝ` satisfying
`IsStochasticallyDominated μ ν` and `μ ≠ ν`, then `cdf ν x < cdf μ x` for at least one `x : ℝ`. -/
theorem IsStochasticallyDominated.exists_cdf_lt_of_ne {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (h : IsStochasticallyDominated μ ν) (hne : μ ≠ ν) :
    ∃ x : ℝ, cdf ν x < cdf μ x := by
  let _ : IsProbabilityMeasure ν := h.isProbabilityMeasure_right
  by_contra! hle
  refine hne (Measure.eq_of_cdf μ ν ?_)
  ext x
  exact le_antisymm (hle x) ((isStochasticallyDominated_iff_cdf_le μ ν).1 h x)

/-- For Borel probability measures `μ` and `ν` on `ℝ` with `IsStochasticallyDominated μ ν`,
`μ ≠ ν` holds if and only if `cdf ν x < cdf μ x` at some `x : ℝ`. -/
theorem IsStochasticallyDominated.ne_iff_exists_cdf_lt {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] (h : IsStochasticallyDominated μ ν) :
    μ ≠ ν ↔ ∃ x : ℝ, cdf ν x < cdf μ x :=
  ⟨fun hne ↦ h.exists_cdf_lt_of_ne hne,
    fun ⟨_, hlt⟩ heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt⟩

end RealLine

/-! ### Nontrivial Positive and Hypothesis-Sharpness Witnesses -/

section Witnesses

private lemma dirac_zero_ne_dirac_one_real :
    (Measure.dirac (0 : ℝ)) ≠ Measure.dirac 1 := fun heq ↦ by
  have h0 := congrArg (fun m : Measure ℝ ↦ m {0}) heq
  rw [Measure.dirac_apply_of_mem (mem_singleton (0 : ℝ)),
    Measure.dirac_apply' _ (measurableSet_singleton 0),
    indicator_of_notMem (by norm_num : (1 : ℝ) ∉ ({0} : Set ℝ))] at h0
  exact one_ne_zero h0

/-- **Positive witness on `ℝ`.** The distinct Dirac measures `δ_0` and `δ_1` admit the monotone
coupling `δ_{(0, 1)}`, satisfy `IsStochasticallyDominated δ_0 δ_1`, assign measure `1 > 0` to
`{p : ℝ × ℝ | p.1 < p.2}`, strictly separate `∫ x, x ∂δ_0 < ∫ y, y ∂δ_1`, and strictly separate
their CDFs at `x = 0`. -/
theorem exists_strict_monotoneCoupling_pos_real :
    ∃ (μ ν : Measure ℝ) (π : Measure (ℝ × ℝ)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        IsMonotoneCoupling π μ ν ∧ IsStochasticallyDominated μ ν ∧
        0 < π {p : ℝ × ℝ | p.1 < p.2} ∧ 0 < π.real {p : ℝ × ℝ | p.1 < p.2} ∧
        ∫ x, x ∂μ < ∫ y, y ∂ν ∧ ∃ x : ℝ, cdf ν x < cdf μ x := by
  let μ : Measure ℝ := Measure.dirac 0
  let ν : Measure ℝ := Measure.dirac 1
  let π : Measure (ℝ × ℝ) := Measure.dirac (0, 1)
  have hne : μ ≠ ν := dirac_zero_ne_dirac_one_real
  have hπ : IsMonotoneCoupling π μ ν := isMonotoneCoupling_dirac_of_le zero_le_one
  have hdom : IsStochasticallyDominated μ ν := hπ.isStochasticallyDominated
  refine ⟨μ, ν, π, inferInstance, inferInstance, hne, hπ, hdom,
    hπ.measure_lt_pos_of_ne hne, hπ.measureReal_lt_pos_of_ne hne,
    hdom.integral_id_lt_of_ne hne (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    hdom.exists_cdf_lt_of_ne hne⟩

/-- **Positive `StrictMonoOn` witness on `Ioi 0`.** For `δ_1` and `δ_2` on `ℝ`, the square map
`x ↦ x ^ 2` fails global `StrictMono` on `ℝ` yet is `StrictMonoOn` on `s = Ioi 0`, which carries
both `δ_1` and `δ_2`, yielding `∫ x, x ^ 2 ∂δ_1 < ∫ y, y ^ 2 ∂δ_2`. -/
theorem exists_strictMonoOn_Ioi_integral_lt_real :
    ∃ (μ ν : Measure ℝ) (s : Set ℝ) (g : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        IsStochasticallyDominated μ ν ∧ (∀ᵐ x ∂μ, x ∈ s) ∧ (∀ᵐ y ∂ν, y ∈ s) ∧
        StrictMonoOn g s ∧ ¬ StrictMono g ∧
        ∫ x, g x ∂μ < ∫ y, g y ∂ν := by
  let μ : Measure ℝ := Measure.dirac 1
  let ν : Measure ℝ := Measure.dirac 2
  let s : Set ℝ := Ioi 0
  let g : ℝ → ℝ := fun x ↦ x ^ 2
  have hne : μ ≠ ν := fun heq ↦ by
    have h1 := congrArg (fun m : Measure ℝ ↦ m {1}) heq
    rw [Measure.dirac_apply_of_mem (mem_singleton (1 : ℝ)),
      Measure.dirac_apply' _ (measurableSet_singleton 1),
      indicator_of_notMem (by norm_num : (2 : ℝ) ∉ ({1} : Set ℝ))] at h1
    exact one_ne_zero h1
  have hdom : IsStochasticallyDominated μ ν := isStochasticallyDominated_dirac_of_le (by norm_num)
  have hμs : ∀ᵐ x ∂μ, x ∈ s := by simp [μ, s]
  have hνs : ∀ᵐ y ∂ν, y ∈ s := by simp [ν, s]
  have hg_strict : StrictMonoOn g s := fun x hx y hy hxy ↦ by
    dsimp only [g]
    nlinarith [hx.out, hy.out]
  have hg_not_mono : ¬ StrictMono g := fun hmono ↦ by
    have hlt := hmono (by norm_num : (-1 : ℝ) < 1)
    dsimp only [g] at hlt
    norm_num at hlt
  exact ⟨μ, ν, s, g, inferInstance, inferInstance, hne, hdom, hμs, hνs, hg_strict, hg_not_mono,
    hdom.integral_lt_of_strictMonoOn hne hμs hνs hg_strict
      (integrable_dirac (by simp)) (integrable_dirac (by simp))⟩

/-- **Sharpness of `StrictMonoOn` (constant `g = 0`).** Strict monotonicity cannot be weakened to
monotonicity: `δ_0` and `δ_1` satisfy `IsStochasticallyDominated δ_0 δ_1` and `δ_0 ≠ δ_1`, while
the monotone constant function `g = 0` has equal integrals `0 = 0`. -/
theorem exists_ne_isStochasticallyDominated_monotone_integral_eq :
    ∃ (μ ν : Measure ℝ) (g : ℝ → ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        IsStochasticallyDominated μ ν ∧ Monotone g ∧ Integrable g μ ∧ Integrable g ν ∧
        ¬ (∫ x, g x ∂μ < ∫ y, g y ∂ν) := by
  refine ⟨Measure.dirac 0, Measure.dirac 1, fun _ ↦ 0, inferInstance, inferInstance,
    dirac_zero_ne_dirac_one_real, isStochasticallyDominated_dirac_of_le zero_le_one,
    monotone_const, integrable_const 0, integrable_const 0, ?_⟩
  simp

/-- **Sharpness of `μ ≠ ν` (`μ = ν = δ_0`).** Distinctness of the marginals cannot be dropped:
the self-coupling `π = δ_{(0, 0)}` of `μ = δ_0` satisfies `IsMonotoneCoupling π μ μ` and
`IsStochasticallyDominated μ μ`, yet assigns measure `0` to `{p : ℝ × ℝ | p.1 < p.2}`, gives equal
integrals for `StrictMono` `id`, and has no strict CDF inequality. -/
theorem exists_eq_isMonotoneCoupling_measure_lt_zero :
    ∃ (μ : Measure ℝ) (π : Measure (ℝ × ℝ)),
      IsProbabilityMeasure μ ∧ IsMonotoneCoupling π μ μ ∧ IsStochasticallyDominated μ μ ∧
        StrictMono (id : ℝ → ℝ) ∧ π {p : ℝ × ℝ | p.1 < p.2} = 0 ∧
        ¬ (0 < π {p : ℝ × ℝ | p.1 < p.2}) ∧ ¬ (∫ x, x ∂μ < ∫ y, y ∂μ) ∧
        ¬ ∃ x : ℝ, cdf μ x < cdf μ x := by
  let μ : Measure ℝ := Measure.dirac 0
  let π : Measure (ℝ × ℝ) := Measure.dirac (0, 0)
  have hπ : IsMonotoneCoupling π μ μ := isMonotoneCoupling_dirac_of_le (le_refl (0 : ℝ))
  have h0 : π {p : ℝ × ℝ | p.1 < p.2} = 0 := by
    rw [Measure.dirac_apply' (0, 0) (measurableSet_lt measurable_fst measurable_snd),
      indicator_of_notMem (by simp : ¬ ((0 : ℝ) < 0))]
  exact ⟨μ, π, inferInstance, hπ, hπ.isStochasticallyDominated, strictMono_id, h0,
    by rw [h0]; exact lt_irrefl 0, lt_irrefl _, by simp⟩

/-- **General nontrivial discrete witness.** On any nontrivial discrete linearly ordered space `E`,
there exist distinct probability measures `μ ≠ ν` and a monotone coupling `π` of `μ` and `ν`
assigning strictly positive measure to `{p : E × E | p.1 < p.2}`. -/
theorem exists_strict_monotoneCoupling_of_nontrivial {E : Type*} [LinearOrder E] [Nontrivial E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E] :
    ∃ (μ ν : Measure E) (π : Measure (E × E)),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        IsMonotoneCoupling π μ ν ∧ 0 < π {p : E × E | p.1 < p.2} := by
  obtain ⟨μ, ν, π, hμ, hν, hne, hπ⟩ := exists_ne_isMonotoneCoupling (E := E)
  exact ⟨μ, ν, π, hμ, hν, hne, hπ, hπ.measure_lt_pos_of_ne hne⟩

end Witnesses

end ProbabilityTheory
