module

public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Complex.Basic

/-!
# Vitali-Family and Group-Translation Smoothening

This module develops two complementary notions of local averaging ("smoothening") of locally
integrable functions and their convergence domains:

1. **Vitali-family smoothening**: given a `VitaliFamily μ` on a pseudo-metric measure space `α`,
   the smoothening `vitaliSmoothening v ϕ x` is the limit along `v.filterAt x` of the set averages
   `⨍ y in a, ϕ y ∂μ`, with convergence domain `vitaliSmootheningDomain v ϕ` and Lebesgue set
   `vitaliLebesgueSet v ϕ`. We show that `vitaliLebesgueSet v ϕ ⊆ vitaliSmootheningDomain v ϕ`,
   that `vitaliSmoothening v ϕ` agrees with `ϕ` on `vitaliLebesgueSet v ϕ` and `μ`-almost
   everywhere, that it is invariant under `μ`-a.e. equivalence, that continuity points belong to
   the Lebesgue set, and that smoothening is linear and commutes with star/conjugation.
2. **Strict inclusion via the Heaviside step function**: on `(ℝ, volume)` with the Besicovitch
   Vitali family of closed balls, the complex Heaviside function `heavisideComplex` has smoothening
   value `2⁻¹` at `0` while `0 ∉ vitaliLebesgueSet`, establishing the strict inclusion
   `vitaliLebesgueSet ⊂ vitaliSmootheningDomain`.
3. **Group-translation smoothening and product factorization**: for a group `G` with measure `μ`
   and a shrinking sequence `V : ℕ → Set G`, `groupSmoothening μ V ϕ` takes the limit of set
   averages over left translates `(x * ·) '' V n`. We prove a.e. invariance, linearity,
   conjugation, and product-kernel factorization for `setAverage_prod_mul`,
   `groupSmoothening_prod_mul`, and the Besicovitch Vitali family on `ℝ × ℝ`.

## Main declarations

- **Vitali-family smoothening**: `MeasureTheory.vitaliSmoothening`,
  `MeasureTheory.vitaliSmootheningDomain`, `MeasureTheory.vitaliLebesgueSet`,
  `MeasureTheory.vitaliSmoothening_eq_of_tendsto`,
  `MeasureTheory.tendsto_setAverage_vitaliSmoothening`,
  `MeasureTheory.vitaliSmoothening_eq_of_mem_vitaliLebesgueSet`,
  `MeasureTheory.vitaliLebesgueSet_subset_vitaliSmootheningDomain`,
  `MeasureTheory.vitaliSmoothening_eq_self_of_mem_vitaliLebesgueSet`,
  `MeasureTheory.measure_compl_vitaliLebesgueSet_eq_zero`,
  `MeasureTheory.vitaliSmoothening_ae_eq`, `MeasureTheory.vitaliSmoothening_congr_ae`,
  `MeasureTheory.vitaliSmootheningDomain_congr_ae`,
  `MeasureTheory.mem_vitaliLebesgueSet_of_continuousAt`,
  `MeasureTheory.mem_vitaliLebesgueSet_of_continuousAt_of_isOpenPosMeasure`,
  `MeasureTheory.mem_vitaliLebesgueSet_of_continuousOn_nhds`,
  `MeasureTheory.vitaliSmoothening_add`, `MeasureTheory.vitaliSmoothening_smul`,
  `MeasureTheory.vitaliSmoothening_star`,
  `MeasureTheory.eventually_pos_lt_top_integrableOn_of_locallyIntegrable`.
- **Heaviside strict inclusion**: `MeasureTheory.heavisideComplex`,
  `MeasureTheory.locallyIntegrable_heavisideComplex`,
  `MeasureTheory.tendsto_setAverage_heavisideComplex_zero`,
  `MeasureTheory.zero_mem_vitaliSmootheningDomain_heavisideComplex`,
  `MeasureTheory.vitaliSmoothening_heavisideComplex_zero`,
  `MeasureTheory.zero_notMem_vitaliLebesgueSet_heavisideComplex`,
  `MeasureTheory.vitaliLebesgueSet_ssubset_vitaliSmootheningDomain_heavisideComplex`.
- **Group smoothening and product factorization**: `MeasureTheory.groupSmoothening`,
  `MeasureTheory.groupSmootheningDomain`, `MeasureTheory.groupSmoothening_eq_of_tendsto`,
  `MeasureTheory.tendsto_groupSmoothening`, `MeasureTheory.groupSmoothening_congr_ae`,
  `MeasureTheory.groupSmootheningDomain_congr_ae`, `MeasureTheory.groupSmoothening_add`,
  `MeasureTheory.groupSmoothening_smul`, `MeasureTheory.groupSmoothening_sum`,
  `MeasureTheory.groupSmoothening_star`, `MeasureTheory.setAverage_prod_mul`,
  `MeasureTheory.groupSmoothening_prod_mul`,
  `MeasureTheory.vitaliSmoothening_besicovitch_prod_mul`.
-/

public section

noncomputable section

open Filter Metric Set Topology MeasureTheory.Measure
open scoped BigOperators ComplexConjugate ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory

/-! ### Vitali-family smoothening and Lebesgue set -/

section VitaliLebesgueSet

variable {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α}
  (v : VitaliFamily μ) [NormedAddCommGroup E]

/-- The Vitali–Lebesgue set of `ϕ : α → E`, consisting of all points `x` where the set averages of
`y ↦ ‖ϕ y - ϕ x‖` tend to `0` along `v.filterAt x` and the sets in `v.filterAt x` eventually have
positive finite measure with `ϕ` integrable on them. -/
def vitaliLebesgueSet (ϕ : α → E) : Set α :=
  {x | Filter.Tendsto (fun a ↦ ⨍ y in a, ‖ϕ y - ϕ x‖ ∂μ) (v.filterAt x) (𝓝 0) ∧
    ∀ᶠ a in v.filterAt x, 0 < μ a ∧ μ a < ∞ ∧ IntegrableOn ϕ a μ}

/-- Definitional unfolding lemma for `vitaliLebesgueSet`. -/
theorem vitaliLebesgueSet_def (ϕ : α → E) :
    vitaliLebesgueSet v ϕ =
      {x | Filter.Tendsto (fun a ↦ ⨍ y in a, ‖ϕ y - ϕ x‖ ∂μ) (v.filterAt x) (𝓝 0) ∧
        ∀ᶠ a in v.filterAt x, 0 < μ a ∧ μ a < ∞ ∧ IntegrableOn ϕ a μ} := by
  rfl

@[simp, grind =]
theorem mem_vitaliLebesgueSet_iff {ϕ : α → E} {x : α} :
    x ∈ vitaliLebesgueSet v ϕ ↔
      Filter.Tendsto (fun a ↦ ⨍ y in a, ‖ϕ y - ϕ x‖ ∂μ) (v.filterAt x) (𝓝 0) ∧
        ∀ᶠ a in v.filterAt x, 0 < μ a ∧ μ a < ∞ ∧ IntegrableOn ϕ a μ := by
  rfl

/-- The complement of the Vitali–Lebesgue set of a locally integrable function has `μ`-measure
zero. -/
theorem measure_compl_vitaliLebesgueSet_eq_zero [SecondCountableTopology α] [BorelSpace α]
    [IsLocallyFiniteMeasure μ] {ϕ : α → E} (hϕ : LocallyIntegrable ϕ μ) :
    μ (vitaliLebesgueSet v ϕ)ᶜ = 0 := by
  have hmem : ∀ᵐ x ∂μ, x ∈ vitaliLebesgueSet v ϕ := by
    filter_upwards [v.ae_tendsto_average_norm_sub hϕ, v.ae_eventually_measure_pos] with x hx hpos
    refine ⟨hx, ?_⟩
    filter_upwards [hpos, v.eventually_measure_lt_top x, v.eventually_filterAt_integrableOn x hϕ]
      with a h1 h2 h3
    exact ⟨h1, h2, h3⟩
  exact ae_iff.mp hmem

/-- Any point of continuity of a locally integrable function `ϕ` around which Vitali sets eventually
have positive measure belongs to `vitaliLebesgueSet v ϕ`. -/
theorem mem_vitaliLebesgueSet_of_continuousAt [IsLocallyFiniteMeasure μ]
    {ϕ : α → E} (hϕ : LocallyIntegrable ϕ μ) {x : α} (hcont : ContinuousAt ϕ x)
    (hpos : ∀ᶠ a in v.filterAt x, 0 < μ a) : x ∈ vitaliLebesgueSet v ϕ := by
  refine ⟨?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hnhds : {y : α | ‖ϕ y - ϕ x‖ < ε / 2} ∈ 𝓝 x := by
      have hcont' : ContinuousAt (fun y ↦ ‖ϕ y - ϕ x‖) x :=
        (hcont.sub continuousAt_const).norm
      have h0 : ‖ϕ x - ϕ x‖ < ε / 2 := by simpa using half_pos hε
      exact hcont'.preimage_mem_nhds (Iio_mem_nhds h0)
    filter_upwards [v.eventually_filterAt_subset_of_nhds hnhds,
      v.eventually_filterAt_measurableSet x, hpos, v.eventually_measure_lt_top x,
      v.eventually_filterAt_integrableOn x hϕ] with a ha hmeas hμpos hμfin hint
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (average_nonneg fun _ ↦ norm_nonneg _)]
    have hsub : IntegrableOn (fun y ↦ ‖ϕ y - ϕ x‖) a μ :=
      (hint.sub (integrableOn_const hμfin.ne)).norm
    have hle : (⨍ y in a, ‖ϕ y - ϕ x‖ ∂μ) ≤ ⨍ _ in a, (ε / 2) ∂μ := by
      rw [setAverage_eq', setAverage_eq']
      refine integral_mono_ae
        ((integrable_inv_smul_measure hμpos.ne' hμfin.ne).2 hsub)
        ((integrable_inv_smul_measure hμpos.ne' hμfin.ne).2 (integrableOn_const hμfin.ne)) ?_
      refine (ae_smul_measure_le (μ a)⁻¹) ?_
      filter_upwards [ae_restrict_mem hmeas] with y hy
      exact (ha hy).le
    rw [setAverage_const hμpos.ne' hμfin.ne] at hle
    linarith
  · filter_upwards [hpos, v.eventually_measure_lt_top x, v.eventually_filterAt_integrableOn x hϕ]
      with a h1 h2 h3
    exact ⟨h1, h2, h3⟩

/-- For a locally finite measure that is positive on nonempty open sets, every continuity point of
a locally integrable function belongs to `vitaliLebesgueSet v ϕ`. -/
theorem mem_vitaliLebesgueSet_of_continuousAt_of_isOpenPosMeasure [IsLocallyFiniteMeasure μ]
    [IsOpenPosMeasure μ] {ϕ : α → E} (hϕ : LocallyIntegrable ϕ μ) {x : α}
    (hcont : ContinuousAt ϕ x) : x ∈ vitaliLebesgueSet v ϕ := by
  refine mem_vitaliLebesgueSet_of_continuousAt v hϕ hcont ?_
  filter_upwards [v.eventually_filterAt_mem_setsAt x] with a ha
  exact lt_of_lt_of_le (isOpen_interior.measure_pos μ (v.nonempty_interior x a ha))
    (measure_mono interior_subset)

end VitaliLebesgueSet

section VitaliSmoothening

variable {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α}
  (v : VitaliFamily μ) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Vitali-family smoothening of `ϕ : α → E` at `x`, defined as the limit of the set averages
`⨍ y in a, ϕ y ∂μ` along `v.filterAt x`. -/
def vitaliSmoothening (ϕ : α → E) (x : α) : E :=
  Filter.limUnder (v.filterAt x) (fun a ↦ ⨍ y in a, ϕ y ∂μ)

/-- Definitional unfolding lemma for `vitaliSmoothening`. -/
theorem vitaliSmoothening_def (ϕ : α → E) (x : α) :
    vitaliSmoothening v ϕ x = Filter.limUnder (v.filterAt x) (fun a ↦ ⨍ y in a, ϕ y ∂μ) := by
  rfl

/-- The domain of convergence of the Vitali-family smoothening of `ϕ`, consisting of all points
`x` at which the set averages `⨍ y in a, ϕ y ∂μ` converge along `v.filterAt x` and the sets `a`
eventually have positive finite measure with `ϕ` integrable on `a`. -/
def vitaliSmootheningDomain (ϕ : α → E) : Set α :=
  {x | (∃ c : E, Filter.Tendsto (fun a ↦ ⨍ y in a, ϕ y ∂μ) (v.filterAt x) (𝓝 c)) ∧
    ∀ᶠ a in v.filterAt x, 0 < μ a ∧ μ a < ∞ ∧ IntegrableOn ϕ a μ}

/-- Definitional unfolding lemma for `vitaliSmootheningDomain`. -/
theorem vitaliSmootheningDomain_def (ϕ : α → E) :
    vitaliSmootheningDomain v ϕ =
      {x | (∃ c : E, Filter.Tendsto (fun a ↦ ⨍ y in a, ϕ y ∂μ) (v.filterAt x) (𝓝 c)) ∧
        ∀ᶠ a in v.filterAt x, 0 < μ a ∧ μ a < ∞ ∧ IntegrableOn ϕ a μ} := by
  rfl

@[simp, grind =]
theorem mem_vitaliSmootheningDomain_iff {ϕ : α → E} {x : α} :
    x ∈ vitaliSmootheningDomain v ϕ ↔
      (∃ c : E, Filter.Tendsto (fun a ↦ ⨍ y in a, ϕ y ∂μ) (v.filterAt x) (𝓝 c)) ∧
        ∀ᶠ a in v.filterAt x, 0 < μ a ∧ μ a < ∞ ∧ IntegrableOn ϕ a μ := by
  rfl

/-- If the set averages of `ϕ` along `v.filterAt x` converge to `c` and the sets in `v.filterAt x`
eventually have positive finite measure with `ϕ` integrable on them, then `x` lies in
`vitaliSmootheningDomain v ϕ` and `vitaliSmoothening v ϕ x = c`. -/
theorem vitaliSmoothening_eq_of_tendsto {ϕ : α → E} {x : α} {c : E}
    (hc : Filter.Tendsto (fun a ↦ ⨍ y in a, ϕ y ∂μ) (v.filterAt x) (𝓝 c))
    (hgood : ∀ᶠ a in v.filterAt x, 0 < μ a ∧ μ a < ∞ ∧ IntegrableOn ϕ a μ) :
    x ∈ vitaliSmootheningDomain v ϕ ∧ vitaliSmoothening v ϕ x = c :=
  ⟨⟨⟨c, hc⟩, hgood⟩, by rw [vitaliSmoothening_def]; exact hc.limUnder_eq⟩

/-- At any point `x` in `vitaliSmootheningDomain v ϕ`, the set averages of `ϕ` along
`v.filterAt x` converge to `vitaliSmoothening v ϕ x`. -/
theorem tendsto_setAverage_vitaliSmoothening {ϕ : α → E} {x : α}
    (hx : x ∈ vitaliSmootheningDomain v ϕ) :
    Filter.Tendsto (fun a ↦ ⨍ y in a, ϕ y ∂μ) (v.filterAt x) (𝓝 (vitaliSmoothening v ϕ x)) := by
  rcases hx.1 with ⟨c, hc⟩
  simpa only [vitaliSmoothening_def, hc.limUnder_eq] using hc

/-- If `ϕ₁ =ᵐ[μ] ϕ₂`, then their Vitali-family smoothenings agree everywhere. -/
theorem vitaliSmoothening_congr_ae {ϕ₁ ϕ₂ : α → E} (h : ϕ₁ =ᵐ[μ] ϕ₂) :
    vitaliSmoothening v ϕ₁ = vitaliSmoothening v ϕ₂ := by
  ext x
  simp only [vitaliSmoothening_def]
  congr 1
  ext a
  exact average_congr (ae_restrict_of_ae h)

/-- If `ϕ₁ =ᵐ[μ] ϕ₂`, then their Vitali-family smoothening domains coincide. -/
theorem vitaliSmootheningDomain_congr_ae {ϕ₁ ϕ₂ : α → E} (h : ϕ₁ =ᵐ[μ] ϕ₂) :
    vitaliSmootheningDomain v ϕ₁ = vitaliSmootheningDomain v ϕ₂ := by
  ext x
  have havg : (fun a ↦ ⨍ y in a, ϕ₁ y ∂μ) = (fun a ↦ ⨍ y in a, ϕ₂ y ∂μ) := by
    ext a
    exact average_congr (ae_restrict_of_ae h)
  have hint (a : Set α) : IntegrableOn ϕ₁ a μ ↔ IntegrableOn ϕ₂ a μ :=
    integrable_congr (ae_restrict_of_ae h)
  simp only [mem_vitaliSmootheningDomain_iff, havg, hint]

/-- At a Vitali–Lebesgue point of `ϕ` with values in a Banach space, the set averages converge to
`ϕ x`, so `x ∈ vitaliSmootheningDomain v ϕ` and `vitaliSmoothening v ϕ x = ϕ x`. -/
theorem vitaliSmoothening_eq_of_mem_vitaliLebesgueSet [CompleteSpace E] {ϕ : α → E} {x : α}
    (hx : x ∈ vitaliLebesgueSet v ϕ) :
    x ∈ vitaliSmootheningDomain v ϕ ∧ vitaliSmoothening v ϕ x = ϕ x := by
  refine vitaliSmoothening_eq_of_tendsto v ?_ hx.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hx.1
  filter_upwards [hx.2] with a ⟨ha, h'a, h''a⟩
  nth_rw 1 [← setAverage_const ha.ne' h'a.ne (ϕ x)]
  simp_rw [setAverage_eq']
  rw [← integral_sub]
  · exact norm_integral_le_integral_norm _
  · exact (integrable_inv_smul_measure ha.ne' h'a.ne).2 h''a
  · exact (integrable_inv_smul_measure ha.ne' h'a.ne).2 (integrableOn_const h'a.ne)

/-- The Vitali–Lebesgue set of any Banach-space-valued function `ϕ : α → E` is contained in its
smoothening domain. -/
theorem vitaliLebesgueSet_subset_vitaliSmootheningDomain [CompleteSpace E] (ϕ : α → E) :
    vitaliLebesgueSet v ϕ ⊆ vitaliSmootheningDomain v ϕ :=
  fun _ hx ↦ (vitaliSmoothening_eq_of_mem_vitaliLebesgueSet v hx).1

/-- On the Vitali–Lebesgue set of a Banach-space-valued function `ϕ`, `vitaliSmoothening v ϕ`
agrees with `ϕ`. -/
theorem vitaliSmoothening_eq_self_of_mem_vitaliLebesgueSet [CompleteSpace E] {ϕ : α → E} {x : α}
    (hx : x ∈ vitaliLebesgueSet v ϕ) : vitaliSmoothening v ϕ x = ϕ x :=
  (vitaliSmoothening_eq_of_mem_vitaliLebesgueSet v hx).2

/-- The Vitali-family smoothening of a locally integrable function into a Banach space agrees with
the function `μ`-almost everywhere. -/
theorem vitaliSmoothening_ae_eq [SecondCountableTopology α] [BorelSpace α]
    [IsLocallyFiniteMeasure μ] [CompleteSpace E] {ϕ : α → E} (hϕ : LocallyIntegrable ϕ μ) :
    vitaliSmoothening v ϕ =ᵐ[μ] ϕ := by
  have hmem : ∀ᵐ x ∂μ, x ∈ vitaliLebesgueSet v ϕ :=
    ae_iff.mpr (measure_compl_vitaliLebesgueSet_eq_zero v hϕ)
  filter_upwards [hmem] with x hx
  exact vitaliSmoothening_eq_self_of_mem_vitaliLebesgueSet v hx

/-- For a locally finite open-positive measure, any point admitting a neighborhood on which a
Banach-space-valued locally integrable function `ϕ` is continuous lies in `vitaliLebesgueSet v ϕ`,
and its Vitali-family smoothening equals `ϕ x`. -/
theorem mem_vitaliLebesgueSet_of_continuousOn_nhds [IsLocallyFiniteMeasure μ] [IsOpenPosMeasure μ]
    [CompleteSpace E] {ϕ : α → E} (hϕ : LocallyIntegrable ϕ μ) {x : α}
    (hcont : ∃ V ∈ 𝓝 x, ContinuousOn ϕ V) :
    x ∈ vitaliLebesgueSet v ϕ ∧ vitaliSmoothening v ϕ x = ϕ x := by
  rcases hcont with ⟨V, hV, hcontV⟩
  have hx : x ∈ vitaliLebesgueSet v ϕ :=
    mem_vitaliLebesgueSet_of_continuousAt_of_isOpenPosMeasure v hϕ (hcontV.continuousAt hV)
  exact ⟨hx, vitaliSmoothening_eq_self_of_mem_vitaliLebesgueSet v hx⟩

/-- Additivity of Vitali-family smoothening on the common smoothening domain. -/
theorem vitaliSmoothening_add {ϕ₁ ϕ₂ : α → E} {x : α}
    (hx₁ : x ∈ vitaliSmootheningDomain v ϕ₁) (hx₂ : x ∈ vitaliSmootheningDomain v ϕ₂) :
    x ∈ vitaliSmootheningDomain v (ϕ₁ + ϕ₂) ∧
      vitaliSmoothening v (ϕ₁ + ϕ₂) x = vitaliSmoothening v ϕ₁ x + vitaliSmoothening v ϕ₂ x := by
  refine vitaliSmoothening_eq_of_tendsto v ?_ ?_
  · have hsum := (tendsto_setAverage_vitaliSmoothening v hx₁).add
      (tendsto_setAverage_vitaliSmoothening v hx₂)
    refine hsum.congr' ?_
    filter_upwards [hx₁.2, hx₂.2] with a ha₁ ha₂
    exact (setAverage_add ha₁.2.2 ha₂.2.2).symm
  · filter_upwards [hx₁.2, hx₂.2] with a ha₁ ha₂
    exact ⟨ha₁.1, ha₁.2.1, ha₁.2.2.add ha₂.2.2⟩

/-- Scalar multiplication compatibility of Vitali-family smoothening on its domain. -/
theorem vitaliSmoothening_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    (c : 𝕜) {ϕ : α → E} {x : α} (hx : x ∈ vitaliSmootheningDomain v ϕ) :
    x ∈ vitaliSmootheningDomain v (fun y ↦ c • ϕ y) ∧
      vitaliSmoothening v (fun y ↦ c • ϕ y) x = c • vitaliSmoothening v ϕ x := by
  refine vitaliSmoothening_eq_of_tendsto v ?_ ?_
  · have hsmul := (tendsto_setAverage_vitaliSmoothening v hx).const_smul c
    refine hsmul.congr fun a ↦ ?_
    exact (average_const_smul (μ.restrict a) c ϕ).symm
  · filter_upwards [hx.2] with a ha
    exact ⟨ha.1, ha.2.1, ha.2.2.smul c⟩

end VitaliSmoothening

section VitaliSmootheningStar

variable {α 𝕜 : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α}
  (v : VitaliFamily μ) [RCLike 𝕜]

/-- Conjugation/star compatibility of Vitali-family smoothening for scalar-valued functions. -/
theorem vitaliSmoothening_star {ϕ : α → 𝕜} {x : α} (hx : x ∈ vitaliSmootheningDomain v ϕ) :
    x ∈ vitaliSmootheningDomain v (fun y ↦ star (ϕ y)) ∧
      vitaliSmoothening v (fun y ↦ star (ϕ y)) x = star (vitaliSmoothening v ϕ x) := by
  refine vitaliSmoothening_eq_of_tendsto v ?_ ?_
  · have hstar := (continuous_star.tendsto _).comp (tendsto_setAverage_vitaliSmoothening v hx)
    refine hstar.congr fun a ↦ ?_
    simp only [Function.comp_apply, RCLike.star_def, average_eq', integral_conj]
  · filter_upwards [hx.2] with a ha
    refine ⟨ha.1, ha.2.1, ?_⟩
    change Integrable (fun y ↦ star (ϕ y)) (μ.restrict a)
    simpa [RCLike.star_def] using
      (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.integrable_comp ha.2.2

end VitaliSmootheningStar

/-! ### Strict inclusion via the complex Heaviside step function on `ℝ` -/

section Heaviside

/-- The complex-valued Heaviside step function on `ℝ`, equal to `1` on `[0, ∞)` and `0` on
`(-∞, 0)`. -/
def heavisideComplex (x : ℝ) : ℂ :=
  if 0 ≤ x then 1 else 0

/-- Definitional unfolding lemma for `heavisideComplex`. -/
theorem heavisideComplex_def (x : ℝ) : heavisideComplex x = if 0 ≤ x then 1 else 0 := by
  rfl

@[simp, grind =]
theorem heavisideComplex_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heavisideComplex x = 1 := by
  rw [heavisideComplex_def, ite_eq_left hx]

@[simp, grind =]
theorem heavisideComplex_of_neg {x : ℝ} (hx : x < 0) : heavisideComplex x = 0 := by
  rw [heavisideComplex_def, ite_eq_right (not_le.mpr hx)]

/-- The complex Heaviside step function is locally integrable with respect to Lebesgue measure on
`ℝ`. -/
theorem locallyIntegrable_heavisideComplex : LocallyIntegrable heavisideComplex volume := by
  have hind : heavisideComplex = (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℂ)) := by
    ext x
    by_cases hx : 0 ≤ x <;> simp [heavisideComplex_def, hx]
  rw [hind]
  exact (locallyIntegrable_const (1 : ℂ)).indicator measurableSet_Ici

private theorem setIntegral_heavisideComplex_Icc {r : ℝ} (hr : 0 < r) :
    ∫ y in Icc (-r) r, heavisideComplex y ∂volume = (r : ℂ) := by
  have hsplit : Icc (-r) r = Ico (-r) 0 ∪ Icc 0 r := by
    ext x
    simp only [mem_Icc, mem_union, mem_Ico]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_or_ge x 0 with hx | hx
      · exact Or.inl ⟨h1, hx⟩
      · exact Or.inr ⟨hx, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2.le.trans hr.le⟩
      · exact ⟨(neg_nonpos.mpr hr.le).trans h1, h2⟩
  have hdisj : Disjoint (Ico (-r) 0) (Icc 0 r) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
  have hint1 : IntegrableOn heavisideComplex (Ico (-r) 0) volume :=
    (locallyIntegrable_heavisideComplex.integrableOn_isCompact isCompact_Icc).mono_set
      Ico_subset_Icc_self
  have hint2 : IntegrableOn heavisideComplex (Icc 0 r) volume :=
    locallyIntegrable_heavisideComplex.integrableOn_isCompact isCompact_Icc
  rw [hsplit, setIntegral_union hdisj measurableSet_Icc hint1 hint2]
  have hzero : ∫ y in Ico (-r) 0, heavisideComplex y ∂volume = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ico fun y hy ↦ heavisideComplex_of_neg hy.2,
      integral_zero]
  have hone : ∫ y in Icc 0 r, heavisideComplex y ∂volume = (r : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Icc fun y hy ↦ heavisideComplex_of_nonneg hy.1,
      setIntegral_const, Complex.real_smul, mul_one, measureReal_def, Real.volume_Icc, sub_zero,
      ENNReal.toReal_ofReal hr.le]
  rw [hzero, zero_add, hone]

private theorem setAverage_heavisideComplex_closedBall_zero {r : ℝ} (hr : 0 < r) :
    (⨍ y in closedBall (0 : ℝ) r, heavisideComplex y ∂volume) = (2 : ℂ)⁻¹ := by
  have hball : closedBall (0 : ℝ) r = Icc (-r) r := by
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add]
  rw [hball, setAverage_eq, setIntegral_heavisideComplex_Icc hr, measureReal_def, Real.volume_Icc,
    sub_neg_eq_add, ENNReal.toReal_ofReal (by linarith : 0 ≤ r + r), Complex.real_smul]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  push_cast
  field_simp [hr']
  ring

/-- Along the Besicovitch Vitali family on `(ℝ, volume)`, the set averages of `heavisideComplex`
at `0` converge to `2⁻¹`. -/
theorem tendsto_setAverage_heavisideComplex_zero :
    Filter.Tendsto (fun a ↦ ⨍ y in a, heavisideComplex y ∂volume)
      ((Besicovitch.vitaliFamily (volume : Measure ℝ)).filterAt 0) (𝓝 ((2 : ℂ)⁻¹)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℝ)).eventually_filterAt_mem_setsAt 0]
    with a ha
  rcases ha with ⟨r, hr, rfl⟩
  exact (setAverage_heavisideComplex_closedBall_zero hr).symm

/-- For a locally finite open-positive measure and a locally integrable function `ϕ`, the sets
along `v.filterAt x` eventually have positive finite measure and `ϕ` is integrable on them. -/
theorem eventually_pos_lt_top_integrableOn_of_locallyIntegrable
    {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α}
    [IsLocallyFiniteMeasure μ] [IsOpenPosMeasure μ] (v : VitaliFamily μ)
    [NormedAddCommGroup E] {ϕ : α → E} (hϕ : LocallyIntegrable ϕ μ) (x : α) :
    ∀ᶠ a in v.filterAt x, 0 < μ a ∧ μ a < ∞ ∧ IntegrableOn ϕ a μ := by
  filter_upwards [v.eventually_filterAt_mem_setsAt x, v.eventually_measure_lt_top x,
    v.eventually_filterAt_integrableOn x hϕ] with a ha hfin hint
  exact ⟨lt_of_lt_of_le (isOpen_interior.measure_pos μ (v.nonempty_interior x a ha))
    (measure_mono interior_subset), hfin, hint⟩

/-- `0` lies in the Besicovitch Vitali smoothening domain of `heavisideComplex`. -/
theorem zero_mem_vitaliSmootheningDomain_heavisideComplex :
    (0 : ℝ) ∈ vitaliSmootheningDomain (Besicovitch.vitaliFamily (volume : Measure ℝ))
      heavisideComplex :=
  (vitaliSmoothening_eq_of_tendsto (Besicovitch.vitaliFamily (volume : Measure ℝ))
    tendsto_setAverage_heavisideComplex_zero
    (eventually_pos_lt_top_integrableOn_of_locallyIntegrable _
      locallyIntegrable_heavisideComplex 0)).1

/-- The Besicovitch Vitali smoothening of `heavisideComplex` at `0` equals `2⁻¹`. -/
theorem vitaliSmoothening_heavisideComplex_zero :
    vitaliSmoothening (Besicovitch.vitaliFamily (volume : Measure ℝ)) heavisideComplex 0 =
      (2 : ℂ)⁻¹ :=
  (vitaliSmoothening_eq_of_tendsto (Besicovitch.vitaliFamily (volume : Measure ℝ))
    tendsto_setAverage_heavisideComplex_zero
    (eventually_pos_lt_top_integrableOn_of_locallyIntegrable _
      locallyIntegrable_heavisideComplex 0)).2

/-- `0` does not belong to the Besicovitch Vitali–Lebesgue set of `heavisideComplex`. -/
theorem zero_notMem_vitaliLebesgueSet_heavisideComplex :
    (0 : ℝ) ∉ vitaliLebesgueSet (Besicovitch.vitaliFamily (volume : Measure ℝ))
      heavisideComplex := by
  intro hmem
  have heq := vitaliSmoothening_eq_self_of_mem_vitaliLebesgueSet
    (Besicovitch.vitaliFamily (volume : Measure ℝ)) hmem
  rw [vitaliSmoothening_heavisideComplex_zero, heavisideComplex_of_nonneg le_rfl] at heq
  have h1 : (2 : ℂ)⁻¹ * 2 = 1 * 2 := congrArg (· * 2) heq
  norm_num at h1

/-- For the complex Heaviside step function on `(ℝ, volume)` with the Besicovitch Vitali family,
the Vitali–Lebesgue set is strictly contained in the Vitali smoothening domain. -/
theorem vitaliLebesgueSet_ssubset_vitaliSmootheningDomain_heavisideComplex :
    vitaliLebesgueSet (Besicovitch.vitaliFamily (volume : Measure ℝ)) heavisideComplex ⊂
      vitaliSmootheningDomain (Besicovitch.vitaliFamily (volume : Measure ℝ)) heavisideComplex := by
  refine ssubset_iff_subset_ne.mpr
    ⟨vitaliLebesgueSet_subset_vitaliSmootheningDomain _ heavisideComplex, ?_⟩
  intro heq
  have h0 : (0 : ℝ) ∈ vitaliLebesgueSet (Besicovitch.vitaliFamily (volume : Measure ℝ))
      heavisideComplex := by
    rw [heq]
    exact zero_mem_vitaliSmootheningDomain_heavisideComplex
  exact zero_notMem_vitaliLebesgueSet_heavisideComplex h0

end Heaviside

/-! ### Group-translation smoothening and product-kernel factorization -/

section GroupSmoothening

variable {G E : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The group-translation smoothening of `ϕ : G → E` at `x` along a sequence of sets
`V : ℕ → Set G`, defined as the limit as `n → ∞` of the set averages over left translates
`(x * ·) '' V n`. -/
def groupSmoothening (μ : Measure G) (V : ℕ → Set G) (ϕ : G → E) (x : G) : E :=
  Filter.limUnder Filter.atTop (fun n ↦ ⨍ y in (x * ·) '' V n, ϕ y ∂μ)

/-- Definitional unfolding lemma for `groupSmoothening`. -/
theorem groupSmoothening_def (μ : Measure G) (V : ℕ → Set G) (ϕ : G → E) (x : G) :
    groupSmoothening μ V ϕ x =
      Filter.limUnder Filter.atTop (fun n ↦ ⨍ y in (x * ·) '' V n, ϕ y ∂μ) := by
  rfl

/-- The convergence domain of `groupSmoothening μ V ϕ`, consisting of all `x : G` for which the
set averages over `(x * ·) '' V n` converge as `n → ∞` and the translates `(x * ·) '' V n`
eventually have positive finite measure with `ϕ` integrable on them. -/
def groupSmootheningDomain (μ : Measure G) (V : ℕ → Set G) (ϕ : G → E) : Set G :=
  {x | (∃ c : E, Filter.Tendsto (fun n ↦ ⨍ y in (x * ·) '' V n, ϕ y ∂μ) Filter.atTop (𝓝 c)) ∧
    ∀ᶠ n in Filter.atTop, 0 < μ ((x * ·) '' V n) ∧ μ ((x * ·) '' V n) < ∞ ∧
      IntegrableOn ϕ ((x * ·) '' V n) μ}

/-- Definitional unfolding lemma for `groupSmootheningDomain`. -/
theorem groupSmootheningDomain_def (μ : Measure G) (V : ℕ → Set G) (ϕ : G → E) :
    groupSmootheningDomain μ V ϕ =
      {x | (∃ c : E, Filter.Tendsto (fun n ↦ ⨍ y in (x * ·) '' V n, ϕ y ∂μ) Filter.atTop (𝓝 c)) ∧
        ∀ᶠ n in Filter.atTop, 0 < μ ((x * ·) '' V n) ∧ μ ((x * ·) '' V n) < ∞ ∧
          IntegrableOn ϕ ((x * ·) '' V n) μ} := by
  rfl

@[simp, grind =]
theorem mem_groupSmootheningDomain_iff {μ : Measure G} {V : ℕ → Set G} {ϕ : G → E} {x : G} :
    x ∈ groupSmootheningDomain μ V ϕ ↔
      (∃ c : E, Filter.Tendsto (fun n ↦ ⨍ y in (x * ·) '' V n, ϕ y ∂μ) Filter.atTop (𝓝 c)) ∧
        ∀ᶠ n in Filter.atTop, 0 < μ ((x * ·) '' V n) ∧ μ ((x * ·) '' V n) < ∞ ∧
          IntegrableOn ϕ ((x * ·) '' V n) μ := by
  rfl

/-- If the left-translate set averages of `ϕ` at `x` converge to `c` and the translates eventually
have positive finite measure with `ϕ` integrable on them, then `x` lies in
`groupSmootheningDomain μ V ϕ` and `groupSmoothening μ V ϕ x = c`. -/
theorem groupSmoothening_eq_of_tendsto {μ : Measure G} {V : ℕ → Set G} {ϕ : G → E} {x : G} {c : E}
    (hc : Filter.Tendsto (fun n ↦ ⨍ y in (x * ·) '' V n, ϕ y ∂μ) Filter.atTop (𝓝 c))
    (hgood : ∀ᶠ n in Filter.atTop, 0 < μ ((x * ·) '' V n) ∧ μ ((x * ·) '' V n) < ∞ ∧
      IntegrableOn ϕ ((x * ·) '' V n) μ) :
    x ∈ groupSmootheningDomain μ V ϕ ∧ groupSmoothening μ V ϕ x = c :=
  ⟨⟨⟨c, hc⟩, hgood⟩, by rw [groupSmoothening_def]; exact hc.limUnder_eq⟩

/-- At any point `x` in `groupSmootheningDomain μ V ϕ`, the left-translate set averages converge
to `groupSmoothening μ V ϕ x`. -/
theorem tendsto_groupSmoothening {μ : Measure G} {V : ℕ → Set G} {ϕ : G → E} {x : G}
    (hx : x ∈ groupSmootheningDomain μ V ϕ) :
    Filter.Tendsto (fun n ↦ ⨍ y in (x * ·) '' V n, ϕ y ∂μ) Filter.atTop
      (𝓝 (groupSmoothening μ V ϕ x)) := by
  rcases hx.1 with ⟨c, hc⟩
  simpa only [groupSmoothening_def, hc.limUnder_eq] using hc

/-- If `ϕ₁ =ᵐ[μ] ϕ₂`, then their group-translation smoothenings agree everywhere. -/
theorem groupSmoothening_congr_ae {μ : Measure G} {V : ℕ → Set G} {ϕ₁ ϕ₂ : G → E}
    (h : ϕ₁ =ᵐ[μ] ϕ₂) : groupSmoothening μ V ϕ₁ = groupSmoothening μ V ϕ₂ := by
  ext x
  simp only [groupSmoothening_def]
  congr 1
  ext n
  exact average_congr (ae_restrict_of_ae h)

/-- If `ϕ₁ =ᵐ[μ] ϕ₂`, then their group-translation smoothening domains coincide. -/
theorem groupSmootheningDomain_congr_ae {μ : Measure G} {V : ℕ → Set G} {ϕ₁ ϕ₂ : G → E}
    (h : ϕ₁ =ᵐ[μ] ϕ₂) : groupSmootheningDomain μ V ϕ₁ = groupSmootheningDomain μ V ϕ₂ := by
  ext x
  have havg : (fun n ↦ ⨍ y in (x * ·) '' V n, ϕ₁ y ∂μ) =
      (fun n ↦ ⨍ y in (x * ·) '' V n, ϕ₂ y ∂μ) := by
    ext n
    exact average_congr (ae_restrict_of_ae h)
  have hint (n : ℕ) :
      IntegrableOn ϕ₁ ((x * ·) '' V n) μ ↔ IntegrableOn ϕ₂ ((x * ·) '' V n) μ :=
    integrable_congr (ae_restrict_of_ae h)
  simp only [mem_groupSmootheningDomain_iff, havg, hint]

/-- Additivity of group-translation smoothening on the common smoothening domain. -/
theorem groupSmoothening_add {μ : Measure G} {V : ℕ → Set G} {ϕ₁ ϕ₂ : G → E} {x : G}
    (hx₁ : x ∈ groupSmootheningDomain μ V ϕ₁) (hx₂ : x ∈ groupSmootheningDomain μ V ϕ₂) :
    x ∈ groupSmootheningDomain μ V (ϕ₁ + ϕ₂) ∧
      groupSmoothening μ V (ϕ₁ + ϕ₂) x = groupSmoothening μ V ϕ₁ x + groupSmoothening μ V ϕ₂ x := by
  refine groupSmoothening_eq_of_tendsto ?_ ?_
  · have hsum := (tendsto_groupSmoothening hx₁).add (tendsto_groupSmoothening hx₂)
    refine hsum.congr' ?_
    filter_upwards [hx₁.2, hx₂.2] with n hn₁ hn₂
    exact (setAverage_add hn₁.2.2 hn₂.2.2).symm
  · filter_upwards [hx₁.2, hx₂.2] with n hn₁ hn₂
    exact ⟨hn₁.1, hn₁.2.1, hn₁.2.2.add hn₂.2.2⟩

/-- Scalar multiplication compatibility of group-translation smoothening. -/
theorem groupSmoothening_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    {μ : Measure G} {V : ℕ → Set G} (c : 𝕜) {ϕ : G → E} {x : G}
    (hx : x ∈ groupSmootheningDomain μ V ϕ) :
    x ∈ groupSmootheningDomain μ V (fun y ↦ c • ϕ y) ∧
      groupSmoothening μ V (fun y ↦ c • ϕ y) x = c • groupSmoothening μ V ϕ x := by
  refine groupSmoothening_eq_of_tendsto ?_ ?_
  · have hsmul := (tendsto_groupSmoothening hx).const_smul c
    refine hsmul.congr fun n ↦ ?_
    exact (average_const_smul (μ.restrict ((x * ·) '' V n)) c ϕ).symm
  · filter_upwards [hx.2] with n hn
    exact ⟨hn.1, hn.2.1, hn.2.2.smul c⟩

/-- Finite-sum compatibility of group-translation smoothening for nonempty index sets. -/
theorem groupSmoothening_sum {ι : Type*} {μ : Measure G} {V : ℕ → Set G} {s : Finset ι}
    (hs : s.Nonempty) {ϕ : ι → G → E} {x : G}
    (hx : ∀ i ∈ s, x ∈ groupSmootheningDomain μ V (ϕ i)) :
    x ∈ groupSmootheningDomain μ V (fun y ↦ ∑ i ∈ s, ϕ i y) ∧
      groupSmoothening μ V (fun y ↦ ∑ i ∈ s, ϕ i y) x =
        ∑ i ∈ s, groupSmoothening μ V (ϕ i) x := by
  obtain ⟨i₀, hi₀⟩ := hs
  have hall : ∀ᶠ n in Filter.atTop,
      ∀ i ∈ s, 0 < μ ((x * ·) '' V n) ∧ μ ((x * ·) '' V n) < ∞ ∧
        IntegrableOn (ϕ i) ((x * ·) '' V n) μ :=
    (Filter.eventually_all_finset s).mpr fun i hi ↦ (hx i hi).2
  refine groupSmoothening_eq_of_tendsto ?_ ?_
  · have hsum : Filter.Tendsto (fun n ↦ ∑ i ∈ s, ⨍ y in (x * ·) '' V n, ϕ i y ∂μ) Filter.atTop
        (𝓝 (∑ i ∈ s, groupSmoothening μ V (ϕ i) x)) :=
      tendsto_finsetSum s fun i hi ↦ tendsto_groupSmoothening (hx i hi)
    refine hsum.congr' ?_
    filter_upwards [hall] with n hn
    have hfun : (fun y ↦ ∑ i ∈ s, ϕ i y) = ∑ i ∈ s, ϕ i := by
      ext y
      simp
    rw [hfun, setAverage_finsetSum fun i hi ↦ (hn i hi).2.2]
  · filter_upwards [hall] with n hn
    refine ⟨(hn i₀ hi₀).1, (hn i₀ hi₀).2.1, ?_⟩
    exact integrable_finsetSum s fun i hi ↦ (hn i hi).2.2

end GroupSmoothening

section GroupSmootheningStar

variable {G 𝕜 : Type*} [Group G] [MeasurableSpace G] [RCLike 𝕜]

/-- Conjugation/star compatibility of group-translation smoothening for scalar-valued functions. -/
theorem groupSmoothening_star {μ : Measure G} {V : ℕ → Set G} {ϕ : G → 𝕜} {x : G}
    (hx : x ∈ groupSmootheningDomain μ V ϕ) :
    x ∈ groupSmootheningDomain μ V (fun y ↦ star (ϕ y)) ∧
      groupSmoothening μ V (fun y ↦ star (ϕ y)) x = star (groupSmoothening μ V ϕ x) := by
  refine groupSmoothening_eq_of_tendsto ?_ ?_
  · have hstar := (continuous_star.tendsto _).comp (tendsto_groupSmoothening hx)
    refine hstar.congr fun n ↦ ?_
    simp only [Function.comp_apply, RCLike.star_def, average_eq', integral_conj]
  · filter_upwards [hx.2] with n hn
    refine ⟨hn.1, hn.2.1, ?_⟩
    change Integrable (fun y ↦ star (ϕ y)) (μ.restrict ((x * ·) '' V n))
    simpa [RCLike.star_def] using
      (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.integrable_comp hn.2.2

end GroupSmootheningStar

/-! ### Product-kernel factorization -/

section ProductFactorization

/-- Set average of a separable product kernel `p ↦ f p.1 * g p.2` over a product set `A ×ˢ B`
with respect to a product of `SFinite` measures factorizes into the product of the individual set
averages. -/
theorem setAverage_prod_mul {α β 𝕜 : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] [RCLike 𝕜]
    {A : Set α} {B : Set β} (f : α → 𝕜) (g : β → 𝕜) :
    (⨍ p in A ×ˢ B, f p.1 * g p.2 ∂(μ.prod ν)) = (⨍ x in A, f x ∂μ) * (⨍ y in B, g y ∂ν) := by
  simp only [setAverage_eq, setIntegral_prod_mul, measureReal_def, Measure.prod_prod,
    ENNReal.toReal_mul, mul_inv, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
  ring

/-- Product-kernel factorization for group-translation smoothening on `G × G` with product measure
`μ.prod μ` and product neighborhoods `fun n ↦ V n ×ˢ V n`. -/
theorem groupSmoothening_prod_mul {G 𝕜 : Type*} [Group G] [MeasurableSpace G]
    {μ : Measure G} [SFinite μ] [RCLike 𝕜] {V : ℕ → Set G} {f g : G → 𝕜} {x y : G}
    (hx : x ∈ groupSmootheningDomain μ V f) (hy : y ∈ groupSmootheningDomain μ V g) :
    (x, y) ∈ groupSmootheningDomain (μ.prod μ) (fun n ↦ V n ×ˢ V n) (fun p ↦ f p.1 * g p.2) ∧
      groupSmoothening (μ.prod μ) (fun n ↦ V n ×ˢ V n) (fun p ↦ f p.1 * g p.2) (x, y) =
        groupSmoothening μ V f x * groupSmoothening μ V g y := by
  have himg (n : ℕ) : ((x, y) * ·) '' (V n ×ˢ V n) = ((x * ·) '' V n) ×ˢ ((y * ·) '' V n) := by
    ext ⟨a, b⟩
    simp only [mem_image, mem_prod, Prod.exists, Prod.mk_mul_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨u, v, ⟨hu, hv⟩, rfl, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
      exact ⟨u, v, ⟨hu, hv⟩, rfl, rfl⟩
  refine groupSmoothening_eq_of_tendsto ?_ ?_
  · have hmul := (tendsto_groupSmoothening hx).mul (tendsto_groupSmoothening hy)
    refine hmul.congr fun n ↦ ?_
    rw [himg n, setAverage_prod_mul]
  · filter_upwards [hx.2, hy.2] with n hnx hny
    rw [himg n, Measure.prod_prod]
    refine ⟨ENNReal.mul_pos hnx.1.ne' hny.1.ne', ENNReal.mul_lt_top hnx.2.1 hny.2.1, ?_⟩
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hnx.2.2.mul_prod hny.2.2

/-- Product-kernel factorization for Vitali-family smoothening with respect to the Besicovitch
Vitali family on `(ℝ × ℝ, volume)` and `(ℝ, volume)`. -/
theorem vitaliSmoothening_besicovitch_prod_mul {𝕜 : Type*} [RCLike 𝕜]
    {f g : ℝ → 𝕜} {x y : ℝ}
    (hx : x ∈ vitaliSmootheningDomain (Besicovitch.vitaliFamily (volume : Measure ℝ)) f)
    (hy : y ∈ vitaliSmootheningDomain (Besicovitch.vitaliFamily (volume : Measure ℝ)) g) :
    (x, y) ∈ vitaliSmootheningDomain (Besicovitch.vitaliFamily (volume : Measure (ℝ × ℝ)))
      (fun p ↦ f p.1 * g p.2) ∧
      vitaliSmoothening (Besicovitch.vitaliFamily (volume : Measure (ℝ × ℝ)))
        (fun p ↦ f p.1 * g p.2) (x, y) =
        vitaliSmoothening (Besicovitch.vitaliFamily (volume : Measure ℝ)) f x *
          vitaliSmoothening (Besicovitch.vitaliFamily (volume : Measure ℝ)) g y := by
  have hrad_le {δ r : ℝ} (hr : 0 < r)
      (hsub : closedBall (x, y) r ⊆ closedBall (x, y) δ) : r ≤ δ := by
    have hmem : (x + r, y) ∈ closedBall (x, y) r := by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr,
        dist_self]
      exact max_le le_rfl hr.le
    have hdist : dist (x + r, y) (x, y) ≤ δ := Metric.mem_closedBall.mp (hsub hmem)
    rw [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hr, dist_self] at hdist
    exact (le_max_left r 0).trans hdist
  refine vitaliSmoothening_eq_of_tendsto _ ?_ ?_
  · have hfx : Filter.Tendsto (fun r : ℝ ↦ ⨍ u in closedBall x r, f u ∂volume) (𝓝[>] 0)
        (𝓝 (vitaliSmoothening (Besicovitch.vitaliFamily (volume : Measure ℝ)) f x)) :=
      (tendsto_setAverage_vitaliSmoothening _ hx).comp
        (Besicovitch.tendsto_filterAt (volume : Measure ℝ) x)
    have hgy : Filter.Tendsto (fun r : ℝ ↦ ⨍ v in closedBall y r, g v ∂volume) (𝓝[>] 0)
        (𝓝 (vitaliSmoothening (Besicovitch.vitaliFamily (volume : Measure ℝ)) g y)) :=
      (tendsto_setAverage_vitaliSmoothening _ hy).comp
        (Besicovitch.tendsto_filterAt (volume : Measure ℝ) y)
    have hprod : Filter.Tendsto
        (fun r : ℝ ↦ (⨍ u in closedBall x r, f u ∂volume) * (⨍ v in closedBall y r, g v ∂volume))
        (𝓝[>] 0)
        (𝓝 (vitaliSmoothening (Besicovitch.vitaliFamily (volume : Measure ℝ)) f x *
          vitaliSmoothening (Besicovitch.vitaliFamily (volume : Measure ℝ)) g y)) :=
      hfx.mul hgy
    rw [Metric.tendsto_nhds] at hprod ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hprod ε hε))
    rw [VitaliFamily.eventually_filterAt_iff]
    refine ⟨δ / 2, half_pos hδ, fun a ha hsub ↦ ?_⟩
    rcases ha with ⟨r, hr, rfl⟩
    have hr_lt : r < δ := lt_of_le_of_lt (hrad_le hr hsub) (half_lt_self hδ)
    have hball : closedBall (x, y) r = closedBall x r ×ˢ closedBall y r :=
      (closedBall_prod_same x y r).symm
    have havg : (⨍ p in closedBall (x, y) r, f p.1 * g p.2 ∂(volume : Measure (ℝ × ℝ))) =
        (⨍ u in closedBall x r, f u ∂volume) * (⨍ v in closedBall y r, g v ∂volume) := by
      rw [hball, Measure.volume_eq_prod, setAverage_prod_mul]
    rw [havg]
    exact hδ_lt (by simpa [Real.dist_eq, abs_of_pos hr] using hr_lt) hr
  · have hgx : ∀ᶠ r : ℝ in 𝓝[>] 0,
        0 < volume (closedBall x r) ∧ volume (closedBall x r) < ∞ ∧
          IntegrableOn f (closedBall x r) volume :=
      (Besicovitch.tendsto_filterAt (volume : Measure ℝ) x).eventually hx.2
    have hgy : ∀ᶠ r : ℝ in 𝓝[>] 0,
        0 < volume (closedBall y r) ∧ volume (closedBall y r) < ∞ ∧
          IntegrableOn g (closedBall y r) volume :=
      (Besicovitch.tendsto_filterAt (volume : Measure ℝ) y).eventually hy.2
    obtain ⟨δ, hδ, hδ_good⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hgx.and hgy))
    rw [VitaliFamily.eventually_filterAt_iff]
    refine ⟨δ / 2, half_pos hδ, fun a ha hsub ↦ ?_⟩
    rcases ha with ⟨r, hr, rfl⟩
    have hr_lt : r < δ := lt_of_le_of_lt (hrad_le hr hsub) (half_lt_self hδ)
    have hboth := hδ_good (by simpa [Real.dist_eq, abs_of_pos hr] using hr_lt) hr
    have hball : closedBall (x, y) r = closedBall x r ×ˢ closedBall y r :=
      (closedBall_prod_same x y r).symm
    dsimp only
    rw [hball, Measure.volume_eq_prod, Measure.prod_prod]
    refine ⟨ENNReal.mul_pos hboth.1.1.ne' hboth.2.1.ne',
      ENNReal.mul_lt_top hboth.1.2.1 hboth.2.2.1, ?_⟩
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hboth.1.2.2.mul_prod hboth.2.2.2

end ProductFactorization

end MeasureTheory
