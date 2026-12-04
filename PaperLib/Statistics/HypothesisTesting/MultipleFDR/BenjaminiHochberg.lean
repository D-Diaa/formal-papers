module

public import PaperLib.Statistics.MultipleTesting.StepUp
public import PaperLib.Statistics.MultipleTesting.BenjaminiHochberg
public import PaperLib.Statistics.MultipleTesting.Bonferroni
public import PaperLib.Statistics.MultipleTesting.PRDS
public import PaperLib.Statistics.MultipleTesting.EValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Bonferroni, Holm, Benjamini--Hochberg, and Benjamini--Yekutieli Procedures

Foundational theory of frequentist multiple hypothesis testing procedures controlling the
familywise error rate (FWER) and the false discovery rate (FDR) over a finite hypothesis index set
`ι` and measurable sample space `𝒳`, proved entirely under standard Lean axioms.

## Main declarations

- **Risk metrics and calibration**: `Statistics.Testing.falseDiscoveryProportion`,
  `Statistics.Testing.falseDiscoveryRate`, `Statistics.Testing.familyWiseErrorRate`,
  `Statistics.Testing.falseDiscoveryRate_le_familyWiseErrorRate`,
  `Statistics.Testing.IsSuperUniformOn`, `Statistics.Testing.IsUniformOn`.
- **Bonferroni and Holm FWER control**: `Statistics.Testing.bonferroniReject`,
  `Statistics.Testing.bonferroni_fwer_le`, `Statistics.Testing.bonferroni_fwer_le_alpha`,
  `Statistics.Testing.holmThreshold`, `Statistics.Testing.holmCount`,
  `Statistics.Testing.holmReject`, `Statistics.Testing.card_holmReject`,
  `Statistics.Testing.bonferroniReject_subset_holmReject`, `Statistics.Testing.holm_fwer_le`.
- **Benjamini--Hochberg FDR control**: `Statistics.Testing.benjaminiHochbergReject`,
  `Statistics.Testing.holmReject_subset_benjaminiHochbergReject`,
  `Statistics.Testing.benjamini_hochberg_fdr_eq`,
  `Statistics.Testing.benjamini_hochberg_fdr_eq_of_iIndepFun`,
  `Statistics.Testing.benjamini_hochberg_fdr_le_of_indep`,
  `Statistics.Testing.benjamini_hochberg_fdr_le_of_prds`.
- **Benjamini--Yekutieli arbitrary-dependence FDR control**: `Statistics.Testing.harmonicFactor`,
  `Statistics.Testing.harmonicFactor_le_one_add_log`,
  `Statistics.Testing.benjaminiYekutieliReject`, `Statistics.Testing.benjamini_yekutieli_fdr_le`,
  `Statistics.Testing.benjamini_yekutieli_fdr_le_alpha`.
- **Witnesses**: `Statistics.Testing.bonferroni_ssubset_holm_fin_three`,
  `Statistics.Testing.holm_ssubset_benjaminiHochberg_fin_three`,
  `Statistics.Testing.not_strict_chain_fin_three`,
  `Statistics.Testing.strict_chain_separation_fin_four`,
  `Statistics.Testing.bhUniformWitness_isUniformOn`,
  `Statistics.Testing.bhUniformWitness_falseDiscoveryRate_eq`,
  `Statistics.Testing.byAntitoneWitness_not_isPRDSOn_and_fdr_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Finset

namespace Statistics.Testing

/-! ### Private helpers -/

private theorem measurable_of_finset_domain {ι β : Type*} [Finite ι] [MeasurableSpace β]
    (f : Finset ι → β) : Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private theorem card_div_card_mul_le {ι : Type*} [Fintype ι] (H₀ : Finset ι) {α : ℝ}
    (hα : 0 ≤ α) : (#H₀ : ℝ) / (Fintype.card ι : ℝ) * α ≤ α := by
  by_cases hι : IsEmpty ι
  · simp [Finset.eq_empty_of_isEmpty H₀, hα]
  · exact mul_le_of_le_one_left hα
      (div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ H₀)) (Nat.cast_nonneg _))

private theorem measurable_filter_le {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    (c : ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ @Finset.filter ι (fun i ↦ P i x ≤ c) (Classical.decPred _) Finset.univ := by
  classical
  have hsingle (S : Finset ι) : MeasurableSet {x : 𝒳 |
      @Finset.filter ι (fun i ↦ P i x ≤ c) (Classical.decPred _) Finset.univ = S} := by
    have heq : {x : 𝒳 | @Finset.filter ι (fun i ↦ P i x ≤ c) (Classical.decPred _) Finset.univ =
        S} = ⋂ i : ι, if i ∈ S then {x | P i x ≤ c} else {x | ¬ P i x ≤ c} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun h i ↦ by
          split_ifs with hi <;> [exact (h i).mpr hi; exact fun hle ↦ hi ((h i).mp hle)],
        fun h i ↦ by
          have hi := h i; split_ifs at hi with his
          · exact ⟨fun _ ↦ his, fun _ ↦ hi⟩
          · exact ⟨fun hle ↦ absurd hle hi, fun hm ↦ absurd hm his⟩⟩
    exact heq ▸ MeasurableSet.iInter fun i ↦ by
      split_ifs <;> [exact measurableSet_le (hP i) measurable_const;
        exact (measurableSet_le (hP i) measurable_const).compl]
  intro s _
  have hpre : (fun x ↦ @Finset.filter ι (fun i ↦ P i x ≤ c) (Classical.decPred _) Finset.univ) ⁻¹'
      s = ⋃ S ∈ s, {x : 𝒳 |
        @Finset.filter ι (fun i ↦ P i x ≤ c) (Classical.decPred _) Finset.univ = S} := by
    ext x; simp
  exact hpre ▸ Set.Finite.measurableSet_biUnion (Set.toFinite s) fun S _ ↦ hsingle S

private theorem abel_sum_inv_diff (F : ℕ → ℝ) (hF0 : F 0 = 0) :
    ∀ {m : ℕ}, 1 ≤ m →
      ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) * (F j - F (j - 1)) = F m / (m : ℝ) +
        ∑ j ∈ Finset.Icc 1 (m - 1), F j * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [hF0]
  | succ m hm ih =>
    have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), ih]; simp only [Nat.add_sub_cancel]
    rw [h2, Finset.sum_insert (by simp; omega)]; ring

/-! ### Section 1: Multiple testing risk metrics and `p`-value calibration -/

section RiskMetrics

variable {ι 𝒳 : Type*} [MeasurableSpace 𝒳]

/-- False discovery proportion (`FDP`) of `R` relative to `H₀`: `#(R ∩ H₀) / max #R 1`. -/
def falseDiscoveryProportion [DecidableEq ι] (H₀ R : Finset ι) : ℝ :=
  (#(R ∩ H₀) : ℝ) / max (#R : ℝ) 1

/-- Definitional formula for `falseDiscoveryProportion`. -/
theorem falseDiscoveryProportion_def [DecidableEq ι] (H₀ R : Finset ι) :
    falseDiscoveryProportion H₀ R = (#(R ∩ H₀) : ℝ) / max (#R : ℝ) 1 := by rfl

/-- The empty rejection set has false discovery proportion `0`. -/
@[simp] theorem falseDiscoveryProportion_empty [DecidableEq ι] (H₀ : Finset ι) :
    falseDiscoveryProportion H₀ ∅ = 0 := by simp [falseDiscoveryProportion_def]

/-- The false discovery proportion is nonnegative. -/
theorem falseDiscoveryProportion_nonneg [DecidableEq ι] (H₀ R : Finset ι) :
    0 ≤ falseDiscoveryProportion H₀ R := by rw [falseDiscoveryProportion_def]; positivity

/-- The false discovery proportion is at most `1`. -/
theorem falseDiscoveryProportion_le_one [DecidableEq ι] (H₀ R : Finset ι) :
    falseDiscoveryProportion H₀ R ≤ 1 := by
  rw [falseDiscoveryProportion_def]
  exact div_le_one_of_le₀
    ((Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_left)).trans (le_max_left _ _))
    (by positivity)

/-- On a nonempty rejection set `R`, `falseDiscoveryProportion H₀ R = #(R ∩ H₀) / #R`. -/
theorem falseDiscoveryProportion_eq_div_card [DecidableEq ι] (H₀ : Finset ι) {R : Finset ι}
    (hR : R.Nonempty) : falseDiscoveryProportion H₀ R = (#(R ∩ H₀) : ℝ) / (#R : ℝ) := by
  rw [falseDiscoveryProportion_def, max_eq_left]; exact_mod_cast Finset.Nonempty.card_pos hR

/-- Bridge between `falseDiscoveryProportion` and `Statistics.fdp`. -/
theorem falseDiscoveryProportion_eq_fdp [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (R : Finset ι) :
    falseDiscoveryProportion (PaperLib.Statistics.trueNulls H μ) R = Statistics.fdp H μ R := by
  rw [falseDiscoveryProportion_def, Statistics.fdp_def, PaperLib.Statistics.falseDiscoveries_def]

/-- False discovery rate (`FDR`) of `R : 𝒳 → Finset ι` under `μ` and `H₀`. -/
def falseDiscoveryRate [DecidableEq ι] (μ : Measure 𝒳) (H₀ : Finset ι) (R : 𝒳 → Finset ι) : ℝ :=
  ∫ x, falseDiscoveryProportion H₀ (R x) ∂μ

/-- Definitional formula for `falseDiscoveryRate`. -/
theorem falseDiscoveryRate_def [DecidableEq ι] (μ : Measure 𝒳) (H₀ : Finset ι)
    (R : 𝒳 → Finset ι) :
    falseDiscoveryRate μ H₀ R = ∫ x, falseDiscoveryProportion H₀ (R x) ∂μ := by rfl

/-- The identically empty rejection rule has false discovery rate `0`. -/
@[simp] theorem falseDiscoveryRate_empty [DecidableEq ι] (μ : Measure 𝒳) (H₀ : Finset ι) :
    falseDiscoveryRate μ H₀ (fun _ ↦ ∅) = 0 := by simp [falseDiscoveryRate_def]

/-- The false discovery rate is nonnegative. -/
theorem falseDiscoveryRate_nonneg [DecidableEq ι] (μ : Measure 𝒳) (H₀ : Finset ι)
    (R : 𝒳 → Finset ι) : 0 ≤ falseDiscoveryRate μ H₀ R :=
  falseDiscoveryRate_def μ H₀ R ▸ integral_nonneg fun x ↦ falseDiscoveryProportion_nonneg H₀ (R x)

/-- Under a probability measure, the false discovery rate is at most `1`. -/
theorem falseDiscoveryRate_le_one [DecidableEq ι] (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (H₀ : Finset ι) (R : 𝒳 → Finset ι) : falseDiscoveryRate μ H₀ R ≤ 1 := by
  rw [falseDiscoveryRate_def]
  by_cases hInt : Integrable (fun x ↦ falseDiscoveryProportion H₀ (R x)) μ
  · exact (integral_mono hInt (integrable_const 1)
      fun x ↦ falseDiscoveryProportion_le_one H₀ (R x)).trans_eq (by simp)
  · rw [integral_undef hInt]; norm_num

/-- Bridge between `falseDiscoveryRate` and `Statistics.fdr`. -/
theorem falseDiscoveryRate_eq_fdr [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (R : 𝒳 → Finset ι) :
    falseDiscoveryRate μ (PaperLib.Statistics.trueNulls H μ) R = Statistics.fdr H μ R := by
  rw [falseDiscoveryRate_def, Statistics.fdr_def]; simp_rw [falseDiscoveryProportion_eq_fdp]

/-- Familywise error rate (`FWER`) of `R : 𝒳 → Finset ι` under `μ` and `H₀`. -/
def familyWiseErrorRate [DecidableEq ι] (μ : Measure 𝒳) (H₀ : Finset ι) (R : 𝒳 → Finset ι) : ℝ :=
  μ.real {x | (R x ∩ H₀).Nonempty}

/-- Definitional formula for `familyWiseErrorRate`. -/
theorem familyWiseErrorRate_def [DecidableEq ι] (μ : Measure 𝒳) (H₀ : Finset ι)
    (R : 𝒳 → Finset ι) :
    familyWiseErrorRate μ H₀ R = μ.real {x | (R x ∩ H₀).Nonempty} := by rfl

/-- The identically empty rejection rule has familywise error rate `0`. -/
@[simp] theorem familyWiseErrorRate_empty [DecidableEq ι] (μ : Measure 𝒳) (H₀ : Finset ι) :
    familyWiseErrorRate μ H₀ (fun _ ↦ ∅) = 0 := by simp [familyWiseErrorRate_def]

/-- The familywise error rate is nonnegative. -/
theorem familyWiseErrorRate_nonneg [DecidableEq ι] (μ : Measure 𝒳) (H₀ : Finset ι)
    (R : 𝒳 → Finset ι) : 0 ≤ familyWiseErrorRate μ H₀ R := by
  rw [familyWiseErrorRate_def]; exact measureReal_nonneg

/-- Under a probability measure, the familywise error rate is at most `1`. -/
theorem familyWiseErrorRate_le_one [DecidableEq ι] (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (H₀ : Finset ι) (R : 𝒳 → Finset ι) : familyWiseErrorRate μ H₀ R ≤ 1 := by
  rw [familyWiseErrorRate_def]; simp

/-- Pointwise inclusion of rejection sets implies monotonicity of `familyWiseErrorRate`. -/
theorem familyWiseErrorRate_mono [DecidableEq ι] (μ : Measure 𝒳) [IsFiniteMeasure μ]
    (H₀ : Finset ι) {R₁ R₂ : 𝒳 → Finset ι} (hsub : ∀ x, R₁ x ⊆ R₂ x) :
    familyWiseErrorRate μ H₀ R₁ ≤ familyWiseErrorRate μ H₀ R₂ := by
  rw [familyWiseErrorRate_def, familyWiseErrorRate_def]
  exact measureReal_mono fun x hx ↦ hx.mono (Finset.inter_subset_inter_right (hsub x))

/-- Bridge between `familyWiseErrorRate` and `Statistics.fwer`. -/
theorem familyWiseErrorRate_eq_fwer [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (R : 𝒳 → Finset ι) :
    familyWiseErrorRate μ (PaperLib.Statistics.trueNulls H μ) R = Statistics.fwer H μ R := by
  rw [familyWiseErrorRate_def, Statistics.fwer_def]

/-- For a measurable rejection rule on a finite index set and finite measure space,
`falseDiscoveryRate ≤ familyWiseErrorRate`. -/
theorem falseDiscoveryRate_le_familyWiseErrorRate [Finite ι] [DecidableEq ι]
    (μ : Measure 𝒳) [IsFiniteMeasure μ] (H₀ : Finset ι) {R : 𝒳 → Finset ι} (hR : Measurable R) :
    falseDiscoveryRate μ H₀ R ≤ familyWiseErrorRate μ H₀ R := by
  let A : Set 𝒳 := {x | (R x ∩ H₀).Nonempty}
  have hA : MeasurableSet A := by
    have hset : A = (fun x ↦ decide (R x ∩ H₀).Nonempty) ⁻¹' {true} := by ext x; simp [A]
    exact hset ▸ ((measurable_of_finset_domain fun S ↦ decide (S ∩ H₀).Nonempty).comp hR)
      (measurableSet_singleton true)
  have hfdp_int : Integrable (fun x ↦ falseDiscoveryProportion H₀ (R x)) μ :=
    Integrable.of_bound
      ((measurable_of_finset_domain (falseDiscoveryProportion H₀)).comp hR).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (falseDiscoveryProportion_nonneg H₀ (R x))]
        exact falseDiscoveryProportion_le_one H₀ (R x))
  rw [falseDiscoveryRate_def, familyWiseErrorRate_def]
  calc ∫ x, falseDiscoveryProportion H₀ (R x) ∂μ
      ≤ ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
        integral_mono hfdp_int ((integrable_const 1).indicator hA) fun x ↦ by
          by_cases hx : x ∈ A
          · simpa [hx] using falseDiscoveryProportion_le_one H₀ (R x)
          · simp [hx, falseDiscoveryProportion_def, Finset.not_nonempty_iff_eq_empty.mp hx]
    _ = μ.real A := by rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

/-- Super-uniformity of null `p`-values `P` on `H₀`: `μ.real {x | P i x ≤ t} ≤ t` on `[0, 1]`. -/
def IsSuperUniformOn (μ : Measure 𝒳) (H₀ : Finset ι) (P : ι → 𝒳 → ℝ) : Prop :=
  ∀ i ∈ H₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ t} ≤ t

/-- Definitional equality for `IsSuperUniformOn`. -/
theorem isSuperUniformOn_def (μ : Measure 𝒳) (H₀ : Finset ι) (P : ι → 𝒳 → ℝ) :
    IsSuperUniformOn μ H₀ P =
      ∀ i ∈ H₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ t} ≤ t := by rfl

/-- Characterization of `IsSuperUniformOn`. -/
theorem isSuperUniformOn_iff (μ : Measure 𝒳) (H₀ : Finset ι) (P : ι → 𝒳 → ℝ) :
    IsSuperUniformOn μ H₀ P ↔
      ∀ i ∈ H₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ t} ≤ t := by rfl

/-- Super-uniformity is inherited by subsets of the null set. -/
theorem IsSuperUniformOn.mono {μ : Measure 𝒳} {H₀' H₀ : Finset ι} {P : ι → 𝒳 → ℝ}
    (hsub : H₀' ⊆ H₀) (h : IsSuperUniformOn μ H₀ P) : IsSuperUniformOn μ H₀' P :=
  fun i hi ↦ h i (hsub hi)

/-- Exact uniformity of null `p`-values `P` on `H₀`: `μ.real {x | P i x ≤ t} = t` on `[0, 1]`. -/
def IsUniformOn (μ : Measure 𝒳) (H₀ : Finset ι) (P : ι → 𝒳 → ℝ) : Prop :=
  ∀ i ∈ H₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ t} = t

/-- Definitional equality for `IsUniformOn`. -/
theorem isUniformOn_def (μ : Measure 𝒳) (H₀ : Finset ι) (P : ι → 𝒳 → ℝ) :
    IsUniformOn μ H₀ P =
      ∀ i ∈ H₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ t} = t := by rfl

/-- Characterization of `IsUniformOn`. -/
theorem isUniformOn_iff (μ : Measure 𝒳) (H₀ : Finset ι) (P : ι → 𝒳 → ℝ) :
    IsUniformOn μ H₀ P ↔
      ∀ i ∈ H₀, ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ t} = t := by rfl

/-- Uniform null `p`-values are super-uniform. -/
theorem IsUniformOn.isSuperUniformOn {μ : Measure 𝒳} {H₀ : Finset ι} {P : ι → 𝒳 → ℝ}
    (h : IsUniformOn μ H₀ P) : IsSuperUniformOn μ H₀ P := fun i hi t ht ↦ (h i hi t ht).le

end RiskMetrics

/-! ### Section 2: Bonferroni and Holm step-down FWER control under arbitrary dependence -/

section BonferroniHolm

variable {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]

/-- The Bonferroni rejection set at level `α`, bridging to
`Statistics.bonferroniRejectionSet`. -/
def bonferroniReject (α : ℝ) (p : ι → ℝ) : Finset ι :=
  Statistics.bonferroniRejectionSet α p

/-- Definitional formula for `bonferroniReject`. -/
theorem bonferroniReject_def (α : ℝ) (p : ι → ℝ) :
    bonferroniReject α p = Statistics.bonferroniRejectionSet α p := by rfl

/-- Membership characterization for `bonferroniReject`. -/
@[simp]
theorem mem_bonferroniReject_iff (α : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ bonferroniReject α p ↔ p i ≤ α / (Fintype.card ι : ℝ) := by
  rw [bonferroniReject_def, Statistics.mem_bonferroniRejectionSet_iff,
    Statistics.bonferroniThreshold_def]

/-- Monotonicity of `bonferroniReject` in the nominal level `α`. -/
theorem bonferroniReject_mono_level {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (p : ι → ℝ) :
    bonferroniReject α₁ p ⊆ bonferroniReject α₂ p :=
  Statistics.bonferroniRejectionSet_mono_level hα p

/-- Antitonicity of `bonferroniReject` in the `p`-value vector. -/
theorem bonferroniReject_anti_pvalues (α : ℝ) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) :
    bonferroniReject α q ⊆ bonferroniReject α p :=
  Statistics.bonferroniRejectionSet_anti_pvalues α hpq

/-- Measurability of the Bonferroni rejection rule for measurable `p`-values. -/
theorem measurable_bonferroniReject (α : ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ bonferroniReject α (fun i ↦ P i x) :=
  Statistics.measurable_bonferroniRejectionSet α hP

/-- **Bonferroni FWER bound under arbitrary dependence**: for any measure `μ`,
`α ∈ [0, 1]`, and super-uniform null `p`-values `P` on `H₀`, `FWER ≤ (#H₀ / #ι) * α`. -/
theorem bonferroni_fwer_le [DecidableEq ι] {μ : Measure 𝒳}
    (H₀ : Finset ι) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {P : ι → 𝒳 → ℝ} (hP_unif : IsSuperUniformOn μ H₀ P) :
    familyWiseErrorRate μ H₀ (fun x ↦ bonferroniReject α (fun i ↦ P i x)) ≤
      (#H₀ : ℝ) / (Fintype.card ι : ℝ) * α := by
  by_cases hι : IsEmpty ι
  · have hR (x : 𝒳) : bonferroniReject α (fun i ↦ P i x) = ∅ := Finset.eq_empty_of_isEmpty _
    simp [familyWiseErrorRate_def, hR, Finset.eq_empty_of_isEmpty H₀]
  · rw [not_isEmpty_iff] at hι
    have hm_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
    have ht : α / (Fintype.card ι : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hα.1 (by positivity), (div_le_self hα.1 hm_ge).trans hα.2⟩
    have hset : {x | (bonferroniReject α (fun i ↦ P i x) ∩ H₀).Nonempty} =
        ⋃ i ∈ H₀, {x | P i x ≤ α / (Fintype.card ι : ℝ)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.Nonempty, Finset.mem_inter, mem_bonferroniReject_iff,
        Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨i, hle, hi⟩ ↦ ⟨i, hi, hle⟩, fun ⟨i, hi, hle⟩ ↦ ⟨i, hle, hi⟩⟩
    rw [familyWiseErrorRate_def, hset]
    calc μ.real (⋃ i ∈ H₀, {x | P i x ≤ α / (Fintype.card ι : ℝ)})
        ≤ ∑ i ∈ H₀, μ.real {x | P i x ≤ α / (Fintype.card ι : ℝ)} :=
          measureReal_biUnion_finset_le H₀ _
      _ ≤ ∑ _i ∈ H₀, α / (Fintype.card ι : ℝ) := Finset.sum_le_sum fun i hi ↦ hP_unif i hi _ ht
      _ = (#H₀ : ℝ) / (Fintype.card ι : ℝ) * α := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Corollary: Bonferroni controls FWER at level `α ∈ [0, 1]` under arbitrary dependence. -/
theorem bonferroni_fwer_le_alpha [DecidableEq ι] {μ : Measure 𝒳}
    (H₀ : Finset ι) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {P : ι → 𝒳 → ℝ} (hP_unif : IsSuperUniformOn μ H₀ P) :
    familyWiseErrorRate μ H₀ (fun x ↦ bonferroniReject α (fun i ↦ P i x)) ≤ α :=
  (bonferroni_fwer_le H₀ hα hP_unif).trans (card_div_card_mul_le H₀ hα.1)

end BonferroniHolm

section HolmThreshold

/-- The `k`-th Holm step-down critical threshold `α / (#ι - k + 1)`. -/
def holmThreshold (ι : Type*) [Fintype ι] (α : ℝ) (k : ℕ) : ℝ :=
  α / ((Fintype.card ι - k + 1 : ℕ) : ℝ)

/-- Definitional formula for `holmThreshold`. -/
theorem holmThreshold_def (ι : Type*) [Fintype ι] (α : ℝ) (k : ℕ) :
    holmThreshold ι α k = α / ((Fintype.card ι - k + 1 : ℕ) : ℝ) := by rfl

/-- Nonnegativity of `holmThreshold` for `0 ≤ α`. -/
theorem holmThreshold_nonneg (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    0 ≤ holmThreshold ι α k := by rw [holmThreshold_def]; positivity

/-- For `0 ≤ α`, `holmThreshold ι α` is monotone on `Set.Icc 1 (Fintype.card ι)`. -/
theorem holmThreshold_monoOn (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 ≤ α) :
    MonotoneOn (holmThreshold ι α) (Set.Icc 1 (Fintype.card ι)) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  rw [holmThreshold_def, holmThreshold_def]
  have hle : ((Fintype.card ι - k₂ + 1 : ℕ) : ℝ) ≤ ((Fintype.card ι - k₁ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show Fintype.card ι - k₂ + 1 ≤ Fintype.card ι - k₁ + 1 by
      have := hk₁.2; have := hk₂.2; omega)
  exact div_le_div_of_nonneg_left hα (by positivity) hle

/-- Every Holm threshold on `1 ≤ k ≤ #ι` is at most the corresponding BH threshold `α * k / #ι`. -/
theorem holmThreshold_le_bhThreshold (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 ≤ α)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι) :
    holmThreshold ι α k ≤ Statistics.bhThreshold ι α k := by
  rw [holmThreshold_def, Statistics.bhThreshold_def]
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hk₁.trans hk₂))
  rw [div_le_div_iff₀ (by positivity) hm_pos]
  have hnat : Fintype.card ι ≤ k * (Fintype.card ι - k + 1) := by zify [hk₁, hk₂]; nlinarith
  have hreal : (Fintype.card ι : ℝ) ≤ (k : ℝ) * ((Fintype.card ι - k + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc α * (Fintype.card ι : ℝ) ≤ α * ((k : ℝ) * ((Fintype.card ι - k + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal hα
    _ = α * (k : ℝ) * ((Fintype.card ι - k + 1 : ℕ) : ℝ) := by ring

end HolmThreshold

section HolmProcedure

variable {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]

/-- The Holm step-down rejection count. -/
def holmCount (α : ℝ) (p : ι → ℝ) : ℕ :=
  (Finset.Icc 1 (Fintype.card ι)).sup fun k : ℕ ↦
    @ite ℕ (∀ j ∈ Finset.Icc 1 k,
        j ≤ #(@Finset.filter ι (fun i ↦ p i ≤ holmThreshold ι α j)
          (Classical.decPred _) Finset.univ)) (Classical.propDecidable _) k 0

/-- Definitional formula for `holmCount`. -/
theorem holmCount_def (α : ℝ) (p : ι → ℝ) :
    holmCount α p = (Finset.Icc 1 (Fintype.card ι)).sup fun k : ℕ ↦
      @ite ℕ (∀ j ∈ Finset.Icc 1 k,
          j ≤ #(@Finset.filter ι (fun i ↦ p i ≤ holmThreshold ι α j)
            (Classical.decPred _) Finset.univ)) (Classical.propDecidable _) k 0 := by rfl

/-- The Holm rejection count never exceeds `#ι`. -/
theorem holmCount_le_card (α : ℝ) (p : ι → ℝ) : holmCount α p ≤ Fintype.card ι := by
  rw [holmCount_def]
  refine Finset.sup_le fun k hk ↦ ?_
  split_ifs <;> [exact (Finset.mem_Icc.mp hk).2; exact Nat.zero_le _]

private theorem le_holmCount_of_forall (α : ℝ) (p : ι → ℝ) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι)
    (h : ∀ j ∈ Finset.Icc 1 k,
      j ≤ #(@Finset.filter ι (fun i ↦ p i ≤ holmThreshold ι α j)
        (Classical.decPred _) Finset.univ)) : k ≤ holmCount α p := by
  rw [holmCount_def]
  let f : ℕ → ℕ := fun n ↦
    @ite ℕ (∀ j ∈ Finset.Icc 1 n,
        j ≤ #(@Finset.filter ι (fun i ↦ p i ≤ holmThreshold ι α j)
          (Classical.decPred _) Finset.univ)) (Classical.propDecidable _) n 0
  have hfk : f k = k := by dsimp only [f]; split_ifs; rfl
  exact hfk ▸ Finset.le_sup (f := f) (Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩)

private theorem holmCount_step_ok (α : ℝ) (p : ι → ℝ) :
    ∀ j ∈ Finset.Icc 1 (holmCount α p),
      j ≤ #(@Finset.filter ι (fun i ↦ p i ≤ holmThreshold ι α j)
        (Classical.decPred _) Finset.univ) := by
  by_cases h0 : holmCount α p = 0
  · intro j hj; rw [h0, Finset.mem_Icc] at hj; omega
  · let f : ℕ → ℕ := fun k ↦
      @ite ℕ (∀ j ∈ Finset.Icc 1 k,
          j ≤ #(@Finset.filter ι (fun i ↦ p i ≤ holmThreshold ι α j)
            (Classical.decPred _) Finset.univ)) (Classical.propDecidable _) k 0
    have hsup : (Finset.Icc 1 (Fintype.card ι)).sup f = holmCount α p := (holmCount_def α p).symm
    have hne : (Finset.Icc 1 (Fintype.card ι)).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      rw [hem, Finset.sup_empty] at hsup; exact h0 hsup.symm
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup _ hne f
    rw [hsup] at hk; dsimp only [f] at hk; split_ifs at hk with hcond
    · rwa [hk]
    · exact absurd hk h0

/-- The Holm step-down rejection set at level `α` for `p`-values `p : ι → ℝ`. -/
def holmReject (α : ℝ) (p : ι → ℝ) : Finset ι :=
  if holmCount α p = 0 then ∅
  else @Finset.filter ι (fun i ↦ p i ≤ holmThreshold ι α (holmCount α p))
    (Classical.decPred _) Finset.univ

/-- Definitional formula for `holmReject`. -/
theorem holmReject_def (α : ℝ) (p : ι → ℝ) :
    holmReject α p = if holmCount α p = 0 then ∅
      else @Finset.filter ι (fun i ↦ p i ≤ holmThreshold ι α (holmCount α p))
        (Classical.decPred _) Finset.univ := by rfl

/-- Membership characterization for `holmReject`. -/
theorem mem_holmReject_iff (α : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ holmReject α p ↔ 0 < holmCount α p ∧ p i ≤ holmThreshold ι α (holmCount α p) := by
  rw [holmReject_def]; by_cases h0 : holmCount α p = 0 <;> simp [h0, Nat.pos_of_ne_zero]

/-- Cardinality self-consistency of `holmReject` for `0 ≤ α` (even with tied `p`-values). -/
theorem card_holmReject {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    #(holmReject α p) = holmCount α p := by
  rw [holmReject_def]
  by_cases h0 : holmCount α p = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    set k := holmCount α p
    have hk₁ : 1 ≤ k := Nat.pos_of_ne_zero h0
    have hk₂ : k ≤ Fintype.card ι := holmCount_le_card α p
    refine le_antisymm ?_ (holmCount_step_ok α p k (Finset.mem_Icc.mpr ⟨hk₁, le_rfl⟩))
    rcases eq_or_lt_of_le hk₂ with hkm | hkm
    · rw [hkm]; exact Finset.card_le_univ _
    · have hnot : ¬ ∀ j ∈ Finset.Icc 1 (k + 1),
          j ≤ #(@Finset.filter ι (fun i ↦ p i ≤ holmThreshold ι α j)
            (Classical.decPred _) Finset.univ) := fun hall ↦ by
        have := le_holmCount_of_forall α p (by omega) (by omega) hall; omega
      push Not at hnot; obtain ⟨j, hj, hlt⟩ := hnot; rw [Finset.mem_Icc] at hj
      have hjeq : j = k + 1 := by
        by_contra hne
        have := holmCount_step_ok α p j (Finset.mem_Icc.mpr ⟨hj.1, by omega⟩); omega
      rw [hjeq] at hlt
      have hthr := holmThreshold_monoOn ι hα ⟨hk₁, hk₂⟩ ⟨by omega, by omega⟩ (Nat.le_succ k)
      have hsub :
          @Finset.filter ι (fun i ↦ p i ≤ holmThreshold ι α k) (Classical.decPred _) Finset.univ ⊆
          @Finset.filter ι (fun i ↦ p i ≤ holmThreshold ι α (k + 1)) (Classical.decPred _)
            Finset.univ := fun i hi ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.trans hthr
      exact Nat.le_of_lt_succ ((Finset.card_le_card hsub).trans_lt hlt)

private theorem holmCount_le_of_filter_subset {α₁ α₂ : ℝ} {p₁ p₂ : ι → ℝ}
    (h : ∀ j ∈ Finset.Icc 1 (Fintype.card ι), ∀ i : ι,
      p₁ i ≤ holmThreshold ι α₁ j → p₂ i ≤ holmThreshold ι α₂ j) :
    holmCount α₁ p₁ ≤ holmCount α₂ p₂ := by
  rw [holmCount_def, holmCount_def]
  refine Finset.sup_mono_fun fun k hk ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2; intro j hj
    refine (h1 j hj).trans (Finset.card_le_card fun i hi ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2.trans (Finset.mem_Icc.mp hk).2⟩) i hi
  · exact Nat.zero_le _
  · exact le_rfl

/-- Monotonicity of `holmCount` in the nominal level `α`. -/
theorem holmCount_mono_level {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (p : ι → ℝ) :
    holmCount α₁ p ≤ holmCount α₂ p :=
  holmCount_le_of_filter_subset fun _ _ _ hi ↦
    hi.trans (div_le_div_of_nonneg_right hα (Nat.cast_nonneg _))

/-- Monotonicity of `holmReject` in the nominal level `α` (when `0 ≤ α₂`). -/
theorem holmReject_mono_level {α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂) (hα : α₁ ≤ α₂) (p : ι → ℝ) :
    holmReject α₁ p ⊆ holmReject α₂ p := fun i hi ↦ by
  rw [mem_holmReject_iff] at hi ⊢
  have hcnt := holmCount_mono_level hα p
  exact ⟨lt_of_lt_of_le hi.1 hcnt,
    (hi.2.trans (div_le_div_of_nonneg_right hα (Nat.cast_nonneg _))).trans
      (holmThreshold_monoOn ι hα₂ ⟨hi.1, holmCount_le_card α₁ p⟩
        ⟨lt_of_lt_of_le hi.1 hcnt, holmCount_le_card α₂ p⟩ hcnt)⟩

/-- Antitonicity of `holmCount` in the `p`-value vector. -/
theorem holmCount_anti_pvalues (α : ℝ) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) :
    holmCount α q ≤ holmCount α p :=
  holmCount_le_of_filter_subset fun _ _ i hi ↦ (hpq i).trans hi

/-- Antitonicity of `holmReject` in the `p`-value vector (when `0 ≤ α`). -/
theorem holmReject_anti_pvalues {α : ℝ} (hα : 0 ≤ α) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) :
    holmReject α q ⊆ holmReject α p := fun i hi ↦ by
  rw [mem_holmReject_iff] at hi ⊢
  have hcnt := holmCount_anti_pvalues α hpq
  exact ⟨lt_of_lt_of_le hi.1 hcnt,
    ((hpq i).trans hi.2).trans (holmThreshold_monoOn ι hα ⟨hi.1, holmCount_le_card α q⟩
      ⟨lt_of_lt_of_le hi.1 hcnt, holmCount_le_card α p⟩ hcnt)⟩

/-- Measurability of `holmCount` for measurable `p`-values. -/
theorem measurable_holmCount (α : ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ holmCount α (fun i ↦ P i x) := by
  let g : ℕ → 𝒳 → ℕ := fun k x ↦
    @ite ℕ (∀ j ∈ Finset.Icc 1 k,
        j ≤ #(@Finset.filter ι (fun i ↦ P i x ≤ holmThreshold ι α j)
          (Classical.decPred _) Finset.univ)) (Classical.propDecidable _) k 0
  have hterm (k : ℕ) : Measurable (g k) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have heq : {x : 𝒳 | ∀ j ∈ Finset.Icc 1 k,
          j ≤ #(@Finset.filter ι (fun i ↦ P i x ≤ holmThreshold ι α j)
            (Classical.decPred _) Finset.univ)} =
        ⋂ j ∈ Finset.Icc 1 k, {x : 𝒳 |
          j ≤ #(@Finset.filter ι (fun i ↦ P i x ≤ holmThreshold ι α j)
            (Classical.decPred _) Finset.univ)} := by ext x; simp
    exact heq ▸ Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_le measurable_const
      ((measurable_of_finset_domain Finset.card).comp (measurable_filter_le _ hP))
  have hsup : ∀ S : Finset ℕ, Measurable fun x ↦ S.sup (g · x) := fun S ↦ by
    induction S using Finset.cons_induction with
    | empty => simp [measurable_const]
    | cons a s _ ih => simp only [Finset.sup_cons]; exact (hterm a).sup ih
  simpa only [holmCount_def] using hsup (Finset.Icc 1 (Fintype.card ι))

/-- Measurability of `holmReject` for measurable `p`-values. -/
theorem measurable_holmReject (α : ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ holmReject α (fun i ↦ P i x) := by
  have hcnt := measurable_holmCount α hP
  have hpre (S : Finset ι) : MeasurableSet {x : 𝒳 | holmReject α (fun i ↦ P i x) = S} := by
    have heq : {x : 𝒳 | holmReject α (fun i ↦ P i x) = S} =
        ({x | holmCount α (fun i ↦ P i x) = 0} ∩ {x | (∅ : Finset ι) = S}) ∪
          ⋃ k ∈ Finset.Icc 1 (Fintype.card ι), ({x | holmCount α (fun i ↦ P i x) = k} ∩
            {x | @Finset.filter ι (fun i ↦ P i x ≤ holmThreshold ι α k)
              (Classical.decPred _) Finset.univ = S}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Finset.mem_Icc, exists_prop]; rw [holmReject_def]
      by_cases h0 : holmCount α (fun i ↦ P i x) = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte, false_and, false_or]
        exact ⟨fun h ↦ ⟨_, ⟨Nat.pos_of_ne_zero h0, holmCount_le_card α _⟩, rfl, h⟩,
          fun ⟨_, _, hk, h⟩ ↦ hk ▸ h⟩
    exact heq ▸ ((hcnt (measurableSet_singleton 0)).inter (MeasurableSet.const _)).union
      (Finset.measurableSet_biUnion _ fun k _ ↦ (hcnt (measurableSet_singleton k)).inter
        ((measurable_filter_le (holmThreshold ι α k) hP) (measurableSet_singleton S)))
  intro s _
  have hset : (fun x ↦ holmReject α (fun i ↦ P i x)) ⁻¹' s =
      ⋃ S ∈ s, {x : 𝒳 | holmReject α (fun i ↦ P i x) = S} := by ext x; simp
  exact hset ▸ Set.Finite.measurableSet_biUnion (Set.toFinite s) fun S _ ↦ hpre S

/-- For `0 ≤ α`, the Holm step-down procedure uniformly dominates Bonferroni. -/
theorem bonferroniReject_subset_holmReject {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    bonferroniReject α p ⊆ holmReject α p := fun i hi ↦ by
  rw [mem_bonferroniReject_iff] at hi; rw [mem_holmReject_iff]
  have hm_pos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hthr1 : holmThreshold ι α 1 = α / (Fintype.card ι : ℝ) := by
    rw [holmThreshold_def]; congr 2; omega
  have h1_le : 1 ≤ holmCount α p := le_holmCount_of_forall α p le_rfl hm_pos fun j hj ↦ by
    rw [Finset.mem_Icc] at hj; have hjeq : j = 1 := by omega
    rw [hjeq]; exact Finset.one_le_card.mpr ⟨i, by simp [hthr1, hi]⟩
  exact ⟨h1_le, (hthr1.symm ▸ hi).trans
    (holmThreshold_monoOn ι hα ⟨le_rfl, hm_pos⟩ ⟨h1_le, holmCount_le_card α p⟩ h1_le)⟩

private theorem exists_null_le_of_holmReject_inter_nonempty [DecidableEq ι]
    {α : ℝ} (hα : 0 ≤ α) (H₀ : Finset ι) (p : ι → ℝ)
    (hne : (holmReject α p ∩ H₀).Nonempty) : ∃ i ∈ H₀, p i ≤ α / (#H₀ : ℝ) := by
  have hm₀_pos : 1 ≤ #H₀ := Finset.Nonempty.card_pos (hne.mono Finset.inter_subset_right)
  have hm₀_le : #H₀ ≤ Fintype.card ι := Finset.card_le_univ H₀
  set m := Fintype.card ι; set j := m - #H₀ + 1
  have hthr_j : holmThreshold ι α j = α / (#H₀ : ℝ) := by rw [holmThreshold_def]; congr 2; omega
  by_cases hjk : j ≤ holmCount α p
  · set T := @Finset.filter ι (fun i ↦ p i ≤ holmThreshold ι α j) (Classical.decPred _) Finset.univ
    have hcardT : j ≤ #T := holmCount_step_ok α p j (Finset.mem_Icc.mpr ⟨by omega, hjk⟩)
    have hTH₀ : (T ∩ H₀).Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hsum := (Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hem)).symm
      have hle : #(T ∪ H₀) ≤ m := Finset.card_le_univ _; omega
    obtain ⟨i, hi⟩ := hTH₀; rw [Finset.mem_inter] at hi
    exact ⟨i, hi.2, hthr_j ▸ (by simpa [T] using hi.1)⟩
  · obtain ⟨i, hi⟩ := hne; rw [Finset.mem_inter, mem_holmReject_iff] at hi
    exact ⟨i, hi.2, hthr_j ▸ hi.1.2.trans (holmThreshold_monoOn ι hα
      ⟨hi.1.1, holmCount_le_card α p⟩ ⟨by omega, by omega⟩ (by omega))⟩

/-- **Holm (1979) step-down FWER bound under arbitrary dependence**: for any probability measure
`μ`, `α ∈ [0, 1]`, and super-uniform null `p`-values `P` on `H₀`, `FWER ≤ α`. -/
theorem holm_fwer_le [DecidableEq ι] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (H₀ : Finset ι) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {P : ι → 𝒳 → ℝ} (hP_unif : IsSuperUniformOn μ H₀ P) :
    familyWiseErrorRate μ H₀ (fun x ↦ holmReject α (fun i ↦ P i x)) ≤ α := by
  by_cases hH₀ : H₀ = ∅
  · rw [familyWiseErrorRate_def, hH₀]; simpa using hα.1
  · have hH₀_ne : H₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hH₀
    have hm₀_pos : (0 : ℝ) < (#H₀ : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hH₀_ne)
    have ht : α / (#H₀ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hα.1 hm₀_pos.le,
      (div_le_self hα.1 (by exact_mod_cast Finset.Nonempty.card_pos hH₀_ne)).trans hα.2⟩
    have hsub : {x | (holmReject α (fun i ↦ P i x) ∩ H₀).Nonempty} ⊆
        ⋃ i ∈ H₀, {x | P i x ≤ α / (#H₀ : ℝ)} := fun x hx ↦ by
      obtain ⟨i, hi, hle⟩ := exists_null_le_of_holmReject_inter_nonempty hα.1 H₀ _ hx
      exact Set.mem_biUnion hi hle
    rw [familyWiseErrorRate_def]
    calc μ.real {x | (holmReject α (fun i ↦ P i x) ∩ H₀).Nonempty}
        ≤ μ.real (⋃ i ∈ H₀, {x | P i x ≤ α / (#H₀ : ℝ)}) :=
          measureReal_mono hsub (measure_ne_top μ _)
      _ ≤ ∑ i ∈ H₀, μ.real {x | P i x ≤ α / (#H₀ : ℝ)} := measureReal_biUnion_finset_le H₀ _
      _ ≤ ∑ _i ∈ H₀, α / (#H₀ : ℝ) := Finset.sum_le_sum fun i hi ↦ hP_unif i hi _ ht
      _ = α := by rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hm₀_pos.ne']

end HolmProcedure

/-! ### Section 3: Benjamini--Hochberg step-up procedure and FDR theorems -/

section BenjaminiHochberg

variable {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]

/-- The Benjamini--Hochberg step-up rejection set at level `α`, bridging to
`Statistics.bhRejectionSet`. -/
def benjaminiHochbergReject (α : ℝ) (p : ι → ℝ) : Finset ι :=
  Statistics.bhRejectionSet α p

/-- Definitional formula for `benjaminiHochbergReject`. -/
theorem benjaminiHochbergReject_def (α : ℝ) (p : ι → ℝ) :
    benjaminiHochbergReject α p = Statistics.bhRejectionSet α p := by rfl

/-- Membership characterization for `benjaminiHochbergReject`. -/
theorem mem_benjaminiHochbergReject_iff (α : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ benjaminiHochbergReject α p ↔
      0 < Statistics.bhCount α p ∧
        p i ≤ Statistics.bhThreshold ι α (Statistics.bhCount α p) := by
  rw [benjaminiHochbergReject_def, Statistics.bhRejectionSet_def, Statistics.bhCount_def,
    Statistics.mem_stepUpSet_iff]

/-- Cardinality self-consistency of `benjaminiHochbergReject` for `0 ≤ α`. -/
theorem card_benjaminiHochbergReject {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    #(benjaminiHochbergReject α p) = Statistics.bhCount α p :=
  Statistics.card_bhRejectionSet hα p

/-- Monotonicity of `benjaminiHochbergReject` in the nominal level `α` (when `0 ≤ α₂`). -/
theorem benjaminiHochbergReject_mono_level {α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂) (hα : α₁ ≤ α₂)
    (p : ι → ℝ) : benjaminiHochbergReject α₁ p ⊆ benjaminiHochbergReject α₂ p :=
  Statistics.bhRejectionSet_mono_level hα₂ hα p

/-- Antitonicity of `benjaminiHochbergReject` in the `p`-value vector (when `0 ≤ α`). -/
theorem benjaminiHochbergReject_anti_pvalues {α : ℝ} (hα : 0 ≤ α) {p q : ι → ℝ}
    (hpq : ∀ i, p i ≤ q i) : benjaminiHochbergReject α q ⊆ benjaminiHochbergReject α p :=
  Statistics.bhRejectionSet_anti_pvalues hα hpq

/-- Measurability of `benjaminiHochbergReject` for measurable `p`-values. -/
theorem measurable_benjaminiHochbergReject (α : ℝ) {P : ι → 𝒳 → ℝ}
    (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ benjaminiHochbergReject α (fun i ↦ P i x) :=
  Statistics.measurable_bhRejectionSet α hP

/-- For `0 ≤ α`, Benjamini--Hochberg uniformly dominates Holm, completing
`Bonferroni ⊆ Holm ⊆ BH`. -/
theorem holmReject_subset_benjaminiHochbergReject {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    holmReject α p ⊆ benjaminiHochbergReject α p := fun i hi ↦ by
  classical
  rw [mem_holmReject_iff] at hi; rw [mem_benjaminiHochbergReject_iff]
  set k := holmCount α p
  have hk₁ : 1 ≤ k := hi.1
  have hk₂ : k ≤ Fintype.card ι := holmCount_le_card α p
  have hthr := holmThreshold_le_bhThreshold ι hα hk₁ hk₂
  have hcard_bh : k ≤ #(Finset.univ.filter fun j ↦ p j ≤ Statistics.bhThreshold ι α k) := by
    refine (holmCount_step_ok α p k (Finset.mem_Icc.mpr ⟨hk₁, le_rfl⟩)).trans
      (Finset.card_le_card fun j hj ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hthr
  have hkle : k ≤ Statistics.bhCount α p := by
    rw [Statistics.bhCount_def]
    exact Statistics.le_stepUpCount_of_le_card_filter (Statistics.bhThreshold ι α) p hk₁ hk₂
      hcard_bh
  exact ⟨lt_of_lt_of_le hk₁ hkle,
    (hi.2.trans hthr).trans (Statistics.monotone_bhThreshold ι hα hkle)⟩

/-- **Exact Benjamini--Hochberg FDR identity**: for nonempty `ι`, `α ∈ [0, 1]`, and null
`p`-values uniform on `[0, 1]` and each independent of all other `p`-values,
`FDR = (#H₀ / #ι) * α`. -/
theorem benjamini_hochberg_fdr_eq [DecidableEq ι] [Nonempty ι]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (H₀ : Finset ι)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ∀ i ∈ H₀, IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.1 x) μ)
    (hP_unif : IsUniformOn μ H₀ P) :
    falseDiscoveryRate μ H₀ (fun x ↦ benjaminiHochbergReject α (fun i ↦ P i x)) =
      (#H₀ : ℝ) / (Fintype.card ι : ℝ) * α := by
  have h := Statistics.integral_bh_fdp_eq H₀ hα.1 hα.2 hP_meas hP_indep hP_unif
  rw [falseDiscoveryRate_def]; simp_rw [falseDiscoveryProportion_def, benjaminiHochbergReject_def]
  rw [h]; ring

/-- Exact Benjamini--Hochberg FDR identity under full mutual independence `iIndepFun P μ`. -/
theorem benjamini_hochberg_fdr_eq_of_iIndepFun [DecidableEq ι] [Nonempty ι]
    {μ : Measure 𝒳} (H₀ : Finset ι) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun P μ) (hP_unif : IsUniformOn μ H₀ P) :
    falseDiscoveryRate μ H₀ (fun x ↦ benjaminiHochbergReject α (fun i ↦ P i x)) =
      (#H₀ : ℝ) / (Fintype.card ι : ℝ) * α := by
  have h := Statistics.integral_bh_fdp_eq_of_iIndepFun H₀ hα.1 hα.2 hP_meas hP_indep hP_unif
  rw [falseDiscoveryRate_def]; simp_rw [falseDiscoveryProportion_def, benjaminiHochbergReject_def]
  rw [h]; ring

/-- **Benjamini--Hochberg (1995) FDR bound under independence**: for `0 ≤ α` and super-uniform
null `p`-values each independent of the remaining `p`-values, `FDR ≤ (#H₀ / #ι) * α`. -/
theorem benjamini_hochberg_fdr_le_of_indep [DecidableEq ι]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (H₀ : Finset ι)
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ∀ i ∈ H₀, IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.1 x) μ)
    (hP_unif : IsSuperUniformOn μ H₀ P) :
    falseDiscoveryRate μ H₀ (fun x ↦ benjaminiHochbergReject α (fun i ↦ P i x)) ≤
      (#H₀ : ℝ) / (Fintype.card ι : ℝ) * α := by
  by_cases hι : IsEmpty ι
  · have hR (x : 𝒳) : benjaminiHochbergReject α (fun i ↦ P i x) = ∅ :=
      Finset.eq_empty_of_isEmpty _
    simp [falseDiscoveryRate_def, hR, Finset.eq_empty_of_isEmpty H₀]
  · rw [not_isEmpty_iff] at hι
    have hmax : max (Fintype.card ι : ℝ) 1 = (Fintype.card ι : ℝ) :=
      max_eq_left (by exact_mod_cast Fintype.card_pos (α := ι))
    have h := Statistics.integral_bh_fdp_le H₀ hα hP_meas hP_indep hP_unif
    rw [hmax] at h
    rw [falseDiscoveryRate_def]; simp_rw [falseDiscoveryProportion_def, benjaminiHochbergReject_def]
    exact h.trans_eq (by ring)

/-- Corollary: under null independence and super-uniformity, BH controls FDR at level `α`. -/
theorem benjamini_hochberg_fdr_le_alpha_of_indep [DecidableEq ι]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (H₀ : Finset ι)
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ∀ i ∈ H₀, IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.1 x) μ)
    (hP_unif : IsSuperUniformOn μ H₀ P) :
    falseDiscoveryRate μ H₀ (fun x ↦ benjaminiHochbergReject α (fun i ↦ P i x)) ≤ α :=
  (benjamini_hochberg_fdr_le_of_indep H₀ hα hP_meas hP_indep hP_unif).trans
    (card_div_card_mul_le H₀ hα)

/-- **Benjamini--Yekutieli (2001) PRDS FDR bound**: under `Statistics.IsPRDSOn`, `P i ≤ 1` a.e.,
and super-uniformity on `H₀`, the Benjamini--Hochberg FDR is at most `(#H₀ / #ι) * α`. -/
theorem benjamini_hochberg_fdr_le_of_prds [DecidableEq ι]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (H₀ : Finset ι)
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : Statistics.IsPRDSOn (↑H₀ : Set ι) P μ)
    (hP_le : ∀ i ∈ H₀, ∀ᵐ x ∂μ, P i x ≤ 1)
    (hP_unif : IsSuperUniformOn μ H₀ P) :
    falseDiscoveryRate μ H₀ (fun x ↦ benjaminiHochbergReject α (fun i ↦ P i x)) ≤
      (#H₀ : ℝ) / (Fintype.card ι : ℝ) * α := by
  by_cases hι : IsEmpty ι
  · have hR (x : 𝒳) : benjaminiHochbergReject α (fun i ↦ P i x) = ∅ :=
      Finset.eq_empty_of_isEmpty _
    simp [falseDiscoveryRate_def, hR, Finset.eq_empty_of_isEmpty H₀]
  · rw [not_isEmpty_iff] at hι
    have hmax : max (Fintype.card ι : ℝ) 1 = (Fintype.card ι : ℝ) :=
      max_eq_left (by exact_mod_cast Fintype.card_pos (α := ι))
    have h := Statistics.integral_bh_fdp_le_of_isPRDSOn H₀ hα hP_meas hP_prds hP_le hP_unif
    rw [hmax] at h
    rw [falseDiscoveryRate_def]; simp_rw [falseDiscoveryProportion_def, benjaminiHochbergReject_def]
    exact h.trans_eq (by ring)

/-- Corollary: under PRDS and super-uniform null `p`-values, BH controls FDR at level `α`. -/
theorem benjamini_hochberg_fdr_le_alpha_of_prds [DecidableEq ι]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (H₀ : Finset ι)
    {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_prds : Statistics.IsPRDSOn (↑H₀ : Set ι) P μ)
    (hP_le : ∀ i ∈ H₀, ∀ᵐ x ∂μ, P i x ≤ 1)
    (hP_unif : IsSuperUniformOn μ H₀ P) :
    falseDiscoveryRate μ H₀ (fun x ↦ benjaminiHochbergReject α (fun i ↦ P i x)) ≤ α :=
  (benjamini_hochberg_fdr_le_of_prds H₀ hα hP_meas hP_prds hP_le hP_unif).trans
    (card_div_card_mul_le H₀ hα)

end BenjaminiHochberg

/-! ### Section 4: Benjamini--Yekutieli (2001) arbitrary-dependence FDR control -/

section BenjaminiYekutieli

variable {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]

/-- The `m`-th harmonic reshaping factor `H_m = ∑_{k=1}^m 1 / k`, bridging to Mathlib's
`harmonic`. -/
def harmonicFactor (m : ℕ) : ℝ :=
  (harmonic m : ℝ)

/-- Definitional formula for `harmonicFactor`. -/
theorem harmonicFactor_def (m : ℕ) :
    harmonicFactor m = (harmonic m : ℝ) := by rfl

/-- Sum formula `H_m = ∑_{k=1}^m 1 / k` for `harmonicFactor`. -/
theorem harmonicFactor_eq_sum (m : ℕ) :
    harmonicFactor m = ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
  rw [harmonicFactor_def, harmonic_eq_sum_Icc]; push_cast
  exact Finset.sum_congr rfl fun k _ ↦ (one_div (k : ℝ)).symm

/-- Nonnegativity of `harmonicFactor`. -/
theorem harmonicFactor_nonneg (m : ℕ) : 0 ≤ harmonicFactor m := by
  rw [harmonicFactor_eq_sum]; exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- The `0`-th harmonic factor is `0`. -/
@[simp]
theorem harmonicFactor_zero : harmonicFactor 0 = 0 := by simp [harmonicFactor_def]

/-- The `1`-st harmonic factor is `1`. -/
@[simp]
theorem harmonicFactor_one : harmonicFactor 1 = 1 := by simp [harmonicFactor_def, harmonic_succ]

/-- Recurrence relation `H_{m+1} = H_m + 1 / (m + 1)`. -/
theorem harmonicFactor_succ (m : ℕ) :
    harmonicFactor (m + 1) = harmonicFactor m + 1 / ((m + 1 : ℕ) : ℝ) := by
  rw [harmonicFactor_def, harmonicFactor_def, harmonic_succ]; push_cast; rw [one_div]

/-- For `1 ≤ m`, the harmonic factor satisfies `1 ≤ H_m`. -/
theorem one_le_harmonicFactor {m : ℕ} (hm : 1 ≤ m) : 1 ≤ harmonicFactor m := by
  rw [harmonicFactor_eq_sum]
  calc (1 : ℝ) = (1 : ℝ) / ((1 : ℕ) : ℝ) := by norm_num
    _ ≤ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) :=
      Finset.single_le_sum (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ))
        (fun k _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)

/-- For `1 ≤ m`, the harmonic factor is strictly positive. -/
theorem harmonicFactor_pos {m : ℕ} (hm : 1 ≤ m) : 0 < harmonicFactor m :=
  lt_of_lt_of_le zero_lt_one (one_le_harmonicFactor hm)

/-- Classical logarithmic upper bound `H_m ≤ 1 + log m` for every `m : ℕ`, derived from
Mathlib's `harmonic_le_one_add_log`. -/
theorem harmonicFactor_le_one_add_log (m : ℕ) :
    harmonicFactor m ≤ 1 + Real.log (m : ℝ) :=
  harmonic_le_one_add_log m

/-- The Benjamini--Yekutieli (2001) rejection set at level `α`: BH at level `α / H_{#ι}`. -/
def benjaminiYekutieliReject (α : ℝ) (p : ι → ℝ) : Finset ι :=
  benjaminiHochbergReject (α / harmonicFactor (Fintype.card ι)) p

/-- Definitional formula for `benjaminiYekutieliReject`. -/
theorem benjaminiYekutieliReject_def (α : ℝ) (p : ι → ℝ) :
    benjaminiYekutieliReject α p =
      benjaminiHochbergReject (α / harmonicFactor (Fintype.card ι)) p := by rfl

/-- For `0 ≤ α`, `benjaminiYekutieliReject α p ⊆ benjaminiHochbergReject α p`. -/
theorem benjaminiYekutieliReject_subset_benjaminiHochbergReject {α : ℝ} (hα : 0 ≤ α)
    (p : ι → ℝ) : benjaminiYekutieliReject α p ⊆ benjaminiHochbergReject α p := by
  by_cases hι : IsEmpty ι
  · rw [Finset.eq_empty_of_isEmpty (benjaminiYekutieliReject α p)]; exact Finset.empty_subset _
  · rw [not_isEmpty_iff] at hι; rw [benjaminiYekutieliReject_def]
    exact benjaminiHochbergReject_mono_level hα
      (div_le_self hα (one_le_harmonicFactor Fintype.card_pos)) p

/-- Monotonicity of `benjaminiYekutieliReject` in `α` (when `0 ≤ α₂`). -/
theorem benjaminiYekutieliReject_mono_level {α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂) (hα : α₁ ≤ α₂)
    (p : ι → ℝ) : benjaminiYekutieliReject α₁ p ⊆ benjaminiYekutieliReject α₂ p := by
  have hH : 0 ≤ harmonicFactor (Fintype.card ι) := harmonicFactor_nonneg _
  rw [benjaminiYekutieliReject_def, benjaminiYekutieliReject_def]
  exact benjaminiHochbergReject_mono_level (div_nonneg hα₂ hH)
    (div_le_div_of_nonneg_right hα hH) p

/-- Antitonicity of `benjaminiYekutieliReject` in `p` (when `0 ≤ α`). -/
theorem benjaminiYekutieliReject_anti_pvalues {α : ℝ} (hα : 0 ≤ α) {p q : ι → ℝ}
    (hpq : ∀ i, p i ≤ q i) : benjaminiYekutieliReject α q ⊆ benjaminiYekutieliReject α p := by
  have hH : 0 ≤ harmonicFactor (Fintype.card ι) := harmonicFactor_nonneg _
  rw [benjaminiYekutieliReject_def, benjaminiYekutieliReject_def]
  exact benjaminiHochbergReject_anti_pvalues (div_nonneg hα hH) hpq

/-- Measurability of `benjaminiYekutieliReject` for measurable `p`-values. -/
theorem measurable_benjaminiYekutieliReject (α : ℝ) {P : ι → 𝒳 → ℝ}
    (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ benjaminiYekutieliReject α (fun i ↦ P i x) := by
  simpa only [benjaminiYekutieliReject_def] using
    measurable_benjaminiHochbergReject (α / harmonicFactor (Fintype.card ι)) hP

private theorem sum_harmonic_identity {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) + ∑ j ∈ Finset.Icc 1 (m - 1), (j : ℝ) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) =
      harmonicFactor m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [Nat.add_sub_cancel]
    rw [hIcc, Finset.sum_insert (by simp; omega), harmonicFactor_succ, ← ih]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : (m : ℝ) * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) = 1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hm_ne]; ring
    linarith

private theorem by_single_null_bound [Nonempty ι] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i))
    {i : ι} (hi_unif : ∀ t ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ t} ≤ t) :
    ∑ k ∈ Finset.Icc 1 (Fintype.card ι), (1 / (k : ℝ)) *
        μ.real {x | i ∈ benjaminiHochbergReject q (fun j ↦ P j x) ∧
          Statistics.bhCount q (fun j ↦ P j x) = k} ≤
      q / (Fintype.card ι : ℝ) * harmonicFactor (Fintype.card ι) := by
  set m := Fintype.card ι
  have hm_pos_nat : 1 ≤ m := Fintype.card_pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hq0 : 0 ≤ q := hq.1
  let t : ℕ → ℝ := fun j ↦ q * (j : ℝ) / (m : ℝ)
  have ht_mono : Monotone t := fun a b hab ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hab) hq0) hm_pos.le
  have ht_Icc : ∀ {j : ℕ}, j ≤ m → t j ∈ Set.Icc (0 : ℝ) 1 := fun {j} hj ↦ by
    dsimp only [t]; refine ⟨by positivity, ?_⟩
    have hj_le : (j : ℝ) / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hj) hm_pos.le
    calc q * (j : ℝ) / (m : ℝ) = q * ((j : ℝ) / (m : ℝ)) := by ring
      _ ≤ q * 1 := mul_le_mul_of_nonneg_left hj_le hq0
      _ ≤ 1 := by linarith [hq.2]
  let K : 𝒳 → ℕ := fun x ↦ Statistics.bhCount q (fun j ↦ P j x)
  have hK_meas : Measurable K := Statistics.measurable_bhCount q hP
  let I : ℕ → Set 𝒳 := fun j ↦
    if j = 1 then {x | P i x ≤ t 1} else {x | t (j - 1) < P i x ∧ P i x ≤ t j}
  have hI_meas : ∀ j, MeasurableSet (I j) := fun j ↦ by
    dsimp only [I]; split_ifs
    · exact measurableSet_le (hP i) measurable_const
    · exact (measurableSet_lt measurable_const (hP i)).inter
        (measurableSet_le (hP i) measurable_const)
  have hI_disj : Set.PairwiseDisjoint (↑(Finset.Icc 1 m) : Set ℕ) I := by
    intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    wlog hlt : a < b generalizing a b
    · exact (this hb ha hab.symm (by omega)).symm
    have hb1 : b ≠ 1 := by omega
    simp only [Function.onFun, Set.disjoint_left]; intro x hxa hxb
    have hpa : P i x ≤ t a := by
      dsimp only [I] at hxa; split_ifs at hxa with ha1
      · simpa [ha1] using hxa
      · exact hxa.2
    have hpb : t (b - 1) < P i x := by
      simp only [I, hb1, ↓reduceIte, Set.mem_ofPred_eq] at hxb; exact hxb.1
    linarith [ht_mono (show a ≤ b - 1 by omega)]
  have hI_union : ∀ k ∈ Finset.Icc 1 m, {x | P i x ≤ t k} = ⋃ j ∈ Finset.Icc 1 k, I j := by
    classical
    intro k hk; rw [Finset.mem_Icc] at hk; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Icc, exists_prop]
    refine ⟨fun hle ↦ ?_, fun ⟨j, hj, hxj⟩ ↦ ?_⟩
    · let S := (Finset.Icc 1 k).filter fun j ↦ P i x ≤ t j
      have hS_ne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk.1, le_rfl⟩, hle⟩⟩
      let j₀ := S.min' hS_ne
      have hj₀ := Finset.mem_filter.mp (Finset.min'_mem S hS_ne)
      rw [Finset.mem_Icc] at hj₀; refine ⟨j₀, hj₀.1, ?_⟩
      dsimp only [I]; split_ifs with h1
      · simpa [j₀, h1] using hj₀.2
      · refine ⟨?_, hj₀.2⟩
        by_contra hnot; push Not at hnot
        have := Finset.min'_le S (j₀ - 1)
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnot⟩)
        omega
    · have hpj : P i x ≤ t j := by
        dsimp only [I] at hxj; split_ifs at hxj with hj1
        · simpa [hj1] using hxj
        · exact hxj.2
      exact hpj.trans (ht_mono hj.2)
  have hstep1 :
      ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ)) *
          μ.real {x | i ∈ benjaminiHochbergReject q (fun j ↦ P j x) ∧ K x = k} =
        ∑ k ∈ Finset.Icc 1 m,
          ∑ j ∈ Finset.Icc 1 k, (1 / (k : ℝ)) * μ.real (I j ∩ {x | K x = k}) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_icc := Finset.mem_Icc.mp hk
    have hbh_eq : {x | i ∈ benjaminiHochbergReject q (fun j ↦ P j x) ∧ K x = k} =
        {x | P i x ≤ t k} ∩ {x | K x = k} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_benjaminiHochbergReject_iff,
        Statistics.bhThreshold_def, K, t]
      exact ⟨fun ⟨⟨_, hle⟩, h⟩ ↦ ⟨h ▸ hle, h⟩, fun ⟨hle, h⟩ ↦ ⟨⟨h ▸ hk_icc.1, h ▸ hle⟩, h⟩⟩
    rw [hbh_eq, hI_union k hk, Set.iUnion₂_inter, ← Finset.mul_sum]; congr 1
    refine measureReal_biUnion_finset ?_ fun j _ ↦
      (hI_meas j).inter (hK_meas (measurableSet_singleton k))
    intro a ha b hb hab
    have hsub : (↑(Finset.Icc 1 k) : Set ℕ) ⊆ ↑(Finset.Icc 1 m) := fun n hn ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hn ⊢; exact ⟨hn.1, hn.2.trans hk_icc.2⟩
    exact (hI_disj (hsub ha) (hsub hb) hab).mono Set.inter_subset_left Set.inter_subset_left
  have hstep2 :
      ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 k, (1 / (k : ℝ)) * μ.real (I j ∩ {x | K x = k}) ≤
        ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) * μ.real (I j) := by
    let g : ℕ → ℕ → ℝ := fun j k ↦ if j ≤ k then (1 / (j : ℝ)) * μ.real (I j ∩ {x | K x = k}) else 0
    calc ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 k, (1 / (k : ℝ)) * μ.real (I j ∩ {x | K x = k})
        ≤ ∑ k ∈ Finset.Icc 1 m,
            ∑ j ∈ Finset.Icc 1 k, (1 / (j : ℝ)) * μ.real (I j ∩ {x | K x = k}) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
              (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1)
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hj).2)) measureReal_nonneg
      _ = ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 m, g j k := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk; rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
            fun _ _ ↦ rfl
      _ = ∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Icc 1 m, g j k := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 m,
            ∑ k ∈ Finset.Icc j m, (1 / (j : ℝ)) * μ.real (I j ∩ {x | K x = k}) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj; rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
            fun _ _ ↦ rfl
      _ ≤ ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) * μ.real (I j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hdisjK : Set.PairwiseDisjoint (↑(Finset.Icc j m) : Set ℕ)
              (fun k ↦ I j ∩ {x | K x = k}) := fun k₁ _ k₂ _ hk12 ↦ by
            simp only [Function.onFun, Set.disjoint_left]
            rintro x ⟨_, hx1⟩ ⟨_, hx2⟩; exact hk12 (hx1.symm.trans hx2)
          rw [← measureReal_biUnion_finset hdisjK fun k _ ↦
            (hI_meas j).inter (hK_meas (measurableSet_singleton k))]
          exact measureReal_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
  let F : ℕ → ℝ := fun j ↦ μ.real {x | P i x ≤ t j}
  have hF0 : F 0 = 0 := by
    have ht0 : t 0 = 0 := by simp [t]
    have hle : F 0 ≤ 0 := by simpa [F, ht0] using hi_unif 0 ⟨le_rfl, zero_le_one⟩
    exact le_antisymm hle measureReal_nonneg
  have hI_diff : ∀ j ∈ Finset.Icc 1 m, μ.real (I j) = F j - F (j - 1) := fun j _ ↦ by
    by_cases h1 : j = 1
    · subst h1; simp [I, F, hF0]
    · have hunion : {x | P i x ≤ t j} = {x | P i x ≤ t (j - 1)} ∪ I j := by
        ext x; simp only [I, h1, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_union]
        exact ⟨fun hle ↦ by
          by_cases h : P i x ≤ t (j - 1)
          · exact Or.inl h
          · exact Or.inr ⟨lt_of_not_ge h, hle⟩,
          fun h ↦ h.elim (fun hle ↦ hle.trans (ht_mono (Nat.sub_le j 1))) And.right⟩
      have hdisj_prev : Disjoint {x | P i x ≤ t (j - 1)} (I j) := by
        rw [Set.disjoint_left]; intro x hx1 hx2
        simp only [I, h1, ↓reduceIte, Set.mem_ofPred_eq] at hx1 hx2; linarith
      have hadd : F j = F (j - 1) + μ.real (I j) := by
        dsimp only [F]; rw [hunion, measureReal_union hdisj_prev (hI_meas j)]
      linarith
  have hstep3 : ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ)) * μ.real (I j) ≤
      q / (m : ℝ) * harmonicFactor m := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hI_diff j hj], abel_sum_inv_diff F hF0 hm_pos_nat]
    have hF_le : ∀ {j : ℕ}, j ≤ m → F j ≤ q * (j : ℝ) / (m : ℝ) :=
      fun {j} hj ↦ hi_unif (t j) (ht_Icc hj)
    calc F m / (m : ℝ) + ∑ j ∈ Finset.Icc 1 (m - 1), F j * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))
        ≤ (q * (m : ℝ) / (m : ℝ)) / (m : ℝ) +
            ∑ j ∈ Finset.Icc 1 (m - 1),
              (q * (j : ℝ) / (m : ℝ)) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
          refine add_le_add (div_le_div_of_nonneg_right (hF_le le_rfl) hm_pos.le)
            (Finset.sum_le_sum fun j hj ↦ ?_)
          rw [Finset.mem_Icc] at hj
          exact mul_le_mul_of_nonneg_right (hF_le (by omega)) (sub_nonneg.mpr
            (one_div_le_one_div_of_le (Nat.cast_pos.mpr hj.1) (by exact_mod_cast Nat.le_succ j)))
      _ = (q / (m : ℝ)) *
            (1 + ∑ j ∈ Finset.Icc 1 (m - 1), (j : ℝ) * (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))) := by
          have h1 : (q * (m : ℝ) / (m : ℝ)) / (m : ℝ) = q / (m : ℝ) * 1 := by
            field_simp [hm_pos.ne']
          rw [h1, mul_add, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = q / (m : ℝ) * harmonicFactor m := by rw [sum_harmonic_identity hm_pos_nat]
  exact hstep1.le.trans (hstep2.trans hstep3)

/-- **Benjamini--Yekutieli (2001) Theorem 1.3 (Arbitrary-Dependence FDR Control)**: for any
probability measure `μ`, `α ∈ [0, 1]`, and measurable super-uniform null `p`-values `P` on `H₀`
under completely arbitrary dependence, `FDR ≤ (#H₀ / #ι) * α`. -/
theorem benjamini_yekutieli_fdr_le [DecidableEq ι] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (H₀ : Finset ι) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i))
    (hP_unif : IsSuperUniformOn μ H₀ P) :
    falseDiscoveryRate μ H₀ (fun x ↦ benjaminiYekutieliReject α (fun i ↦ P i x)) ≤
      (#H₀ : ℝ) / (Fintype.card ι : ℝ) * α := by
  by_cases hι : IsEmpty ι
  · have hR (x : 𝒳) : benjaminiYekutieliReject α (fun i ↦ P i x) = ∅ :=
      Finset.eq_empty_of_isEmpty _
    simp [falseDiscoveryRate_def, hR, Finset.eq_empty_of_isEmpty H₀]
  · rw [not_isEmpty_iff] at hι
    set m := Fintype.card ι
    have hm_pos_nat : 1 ≤ m := Fintype.card_pos
    have hH_pos : 0 < harmonicFactor m := harmonicFactor_pos hm_pos_nat
    set q := α / harmonicFactor m
    have hq : q ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hα.1 hH_pos.le,
        (div_le_self hα.1 (one_le_harmonicFactor hm_pos_nat)).trans hα.2⟩
    let R : 𝒳 → Finset ι := fun x ↦ benjaminiHochbergReject q (fun i ↦ P i x)
    let K : 𝒳 → ℕ := fun x ↦ Statistics.bhCount q (fun i ↦ P i x)
    let A : ι → ℕ → Set 𝒳 := fun i k ↦ {x | i ∈ R x ∧ K x = k}
    have hA_meas (i : ι) (k : ℕ) : MeasurableSet (A i k) :=
      ((Set.toFinite {S : Finset ι | i ∈ S}).measurableSet.preimage
        (measurable_benjaminiHochbergReject q hP)).inter
        ((Statistics.measurable_bhCount q hP) (measurableSet_singleton k))
    have hfdp_decomp (x : 𝒳) : falseDiscoveryProportion H₀ (R x) =
        ∑ i ∈ H₀, ∑ k ∈ Finset.Icc 1 m,
          (1 / (k : ℝ)) * (A i k).indicator (fun _ ↦ (1 : ℝ)) x := by
      have hfilter_eq : R x ∩ H₀ = H₀.filter (· ∈ R x) := by
        rw [Finset.inter_comm, Finset.filter_mem_eq_inter]
      rw [falseDiscoveryProportion_def, div_eq_mul_inv, hfilter_eq, Finset.card_filter,
        Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ∈ R x
      · have hpos : 0 < K x := ((mem_benjaminiHochbergReject_iff q _ i).mp hi).1
        have hle : K x ≤ m := Statistics.stepUpCount_le_card _ _
        have hmax : max (#(R x) : ℝ) 1 = (K x : ℝ) := by
          rw [card_benjaminiHochbergReject hq.1 _, max_eq_left]; exact_mod_cast hpos
        rw [Finset.sum_eq_single (K x)]
        · simp [A, hi, hmax]
        · intro k _ hkne; simp [A, Ne.symm hkne]
        · intro hnotmem; exact absurd (Finset.mem_Icc.mpr ⟨hpos, hle⟩) hnotmem
      · simp [A, hi]
    have hterm_int (i : ι) (k : ℕ) :
        Integrable (fun x ↦ (1 / (k : ℝ)) * (A i k).indicator (fun _ ↦ (1 : ℝ)) x) μ :=
      ((integrable_const 1).indicator (hA_meas i k)).const_mul _
    rw [falseDiscoveryRate_def]; simp_rw [benjaminiYekutieliReject_def]
    change ∫ x, falseDiscoveryProportion H₀ (R x) ∂μ ≤ _
    simp_rw [hfdp_decomp]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ hterm_int i k]
    calc ∑ i ∈ H₀, ∫ x, ∑ k ∈ Finset.Icc 1 m,
            (1 / (k : ℝ)) * (A i k).indicator (fun _ ↦ (1 : ℝ)) x ∂μ
        = ∑ i ∈ H₀, ∑ k ∈ Finset.Icc 1 m, (1 / (k : ℝ)) * μ.real (A i k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hterm_int i k]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [integral_const_mul, integral_indicator (hA_meas i k), setIntegral_const,
            smul_eq_mul, mul_one]
      _ ≤ ∑ _i ∈ H₀, q / (m : ℝ) * harmonicFactor m :=
          Finset.sum_le_sum fun i hi ↦ by_single_null_bound hq hP (hP_unif i hi)
      _ = (#H₀ : ℝ) / (m : ℝ) * α := by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [q]; field_simp [hH_pos.ne']

/-- Corollary: Benjamini--Yekutieli controls FDR at level `α ∈ [0, 1]` under arbitrary
dependence. -/
theorem benjamini_yekutieli_fdr_le_alpha [DecidableEq ι] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (H₀ : Finset ι) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i))
    (hP_unif : IsSuperUniformOn μ H₀ P) :
    falseDiscoveryRate μ H₀ (fun x ↦ benjaminiYekutieliReject α (fun i ↦ P i x)) ≤ α :=
  (benjamini_yekutieli_fdr_le H₀ hα hP hP_unif).trans (card_div_card_mul_le H₀ hα.1)

end BenjaminiYekutieli

/-! ### Section 5: Non-vacuity and separation witnesses -/

section Witnesses

/-- Deterministic `Fin 3` witness showing strict inclusion `bonferroniReject α p ⊂ holmReject α p`
at `α = 3 / 10`. -/
theorem bonferroni_ssubset_holm_fin_three :
    let α : ℝ := 3 / 10
    let p : Fin 3 → ℝ := ![1 / 20, 3 / 25, 9 / 10]
    bonferroniReject α p ⊂ holmReject α p := by
  intro α p
  refine Finset.ssubset_iff_subset_ne.mpr ⟨bonferroniReject_subset_holmReject (by norm_num) p, ?_⟩
  intro heq
  have hnot : (1 : Fin 3) ∉ bonferroniReject α p := by
    rw [mem_bonferroniReject_iff]; norm_num [α, p]
  have hmem : (1 : Fin 3) ∈ holmReject α p := by
    rw [mem_holmReject_iff]
    have h2 : 2 ≤ holmCount α p := le_holmCount_of_forall α p (by norm_num) (by simp) fun j hj ↦ by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      interval_cases j
      · exact Finset.one_le_card.mpr ⟨0, by simp [holmThreshold_def]; norm_num [α, p]⟩
      · refine (by decide : 2 ≤ #({0, 1} : Finset (Fin 3))).trans
          (Finset.card_le_card fun i hi ↦ ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, holmThreshold_def]
        rcases hi with rfl | rfl <;> norm_num [α, p]
    refine ⟨by omega, le_trans ?_ (holmThreshold_monoOn (Fin 3) (by norm_num)
      ⟨by norm_num, by simp⟩ ⟨by omega, holmCount_le_card α p⟩ h2)⟩
    rw [holmThreshold_def]; norm_num [α, p]
  exact hnot (heq ▸ hmem)

/-- Deterministic `Fin 3` witness showing strict inclusion
`holmReject α p ⊂ benjaminiHochbergReject α p` at `α = 3 / 10`. -/
theorem holm_ssubset_benjaminiHochberg_fin_three :
    let α : ℝ := 3 / 10
    let p : Fin 3 → ℝ := ![3 / 25, 9 / 50, 9 / 10]
    holmReject α p ⊂ benjaminiHochbergReject α p := by
  classical
  intro α p
  refine Finset.ssubset_iff_subset_ne.mpr
    ⟨holmReject_subset_benjaminiHochbergReject (by norm_num) p, ?_⟩
  intro heq
  have hcnt0 : holmCount α p = 0 := by
    by_contra hne
    obtain ⟨i, hi⟩ := Finset.card_pos.mp
      (holmCount_step_ok α p 1 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hne⟩))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, holmThreshold_def] at hi
    fin_cases i <;> norm_num [α, p] at hi
  have hnot : (0 : Fin 3) ∉ holmReject α p := by rw [mem_holmReject_iff, hcnt0]; simp
  have hmem : (0 : Fin 3) ∈ benjaminiHochbergReject α p := by
    rw [mem_benjaminiHochbergReject_iff]
    have h2 : 2 ≤ Statistics.bhCount α p := by
      rw [Statistics.bhCount_def]
      refine Statistics.le_stepUpCount_of_le_card_filter (Statistics.bhThreshold (Fin 3) α) p
        (by norm_num) (by simp)
        ((by decide : 2 ≤ #({0, 1} : Finset (Fin 3))).trans (Finset.card_le_card fun i hi ↦ ?_))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [Statistics.bhThreshold_def]; rcases hi with rfl | rfl <;> norm_num [α, p]
    refine ⟨by omega, le_trans ?_ (Statistics.monotone_bhThreshold (Fin 3) (by norm_num) h2)⟩
    rw [Statistics.bhThreshold_def]; norm_num [α, p]
  exact hnot (heq ▸ hmem)

/-- Dimension sharpness: on `Fin 3`, no single `(α, p)` with `0 ≤ α` satisfies both strict
inclusions `bonferroniReject α p ⊂ holmReject α p ⊂ benjaminiHochbergReject α p`. -/
theorem not_strict_chain_fin_three {α : ℝ} (hα : 0 ≤ α) (p : Fin 3 → ℝ) :
    ¬ (bonferroniReject α p ⊂ holmReject α p ∧
        holmReject α p ⊂ benjaminiHochbergReject α p) := by
  rintro ⟨hBH, hHBH⟩
  have hcard1 := Finset.card_lt_card hBH
  have hcard2 := Finset.card_lt_card hHBH
  have hcard_le : #(benjaminiHochbergReject α p) ≤ 3 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
  have hbonf_pos : 1 ≤ #(bonferroniReject α p) := by
    have hholm_pos : 0 < holmCount α p := by rw [← card_holmReject hα p]; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp
      (holmCount_step_ok α p 1 (Finset.mem_Icc.mpr ⟨le_rfl, hholm_pos⟩))
    exact Finset.one_le_card.mpr ⟨i, (mem_bonferroniReject_iff α p i).mpr (by
      simpa [holmThreshold_def] using hi)⟩
  have hholm_eq : holmCount α p = 2 := by rw [← card_holmReject hα p]; omega
  have hbh_eq : Statistics.bhCount α p = 3 := by rw [← card_benjaminiHochbergReject hα p]; omega
  have h3_le : 3 ≤ holmCount α p := le_holmCount_of_forall α p (by norm_num) (by simp) fun j hj ↦ by
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    by_cases hle2 : j ≤ 2
    · exact holmCount_step_ok α p j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
    · have hjeq : j = 3 := by omega
      rw [hjeq]
      have hbh_univ : benjaminiHochbergReject α p = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [card_benjaminiHochbergReject hα p, hbh_eq]; simp)
      have hall : ∀ i : Fin 3, p i ≤ holmThreshold (Fin 3) α 3 := fun i ↦ by
        have hle := ((mem_benjaminiHochbergReject_iff α p i).mp (hbh_univ ▸ Finset.mem_univ i)).2
        rw [hbh_eq, Statistics.bhThreshold_def] at hle; rw [holmThreshold_def]; simpa using hle
      have hfilt : @Finset.filter (Fin 3) (fun i ↦ p i ≤ holmThreshold (Fin 3) α 3)
          (Classical.decPred _) Finset.univ = Finset.univ := by ext i; simp [hall i]
      rw [hfilt]; simp
  omega

/-- Deterministic `Fin 4` simultaneous strict-separation witness achieving
`bonferroniReject α p ⊂ holmReject α p ⊂ benjaminiHochbergReject α p` at `α = 12 / 25`. -/
theorem strict_chain_separation_fin_four :
    let α : ℝ := 12 / 25
    let p : Fin 4 → ℝ := ![1 / 10, 3 / 20, 3 / 10, 9 / 10]
    bonferroniReject α p ⊂ holmReject α p ∧
      holmReject α p ⊂ benjaminiHochbergReject α p := by
  classical
  intro α p
  have hholm_ge : 2 ≤ holmCount α p :=
    le_holmCount_of_forall α p (by norm_num) (by simp) fun j hj ↦ by
      obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
      interval_cases j
      · exact Finset.one_le_card.mpr ⟨0, by simp [holmThreshold_def]; norm_num [α, p]⟩
      · refine (by decide : 2 ≤ #({0, 1} : Finset (Fin 4))).trans
          (Finset.card_le_card fun i hi ↦ ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, holmThreshold_def]
        rcases hi with rfl | rfl <;> norm_num [α, p]
  have hholm_le : holmCount α p ≤ 2 := by
    by_contra hgt
    have h3 := holmCount_step_ok α p 3 (Finset.mem_Icc.mpr ⟨by norm_num, by omega⟩)
    have hsub : @Finset.filter (Fin 4) (fun i ↦ p i ≤ holmThreshold (Fin 4) α 3)
        (Classical.decPred _) Finset.univ ⊆ ({0, 1} : Finset (Fin 4)) := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, holmThreshold_def,
        Fintype.card_fin] at hi
      fin_cases i
      · decide
      · decide
      · norm_num [α, p] at hi
      · norm_num [α, p] at hi
    have := (Finset.card_le_card hsub).trans (by decide : #({0, 1} : Finset (Fin 4)) ≤ 2); omega
  have hholm_eq : holmCount α p = 2 := le_antisymm hholm_le hholm_ge
  refine ⟨Finset.ssubset_iff_subset_ne.mpr ⟨bonferroniReject_subset_holmReject (by norm_num) p,
    fun heq ↦ ?_⟩, Finset.ssubset_iff_subset_ne.mpr
    ⟨holmReject_subset_benjaminiHochbergReject (by norm_num) p, fun heq ↦ ?_⟩⟩
  · have hnot : (1 : Fin 4) ∉ bonferroniReject α p := by
      rw [mem_bonferroniReject_iff]; norm_num [α, p]
    have hmem : (1 : Fin 4) ∈ holmReject α p := by
      rw [mem_holmReject_iff, hholm_eq]; refine ⟨by norm_num, ?_⟩
      rw [holmThreshold_def]; norm_num [α, p]
    exact hnot (heq ▸ hmem)
  · have hnot : (2 : Fin 4) ∉ holmReject α p := by
      rw [mem_holmReject_iff, hholm_eq, holmThreshold_def]; norm_num [α, p]
    have hbh_ge : 3 ≤ Statistics.bhCount α p := by
      rw [Statistics.bhCount_def]
      refine Statistics.le_stepUpCount_of_le_card_filter (Statistics.bhThreshold (Fin 4) α) p
        (by norm_num) (by simp)
        ((by decide : 3 ≤ #({0, 1, 2} : Finset (Fin 4))).trans (Finset.card_le_card fun i hi ↦ ?_))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [Statistics.bhThreshold_def]; rcases hi with rfl | rfl | rfl <;> norm_num [α, p]
    have hmem : (2 : Fin 4) ∈ benjaminiHochbergReject α p := by
      rw [mem_benjaminiHochbergReject_iff]
      refine ⟨by omega, le_trans ?_ (Statistics.monotone_bhThreshold (Fin 4) (by norm_num) hbh_ge)⟩
      rw [Statistics.bhThreshold_def]; norm_num [α, p]
    exact hnot (heq ▸ hmem)

/-- Non-degenerate `Fin 2` uniform null witness for `IsUniformOn`. -/
theorem bhUniformWitness_isUniformOn (H₀ : Finset (Fin 2)) :
    IsUniformOn Statistics.bhUniformWitnessMeasure H₀ (fun i x ↦ x i) :=
  fun i _ _ hu ↦ Statistics.bhUniformWitness_marginal i hu

/-- Non-degenerate `Fin 2` independent uniform witness instantiating the exact
Benjamini--Hochberg FDR equality `FDR = (#H₀ / 2) * α` for every `H₀` and `α ∈ [0, 1]`. -/
theorem bhUniformWitness_falseDiscoveryRate_eq (H₀ : Finset (Fin 2))
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    falseDiscoveryRate Statistics.bhUniformWitnessMeasure H₀
        (fun x ↦ benjaminiHochbergReject α x) = (#H₀ : ℝ) / 2 * α := by
  simpa using benjamini_hochberg_fdr_eq_of_iIndepFun H₀ hα measurable_pi_apply
    Statistics.bhUniformWitness_iIndepFun (bhUniformWitness_isUniformOn H₀)

/-- Non-degenerate `Fin 2` negatively dependent (countermonotonic) witness on
`Statistics.uniformUnitIntervalMeasure` with `P 0 u = u` and `P 1 u = 1 - u`: both coordinates
are uniform on `[0, 1]`, the pair fails `Statistics.IsPRDSOn`, and `benjamini_yekutieli_fdr_le`
controls the FDR at every `α ∈ [0, 1]`. -/
theorem byAntitoneWitness_not_isPRDSOn_and_fdr_le {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    let μ : Measure ℝ := Statistics.uniformUnitIntervalMeasure
    let P : Fin 2 → ℝ → ℝ := fun i u ↦ if i = 0 then u else 1 - u
    IsUniformOn μ Finset.univ P ∧
      ¬ Statistics.IsPRDSOn (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)) P μ ∧
      falseDiscoveryRate μ Finset.univ
        (fun u ↦ benjaminiYekutieliReject α (fun i ↦ P i u)) ≤ α := by
  intro μ P
  have hmeas : ∀ i : Fin 2, Measurable (P i) := fun i ↦ by
    fin_cases i
    · exact measurable_id
    · exact measurable_const.sub measurable_id
  have hIcc_vol : volume (Set.Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; simp
  have hunif : IsUniformOn μ Finset.univ P := fun i _ t ht ↦ by
    fin_cases i
    · exact Statistics.uniformUnitIntervalMeasure_real_Iic ht
    · have hset : {u : ℝ | P 1 u ≤ t} = Set.Ici (1 - t) := by
        ext u; simp only [P, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Set.mem_ofPred_eq,
          Set.mem_Ici]; constructor <;> intro h <;> linarith
      change μ.real {u : ℝ | P 1 u ≤ t} = t
      rw [hset, show μ = ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1) from
        Statistics.uniformUnitIntervalMeasure_def, Measure.real,
        ProbabilityTheory.cond_apply measurableSet_Icc, hIcc_vol, inv_one, one_mul]
      have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Ici (1 - t) = Set.Icc (1 - t) 1 := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨⟨by linarith [ht.2], h1⟩, h2⟩⟩
      rw [hinter, Real.volume_Icc, show (1 : ℝ) - (1 - t) = t by ring, ENNReal.toReal_ofReal ht.1]
  have hnot_prds : ¬ Statistics.IsPRDSOn (↑(Finset.univ : Finset (Fin 2)) : Set (Fin 2)) P μ := by
    intro hprds
    have hP0_Icc : ∀ᵐ u ∂μ, P 0 u ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff, show {u : ℝ | ¬ P 0 u ∈ Set.Icc (0 : ℝ) 1} = (Set.Icc (0 : ℝ) 1)ᶜ by
        ext u; simp [P], show μ = ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1) from
        Statistics.uniformUnitIntervalMeasure_def, ProbabilityTheory.cond_apply measurableSet_Icc,
        Set.inter_compl_self, measure_empty, mul_zero]
    let D : Set (Fin 2 → ℝ) := {q : Fin 2 → ℝ | (1 / 2 : ℝ) ≤ q 1}
    have hmono := (hprds.monotoneOn_cond (Finset.mem_coe.mpr (Finset.mem_univ (0 : Fin 2)))
      hmeas hP0_Icc (D := D) (fun _ _ hq h1 ↦ h1.trans (hq 1))
      (measurableSet_le measurable_const (measurable_pi_apply 1))).2
    have hle := hmono (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
    have hE : {x : ℝ | (fun j ↦ P j x) ∈ D} = Set.Iic (1 / 2 : ℝ) := by
      ext u; simp only [D, P, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Set.mem_ofPred_eq,
        Set.mem_Iic]; constructor <;> intro h <;> linarith
    dsimp only at hle
    rw [hE, show {x : ℝ | P 0 x ≤ (1 / 2 : ℝ)} = Set.Iic (1 / 2 : ℝ) by ext u; simp [P],
      show {x : ℝ | P 0 x ≤ (1 : ℝ)} = Set.Iic (1 : ℝ) by ext u; simp [P]] at hle
    have hval1 : (μ[|Set.Iic (1 / 2 : ℝ)]).real (Set.Iic (1 / 2 : ℝ)) = 1 := by
      rw [Measure.real, ProbabilityTheory.cond_apply measurableSet_Iic, Set.inter_self]
      have hm_half := Statistics.uniformUnitIntervalMeasure_real_Iic (u := 1 / 2) (by norm_num)
      have hne0 : μ (Set.Iic (1 / 2 : ℝ)) ≠ 0 := fun h0 ↦ by
        rw [Measure.real, h0, ENNReal.toReal_zero] at hm_half; norm_num at hm_half
      rw [ENNReal.inv_mul_cancel hne0 (measure_ne_top μ _), ENNReal.toReal_one]
    have hval2 : (μ[|Set.Iic (1 : ℝ)]).real (Set.Iic (1 / 2 : ℝ)) = 1 / 2 := by
      rw [Measure.real, ProbabilityTheory.cond_apply measurableSet_Iic,
        Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr (by norm_num))]
      have hm1 : μ (Set.Iic (1 : ℝ)) = 1 := by
        have h := ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic (1 : ℝ)))
        rw [← Measure.real, Statistics.uniformUnitIntervalMeasure_real_Iic (by norm_num),
          ENNReal.ofReal_one] at h; exact h.symm
      rw [hm1, inv_one, one_mul]; exact Statistics.uniformUnitIntervalMeasure_real_Iic (by norm_num)
    linarith
  exact ⟨hunif, hnot_prds,
    benjamini_yekutieli_fdr_le_alpha (μ := μ) Finset.univ hα hmeas hunif.isSuperUniformOn⟩

end Witnesses

end Statistics.Testing
