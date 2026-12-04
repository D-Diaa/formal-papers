module

public import PaperLib.Data.Fintype.OrderStatistic
public import PaperLib.Statistics.MultipleTesting.BenjaminiHochberg
public import PaperLib.Statistics.MultipleTesting.ClosedTesting

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FinCases

/-!
# Inversion Envelopes, Nested Reference Families, Simes's Inequality, and Heterogeneous Step-Up FDR

Reusable multiple-testing theory building on `PaperLib.Statistics.MultipleTesting` and
`PaperLib.Data.Fintype.OrderStatistic`:

1. **Inversion procedure and closed testing equivalence** (Genovese--Wasserman 2006):
   `Statistics.inversionBound` defines the inversion false-discovery upper bound
   `S ↦ max_{A : φ A = 0} #(A ∩ S)` and proves its exact equality with
   `Statistics.closedTestingBound`, yielding coherence and simultaneous `1 - α` confidence-envelope
   validity.
2. **Nested reference family interpolation** (Blanchard--Neuvial--Roquain 2020):
   `Statistics.IsNestedFamily` characterizes totally nested reference families `R : κ → Finset ι`,
   establishes `Statistics.isForestStructured_of_isNestedFamily`, and simplifies both `dbnrBound`
   and `jerBound` to `min (inf'_{k} (ζ k + #(S \ R k))) #S`.
3. **Simes's inequality and exact uniform identity** (Simes 1986):
   `Statistics.exists_orderStatistic_le_bhThreshold_iff_nonempty` identifies the Simes global-null
   rejection event with nonemptiness of `bhRejectionSet`, deriving `Statistics.simes_inequality`,
   its leave-one-out-independence variant, and exact uniform equality `Statistics.simes_equality`.
4. **Heterogeneous step-up FDR control** (Döhler--Durand--Roquain 2018):
   `Statistics.heteroStepUpRatio`, `Statistics.SatisfiesConditionC1`, `Statistics.stepUpCountOn`,
   and `Statistics.stepUpSetOn` formalize the Condition `(C1)` heterogeneous step-up criterion and
   prove finite-sample FDR control (`Statistics.fdr_stepUpSet_le_of_conditionC1`, its block- and
   full-independence corollaries, and the subset-restricted procedures
   `Statistics.fdr_stepUpSetOn_le_of_conditionC1`).
5. **Non-vacuity witnesses**: concrete witnesses on `Fin 3` (nested reference family),
   `Fin 2 → ℝ` (exact Simes attainment), and `Fin 2 × Fin 2` (heterogeneous discrete `p`-values
   strictly dominating Benjamini--Hochberg thresholds under Condition `(C1)`).

## Main declarations

- `Statistics.inversionBound`, `Statistics.inversionBound_def`,
  `Statistics.inversionBound_eq_closedTestingBound`,
  `Statistics.card_inter_le_inversionBound_of_apply_eq_zero`,
  `Statistics.isConfidenceEnvelope_inversionBound`.
- `Statistics.IsNestedFamily`, `Statistics.isNestedFamily_def`, `Statistics.isNestedFamily_iff`,
  `Statistics.isForestStructured_of_isNestedFamily`,
  `Statistics.dbnrBound_eq_inf'_add_card_sdiff_of_isNestedFamily`,
  `Statistics.jerBound_eq_inf'_add_card_sdiff_of_isNestedFamily`.
- `Statistics.exists_orderStatistic_le_bhThreshold_iff_nonempty`,
  `Statistics.simes_inequality_of_leaveOneOutIndep`, `Statistics.simes_inequality`,
  `Statistics.simes_equality`.
- `Statistics.heteroStepUpRatio`, `Statistics.SatisfiesConditionC1`,
  `Statistics.stepUpCountOn`, `Statistics.stepUpSetOn`,
  `Statistics.integral_stepUp_fdp_le_of_conditionC1`,
  `Statistics.fdr_stepUpSet_le_of_conditionC1`,
  `Statistics.fdr_stepUpSet_le_of_conditionC1_of_indep_trueNulls`,
  `Statistics.fdr_stepUpSet_le_of_conditionC1_of_iIndepFun`,
  `Statistics.fdr_stepUpSetOn_le_of_conditionC1`,
  `Statistics.fdr_stepUpSetOn_le_of_conditionC1_of_indep_trueNulls`.
- `Statistics.nestedWitness_jerBound_eq`, `Statistics.simesUniformWitness_eq`,
  `Statistics.heteroStepUpWitness_fdr_le`.
-/

public section

open MeasureTheory ProbabilityTheory Set PaperLib.Statistics
open scoped Finset

namespace Statistics

/-! ### Inversion procedure and closed testing equivalence -/

section InversionBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Genovese--Wasserman inversion false-discovery bound associated with a family of local
intersection tests `φ : Finset ι → ℕ`: `inversionBound φ S = max_{A : φ A = 0} #(A ∩ S)`. -/
def inversionBound (φ : Finset ι → ℕ) (S : Finset ι) : ℕ :=
  (Finset.univ.filter fun A : Finset ι ↦ φ A = 0).sup fun A ↦ #(A ∩ S)

/-- Definitional equality for `inversionBound`. -/
theorem inversionBound_def (φ : Finset ι → ℕ) (S : Finset ι) :
    inversionBound φ S =
      (Finset.univ.filter fun A : Finset ι ↦ φ A = 0).sup fun A ↦ #(A ∩ S) := by
  rfl

/-- Upper-bound characterization of `inversionBound`. -/
theorem inversionBound_le_iff {φ : Finset ι → ℕ} {S : Finset ι} {n : ℕ} :
    inversionBound φ S ≤ n ↔ ∀ A : Finset ι, φ A = 0 → #(A ∩ S) ≤ n := by
  simp [inversionBound_def, Finset.sup_le_iff]

/-- The inversion bound vanishes on the empty selection. -/
@[simp]
theorem inversionBound_empty (φ : Finset ι → ℕ) : inversionBound φ ∅ = 0 := by
  simp [inversionBound_def]

/-- Exact equivalence between the Genovese--Wasserman inversion bound and the closed testing
false-discovery envelope for every local test family `φ : Finset ι → ℕ`. -/
theorem inversionBound_eq_closedTestingBound (φ : Finset ι → ℕ) (S : Finset ι) :
    inversionBound φ S = closedTestingBound φ S := by
  refine le_antisymm ?_ ?_
  · rw [inversionBound_le_iff]
    intro A hφA
    exact card_le_closedTestingBound_of_subset Finset.inter_subset_right Finset.inter_subset_left
      hφA
  · rw [closedTestingBound_le_iff]
    rintro B hBS ⟨U, hBU, hφU⟩
    have hle : #(U ∩ S) ≤ inversionBound φ S := by
      rw [inversionBound_def]
      exact Finset.le_sup (f := fun A ↦ #(A ∩ S))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hφU⟩)
    exact (Finset.card_le_card (Finset.subset_inter hBU hBS)).trans hle

/-- Deterministic inversion guarantee: whenever the local test at `H₀` does not reject
(`φ H₀ = 0`), `inversionBound φ S` upper-bounds `#(S ∩ H₀)` for every selection `S`. -/
theorem card_inter_le_inversionBound_of_apply_eq_zero {φ : Finset ι → ℕ} {H₀ : Finset ι}
    (hφ : φ H₀ = 0) (S : Finset ι) : #(S ∩ H₀) ≤ inversionBound φ S := by
  rw [inversionBound_eq_closedTestingBound]
  exact card_inter_le_closedTestingBound_of_apply_eq_zero hφ S

/-- The inversion bound is bounded above by selection cardinality. -/
theorem inversionBound_le_card (φ : Finset ι → ℕ) (S : Finset ι) :
    inversionBound φ S ≤ #S := by
  rw [inversionBound_eq_closedTestingBound]
  exact closedTestingBound_le_card φ S

/-- The inversion bound is monotone in the selection `S`. -/
theorem inversionBound_mono (φ : Finset ι → ℕ) : Monotone (inversionBound φ) := by
  intro S T hST
  rw [inversionBound_eq_closedTestingBound, inversionBound_eq_closedTestingBound]
  exact closedTestingBound_mono φ hST

/-- Every inversion bound `inversionBound φ` is a coherent envelope. -/
theorem isCoherentEnvelope_inversionBound (φ : Finset ι → ℕ) :
    IsCoherentEnvelope (inversionBound φ) := by
  have heq : inversionBound φ = closedTestingBound φ :=
    funext fun S ↦ inversionBound_eq_closedTestingBound φ S
  rw [heq]
  exact isCoherentEnvelope_closedTestingBound φ

/-- Simultaneous coverage of the inversion bound from Type I error control at the true null set
`H₀`. -/
theorem inversionBound_coverage {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) [IsProbabilityMeasure μ] (H₀ : Finset ι) (α : ℝ)
    (φ : 𝒳 → Finset ι → ℕ) (hα : μ.real {x | φ x H₀ ≠ 0} ≤ α) :
    1 - α ≤ μ.real {x | ∀ S : Finset ι, #(S ∩ H₀) ≤ inversionBound (φ x) S} := by
  simpa only [inversionBound_eq_closedTestingBound] using
    closedTestingBound_coverage μ H₀ α φ hα

/-- Model-level simultaneous `1 - α` confidence-envelope validity of the inversion procedure. -/
theorem isConfidenceEnvelope_inversionBound {𝒳 : Type*} [MeasurableSpace 𝒳]
    {H : ι → Set (Measure 𝒳)} {ℱ : Set (Measure 𝒳)}
    (hprob : ∀ μ ∈ ℱ, IsProbabilityMeasure μ) {α : ℝ} (φ : 𝒳 → Finset ι → ℕ)
    (hα : ∀ μ ∈ ℱ, μ.real {x | φ x (trueNulls H μ) ≠ 0} ≤ α)
    (hm : ∀ μ ∈ ℱ, MeasurableSet
      {x | ∀ S : Finset ι, falseDiscoveries H μ S ≤ inversionBound (φ x) S}) :
    IsConfidenceEnvelope H ℱ α (fun x ↦ inversionBound (φ x)) := by
  have heq : (fun x ↦ inversionBound (φ x)) = fun x ↦ closedTestingBound (φ x) :=
    funext fun x ↦ funext fun S ↦ inversionBound_eq_closedTestingBound (φ x) S
  rw [heq]
  exact isConfidenceEnvelope_closedTestingBound hprob φ hα
    (by simpa only [inversionBound_eq_closedTestingBound] using hm)

end InversionBound

/-! ### Nested reference family interpolation formula -/

section NestedReferenceFamily

variable {ι κ : Type*}

/-- A reference family `R : κ → Finset ι` is nested when its regions are pairwise comparable by
set inclusion: for all `k₁, k₂ : κ`, either `R k₁ ⊆ R k₂` or `R k₂ ⊆ R k₁`. -/
def IsNestedFamily (R : κ → Finset ι) : Prop :=
  ∀ k₁ k₂ : κ, R k₁ ⊆ R k₂ ∨ R k₂ ⊆ R k₁

/-- Definitional equality for `IsNestedFamily`. -/
theorem isNestedFamily_def (R : κ → Finset ι) :
    IsNestedFamily R = ∀ k₁ k₂ : κ, R k₁ ⊆ R k₂ ∨ R k₂ ⊆ R k₁ := by
  rfl

/-- Pairwise-inclusion characterization of `IsNestedFamily`. -/
@[simp, grind =]
theorem isNestedFamily_iff (R : κ → Finset ι) :
    IsNestedFamily R ↔ ∀ k₁ k₂ : κ, R k₁ ⊆ R k₂ ∨ R k₂ ⊆ R k₁ := by
  rfl

/-- Every monotone family of finite sets indexed by a linear order is nested. -/
theorem isNestedFamily_of_monotone [LinearOrder κ] {R : κ → Finset ι} (hR : Monotone R) :
    IsNestedFamily R := fun k₁ k₂ ↦
  (le_total k₁ k₂).imp (fun h ↦ hR h) (fun h ↦ hR h)

/-- Every nested reference family has a forest (laminar) structure. -/
theorem isForestStructured_of_isNestedFamily [DecidableEq ι] {R : κ → Finset ι}
    (hR : IsNestedFamily R) : IsForestStructured R := by
  rw [isForestStructured_iff_nestedOrDisjoint]
  intro k₁ k₂
  rw [Finset.nestedOrDisjoint_def]
  rcases hR k₁ k₂ with hsub | hsup
  · exact Or.inl hsub
  · exact Or.inr (Or.inl hsup)

/-- Simplified interpolation formula for `dbnrBound` on a nonempty nested reference family. -/
theorem dbnrBound_eq_inf'_add_card_sdiff_of_isNestedFamily [DecidableEq ι] [Fintype κ]
    [Nonempty κ] {R : κ → Finset ι} (hR : IsNestedFamily R) (ζ : κ → ℕ) (S : Finset ι) :
    dbnrBound R ζ S =
      min (Finset.univ.inf' Finset.univ_nonempty fun k : κ ↦ ζ k + #(S \ R k)) #S := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ (dbnrBound_le_card R ζ S)
    rw [Finset.le_inf'_iff]
    intro k _
    have hle := dbnrBound_le_sum_add_card_sdiff R ζ S {k}
    have hbi : ({k} : Finset κ).biUnion R = R k := by ext i; simp
    simpa [hbi] using hle
  · rw [dbnrBound_eq_inf'_sum_add_card_sdiff, Finset.le_inf'_iff]
    intro Q _
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · simp
    · obtain ⟨k₀, hk₀Q, hk₀max⟩ := Finset.exists_max_image Q (fun k ↦ #(R k)) hQne
      have hsub : ∀ k ∈ Q, R k ⊆ R k₀ := fun k hk ↦ by
        rcases hR k k₀ with hle | hge
        · exact hle
        · exact (Finset.eq_of_subset_of_card_le hge (hk₀max k hk)).symm.subset
      have hbi : Q.biUnion R = R k₀ :=
        Finset.Subset.antisymm (Finset.biUnion_subset.mpr hsub)
          (Finset.subset_biUnion_of_mem R hk₀Q)
      have hζ : ζ k₀ ≤ ∑ k ∈ Q, ζ k :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk₀Q
      calc
        min (Finset.univ.inf' Finset.univ_nonempty fun k : κ ↦ ζ k + #(S \ R k)) #S
            ≤ Finset.univ.inf' Finset.univ_nonempty fun k : κ ↦ ζ k + #(S \ R k) :=
              min_le_left _ _
        _ ≤ ζ k₀ + #(S \ R k₀) :=
              Finset.inf'_le (fun k : κ ↦ ζ k + #(S \ R k)) (Finset.mem_univ k₀)
        _ ≤ (∑ k ∈ Q, ζ k) + #(S \ Q.biUnion R) := by
              rw [hbi]
              exact Nat.add_le_add_right hζ _

/-- Blanchard--Neuvial--Roquain (2020) interpolation formula for nested reference families:
for a nonempty nested reference family `R : κ → Finset ι`, the optimal `JER` interpolation
envelope simplifies to `min (min_{k : κ} (ζ k + #(S \ R k))) #S`. -/
theorem jerBound_eq_inf'_add_card_sdiff_of_isNestedFamily [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty κ] {R : κ → Finset ι} (hR : IsNestedFamily R) (ζ : κ → ℕ)
    (S : Finset ι) :
    jerBound R ζ S =
      min (Finset.univ.inf' Finset.univ_nonempty fun k : κ ↦ ζ k + #(S \ R k)) #S := by
  rw [jerBound_eq_dbnrBound_of_isForestStructured (isForestStructured_of_isNestedFamily hR)]
  exact dbnrBound_eq_inf'_add_card_sdiff_of_isNestedFamily hR ζ S

end NestedReferenceFamily

/-! ### Simes's inequality and exact uniform identity -/

section Simes

private theorem integral_ite_const {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {P : 𝒳 → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x}) (c : ℝ) :
    ∫ x, (if P x then c else 0) ∂μ = μ.real {x | P x} * c := by
  have h_ind : (fun x ↦ if P x then c else 0) = {x | P x}.indicator (fun _ ↦ c) := by
    ext x; simp [Set.indicator]
  rw [h_ind, integral_indicator hP, setIntegral_const, smul_eq_mul]

private theorem integrable_ite_const {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsFiniteMeasure μ] {P : 𝒳 → Prop} [DecidablePred P] (hP : MeasurableSet {x | P x})
    (c : ℝ) :
    Integrable (fun x ↦ if P x then c else 0) μ := by
  have h_ind : (fun x ↦ if P x then c else 0) = {x | P x}.indicator (fun _ ↦ c) := by
    ext x; simp [Set.indicator]
  rw [h_ind]
  exact (integrable_const c).indicator hP

/-- Equivalence between the Simes global-null rejection condition on order statistics and
nonemptiness of the Benjamini--Hochberg rejection set `bhRejectionSet δ p`. -/
theorem exists_orderStatistic_le_bhThreshold_iff_nonempty {ι : Type*} [Fintype ι]
    (δ : ℝ) (p : ι → ℝ) :
    (∃ k : Fin (Fintype.card ι),
      Fintype.orderStatistic k p ≤ ((k : ℕ) + 1 : ℝ) * δ / (Fintype.card ι : ℝ)) ↔
      (bhRejectionSet δ p).Nonempty := by
  classical
  have hthresh (k : ℕ) :
      ((k : ℝ) + 1) * δ / (Fintype.card ι : ℝ) = bhThreshold ι δ (k + 1) := by
    rw [bhThreshold_def, Nat.cast_add_one, mul_comm]
  rw [Finset.nonempty_iff_ne_empty, bhRejectionSet_def, ne_eq, stepUpSet_eq_empty_iff]
  constructor
  · rintro ⟨k, hk⟩
    rw [hthresh (k : ℕ), Fintype.orderStatistic_le_iff] at hk
    have hle : (k : ℕ) + 1 ≤ stepUpCount (bhThreshold ι δ) p :=
      le_stepUpCount_of_le_card_filter (bhThreshold ι δ) p (Nat.succ_pos _)
        (Nat.succ_le_of_lt k.isLt) (Nat.succ_le_of_lt hk)
    omega
  · intro hne
    have hpos : 0 < stepUpCount (bhThreshold ι δ) p := Nat.pos_of_ne_zero hne
    have hle_card : stepUpCount (bhThreshold ι δ) p ≤ Fintype.card ι :=
      stepUpCount_le_card (bhThreshold ι δ) p
    let k : Fin (Fintype.card ι) := ⟨stepUpCount (bhThreshold ι δ) p - 1, by omega⟩
    have hk_succ : (k : ℕ) + 1 = stepUpCount (bhThreshold ι δ) p := by
      dsimp [k]; omega
    refine ⟨k, ?_⟩
    rw [hthresh (k : ℕ), hk_succ, Fintype.orderStatistic_le_iff]
    have hfilt := stepUpCount_le_card_filter_of_pos (bhThreshold ι δ) p hpos
    omega

private theorem fdr_globalNull_bh_eq_measureReal_simes {ι 𝒳 : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace 𝒳] {μ : Measure 𝒳} {δ : ℝ}
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i)) :
    fdr (fun _ : ι ↦ (Set.univ : Set (Measure 𝒳))) μ
        (fun x ↦ bhRejectionSet δ (fun i ↦ P i x)) =
      μ.real {x | ∃ k : Fin (Fintype.card ι),
        Fintype.orderStatistic k (fun i ↦ P i x) ≤
          ((k : ℕ) + 1 : ℝ) * δ / (Fintype.card ι : ℝ)} := by
  classical
  let H : ι → Set (Measure 𝒳) := fun _ ↦ Set.univ
  have htrue : trueNulls H μ = Finset.univ := by ext i; simp [H]
  have hfdp (S : Finset ι) : fdp H μ S = if S.Nonempty then (1 : ℝ) else 0 := by
    rw [fdp_def, falseDiscoveries_def, htrue, Finset.inter_univ]
    by_cases hS : S.Nonempty
    · have hpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
      have hmax : max (#S : ℝ) 1 = (#S : ℝ) := max_eq_left (by exact_mod_cast hS.card_pos)
      simp only [hS, ↓reduceIte, hmax, div_self hpos.ne']
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]
  have hset_eq :
      {x | (bhRejectionSet δ (fun i ↦ P i x)).Nonempty} =
        {x | 1 ≤ bhCount δ (fun i ↦ P i x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.nonempty_iff_ne_empty, bhRejectionSet_def, ne_eq,
      stepUpSet_eq_empty_iff, bhCount_def]
    omega
  have hmeas : MeasurableSet {x | (bhRejectionSet δ (fun i ↦ P i x)).Nonempty} := by
    rw [hset_eq]
    exact measurableSet_le measurable_const (measurable_bhCount δ hP_meas)
  have hset_simes :
      {x | (bhRejectionSet δ (fun i ↦ P i x)).Nonempty} =
        {x | ∃ k : Fin (Fintype.card ι),
          Fintype.orderStatistic k (fun i ↦ P i x) ≤
            ((k : ℕ) + 1 : ℝ) * δ / (Fintype.card ι : ℝ)} := by
    ext x
    exact (exists_orderStatistic_le_bhThreshold_iff_nonempty δ (fun i ↦ P i x)).symm
  rw [fdr_def]
  change ∫ x, fdp H μ (bhRejectionSet δ (fun i ↦ P i x)) ∂μ = _
  simp_rw [hfdp]
  rw [integral_ite_const hmeas 1, mul_one, hset_simes]

/-- Simes's inequality under leave-one-out coordinate independence: for `0 ≤ δ` and super-uniform
measurable `p`-values `(P i)` where each `P i` is independent of `(P j)_{j ≠ i}`, the probability
that some order statistic `P_{(k)}` falls at or below `(k + 1) * δ / #ι` is at most `δ`. -/
theorem simes_inequality_of_leaveOneOutIndep {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {δ : ℝ} (hδ0 : 0 ≤ δ)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ∀ i : ι, IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.1 x) μ)
    (hP_super : ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    μ.real {x | ∃ k : Fin (Fintype.card ι),
      Fintype.orderStatistic k (fun i ↦ P i x) ≤
        ((k : ℕ) + 1 : ℝ) * δ / (Fintype.card ι : ℝ)} ≤ δ := by
  classical
  let H : ι → Set (Measure 𝒳) := fun _ ↦ Set.univ
  have htrue : trueNulls H μ = Finset.univ := by ext i; simp [H]
  rw [← fdr_globalNull_bh_eq_measureReal_simes (δ := δ) hP_meas]
  have hfdr := fdr_bhRejectionSet_le H hδ0 hP_meas (fun i _ ↦ hP_indep i)
    (fun i _ u hu ↦ hP_super i u hu)
  rw [htrue, Finset.card_univ] at hfdr
  refine hfdr.trans ?_
  by_cases hι : Fintype.card ι = 0
  · simp [hι, hδ0]
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hι)
    have hmax : max (Fintype.card ι : ℝ) 1 = (Fintype.card ι : ℝ) :=
      max_eq_left (by exact_mod_cast Nat.pos_of_ne_zero hι)
    rw [hmax, mul_div_cancel_right₀ δ hpos.ne']

/-- Simes's (1986) inequality: for `0 ≤ δ` and mutually independent super-uniform measurable
`p`-values `(P i)`, the probability that `P_{(k)} ≤ (k + 1) * δ / #ι` for some `k` is at most
`δ`. -/
theorem simes_inequality {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {δ : ℝ} (hδ0 : 0 ≤ δ) {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun P μ)
    (hP_super : ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    μ.real {x | ∃ k : Fin (Fintype.card ι),
      Fintype.orderStatistic k (fun i ↦ P i x) ≤
        ((k : ℕ) + 1 : ℝ) * δ / (Fintype.card ι : ℝ)} ≤ δ := by
  have : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  refine simes_inequality_of_leaveOneOutIndep hδ0 hP_meas (fun i ↦ ?_) hP_super
  have hdisj : Disjoint ({i} : Set ι) {j | j ≠ i} :=
    Set.disjoint_singleton_left.mpr fun h ↦ h rfl
  have hind := hP_indep.indepFun_set {i} {j | j ≠ i} hdisj hP_meas
  exact hind.comp (measurable_pi_apply (⟨i, Set.mem_singleton i⟩ : ↥({i} : Set ι)))
    (Measurable.of_eval fun (j : {j : ι // j ≠ i}) ↦
      measurable_pi_apply (⟨j.1, j.2⟩ : ↥({j : ι | j ≠ i})))

/-- Simes's (1986) exact uniform identity: on a nonempty finite family of mutually independent
uniform `[0, 1]` `p`-values at level `δ ∈ [0, 1]`, the Simes rejection probability equals `δ`
exactly. -/
theorem simes_equality {ι 𝒳 : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun P μ)
    (hP_unif : ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} = u) :
    μ.real {x | ∃ k : Fin (Fintype.card ι),
      Fintype.orderStatistic k (fun i ↦ P i x) ≤
        ((k : ℕ) + 1 : ℝ) * δ / (Fintype.card ι : ℝ)} = δ := by
  classical
  have : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  let H : ι → Set (Measure 𝒳) := fun _ ↦ Set.univ
  have htrue : trueNulls H μ = Finset.univ := by ext i; simp [H]
  rw [← fdr_globalNull_bh_eq_measureReal_simes (δ := δ) hP_meas]
  have hfdr := fdr_bhRejectionSet_eq_of_iIndepFun H hδ0 hδ1 hP_meas hP_indep
    (fun i _ u hu ↦ hP_unif i u hu)
  rw [htrue, Finset.card_univ] at hfdr
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hfdr, mul_div_cancel_right₀ δ hpos.ne']

end Simes

/-! ### Heterogeneous step-up FDR control (Döhler--Durand--Roquain 2018) -/

section HeterogeneousStepUp

section Defs

variable {ι : Type*}

/-- The heterogeneous step-up ratio `F i t / (1 - F i s)` appearing in Condition `(C1)` of
Döhler--Durand--Roquain (2018). -/
noncomputable def heteroStepUpRatio (F : ι → ℝ → ℝ) (s t : ℝ) (i : ι) : ℝ :=
  F i t / (1 - F i s)

/-- Definitional equality for `heteroStepUpRatio`. -/
theorem heteroStepUpRatio_def (F : ι → ℝ → ℝ) (s t : ℝ) (i : ι) :
    heteroStepUpRatio F s t i = F i t / (1 - F i s) := by
  rfl

/-- Nonnegativity of `heteroStepUpRatio F s t i` when `0 ≤ F i t` and `F i s < 1`. -/
theorem heteroStepUpRatio_nonneg {F : ι → ℝ → ℝ} {s t : ℝ} {i : ι}
    (h0 : 0 ≤ F i t) (h1 : F i s < 1) : 0 ≤ heteroStepUpRatio F s t i := by
  rw [heteroStepUpRatio_def]
  exact div_nonneg h0 (sub_pos.mpr h1).le

/-- Condition `(C1)` of Döhler--Durand--Roquain (2018) for null CDF family `F`, active hypothesis
subset `U`, target FDR level `α`, and threshold sequence `τ`:
1. `F i (τ #U) < 1` for every `i ∈ U`;
2. for every `k ∈ {1, ..., #U}` and every `A ⊆ U` of cardinality `#U - k + 1`,
   `(∑ i ∈ A, F i (τ k) / (1 - F i (τ #U))) / k ≤ α`. -/
def SatisfiesConditionC1 (F : ι → ℝ → ℝ) (U : Finset ι) (α : ℝ) (τ : ℕ → ℝ) : Prop :=
  (∀ i ∈ U, F i (τ #U) < 1) ∧
    ∀ k ∈ Finset.Icc 1 #U, ∀ A ⊆ U, #A = #U - k + 1 →
      (∑ i ∈ A, heteroStepUpRatio F (τ #U) (τ k) i) / (k : ℝ) ≤ α

/-- Definitional equality for `SatisfiesConditionC1`. -/
theorem satisfiesConditionC1_def (F : ι → ℝ → ℝ) (U : Finset ι) (α : ℝ) (τ : ℕ → ℝ) :
    SatisfiesConditionC1 F U α τ =
      ((∀ i ∈ U, F i (τ #U) < 1) ∧
        ∀ k ∈ Finset.Icc 1 #U, ∀ A ⊆ U, #A = #U - k + 1 →
          (∑ i ∈ A, heteroStepUpRatio F (τ #U) (τ k) i) / (k : ℝ) ≤ α) := by
  rfl

/-- Characterization of `SatisfiesConditionC1`. -/
@[simp, grind =]
theorem satisfiesConditionC1_iff (F : ι → ℝ → ℝ) (U : Finset ι) (α : ℝ) (τ : ℕ → ℝ) :
    SatisfiesConditionC1 F U α τ ↔
      (∀ i ∈ U, F i (τ #U) < 1) ∧
        ∀ k ∈ Finset.Icc 1 #U, ∀ A ⊆ U, #A = #U - k + 1 →
          (∑ i ∈ A, heteroStepUpRatio F (τ #U) (τ k) i) / (k : ℝ) ≤ α := by
  rfl

/-- Linear step-up rejection count restricted to a finite hypothesis subset `U : Finset ι`. -/
noncomputable def stepUpCountOn (U : Finset ι) (τ : ℕ → ℝ) (p : ι → ℝ) : ℕ :=
  stepUpCount τ (fun i : ↥U ↦ p i.1)

/-- Definitional equality for `stepUpCountOn`. -/
theorem stepUpCountOn_def (U : Finset ι) (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpCountOn U τ p = stepUpCount τ (fun i : ↥U ↦ p i.1) := by
  rfl

/-- Linear step-up rejection set restricted to a finite hypothesis subset `U : Finset ι`. -/
noncomputable def stepUpSetOn (U : Finset ι) (τ : ℕ → ℝ) (p : ι → ℝ) : Finset ι :=
  (stepUpSet τ (fun i : ↥U ↦ p i.1)).map (Function.Embedding.subtype (· ∈ U))

/-- Definitional equality for `stepUpSetOn`. -/
theorem stepUpSetOn_def (U : Finset ι) (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpSetOn U τ p =
      (stepUpSet τ (fun i : ↥U ↦ p i.1)).map (Function.Embedding.subtype (· ∈ U)) := by
  rfl

/-- Membership characterization for `stepUpSetOn`. -/
@[simp, grind =]
theorem mem_stepUpSetOn_iff (U : Finset ι) (τ : ℕ → ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ stepUpSetOn U τ p ↔
      i ∈ U ∧ 0 < stepUpCountOn U τ p ∧ p i ≤ τ (stepUpCountOn U τ p) := by
  rw [stepUpSetOn_def, stepUpCountOn_def, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_stepUpSet_iff] at ha
    exact ⟨a.2, ha⟩
  · rintro ⟨hiU, hpos, hle⟩
    exact ⟨⟨i, hiU⟩, (mem_stepUpSet_iff _ _ _).mpr ⟨hpos, hle⟩, rfl⟩

/-- The subset-restricted step-up rejection set is always contained in `U`. -/
theorem stepUpSetOn_subset (U : Finset ι) (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpSetOn U τ p ⊆ U := fun i hi ↦
  ((mem_stepUpSetOn_iff U τ p i).mp hi).1

/-- The subset-restricted step-up rejection count is bounded above by `#U`. -/
theorem stepUpCountOn_le_card (U : Finset ι) (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpCountOn U τ p ≤ #U := by
  rw [stepUpCountOn_def]
  exact (stepUpCount_le_card τ (fun i : ↥U ↦ p i.1)).trans_eq (Fintype.card_coe U)

/-- The subset-restricted step-up rejection set is empty if and only if its count is `0`. -/
theorem stepUpSetOn_eq_empty_iff (U : Finset ι) (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpSetOn U τ p = ∅ ↔ stepUpCountOn U τ p = 0 := by
  rw [stepUpSetOn_def, stepUpCountOn_def, Finset.map_eq_empty, stepUpSet_eq_empty_iff]

/-- Self-consistency of `stepUpSetOn`: for thresholds nondecreasing on `{1, ..., #U}`,
`#(stepUpSetOn U τ p) = stepUpCountOn U τ p`. -/
theorem card_stepUpSetOn {U : Finset ι} {τ : ℕ → ℝ} (hτ : MonotoneOn τ (Set.Icc 1 #U))
    (p : ι → ℝ) : #(stepUpSetOn U τ p) = stepUpCountOn U τ p := by
  rw [stepUpSetOn_def, Finset.card_map, stepUpCountOn_def]
  exact card_stepUpSet (by simpa only [Fintype.card_coe] using hτ) (fun i : ↥U ↦ p i.1)

/-- Restricting `stepUpCountOn` to `Finset.univ` recovers `stepUpCount`. -/
theorem stepUpCountOn_univ [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpCountOn Finset.univ τ p = stepUpCount τ p := by
  classical
  rw [stepUpCountOn_def, stepUpCount_def, stepUpCount_def]
  have hcard_univ : Fintype.card ↥(Finset.univ : Finset ι) = Fintype.card ι := by
    rw [Fintype.card_coe, Finset.card_univ]
  rw [hcard_univ]
  refine Finset.sup_congr rfl fun k _ ↦ ?_
  have hcard :
      #(@Finset.filter ↥(Finset.univ : Finset ι) (fun i ↦ p i.1 ≤ τ k)
        (Classical.decPred _) Finset.univ) =
      #(@Finset.filter ι (fun i ↦ p i ≤ τ k) (Classical.decPred _) Finset.univ) :=
    Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, Finset.mem_univ i⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, rfl⟩)
  simp only [hcard]

/-- Restricting `stepUpSetOn` to `Finset.univ` recovers `stepUpSet`. -/
theorem stepUpSetOn_univ [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpSetOn Finset.univ τ p = stepUpSet τ p := by
  ext i
  simp [mem_stepUpSetOn_iff, mem_stepUpSet_iff, stepUpCountOn_univ]

/-- Measurability of `stepUpCountOn` from measurability of `p`-values on `U`. -/
theorem measurable_stepUpCountOn {𝒳 : Type*} [MeasurableSpace 𝒳] (U : Finset ι)
    (τ : ℕ → ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i ∈ U, Measurable (P i)) :
    Measurable fun x ↦ stepUpCountOn U τ (fun i ↦ P i x) :=
  measurable_stepUpCount τ fun i : ↥U ↦ hP i.1 i.2

/-- Measurability of `stepUpSetOn` from measurability of `p`-values on `U`. -/
theorem measurable_stepUpSetOn {𝒳 : Type*} [MeasurableSpace 𝒳] (U : Finset ι)
    (τ : ℕ → ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i ∈ U, Measurable (P i)) :
    Measurable fun x ↦ stepUpSetOn U τ (fun i ↦ P i x) := by
  have hmap : Measurable
      (fun S : Finset ↥U ↦ S.map (Function.Embedding.subtype (· ∈ U))) :=
    Measurable.of_discrete
  exact hmap.comp (measurable_stepUpSet τ fun i : ↥U ↦ hP i.1 i.2)

end Defs

/-! ### Private auxiliary lemmas for Döhler--Durand--Roquain FDR control -/

private theorem indepFun_leaveOneOut {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] {μ : Measure 𝒳} (τ : ℕ → ℝ) {P : ι → 𝒳 → ℝ} {i : ι}
    (h_ind : IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.1 x) μ) :
    IndepFun (P i) (fun x ↦ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i) μ := by
  let ψ : ({j : ι // j ≠ i} → ℝ) → ℕ :=
    fun q ↦ stepUpLeaveOneOutCount τ (fun j ↦ if h : j = i then 0 else q ⟨j, h⟩) i
  have hψ : Measurable ψ :=
    measurable_stepUpLeaveOneOutCount τ (fun j ↦ by
      by_cases hji : j = i
      · simp only [hji, ↓reduceDIte]; exact measurable_const
      · simp only [hji, ↓reduceDIte]; exact measurable_pi_apply (⟨j, hji⟩ : {j : ι // j ≠ i})) i
  have h_eq : (fun x ↦ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i) =
      ψ ∘ (fun x (j : {j : ι // j ≠ i}) ↦ P j.1 x) := by
    ext x
    exact stepUpLeaveOneOutCount_congr τ fun j hj ↦ by simp [hj]
  rw [h_eq]
  exact h_ind.comp measurable_id hψ

private theorem indepFun_prod_right_of_indepFun_prod_left
    {𝒳 α β γ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure 𝒳} [IsFiniteMeasure μ]
    {X : 𝒳 → α} {Y : 𝒳 → β} {Z : 𝒳 → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXY : IndepFun X Y μ) (hXYZ : IndepFun (fun x ↦ (X x, Y x)) Z μ) :
    IndepFun X (fun x ↦ (Y x, Z x)) μ := by
  have hYZ : IndepFun Y Z μ := hXYZ.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hZ).aemeasurable,
    hYZ.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable,
    ← Measure.prodAssoc_prod,
    ← hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable,
    ← hXYZ.map_prod_eq_prod_map_map (hX.prodMk hY).aemeasurable hZ.aemeasurable,
    Measure.map_map MeasurableEquiv.prodAssoc.measurable ((hX.prodMk hY).prodMk hZ)]
  rfl

private theorem indepFun_coord_rest_of_iIndepFun_indepFun
    {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] (I₀ : Finset ι)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hI₀_indep : iIndepFun (fun (i : ↥I₀) x ↦ P i.1 x) μ)
    (h_block : IndepFun (fun x (i : ↥I₀) ↦ P i.1 x) (fun x (j : ↥I₀ᶜ) ↦ P j.1 x) μ)
    {i : ι} (hi : i ∈ I₀) :
    IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.1 x) μ := by
  let X : 𝒳 → ℝ := P i
  let Y : 𝒳 → ({j : ↥I₀ // j.1 ≠ i} → ℝ) := fun x j ↦ P j.1.1 x
  let Z : 𝒳 → (↥I₀ᶜ → ℝ) := fun x j ↦ P j.1 x
  have hX : Measurable X := hP_meas i
  have hY : Measurable Y := Measurable.of_eval fun j ↦ hP_meas j.1.1
  have hZ : Measurable Z := Measurable.of_eval fun j ↦ hP_meas j.1
  have hXY : IndepFun X Y μ := by
    have hdisj : Disjoint ({(⟨i, hi⟩ : ↥I₀)} : Set ↥I₀) {k : ↥I₀ | k.1 ≠ i} :=
      Set.disjoint_singleton_left.mpr fun h ↦ h rfl
    have hind := hI₀_indep.indepFun_set {⟨i, hi⟩} {k : ↥I₀ | k.1 ≠ i} hdisj
      (fun k ↦ hP_meas k.1)
    exact hind.comp
      (measurable_pi_apply (⟨⟨i, hi⟩, Set.mem_singleton _⟩ : ↥({(⟨i, hi⟩ : ↥I₀)} : Set ↥I₀)))
      (Measurable.of_eval fun (j : {j : ↥I₀ // j.1 ≠ i}) ↦
        measurable_pi_apply (⟨j.1, j.2⟩ : ↥({k : ↥I₀ | k.1 ≠ i})))
  have hXYZ : IndepFun (fun x ↦ (X x, Y x)) Z μ := by
    let ψ : (↥I₀ → ℝ) → ℝ × ({j : ↥I₀ // j.1 ≠ i} → ℝ) :=
      fun f ↦ (f ⟨i, hi⟩, fun j ↦ f j.1)
    have hψ : Measurable ψ :=
      (measurable_pi_apply (⟨i, hi⟩ : ↥I₀)).prodMk
        (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)
    exact h_block.comp hψ measurable_id
  have hX_YZ : IndepFun X (fun x ↦ (Y x, Z x)) μ :=
    indepFun_prod_right_of_indepFun_prod_left hX hY hZ hXY hXYZ
  let φ : (({j : ↥I₀ // j.1 ≠ i} → ℝ) × (↥I₀ᶜ → ℝ)) → ({j : ι // j ≠ i} → ℝ) :=
    fun yz j ↦ if hj : j.1 ∈ I₀ then yz.1 ⟨⟨j.1, hj⟩, j.2⟩
      else yz.2 ⟨j.1, Finset.mem_compl.mpr hj⟩
  have hφ : Measurable φ := Measurable.of_eval fun j ↦ by
    dsimp only [φ]
    split_ifs with hj
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd
  have hcomp : φ ∘ (fun x ↦ (Y x, Z x)) = fun x (j : {j : ι // j ≠ i}) ↦ P j.1 x := by
    ext x j
    dsimp only [Function.comp_apply, φ, Y, Z]
    split_ifs <;> rfl
  rw [← hcomp]
  exact hX_YZ.comp measurable_id hφ

private theorem stepUp_fdp_pointwise_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I₀ : Finset ι) {τ : ℕ → ℝ} (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι))) (p : ι → ℝ) :
    (#(stepUpSet τ p ∩ I₀) : ℝ) / max (#(stepUpSet τ p) : ℝ) 1 =
      ∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
        if p i ≤ τ k ∧ stepUpLeaveOneOutCount τ p i = k then (k : ℝ)⁻¹ else 0 := by
  classical
  by_cases hne : (stepUpSet τ p).Nonempty
  · set m := #(stepUpSet τ p)
    have hm₁ : 1 ≤ m := Finset.Nonempty.card_pos hne
    have hm_max : max (m : ℝ) 1 = (m : ℝ) := max_eq_left (by exact_mod_cast hm₁)
    have hfilter_eq : stepUpSet τ p ∩ I₀ = I₀.filter (· ∈ stepUpSet τ p) := by
      rw [Finset.inter_comm, Finset.filter_mem_eq_inter]
    rw [hm_max, div_eq_mul_inv, hfilter_eq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_k :
        (∑ k ∈ Finset.Icc 1 (Fintype.card ι),
          if p i ≤ τ k ∧ stepUpLeaveOneOutCount τ p i = k then (k : ℝ)⁻¹ else 0) =
        ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
          if i ∈ stepUpSet τ p ∧ m = k then (k : ℝ)⁻¹ else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have heq := mem_stepUpSet_and_card_eq_iff hτ p hk.1 hk.2 (i := i)
      simp only [m, heq]
    rw [hsum_k]
    by_cases hi : i ∈ stepUpSet τ p
    · simp only [hi, true_and, ↓reduceIte, Nat.cast_one, one_mul]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm.symm]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hm₁, Finset.card_le_univ _⟩) hnot
    · simp [hi]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [hne, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_div]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hfalse : ¬ (p i ≤ τ k ∧ stepUpLeaveOneOutCount τ p i = k) := fun h ↦
      Finset.notMem_empty i (hne ▸ ((mem_stepUpSet_and_card_eq_iff hτ p hk.1 hk.2).mpr h).1)
    simp [hfalse]

private noncomputable def stepUpPlusCount {ι : Type*} [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ) : ℕ := by
  classical
  exact (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
    if k ≤ 1 + #(Finset.univ.filter fun j ↦ p j ≤ τ k) then k else 0

private theorem stepUpPlusCount_le_card {ι : Type*} [Fintype ι] (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpPlusCount τ p ≤ Fintype.card ι := by
  classical
  unfold stepUpPlusCount
  refine Finset.sup_le fun k hk ↦ ?_
  split_ifs
  · exact (Finset.mem_Icc.mp hk).2
  · exact Nat.zero_le _

private theorem one_le_stepUpPlusCount {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ : ℕ → ℝ) (p : ι → ℝ) : 1 ≤ stepUpPlusCount τ p := by
  classical
  unfold stepUpPlusCount
  have hmem : 1 ∈ Finset.Icc 1 (Fintype.card ι) := Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩
  have hle := Finset.le_sup (f := fun k ↦
    if k ≤ 1 + #(Finset.univ.filter fun j ↦ p j ≤ τ k) then k else 0) hmem
  have h1 : 1 ≤ 1 + #(Finset.univ.filter fun j ↦ p j ≤ τ 1) := by omega
  simpa [h1] using hle

private theorem stepUpPlusCount_le_one_add_card_filter {ι : Type*} [Fintype ι] [Nonempty ι]
    (τ : ℕ → ℝ) (p : ι → ℝ) :
    stepUpPlusCount τ p ≤
      1 + #(Finset.univ.filter fun j ↦ p j ≤ τ (stepUpPlusCount τ p)) := by
  classical
  have hne : (Finset.Icc 1 (Fintype.card ι)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Fintype.card_pos⟩⟩
  have hpos : 0 < stepUpPlusCount τ p := one_le_stepUpPlusCount τ p
  unfold stepUpPlusCount at hpos ⊢
  obtain ⟨k, _, hkeq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 (Fintype.card ι)) hne
    fun m ↦ if m ≤ 1 + #(Finset.univ.filter fun j ↦ p j ≤ τ m) then m else 0
  change _ = _ at hkeq
  split_ifs at hkeq with hcond
  · rw [hkeq]; convert hcond
  · omega

private theorem stepUpLeaveOneOutCount_eq_stepUpPlusCount_of_gt {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {τ : ℕ → ℝ} (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι)))
    {p : ι → ℝ} {i : ι} (hgt : τ (Fintype.card ι) < p i) :
    stepUpLeaveOneOutCount τ p i = stepUpPlusCount τ p := by
  classical
  rw [stepUpLeaveOneOutCount_def]
  unfold stepUpPlusCount
  refine Finset.sup_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hτk : τ k ≤ τ (Fintype.card ι) :=
    hτ ⟨hk.1, hk.2⟩ ⟨Fintype.card_pos, le_rfl⟩ hk.2
  have hnotle : ¬ (p i ≤ τ k) := not_le_of_gt (lt_of_le_of_lt hτk hgt)
  have hfilt :
      @Finset.filter ι (fun j ↦ p j ≤ τ k) (Classical.decPred _) (Finset.univ.erase i) =
        Finset.univ.filter fun j ↦ p j ≤ τ k := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [hnotle]
    · simp [hji]
  simp only [hfilt]

private theorem card_filter_gt_le_of_stepUpPlusCount {ι : Type*} [Fintype ι] [Nonempty ι]
    {τ : ℕ → ℝ} (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι))) (p : ι → ℝ) :
    #(Finset.univ.filter fun j : ι ↦ τ (Fintype.card ι) < p j) ≤
      Fintype.card ι - stepUpPlusCount τ p + 1 := by
  classical
  set K := stepUpPlusCount τ p
  have hK₁ : 1 ≤ K := one_le_stepUpPlusCount τ p
  have hK₂ : K ≤ Fintype.card ι := stepUpPlusCount_le_card τ p
  have hτK : τ K ≤ τ (Fintype.card ι) := hτ ⟨hK₁, hK₂⟩ ⟨Fintype.card_pos, le_rfl⟩ hK₂
  have hsub :
      (Finset.univ.filter fun j : ι ↦ p j ≤ τ K) ⊆
        Finset.univ.filter fun j : ι ↦ p j ≤ τ (Fintype.card ι) := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.trans hτK⟩
  have hle_filt : K ≤ 1 + #(Finset.univ.filter fun j : ι ↦ p j ≤ τ (Fintype.card ι)) :=
    (stepUpPlusCount_le_one_add_card_filter τ p).trans
      (Nat.add_le_add_left (Finset.card_le_card hsub) 1)
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (fun j : ι ↦ p j ≤ τ (Fintype.card ι))
  simp only [not_le, Finset.card_univ] at hsum
  omega

private theorem stepUp_gt_sum_le_of_conditionC1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (I₀ : Finset ι) {F : ι → ℝ → ℝ} {α : ℝ} {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι)))
    (hF_nonneg : ∀ i, ∀ k ∈ Finset.Icc 1 (Fintype.card ι), 0 ≤ F i (τ k))
    (hC1 : SatisfiesConditionC1 F Finset.univ α τ) (p : ι → ℝ) :
    (∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 (Fintype.card ι),
      if τ (Fintype.card ι) < p i ∧ stepUpLeaveOneOutCount τ p i = k
      then (k : ℝ)⁻¹ * heteroStepUpRatio F (τ (Fintype.card ι)) (τ k) i else 0) ≤ α := by
  classical
  set m := Fintype.card ι
  set K := stepUpPlusCount τ p
  have hK₁ : 1 ≤ K := one_le_stepUpPlusCount τ p
  have hK₂ : K ≤ m := stepUpPlusCount_le_card τ p
  have hK_mem : K ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hK₁, hK₂⟩
  let B : Finset ι := I₀.filter fun i ↦ τ m < p i
  have hsum_eq :
      (∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 m,
        if τ m < p i ∧ stepUpLeaveOneOutCount τ p i = k
        then (k : ℝ)⁻¹ * heteroStepUpRatio F (τ m) (τ k) i else 0) =
        (∑ i ∈ B, heteroStepUpRatio F (τ m) (τ K) i) / (K : ℝ) := by
    rw [div_eq_mul_inv, mul_comm, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hgt : τ m < p i
    · have hloo : stepUpLeaveOneOutCount τ p i = K :=
        stepUpLeaveOneOutCount_eq_stepUpPlusCount_of_gt hτ hgt
      simp only [hgt, true_and, hloo, ↓reduceIte]
      rw [Finset.sum_eq_single K]
      · simp
      · intro k _ hkK; simp [hkK.symm]
      · intro hnot; exact absurd hK_mem hnot
    · simp [hgt]
  rw [hsum_eq]
  have hB_le : #B ≤ m - K + 1 := by
    refine (Finset.card_le_card ?_).trans (card_filter_gt_le_of_stepUpPlusCount hτ p)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  have hrem_le : (m - K + 1) - #B ≤ #Bᶜ := by
    have hcompl := Finset.card_add_card_compl B
    omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hrem_le
  let A : Finset ι := B ∪ C
  have hdisj : Disjoint B C := disjoint_compl_right.mono_right hCsub
  have hAcard : #A = #(Finset.univ : Finset ι) - K + 1 := by
    rw [Finset.card_union_of_disjoint hdisj, hCcard, Finset.card_univ]
    omega
  have hsum_BA :
      ∑ i ∈ B, heteroStepUpRatio F (τ m) (τ K) i ≤
        ∑ i ∈ A, heteroStepUpRatio F (τ m) (τ K) i :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun i _ _ ↦
      heteroStepUpRatio_nonneg (hF_nonneg i K hK_mem)
        (by simpa [m] using hC1.1 i (Finset.mem_univ i))
  have hC1_A : (∑ i ∈ A, heteroStepUpRatio F (τ m) (τ K) i) / (K : ℝ) ≤ α := by
    simpa [m] using hC1.2 K (by simpa [m] using hK_mem) A (Finset.subset_univ A) hAcard
  exact (div_le_div_of_nonneg_right hsum_BA (Nat.cast_nonneg K)).trans hC1_A

private theorem measureReal_gt_eq_one_sub_le {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {f : 𝒳 → ℝ} (hf : Measurable f) (c : ℝ) :
    μ.real {x | c < f x} = 1 - μ.real {x | f x ≤ c} := by
  have hcompl : {x | c < f x} = {x | f x ≤ c}ᶜ := by
    ext x; simp [not_le]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le hf measurable_const)]

/-! ### Döhler--Durand--Roquain heterogeneous step-up FDR control -/

section MainTheorems

/-- Döhler--Durand--Roquain (2018) heterogeneous step-up FDR bound for an arbitrary null subset
`I₀ : Finset ι`: under Condition `(C1)` at level `α ≥ 0` for nondecreasing thresholds `τ` and
nonnegative null CDF bounds `F`, if each null `P i` (`i ∈ I₀`) is dominated by `F i` at
`τ 1, ..., τ #ι` and independent of `(P j)_{j ≠ i}`, then the expected false discovery proportion
of `stepUpSet τ` is at most `α`. -/
theorem integral_stepUp_fdp_le_of_conditionC1
    {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] (I₀ : Finset ι)
    {F : ι → ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι)))
    (hF_nonneg : ∀ i, ∀ k ∈ Finset.Icc 1 (Fintype.card ι), 0 ≤ F i (τ k))
    (hC1 : SatisfiesConditionC1 F Finset.univ α τ)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ∀ i ∈ I₀, IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.1 x) μ)
    (hP_dom : ∀ i ∈ I₀, ∀ k ∈ Finset.Icc 1 (Fintype.card ι),
      μ.real {x | P i x ≤ τ k} ≤ F i (τ k)) :
    ∫ x, (#(stepUpSet τ (fun i ↦ P i x) ∩ I₀) : ℝ) /
        max (#(stepUpSet τ (fun i ↦ P i x)) : ℝ) 1 ∂μ ≤ α := by
  classical
  by_cases hι : IsEmpty ι
  · have hI₀ : I₀ = ∅ := Finset.eq_empty_of_isEmpty I₀
    have hem (x : 𝒳) : stepUpSet τ (fun i ↦ P i x) = ∅ := Finset.eq_empty_of_isEmpty _
    simpa [hI₀, hem] using hα
  · rw [not_isEmpty_iff] at hι
    set m := Fintype.card ι
    have hm_mem : m ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨Fintype.card_pos, le_rfl⟩
    have hF_lt_one (i : ι) : F i (τ m) < 1 := by simpa [m] using hC1.1 i (Finset.mem_univ i)
    have hAB_meas (i : ι) (k : ℕ) :
        MeasurableSet {x | P i x ≤ τ k ∧ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} :=
      (measurableSet_le (hP_meas i) measurable_const).inter
        (measurableSet_eq_fun (measurable_stepUpLeaveOneOutCount τ hP_meas i) measurable_const)
    have hGT_meas (i : ι) (k : ℕ) :
        MeasurableSet {x | τ m < P i x ∧ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} :=
      (measurableSet_lt measurable_const (hP_meas i)).inter
        (measurableSet_eq_fun (measurable_stepUpLeaveOneOutCount τ hP_meas i) measurable_const)
    have hlhs_eq :
        ∫ x, (#(stepUpSet τ (fun i ↦ P i x) ∩ I₀) : ℝ) /
            max (#(stepUpSet τ (fun i ↦ P i x)) : ℝ) 1 ∂μ =
          ∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 m,
            (k : ℝ)⁻¹ * μ.real {x | P i x ≤ τ k} *
              μ.real {x | stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} := by
      simp_rw [stepUp_fdp_pointwise_eq_sum I₀ hτ]
      rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
        MeasureTheory.integrable_finsetSum _ fun k _ ↦
          integrable_ite_const (hAB_meas i k) (k : ℝ)⁻¹]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [MeasureTheory.integral_finsetSum _ fun k _ ↦
        integrable_ite_const (hAB_meas i k) (k : ℝ)⁻¹]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_ite_const (hAB_meas i k)]
      have hAB := (indepFun_leaveOneOut τ (hP_indep i hi)).measure_inter_preimage_eq_mul
        (Set.Iic (τ k)) {k} measurableSet_Iic (measurableSet_singleton k)
      change μ {x | P i x ≤ τ k ∧ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} =
        μ {x | P i x ≤ τ k} * μ {x | stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} at hAB
      simp only [Measure.real, hAB, ENNReal.toReal_mul]; ring
    have hterm_le (i : ι) (hi : i ∈ I₀) (k : ℕ) (hk : k ∈ Finset.Icc 1 m) :
        (k : ℝ)⁻¹ * μ.real {x | P i x ≤ τ k} *
            μ.real {x | stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} ≤
          ∫ x, (if τ m < P i x ∧ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k
            then (k : ℝ)⁻¹ * heteroStepUpRatio F (τ m) (τ k) i else 0) ∂μ := by
      have h1m_pos : 0 < 1 - F i (τ m) := sub_pos.mpr (hF_lt_one i)
      have hgt_ge : 1 - F i (τ m) ≤ μ.real {x | τ m < P i x} := by
        rw [measureReal_gt_eq_one_sub_le (hP_meas i) (τ m)]
        linarith [hP_dom i hi m hm_mem]
      have hprob_le :
          μ.real {x | P i x ≤ τ k} ≤
            heteroStepUpRatio F (τ m) (τ k) i * μ.real {x | τ m < P i x} :=
        calc
          μ.real {x | P i x ≤ τ k} ≤ F i (τ k) := hP_dom i hi k hk
          _ = heteroStepUpRatio F (τ m) (τ k) i * (1 - F i (τ m)) := by
              rw [heteroStepUpRatio_def, div_mul_cancel₀ _ h1m_pos.ne']
          _ ≤ heteroStepUpRatio F (τ m) (τ k) i * μ.real {x | τ m < P i x} :=
              mul_le_mul_of_nonneg_left hgt_ge
                (heteroStepUpRatio_nonneg (hF_nonneg i k hk) (hF_lt_one i))
      have hGT := (indepFun_leaveOneOut τ (hP_indep i hi)).measure_inter_preimage_eq_mul
        (Set.Ioi (τ m)) {k} measurableSet_Ioi (measurableSet_singleton k)
      change μ {x | τ m < P i x ∧ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} =
        μ {x | τ m < P i x} * μ {x | stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} at hGT
      rw [integral_ite_const (hGT_meas i k)]
      have hmul_eq :
          μ.real {x | τ m < P i x ∧ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} *
              ((k : ℝ)⁻¹ * heteroStepUpRatio F (τ m) (τ k) i) =
            (k : ℝ)⁻¹ * (heteroStepUpRatio F (τ m) (τ k) i * μ.real {x | τ m < P i x}) *
              μ.real {x | stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} := by
        simp only [Measure.real, hGT, ENNReal.toReal_mul]; ring
      rw [hmul_eq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprob_le (by positivity))
        MeasureTheory.measureReal_nonneg
    have hrhs_int :
        Integrable (fun x ↦ ∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 m,
          if τ m < P i x ∧ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k
          then (k : ℝ)⁻¹ * heteroStepUpRatio F (τ m) (τ k) i else 0) μ :=
      MeasureTheory.integrable_finsetSum _ fun i _ ↦
        MeasureTheory.integrable_finsetSum _ fun k _ ↦
          integrable_ite_const (hGT_meas i k) _
    calc
      ∫ x, (#(stepUpSet τ (fun i ↦ P i x) ∩ I₀) : ℝ) /
            max (#(stepUpSet τ (fun i ↦ P i x)) : ℝ) 1 ∂μ
          = ∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 m,
              (k : ℝ)⁻¹ * μ.real {x | P i x ≤ τ k} *
                μ.real {x | stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k} := hlhs_eq
      _ ≤ ∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 m,
              ∫ x, (if τ m < P i x ∧ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k
                then (k : ℝ)⁻¹ * heteroStepUpRatio F (τ m) (τ k) i else 0) ∂μ :=
            Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun k hk ↦ hterm_le i hi k hk
      _ = ∫ x, (∑ i ∈ I₀, ∑ k ∈ Finset.Icc 1 m,
              if τ m < P i x ∧ stepUpLeaveOneOutCount τ (fun j ↦ P j x) i = k
              then (k : ℝ)⁻¹ * heteroStepUpRatio F (τ m) (τ k) i else 0) ∂μ := by
            rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
              MeasureTheory.integrable_finsetSum _ fun k _ ↦
                integrable_ite_const (hGT_meas i k) _]
            exact Finset.sum_congr rfl fun i _ ↦
              (MeasureTheory.integral_finsetSum _ fun k _ ↦
                integrable_ite_const (hGT_meas i k) _).symm
      _ ≤ ∫ _, α ∂μ := integral_mono hrhs_int (integrable_const α) fun x ↦
            stepUp_gt_sum_le_of_conditionC1 I₀ hτ hF_nonneg hC1 (fun j ↦ P j x)
      _ = α := by simp

/-- Döhler--Durand--Roquain (2018) heterogeneous step-up FDR bound specialized to `Statistics.fdr`
under leave-one-out independence of each true null `p`-value from the remaining `p`-values. -/
theorem fdr_stepUpSet_le_of_conditionC1
    {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {F : ι → ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι)))
    (hF_nonneg : ∀ i, ∀ k ∈ Finset.Icc 1 (Fintype.card ι), 0 ≤ F i (τ k))
    (hC1 : SatisfiesConditionC1 F Finset.univ α τ)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : ∀ i ∈ trueNulls H μ,
      IndepFun (P i) (fun x (j : {j : ι // j ≠ i}) ↦ P j.1 x) μ)
    (hP_dom : ∀ i ∈ trueNulls H μ, ∀ k ∈ Finset.Icc 1 (Fintype.card ι),
      μ.real {x | P i x ≤ τ k} ≤ F i (τ k)) :
    fdr H μ (fun x ↦ stepUpSet τ (fun i ↦ P i x)) ≤ α := by
  simpa [fdr_def, fdp_def, falseDiscoveries_def] using
    integral_stepUp_fdp_le_of_conditionC1 (trueNulls H μ) hα hτ hF_nonneg hC1 hP_meas hP_indep
      hP_dom

/-- Döhler--Durand--Roquain (2018) heterogeneous step-up FDR bound under mutual independence of
the true-null `p`-values together with independence between the true-null and false-null `p`-value
blocks. -/
theorem fdr_stepUpSet_le_of_conditionC1_of_indep_trueNulls
    {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {F : ι → ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι)))
    (hF_nonneg : ∀ i, ∀ k ∈ Finset.Icc 1 (Fintype.card ι), 0 ≤ F i (τ k))
    (hC1 : SatisfiesConditionC1 F Finset.univ α τ)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep_null : iIndepFun (fun (i : ↥(trueNulls H μ)) x ↦ P i.1 x) μ)
    (hP_indep_alt : IndepFun (fun x (i : ↥(trueNulls H μ)) ↦ P i.1 x)
      (fun x (j : ↥(falseNulls H μ)) ↦ P j.1 x) μ)
    (hP_dom : ∀ i ∈ trueNulls H μ, ∀ k ∈ Finset.Icc 1 (Fintype.card ι),
      μ.real {x | P i x ≤ τ k} ≤ F i (τ k)) :
    fdr H μ (fun x ↦ stepUpSet τ (fun i ↦ P i x)) ≤ α := by
  let ψ : (↥(falseNulls H μ) → ℝ) → (↥(trueNulls H μ)ᶜ → ℝ) :=
    fun f j ↦ f ⟨j.1, by rw [falseNulls_def]; exact j.2⟩
  have hψ : Measurable ψ := Measurable.of_eval fun j ↦
    measurable_pi_apply (⟨j.1, by rw [falseNulls_def]; exact j.2⟩ : ↥(falseNulls H μ))
  have h_block : IndepFun (fun x (i : ↥(trueNulls H μ)) ↦ P i.1 x)
      (fun x (j : ↥(trueNulls H μ)ᶜ) ↦ P j.1 x) μ :=
    hP_indep_alt.comp measurable_id hψ
  exact fdr_stepUpSet_le_of_conditionC1 H hα hτ hF_nonneg hC1 hP_meas
    (fun i hi ↦ indepFun_coord_rest_of_iIndepFun_indepFun (trueNulls H μ) hP_meas
      hP_indep_null h_block hi)
    hP_dom

/-- Döhler--Durand--Roquain (2018) heterogeneous step-up FDR bound under full mutual independence
`iIndepFun P μ`. -/
theorem fdr_stepUpSet_le_of_conditionC1_of_iIndepFun
    {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    {F : ι → ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 1 (Fintype.card ι)))
    (hF_nonneg : ∀ i, ∀ k ∈ Finset.Icc 1 (Fintype.card ι), 0 ≤ F i (τ k))
    (hC1 : SatisfiesConditionC1 F Finset.univ α τ)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_indep : iIndepFun P μ)
    (hP_dom : ∀ i ∈ trueNulls H μ, ∀ k ∈ Finset.Icc 1 (Fintype.card ι),
      μ.real {x | P i x ≤ τ k} ≤ F i (τ k)) :
    fdr H μ (fun x ↦ stepUpSet τ (fun i ↦ P i x)) ≤ α := by
  have : IsProbabilityMeasure μ := hP_indep.isProbabilityMeasure
  refine fdr_stepUpSet_le_of_conditionC1 H hα hτ hF_nonneg hC1 hP_meas (fun i _ ↦ ?_) hP_dom
  have hdisj : Disjoint ({i} : Set ι) {j | j ≠ i} :=
    Set.disjoint_singleton_left.mpr fun h ↦ h rfl
  have hind := hP_indep.indepFun_set {i} {j | j ≠ i} hdisj hP_meas
  exact hind.comp (measurable_pi_apply (⟨i, Set.mem_singleton i⟩ : ↥({i} : Set ι)))
    (Measurable.of_eval fun (j : {j : ι // j ≠ i}) ↦
      measurable_pi_apply (⟨j.1, j.2⟩ : ↥({j : ι | j ≠ i})))

private theorem mem_trueNulls_subtype_iff {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (U : Finset ι) (i : ↥U) :
    i ∈ trueNulls (fun j : ↥U ↦ H j.1) μ ↔ i.1 ∈ trueNulls H μ := by
  rw [mem_trueNulls_iff, mem_trueNulls_iff]

private theorem fdr_stepUpSetOn_eq_subtype {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (U : Finset ι)
    (τ : ℕ → ℝ) (P : ι → 𝒳 → ℝ) :
    fdr H μ (fun x ↦ stepUpSetOn U τ (fun i ↦ P i x)) =
      fdr (fun i : ↥U ↦ H i.1) μ (fun x ↦ stepUpSet τ (fun i : ↥U ↦ P i.1 x)) := by
  rw [fdr_def, fdr_def]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  dsimp only
  rw [fdp_def, fdp_def, falseDiscoveries_def, falseDiscoveries_def, stepUpSetOn_def,
    Finset.card_map]
  congr 2
  refine Finset.card_bij
    (fun i hi ↦ ⟨i, stepUpSetOn_subset U τ (fun k ↦ P k x)
      (by simpa only [stepUpSetOn_def] using (Finset.mem_inter.mp hi).1)⟩)
    (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun j hj ↦ ⟨j.1, ?_, by ext; rfl⟩)
  · rcases Finset.mem_inter.mp hi with ⟨hmap, hnull⟩
    rcases Finset.mem_map.mp hmap with ⟨a, ha, rfl⟩
    exact Finset.mem_inter.mpr ⟨ha, (mem_trueNulls_subtype_iff H μ U _).mpr hnull⟩
  · rcases Finset.mem_inter.mp hj with ⟨hjS, hjnull⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_map.mpr ⟨j, hjS, rfl⟩, (mem_trueNulls_subtype_iff H μ U j).mp hjnull⟩

private theorem satisfiesConditionC1_subtype {ι : Type*} {F : ι → ℝ → ℝ} {U : Finset ι}
    {α : ℝ} {τ : ℕ → ℝ} (hC1 : SatisfiesConditionC1 F U α τ) :
    SatisfiesConditionC1 (fun i : ↥U ↦ F i.1) Finset.univ α τ := by
  have hcard : #(Finset.univ : Finset ↥U) = #U := by
    rw [Finset.card_univ, Fintype.card_coe]
  rw [satisfiesConditionC1_iff] at hC1 ⊢
  rw [hcard]
  refine ⟨fun i _ ↦ hC1.1 i.1 i.2, fun k hk A' _ hA'card ↦ ?_⟩
  let A : Finset ι := A'.map (Function.Embedding.subtype (· ∈ U))
  have hAsub : A ⊆ U := fun i hi ↦ by
    rcases Finset.mem_map.mp hi with ⟨a, _, rfl⟩
    exact a.2
  have hAcard : #A = #U - k + 1 := by
    rw [Finset.card_map, hA'card]
  have hsum :
      ∑ i ∈ A', heteroStepUpRatio (fun j : ↥U ↦ F j.1) (τ #U) (τ k) i =
        ∑ i ∈ A, heteroStepUpRatio F (τ #U) (τ k) i := by
    rw [Finset.sum_map]
    rfl
  rw [hsum]
  exact hC1.2 k hk A hAsub hAcard

/-- Subset-restricted Döhler--Durand--Roquain (2018) heterogeneous step-up FDR bound: running the
heterogeneous step-up procedure on a subset `U : Finset ι` under Condition `(C1)` on `U` controls
the overall false discovery rate at level `α`. -/
theorem fdr_stepUpSetOn_le_of_conditionC1
    {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ] (U : Finset ι)
    {F : ι → ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 1 #U))
    (hF_nonneg : ∀ i ∈ U, ∀ k ∈ Finset.Icc 1 #U, 0 ≤ F i (τ k))
    (hC1 : SatisfiesConditionC1 F U α τ)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i ∈ U, Measurable (P i))
    (hP_indep : ∀ i ∈ U ∩ trueNulls H μ,
      IndepFun (P i) (fun x (j : {j : ↥U // j.1 ≠ i}) ↦ P j.1.1 x) μ)
    (hP_dom : ∀ i ∈ U ∩ trueNulls H μ, ∀ k ∈ Finset.Icc 1 #U,
      μ.real {x | P i x ≤ τ k} ≤ F i (τ k)) :
    fdr H μ (fun x ↦ stepUpSetOn U τ (fun i ↦ P i x)) ≤ α := by
  rw [fdr_stepUpSetOn_eq_subtype]
  refine fdr_stepUpSet_le_of_conditionC1 (fun i : ↥U ↦ H i.1) hα
    (by simpa only [Fintype.card_coe] using hτ)
    (fun i k hk ↦ hF_nonneg i.1 i.2 k (by simpa only [Fintype.card_coe] using hk))
    (satisfiesConditionC1_subtype hC1)
    (fun i ↦ hP_meas i.1 i.2)
    (fun i hi ↦ ?_)
    (fun i hi k hk ↦ hP_dom i.1
      (Finset.mem_inter.mpr ⟨i.2, (mem_trueNulls_subtype_iff H μ U i).mp hi⟩)
      k (by simpa only [Fintype.card_coe] using hk))
  have hi_mem : i.1 ∈ U ∩ trueNulls H μ :=
    Finset.mem_inter.mpr ⟨i.2, (mem_trueNulls_subtype_iff H μ U i).mp hi⟩
  let φ : ({j : ↥U // j.1 ≠ i.1} → ℝ) → ({j : ↥U // j ≠ i} → ℝ) :=
    fun f j ↦ f ⟨j.1, fun h ↦ j.2 (Subtype.ext h)⟩
  have hφ : Measurable φ := Measurable.of_eval fun j ↦ measurable_pi_apply _
  exact (hP_indep i.1 hi_mem).comp measurable_id hφ

/-- Subset-restricted Döhler--Durand--Roquain (2018) heterogeneous step-up FDR bound under mutual
independence of the true-null `p`-values in `U` and independence from the false-null `p`-values
in `U`. -/
theorem fdr_stepUpSetOn_le_of_conditionC1_of_indep_trueNulls
    {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ] (U : Finset ι)
    {F : ι → ℝ → ℝ} {α : ℝ} (hα : 0 ≤ α) {τ : ℕ → ℝ}
    (hτ : MonotoneOn τ (Set.Icc 1 #U))
    (hF_nonneg : ∀ i ∈ U, ∀ k ∈ Finset.Icc 1 #U, 0 ≤ F i (τ k))
    (hC1 : SatisfiesConditionC1 F U α τ)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i ∈ U, Measurable (P i))
    (hP_indep_null : iIndepFun (fun (i : ↥(U ∩ trueNulls H μ)) x ↦ P i.1 x) μ)
    (hP_indep_alt : IndepFun (fun x (i : ↥(U ∩ trueNulls H μ)) ↦ P i.1 x)
      (fun x (j : ↥(U \ trueNulls H μ)) ↦ P j.1 x) μ)
    (hP_dom : ∀ i ∈ U ∩ trueNulls H μ, ∀ k ∈ Finset.Icc 1 #U,
      μ.real {x | P i x ≤ τ k} ≤ F i (τ k)) :
    fdr H μ (fun x ↦ stepUpSetOn U τ (fun i ↦ P i x)) ≤ α := by
  rw [fdr_stepUpSetOn_eq_subtype]
  let H' : ↥U → Set (Measure 𝒳) := fun i ↦ H i.1
  have hnull_inj : Function.Injective
      (fun i : ↥(trueNulls H' μ) ↦
        (⟨i.1.1, Finset.mem_inter.mpr ⟨i.1.2,
          (mem_trueNulls_subtype_iff H μ U i.1).mp i.2⟩⟩ : ↥(U ∩ trueNulls H μ))) :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↥(U ∩ trueNulls H μ) → ι) h))
  have hind_null' : iIndepFun (fun (i : ↥(trueNulls H' μ)) x ↦ P i.1.1 x) μ :=
    hP_indep_null.precomp hnull_inj
  have hind_alt' :
      IndepFun (fun x (i : ↥(trueNulls H' μ)) ↦ P i.1.1 x)
        (fun x (j : ↥(falseNulls H' μ)) ↦ P j.1.1 x) μ := by
    let φ₁ : (↥(U ∩ trueNulls H μ) → ℝ) → (↥(trueNulls H' μ) → ℝ) :=
      fun f i ↦ f ⟨i.1.1, Finset.mem_inter.mpr ⟨i.1.2,
        (mem_trueNulls_subtype_iff H μ U i.1).mp i.2⟩⟩
    let φ₂ : (↥(U \ trueNulls H μ) → ℝ) → (↥(falseNulls H' μ) → ℝ) :=
      fun g j ↦ g ⟨j.1.1, Finset.mem_sdiff.mpr ⟨j.1.2,
        fun h ↦ (mem_falseNulls_iff H' μ j.1).mp j.2
          ((mem_trueNulls_iff H μ j.1.1).mp h)⟩⟩
    have hφ₁ : Measurable φ₁ := Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hφ₂ : Measurable φ₂ := Measurable.of_eval fun j ↦ measurable_pi_apply _
    exact hP_indep_alt.comp hφ₁ hφ₂
  exact fdr_stepUpSet_le_of_conditionC1_of_indep_trueNulls H' hα
    (by simpa only [Fintype.card_coe] using hτ)
    (fun i k hk ↦ hF_nonneg i.1 i.2 k (by simpa only [Fintype.card_coe] using hk))
    (satisfiesConditionC1_subtype hC1)
    (fun i ↦ hP_meas i.1 i.2)
    hind_null' hind_alt'
    (fun i hi k hk ↦ hP_dom i.1
      (Finset.mem_inter.mpr ⟨i.2, (mem_trueNulls_subtype_iff H μ U i).mp hi⟩)
      k (by simpa only [Fintype.card_coe] using hk))

end MainTheorems

end HeterogeneousStepUp

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness for nested reference families and the Blanchard--Neuvial--
Roquain interpolation formula on `Fin 3`: `R 0 = {0}`, `R 1 = {0, 1}`, `R 2 = Finset.univ`,
`ζ = ![0, 1, 1]`, giving `jerBound R ζ {1, 2} = 1 < #{1, 2}`. -/
theorem nestedWitness_jerBound_eq :
    let R : Fin 3 → Finset (Fin 3) := ![{0}, {0, 1}, Finset.univ]
    let ζ : Fin 3 → ℕ := ![0, 1, 1]
    IsNestedFamily R ∧
      jerBound R ζ ({1, 2} : Finset (Fin 3)) = 1 ∧
      jerBound R ζ ({1, 2} : Finset (Fin 3)) < #({1, 2} : Finset (Fin 3)) := by
  intro R ζ
  have hnest : IsNestedFamily R := by
    intro k₁ k₂
    fin_cases k₁ <;> fin_cases k₂ <;> decide
  have hjer := jerBound_eq_inf'_add_card_sdiff_of_isNestedFamily hnest ζ ({1, 2} : Finset (Fin 3))
  have hval :
      min (Finset.univ.inf' Finset.univ_nonempty
        fun k : Fin 3 ↦ ζ k + #(({1, 2} : Finset (Fin 3)) \ R k))
        #({1, 2} : Finset (Fin 3)) = 1 := by
    decide
  rw [hval] at hjer
  exact ⟨hnest, hjer, by rw [hjer]; decide⟩

/-- Concrete `[Nontrivial]` non-vacuity witness for Simes's inequality and exact uniform identity
on `Fin 2 → ℝ` under `bhUniformWitnessMeasure` at level `δ = 1 / 2`. -/
theorem simesUniformWitness_eq :
    let P : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦ x i
    Nontrivial (Fin 2) ∧
      (∀ i, Measurable (P i)) ∧
      iIndepFun P bhUniformWitnessMeasure ∧
      (∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 1, bhUniformWitnessMeasure.real {x | P i x ≤ u} = u) ∧
      bhUniformWitnessMeasure.real {x | ∃ k : Fin (Fintype.card (Fin 2)),
        Fintype.orderStatistic k (fun i ↦ P i x) ≤
          ((k : ℕ) + 1 : ℝ) * (1 / 2 : ℝ) / (Fintype.card (Fin 2) : ℝ)} = (1 / 2 : ℝ) := by
  intro P
  have hmeas : ∀ i, Measurable (P i) := fun i ↦ measurable_pi_apply i
  have hind : iIndepFun P bhUniformWitnessMeasure := bhUniformWitness_iIndepFun
  have hunif : ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      bhUniformWitnessMeasure.real {x | P i x ≤ u} = u :=
    fun i u hu ↦ bhUniformWitness_marginal i hu
  exact ⟨inferInstance, hmeas, hind, hunif,
    simes_equality (by norm_num) (by norm_num) hmeas hind hunif⟩

/-- Concrete `[Nontrivial]` heterogeneous discrete non-vacuity witness for Döhler--Durand--Roquain
(2018) heterogeneous step-up FDR control on `Fin 2`: two independent discrete `p`-values with
distinct null CDFs `F 0 ≠ F 1`, one true null (`0`) and one false null (`1`), and monotone
thresholds `τ 1 = 1 / 4`, `τ 2 = 1 / 2` strictly exceeding the Benjamini--Hochberg thresholds
`(1 / 6, 1 / 3)` at level `α = 1 / 3`, satisfying Condition `(C1)` and controlling `fdr ≤ 1 / 3`. -/
theorem heteroStepUpWitness_fdr_le :
    let μ₀ : Measure (Fin 2) :=
      ENNReal.ofReal (1 / 4) • Measure.dirac 0 + ENNReal.ofReal (3 / 4) • Measure.dirac 1
    let μ₁ : Measure (Fin 2) :=
      ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 1
    let μ : Measure (Fin 2 × Fin 2) := μ₀.prod μ₁
    let H : Fin 2 → Set (Measure (Fin 2 × Fin 2)) := fun i ↦ if i = 0 then {μ} else ∅
    let P : Fin 2 → (Fin 2 × Fin 2) → ℝ := fun i x ↦
      if i = 0 then (if x.1 = 0 then (1 / 4 : ℝ) else 1)
      else (if x.2 = 0 then (1 / 5 : ℝ) else 1)
    let F : Fin 2 → ℝ → ℝ := fun i t ↦
      if i = 0 then (if t < 1 / 4 then 0 else if t < 1 then 1 / 4 else 1)
      else (if t < 1 / 3 then 0 else if t < 1 then 1 / 3 else 1)
    let τ : ℕ → ℝ := fun k ↦ if k ≤ 1 then (1 / 4 : ℝ) else 1 / 2
    IsProbabilityMeasure μ ∧
      F 0 ≠ F 1 ∧
      SatisfiesConditionC1 F Finset.univ (1 / 3 : ℝ) τ ∧
      fdr H μ (fun x ↦ stepUpSet τ (fun i ↦ P i x)) ≤ (1 / 3 : ℝ) := by
  intro μ₀ μ₁ μ H P F τ
  have hμ₀ : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp only [μ₀, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hμ₁ : IsProbabilityMeasure μ₁ := by
    refine ⟨?_⟩
    simp only [μ₁, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hFne : F 0 ≠ F 1 := by
    intro heq
    have h := congrFun heq (1 / 4 : ℝ)
    simp only [F, ↓reduceIte] at h
    norm_num at h
  have hτ_mono : MonotoneOn τ (Set.Icc 1 (Fintype.card (Fin 2))) := by
    intro a _ b _ hab
    dsimp only [τ]
    split_ifs <;> linarith
  have hτ1 : τ 1 = 1 / 4 := by simp [τ]
  have hτ2 : τ 2 = 1 / 2 := by simp [τ]
  have hF0_1 : F 0 (τ 1) = 1 / 4 := by rw [hτ1]; simp [F]; norm_num
  have hF0_2 : F 0 (τ 2) = 1 / 4 := by rw [hτ2]; simp [F]; norm_num
  have hF1_1 : F 1 (τ 1) = 0 := by rw [hτ1]; simp [F]; norm_num
  have hF1_2 : F 1 (τ 2) = 1 / 3 := by rw [hτ2]; simp [F]; norm_num
  have hF_nonneg : ∀ i : Fin 2, ∀ k ∈ Finset.Icc 1 (Fintype.card (Fin 2)), 0 ≤ F i (τ k) := by
    intro i k hk
    rw [Fintype.card_fin, Finset.mem_Icc] at hk
    have hk_cases : k = 1 ∨ k = 2 := by omega
    fin_cases i <;> rcases hk_cases with rfl | rfl <;>
      simp only [Fin.zero_eta, Fin.mk_one, hF0_1, hF0_2, hF1_1, hF1_2] <;> norm_num
  have hC1 : SatisfiesConditionC1 F Finset.univ (1 / 3 : ℝ) τ := by
    rw [satisfiesConditionC1_iff]
    have huniv_card : #(Finset.univ : Finset (Fin 2)) = 2 := by simp
    rw [huniv_card]
    refine ⟨fun i _ ↦ ?_, fun k hk A _ hAcard ↦ ?_⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, hF0_2, hF1_2] <;> norm_num
    · rw [Finset.mem_Icc] at hk
      have hk_cases : k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl
      · have hAeq : A = Finset.univ := Finset.eq_univ_of_card A (by simpa using hAcard)
        rw [hAeq, Fin.sum_univ_two, heteroStepUpRatio_def, heteroStepUpRatio_def,
          hF0_1, hF0_2, hF1_1, hF1_2]
        norm_num
      · have hA1 : #A = 1 := by omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA1
        rw [Finset.sum_singleton, heteroStepUpRatio_def]
        fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, hF0_2, hF1_2] <;> norm_num
  have hP_meas : ∀ i : Fin 2, Measurable (P i) := fun _ ↦ Measurable.of_discrete
  have htrue : trueNulls H μ = ({0} : Finset (Fin 2)) := by
    ext i; fin_cases i <;> simp [H, mem_trueNulls_iff]
  have hP_indep : ∀ i ∈ trueNulls H μ,
      IndepFun (P i) (fun x (j : {j : Fin 2 // j ≠ i}) ↦ P j.1 x) μ := by
    intro i hi
    rw [htrue, Finset.mem_singleton] at hi
    subst hi
    have hind01 : IndepFun (fun x : Fin 2 × Fin 2 ↦ if x.1 = 0 then (1 / 4 : ℝ) else 1)
        (fun x : Fin 2 × Fin 2 ↦ if x.2 = 0 then (1 / 5 : ℝ) else 1) μ :=
      ProbabilityTheory.indepFun_prod (X := fun a : Fin 2 ↦ if a = 0 then (1 / 4 : ℝ) else 1)
        (Y := fun b : Fin 2 ↦ if b = 0 then (1 / 5 : ℝ) else 1)
        Measurable.of_discrete Measurable.of_discrete
    let ψ : ℝ → ({j : Fin 2 // j ≠ 0} → ℝ) := fun v _ ↦ v
    have hψ : Measurable ψ := Measurable.of_eval fun _ ↦ measurable_id
    have hcomp : ψ ∘ (fun x : Fin 2 × Fin 2 ↦ if x.2 = 0 then (1 / 5 : ℝ) else 1) =
        fun x (j : {j : Fin 2 // j ≠ 0}) ↦ P j.1 x := by
      ext x j
      have hj : j.1 = 1 := by omega
      simp [ψ, P, hj]
    rw [← hcomp]
    exact hind01.comp measurable_id hψ
  have hP_dom : ∀ i ∈ trueNulls H μ, ∀ k ∈ Finset.Icc 1 (Fintype.card (Fin 2)),
      μ.real {x | P i x ≤ τ k} ≤ F i (τ k) := by
    intro i hi k hk
    rw [htrue, Finset.mem_singleton] at hi
    subst hi
    rw [Fintype.card_fin, Finset.mem_Icc] at hk
    have hk_cases : k = 1 ∨ k = 2 := by omega
    have hset (c : ℝ) (hc1 : (1 / 4 : ℝ) ≤ c) (hc2 : c < 1) :
        {x : Fin 2 × Fin 2 | P 0 x ≤ c} = ({(0 : Fin 2)} : Set (Fin 2)) ×ˢ Set.univ := by
      ext ⟨a, b⟩
      fin_cases a
      · simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
          and_true, Fin.zero_eta, P, ↓reduceIte, iff_true]
        exact hc1
      · simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
          and_true, Fin.mk_one, P, ↓reduceIte, one_ne_zero, iff_false]
        exact not_le_of_gt hc2
    have hmeas0 : μ.real (({(0 : Fin 2)} : Set (Fin 2)) ×ˢ (Set.univ : Set (Fin 2))) =
        (1 / 4 : ℝ) := by
      rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]
      simp only [μ₀, add_apply, smul_apply, Set.mem_singleton_iff,
        Measure.dirac_apply_of_mem, smul_eq_mul, mul_one]
      have hdir1 : Measure.dirac (1 : Fin 2) {(0 : Fin 2)} = 0 := by simp
      rw [hdir1, mul_zero, add_zero, ENNReal.toReal_ofReal (by norm_num)]
    rcases hk_cases with rfl | rfl
    · rw [hF0_1, hτ1, hset (1 / 4) le_rfl (by norm_num), hmeas0]
    · rw [hF0_2, hτ2, hset (1 / 2) (by norm_num) (by norm_num), hmeas0]
  exact ⟨hμ, hFne, hC1,
    fdr_stepUpSet_le_of_conditionC1 H (by norm_num) hτ_mono hF_nonneg hC1 hP_meas hP_indep
      hP_dom⟩

end Witnesses

end Statistics
