module

public import PaperLib.Statistics.MultipleTesting.StepUp
public import Mathlib.Data.EReal.Basic

/-!
# Knockoff+ Thresholds and Mirror `p`-Value Procedures

Foundational definitions and structural properties for subset-indexed FDP/FDR bridges, the
Knockoff+ threshold and selection rule of Barber and Candes (2015), and its `p`-value mirror
formulation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Subset FDP/FDR bridges and global-null identity**: `Statistics.nullFamilyOfSet`,
   `Statistics.fdpSet`, `Statistics.fdrSet`, bridges to `Statistics.fdp` and `Statistics.fdr`,
   and the global-null identity `Statistics.fdrSet_univ`.
2. **Knockoff+ counts, threshold, and selection set**: `Statistics.knockoffPosCount`,
   `Statistics.knockoffNegCount`, `Statistics.knockoffCandidateSet`,
   `Statistics.knockoffAdmissibleSet`, `Statistics.knockoffPlusThreshold`, and
   `Statistics.knockoffPlusSet`, with measurability and passing lemmas.
3. **Mirror `p`-value procedure and exact equivalence**: `Statistics.mirrorRightCount`,
   `Statistics.mirrorLeftCount`, `Statistics.mirrorCandidateSet`,
   `Statistics.mirrorAdmissibleSet`, `Statistics.mirrorThreshold`, and `Statistics.mirrorSet`,
   with measurability and exact equivalence `mirrorSet q p = knockoffPlusSet q w`.

## Main declarations

- `Statistics.nullFamilyOfSet`, `Statistics.fdpSet`, `Statistics.fdrSet`,
  `Statistics.fdp_eq_fdpSet`, `Statistics.fdr_eq_fdrSet`, `Statistics.fdrSet_univ`.
- `Statistics.knockoffPosCount`, `Statistics.knockoffNegCount`, `Statistics.knockoffCandidateSet`,
  `Statistics.knockoffAdmissibleSet`, `Statistics.knockoffPlusThreshold`,
  `Statistics.knockoffPlusSet`, `Statistics.measurable_knockoffPlusSet`.
- `Statistics.mirrorRightCount`, `Statistics.mirrorLeftCount`, `Statistics.mirrorCandidateSet`,
  `Statistics.mirrorAdmissibleSet`, `Statistics.mirrorThreshold`, `Statistics.mirrorSet`,
  `Statistics.measurable_mirrorSet`, `Statistics.mirrorSet_eq_knockoffPlusSet_of_symm`,
  `Statistics.mirrorSet_eq_knockoffPlusSet`.
-/

public section

open MeasureTheory Set PaperLib.Statistics
open scoped Finset

namespace Statistics

private theorem measurable_of_finset_domain_ko {ι β : Type*} [Finite ι] [MeasurableSpace β]
    (f : Finset ι → β) : Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private theorem measurable_card_filter_ko {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    {P : 𝒳 → ι → Prop} (hP : ∀ i, MeasurableSet {x | P x i}) : Measurable fun x ↦
      @Finset.card ι (@Finset.filter ι (P x) (Classical.decPred _) Finset.univ) := by
  classical
  rw [show (fun x ↦ @Finset.card ι (@Finset.filter ι (P x) (Classical.decPred _) Finset.univ)) =
      fun x ↦ ∑ i : ι, if P x i then (1 : ℕ) else 0 from
    funext fun x ↦ by convert Finset.card_filter (P x) Finset.univ]
  exact Finset.measurable_fun_sum _ fun i _ ↦
    Measurable.ite (hP i) measurable_const measurable_const

/-! ### Subset-indexed FDP/FDR bridges and the global-null identity -/

section SubsetFDP

variable {ι 𝒳 : Type*} [DecidableEq ι] [MeasurableSpace 𝒳]

/-- Null hypothesis family induced by a finite index subset `H₀ : Finset ι`. -/
def nullFamilyOfSet (H₀ : Finset ι) : ι → Set (Measure 𝒳) :=
  fun i ↦ if i ∈ H₀ then Set.univ else ∅

theorem nullFamilyOfSet_def (H₀ : Finset ι) : (nullFamilyOfSet H₀ : ι → Set (Measure 𝒳)) =
    fun i ↦ if i ∈ H₀ then Set.univ else ∅ := by rfl

@[grind =] theorem nullFamilyOfSet_apply (H₀ : Finset ι) (i : ι) :
    (nullFamilyOfSet H₀ i : Set (Measure 𝒳)) = if i ∈ H₀ then Set.univ else ∅ := by rfl

@[simp, grind =] theorem mem_nullFamilyOfSet_iff (H₀ : Finset ι) (μ : Measure 𝒳) (i : ι) :
    μ ∈ nullFamilyOfSet H₀ i ↔ i ∈ H₀ := by
  by_cases hi : i ∈ H₀ <;> simp [nullFamilyOfSet_apply, hi]

@[simp] theorem trueNulls_nullFamilyOfSet [Fintype ι] (H₀ : Finset ι) (μ : Measure 𝒳) :
    trueNulls (nullFamilyOfSet H₀) μ = H₀ := by ext i; simp

@[simp] theorem falseNulls_nullFamilyOfSet [Fintype ι] (H₀ : Finset ι) (μ : Measure 𝒳) :
    falseNulls (nullFamilyOfSet H₀) μ = H₀ᶜ := by ext i; simp [mem_falseNulls_iff]

@[simp] theorem falseDiscoveries_nullFamilyOfSet [Fintype ι] (H₀ : Finset ι) (μ : Measure 𝒳)
    (S : Finset ι) : falseDiscoveries (nullFamilyOfSet H₀) μ S = #(S ∩ H₀) := by
  rw [falseDiscoveries_def, trueNulls_nullFamilyOfSet]

/-- False discovery proportion (`FDP`) of `S` relative to true nulls `H₀`. -/
noncomputable def fdpSet (H₀ S : Finset ι) : ℝ := (#(S ∩ H₀) : ℝ) / max (#S : ℝ) 1

theorem fdpSet_def (H₀ S : Finset ι) :
    fdpSet H₀ S = (#(S ∩ H₀) : ℝ) / max (#S : ℝ) 1 := by rfl

@[simp] theorem fdpSet_empty (H₀ : Finset ι) : fdpSet H₀ ∅ = 0 := by simp [fdpSet_def]

/-- Nonnegativity of `Statistics.fdpSet`. -/
theorem fdpSet_nonneg (H₀ S : Finset ι) : 0 ≤ fdpSet H₀ S := by rw [fdpSet_def]; positivity

/-- Upper bound `fdpSet H₀ S ≤ 1`. -/
theorem fdpSet_le_one (H₀ S : Finset ι) : fdpSet H₀ S ≤ 1 := by
  rw [fdpSet_def]; exact div_le_one_of_le₀ ((Nat.cast_le.mpr
    (Finset.card_le_card Finset.inter_subset_left)).trans (le_max_left _ _)) (by positivity)

/-- On nonempty `S`, `fdpSet H₀ S` simplifies to `#(S ∩ H₀) / #S`. -/
theorem fdpSet_eq_div_card (H₀ : Finset ι) {S : Finset ι} (hS : S.Nonempty) :
    fdpSet H₀ S = (#(S ∩ H₀) : ℝ) / (#S : ℝ) := by
  rw [fdpSet_def, max_eq_left]; exact_mod_cast Finset.Nonempty.card_pos hS

@[simp] theorem fdp_nullFamilyOfSet [Fintype ι] (H₀ : Finset ι) (μ : Measure 𝒳) (S : Finset ι) :
    fdp (nullFamilyOfSet H₀) μ S = fdpSet H₀ S := by
  rw [fdp_def, fdpSet_def, falseDiscoveries_nullFamilyOfSet]

/-- Exact bridge from `Statistics.fdp` to `Statistics.fdpSet` via `trueNulls H μ`. -/
theorem fdp_eq_fdpSet [Fintype ι] (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (S : Finset ι) :
    fdp H μ S = fdpSet (trueNulls H μ) S := by rw [fdp_def, fdpSet_def, falseDiscoveries_def]

/-- Subset-indexed false discovery rate (`FDR`) of a rule `Shat` under `μ` and `H₀`. -/
noncomputable def fdrSet (H₀ : Finset ι) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) : ℝ :=
  ∫ x, fdpSet H₀ (Shat x) ∂μ

theorem fdrSet_def (H₀ : Finset ι) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) :
    fdrSet H₀ μ Shat = ∫ x, fdpSet H₀ (Shat x) ∂μ := by rfl

/-- Measurability of `x ↦ fdpSet H₀ (Shat x)` for measurable `Shat`. -/
theorem measurable_fdpSet_comp [Finite ι] (H₀ : Finset ι) {Shat : 𝒳 → Finset ι}
    (hS : Measurable Shat) : Measurable fun x ↦ fdpSet H₀ (Shat x) :=
  (measurable_of_finset_domain_ko (fdpSet H₀)).comp hS

/-- Integrability of `x ↦ fdpSet H₀ (Shat x)` under a finite measure. -/
theorem integrable_fdpSet_comp [Finite ι] (H₀ : Finset ι) (μ : Measure 𝒳) [IsFiniteMeasure μ]
    {Shat : 𝒳 → Finset ι} (hS : Measurable Shat) : Integrable (fun x ↦ fdpSet H₀ (Shat x)) μ :=
  Integrable.of_bound (measurable_fdpSet_comp H₀ hS).aestronglyMeasurable 1 (ae_of_all μ fun _ ↦
    by rw [Real.norm_of_nonneg (fdpSet_nonneg _ _)]; exact fdpSet_le_one _ _)

/-- Nonnegativity of `Statistics.fdrSet`. -/
theorem fdrSet_nonneg (H₀ : Finset ι) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) :
    0 ≤ fdrSet H₀ μ Shat := integral_nonneg fun x ↦ fdpSet_nonneg H₀ (Shat x)

/-- Under a probability measure, `fdrSet H₀ μ Shat ≤ 1`. -/
theorem fdrSet_le_one (H₀ : Finset ι) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (Shat : 𝒳 → Finset ι) : fdrSet H₀ μ Shat ≤ 1 := by
  rw [fdrSet_def]; by_cases h : Integrable (fun x ↦ fdpSet H₀ (Shat x)) μ
  · exact (integral_mono h (integrable_const 1) fun _ ↦ fdpSet_le_one _ _).trans_eq (by simp)
  · rw [integral_undef h]; norm_num

@[simp] theorem fdr_nullFamilyOfSet [Fintype ι] (H₀ : Finset ι) (μ : Measure 𝒳)
    (Shat : 𝒳 → Finset ι) : fdr (nullFamilyOfSet H₀) μ Shat = fdrSet H₀ μ Shat := by
  simp [fdr_def, fdrSet_def]

/-- Exact bridge from `Statistics.fdr` to `Statistics.fdrSet` via `trueNulls H μ`. -/
theorem fdr_eq_fdrSet [Fintype ι] (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    (Shat : 𝒳 → Finset ι) : fdr H μ Shat = fdrSet (trueNulls H μ) μ Shat := by
  simp_rw [fdr_def, fdrSet_def, fdp_eq_fdpSet]

@[simp] theorem fdpSet_univ [Fintype ι] (S : Finset ι) :
    fdpSet (Finset.univ : Finset ι) S = if S.Nonempty then 1 else 0 := by
  by_cases hS : S.Nonempty
  · rw [fdpSet_eq_div_card _ hS, Finset.inter_univ,
      div_self (by exact_mod_cast hS.card_pos.ne'), ite_eq_left_iff.mpr fun h ↦ absurd hS h]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; simp [hS]

/-- Under `H₀ = Finset.univ`, `fdrSet Finset.univ μ Shat` equals
`μ.real {x | (Shat x).Nonempty}`. -/
theorem fdrSet_univ [Fintype ι] (μ : Measure 𝒳) {Shat : 𝒳 → Finset ι} (hS : Measurable Shat) :
    fdrSet (Finset.univ : Finset ι) μ Shat = μ.real {x | (Shat x).Nonempty} := by
  have hm : MeasurableSet {x | (Shat x).Nonempty} :=
    hS (Set.toFinite {S : Finset ι | S.Nonempty}).measurableSet
  rw [fdrSet_def, show (fun x ↦ fdpSet (Finset.univ : Finset ι) (Shat x)) =
      {x | (Shat x).Nonempty}.indicator (fun _ ↦ (1 : ℝ)) from by ext x; simp [Set.indicator],
    integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]

end SubsetFDP

/-! ### Knockoff+ counts, threshold, and selection set -/

section KnockoffPlus

variable {ι 𝒳 : Type*} [Fintype ι]

private theorem measurable_card_filter_real_ko [MeasurableSpace 𝒳] {P : 𝒳 → ι → Prop}
    (hP : ∀ i, MeasurableSet {x | P x i}) : Measurable fun x ↦
      (@Finset.card ι (@Finset.filter ι (P x) (Classical.decPred _) Finset.univ) : ℝ) :=
  measurable_from_top.comp (measurable_card_filter_ko hP)

/-- Number of positive knockoff statistics at or above `t`: `N_+(t) = #{i | t ≤ w i}`. -/
noncomputable def knockoffPosCount (w : ι → ℝ) (t : ℝ) : ℕ :=
  @Finset.card ι (@Finset.filter ι (fun i ↦ t ≤ w i) (Classical.decPred _) Finset.univ)

theorem knockoffPosCount_def (w : ι → ℝ) (t : ℝ) : knockoffPosCount w t = @Finset.card ι
    (@Finset.filter ι (fun i ↦ t ≤ w i) (Classical.decPred _) Finset.univ) := by rfl

/-- Card-filter expression for `Statistics.knockoffPosCount`. -/
theorem knockoffPosCount_eq_card_filter (w : ι → ℝ) (t : ℝ) [DecidablePred fun i ↦ t ≤ w i] :
    knockoffPosCount w t = #(Finset.univ.filter fun i ↦ t ≤ w i) := by
  rw [knockoffPosCount_def]; congr!

/-- Number of negative knockoff statistics at or below `-t`: `N_-(t) = #{i | w i ≤ -t}`. -/
noncomputable def knockoffNegCount (w : ι → ℝ) (t : ℝ) : ℕ :=
  @Finset.card ι (@Finset.filter ι (fun i ↦ w i ≤ -t) (Classical.decPred _) Finset.univ)

theorem knockoffNegCount_def (w : ι → ℝ) (t : ℝ) : knockoffNegCount w t = @Finset.card ι
    (@Finset.filter ι (fun i ↦ w i ≤ -t) (Classical.decPred _) Finset.univ) := by rfl

/-- Card-filter expression for `Statistics.knockoffNegCount`. -/
theorem knockoffNegCount_eq_card_filter (w : ι → ℝ) (t : ℝ) [DecidablePred fun i ↦ w i ≤ -t] :
    knockoffNegCount w t = #(Finset.univ.filter fun i ↦ w i ≤ -t) := by
  rw [knockoffNegCount_def]; congr!

/-- Upper bound `knockoffPosCount w t ≤ Fintype.card ι`. -/
theorem knockoffPosCount_le_card (w : ι → ℝ) (t : ℝ) : knockoffPosCount w t ≤ Fintype.card ι :=
  knockoffPosCount_def w t ▸ Finset.card_filter_le _ _

/-- Symmetry relating `knockoffNegCount w t` to `knockoffPosCount (-w) t`. -/
theorem knockoffNegCount_eq_knockoffPosCount_neg (w : ι → ℝ) (t : ℝ) :
    knockoffNegCount w t = knockoffPosCount (-w) t := by
  classical
  rw [knockoffNegCount_eq_card_filter, knockoffPosCount_eq_card_filter]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ ↦ le_neg)

/-- Upper bound `knockoffNegCount w t ≤ Fintype.card ι`. -/
theorem knockoffNegCount_le_card (w : ι → ℝ) (t : ℝ) : knockoffNegCount w t ≤ Fintype.card ι :=
  (knockoffNegCount_eq_knockoffPosCount_neg w t).symm ▸ knockoffPosCount_le_card (-w) t

/-- `knockoffPosCount w` is antitone in the threshold `t`. -/
theorem knockoffPosCount_anti (w : ι → ℝ) : Antitone (knockoffPosCount w) := fun _ _ hle ↦ by
  classical
  rw [knockoffPosCount_eq_card_filter, knockoffPosCount_eq_card_filter]
  exact Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle.trans (Finset.mem_filter.mp hi).2⟩

/-- `knockoffNegCount w` is antitone in the threshold `t`. -/
theorem knockoffNegCount_anti (w : ι → ℝ) : Antitone (knockoffNegCount w) := fun _ _ hle ↦ by
  simp_rw [knockoffNegCount_eq_knockoffPosCount_neg]; exact knockoffPosCount_anti (-w) hle

@[simp] theorem knockoffPosCount_pos_iff (w : ι → ℝ) (t : ℝ) :
    0 < knockoffPosCount w t ↔ ∃ i : ι, t ≤ w i := by
  classical
  rw [knockoffPosCount_eq_card_filter, Finset.card_pos]; simp [Finset.Nonempty]

/-- For `t > 0`, `knockoffPosCount w t + knockoffNegCount w t ≤ Fintype.card ι`. -/
theorem knockoffPosCount_add_knockoffNegCount_le (w : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    knockoffPosCount w t + knockoffNegCount w t ≤ Fintype.card ι := by
  classical
  rw [knockoffPosCount_eq_card_filter, knockoffNegCount_eq_card_filter,
    ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ by linarith)]
  exact Finset.card_le_univ _

/-- Measurability of `x ↦ knockoffPosCount (W x) t`. -/
theorem measurable_knockoffPosCount [MeasurableSpace 𝒳] (t : ℝ) {W : 𝒳 → ι → ℝ}
    (hW : ∀ i, Measurable fun x ↦ W x i) : Measurable fun x ↦ knockoffPosCount (W x) t := by
  simp_rw [knockoffPosCount_def]
  exact measurable_card_filter_ko fun i ↦ measurableSet_le measurable_const (hW i)

/-- Measurability of `x ↦ knockoffNegCount (W x) t`. -/
theorem measurable_knockoffNegCount [MeasurableSpace 𝒳] (t : ℝ) {W : 𝒳 → ι → ℝ}
    (hW : ∀ i, Measurable fun x ↦ W x i) : Measurable fun x ↦ knockoffNegCount (W x) t := by
  simp_rw [knockoffNegCount_eq_knockoffPosCount_neg]
  exact measurable_knockoffPosCount t fun i ↦ (hW i).neg

/-- Candidate threshold set `\mathcal{T} = \{|w_i| : |w_i| > 0\}` for Knockoff+. -/
noncomputable def knockoffCandidateSet (w : ι → ℝ) : Finset ℝ :=
  @Finset.filter ℝ (fun t ↦ 0 < t) (Classical.decPred _)
    (@Finset.image ι ℝ (Classical.decEq ℝ) (fun i ↦ |w i|) Finset.univ)

theorem knockoffCandidateSet_def (w : ι → ℝ) : knockoffCandidateSet w =
    @Finset.filter ℝ (fun t ↦ 0 < t) (Classical.decPred _)
      (@Finset.image ι ℝ (Classical.decEq ℝ) (fun i ↦ |w i|) Finset.univ) := by rfl

@[simp, grind =] theorem mem_knockoffCandidateSet_iff (w : ι → ℝ) (t : ℝ) :
    t ∈ knockoffCandidateSet w ↔ 0 < t ∧ ∃ i : ι, |w i| = t := by
  classical
  rw [knockoffCandidateSet_def, Finset.mem_filter, Finset.mem_image]; simp [and_comm]

/-- Every candidate threshold in `knockoffCandidateSet w` is strictly positive. -/
theorem pos_of_mem_knockoffCandidateSet {w : ι → ℝ} {t : ℝ} (ht : t ∈ knockoffCandidateSet w) :
    0 < t := ((mem_knockoffCandidateSet_iff w t).mp ht).1

@[simp] theorem knockoffCandidateSet_neg (w : ι → ℝ) :
    knockoffCandidateSet (-w) = knockoffCandidateSet w := by
  ext t; simp [mem_knockoffCandidateSet_iff]

/-- Admissible candidate thresholds for Knockoff+ at level `q`. -/
noncomputable def knockoffAdmissibleSet (q : ℝ) (w : ι → ℝ) : Finset ℝ :=
  @Finset.filter ℝ (fun t ↦
    (1 + (knockoffNegCount w t : ℝ)) / max (knockoffPosCount w t : ℝ) 1 ≤ q)
    (Classical.decPred _) (knockoffCandidateSet w)

theorem knockoffAdmissibleSet_def (q : ℝ) (w : ι → ℝ) : knockoffAdmissibleSet q w =
    @Finset.filter ℝ (fun t ↦
      (1 + (knockoffNegCount w t : ℝ)) / max (knockoffPosCount w t : ℝ) 1 ≤ q)
      (Classical.decPred _) (knockoffCandidateSet w) := by rfl

@[simp, grind =] theorem mem_knockoffAdmissibleSet_iff (q : ℝ) (w : ι → ℝ) (t : ℝ) :
    t ∈ knockoffAdmissibleSet q w ↔ t ∈ knockoffCandidateSet w ∧
      (1 + (knockoffNegCount w t : ℝ)) / max (knockoffPosCount w t : ℝ) 1 ≤ q := by
  rw [knockoffAdmissibleSet_def]
  exact @Finset.mem_filter ℝ _ (Classical.decPred _) (knockoffCandidateSet w) t

/-- Admissible thresholds are candidate thresholds. -/
theorem knockoffAdmissibleSet_subset_candidate (q : ℝ) (w : ι → ℝ) :
    knockoffAdmissibleSet q w ⊆ knockoffCandidateSet w :=
  fun _ ht ↦ ((mem_knockoffAdmissibleSet_iff q w _).mp ht).1

/-- Admissible threshold sets are monotone in the target level `q`. -/
theorem knockoffAdmissibleSet_mono_level {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (w : ι → ℝ) :
    knockoffAdmissibleSet q₁ w ⊆ knockoffAdmissibleSet q₂ w := fun t ht ↦
  let h := (mem_knockoffAdmissibleSet_iff q₁ w t).mp ht
  (mem_knockoffAdmissibleSet_iff q₂ w t).mpr ⟨h.1, h.2.trans hq⟩

/-- Knockoff+ threshold `τ_+(q, w) ∈ EReal`: minimum of `knockoffAdmissibleSet q w`, or `⊤`. -/
noncomputable def knockoffPlusThreshold (q : ℝ) (w : ι → ℝ) : EReal :=
  @dite EReal ((knockoffAdmissibleSet q w).Nonempty) (Classical.propDecidable _)
    (fun h ↦ (((knockoffAdmissibleSet q w).min' h : ℝ) : EReal)) (fun _ ↦ ⊤)

theorem knockoffPlusThreshold_def (q : ℝ) (w : ι → ℝ) : knockoffPlusThreshold q w =
    if h : (knockoffAdmissibleSet q w).Nonempty then
      (((knockoffAdmissibleSet q w).min' h : ℝ) : EReal) else ⊤ := by
  classical
  change @dite EReal ((knockoffAdmissibleSet q w).Nonempty) (Classical.propDecidable _) _ _ = _
  congr!

/-- Value of `knockoffPlusThreshold q w` when `knockoffAdmissibleSet q w` is nonempty. -/
theorem knockoffPlusThreshold_eq_coe_min' {q : ℝ} {w : ι → ℝ}
    (h : (knockoffAdmissibleSet q w).Nonempty) :
    knockoffPlusThreshold q w = (((knockoffAdmissibleSet q w).min' h : ℝ) : EReal) := by
  rw [knockoffPlusThreshold_def]; split_ifs; rfl

/-- `knockoffPlusThreshold q w = ⊤` if and only if `knockoffAdmissibleSet q w = ∅`. -/
theorem knockoffPlusThreshold_eq_top_iff (q : ℝ) (w : ι → ℝ) :
    knockoffPlusThreshold q w = ⊤ ↔ knockoffAdmissibleSet q w = ∅ := by
  rw [knockoffPlusThreshold_def]; split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h, EReal.coe_ne_top]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- `knockoffPlusThreshold q w` is strictly positive. -/
theorem knockoffPlusThreshold_pos (q : ℝ) (w : ι → ℝ) :
    (0 : EReal) < knockoffPlusThreshold q w := by
  rw [knockoffPlusThreshold_def]; split_ifs with h
  · exact EReal.coe_pos.mpr (pos_of_mem_knockoffCandidateSet
      (knockoffAdmissibleSet_subset_candidate q w (Finset.min'_mem _ h)))
  · exact EReal.zero_lt_top

/-- Any admissible threshold bounds `knockoffPlusThreshold q w` from above. -/
theorem knockoffPlusThreshold_le_of_mem_admissible {q : ℝ} {w : ι → ℝ} {t : ℝ}
    (ht : t ∈ knockoffAdmissibleSet q w) : knockoffPlusThreshold q w ≤ (t : EReal) := by
  rw [knockoffPlusThreshold_eq_coe_min' ⟨t, ht⟩, EReal.coe_le_coe_iff]
  exact Finset.min'_le _ t ht

/-- `knockoffPlusThreshold` is antitone in the target level `q`. -/
theorem knockoffPlusThreshold_anti_level {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (w : ι → ℝ) :
    knockoffPlusThreshold q₂ w ≤ knockoffPlusThreshold q₁ w := by
  by_cases h₁ : (knockoffAdmissibleSet q₁ w).Nonempty
  · rw [knockoffPlusThreshold_eq_coe_min' h₁]; exact knockoffPlusThreshold_le_of_mem_admissible
      (knockoffAdmissibleSet_mono_level hq w (Finset.min'_mem _ h₁))
  · rw [(knockoffPlusThreshold_eq_top_iff q₁ w).mpr (Finset.not_nonempty_iff_eq_empty.mp h₁)]
    exact le_top

/-- Knockoff+ selection set: `{i : ι | knockoffPlusThreshold q w ≤ (w i : EReal)}`. -/
noncomputable def knockoffPlusSet (q : ℝ) (w : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ knockoffPlusThreshold q w ≤ (w i : EReal))
    (Classical.decPred _) Finset.univ

theorem knockoffPlusSet_def (q : ℝ) (w : ι → ℝ) : knockoffPlusSet q w = @Finset.filter ι
    (fun i ↦ knockoffPlusThreshold q w ≤ (w i : EReal)) (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =] theorem mem_knockoffPlusSet_iff (q : ℝ) (w : ι → ℝ) (i : ι) :
    i ∈ knockoffPlusSet q w ↔ knockoffPlusThreshold q w ≤ (w i : EReal) := by
  rw [knockoffPlusSet_def]
  exact (@Finset.mem_filter ι _ (Classical.decPred _) Finset.univ i).trans
    (and_iff_right (Finset.mem_univ i))

/-- When `knockoffAdmissibleSet q w = ∅`, `knockoffPlusSet q w = ∅`. -/
theorem knockoffPlusSet_eq_empty_of_admissible_eq_empty {q : ℝ} {w : ι → ℝ}
    (h : knockoffAdmissibleSet q w = ∅) : knockoffPlusSet q w = ∅ := by
  ext i; rw [mem_knockoffPlusSet_iff, (knockoffPlusThreshold_eq_top_iff q w).mpr h]; simp

/-- `knockoffPlusSet` is monotone in the target level `q`. -/
theorem knockoffPlusSet_mono_level {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (w : ι → ℝ) :
    knockoffPlusSet q₁ w ⊆ knockoffPlusSet q₂ w := fun i hi ↦ (mem_knockoffPlusSet_iff q₂ w i).mpr
  ((knockoffPlusThreshold_anti_level hq w).trans ((mem_knockoffPlusSet_iff q₁ w i).mp hi))

private theorem exists_le_mem_knockoffAdmissibleSet_of_exists_pos {q : ℝ} {w : ι → ℝ} {t : ℝ}
    (ht : 0 < t) (hpos : 0 < knockoffPosCount w t)
    (hadm : (1 + (knockoffNegCount w t : ℝ)) / max (knockoffPosCount w t : ℝ) 1 ≤ q) :
    ∃ i₀ : ι, t ≤ w i₀ ∧ w i₀ ∈ knockoffAdmissibleSet q w := by
  classical
  let A := Finset.univ.filter fun i ↦ t ≤ w i
  have hA : A.Nonempty := let ⟨i, hi⟩ := (knockoffPosCount_pos_iff w t).mp hpos
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i₀, hi₀A, hi₀⟩ := Finset.mem_image.mp (Finset.min'_mem (A.image w) (hA.image w))
  have ht_le : t ≤ w i₀ := hi₀ ▸ (Finset.mem_filter.mp hi₀A).2
  have hpos_eq : knockoffPosCount w (w i₀) = knockoffPosCount w t := by
    rw [knockoffPosCount_eq_card_filter, knockoffPosCount_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ ⟨fun hj ↦ ht_le.trans hj, fun hj ↦
      hi₀ ▸ Finset.min'_le _ (w j) (Finset.mem_image.mpr
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)⟩)
  refine ⟨i₀, ht_le, (mem_knockoffAdmissibleSet_iff q w _).mpr
    ⟨(mem_knockoffCandidateSet_iff w _).mpr
      ⟨lt_of_lt_of_le ht ht_le, i₀, abs_of_pos (lt_of_lt_of_le ht ht_le)⟩, ?_⟩⟩
  rw [hpos_eq]; exact le_trans (by gcongr; exact knockoffNegCount_anti w ht_le) hadm

/-- Passing lemma: any `t > 0` satisfying the Knockoff+ ratio and `0 < knockoffPosCount w t`
yields nonempty `knockoffAdmissibleSet q w`. -/
theorem knockoffAdmissibleSet_nonempty_of_exists_pos {q : ℝ} {w : ι → ℝ} {t : ℝ}
    (ht : 0 < t) (hpos : 0 < knockoffPosCount w t)
    (hadm : (1 + (knockoffNegCount w t : ℝ)) / max (knockoffPosCount w t : ℝ) 1 ≤ q) :
    (knockoffAdmissibleSet q w).Nonempty :=
  let ⟨i₀, _, hi₀⟩ := exists_le_mem_knockoffAdmissibleSet_of_exists_pos ht hpos hadm; ⟨w i₀, hi₀⟩

/-- Passing lemma: any `t > 0` satisfying `0 < knockoffPosCount w t` and the Knockoff+ ratio
yields nonempty `knockoffPlusSet q w`. -/
theorem knockoffPlusSet_nonempty_of_exists_pos {q : ℝ} {w : ι → ℝ} {t : ℝ}
    (ht : 0 < t) (hpos : 0 < knockoffPosCount w t)
    (hadm : (1 + (knockoffNegCount w t : ℝ)) / max (knockoffPosCount w t : ℝ) 1 ≤ q) :
    (knockoffPlusSet q w).Nonempty :=
  let ⟨i₀, _, hi₀⟩ := exists_le_mem_knockoffAdmissibleSet_of_exists_pos ht hpos hadm
  ⟨i₀, (mem_knockoffPlusSet_iff q w i₀).mpr (knockoffPlusThreshold_le_of_mem_admissible hi₀)⟩

/-- For `q < 1`, any `t > 0` satisfying the Knockoff+ ratio yields nonempty `knockoffPlusSet`. -/
theorem knockoffPlusSet_nonempty_of_exists_pos_of_lt_one {q : ℝ} (hq : q < 1) {w : ι → ℝ} {t : ℝ}
    (ht : 0 < t)
    (hadm : (1 + (knockoffNegCount w t : ℝ)) / max (knockoffPosCount w t : ℝ) 1 ≤ q) :
    (knockoffPlusSet q w).Nonempty := by
  refine knockoffPlusSet_nonempty_of_exists_pos ht ?_ hadm
  by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, max_eq_right zero_le_one,
    div_one] at hadm; linarith [show (0 : ℝ) ≤ knockoffNegCount w t by positivity]

/-- Measurability of `x ↦ knockoffPlusSet q (W x)` whenever each `W · i` is measurable. -/
theorem measurable_knockoffPlusSet [MeasurableSpace 𝒳] (q : ℝ) {W : 𝒳 → ι → ℝ}
    (hW : ∀ i, Measurable fun x ↦ W x i) : Measurable fun x ↦ knockoffPlusSet q (W x) := by
  rw [measurable_finset_iff]; intro i; refine measurableSet_setOfPred.mp ?_
  have h_eq : {x | i ∈ knockoffPlusSet q (W x)} = ⋃ j : ι, ({x | 0 < |W x j|} ∩
      {x | (1 + (knockoffNegCount (W x) |W x j| : ℝ)) /
        max (knockoffPosCount (W x) |W x j| : ℝ) 1 ≤ q} ∩ {x | |W x j| ≤ W x i}) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, mem_knockoffPlusSet_iff]
    refine ⟨fun hi ↦ ?_, fun ⟨j, ⟨hpos, hadm⟩, hle⟩ ↦ (knockoffPlusThreshold_le_of_mem_admissible
      ((mem_knockoffAdmissibleSet_iff q (W x) _).mpr ⟨(mem_knockoffCandidateSet_iff _ _).mpr
        ⟨hpos, j, rfl⟩, hadm⟩)).trans (EReal.coe_le_coe_iff.mpr hle)⟩
    by_cases hne : (knockoffAdmissibleSet q (W x)).Nonempty
    · obtain ⟨⟨hpos, j, hj⟩, hadm⟩ := ((mem_knockoffAdmissibleSet_iff q _ _).trans
        (and_congr_left' (mem_knockoffCandidateSet_iff _ _))).mp (Finset.min'_mem _ hne)
      rw [knockoffPlusThreshold_eq_coe_min' hne, EReal.coe_le_coe_iff, ← hj] at hi
      rw [← hj] at hpos hadm; exact ⟨j, ⟨hpos, hadm⟩, hi⟩
    · rw [(knockoffPlusThreshold_eq_top_iff q (W x)).mpr
        (Finset.not_nonempty_iff_eq_empty.mp hne)] at hi
      exact absurd hi (not_le_of_gt (EReal.coe_lt_top (W x i)))
  rw [h_eq]; refine MeasurableSet.iUnion fun j ↦ ?_
  have ha : Measurable fun x ↦ |W x j| := continuous_abs.measurable.comp (hW j)
  have hp : Measurable fun x ↦ (knockoffPosCount (W x) |W x j| : ℝ) := by
    simp_rw [knockoffPosCount_def]
    exact measurable_card_filter_real_ko fun k ↦ measurableSet_le ha (hW k)
  have hn : Measurable fun x ↦ (knockoffNegCount (W x) |W x j| : ℝ) := by
    simp_rw [knockoffNegCount_def]
    exact measurable_card_filter_real_ko fun k ↦ measurableSet_le (hW k) ha.neg
  exact ((measurableSet_lt measurable_const ha).inter (measurableSet_le
    ((measurable_const.add hn).div (hp.max measurable_const)) measurable_const)).inter
    (measurableSet_le ha (hW i))

end KnockoffPlus

/-! ### Mirror `p`-value procedure and exact equivalence -/

section MirrorProcedure

variable {ι 𝒳 : Type*} [Fintype ι]

/-- Number of `p`-values at or below threshold `u`: `R(u) = #{i | p i ≤ u}`. -/
noncomputable def mirrorRightCount (p : ι → ℝ) (u : ℝ) : ℕ :=
  @Finset.card ι (@Finset.filter ι (fun i ↦ p i ≤ u) (Classical.decPred _) Finset.univ)

theorem mirrorRightCount_def (p : ι → ℝ) (u : ℝ) : mirrorRightCount p u = @Finset.card ι
    (@Finset.filter ι (fun i ↦ p i ≤ u) (Classical.decPred _) Finset.univ) := by rfl

/-- Card-filter expression for `Statistics.mirrorRightCount`. -/
theorem mirrorRightCount_eq_card_filter (p : ι → ℝ) (u : ℝ) [DecidablePred fun i ↦ p i ≤ u] :
    mirrorRightCount p u = #(Finset.univ.filter fun i ↦ p i ≤ u) := by
  rw [mirrorRightCount_def]; congr!

/-- Number of mirror `p`-values at or above `1 - u`: `L(u) = #{i | 1 - u ≤ p i}`. -/
noncomputable def mirrorLeftCount (p : ι → ℝ) (u : ℝ) : ℕ :=
  @Finset.card ι (@Finset.filter ι (fun i ↦ 1 - u ≤ p i) (Classical.decPred _) Finset.univ)

theorem mirrorLeftCount_def (p : ι → ℝ) (u : ℝ) : mirrorLeftCount p u = @Finset.card ι
    (@Finset.filter ι (fun i ↦ 1 - u ≤ p i) (Classical.decPred _) Finset.univ) := by rfl

/-- Card-filter expression for `Statistics.mirrorLeftCount`. -/
theorem mirrorLeftCount_eq_card_filter (p : ι → ℝ) (u : ℝ) [DecidablePred fun i ↦ 1 - u ≤ p i] :
    mirrorLeftCount p u = #(Finset.univ.filter fun i ↦ 1 - u ≤ p i) := by
  rw [mirrorLeftCount_def]; congr!

/-- Measurability of `x ↦ mirrorRightCount (P x) u`. -/
theorem measurable_mirrorRightCount [MeasurableSpace 𝒳] (u : ℝ) {P : 𝒳 → ι → ℝ}
    (hP : ∀ i, Measurable fun x ↦ P x i) : Measurable fun x ↦ mirrorRightCount (P x) u := by
  simp_rw [mirrorRightCount_def]
  exact measurable_card_filter_ko fun i ↦ measurableSet_le (hP i) measurable_const

/-- Measurability of `x ↦ mirrorLeftCount (P x) u`. -/
theorem measurable_mirrorLeftCount [MeasurableSpace 𝒳] (u : ℝ) {P : 𝒳 → ι → ℝ}
    (hP : ∀ i, Measurable fun x ↦ P x i) : Measurable fun x ↦ mirrorLeftCount (P x) u := by
  simp_rw [mirrorLeftCount_def]
  exact measurable_card_filter_ko fun i ↦ measurableSet_le measurable_const (hP i)

/-- Candidate mirror threshold set `\mathcal{U} = \{\min(p_i, 1 - p_i) \in (0, 1/2]\}`. -/
noncomputable def mirrorCandidateSet (p : ι → ℝ) : Finset ℝ :=
  @Finset.filter ℝ (fun u ↦ 0 < u ∧ u ≤ 1 / 2) (Classical.decPred _)
    (@Finset.image ι ℝ (Classical.decEq ℝ) (fun i ↦ min (p i) (1 - p i)) Finset.univ)

theorem mirrorCandidateSet_def (p : ι → ℝ) : mirrorCandidateSet p =
    @Finset.filter ℝ (fun u ↦ 0 < u ∧ u ≤ 1 / 2) (Classical.decPred _)
      (@Finset.image ι ℝ (Classical.decEq ℝ) (fun i ↦ min (p i) (1 - p i)) Finset.univ) := by
  rfl

@[simp, grind =] theorem mem_mirrorCandidateSet_iff (p : ι → ℝ) (u : ℝ) :
    u ∈ mirrorCandidateSet p ↔ (0 < u ∧ u ≤ 1 / 2) ∧ ∃ i : ι, min (p i) (1 - p i) = u := by
  classical
  rw [mirrorCandidateSet_def, @Finset.mem_filter ℝ _ (Classical.decPred _),
    Finset.mem_image]; simp [and_comm]

/-- Admissible mirror thresholds at level `q`. -/
noncomputable def mirrorAdmissibleSet (q : ℝ) (p : ι → ℝ) : Finset ℝ :=
  @Finset.filter ℝ (fun u ↦
    (1 + (mirrorLeftCount p u : ℝ)) / max (mirrorRightCount p u : ℝ) 1 ≤ q)
    (Classical.decPred _) (mirrorCandidateSet p)

theorem mirrorAdmissibleSet_def (q : ℝ) (p : ι → ℝ) : mirrorAdmissibleSet q p =
    @Finset.filter ℝ (fun u ↦
      (1 + (mirrorLeftCount p u : ℝ)) / max (mirrorRightCount p u : ℝ) 1 ≤ q)
      (Classical.decPred _) (mirrorCandidateSet p) := by rfl

@[simp, grind =] theorem mem_mirrorAdmissibleSet_iff (q : ℝ) (p : ι → ℝ) (u : ℝ) :
    u ∈ mirrorAdmissibleSet q p ↔ u ∈ mirrorCandidateSet p ∧
      (1 + (mirrorLeftCount p u : ℝ)) / max (mirrorRightCount p u : ℝ) 1 ≤ q := by
  rw [mirrorAdmissibleSet_def]
  exact @Finset.mem_filter ℝ _ (Classical.decPred _) (mirrorCandidateSet p) u

/-- Admissible mirror thresholds are candidate mirror thresholds. -/
theorem mirrorAdmissibleSet_subset_candidate (q : ℝ) (p : ι → ℝ) :
    mirrorAdmissibleSet q p ⊆ mirrorCandidateSet p :=
  fun _ hu ↦ ((mem_mirrorAdmissibleSet_iff q p _).mp hu).1

/-- Admissible mirror threshold sets are monotone in `q`. -/
theorem mirrorAdmissibleSet_mono_level {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (p : ι → ℝ) :
    mirrorAdmissibleSet q₁ p ⊆ mirrorAdmissibleSet q₂ p := fun u hu ↦
  let h := (mem_mirrorAdmissibleSet_iff q₁ p u).mp hu
  (mem_mirrorAdmissibleSet_iff q₂ p u).mpr ⟨h.1, h.2.trans hq⟩

private lemma mirrorAdm_bounds {q : ℝ} {p : ι → ℝ} {u : ℝ} (hu : u ∈ mirrorAdmissibleSet q p) :
    0 < u ∧ u ≤ 1 / 2 :=
  ((mem_mirrorCandidateSet_iff p u).mp (mirrorAdmissibleSet_subset_candidate q p hu)).1

/-- Mirror threshold `\widehat{u}(q, p)`: maximum of `mirrorAdmissibleSet q p`, or `0`. -/
noncomputable def mirrorThreshold (q : ℝ) (p : ι → ℝ) : ℝ :=
  @dite ℝ ((mirrorAdmissibleSet q p).Nonempty) (Classical.propDecidable _)
    (fun h ↦ (mirrorAdmissibleSet q p).max' h) (fun _ ↦ 0)

theorem mirrorThreshold_def (q : ℝ) (p : ι → ℝ) : mirrorThreshold q p =
    if h : (mirrorAdmissibleSet q p).Nonempty then (mirrorAdmissibleSet q p).max' h else 0 := by
  classical
  change @dite ℝ ((mirrorAdmissibleSet q p).Nonempty) (Classical.propDecidable _) _ _ = _
  congr!

/-- Value of `mirrorThreshold q p` when `mirrorAdmissibleSet q p` is nonempty. -/
theorem mirrorThreshold_eq_max' {q : ℝ} {p : ι → ℝ} (h : (mirrorAdmissibleSet q p).Nonempty) :
    mirrorThreshold q p = (mirrorAdmissibleSet q p).max' h := by
  rw [mirrorThreshold_def]; split_ifs; rfl

/-- `mirrorThreshold q p = 0` if and only if `mirrorAdmissibleSet q p = ∅`. -/
theorem mirrorThreshold_eq_zero_iff (q : ℝ) (p : ι → ℝ) :
    mirrorThreshold q p = 0 ↔ mirrorAdmissibleSet q p = ∅ := by
  rw [mirrorThreshold_def]; split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h, (mirrorAdm_bounds (Finset.max'_mem _ h)).1.ne']
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- `mirrorThreshold q p` is nonnegative. -/
theorem mirrorThreshold_nonneg (q : ℝ) (p : ι → ℝ) : 0 ≤ mirrorThreshold q p := by
  rw [mirrorThreshold_def]; split_ifs with h
  · exact (mirrorAdm_bounds (Finset.max'_mem _ h)).1.le
  · exact le_rfl

/-- `mirrorThreshold q p` is at most `1 / 2`. -/
theorem mirrorThreshold_le_half (q : ℝ) (p : ι → ℝ) : mirrorThreshold q p ≤ 1 / 2 := by
  rw [mirrorThreshold_def]; split_ifs with h
  · exact (mirrorAdm_bounds (Finset.max'_mem _ h)).2
  · norm_num

/-- `mirrorThreshold` is monotone in the target level `q`. -/
theorem mirrorThreshold_mono_level {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (p : ι → ℝ) :
    mirrorThreshold q₁ p ≤ mirrorThreshold q₂ p := by
  by_cases h₁ : (mirrorAdmissibleSet q₁ p).Nonempty
  · have hmem := mirrorAdmissibleSet_mono_level hq p (Finset.max'_mem _ h₁)
    rw [mirrorThreshold_eq_max' h₁, mirrorThreshold_eq_max' ⟨_, hmem⟩]
    exact Finset.le_max' _ _ hmem
  · rw [(mirrorThreshold_eq_zero_iff q₁ p).mpr (Finset.not_nonempty_iff_eq_empty.mp h₁)]
    exact mirrorThreshold_nonneg q₂ p

/-- Mirror rejection set: `{i : ι | p i ≤ mirrorThreshold q p}`. -/
noncomputable def mirrorSet (q : ℝ) (p : ι → ℝ) : Finset ι :=
  @Finset.filter ι (fun i ↦ p i ≤ mirrorThreshold q p) (Classical.decPred _) Finset.univ

theorem mirrorSet_def (q : ℝ) (p : ι → ℝ) : mirrorSet q p = @Finset.filter ι
    (fun i ↦ p i ≤ mirrorThreshold q p) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =] theorem mem_mirrorSet_iff (q : ℝ) (p : ι → ℝ) (i : ι) :
    i ∈ mirrorSet q p ↔ p i ≤ mirrorThreshold q p := by
  rw [mirrorSet_def]
  exact (@Finset.mem_filter ι _ (Classical.decPred _) Finset.univ i).trans
    (and_iff_right (Finset.mem_univ i))

/-- When `mirrorAdmissibleSet q p = ∅` and all `p i > 0`, `mirrorSet q p = ∅`. -/
theorem mirrorSet_eq_empty_of_admissible_empty (q : ℝ) {p : ι → ℝ}
    (hEmpty : mirrorAdmissibleSet q p = ∅) (hpos : ∀ i : ι, 0 < p i) : mirrorSet q p = ∅ := by
  ext i; rw [mem_mirrorSet_iff, (mirrorThreshold_eq_zero_iff q p).mpr hEmpty]
  simp [(hpos i).not_ge]

/-- `mirrorSet` is monotone in the target level `q`. -/
theorem mirrorSet_mono_level {q₁ q₂ : ℝ} (hq : q₁ ≤ q₂) (p : ι → ℝ) :
    mirrorSet q₁ p ⊆ mirrorSet q₂ p := fun i hi ↦ (mem_mirrorSet_iff q₂ p i).mpr
  (((mem_mirrorSet_iff q₁ p i).mp hi).trans (mirrorThreshold_mono_level hq p))

/-- Measurability of `x ↦ mirrorSet q (P x)` whenever each `P · i` is measurable. -/
theorem measurable_mirrorSet [MeasurableSpace 𝒳] (q : ℝ) {P : 𝒳 → ι → ℝ}
    (hP : ∀ i, Measurable fun x ↦ P x i) : Measurable fun x ↦ mirrorSet q (P x) := by
  rw [measurable_finset_iff]; intro i; refine measurableSet_setOfPred.mp ?_
  have h_eq : {x | i ∈ mirrorSet q (P x)} = {x | P x i ≤ 0} ∪ ⋃ j : ι,
      ({x | 0 < min (P x j) (1 - P x j)} ∩ {x | min (P x j) (1 - P x j) ≤ 1 / 2} ∩
        {x | (1 + (mirrorLeftCount (P x) (min (P x j) (1 - P x j)) : ℝ)) /
          max (mirrorRightCount (P x) (min (P x j) (1 - P x j)) : ℝ) 1 ≤ q} ∩
        {x | P x i ≤ min (P x j) (1 - P x j)}) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      mem_mirrorSet_iff]
    refine ⟨fun hi ↦ ?_, ?_⟩
    · by_cases hadm : (mirrorAdmissibleSet q (P x)).Nonempty
      · obtain ⟨⟨⟨hpos, hhalf⟩, j, hj⟩, hu⟩ := ((mem_mirrorAdmissibleSet_iff q _ _).trans
          (and_congr_left' (mem_mirrorCandidateSet_iff _ _))).mp (Finset.max'_mem _ hadm)
        rw [mirrorThreshold_eq_max' hadm, ← hj] at hi; rw [← hj] at hpos hhalf hu
        exact Or.inr ⟨j, ⟨⟨⟨hpos, hhalf⟩, hu⟩, hi⟩⟩
      · rw [(mirrorThreshold_eq_zero_iff q (P x)).mpr
          (Finset.not_nonempty_iff_eq_empty.mp hadm)] at hi; exact Or.inl hi
    · rintro (hle0 | ⟨j, ⟨⟨⟨hpos, hhalf⟩, hu⟩, hle⟩⟩)
      · exact hle0.trans (mirrorThreshold_nonneg q (P x))
      · have hmem : min (P x j) (1 - P x j) ∈ mirrorAdmissibleSet q (P x) :=
          (mem_mirrorAdmissibleSet_iff q (P x) _).mpr
            ⟨(mem_mirrorCandidateSet_iff (P x) _).mpr ⟨⟨hpos, hhalf⟩, j, rfl⟩, hu⟩
        rw [mirrorThreshold_eq_max' ⟨_, hmem⟩]; exact hle.trans (Finset.le_max' _ _ hmem)
  rw [h_eq]
  refine (measurableSet_le (hP i) measurable_const).union (MeasurableSet.iUnion fun j ↦ ?_)
  have hu : Measurable fun x ↦ min (P x j) (1 - P x j) := (hP j).min (measurable_const.sub (hP j))
  have hR : Measurable fun x ↦ (mirrorRightCount (P x) (min (P x j) (1 - P x j)) : ℝ) := by
    simp_rw [mirrorRightCount_def]
    exact measurable_card_filter_real_ko fun k ↦ measurableSet_le (hP k) hu
  have hL : Measurable fun x ↦ (mirrorLeftCount (P x) (min (P x j) (1 - P x j)) : ℝ) := by
    simp_rw [mirrorLeftCount_def]
    exact measurable_card_filter_real_ko fun k ↦
      measurableSet_le ((measurable_const (a := (1 : ℝ))).sub hu) (hP k)
  exact (((measurableSet_lt measurable_const hu).inter (measurableSet_le hu
    (measurable_const (a := (1 / 2 : ℝ))))).inter (measurableSet_le
    ((measurable_const.add hL).div (hR.max measurable_const)) (measurable_const (a := q)))).inter
    (measurableSet_le (hP i) hu)

private theorem min_one_sub_cdf_eq {F : ℝ → ℝ} (hF_mono : StrictMono F)
    (hF_symm : ∀ x : ℝ, F (-x) = 1 - F x) (x : ℝ) :
    min (1 - F x) (1 - (1 - F x)) = 1 - F |x| := by
  rw [show 1 - (1 - F x) = F x by ring]; by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx, min_eq_left (by rw [← hF_symm]; exact hF_mono.monotone (by linarith))]
  · push Not at hx
    rw [abs_of_neg hx, min_eq_right (by rw [← hF_symm]; exact hF_mono.monotone (by linarith)),
      hF_symm]; ring

/-- Exact equivalence between the mirror `p`-value procedure and Knockoff+ for any strictly
increasing symmetric `F : ℝ → ℝ` with `p i = 1 - F (w i)` away from tie boundaries. -/
theorem mirrorSet_eq_knockoffPlusSet_of_symm {F : ℝ → ℝ} (hF_mono : StrictMono F)
    (hF_symm : ∀ x : ℝ, F (-x) = 1 - F x) {w : ι → ℝ}
    (hw_range : ∀ i : ι, F (w i) ∈ Set.Ioo (0 : ℝ) 1) (hw_ne : ∀ i : ι, w i ≠ 0) (q : ℝ) :
    mirrorSet q (fun i ↦ 1 - F (w i)) = knockoffPlusSet q w := by
  classical
  let p : ι → ℝ := fun i ↦ 1 - F (w i)
  have hF0 : F 0 = 1 / 2 := by have h := hF_symm 0; rw [neg_zero] at h; linarith
  have hR (t : ℝ) : mirrorRightCount p (1 - F t) = knockoffPosCount w t := by
    rw [mirrorRightCount_eq_card_filter, knockoffPosCount_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      simp only [p, sub_le_sub_iff_left, hF_mono.le_iff_le])
  have hL (t : ℝ) : mirrorLeftCount p (1 - F t) = knockoffNegCount w t := by
    rw [mirrorLeftCount_eq_card_filter, knockoffNegCount_eq_card_filter]
    exact congrArg Finset.card (Finset.filter_congr fun i _ ↦ by
      dsimp only [p]; rw [show 1 - (1 - F t) = F t by ring, ← hF_symm (w i), hF_mono.le_iff_le]
      exact le_neg)
  have hcand_iff (u : ℝ) :
      u ∈ mirrorCandidateSet p ↔ ∃ t ∈ knockoffCandidateSet w, 1 - F t = u := by
    rw [mem_mirrorCandidateSet_iff]; constructor
    · rintro ⟨_, i, hi⟩; rw [min_one_sub_cdf_eq hF_mono hF_symm] at hi
      exact ⟨|w i|, (mem_knockoffCandidateSet_iff w _).mpr ⟨abs_pos.mpr (hw_ne i), i, rfl⟩, hi⟩
    · rintro ⟨t, ht, rfl⟩; obtain ⟨ht_pos, i, hi_abs⟩ := (mem_knockoffCandidateSet_iff w t).mp ht
      have hF_abs_lt_one : F |w i| < 1 := by
        by_cases hwi : 0 ≤ w i
        · rw [abs_of_nonneg hwi]; exact (hw_range i).2
        · push Not at hwi; rw [abs_of_neg hwi, hF_symm]; linarith [(hw_range i).1]
      exact ⟨⟨sub_pos.mpr (hi_abs ▸ hF_abs_lt_one),
        by have : 1 / 2 < F t := hF0 ▸ hF_mono ht_pos; linarith⟩, i,
        by rw [min_one_sub_cdf_eq hF_mono hF_symm, hi_abs]⟩
  have hadm_iff (u : ℝ) :
      u ∈ mirrorAdmissibleSet q p ↔ ∃ t ∈ knockoffAdmissibleSet q w, 1 - F t = u := by
    rw [mem_mirrorAdmissibleSet_iff, hcand_iff]; constructor
    · rintro ⟨⟨t, ht, rfl⟩, hr⟩
      exact ⟨t, (mem_knockoffAdmissibleSet_iff q w t).mpr ⟨ht, by rwa [← hR t, ← hL t]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩; rw [mem_knockoffAdmissibleSet_iff] at ht
      exact ⟨⟨t, ht.1, rfl⟩, by rw [hR t, hL t]; exact ht.2⟩
  by_cases hne : (knockoffAdmissibleSet q w).Nonempty
  · let tstar := (knockoffAdmissibleSet q w).min' hne
    have hustar : 1 - F tstar ∈ mirrorAdmissibleSet q p :=
      (hadm_iff (1 - F tstar)).mpr ⟨tstar, Finset.min'_mem _ hne, rfl⟩
    have hthr_eq : mirrorThreshold q p = 1 - F tstar := by
      rw [mirrorThreshold_eq_max' ⟨_, hustar⟩]; refine le_antisymm ?_ (Finset.le_max' _ _ hustar)
      obtain ⟨t, ht, ht_eq⟩ := (hadm_iff _).mp (Finset.max'_mem _ ⟨1 - F tstar, hustar⟩)
      rw [← ht_eq]; exact sub_le_sub_left (hF_mono.monotone (Finset.min'_le _ t ht)) 1
    ext i; rw [mem_mirrorSet_iff, mem_knockoffPlusSet_iff, hthr_eq,
      knockoffPlusThreshold_eq_coe_min' hne, EReal.coe_le_coe_iff]
    change 1 - F (w i) ≤ 1 - F tstar ↔ tstar ≤ w i; rw [sub_le_sub_iff_left, hF_mono.le_iff_le]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hm_empty : mirrorAdmissibleSet q p = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]; intro hu
      obtain ⟨t, ht, _⟩ := (hadm_iff u).mp hu; simp [hne] at ht
    rw [mirrorSet_eq_empty_of_admissible_empty q hm_empty (fun i ↦ sub_pos.mpr (hw_range i).2),
      knockoffPlusSet_eq_empty_of_admissible_eq_empty hne]

/-- Exact equivalence between the mirror `p`-value procedure and Knockoff+ with
`w i = 1 / 2 - p i` whenever every `p i` lies strictly in `(0, 1) \ {1 / 2}`. -/
theorem mirrorSet_eq_knockoffPlusSet {p : ι → ℝ} (hp_range : ∀ i : ι, p i ∈ Set.Ioo (0 : ℝ) 1)
    (hp_ne : ∀ i : ι, p i ≠ 1 / 2) (q : ℝ) :
    mirrorSet q p = knockoffPlusSet q (fun i ↦ 1 / 2 - p i) := by
  let F : ℝ → ℝ := fun x ↦ 1 / 2 + x
  have hp_eq : p = fun i ↦ 1 - F (1 / 2 - p i) := by ext i; dsimp only [F]; ring
  conv_lhs => rw [hp_eq]
  exact mirrorSet_eq_knockoffPlusSet_of_symm (fun _ _ h ↦ by dsimp only [F]; linarith)
    (fun x ↦ by dsimp only [F]; ring) (fun i ↦ by
      rw [show F (1 / 2 - p i) = 1 - p i by dsimp only [F]; ring]
      exact ⟨sub_pos.mpr (hp_range i).2, sub_lt_self 1 (hp_range i).1⟩)
    (fun i h ↦ hp_ne i (by linarith)) q

end MirrorProcedure

end Statistics
