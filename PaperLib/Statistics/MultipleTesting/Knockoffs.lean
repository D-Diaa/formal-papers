module

public import PaperLib.Statistics.MultipleTesting.KnockoffFilter

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Knockoff+ Supermartingale and Finite-Sample False Discovery Rate Control

Reusable finite-sample false discovery rate (FDR) control for the Barber--Candès (2015) and
Candès--Fan--Janson--Lv (2018) Model-X Knockoff+ filter, built on top of
`PaperLib.Statistics.MultipleTesting.KnockoffFilter`:

1. **Knockoff+ stopped null supermartingale ratio**: `Statistics.nullSupermartingaleRatio`,
   `Statistics.nullRatioAtThreshold`, measurability (`Statistics.measurable_nullRatioAtThreshold`),
   and the deterministic false discovery proportion bound
   `Statistics.card_knockoffSelection_inter_div_le` and `Statistics.fdp_knockoffSelection_le`.
2. **Sign-flip supermartingale sum inequality and FDR control**:
   `Statistics.sum_nullRatioAtThreshold_flipSignSubset_le`,
   `Statistics.integral_nullRatioAtThreshold_le_one`,
   `Statistics.fdr_knockoffSelection_le_of_isNullSignFlipInvariant`, and
   `Statistics.fdr_knockoffSelection_le_of_isModelXKnockoff`.
3. **Non-vacuity and sharpness witnesses**: `Statistics.knockoffModelXWitness_fdr_control`,
   `Statistics.knockoffModelXWitness_selection_nonempty`, and `Statistics.knockoffSharpness_fdr_gt`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Set PaperLib.Statistics
open scoped Finset ENNReal NNReal ProbabilityTheory

namespace Statistics

/-! ### Knockoff+ supermartingale and finite-sample FDR control -/

section KnockoffFDRControl

/-- Empirical null supermartingale ratio `#{j ∈ I₀ | t ≤ w j} / (1 + #{j ∈ I₀ | w j ≤ -t})`
for a null subset `I₀ : Finset ι` and statistic vector `w : ι → ℝ`. -/
def nullSupermartingaleRatio {ι : Type*} (I₀ : Finset ι) (w : ι → ℝ) (t : ℝ) : ℝ :=
  let _ := Classical.decPred fun j ↦ t ≤ w j
  let _ := Classical.decPred fun j ↦ w j ≤ -t
  (#(I₀.filter fun j ↦ t ≤ w j) : ℝ) / (1 + (#(I₀.filter fun j ↦ w j ≤ -t) : ℝ))

/-- Definitional equality for `nullSupermartingaleRatio`. -/
theorem nullSupermartingaleRatio_def {ι : Type*} (I₀ : Finset ι) (w : ι → ℝ) (t : ℝ) :
    nullSupermartingaleRatio I₀ w t =
      let _ := Classical.decPred fun j ↦ t ≤ w j
      let _ := Classical.decPred fun j ↦ w j ≤ -t
      (#(I₀.filter fun j ↦ t ≤ w j) : ℝ) / (1 + (#(I₀.filter fun j ↦ w j ≤ -t) : ℝ)) := by
  rfl

private lemma nullSupermartingaleRatio_eq {ι : Type*} (I₀ : Finset ι) (w : ι → ℝ) (t : ℝ)
    [d₁ : DecidablePred fun j ↦ t ≤ w j] [d₂ : DecidablePred fun j ↦ w j ≤ -t] :
    nullSupermartingaleRatio I₀ w t =
      (#(@Finset.filter _ (fun j ↦ t ≤ w j) d₁ I₀) : ℝ) /
        (1 + (#(@Finset.filter _ (fun j ↦ w j ≤ -t) d₂ I₀) : ℝ)) := by
  rw [nullSupermartingaleRatio_def]
  dsimp only
  rw [Subsingleton.elim (Classical.decPred fun j ↦ t ≤ w j) d₁,
    Subsingleton.elim (Classical.decPred fun j ↦ w j ≤ -t) d₂]

/-- `nullSupermartingaleRatio` is always nonnegative. -/
theorem nullSupermartingaleRatio_nonneg {ι : Type*} (I₀ : Finset ι) (w : ι → ℝ) (t : ℝ) :
    0 ≤ nullSupermartingaleRatio I₀ w t := by
  rw [nullSupermartingaleRatio_def]; positivity

/-- Stopped null supermartingale ratio evaluated at `knockoffThreshold q w` (and `0` at `⊤`). -/
def nullRatioAtThreshold {ι : Type*} [Fintype ι] (I₀ : Finset ι) (q : ℝ) (w : ι → ℝ) : ℝ :=
  match knockoffThreshold q w with
  | ⊤ => 0
  | (t : ℝ) => nullSupermartingaleRatio I₀ w t

/-- Definitional equality for `nullRatioAtThreshold`. -/
theorem nullRatioAtThreshold_def {ι : Type*} [Fintype ι] (I₀ : Finset ι) (q : ℝ) (w : ι → ℝ) :
    nullRatioAtThreshold I₀ q w =
      match knockoffThreshold q w with
      | ⊤ => 0
      | (t : ℝ) => nullSupermartingaleRatio I₀ w t := by
  rfl

/-- `nullRatioAtThreshold` is always nonnegative. -/
theorem nullRatioAtThreshold_nonneg {ι : Type*} [Fintype ι]
    (I₀ : Finset ι) (q : ℝ) (w : ι → ℝ) :
    0 ≤ nullRatioAtThreshold I₀ q w := by
  rw [nullRatioAtThreshold_def]
  cases knockoffThreshold q w <;> simp [nullSupermartingaleRatio_nonneg]

private theorem nullRatioAtThreshold_le_card {ι : Type*} [Fintype ι]
    (I₀ : Finset ι) (q : ℝ) (w : ι → ℝ) :
    nullRatioAtThreshold I₀ q w ≤ (#I₀ : ℝ) := by
  classical
  rw [nullRatioAtThreshold_def]
  cases knockoffThreshold q w with
  | top => positivity
  | coe t =>
    dsimp only
    rw [nullSupermartingaleRatio_eq]
    have hnum : (#(I₀.filter fun j ↦ t ≤ w j) : ℝ) ≤ #I₀ :=
      Nat.cast_le.mpr (Finset.card_filter_le I₀ _)
    have hden : (1 : ℝ) ≤ 1 + (#(I₀.filter fun j ↦ w j ≤ -t) : ℝ) :=
      le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact (div_le_self (Nat.cast_nonneg _) hden).trans hnum

/-- **Deterministic Knockoff+ FDP bound on any null subset `I₀`**: for any `q : ℝ`,
`#(knockoffSelection q w ∩ I₀) / max #(knockoffSelection q w) 1 ≤ q * nullRatioAtThreshold I₀ q w`.
-/
theorem card_knockoffSelection_inter_div_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I₀ : Finset ι) (q : ℝ) (w : ι → ℝ) :
    (#(knockoffSelection q w ∩ I₀) : ℝ) / max (#(knockoffSelection q w) : ℝ) 1 ≤
      q * nullRatioAtThreshold I₀ q w := by
  classical
  rw [nullRatioAtThreshold_def]
  cases hT : knockoffThreshold q w with
  | top => simp [knockoffSelection_empty_of_eq_top hT]
  | coe t =>
    dsimp only
    have hratio := knockoffRatio_le_of_knockoffThreshold_eq_coe q w hT
    have hsel : knockoffSelection q w = Finset.univ.filter fun j ↦ t ≤ w j := by
      ext j; simp [mem_knockoffSelection_iff, hT]
    have hinter : knockoffSelection q w ∩ I₀ = I₀.filter fun j ↦ t ≤ w j := by
      ext j; simp [hsel, and_comm]
    have hleA : #(I₀.filter fun j ↦ w j ≤ -t) ≤ #(Finset.univ.filter fun j ↦ w j ≤ -t) :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ I₀))
    rw [hinter, hsel, nullSupermartingaleRatio_eq]
    set Vp : ℝ := (#(I₀.filter fun j ↦ t ≤ w j) : ℝ)
    set Vn : ℝ := (#(I₀.filter fun j ↦ w j ≤ -t) : ℝ)
    set R : ℝ := (#(Finset.univ.filter fun j ↦ t ≤ w j) : ℝ)
    set A : ℝ := (#(Finset.univ.filter fun j ↦ w j ≤ -t) : ℝ)
    have hVp : 0 ≤ Vp := Nat.cast_nonneg _
    have hVnA : Vn ≤ A := Nat.cast_le.mpr hleA
    have hR1 : (0 : ℝ) < max R 1 := by positivity
    have hVn1 : (0 : ℝ) < 1 + Vn := by positivity
    calc Vp / max R 1
        = (Vp / (1 + Vn)) * ((1 + Vn) / max R 1) := by rw [div_mul_div_cancel₀ hVn1.ne']
      _ ≤ (Vp / (1 + Vn)) * ((1 + A) / max R 1) := by gcongr
      _ ≤ (Vp / (1 + Vn)) * q := by gcongr; simpa [knockoffRatio_def, A, R] using hratio
      _ = q * (Vp / (1 + Vn)) := mul_comm _ _

/-- **Deterministic Knockoff+ false discovery proportion bound** in terms of `Statistics.fdp`. -/
theorem fdp_knockoffSelection_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure Ω)) (μ : Measure Ω) (q : ℝ) (w : ι → ℝ) :
    fdp H μ (knockoffSelection q w) ≤ q * nullRatioAtThreshold (trueNulls H μ) q w := by
  rw [fdp_def, falseDiscoveries_def]
  exact card_knockoffSelection_inter_div_le (trueNulls H μ) q w

private theorem measurable_nullSupermartingaleRatio_comp {Ω ι : Type*} [MeasurableSpace Ω]
    (I₀ : Finset ι) {W : Ω → ι → ℝ} (hW : Measurable W) {T : Ω → ℝ} (hT : Measurable T) :
    Measurable fun ω ↦ nullSupermartingaleRatio I₀ (W ω) (T ω) := by
  classical
  have hWi : ∀ j : ι, Measurable fun ω ↦ W ω j := fun j ↦ (measurable_pi_apply j).comp hW
  have h_eq : (fun ω ↦ nullSupermartingaleRatio I₀ (W ω) (T ω)) = fun ω ↦
      (∑ j ∈ I₀, if T ω ≤ W ω j then (1 : ℝ) else 0) /
        (1 + ∑ j ∈ I₀, if W ω j ≤ -T ω then (1 : ℝ) else 0) := by
    ext ω; rw [nullSupermartingaleRatio_eq, Finset.card_filter, Finset.card_filter]; push_cast; rfl
  rw [h_eq]
  exact (Finset.measurable_fun_sum _ fun j _ ↦
    Measurable.ite (measurableSet_le hT (hWi j)) measurable_const measurable_const).div
    (measurable_const.add (Finset.measurable_fun_sum _ fun j _ ↦
      Measurable.ite (measurableSet_le (hWi j) hT.neg) measurable_const measurable_const))

/-- `nullRatioAtThreshold I₀ q` is Borel measurable on `ι → ℝ`. -/
@[fun_prop]
theorem measurable_nullRatioAtThreshold {ι : Type*} [Fintype ι]
    (I₀ : Finset ι) (q : ℝ) :
    Measurable (nullRatioAtThreshold I₀ q : (ι → ℝ) → ℝ) := by
  classical
  let n := Fintype.card ι
  let e := Fintype.equivFin ι
  let mag : Fin n → (ι → ℝ) → ℝ := fun i w ↦ |w (e.symm i)|
  have hmag : ∀ i, Measurable (mag i) := fun i ↦
    continuous_abs.measurable.comp (measurable_pi_apply (e.symm i))
  let isMinIdx : Fin n → (ι → ℝ) → Prop := fun i w ↦
    0 < mag i w ∧ knockoffRatio w (mag i w) ≤ q ∧
    (∀ j : Fin n, 0 < mag j w → knockoffRatio w (mag j w) ≤ q → mag i w ≤ mag j w) ∧
    (∀ j : Fin n, j < i → mag j w ≠ mag i w)
  have hisMin_meas : ∀ i, MeasurableSet {w | isMinIdx i w} := fun i ↦ by
    have hset : {w | isMinIdx i w} =
        ({w | 0 < mag i w} ∩ {w | knockoffRatio w (mag i w) ≤ q}) ∩
        ((⋂ j : Fin n, ({w | 0 < mag j w}ᶜ ∪ {w | knockoffRatio w (mag j w) ≤ q}ᶜ) ∪
          {w | mag i w ≤ mag j w}) ∩
        (⋂ j : Fin n, ⋂ _ : j < i, {w | mag j w = mag i w}ᶜ)) := by
      ext w; simp [isMinIdx, imp_iff_not_or, and_assoc, or_assoc]
    rw [hset]
    exact ((measurableSet_lt measurable_const (hmag i)).inter
      (measurableSet_le (measurable_knockoffRatio measurable_id (hmag i))
        measurable_const)).inter ((MeasurableSet.iInter fun j ↦
      ((measurableSet_lt measurable_const (hmag j)).compl.union
        (measurableSet_le (measurable_knockoffRatio measurable_id (hmag j))
          measurable_const).compl).union
        (measurableSet_le (hmag i) (hmag j))).inter
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ : j < i ↦
        (measurableSet_eq_fun (hmag j) (hmag i)).compl))
  have hisMin_uniq : ∀ {i₁ i₂ w}, isMinIdx i₁ w → isMinIdx i₂ w → i₁ = i₂ := by
    intro i₁ i₂ w h₁ h₂
    have heq : mag i₁ w = mag i₂ w := le_antisymm (h₁.2.2.1 i₂ h₂.1 h₂.2.1)
      (h₂.2.2.1 i₁ h₁.1 h₁.2.1)
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hlt
    · exact absurd heq (h₂.2.2.2 i₁ hlt)
    · rfl
    · exact absurd heq.symm (h₁.2.2.2 i₂ hlt)
  have h_eq : nullRatioAtThreshold I₀ q = fun w ↦
      ∑ i : Fin n, {w' | isMinIdx i w'}.indicator
        (fun w' ↦ nullSupermartingaleRatio I₀ w' (mag i w')) w := by
    ext w
    rw [nullRatioAtThreshold_def]
    cases hT : knockoffThreshold q w with
    | top =>
      symm
      refine Finset.sum_eq_zero fun i _ ↦ Set.indicator_apply_eq_zero.mpr fun hi ↦ ?_
      rw [Set.mem_ofPred_eq] at hi
      have hle := knockoffThreshold_le_of_le q w
        ((mem_knockoffPositiveMags_iff w (mag i w)).mpr ⟨hi.1, e.symm i, rfl⟩) hi.2.1
      rw [hT, top_le_iff] at hle
      exact (WithTop.coe_ne_top hle).elim
    | coe u =>
      rw [knockoffThreshold_def] at hT
      have hu_mem := Finset.mem_of_min hT
      rw [Finset.mem_filter, mem_knockoffPositiveMags_iff] at hu_mem
      rcases hu_mem with ⟨⟨hu_pos, k, hk⟩, hu_rat⟩
      let S : Finset (Fin n) := Finset.univ.filter fun i ↦ mag i w = u
      have hS : S.Nonempty := ⟨e k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [mag, hk]⟩⟩
      let i₀ := S.min' hS
      have hi₀_mag : mag i₀ w = u := (Finset.mem_filter.mp (S.min'_mem hS)).2
      have hi₀ : isMinIdx i₀ w := by
        refine ⟨hi₀_mag ▸ hu_pos, hi₀_mag ▸ hu_rat, fun j hj_pos hj_rat ↦ ?_,
          fun j hj_lt heq ↦ ?_⟩
        · have hle := knockoffThreshold_le_of_le q w
            ((mem_knockoffPositiveMags_iff w (mag j w)).mpr ⟨hj_pos, e.symm j, rfl⟩) hj_rat
          rw [knockoffThreshold_def, hT, WithTop.coe_le_coe] at hle
          exact hi₀_mag ▸ hle
        · exact not_le_of_gt hj_lt (S.min'_le j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hi₀_mag⟩))
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ Set.indicator_of_notMem
        (fun hi ↦ hne (hisMin_uniq hi hi₀)) _) (by simp),
        Set.indicator_of_mem hi₀, hi₀_mag]
  rw [h_eq]
  exact Finset.measurable_fun_sum _ fun i _ ↦
    (measurable_nullSupermartingaleRatio_comp I₀ measurable_id (hmag i)).indicator
      (hisMin_meas i)

private theorem nullRatioAtThreshold_erase_of_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I₀ : Finset ι) (q : ℝ) (w : ι → ℝ) {j₀ : ι} (hj₀ : w j₀ = 0) :
    nullRatioAtThreshold I₀ q w = nullRatioAtThreshold (I₀.erase j₀) q w := by
  classical
  rw [nullRatioAtThreshold_def, nullRatioAtThreshold_def]
  cases hT : knockoffThreshold q w with
  | top => rfl
  | coe t =>
    have ht_pos : 0 < t := WithTop.coe_lt_coe.mp (hT ▸ knockoffThreshold_pos q w)
    have h1 : I₀.filter (fun j ↦ t ≤ w j) = (I₀.erase j₀).filter (fun j ↦ t ≤ w j) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hj, hle⟩ ↦ ⟨⟨fun h ↦ by subst h; linarith, hj⟩, hle⟩,
        fun ⟨⟨_, hj⟩, hle⟩ ↦ ⟨hj, hle⟩⟩
    have h2 : I₀.filter (fun j ↦ w j ≤ -t) = (I₀.erase j₀).filter (fun j ↦ w j ≤ -t) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hj, hle⟩ ↦ ⟨⟨fun h ↦ by subst h; linarith, hj⟩, hle⟩,
        fun ⟨⟨_, hj⟩, hle⟩ ↦ ⟨hj, hle⟩⟩
    dsimp only
    rw [nullSupermartingaleRatio_eq, nullSupermartingaleRatio_eq, h1, h2]

private theorem real_ratio_supermartingale_step (a b k : ℕ) (hab : a + b = k + 1) :
    (a : ℝ) * (((a : ℝ) - 1) / (1 + (b : ℝ))) + (b : ℝ) * ((a : ℝ) / (b : ℝ)) ≤
      ((k : ℝ) + 1) * ((a : ℝ) / (1 + (b : ℝ))) := by
  rcases a with _ | a
  · simp
  · rcases b with _ | b
    · have hab' : (a : ℝ) + 1 = (k : ℝ) + 1 := by exact_mod_cast hab
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, div_one, div_zero,
        add_sub_cancel_right, mul_zero]
      nlinarith
    · have hab' : (a : ℝ) + 1 + ((b : ℝ) + 1) = (k : ℝ) + 1 := by exact_mod_cast hab
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      have hb1 : (b : ℝ) + 1 ≠ 0 := by positivity
      have hb2 : 1 + ((b : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      nlinarith

private theorem card_fin_lt {m k : ℕ} (hk : k ≤ m) :
    #(Finset.univ.filter fun j : Fin m ↦ j.1 < k) = k := by
  have heq : (Finset.univ.filter fun j : Fin m ↦ j.1 < k) =
      (Finset.univ : Finset (Fin k)).image (Fin.castLE hk) := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Fin.exists_iff, Fin.castLE_mk, Fin.mk.injEq, exists_prop, exists_eq_right]
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hk),
    Finset.card_univ, Fintype.card_fin]

private theorem le_antitone_iff_lt_card {m : ℕ} (f : Fin m → ℝ)
    (hf : ∀ {i₁ i₂ : Fin m}, i₁.1 ≤ i₂.1 → f i₂ ≤ f i₁) (u : ℝ) (i : Fin m) :
    u ≤ f i ↔ i.1 < #(Finset.univ.filter fun j : Fin m ↦ u ≤ f j) := by
  classical
  set k := #(Finset.univ.filter fun j : Fin m ↦ u ≤ f j)
  constructor
  · intro hle
    by_contra hk
    rw [not_lt] at hk
    have hsub : (Finset.univ.filter fun j : Fin m ↦ j.1 < i.1 + 1) ⊆
        Finset.univ.filter fun j : Fin m ↦ u ≤ f j := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hle.trans (hf (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2))⟩
    have hcard := (card_fin_lt i.2).symm.trans_le (Finset.card_le_card hsub)
    omega
  · intro hlt
    by_contra hnot
    rw [not_le] at hnot
    have hsub : (Finset.univ.filter fun j : Fin m ↦ u ≤ f j) ⊆
        Finset.univ.filter fun j : Fin m ↦ j.1 < i.1 := fun j hj ↦ by
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hji
      rw [not_lt] at hji
      linarith [hf hji]
    have hcard := (Finset.card_le_card hsub).trans_eq (card_fin_lt i.2.le)
    omega

private theorem sum_nullRatioAtThreshold_nz_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I₀ : Finset ι) (q : ℝ) (w : ι → ℝ) (hw_nz : ∀ j ∈ I₀, w j ≠ 0) :
    ∑ s ∈ I₀.powerset, nullRatioAtThreshold I₀ q (flipSignSubset s w) ≤ (2 : ℝ) ^ #I₀ := by
  classical
  by_cases hm0 : #I₀ = 0
  · rw [Finset.card_eq_zero.mp hm0, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
      pow_zero, nullRatioAtThreshold_def]
    cases hT : knockoffThreshold q w <;> simp [hT, nullSupermartingaleRatio_eq]
  have hm : 0 < #I₀ := Nat.pos_of_ne_zero hm0
  set m := #I₀
  let L : List ι := I₀.toList.mergeSort (fun x y ↦ decide (|w y| ≤ |w x|))
  have hperm : L.Perm I₀.toList := List.mergeSort_perm _ _
  have hlen : L.length = m := hperm.length_eq.trans I₀.length_toList
  have hnodup : L.Nodup := hperm.nodup_iff.mpr I₀.nodup_toList
  let g : Fin m → ι := fun i ↦ L[i.1]'(lt_of_lt_of_eq i.2 hlen.symm)
  have hg_inj : Function.Injective g := fun i₁ i₂ h ↦ Fin.ext (hnodup.getElem_inj_iff.mp h)
  have hg_mem : ∀ i : Fin m, g i ∈ I₀ := fun i ↦
    I₀.mem_toList.mp (hperm.subset (List.getElem_mem _))
  have hg_surj : ∀ j ∈ I₀, ∃ i : Fin m, g i = j := fun j hj ↦
    let ⟨k, hk, hkj⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mpr (I₀.mem_toList.mpr hj))
    ⟨⟨k, hlen ▸ hk⟩, hkj⟩
  have hg_sort : ∀ {i₁ i₂ : Fin m}, i₁.1 ≤ i₂.1 → |w (g i₂)| ≤ |w (g i₁)| := by
    have hpair : L.Pairwise fun x y ↦ |w y| ≤ |w x| := by
      simpa using List.pairwise_mergeSort (le := fun x y : ι ↦ decide (|w y| ≤ |w x|))
        (fun a b c h1 h2 ↦ decide_eq_true ((of_decide_eq_true h2).trans (of_decide_eq_true h1)))
        (fun a b ↦ by simp [le_total]) I₀.toList
    intro i₁ i₂ hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [Fin.ext h]
    · exact List.pairwise_iff_getElem.mp hpair i₁.1 i₂.1
        (lt_of_lt_of_eq i₁.2 hlen.symm) (lt_of_lt_of_eq i₂.2 hlen.symm) h
  let ofBool : (Fin m → Bool) → Finset ι := fun ε ↦
    (Finset.univ.filter fun i : Fin m ↦ ε i != decide (0 < w (g i))).image g
  let toBool : Finset ι → (Fin m → Bool) := fun s i ↦ decide (0 < flipSignSubset s w (g i))
  have h_bij : ∑ s ∈ I₀.powerset, nullRatioAtThreshold I₀ q (flipSignSubset s w) =
      ∑ ε : Fin m → Bool, nullRatioAtThreshold I₀ q (flipSignSubset (ofBool ε) w) := by
    refine Finset.sum_bij (fun s _ ↦ toBool s) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_powerset] at hs₁ hs₂
      ext j
      by_cases hj : j ∈ I₀
      · obtain ⟨i, rfl⟩ := hg_surj j hj
        have hne := hw_nz (g i) hj
        have hi_eq := congr_fun heq i
        simp only [toBool, flipSignSubset_apply] at hi_eq
        rcases lt_trichotomy (w (g i)) 0 with hlt | h0 | hlt
        · by_cases h1 : g i ∈ s₁ <;> by_cases h2 : g i ∈ s₂ <;>
            simp [h1, h2, hlt, not_lt.mpr hlt.le] at hi_eq ⊢
        · exact (hne h0).elim
        · by_cases h1 : g i ∈ s₁ <;> by_cases h2 : g i ∈ s₂ <;>
            simp [h1, h2, hlt, not_lt.mpr hlt.le] at hi_eq ⊢
      · exact ⟨fun h ↦ (hj (hs₁ h)).elim, fun h ↦ (hj (hs₂ h)).elim⟩
    · intro ε _
      refine ⟨ofBool ε, Finset.mem_powerset.mpr
        (Finset.image_subset_iff.mpr fun i _ ↦ hg_mem i), ?_⟩
      ext i
      have hne := hw_nz (g i) (hg_mem i)
      have hmem : g i ∈ ofBool ε ↔ (ε i != decide (0 < w (g i))) = true := by
        simp [ofBool, hg_inj.eq_iff]
      simp only [toBool, flipSignSubset_apply, hmem]
      rcases lt_trichotomy (w (g i)) 0 with hlt | h0 | hlt
      · cases hε : ε i <;> simp [hlt, not_lt.mpr hlt.le]
      · exact (hne h0).elim
      · cases hε : ε i <;> simp [hlt, not_lt.mpr hlt.le]
    · intro s hs
      rw [Finset.mem_powerset] at hs
      congr 2
      ext j
      by_cases hj : j ∈ I₀
      · obtain ⟨i, rfl⟩ := hg_surj j hj
        have hne := hw_nz (g i) hj
        have hmem : g i ∈ ofBool (toBool s) ↔
            (decide (0 < flipSignSubset s w (g i)) != decide (0 < w (g i))) = true := by
          simp [ofBool, hg_inj.eq_iff, toBool]
        rw [hmem]
        rcases lt_trichotomy (w (g i)) 0 with hlt | h0 | hlt
        · by_cases hjs : g i ∈ s <;> simp [hjs, hlt, not_lt.mpr hlt.le]
        · exact (hne h0).elim
        · by_cases hjs : g i ∈ s <;> simp [hjs, hlt, not_lt.mpr hlt.le]
      · have hnot : j ∉ ofBool (toBool s) := by
          simp only [ofBool, Finset.mem_image, not_exists, not_and]
          rintro i _ rfl; exact hj (hg_mem i)
        simp only [hnot]
        exact ⟨fun h ↦ hj (hs h), False.elim⟩
  rw [h_bij]
  let wOf : (Fin m → Bool) → ι → ℝ := fun ε ↦ flipSignSubset (ofBool ε) w
  have hwOf_true : ∀ ε (i : Fin m), ε i = true → wOf ε (g i) = |w (g i)| := fun ε i hε ↦ by
    have hne := hw_nz (g i) (hg_mem i)
    have hmem : g i ∈ ofBool ε ↔ (ε i != decide (0 < w (g i))) = true := by
      simp [ofBool, hg_inj.eq_iff]
    rcases lt_trichotomy (w (g i)) 0 with hlt | h0 | hlt
    · simp [wOf, flipSignSubset_apply, hmem, hε, not_lt.mpr hlt.le, abs_of_neg hlt]
    · exact (hne h0).elim
    · simp [wOf, flipSignSubset_apply, hmem, hε, hlt, abs_of_pos hlt]
  have hwOf_false : ∀ ε (i : Fin m), ε i = false → wOf ε (g i) = -|w (g i)| := fun ε i hε ↦ by
    have hne := hw_nz (g i) (hg_mem i)
    have hmem : g i ∈ ofBool ε ↔ (ε i != decide (0 < w (g i))) = true := by
      simp [ofBool, hg_inj.eq_iff]
    rcases lt_trichotomy (w (g i)) 0 with hlt | h0 | hlt
    · simp [wOf, flipSignSubset_apply, hmem, hε, not_lt.mpr hlt.le, abs_of_neg hlt]
    · exact (hne h0).elim
    · simp [wOf, flipSignSubset_apply, hmem, hε, hlt, abs_of_pos hlt]
  have hwOf_out : ∀ ε {j : ι}, j ∉ I₀ → wOf ε j = w j := fun ε j hj ↦ by
    have hnot : j ∉ ofBool ε := by
      simp only [ofBool, Finset.mem_image, not_exists, not_and]; rintro i _ rfl; exact hj (hg_mem i)
    simp [wOf, flipSignSubset_apply, hnot]
  let A : ℕ → (Fin m → Bool) → ℕ := fun k ε ↦
    #(Finset.univ.filter fun i : Fin m ↦ i.1 < k ∧ ε i = true)
  let B : ℕ → (Fin m → Bool) → ℕ := fun k ε ↦
    #(Finset.univ.filter fun i : Fin m ↦ i.1 < k ∧ ε i = false)
  have hAB : ∀ {k}, k ≤ m → ∀ ε, A k ε + B k ε = k := by
    intro k hk ε
    have hA_eq : (Finset.univ.filter fun i : Fin m ↦ i.1 < k ∧ ε i = true) =
        (Finset.univ.filter fun i : Fin m ↦ i.1 < k).filter (fun i ↦ ε i = true) := by
      ext i; simp [and_comm]
    have hB_eq : (Finset.univ.filter fun i : Fin m ↦ i.1 < k ∧ ε i = false) =
        (Finset.univ.filter fun i : Fin m ↦ i.1 < k).filter (fun i ↦ ¬ (ε i = true)) := by
      ext i; cases ε i <;> simp [and_comm]
    dsimp only [A, B]
    rw [hA_eq, hB_eq, Finset.card_filter_add_card_filter_not, card_fin_lt hk]
  let inBucket : ℕ → ℝ → Prop := fun k u ↦ ∀ i : Fin m, u ≤ |w (g i)| ↔ i.1 < k
  have hBucket_ex : ∀ u : ℝ, ∃ k ≤ m, inBucket k u := fun u ↦
    ⟨#(Finset.univ.filter fun j : Fin m ↦ u ≤ |w (g j)|),
      (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m),
      fun i ↦ le_antitone_iff_lt_card (fun j ↦ |w (g j)|) hg_sort u i⟩
  have hBucket_lt : ∀ {k₁ k₂ u₁ u₂}, k₁ ≤ m → k₂ ≤ m →
      inBucket k₁ u₁ → inBucket k₂ u₂ → k₁ < k₂ → u₂ < u₁ := by
    intro k₁ k₂ u₁ u₂ hk₁ hk₂ hb₁ hb₂ hlt
    have h2 := (hb₂ ⟨k₁, lt_of_lt_of_le hlt hk₂⟩).mpr hlt
    have h1 : ¬ (u₁ ≤ |w (g ⟨k₁, lt_of_lt_of_le hlt hk₂⟩)|) := by
      rw [hb₁]; exact Nat.lt_irrefl k₁
    linarith
  have hBucket_cards : ∀ {k u}, k ≤ m → 0 < u → inBucket k u → ∀ ε,
      #(I₀.filter fun j ↦ u ≤ wOf ε j) = A k ε ∧
      #(I₀.filter fun j ↦ wOf ε j ≤ -u) = B k ε := by
    intro k u hk hu hb ε
    constructor
    · have heq : I₀.filter (fun j ↦ u ≤ wOf ε j) =
          (Finset.univ.filter fun i : Fin m ↦ i.1 < k ∧ ε i = true).image g := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hj, hle⟩
          obtain ⟨i, rfl⟩ := hg_surj j hj
          cases hε : ε i
          · rw [hwOf_false ε i hε] at hle; linarith [abs_nonneg (w (g i))]
          · rw [hwOf_true ε i hε] at hle; exact ⟨i, ⟨(hb i).mp hle, hε⟩, rfl⟩
        · rintro ⟨i, ⟨hik, hε⟩, rfl⟩
          exact ⟨hg_mem i, by rw [hwOf_true ε i hε]; exact (hb i).mpr hik⟩
      rw [heq, Finset.card_image_of_injective _ hg_inj]
    · have heq : I₀.filter (fun j ↦ wOf ε j ≤ -u) =
          (Finset.univ.filter fun i : Fin m ↦ i.1 < k ∧ ε i = false).image g := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hj, hle⟩
          obtain ⟨i, rfl⟩ := hg_surj j hj
          cases hε : ε i
          · rw [hwOf_false ε i hε] at hle; exact ⟨i, ⟨(hb i).mp (by linarith), hε⟩, rfl⟩
          · rw [hwOf_true ε i hε] at hle; linarith [abs_nonneg (w (g i))]
        · rintro ⟨i, ⟨hik, hε⟩, rfl⟩
          exact ⟨hg_mem i, by rw [hwOf_false ε i hε]; linarith [(hb i).mpr hik]⟩
      rw [heq, Finset.card_image_of_injective _ hg_inj]
  let E : ℕ → (Fin m → Bool) → Prop := fun k ε ↦
    ∃ u ∈ knockoffPositiveMags w, inBucket k u ∧ knockoffRatio (wOf ε) u ≤ q
  let τ : (Fin m → Bool) → ℕ := fun ε ↦
    ((Finset.range (m + 1)).filter fun k ↦ k = 0 ∨ E k ε).max' ⟨0, by simp⟩
  have hτ_le : ∀ ε, τ ε ≤ m := fun ε ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp
      (Finset.max'_mem _ ⟨0, by simp⟩)).1)
  have hτ_ratio : ∀ ε, nullRatioAtThreshold I₀ q (wOf ε) =
      (A (τ ε) ε : ℝ) / (1 + (B (τ ε) ε : ℝ)) := by
    intro ε
    rw [nullRatioAtThreshold_def]
    cases hT : knockoffThreshold q (wOf ε) with
    | top =>
      have hno : ∀ k ≤ m, ¬ E k ε := by
        rintro k _ ⟨u, hu_mag, _, hu_rat⟩
        have hle := knockoffThreshold_le_of_le q (wOf ε)
          ((knockoffPositiveMags_flipSignSubset (ofBool ε) w).symm ▸ hu_mag) hu_rat
        rw [hT, top_le_iff] at hle
        exact WithTop.coe_ne_top hle
      have hτ0 : τ ε = 0 := by
        apply le_antisymm _ (Nat.zero_le _)
        refine Finset.max'_le _ _ _ fun k hk ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hk
        rcases hk.2 with rfl | hEk
        · exact le_rfl
        · exact False.elim (hno k (Nat.lt_succ_iff.mp hk.1) hEk)
      simp [hτ0, A, B]
    | coe u =>
      rw [knockoffThreshold_def] at hT
      have hu_mem := Finset.mem_of_min hT
      rw [Finset.mem_filter, knockoffPositiveMags_flipSignSubset] at hu_mem
      rcases hu_mem with ⟨hu_mag, hu_rat⟩
      have hu_pos := pos_of_mem_knockoffPositiveMags hu_mag
      obtain ⟨k, hk_le, hbu⟩ := hBucket_ex u
      obtain ⟨hcardA, hcardB⟩ := hBucket_cards hk_le hu_pos hbu ε
      have hno_gt : ∀ r, k < r → r ≤ m → ¬ E r ε := by
        rintro r hkr hr_le ⟨u', hu'_mag, hbu', hu'_rat⟩
        have hu'_lt : u' < u := hBucket_lt hk_le hr_le hbu hbu' hkr
        have hle := knockoffThreshold_le_of_le q (wOf ε)
          ((knockoffPositiveMags_flipSignSubset (ofBool ε) w).symm ▸ hu'_mag) hu'_rat
        rw [knockoffThreshold_def, hT, WithTop.coe_le_coe] at hle
        linarith
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · have hτ0 : τ ε = 0 := by
          apply le_antisymm _ (Nat.zero_le _)
          refine Finset.max'_le _ _ _ fun r hr ↦ ?_
          rw [Finset.mem_filter, Finset.mem_range] at hr
          rcases hr.2 with rfl | hEr
          · exact le_rfl
          · by_contra hr0
            rw [not_le] at hr0
            exact hno_gt r hr0 (Nat.lt_succ_iff.mp hr.1) hEr
        have hA0 : A 0 ε = 0 := by simp [A]
        dsimp only
        rw [nullSupermartingaleRatio_eq, hcardA, hA0, hτ0, hA0]; simp
      · have hk_mem : k ∈ (Finset.range (m + 1)).filter fun r ↦ r = 0 ∨ E r ε :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le),
            Or.inr ⟨u, hu_mag, hbu, hu_rat⟩⟩
        have hτ_eq : τ ε = k := by
          refine le_antisymm (Finset.max'_le _ _ _ fun r hr ↦ ?_) (Finset.le_max' _ k hk_mem)
          rw [Finset.mem_filter, Finset.mem_range] at hr
          rcases hr.2 with rfl | hEr
          · exact Nat.zero_le k
          · by_contra hrk
            exact hno_gt r (lt_of_not_ge hrk) (Nat.lt_succ_iff.mp hr.1) hEr
        dsimp only
        rw [nullSupermartingaleRatio_eq, hτ_eq, hcardA, hcardB]
  let Y : ℕ → (Fin m → Bool) → ℝ := fun k ε ↦
    if k ≤ τ ε then (A (τ ε) ε : ℝ) / (1 + (B (τ ε) ε : ℝ))
    else (A k ε : ℝ) / (1 + (B k ε : ℝ))
  have hY_0 : ∀ ε, Y 0 ε = nullRatioAtThreshold I₀ q (wOf ε) := fun ε ↦ by
    simp [Y, hτ_ratio ε]
  have hY_m : ∑ ε : Fin m → Bool, Y m ε ≤ (2 : ℝ) ^ m := by
    have hYm_eq : ∀ ε, Y m ε = (A m ε : ℝ) / (1 + (B m ε : ℝ)) := fun ε ↦ by
      dsimp only [Y]
      split_ifs with h
      · have heq : τ ε = m := le_antisymm (hτ_le ε) h
        rw [heq]
      · rfl
    rw [Finset.sum_congr rfl fun ε _ ↦ hYm_eq ε]
    let toFinset : (Fin m → Bool) ≃ Finset (Fin m) :=
      { toFun := fun ε ↦ Finset.univ.filter fun i ↦ ε i = true
        invFun := fun s i ↦ decide (i ∈ s)
        left_inv := fun ε ↦ by ext i; cases h : ε i <;> simp [h]
        right_inv := fun s ↦ by ext i; simp }
    have hAB_fs : ∀ ε, A m ε = #(toFinset ε) ∧ B m ε = m - #(toFinset ε) := fun ε ↦ by
      have hA : A m ε = #(toFinset ε) := by
        dsimp only [A, toFinset]
        congr 1; ext i; simp
      have hsum := hAB le_rfl ε
      exact ⟨hA, by omega⟩
    have hsum_fs : ∑ ε : Fin m → Bool, (A m ε : ℝ) / (1 + (B m ε : ℝ)) =
        ∑ s : Finset (Fin m), (#s : ℝ) / (1 + ((m - #s : ℕ) : ℝ)) := by
      refine Fintype.sum_equiv toFinset _ _ fun ε ↦ ?_
      rw [(hAB_fs ε).1, (hAB_fs ε).2]
    rw [hsum_fs]
    have hfib := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin m))))
      (t := Finset.range (m + 1)) (g := Finset.card)
      (fun s _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ s).trans_eq (Fintype.card_fin m))))
      (fun s ↦ (#s : ℝ) / (1 + ((m - #s : ℕ) : ℝ)))).symm
    rw [hfib]
    have hterm_k : ∀ k ∈ Finset.range (m + 1),
        (∑ s ∈ Finset.univ.filter fun s : Finset (Fin m) ↦ #s = k,
          (#s : ℝ) / (1 + ((m - #s : ℕ) : ℝ))) =
          (m.choose k : ℝ) * ((k : ℝ) / (1 + ((m - k : ℕ) : ℝ))) := fun k _ ↦ by
      have hfilt : (Finset.univ.filter fun s : Finset (Fin m) ↦ #s = k) =
          (Finset.univ : Finset (Fin m)).powersetCard k := by
        ext s; simp [Finset.mem_powersetCard]
      rw [hfilt, Finset.sum_congr rfl fun s hs ↦ by
        rw [(Finset.mem_powersetCard.mp hs).2]]
      simp [Finset.card_powersetCard]
    rw [Finset.sum_congr rfl hterm_k, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_div, mul_zero, add_zero]
    have hchoose_term : ∀ k ∈ Finset.range m,
        (m.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) / (1 + ((m - (k + 1) : ℕ) : ℝ))) =
          (m.choose k : ℝ) := fun k hk ↦ by
      have hkm : k < m := Finset.mem_range.mp hk
      have hsub : 1 + (m - (k + 1)) = m - k := by omega
      have hden_pos : (0 : ℝ) < ((m - k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hkm)
      have hden_eq : (1 : ℝ) + ((m - (k + 1) : ℕ) : ℝ) = ((m - k : ℕ) : ℝ) := by
        exact_mod_cast hsub
      have hnat : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) :=
        Nat.choose_succ_right_eq m k
      have hreal : (m.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hden_eq, ← mul_div_assoc, hreal, mul_div_cancel_right₀ _ hden_pos.ne']
    rw [Finset.sum_congr rfl hchoose_term]
    have hle_sum : ∑ k ∈ Finset.range m, (m.choose k : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ m)) (fun _ _ _ ↦ Nat.cast_nonneg _)
    refine hle_sum.trans_eq ?_
    exact_mod_cast Nat.sum_range_choose m
  have hY_step : ∀ k, k < m →
      ∑ ε : Fin m → Bool, Y k ε ≤ ∑ ε : Fin m → Bool, Y (k + 1) ε := by
    intro k hkm
    let kIdx : Fin m := ⟨k, hkm⟩
    let σ : Fin (k + 1) → Equiv.Perm (Fin m) := fun i ↦
      Equiv.swap ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩ kIdx
    let swapE : Fin (k + 1) → (Fin m → Bool) ≃ (Fin m → Bool) := fun i ↦
      Equiv.piCongrLeft (fun _ ↦ Bool) (σ i).symm
    have hswapE_apply : ∀ i ε j, swapE i ε j = ε (σ i j) := fun i ε j ↦ by
      simp [swapE, Equiv.piCongrLeft_apply]
    have hA_k1 : ∀ i ε, A (k + 1) (swapE i ε) = A (k + 1) ε := fun i ε ↦ by
      dsimp only [A]
      refine Finset.card_bij (fun j _ ↦ σ i j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ (σ i).injective h) (fun j hj ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hswapE_apply] at hj ⊢
        refine ⟨?_, hj.2⟩
        by_cases h1 : j = ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩
        · subst h1; simp [σ, kIdx]
        · by_cases h2 : j = kIdx
          · subst h2; simp [σ, i.2]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, hj.1]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hswapE_apply] at hj ⊢
        refine ⟨(σ i).symm j, ⟨?_, ?_⟩, (σ i).apply_symm_apply j⟩
        · have hsymm : (σ i).symm j = σ i j := by dsimp only [σ]; rw [Equiv.symm_swap]
          rw [hsymm]
          by_cases h1 : j = ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩
          · subst h1; simp [σ, kIdx]
          · by_cases h2 : j = kIdx
            · subst h2; simp [σ, i.2]
            · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, hj.1]
        · simpa using hj.2
    have hB_k1 : ∀ i ε, B (k + 1) (swapE i ε) = B (k + 1) ε := fun i ε ↦ by
      have h1 := hAB (by omega : k + 1 ≤ m) (swapE i ε)
      have h2 := hAB (by omega : k + 1 ≤ m) ε
      rw [hA_k1 i ε] at h1; omega
    have hE_ge : ∀ i ε r, k + 1 ≤ r → r ≤ m → (E r (swapE i ε) ↔ E r ε) := by
      intro i ε r hkr _
      refine exists_congr fun u ↦ and_congr_right fun hu_mag ↦ and_congr_right fun hbu ↦ ?_
      have hu_pos := pos_of_mem_knockoffPositiveMags hu_mag
      let iIdx : Fin m := ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩
      let τ_ι : Equiv.Perm ι := Equiv.swap (g iIdx) (g kIdx)
      have hu_i : u ≤ |w (g iIdx)| := (hbu iIdx).mpr (lt_of_lt_of_le i.2 hkr)
      have hu_k : u ≤ |w (g kIdx)| := (hbu kIdx).mpr (lt_of_lt_of_le (Nat.lt_succ_self k) hkr)
      have hσ_i : σ i iIdx = kIdx := Equiv.swap_apply_left iIdx kIdx
      have hσ_k : σ i kIdx = iIdx := Equiv.swap_apply_right iIdx kIdx
      have h_pair_iff : ∀ j : ι,
          (u ≤ wOf (swapE i ε) (τ_ι j) ↔ u ≤ wOf ε j) ∧
          (wOf (swapE i ε) (τ_ι j) ≤ -u ↔ wOf ε j ≤ -u) := by
        intro j
        by_cases hj1 : j = g iIdx
        · subst hj1
          have hτj : τ_ι (g iIdx) = g kIdx := Equiv.swap_apply_left (g iIdx) (g kIdx)
          rw [hτj]
          cases hε : ε iIdx
          · have hε' : swapE i ε kIdx = false := by rw [hswapE_apply, hσ_k, hε]
            rw [hwOf_false (swapE i ε) kIdx hε', hwOf_false ε iIdx hε]
            exact ⟨⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩,
              ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
          · have hε' : swapE i ε kIdx = true := by rw [hswapE_apply, hσ_k, hε]
            rw [hwOf_true (swapE i ε) kIdx hε', hwOf_true ε iIdx hε]
            exact ⟨⟨fun _ ↦ hu_i, fun _ ↦ hu_k⟩,
              ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
        · by_cases hj2 : j = g kIdx
          · subst hj2
            have hτj : τ_ι (g kIdx) = g iIdx := Equiv.swap_apply_right (g iIdx) (g kIdx)
            rw [hτj]
            cases hε : ε kIdx
            · have hε' : swapE i ε iIdx = false := by rw [hswapE_apply, hσ_i, hε]
              rw [hwOf_false (swapE i ε) iIdx hε', hwOf_false ε kIdx hε]
              exact ⟨⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩,
                ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
            · have hε' : swapE i ε iIdx = true := by rw [hswapE_apply, hσ_i, hε]
              rw [hwOf_true (swapE i ε) iIdx hε', hwOf_true ε kIdx hε]
              exact ⟨⟨fun _ ↦ hu_k, fun _ ↦ hu_i⟩,
                ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩⟩
          · have hτj : τ_ι j = j := Equiv.swap_apply_of_ne_of_ne hj1 hj2
            have heq : wOf (swapE i ε) (τ_ι j) = wOf ε j := by
              rw [hτj]
              by_cases hjI : j ∈ I₀
              · obtain ⟨idx, rfl⟩ := hg_surj j hjI
                have hne1 : idx ≠ iIdx := fun h ↦ hj1 (congrArg g h)
                have hne2 : idx ≠ kIdx := fun h ↦ hj2 (congrArg g h)
                have hε_eq : swapE i ε idx = ε idx := by
                  rw [hswapE_apply]; exact congrArg ε (Equiv.swap_apply_of_ne_of_ne hne1 hne2)
                cases hε : ε idx
                · rw [hwOf_false (swapE i ε) idx (hε_eq.trans hε), hwOf_false ε idx hε]
                · rw [hwOf_true (swapE i ε) idx (hε_eq.trans hε), hwOf_true ε idx hε]
              · rw [hwOf_out (swapE i ε) hjI, hwOf_out ε hjI]
            rw [heq]; exact ⟨Iff.rfl, Iff.rfl⟩
      have hpos_cnt : #(Finset.univ.filter fun j ↦ u ≤ wOf (swapE i ε) j) =
          #(Finset.univ.filter fun j ↦ u ≤ wOf ε j) := by
        refine (Finset.card_bij (fun j _ ↦ τ_ι j)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (h_pair_iff j).1.mpr (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ τ_ι.injective h)
          (fun j hj ↦ ⟨τ_ι.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (h_pair_iff (τ_ι.symm j)).1.mp (by simpa using (Finset.mem_filter.mp hj).2)⟩,
            τ_ι.apply_symm_apply j⟩)).symm
      have hneg_cnt : #(Finset.univ.filter fun j ↦ wOf (swapE i ε) j ≤ -u) =
          #(Finset.univ.filter fun j ↦ wOf ε j ≤ -u) := by
        refine (Finset.card_bij (fun j _ ↦ τ_ι j)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (h_pair_iff j).2.mpr (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ τ_ι.injective h)
          (fun j hj ↦ ⟨τ_ι.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (h_pair_iff (τ_ι.symm j)).2.mp (by simpa using (Finset.mem_filter.mp hj).2)⟩,
            τ_ι.apply_symm_apply j⟩)).symm
      rw [knockoffRatio_def, knockoffRatio_def, hpos_cnt, hneg_cnt]
    have hτ_le_iff : ∀ i ε, τ (swapE i ε) ≤ k ↔ τ ε ≤ k := by
      intro i ε
      have aux : ∀ η₁ η₂, (∀ r, k + 1 ≤ r → r ≤ m → (E r η₂ ↔ E r η₁)) →
          τ η₁ ≤ k → τ η₂ ≤ k := by
        intro η₁ η₂ heff hle
        refine Finset.max'_le _ _ _ fun r hr ↦ ?_
        have hr_mem : r ∈ Finset.range (m + 1) := (Finset.mem_filter.mp hr).1
        rcases (Finset.mem_filter.mp hr).2 with rfl | hEr
        · exact Nat.zero_le k
        · by_contra hrk
          have hkr : k + 1 ≤ r := Nat.succ_le_of_lt (lt_of_not_ge hrk)
          have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_mem)
          have hmem : r ∈ (Finset.range (m + 1)).filter fun s ↦ s = 0 ∨ E s η₁ :=
            Finset.mem_filter.mpr ⟨hr_mem, Or.inr ((heff r hkr hrm).mp hEr)⟩
          exact absurd ((Finset.le_max' _ r hmem).trans hle) (not_le_of_gt (lt_of_not_ge hrk))
      exact ⟨aux (swapE i ε) ε (fun r h1 h2 ↦ (hE_ge i ε r h1 h2).symm),
        aux ε (swapE i ε) (hE_ge i ε)⟩
    have hτ_eq_of_gt : ∀ i ε, k + 1 ≤ τ ε → τ (swapE i ε) = τ ε := by
      intro i ε hk_le
      have aux_le : ∀ η₁ η₂, (∀ r, k + 1 ≤ r → r ≤ m → (E r η₁ ↔ E r η₂)) →
          k + 1 ≤ τ η₁ → τ η₁ ≤ τ η₂ := by
        intro η₁ η₂ heff hle
        have hτ_mem := Finset.max'_mem ((Finset.range (m + 1)).filter fun r ↦ r = 0 ∨ E r η₁)
          ⟨0, by simp⟩
        rw [Finset.mem_filter, Finset.mem_range] at hτ_mem
        rcases hτ_mem.2 with h0 | hEτ
        · exact absurd (h0 ▸ hle) (Nat.not_succ_le_zero k)
        · have hmem₂ : τ η₁ ∈ (Finset.range (m + 1)).filter fun r ↦ r = 0 ∨ E r η₂ :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hτ_mem.1,
              Or.inr ((heff (τ η₁) hle (Nat.lt_succ_iff.mp hτ_mem.1)).mp hEτ)⟩
          exact Finset.le_max' _ _ hmem₂
      have hge' : k + 1 ≤ τ (swapE i ε) :=
        Nat.succ_le_of_lt (lt_of_not_ge fun h ↦ absurd ((hτ_le_iff i ε).mp h) (not_le_of_gt hk_le))
      exact le_antisymm (aux_le (swapE i ε) ε (fun r h1 h2 ↦ hE_ge i ε r h1 h2) hge')
        (aux_le ε (swapE i ε) (fun r h1 h2 ↦ (hE_ge i ε r h1 h2).symm) hk_le)
    have hAk_eq : ∀ i : Fin (k + 1), ∀ ε,
        A k (swapE i ε) + (if ε ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩ = true then 1 else 0) =
          A (k + 1) ε := by
      intro i ε
      let iIdx : Fin m := ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩
      have hσ_eq : σ i = Equiv.swap iIdx kIdx := rfl
      have hA_swap : A k (swapE i ε) =
          #((Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1 ∧ ε j = true).erase iIdx) := by
        dsimp only [A]
        refine Finset.card_bij (fun j _ ↦ σ i j) (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ (σ i).injective h) (fun j hj ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hswapE_apply,
            Finset.mem_erase] at hj ⊢
          have hne_k : j ≠ kIdx := fun h ↦ by subst h; exact Nat.lt_irrefl k hj.1
          refine ⟨fun h ↦ hne_k ((σ i).injective (h.trans (Equiv.swap_apply_right iIdx kIdx).symm)),
            ?_, hj.2⟩
          by_cases h1 : j = iIdx
          · subst h1; simp [hσ_eq, kIdx]
          · rw [hσ_eq, Equiv.swap_apply_of_ne_of_ne h1 hne_k]
            exact Nat.lt_succ_of_lt hj.1
        · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            hswapE_apply] at hj ⊢
          refine ⟨σ i j, ⟨?_, ?_⟩, ?_⟩
          · by_cases h2 : j = kIdx
            · subst h2
              have hne_nat : k ≠ i.1 := fun h ↦ hj.1 (Fin.ext h)
              have hi_lt : i.1 < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hne_nat.symm
              simp [hσ_eq, iIdx, hi_lt]
            · rw [hσ_eq, Equiv.swap_apply_of_ne_of_ne hj.1 h2]
              exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hj.2.1) (fun h ↦ h2 (Fin.ext h))
          · dsimp only [σ]; rw [Equiv.swap_apply_self]; exact hj.2.2
          · simp [σ]
      rw [hA_swap]
      have hidx_eq : (⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩ : Fin m) = iIdx := rfl
      rw [hidx_eq]
      by_cases hε : ε iIdx = true
      · have hmem : iIdx ∈ Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1 ∧ ε j = true :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2, hε⟩
        simp only [hε, ↓reduceIte]
        exact Finset.card_erase_add_one hmem
      · have hnmem : iIdx ∉ Finset.univ.filter fun j : Fin m ↦ j.1 < k + 1 ∧ ε j = true := by
          simp [hε]
        split_ifs
        rw [Finset.erase_eq_of_notMem hnmem, add_zero]
    have hBk_eq : ∀ i : Fin (k + 1), ∀ ε,
        B k (swapE i ε) + (if ε ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩ = false then 1 else 0) =
          B (k + 1) ε := by
      intro i ε
      have h1 := hAB (le_of_lt hkm) (swapE i ε)
      have h2 := hAB (by omega : k + 1 ≤ m) ε
      have h3 := hAk_eq i ε
      cases hε : ε ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩ <;> simp [hε] at h3 ⊢ <;> omega
    have h_inner : ∀ ε, ∑ i : Fin (k + 1), Y k (swapE i ε) ≤
        ∑ i : Fin (k + 1), Y (k + 1) (swapE i ε) := by
      intro ε
      by_cases hτ : k + 1 ≤ τ ε
      · refine Finset.sum_le_sum fun i _ ↦ ?_
        have hτ1 : τ (swapE i ε) = τ ε := hτ_eq_of_gt i ε hτ
        have hk1_le : k + 1 ≤ τ ε := hτ
        have hk_le : k ≤ τ ε := Nat.le_of_succ_le hτ
        simp only [Y, hτ1, hk_le, hk1_le, ↓reduceIte, le_rfl]
      · have hτ_le : τ ε ≤ k := Nat.lt_succ_iff.mp (lt_of_not_ge hτ)
        have h_rhs : ∑ i : Fin (k + 1), Y (k + 1) (swapE i ε) =
            ((k : ℝ) + 1) * ((A (k + 1) ε : ℝ) / (1 + (B (k + 1) ε : ℝ))) := by
          have hterm : ∀ i : Fin (k + 1),
              Y (k + 1) (swapE i ε) = (A (k + 1) ε : ℝ) / (1 + (B (k + 1) ε : ℝ)) := by
            intro i
            have hle : τ (swapE i ε) ≤ k := (hτ_le_iff i ε).mpr hτ_le
            have hnot : ¬ (k + 1 ≤ τ (swapE i ε)) := by omega
            simp [Y, hnot, hA_k1 i ε, hB_k1 i ε]
          rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        have h_lhs : ∑ i : Fin (k + 1), Y k (swapE i ε) =
            (A (k + 1) ε : ℝ) * (((A (k + 1) ε : ℝ) - 1) / (1 + (B (k + 1) ε : ℝ))) +
            (B (k + 1) ε : ℝ) * ((A (k + 1) ε : ℝ) / (B (k + 1) ε : ℝ)) := by
          let S_true := Finset.univ.filter fun i : Fin (k + 1) ↦
            ε ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩ = true
          let S_false := Finset.univ.filter fun i : Fin (k + 1) ↦
            ε ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩ = false
          have hS_true : #S_true = A (k + 1) ε := by
            dsimp only [A]
            refine Finset.card_bij (fun i _ ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩)
              (fun i hi ↦ by
                simp only [S_true, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact ⟨i.2, hi⟩)
              (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun j hj ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact ⟨⟨j.1, hj.1⟩, by simpa [S_true] using hj.2, rfl⟩)
          have hS_false : #S_false = B (k + 1) ε := by
            dsimp only [B]
            refine Finset.card_bij (fun i _ ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩)
              (fun i hi ↦ by
                simp only [S_false, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact ⟨i.2, hi⟩)
              (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun j hj ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact ⟨⟨j.1, hj.1⟩, by simpa [S_false] using hj.2, rfl⟩)
          have hsplit : (∑ i : Fin (k + 1), Y k (swapE i ε)) =
              (∑ i ∈ S_true, Y k (swapE i ε)) + ∑ i ∈ S_false, Y k (swapE i ε) := by
            rw [← Finset.sum_union]
            · congr 1; ext i; simp only [Finset.mem_union, S_true, S_false, Finset.mem_filter,
                Finset.mem_univ, true_and]; cases ε ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩ <;> simp
            · rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
          have hYk_eq : ∀ i : Fin (k + 1),
              Y k (swapE i ε) = (A k (swapE i ε) : ℝ) / (1 + (B k (swapE i ε) : ℝ)) := fun i ↦ by
            have hle : τ (swapE i ε) ≤ k := (hτ_le_iff i ε).mpr hτ_le
            dsimp only [Y]
            split_ifs with hk_le
            · have heq : τ (swapE i ε) = k := le_antisymm hle hk_le
              rw [heq]
            · rfl
          rw [hsplit]
          have hterm_t : ∀ i ∈ S_true,
              Y k (swapE i ε) = ((A (k + 1) ε : ℝ) - 1) / (1 + (B (k + 1) ε : ℝ)) := by
            intro i hi
            have hεi : ε ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩ = true := (Finset.mem_filter.mp hi).2
            have hA1 := hAk_eq i ε
            have hB1 := hBk_eq i ε
            simp only [hεi, ↓reduceIte, Bool.true_eq_false] at hA1 hB1
            have hA_cast : (A k (swapE i ε) : ℝ) = (A (k + 1) ε : ℝ) - 1 := by
              have : (A k (swapE i ε) : ℝ) + 1 = A (k + 1) ε := by exact_mod_cast hA1
              linarith
            have hB_cast : (B k (swapE i ε) : ℝ) = B (k + 1) ε := by exact_mod_cast hB1
            rw [hYk_eq i, hA_cast, hB_cast]
          have hterm_f : ∀ i ∈ S_false,
              Y k (swapE i ε) = (A (k + 1) ε : ℝ) / (B (k + 1) ε : ℝ) := by
            intro i hi
            have hεi : ε ⟨i.1, Nat.lt_of_lt_of_le i.2 hkm⟩ = false := (Finset.mem_filter.mp hi).2
            have hA1 := hAk_eq i ε
            have hB1 := hBk_eq i ε
            simp only [hεi, Bool.false_eq_true, ↓reduceIte] at hA1 hB1
            have hA_cast : (A k (swapE i ε) : ℝ) = A (k + 1) ε := by exact_mod_cast hA1
            have hB_cast : 1 + (B k (swapE i ε) : ℝ) = B (k + 1) ε := by
              have : (B k (swapE i ε) : ℝ) + 1 = B (k + 1) ε := by exact_mod_cast hB1
              linarith
            rw [hYk_eq i, hA_cast, hB_cast]
          rw [Finset.sum_congr rfl hterm_t, Finset.sum_congr rfl hterm_f,
            Finset.sum_const, Finset.sum_const, hS_true, hS_false, nsmul_eq_mul, nsmul_eq_mul]
        rw [h_lhs, h_rhs]
        exact real_ratio_supermartingale_step (A (k + 1) ε) (B (k + 1) ε) k
          (hAB (by omega : k + 1 ≤ m) ε)
    have hsum_comm : ((k : ℝ) + 1) * ∑ ε : Fin m → Bool, Y k ε ≤
        ((k : ℝ) + 1) * ∑ ε : Fin m → Bool, Y (k + 1) ε := by
      have hL : ((k : ℝ) + 1) * ∑ ε : Fin m → Bool, Y k ε =
          ∑ ε : Fin m → Bool, ∑ i : Fin (k + 1), Y k (swapE i ε) := by
        rw [Finset.sum_comm]
        have hswap : ∀ i : Fin (k + 1),
            (∑ ε : Fin m → Bool, Y k (swapE i ε)) = ∑ ε : Fin m → Bool, Y k ε :=
          fun i ↦ Fintype.sum_equiv (swapE i) _ (fun ε ↦ Y k ε) (fun _ ↦ rfl)
        rw [Finset.sum_congr rfl fun i _ ↦ hswap i, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hR : ((k : ℝ) + 1) * ∑ ε : Fin m → Bool, Y (k + 1) ε =
          ∑ ε : Fin m → Bool, ∑ i : Fin (k + 1), Y (k + 1) (swapE i ε) := by
        rw [Finset.sum_comm]
        have hswap : ∀ i : Fin (k + 1),
            (∑ ε : Fin m → Bool, Y (k + 1) (swapE i ε)) = ∑ ε : Fin m → Bool, Y (k + 1) ε :=
          fun i ↦ Fintype.sum_equiv (swapE i) _ (fun ε ↦ Y (k + 1) ε) (fun _ ↦ rfl)
        rw [Finset.sum_congr rfl fun i _ ↦ hswap i, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [hL, hR]
      exact Finset.sum_le_sum fun ε _ ↦ h_inner ε
    exact le_of_mul_le_mul_left hsum_comm (by positivity)
  have hY_le_all : ∀ k, k ≤ m → ∑ ε : Fin m → Bool, Y (m - k) ε ≤ (2 : ℝ) ^ m := by
    intro k hk
    induction k with
    | zero => simpa using hY_m
    | succ k ih =>
      have hk' : m - (k + 1) < m := by omega
      have hle' : m - (k + 1) + 1 = m - k := by omega
      exact ((hY_step (m - (k + 1)) hk').trans_eq (by rw [hle'])).trans (ih (Nat.le_of_succ_le hk))
  have hY_0_le := hY_le_all m le_rfl
  rw [Nat.sub_self, Finset.sum_congr rfl fun ε _ ↦ hY_0 ε] at hY_0_le
  exact hY_0_le

/-- **Knockoff+ sign-flip supermartingale sum inequality**: for any null subset `I₀ : Finset ι`,
threshold level `q : ℝ`, and statistic vector `w : ι → ℝ`, the sum of `nullRatioAtThreshold`
over all `2 ^ #I₀` sign flips `s ∈ I₀.powerset` is at most `(2 : ℝ) ^ #I₀`. -/
theorem sum_nullRatioAtThreshold_flipSignSubset_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I₀ : Finset ι) (q : ℝ) (w : ι → ℝ) :
    ∑ s ∈ I₀.powerset, nullRatioAtThreshold I₀ q (flipSignSubset s w) ≤ (2 : ℝ) ^ #I₀ := by
  classical
  induction hcard : #(I₀.filter fun j ↦ w j = 0) using Nat.strong_induction_on generalizing I₀ with
  | ind n ih =>
    by_cases h0 : (I₀.filter fun j ↦ w j = 0).Nonempty
    · obtain ⟨j₀, hj₀⟩ := h0
      rw [Finset.mem_filter] at hj₀
      rcases hj₀ with ⟨hj₀I, hj₀w⟩
      let I₀' := I₀.erase j₀
      have hnmem : j₀ ∉ I₀' := Finset.notMem_erase j₀ I₀
      have hI₀_eq : insert j₀ I₀' = I₀ := Finset.insert_erase hj₀I
      have hflip_ins : ∀ s, flipSignSubset (insert j₀ s) w = flipSignSubset s w := fun s ↦ by
        ext j; by_cases hj : j = j₀ <;> simp [hj, hj₀w]
      have hdisj : Disjoint I₀'.powerset (I₀'.powerset.image (insert j₀)) :=
        Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ by
          rw [Finset.mem_powerset] at hs₁
          rcases Finset.mem_image.mp hs₂ with ⟨t, _, rfl⟩
          exact hnmem (hs₁ (Finset.mem_insert_self j₀ t))
      have h_pow : ∑ s ∈ I₀.powerset, nullRatioAtThreshold I₀ q (flipSignSubset s w) =
          2 * ∑ s ∈ I₀'.powerset, nullRatioAtThreshold I₀' q (flipSignSubset s w) := by
        rw [← hI₀_eq, Finset.powerset_insert I₀' j₀, Finset.sum_union hdisj,
          Finset.sum_image (fun s₁ hs₁ s₂ hs₂ heq ↦ by
            rw [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
            have h := congrArg (fun t : Finset ι ↦ t.erase j₀) heq
            rwa [Finset.erase_insert (fun h1 ↦ hnmem (hs₁ h1)),
              Finset.erase_insert (fun h2 ↦ hnmem (hs₂ h2))] at h)]
        have h1 : ∑ s ∈ I₀'.powerset, nullRatioAtThreshold (insert j₀ I₀') q (flipSignSubset s w) =
            ∑ s ∈ I₀'.powerset, nullRatioAtThreshold I₀' q (flipSignSubset s w) :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [hI₀_eq, nullRatioAtThreshold_erase_of_eq_zero I₀ q (flipSignSubset s w)
              (by rw [flipSignSubset_apply, hj₀w, neg_zero, ite_self])]
        have h2 : ∑ s ∈ I₀'.powerset,
              nullRatioAtThreshold (insert j₀ I₀') q (flipSignSubset (insert j₀ s) w) =
            ∑ s ∈ I₀'.powerset, nullRatioAtThreshold I₀' q (flipSignSubset s w) :=
          Finset.sum_congr rfl fun s _ ↦ by
            rw [hflip_ins s, hI₀_eq, nullRatioAtThreshold_erase_of_eq_zero I₀ q
              (flipSignSubset s w) (by rw [flipSignSubset_apply, hj₀w, neg_zero, ite_self])]
        rw [h1, h2, two_mul]
      have hcard_lt : #(I₀'.filter fun j ↦ w j = 0) < n := by
        rw [← hcard]
        have hsub : I₀'.filter (fun j ↦ w j = 0) ⊂ I₀.filter (fun j ↦ w j = 0) :=
          ⟨Finset.filter_subset_filter _ (Finset.erase_subset j₀ I₀), fun h ↦
            (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hj₀I, hj₀w⟩))).1 |>
              Finset.notMem_erase j₀ I₀⟩
        exact Finset.card_lt_card hsub
      have hIH := ih #(I₀'.filter fun j ↦ w j = 0) hcard_lt I₀' rfl
      rw [h_pow, ← Finset.insert_erase hj₀I, Finset.card_insert_of_notMem hnmem, pow_succ']
      exact mul_le_mul_of_nonneg_left hIH (by norm_num)
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h0
      exact sum_nullRatioAtThreshold_nz_le I₀ q w h0

/-- **Expectation bound for the stopped Knockoff+ supermartingale ratio**: if `W : Ω → ι → ℝ` is
measurable and satisfies `IsNullSignFlipInvariant I₀ W μ` on a probability space, then
`∫ ω, nullRatioAtThreshold I₀ q (W ω) ∂μ ≤ 1`. -/
theorem integral_nullRatioAtThreshold_le_one
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (I₀ : Finset ι) (q : ℝ) (W : Ω → ι → ℝ) (hW : Measurable W)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_inv : IsNullSignFlipInvariant I₀ W μ) :
    ∫ ω, nullRatioAtThreshold I₀ q (W ω) ∂μ ≤ 1 := by
  classical
  have h_meas : Measurable (nullRatioAtThreshold I₀ q) := measurable_nullRatioAtThreshold I₀ q
  have h_each : ∀ s ∈ I₀.powerset,
      ∫ ω, nullRatioAtThreshold I₀ q (flipSignSubset s (W ω)) ∂μ =
        ∫ ω, nullRatioAtThreshold I₀ q (W ω) ∂μ := fun s hs ↦ by
    rw [Finset.mem_powerset] at hs
    have hm_comp : Measurable (fun ω ↦ flipSignSubset s (W ω)) :=
      (measurable_flipSignSubset s).comp hW
    rw [← integral_map hm_comp.aemeasurable h_meas.aestronglyMeasurable]
    have hmap : Measure.map (fun ω ↦ flipSignSubset s (W ω)) μ = Measure.map W μ := by
      simpa [flipSignSubset_congr_decidableEq (Classical.decEq ι)
        (inferInstance : DecidableEq ι)] using h_inv.map_flipSignSubset hs
    rw [hmap, integral_map hW.aemeasurable h_meas.aestronglyMeasurable]
  have h_int : ∀ s ∈ I₀.powerset,
      Integrable (fun ω ↦ nullRatioAtThreshold I₀ q (flipSignSubset s (W ω))) μ := fun s _ ↦
    Integrable.of_bound (h_meas.comp ((measurable_flipSignSubset s).comp hW)).aestronglyMeasurable
      (#I₀ : ℝ) (ae_of_all μ fun ω ↦ by
        rw [Real.norm_of_nonneg (nullRatioAtThreshold_nonneg _ _ _)]
        exact nullRatioAtThreshold_le_card I₀ q (flipSignSubset s (W ω)))
  have h_sum_eq : (2 : ℝ) ^ #I₀ * ∫ ω, nullRatioAtThreshold I₀ q (W ω) ∂μ =
      ∫ ω, ∑ s ∈ I₀.powerset, nullRatioAtThreshold I₀ q (flipSignSubset s (W ω)) ∂μ := by
    rw [integral_finsetSum I₀.powerset h_int, Finset.sum_congr rfl h_each,
      Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h_le : (2 : ℝ) ^ #I₀ * ∫ ω, nullRatioAtThreshold I₀ q (W ω) ∂μ ≤ (2 : ℝ) ^ #I₀ * 1 := by
    rw [h_sum_eq, mul_one]
    exact (integral_mono (integrable_finsetSum I₀.powerset h_int)
      (integrable_const _) fun ω ↦ sum_nullRatioAtThreshold_flipSignSubset_le I₀ q (W ω)).trans_eq
      (by simp)
  exact le_of_mul_le_mul_left h_le (by positivity)

/-- **Knockoff+ finite-sample FDR control under null sign-flip invariance**: if `W : Ω → ι → ℝ` is
measurable and invariant in distribution under sign flips on `trueNulls H μ`, then for any `0 ≤ q`,
the false discovery rate of `knockoffSelection q (W ω)` is at most `q`. -/
theorem fdr_knockoffSelection_le_of_isNullSignFlipInvariant
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (H : ι → Set (Measure Ω)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {q : ℝ} (hq : 0 ≤ q) (W : Ω → ι → ℝ) (hW : Measurable W)
    (h_inv : IsNullSignFlipInvariant (trueNulls H μ) W μ) :
    fdr H μ (fun ω ↦ knockoffSelection q (W ω)) ≤ q := by
  rw [fdr_def]
  have h_fdp_int : Integrable (fun ω ↦ fdp H μ (knockoffSelection q (W ω))) μ :=
    integrable_fdp_comp H μ (measurable_knockoffSelection q hW)
  have h_rat_int : Integrable (fun ω ↦ q * nullRatioAtThreshold (trueNulls H μ) q (W ω)) μ :=
    (Integrable.of_bound
      ((measurable_nullRatioAtThreshold (trueNulls H μ) q).comp hW).aestronglyMeasurable
      (#(trueNulls H μ) : ℝ) (ae_of_all μ fun ω ↦ by
        rw [Function.comp_apply, Real.norm_of_nonneg (nullRatioAtThreshold_nonneg _ _ _)]
        exact nullRatioAtThreshold_le_card (trueNulls H μ) q (W ω))).const_mul q
  refine (integral_mono h_fdp_int h_rat_int
    fun ω ↦ fdp_knockoffSelection_le H μ q (W ω)).trans ?_
  rw [integral_const_mul]
  exact mul_le_of_le_one_right hq
    (integral_nullRatioAtThreshold_le_one (trueNulls H μ) q W hW μ h_inv)

/-- **Model-X Knockoffs finite-sample FDR control** (Candès--Fan--Janson--Lv 2018,
Theorem 3.4): if `XTilde` is a Model-X knockoff for `X` with respect to `Y`, every true null
feature `j ∈ trueNulls H μ` satisfies `X j ⟂ᵢ[X_{-j}] Y`, and `w` is a measurable antisymmetric
knockoff statistic, then for every `0 ≤ q`, the Knockoff+ selection procedure controls `fdr` at
level `q`. -/
theorem fdr_knockoffSelection_le_of_isModelXKnockoff
    {Ω ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (H : ι → Set (Measure Ω))
    {X XTilde : Ω → ι → α} {Y : Ω → β}
    (hX : Measurable X) (hXTilde : Measurable XTilde) (hY : Measurable Y)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (h_mk : IsModelXKnockoff X XTilde Y hX μ)
    (h_null : ∀ j ∈ trueNulls H μ,
      (fun ω ↦ X ω j) ⟂ᵢ[(fun ω (k : {k : ι // k ≠ j}) ↦ X ω k.1),
        Measurable.of_eval fun k ↦ (measurable_pi_apply k.1).comp hX; μ] Y)
    {w : (ι → α) × (ι → α) → β → ι → ℝ} (hw_stat : IsKnockoffStat w)
    (hw_meas : Measurable fun p : ((ι → α) × (ι → α)) × β ↦ w p.1 p.2)
    {q : ℝ} (hq : 0 ≤ q) :
    fdr H μ (fun ω ↦ knockoffSelection q (w (X ω, XTilde ω) (Y ω))) ≤ q :=
  fdr_knockoffSelection_le_of_isNullSignFlipInvariant H μ hq
    (fun ω ↦ w (X ω, XTilde ω) (Y ω))
    (hw_meas.comp ((hX.prodMk hXTilde).prodMk hY))
    (isNullSignFlipInvariant_of_isModelXKnockoff hX hXTilde hY μ h_mk (trueNulls H μ)
      h_null hw_stat hw_meas)

end KnockoffFDRControl

/-! ### Non-vacuity and sharpness witnesses -/

section KnockoffWitnesses

private noncomputable def coinPairMeasure : Measure (Bool × Bool) :=
  (1 / 4 : ℝ≥0∞) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
    Measure.dirac (false, true) + Measure.dirac (false, false))

private theorem coinPairMeasure_apply (A : Set (Bool × Bool)) :
    coinPairMeasure A = (1 / 4 : ℝ≥0∞) * ∑ x : Bool × Bool, A.indicator 1 x := by
  simp only [coinPairMeasure, smul_apply, add_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul, Fintype.sum_prod_type,
    Fintype.sum_bool, add_assoc]

private instance instIsProbabilityMeasureCoinPairMeasure :
    IsProbabilityMeasure coinPairMeasure where
  measure_univ := by
    rw [coinPairMeasure_apply]
    simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, mul_one]
    norm_num [ENNReal.inv_mul_cancel]

private theorem coinPairMeasure_map_equiv (e : Bool × Bool ≃ Bool × Bool) :
    Measure.map e coinPairMeasure = coinPairMeasure := by
  ext A hA
  rw [Measure.map_apply Measurable.of_discrete hA, coinPairMeasure_apply, coinPairMeasure_apply]
  congr 1
  exact Fintype.sum_equiv e _ (A.indicator 1) (fun _ ↦ rfl)

private def witnessX (p : Bool × Bool) (j : Fin 2) : ℝ :=
  if j = 0 then (if p.1 then 2 else -2) else (if p.2 then 1 else -1)

private def witnessXTilde (p : Bool × Bool) (j : Fin 2) : ℝ :=
  if j = 0 then (if p.1 then -2 else 2) else (if p.2 then -1 else 1)

private theorem witness_isModelXKnockoff :
    IsModelXKnockoff witnessX witnessXTilde (fun p ↦ witnessX p 0)
      Measurable.of_discrete coinPairMeasure := by
  rw [isModelXKnockoff_def]
  refine ⟨fun s ↦ ?_, ?_⟩
  · simp only [swapCoordPair_congr_decidableEq (Classical.decEq (Fin 2))
      (inferInstance : DecidableEq (Fin 2))]
    let notB : Bool ≃ Bool := ⟨(! ·), (! ·), Bool.not_not, Bool.not_not⟩
    let e0 : Bool × Bool ≃ Bool × Bool := Equiv.prodCongr notB (Equiv.refl Bool)
    let e1 : Bool × Bool ≃ Bool × Bool := Equiv.prodCongr (Equiv.refl Bool) notB
    let e01 : Bool × Bool ≃ Bool × Bool := Equiv.prodCongr notB notB
    have hmap_comp : ∀ e : Bool × Bool ≃ Bool × Bool,
        (fun p ↦ swapCoordPair s (witnessX p) (witnessXTilde p)) =
          (fun p ↦ (witnessX p, witnessXTilde p)) ∘ e →
        Measure.map (fun p ↦ swapCoordPair s (witnessX p) (witnessXTilde p)) coinPairMeasure =
          Measure.map (fun p ↦ (witnessX p, witnessXTilde p)) coinPairMeasure := fun e hc ↦ by
      rw [hc, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        coinPairMeasure_map_equiv e]
    by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
    · exact hmap_comp e01 (by
        ext ⟨b₀, b₁⟩ j
        all_goals (fin_cases j <;> cases b₀ <;> cases b₁ <;>
          simp [e01, notB, witnessX, witnessXTilde, h0, h1]))
    · exact hmap_comp e0 (by
        ext ⟨b₀, b₁⟩ j
        all_goals (fin_cases j <;> cases b₀ <;> cases b₁ <;>
          simp [e0, notB, witnessX, witnessXTilde, h0, h1]))
    · exact hmap_comp e1 (by
        ext ⟨b₀, b₁⟩ j
        all_goals (fin_cases j <;> cases b₀ <;> cases b₁ <;>
          simp [e1, notB, witnessX, witnessXTilde, h0, h1]))
    · exact congrArg (fun f ↦ Measure.map f coinPairMeasure) (by
        ext ⟨b₀, b₁⟩ j
        all_goals (fin_cases j <;> cases b₀ <;> cases b₁ <;> simp [witnessX, h0, h1]))
  · exact condIndepFun_of_measurable_right Measurable.of_discrete
      ((measurable_pi_apply (0 : Fin 2)).comp (comap_measurable witnessX))

/-- **Non-vacuity witness for Model-X Knockoffs**: on `Bool × Bool` with uniform coin-pair
measure, `X(b₀, b₁) = (2(-1)^{1-b₀}, (-1)^{1-b₁})`, `XTilde = -X`, and `Y = X₀` form a Model-X
knockoff pair with `j = 1` conditionally independent of `Y` given `X_{-1}`, achieving
`fdr ≤ 1 / 2`. -/
theorem knockoffModelXWitness_fdr_control :
    let μ : Measure (Bool × Bool) :=
      (1 / 4 : ℝ≥0∞) • (Measure.dirac (true, true) + Measure.dirac (true, false) +
        Measure.dirac (false, true) + Measure.dirac (false, false))
    let X : Bool × Bool → Fin 2 → ℝ := fun p j ↦
      if j = 0 then (if p.1 then 2 else -2) else (if p.2 then 1 else -1)
    let XTilde : Bool × Bool → Fin 2 → ℝ := fun p j ↦
      if j = 0 then (if p.1 then -2 else 2) else (if p.2 then -1 else 1)
    let H : Fin 2 → Set (Measure (Bool × Bool)) := Fin.cases ∅ (fun _ ↦ Set.univ)
    let w : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun p y j ↦ (p.1 j - p.2 j) * y
    fdr H μ (fun ω ↦ knockoffSelection (1 / 2) (w (X ω, XTilde ω) (X ω 0))) ≤ 1 / 2 := by
  intro μ X XTilde H w
  change fdr H coinPairMeasure (fun ω ↦
    knockoffSelection (1 / 2) (w (witnessX ω, witnessXTilde ω) (witnessX ω 0))) ≤ 1 / 2
  have hw_stat : IsKnockoffStat w := by
    rw [isKnockoffStat_def]
    intro s x xTilde y j
    let _ := Classical.decEq (Fin 2)
    by_cases hj : j ∈ s <;> simp [w, hj]; ring
  have hw_meas : Measurable fun p : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ ↦ w p.1 p.2 :=
    Measurable.of_eval fun j ↦
      (((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst)).sub
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))).mul measurable_snd
  have h_null : ∀ j ∈ trueNulls H coinPairMeasure,
      (fun ω ↦ witnessX ω j) ⟂ᵢ[(fun ω (k : {k : Fin 2 // k ≠ j}) ↦ witnessX ω k.1),
        Measurable.of_eval (fun k ↦ (measurable_pi_apply k.1).comp
          (Measurable.of_discrete : Measurable witnessX));
        coinPairMeasure] (fun p ↦ witnessX p 0) := by
    intro j hj
    rw [mem_trueNulls_iff] at hj
    fin_cases j
    · simp [H] at hj
    · let Xneg : Bool × Bool → {k : Fin 2 // k ≠ 1} → ℝ := fun ω k ↦ witnessX ω k.1
      have hY_meas : @Measurable (Bool × Bool) ℝ
          (MeasurableSpace.comap Xneg inferInstance) inferInstance (fun p ↦ witnessX p 0) := by
        have hm := (measurable_pi_apply (⟨(0 : Fin 2), by decide⟩ : {k : Fin 2 // k ≠ 1})).comp
          (comap_measurable Xneg)
        exact hm
      exact condIndepFun_of_measurable_right Measurable.of_discrete hY_meas
  exact fdr_knockoffSelection_le_of_isModelXKnockoff H
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    coinPairMeasure witness_isModelXKnockoff h_null hw_stat hw_meas (by norm_num)

/-- **Non-empty selection witness for Model-X Knockoffs**: at `(true, true)`, the Knockoff+
selection set at level `q = 1 / 2` contains feature `0` and is therefore nonempty. -/
theorem knockoffModelXWitness_selection_nonempty :
    let X : Bool × Bool → Fin 2 → ℝ := fun p j ↦
      if j = 0 then (if p.1 then 2 else -2) else (if p.2 then 1 else -1)
    let XTilde : Bool × Bool → Fin 2 → ℝ := fun p j ↦
      if j = 0 then (if p.1 then -2 else 2) else (if p.2 then -1 else 1)
    let w : (Fin 2 → ℝ) × (Fin 2 → ℝ) → ℝ → Fin 2 → ℝ := fun p y j ↦ (p.1 j - p.2 j) * y
    (knockoffSelection (1 / 2)
      (w (X (true, true), XTilde (true, true)) (X (true, true) 0))).Nonempty := by
  intro X XTilde w
  change (knockoffSelection (1 / 2)
    (w (witnessX (true, true), witnessXTilde (true, true)) (witnessX (true, true) 0))).Nonempty
  refine ⟨0, (mem_knockoffSelection_iff_exists (1 / 2) _ 0).mpr ⟨1, ?_, ?_, ?_⟩⟩
  · simp [w, witnessX, witnessXTilde]
  · have h1 : (Finset.univ.filter fun j : Fin 2 ↦
        w (witnessX (true, true), witnessXTilde (true, true)) (witnessX (true, true) 0) j ≤
          -|w (witnessX (true, true), witnessXTilde (true, true))
            (witnessX (true, true) 0) 1|) = ∅ := by
      ext j; fin_cases j <;> simp [w, witnessX, witnessXTilde] <;> norm_num
    have h2 : (Finset.univ.filter fun j : Fin 2 ↦
        |w (witnessX (true, true), witnessXTilde (true, true)) (witnessX (true, true) 0) 1| ≤
        w (witnessX (true, true), witnessXTilde (true, true))
          (witnessX (true, true) 0) j) = Finset.univ := by
      ext j; fin_cases j <;> simp [w, witnessX, witnessXTilde] <;> norm_num
    rw [knockoffRatio_def, h1, h2]
    norm_num
  · simp [w, witnessX, witnessXTilde]; norm_num

/-- **Sharpness witness when null sign-flip invariance fails**: on a Dirac space with two true
nulls and deterministic positive statistics `![1, 1]`, Knockoff+ at level `q = 1 / 2` selects both
nulls and incurs `fdr = 1 > 1 / 2`. -/
theorem knockoffSharpness_fdr_gt :
    let H : Fin 2 → Set (Measure Unit) := fun _ ↦ Set.univ
    let μ : Measure Unit := Measure.dirac ()
    let W : Unit → Fin 2 → ℝ := fun _ ↦ ![1, 1]
    (1 / 2 : ℝ) < fdr H μ (fun ω ↦ knockoffSelection (1 / 2) (W ω)) := by
  intro H μ W
  have hsel : knockoffSelection (1 / 2) (W ()) = Finset.univ := by
    ext j
    simp only [Finset.mem_univ, iff_true]
    refine (mem_knockoffSelection_iff_exists (1 / 2) (W ()) j).mpr ⟨0, ?_, ?_, ?_⟩
    · simp [W]
    · have h1 : (Finset.univ.filter fun i : Fin 2 ↦ W () i ≤ -|W () 0|) = ∅ := by
        ext i; fin_cases i <;> simp [W]
      have h2 : (Finset.univ.filter fun i : Fin 2 ↦ |W () 0| ≤ W () i) = Finset.univ := by
        ext i; fin_cases i <;> simp [W]
      rw [knockoffRatio_def, h1, h2]
      norm_num
    · fin_cases j <;> simp [W]
  have hnull : trueNulls H μ = Finset.univ := by
    ext j; simp [mem_trueNulls_iff, H]
  have hfdp : fdp H μ (knockoffSelection (1 / 2) (W ())) = 1 := by
    rw [fdp_def, falseDiscoveries_def, hsel, hnull, Finset.inter_self, Finset.card_univ,
      Fintype.card_fin]
    norm_num
  rw [fdr_def, integral_dirac (fun ω ↦ fdp H μ (knockoffSelection (1 / 2) (W ω))) (), hfdp]
  norm_num

end KnockoffWitnesses

end Statistics
end
