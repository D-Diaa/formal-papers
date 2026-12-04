module

public import Mathlib.Probability.Distributions.SetBernoulli

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment

/-!
# Janson's Lower-Tail Inequalities for Monotone Subset Families

This module develops Janson's lower-tail inequalities for finite monotone subset families on
Mathlib's set-Bernoulli measure `setBer(u, p)` over arbitrary index types `ι`, together with
nontrivial sharpness and strict-correlation witnesses:

1. **Janson parameters and lower-tail inequalities**:
   expected count `ProbabilityTheory.jansonMean` and off-diagonal correlation sum
   `ProbabilityTheory.jansonDelta` with full definitional, emptiness, nonnegativity, and power-sum
   API; the Harris–FKG lower bound; the Boppana–Spencer multiplicative upper bound; Janson's first
   exponential bound; the large-$\Delta$ random-subsampling bound; and the unified unconditional
   exponential bound.
2. **Non-vacuity and sharpness witnesses**:
   explicit strict-correlation witness on `Fin 3` at $p = 1/2$ with $\Delta > 0$, strict FKG gap,
   and Janson bound $< 1$, and disjoint-subset sharpness witness on `Fin 2` at $p = 1/2$ with
   $\Delta = 0$ and FKG equality.

## Main declarations

- `ProbabilityTheory.jansonMean`, `ProbabilityTheory.jansonMean_def`,
  `ProbabilityTheory.jansonMean_empty`, `ProbabilityTheory.jansonMean_nonneg`,
  `ProbabilityTheory.jansonMean_eq_sum_pow`: expected subset count $\mu$ and its API.
- `ProbabilityTheory.jansonDelta`, `ProbabilityTheory.jansonDelta_def`,
  `ProbabilityTheory.jansonDelta_empty`, `ProbabilityTheory.jansonDelta_nonneg`,
  `ProbabilityTheory.jansonDelta_eq_sum_pow`: off-diagonal correlation sum $\Delta$ and its API.
- `ProbabilityTheory.janson_lower_bound`, `ProbabilityTheory.janson_boppana_spencer_le`,
  `ProbabilityTheory.janson_exp_sub_half_delta_le`,
  `ProbabilityTheory.janson_exp_sq_div_two_delta_le`, `ProbabilityTheory.janson_exp_sq_div_le`:
  Janson's lower-tail inequalities over arbitrary index types $\iota$.
- `ProbabilityTheory.exists_nontrivial_strict_janson_witness`,
  `ProbabilityTheory.exists_nontrivial_disjoint_janson_witness`: nontrivial strict-correlation and
  disjoint-subset sharpness witnesses.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory unitInterval
open scoped ENNReal Finset

/-! ### 1. Janson's lower-tail inequality for monotone subset families -/

section JansonLowerTail

/-- Expected count $\mu = \sum_{i \in s} \mathbb{P}_{u, p}(B_i \subseteq S)$ of occurring finite
subsets in Janson's inequality. -/
noncomputable def jansonMean {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) : ℝ :=
  ∑ i ∈ s, (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S}

/-- Definitional expansion of `jansonMean`. -/
theorem jansonMean_def {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    jansonMean u p s B = ∑ i ∈ s, (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S} := rfl

/-- For the empty index finset, `jansonMean u p ∅ B = 0`. -/
@[simp, grind =]
theorem jansonMean_empty {ι α : Type*} (u : Set ι) (p : unitInterval) (B : α → Finset ι) :
    jansonMean u p (∅ : Finset α) B = 0 := by simp [jansonMean_def]

/-- `jansonMean` is always nonnegative. -/
theorem jansonMean_nonneg {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    0 ≤ jansonMean u p s B :=
  Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- When every $B_i \subseteq u$, `jansonMean u p s B` evaluates to $\sum_{i \in s} p^{|B_i|}$. -/
theorem jansonMean_eq_sum_pow {ι α : Type*} {u : Set ι} (p : unitInterval)
    {s : Finset α} {B : α → Finset ι} (hBu : ∀ i ∈ s, (B i : Set ι) ⊆ u) :
    jansonMean u p s B = ∑ i ∈ s, (p : ℝ) ^ #(B i) :=
  Finset.sum_congr rfl fun i hi ↦ setBernoulli_real_subset_finset p (hBu i hi)

/-- Janson's ordered-pair off-diagonal correlation sum
$\Delta = \sum_{i \in s} \sum_{j \in s,\, j \ne i,\, B_i \cap B_j \ne \emptyset}
\mathbb{P}_{u, p}(B_i \cup B_j \subseteq S)$. -/
noncomputable def jansonDelta {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) : ℝ := by
  classical
  exact ∑ i ∈ s, ∑ j ∈ s,
    if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
      (setBer(u, p)).real {S : Set ι | (B i : Set ι) ∪ (B j : Set ι) ⊆ S}
    else 0

/-- Definitional expansion of `jansonDelta`. -/
theorem jansonDelta_def {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    jansonDelta u p s B = by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s,
        if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
          (setBer(u, p)).real {S : Set ι | (B i : Set ι) ∪ (B j : Set ι) ⊆ S}
        else 0 := by
  classical rfl

/-- For the empty index finset, `jansonDelta u p ∅ B = 0`. -/
@[simp, grind =]
theorem jansonDelta_empty {ι α : Type*} (u : Set ι) (p : unitInterval) (B : α → Finset ι) :
    jansonDelta u p (∅ : Finset α) B = 0 := by classical simp [jansonDelta_def]

/-- `jansonDelta` is always nonnegative. -/
theorem jansonDelta_nonneg {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    0 ≤ jansonDelta u p s B := by
  classical
  rw [jansonDelta_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs <;> [exact measureReal_nonneg; exact le_rfl]

/-- When every $B_i \subseteq u$, `jansonDelta u p s B` evaluates to
$\sum_{i \in s} \sum_{j \ne i,\, B_i \cap B_j \ne \emptyset} p^{|B_i \cup B_j|}$. -/
theorem jansonDelta_eq_sum_pow {ι α : Type*} [DecidableEq ι] {u : Set ι} (p : unitInterval)
    {s : Finset α} {B : α → Finset ι} (hBu : ∀ i ∈ s, (B i : Set ι) ⊆ u) :
    jansonDelta u p s B = by
      classical
      exact ∑ i ∈ s, ∑ j ∈ s,
        if j ≠ i ∧ ¬ Disjoint (B i) (B j) then (p : ℝ) ^ #(B i ∪ B j) else 0 := by
  classical
  rw [jansonDelta_def]
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  split_ifs with hc
  · rw [← Finset.coe_union]
    exact setBernoulli_real_subset_finset p (by
      rw [Finset.coe_union]; exact Set.union_subset (hBu i hi) (hBu j hj))
  · rfl

private lemma isUpperSet_subset_finset {ι : Type*} (B : Finset ι) :
    IsUpperSet {S : Set ι | (B : Set ι) ⊆ S} :=
  fun _ _ hle hB ↦ hB.trans hle

private lemma pullback_to_finite_union {ι α : Type*} [DecidableEq ι]
    (u : Set ι) (p : unitInterval) (s : Finset α) (B : α → Finset ι) :
    let V : Set ι := ((s.biUnion B : Finset ι) : Set ι)
    let B' : α → Finset V := fun i ↦ (B i).preimage Subtype.val Subtype.val_injective.injOn
    (∀ i ∈ s, (setBer(Subtype.val ⁻¹' u, p)).real {T : Set V | (B' i : Set V) ⊆ T} =
        (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S}) ∧
      jansonMean (Subtype.val ⁻¹' u) p s B' = jansonMean u p s B ∧
      jansonDelta (Subtype.val ⁻¹' u) p s B' = jansonDelta u p s B ∧
      (setBer(Subtype.val ⁻¹' u, p)).real (⋂ i ∈ s, {T : Set V | (B' i : Set V) ⊆ T}ᶜ) =
        (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) := by
  classical
  let V : Set ι := ((s.biUnion B : Finset ι) : Set ι)
  let B' : α → Finset V := fun i ↦ (B i).preimage Subtype.val Subtype.val_injective.injOn
  have hmap := map_preimage_setBernoulli_of_injective (Subtype.val_injective (p := (· ∈ V))) u p
  have hreal_pre : ∀ E : Set (Set V), MeasurableSet E →
      (setBer(Subtype.val ⁻¹' u, p)).real E =
        (setBer(u, p)).real (Set.preimage Subtype.val ⁻¹' E) := fun E hmE ↦ by
    rw [← hmap, measureReal_def, Measure.map_apply (measurable_preimage_set _) hmE,
      ← measureReal_def]
  have hsub_iff : ∀ i ∈ s, ∀ S : Set ι,
      (B' i : Set V) ⊆ Subtype.val ⁻¹' S ↔ (B i : Set ι) ⊆ S := fun i hi S ↦ by
    simp only [B', Finset.coe_preimage, Set.subset_def, Set.mem_preimage, Subtype.forall]
    exact ⟨fun h x hx ↦ h x (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩)) hx,
      fun h x _ hx ↦ h x hx⟩
  have hdisj_iff : ∀ i ∈ s, ∀ j ∈ s, Disjoint (B' i) (B' j) ↔ Disjoint (B i) (B j) :=
    fun i hi _ _ ↦ by
      simp only [B', Finset.disjoint_left, Finset.mem_preimage, Subtype.forall]
      exact ⟨fun h x hxi hxj ↦ h x (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, hxi⟩))
        hxi hxj, fun h _ _ hxi hxj ↦ h hxi hxj⟩
  have hunion_iff : ∀ i ∈ s, ∀ j ∈ s, ∀ S : Set ι,
      ((B' i ∪ B' j : Finset V) : Set V) ⊆ Subtype.val ⁻¹' S ↔
        ((B i ∪ B j : Finset ι) : Set ι) ⊆ S := fun i hi j hj S ↦ by
    simp only [B', Finset.coe_union, Finset.coe_preimage, Set.subset_def, Set.mem_union,
      Set.mem_preimage, Subtype.forall]
    refine ⟨fun h x hx ↦ ?_, fun h x _ hx ↦ h x hx⟩
    rcases hx with hxi | hxj
    · exact h x (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, hxi⟩)) (Or.inl hxi)
    · exact h x (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, hxj⟩)) (Or.inr hxj)
  have h1 : ∀ i ∈ s, (setBer(Subtype.val ⁻¹' u, p)).real {T : Set V | (B' i : Set V) ⊆ T} =
      (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S} := fun i hi ↦ by
    rw [hreal_pre _ (measurableSet_subset_finset (B' i))]
    congr 1; ext S; exact hsub_iff i hi S
  refine ⟨h1, Finset.sum_congr rfl h1, ?_, ?_⟩
  · rw [jansonDelta_def, jansonDelta_def]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hcond : (j ≠ i ∧ ¬ Disjoint (B' i) (B' j)) ↔ (j ≠ i ∧ ¬ Disjoint (B i) (B j)) :=
      and_congr_right fun _ ↦ not_congr (hdisj_iff i hi j hj)
    split_ifs with hc' hc
    · rw [← Finset.coe_union (B' i) (B' j), ← Finset.coe_union (B i) (B j),
        hreal_pre _ (measurableSet_subset_finset (B' i ∪ B' j))]
      congr 1; ext S; exact hunion_iff i hi j hj S
    · exact False.elim (by tauto)
    · exact False.elim (by tauto)
    · rfl
  · rw [hreal_pre _ (s.measurableSet_biInter fun i _ ↦ (measurableSet_subset_finset (B' i)).compl)]
    congr 1; ext S
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    exact forall₂_congr fun i hi ↦ not_congr (hsub_iff i hi S)

private lemma boppana_spencer_step_mul {ι α : Type*} [Countable ι] [DecidableEq ι]
    (u : Set ι) (p : unitInterval) (t : Finset α) (B : α → Finset ι) (a : α) :
    (setBer(u, p)).real ({S : Set ι | (B a : Set ι) ⊆ S}ᶜ ∩
        ⋂ j ∈ t, {S : Set ι | (B j : Set ι) ⊆ S}ᶜ) ≤
      (setBer(u, p)).real (⋂ j ∈ t, {S : Set ι | (B j : Set ι) ⊆ S}ᶜ) *
        (1 - (setBer(u, p)).real {S : Set ι | (B a : Set ι) ⊆ S} +
          ∑ j ∈ t.filter (fun j ↦ ¬ Disjoint (B a) (B j)),
            (setBer(u, p)).real {S : Set ι | ((B a ∪ B j : Finset ι) : Set ι) ⊆ S}) := by
  let E : α → Set (Set ι) := fun j ↦ {S : Set ι | (B j : Set ι) ⊆ S}
  let W : Set (Set ι) := ⋂ j ∈ t, (E j)ᶜ
  by_cases hW0 : (setBer(u, p)).real W = 0
  · rw [hW0, zero_mul]
    exact (measureReal_mono Set.inter_subset_right (measure_ne_top _ _)).trans_eq hW0
  · have hW_pos : 0 < (setBer(u, p)).real W := lt_of_le_of_ne measureReal_nonneg (Ne.symm hW0)
    let t₁ : Finset α := t.filter (fun j ↦ Disjoint (B a) (B j))
    let t₂ : Finset α := t.filter (fun j ↦ ¬ Disjoint (B a) (B j))
    let D₁ : Set (Set ι) := ⋂ j ∈ t₁, (E j)ᶜ
    let D₂ : Set (Set ι) := ⋂ j ∈ t₂, (E j)ᶜ
    have hmE : ∀ j, MeasurableSet (E j) := fun j ↦ measurableSet_subset_finset (B j)
    have hmD₁ : MeasurableSet D₁ := t₁.measurableSet_biInter fun j _ ↦ (hmE j).compl
    have hmD₂ : MeasurableSet D₂ := t₂.measurableSet_biInter fun j _ ↦ (hmE j).compl
    have hWD : W = D₁ ∩ D₂ := by
      ext S; simp only [W, D₁, D₂, t₁, t₂, Set.mem_iInter, Finset.mem_filter, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun j hj ↦ h j hj.1, fun j hj ↦ h j hj.1⟩,
        fun ⟨h1, h2⟩ j hj ↦ if hdj : Disjoint (B a) (B j) then h1 j ⟨hj, hdj⟩ else h2 j ⟨hj, hdj⟩⟩
    have hW_le_D₁ : (setBer(u, p)).real W ≤ (setBer(u, p)).real D₁ :=
      measureReal_mono (hWD ▸ Set.inter_subset_left) (measure_ne_top _ _)
    have hpart : (setBer(u, p)).real ((E a)ᶜ ∩ W) + (setBer(u, p)).real (E a ∩ W) =
        (setBer(u, p)).real W := by
      rw [Set.inter_comm (E a)ᶜ W, Set.inter_comm (E a) W, ← Set.sdiff_eq]
      linarith [measureReal_inter_add_sdiff (μ := setBer(u, p)) (s := W) (hmE a)]
    have hdiff : E a ∩ D₁ = (E a ∩ W) ∪ ((E a ∩ D₁) ∩ D₂ᶜ) := by
      ext S; simp only [hWD, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]; tauto
    have hdisj_union : Disjoint (E a ∩ W) ((E a ∩ D₁) ∩ D₂ᶜ) := by
      rw [Set.disjoint_left]; rintro S ⟨_, hW⟩ ⟨_, hD₂c⟩; rw [hWD] at hW; exact hD₂c hW.2
    have hadd_ED₁ : (setBer(u, p)).real (E a ∩ D₁) =
        (setBer(u, p)).real (E a ∩ W) + (setBer(u, p)).real ((E a ∩ D₁) ∩ D₂ᶜ) := by
      conv_lhs => rw [hdiff]
      exact measureReal_union hdisj_union (((hmE a).inter hmD₁).inter hmD₂.compl)
    have hind_Ea_D₁ : (setBer(u, p)).real (E a ∩ D₁) =
        (setBer(u, p)).real (E a) * (setBer(u, p)).real D₁ := by
      let v₁ : Set ι := (B a : Set ι)
      let v₂ : Set ι := ⋃ j ∈ t₁, (B j : Set ι)
      have hv12 : Disjoint v₁ v₂ := Set.disjoint_iUnion₂_right.mpr
        fun j hj ↦ Finset.disjoint_coe.mpr (Finset.mem_filter.mp hj).2
      have hind := indepFun_inter_setBernoulli u p hv12
      have hEa_pre : (fun S : Set ι ↦ S ∩ v₁) ⁻¹' E a = E a := by
        ext S; simp only [E, v₁, Set.mem_preimage, Set.mem_ofPred_eq, Set.subset_def,
          Set.mem_inter_iff]
        exact ⟨fun h x hx ↦ (h x hx).1, fun h x hx ↦ ⟨h x hx, hx⟩⟩
      have hD₁_pre : (fun S : Set ι ↦ S ∩ v₂) ⁻¹' D₁ = D₁ := by
        ext S; simp only [D₁, E, Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_ofPred_eq, Set.subset_def, Set.mem_inter_iff]
        refine forall₂_congr fun j hj ↦ not_congr
          ⟨fun h x hx ↦ (h x hx).1, fun h x hx ↦ ⟨h x hx, Set.mem_biUnion hj hx⟩⟩
      have hprob := hind.measure_inter_preimage_eq_mul (E a) D₁ (hmE a) hmD₁
      rw [hEa_pre, hD₁_pre] at hprob
      rw [measureReal_def, hprob, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hD₂c : (E a ∩ D₁) ∩ D₂ᶜ = ⋃ j ∈ t₂, ((E a ∩ E j) ∩ D₁) := by
      ext S; simp [D₂, Set.inter_iUnion₂, Set.inter_assoc, Set.inter_left_comm, Set.inter_comm]
    have hunion_le : (setBer(u, p)).real ((E a ∩ D₁) ∩ D₂ᶜ) ≤
        ∑ j ∈ t₂, (setBer(u, p)).real ((E a ∩ E j) ∩ D₁) := by
      rw [hD₂c]; exact measureReal_biUnion_finset_le _ _
    have hfkg_each : ∀ j ∈ t₂,
        (setBer(u, p)).real ((E a ∩ E j) ∩ D₁) ≤
          (setBer(u, p)).real {S : Set ι | ((B a ∪ B j : Finset ι) : Set ι) ⊆ S} *
            (setBer(u, p)).real D₁ := fun j _ ↦ by
      have hEaEj : E a ∩ E j = {S : Set ι | ((B a ∪ B j : Finset ι) : Set ι) ⊆ S} := by
        ext S; simp [E, Finset.coe_union]
      rw [hEaEj]
      exact setBernoulli_real_inter_le_mul_of_isUpperSet_of_isLowerSet u p
        (isUpperSet_subset_finset (B a ∪ B j))
        (isLowerSet_iInter₂ fun k _ ↦ (isUpperSet_subset_finset (B k)).compl)
        (measurableSet_subset_finset (B a ∪ B j)) hmD₁
    have hsum_le : (setBer(u, p)).real ((E a ∩ D₁) ∩ D₂ᶜ) ≤
        (∑ j ∈ t₂, (setBer(u, p)).real {S : Set ι | ((B a ∪ B j : Finset ι) : Set ι) ⊆ S}) *
          (setBer(u, p)).real D₁ :=
      hunion_le.trans ((Finset.sum_le_sum hfkg_each).trans (by rw [Finset.sum_mul]))
    set S₂ := ∑ j ∈ t₂, (setBer(u, p)).real {S : Set ι | ((B a ∪ B j : Finset ι) : Set ι) ⊆ S}
    by_cases hpos_diff : 0 ≤ (setBer(u, p)).real (E a) - S₂
    · have hlow_W : ((setBer(u, p)).real (E a) - S₂) * (setBer(u, p)).real W ≤
          (setBer(u, p)).real (E a ∩ W) :=
        (mul_le_mul_of_nonneg_left hW_le_D₁ hpos_diff).trans (by linarith)
      linarith
    · push Not at hpos_diff
      have hge1 : 1 ≤ 1 - (setBer(u, p)).real (E a) + S₂ := by linarith
      have hleW : (setBer(u, p)).real ((E a)ᶜ ∩ W) ≤ (setBer(u, p)).real W :=
        measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
      calc (setBer(u, p)).real ((E a)ᶜ ∩ W)
          ≤ (setBer(u, p)).real W * 1 := by linarith
        _ ≤ (setBer(u, p)).real W * (1 - (setBer(u, p)).real (E a) + S₂) :=
            mul_le_mul_of_nonneg_left hge1 hW_pos.le

private lemma jansonDelta_eq_sum_filter {ι α : Type*} [DecidableEq α] [DecidableEq ι]
    (u : Set ι) (p : unitInterval) (s : Finset α) (B : α → Finset ι) :
    jansonDelta u p s B =
      ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j ≠ i ∧ ¬ Disjoint (B i) (B j)),
        (setBer(u, p)).real {S : Set ι | ((B i ∪ B j : Finset ι) : Set ι) ⊆ S} := by
  rw [jansonDelta_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.coe_union]
  split_ifs <;> rfl

private lemma jansonDelta_insert_eq {ι α : Type*} [DecidableEq α] [DecidableEq ι]
    (u : Set ι) (p : unitInterval) {a : α} {t : Finset α} (hat : a ∉ t) (B : α → Finset ι)
    {Sh : ℝ} (hSh : 2 * Sh = jansonDelta u p t B) :
    2 * (Sh + ∑ j ∈ t.filter (fun j ↦ ¬ Disjoint (B a) (B j)),
        (setBer(u, p)).real {S : Set ι | ((B a ∪ B j : Finset ι) : Set ι) ⊆ S}) =
      jansonDelta u p (insert a t) B := by
  rw [jansonDelta_eq_sum_filter] at hSh ⊢
  simp_rw [Finset.sum_filter] at hSh ⊢
  rw [Finset.sum_insert hat, Finset.sum_insert hat]
  simp only [ne_self_iff_false, false_and, ↓reduceIte, zero_add]
  have ha_sum : (∑ j ∈ t, if j ≠ a ∧ ¬ Disjoint (B a) (B j) then
        (setBer(u, p)).real {S : Set ι | ((B a ∪ B j : Finset ι) : Set ι) ⊆ S} else 0) =
      ∑ j ∈ t, if ¬ Disjoint (B a) (B j) then
        (setBer(u, p)).real {S : Set ι | ((B a ∪ B j : Finset ι) : Set ι) ⊆ S} else 0 :=
    Finset.sum_congr rfl fun j hjt ↦ by
      have hne : j ≠ a := fun heq ↦ hat (heq ▸ hjt)
      simp [hne]
  have h_each : ∀ i ∈ t,
      (∑ j ∈ insert a t, if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
        (setBer(u, p)).real {S : Set ι | ((B i ∪ B j : Finset ι) : Set ι) ⊆ S} else 0) =
      (∑ j ∈ t, if j ≠ i ∧ ¬ Disjoint (B i) (B j) then
        (setBer(u, p)).real {S : Set ι | ((B i ∪ B j : Finset ι) : Set ι) ⊆ S} else 0) +
      if ¬ Disjoint (B a) (B i) then
        (setBer(u, p)).real {S : Set ι | ((B a ∪ B i : Finset ι) : Set ι) ⊆ S} else 0 :=
    fun i hit ↦ by
      rw [Finset.sum_insert hat]
      have hne : a ≠ i := fun heq ↦ hat (heq ▸ hit)
      by_cases hdj : Disjoint (B a) (B i)
      · have hdj' : Disjoint (B i) (B a) := hdj.symm; simp [hdj, hdj']
      · have hdj' : ¬ Disjoint (B i) (B a) := fun h ↦ hdj h.symm
        simp [hne, hdj, hdj', Finset.union_comm (B i) (B a), add_comm]
  rw [ha_sum, Finset.sum_congr rfl h_each, Finset.sum_add_distrib]
  linarith

/-- **Janson's inequality (1): Harris–FKG lower bound** over an arbitrary index type $\iota$. -/
theorem janson_lower_bound {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    ∏ i ∈ s, (1 - (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S}) ≤
      (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) := by
  classical
  let V : Set ι := ((s.biUnion B : Finset ι) : Set ι)
  let _ : Finite V := (s.biUnion B).finite_toSet.to_subtype
  let B' : α → Finset V := fun i ↦ (B i).preimage Subtype.val Subtype.val_injective.injOn
  obtain ⟨h1, -, -, h4⟩ := pullback_to_finite_union u p s B
  have hprod : ∏ i ∈ s, (1 - (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S}) =
      ∏ i ∈ s, (setBer(Subtype.val ⁻¹' u, p)).real {T : Set V | (B' i : Set V) ⊆ T}ᶜ := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [probReal_compl_eq_one_sub (measurableSet_subset_finset (B' i)), h1 i hi]
  rw [hprod, ← h4]
  exact prod_le_setBernoulli_real_biInter_of_isLowerSet (Subtype.val ⁻¹' u) p s
    (fun i _ ↦ (isUpperSet_subset_finset (B' i)).compl)
    (fun i _ ↦ (measurableSet_subset_finset (B' i)).compl)

/-- **Janson's inequality (2): Boppana–Spencer multiplicative upper bound** over an arbitrary
index type $\iota$. -/
theorem janson_boppana_spencer_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) {ε : ℝ} (hε : ε < 1)
    (hBε : ∀ i ∈ s, (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S} ≤ ε) :
    (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) ≤
      (∏ i ∈ s, (1 - (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S})) *
        Real.exp (jansonDelta u p s B / (2 * (1 - ε))) := by
  classical
  let V : Set ι := ((s.biUnion B : Finset ι) : Set ι)
  let _ : Finite V := (s.biUnion B).finite_toSet.to_subtype
  let B' : α → Finset V := fun i ↦ (B i).preimage Subtype.val Subtype.val_injective.injOn
  obtain ⟨h1, -, h3, h4⟩ := pullback_to_finite_union u p s B
  have hprod : ∏ i ∈ s, (1 - (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S}) =
      ∏ i ∈ s, (1 - (setBer(Subtype.val ⁻¹' u, p)).real {T : Set V | (B' i : Set V) ⊆ T}) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [h1 i hi]
  rw [← h4, hprod, ← h3]
  have hB'ε : ∀ i ∈ s, (setBer(Subtype.val ⁻¹' u, p)).real {T : Set V | (B' i : Set V) ⊆ T} ≤ ε :=
    fun i hi ↦ (h1 i hi).trans_le (hBε i hi)
  set uV : Set V := Subtype.val ⁻¹' u
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε
  have hind_finset : ∀ K : Finset α, K ⊆ s →
      ∃ S_half : ℝ,
        2 * S_half = jansonDelta uV p K B' ∧
        (setBer(uV, p)).real (⋂ i ∈ K, {T : Set V | (B' i : Set V) ⊆ T}ᶜ) ≤
          (∏ i ∈ K, (1 - (setBer(uV, p)).real {T : Set V | (B' i : Set V) ⊆ T})) *
            Real.exp (S_half / (1 - ε)) := by
    intro K
    induction K using Finset.induction with
    | empty => intro _; exact ⟨0, by simp, by simp [probReal_univ]⟩
    | insert a t hat ih =>
      intro hKt
      have ha_s : a ∈ s := hKt (Finset.mem_insert_self a t)
      have ht_s : t ⊆ s := fun j hj ↦ hKt (Finset.mem_insert_of_mem hj)
      obtain ⟨Sh, hSh_eq, hSh_le⟩ := ih ht_s
      let stepSum : ℝ := ∑ j ∈ t.filter (fun j ↦ ¬ Disjoint (B' a) (B' j)),
        (setBer(uV, p)).real {T : Set V | ((B' a ∪ B' j : Finset V) : Set V) ⊆ T}
      refine ⟨Sh + stepSum, jansonDelta_insert_eq uV p hat B' hSh_eq, ?_⟩
      let pa := (setBer(uV, p)).real {T : Set V | (B' a : Set V) ⊆ T}
      have hpa_le : pa ≤ ε := hB'ε a ha_s
      have h1pa_pos : 0 < 1 - pa := by linarith
      have hstep_nn : 0 ≤ stepSum := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      have hfac_le : 1 - pa + stepSum ≤ (1 - pa) * Real.exp (stepSum / (1 - ε)) := by
        have hdiv_le : stepSum / (1 - pa) ≤ stepSum / (1 - ε) :=
          div_le_div_of_nonneg_left hstep_nn h1ε (by linarith)
        have hexp0 : 1 + stepSum / (1 - pa) ≤ Real.exp (stepSum / (1 - pa)) := by
          linarith [Real.add_one_le_exp (stepSum / (1 - pa))]
        have hmul := mul_le_mul_of_nonneg_left
          (hexp0.trans (Real.exp_le_exp.mpr hdiv_le)) h1pa_pos.le
        have hsimp : (1 - pa) * (1 + stepSum / (1 - pa)) = 1 - pa + stepSum := by
          field_simp [h1pa_pos.ne']
        rwa [hsimp] at hmul
      rw [Finset.set_biInter_insert, Finset.prod_insert hat]
      calc (setBer(uV, p)).real ({T : Set V | (B' a : Set V) ⊆ T}ᶜ ∩
            ⋂ i ∈ t, {T : Set V | (B' i : Set V) ⊆ T}ᶜ)
          ≤ (setBer(uV, p)).real (⋂ i ∈ t, {T : Set V | (B' i : Set V) ⊆ T}ᶜ) *
              (1 - pa + stepSum) := boppana_spencer_step_mul uV p t B' a
        _ ≤ ((∏ i ∈ t, (1 - (setBer(uV, p)).real {T : Set V | (B' i : Set V) ⊆ T})) *
              Real.exp (Sh / (1 - ε))) * ((1 - pa) * Real.exp (stepSum / (1 - ε))) :=
            mul_le_mul hSh_le hfac_le (by linarith)
              (mul_nonneg (Finset.prod_nonneg fun i hi ↦
                sub_nonneg.mpr ((hB'ε i (ht_s hi)).trans hε.le)) (Real.exp_pos _).le)
        _ = ((1 - pa) * ∏ i ∈ t, (1 - (setBer(uV, p)).real {T : Set V | (B' i : Set V) ⊆ T})) *
              Real.exp ((Sh + stepSum) / (1 - ε)) := by rw [add_div, Real.exp_add]; ring
  obtain ⟨S_half, hSh_eq, hSh_le⟩ := hind_finset s Finset.Subset.rfl
  have hdiv_eq : S_half / (1 - ε) = jansonDelta uV p s B' / (2 * (1 - ε)) := by
    rw [← hSh_eq]; field_simp [h1ε.ne']
  rwa [hdiv_eq] at hSh_le

/-- **Janson's inequality (3): first exponential upper bound** over an arbitrary index type
$\iota$. -/
theorem janson_exp_sub_half_delta_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) ≤
      Real.exp (-jansonMean u p s B + jansonDelta u p s B / 2) := by
  classical
  let V : Set ι := ((s.biUnion B : Finset ι) : Set ι)
  let _ : Finite V := (s.biUnion B).finite_toSet.to_subtype
  let B' : α → Finset V := fun i ↦ (B i).preimage Subtype.val Subtype.val_injective.injOn
  obtain ⟨-, h2, h3, h4⟩ := pullback_to_finite_union u p s B
  rw [← h4, ← h2, ← h3]
  set uV : Set V := Subtype.val ⁻¹' u
  have hind_finset : ∀ K : Finset α,
      ∃ S_half : ℝ,
        2 * S_half = jansonDelta uV p K B' ∧
        (setBer(uV, p)).real (⋂ i ∈ K, {T : Set V | (B' i : Set V) ⊆ T}ᶜ) ≤
          Real.exp (-jansonMean uV p K B' + S_half) := by
    intro K
    induction K using Finset.induction with
    | empty => exact ⟨0, by simp, by simp [probReal_univ]⟩
    | insert a t hat ih =>
      obtain ⟨Sh, hSh_eq, hSh_le⟩ := ih
      let stepSum : ℝ := ∑ j ∈ t.filter (fun j ↦ ¬ Disjoint (B' a) (B' j)),
        (setBer(uV, p)).real {T : Set V | ((B' a ∪ B' j : Finset V) : Set V) ⊆ T}
      refine ⟨Sh + stepSum, jansonDelta_insert_eq uV p hat B' hSh_eq, ?_⟩
      let pa := (setBer(uV, p)).real {T : Set V | (B' a : Set V) ⊆ T}
      have hpa_le1 : pa ≤ 1 := measureReal_le_one
      have hstep_nn : 0 ≤ stepSum := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      have hfac_exp : 1 - pa + stepSum ≤ Real.exp (-pa + stepSum) := by
        linarith [Real.add_one_le_exp (-pa + stepSum)]
      rw [Finset.set_biInter_insert, jansonMean_def, Finset.sum_insert hat, ← jansonMean_def]
      calc (setBer(uV, p)).real ({T : Set V | (B' a : Set V) ⊆ T}ᶜ ∩
            ⋂ i ∈ t, {T : Set V | (B' i : Set V) ⊆ T}ᶜ)
          ≤ (setBer(uV, p)).real (⋂ i ∈ t, {T : Set V | (B' i : Set V) ⊆ T}ᶜ) *
              (1 - pa + stepSum) := boppana_spencer_step_mul uV p t B' a
        _ ≤ Real.exp (-jansonMean uV p t B' + Sh) * Real.exp (-pa + stepSum) :=
            mul_le_mul hSh_le hfac_exp (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-(pa + jansonMean uV p t B') + (Sh + stepSum)) := by
            rw [← Real.exp_add]; congr 1; ring
  obtain ⟨S_half, hSh_eq, hSh_le⟩ := hind_finset s
  have hSh_div : S_half = jansonDelta uV p s B' / 2 := by linarith
  rwa [hSh_div] at hSh_le

private lemma exists_subset_subsample_le {α : Type*} (s : Finset α) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : α → ℝ) (d : α → α → ℝ) :
    ∃ J ⊆ s,
      -(∑ i ∈ J, m i) +
          (by classical exact ∑ i ∈ J, ∑ j ∈ J with j ≠ i, d i j) / 2 ≤
        -q * (∑ i ∈ s, m i) +
          q ^ 2 * (by classical exact ∑ i ∈ s, ∑ j ∈ s with j ≠ i, d i j) / 2 := by
  classical
  let qI : unitInterval := ⟨q, hq0, hq1⟩
  let Pq : Measure (s → Bool) := bernoulliProdMeasure (fun _ : s ↦ qI)
  let ind1 : s → (s → Bool) → ℝ := fun x ω ↦ if ω x = true then 1 else 0
  let ind2 : s → s → (s → Bool) → ℝ := fun x y ω ↦ if ω x = true ∧ ω y = true then 1 else 0
  have h_ind1 : ∀ x : s, ∫ ω, ind1 x ω ∂Pq = q := fun x ↦ by
    have hm : MeasurableSet {ω : s → Bool | ω x = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply x)
    have heq : ind1 x = {ω : s → Bool | ω x = true}.indicator (1 : (s → Bool) → ℝ) := by
      ext ω; by_cases h : ω x = true <;> simp [ind1, h]
    rw [heq, integral_indicator_one hm]
    exact bernoulliProdMeasure_real_eval_true (fun _ : s ↦ qI) x
  have h_ind2 : ∀ x y : s, y ≠ x → ∫ ω, ind2 x y ω ∂Pq = q ^ 2 := fun x y hxy ↦ by
    have hmx : MeasurableSet {ω : s → Bool | ω x = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply x)
    have hmy : MeasurableSet {ω : s → Bool | ω y = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply y)
    have heq : ind2 x y =
        ({ω : s → Bool | ω x = true} ∩ {ω : s → Bool | ω y = true}).indicator
          (1 : (s → Bool) → ℝ) := by
      ext ω; by_cases hx : ω x = true <;> by_cases hy : ω y = true <;> simp [ind2, hx, hy]
    have hind := (iIndepFun_eval_bernoulliProdMeasure (fun _ : s ↦ qI)).indepFun hxy.symm
    have hprob := hind.measure_inter_preimage_eq_mul {true} {true}
      (measurableSet_singleton true) (measurableSet_singleton true)
    rw [heq, integral_indicator_one (hmx.inter hmy), measureReal_def]
    change (Pq ((fun ω : s → Bool ↦ ω x) ⁻¹' {true} ∩
      (fun ω : s → Bool ↦ ω y) ⁻¹' {true})).toReal = q ^ 2
    rw [hprob, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    have hx_ev := bernoulliProdMeasure_real_eval_true (fun _ : s ↦ qI) x
    have hy_ev := bernoulliProdMeasure_real_eval_true (fun _ : s ↦ qI) y
    change Pq.real {ω | ω x = true} * Pq.real {ω | ω y = true} = q ^ 2
    rw [hx_ev, hy_ev]; change q * q = q ^ 2; ring
  let Φ : (s → Bool) → ℝ := fun ω ↦
    -(∑ x : s, m x * ind1 x ω) +
      (∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y * ind2 x y ω) / 2
  have hint_Φ : ∫ ω, Φ ω ∂Pq =
      -q * (∑ i ∈ s, m i) + q ^ 2 * (∑ i ∈ s, ∑ j ∈ s with j ≠ i, d i j) / 2 := by
    dsimp only [Φ]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_neg, integral_div,
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    congr 1
    · simp_rw [integral_const_mul, h_ind1, ← Finset.sum_mul, Finset.sum_coe_sort s]; ring
    · congr 1
      simp_rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite), integral_const_mul]
      have h2 : (∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y * ∫ ω, ind2 x y ω ∂Pq) =
          ∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y * q ^ 2 :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y hy ↦ by
          rw [h_ind2 x y (Finset.mem_filter.mp hy).2]
      rw [h2]
      have hpull : (∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y * q ^ 2) =
          q ^ 2 * ∑ x : s, ∑ y ∈ Finset.univ.filter (· ≠ x), d x y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hpull]
      congr 1
      rw [← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, Subtype.val_injective.ne hyx]
  obtain ⟨ω₀, -, hmin⟩ := Finset.exists_min_image Finset.univ Φ Finset.univ_nonempty
  have hω₀ : Φ ω₀ ≤ ∫ ω, Φ ω ∂Pq := by
    have hle : ∫ _, Φ ω₀ ∂Pq ≤ ∫ ω, Φ ω ∂Pq :=
      integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦ hmin ω (Finset.mem_univ ω)
    simpa [probReal_univ] using hle
  let Jsub : Finset s := Finset.univ.filter (fun x : s ↦ ω₀ x = true)
  let J : Finset α := Jsub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hJs : J ⊆ s := fun a ha ↦ by rcases Finset.mem_map.mp ha with ⟨x, _, rfl⟩; exact x.2
  refine ⟨J, hJs, ?_⟩
  have hval_eq : -(∑ i ∈ J, m i) + (∑ i ∈ J, ∑ j ∈ J with j ≠ i, d i j) / 2 = Φ ω₀ := by
    dsimp only [Φ, J, Jsub, ind1, ind2]
    congr 1
    · congr 1
      rw [Finset.sum_map, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by
        dsimp only [Function.Embedding.coeFn_mk]; split_ifs <;> ring
    · congr 1
      rw [Finset.sum_map, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [Function.Embedding.coeFn_mk]
      cases hx : ω₀ x
      · simp
      · simp only [↓reduceIte, true_and]
        rw [Finset.sum_filter, Finset.sum_map, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [Function.Embedding.coeFn_mk]
        by_cases hyx : y = x
        · subst hyx; simp [hx]
        · have hval : (y : α) ≠ (x : α) := Subtype.val_injective.ne hyx
          cases hy : ω₀ y <;> simp [hyx, hval]
  rw [hval_eq, ← hint_Φ]
  exact hω₀

/-- **Janson's inequality (4a): large-$\Delta$ subsampling bound** over an arbitrary index type
$\iota$. -/
theorem janson_exp_sq_div_two_delta_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι)
    (hΔ_pos : 0 < jansonDelta u p s B) (hμ_le : jansonMean u p s B ≤ jansonDelta u p s B) :
    (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) ≤
      Real.exp (-(jansonMean u p s B) ^ 2 / (2 * jansonDelta u p s B)) := by
  classical
  set μ := jansonMean u p s B
  set Δ := jansonDelta u p s B
  let q : ℝ := μ / Δ
  have hq0 : 0 ≤ q := div_nonneg (jansonMean_nonneg u p s B) hΔ_pos.le
  have hq1 : q ≤ 1 := (div_le_one hΔ_pos).mpr hμ_le
  let m : α → ℝ := fun i ↦ (setBer(u, p)).real {S : Set ι | (B i : Set ι) ⊆ S}
  let d : α → α → ℝ := fun i j ↦
    if ¬ Disjoint (B i) (B j) then
      (setBer(u, p)).real {S : Set ι | ((B i ∪ B j : Finset ι) : Set ι) ⊆ S}
    else 0
  obtain ⟨J, hJs, hJ_le⟩ := exists_subset_subsample_le s hq0 hq1 m d
  have hd_eq : ∀ K : Finset α,
      (∑ i ∈ K, ∑ j ∈ K with j ≠ i, d i j) = jansonDelta u p K B := fun K ↦ by
    rw [jansonDelta_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [d]; simp only [Finset.coe_union]; split_ifs with h1 h2 h3 <;> tauto
  rw [hd_eq J, hd_eq s] at hJ_le
  change -jansonMean u p J B + jansonDelta u p J B / 2 ≤ -q * μ + q ^ 2 * Δ / 2 at hJ_le
  have hq_opt : -q * μ + q ^ 2 * Δ / 2 = -μ ^ 2 / (2 * Δ) := by
    dsimp only [q]; field_simp [hΔ_pos.ne']; ring
  rw [hq_opt] at hJ_le
  have hmono : (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) ≤
      (setBer(u, p)).real (⋂ i ∈ J, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro S hS; simp only [Set.mem_iInter] at hS ⊢
    exact fun i hi ↦ hS i (hJs hi)
  exact hmono.trans ((janson_exp_sub_half_delta_le u p J B).trans (Real.exp_le_exp.mpr hJ_le))

/-- **Janson's inequality (4b): unified unconditional exponential bound** over an arbitrary index
type $\iota$. -/
theorem janson_exp_sq_div_le {ι α : Type*} (u : Set ι) (p : unitInterval)
    (s : Finset α) (B : α → Finset ι) :
    (setBer(u, p)).real (⋂ i ∈ s, {S : Set ι | (B i : Set ι) ⊆ S}ᶜ) ≤
      Real.exp (-(jansonMean u p s B) ^ 2 / (2 * (jansonMean u p s B + jansonDelta u p s B))) := by
  set μ := jansonMean u p s B
  set Δ := jansonDelta u p s B
  have hμ0 : 0 ≤ μ := jansonMean_nonneg u p s B
  have hΔ0 : 0 ≤ Δ := jansonDelta_nonneg u p s B
  by_cases hμ_zero : μ = 0
  · rw [hμ_zero]; simp
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμ_zero)
    have hden_pos : 0 < 2 * (μ + Δ) := by positivity
    by_cases hle : μ ≤ Δ
    · have hΔ_pos : 0 < Δ := hμ_pos.trans_le hle
      refine (janson_exp_sq_div_two_delta_le u p s B hΔ_pos hle).trans (Real.exp_le_exp.mpr ?_)
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) (by linarith)
    · push Not at hle
      refine (janson_exp_sub_half_delta_le u p s B).trans (Real.exp_le_exp.mpr ?_)
      rw [le_div_iff₀ hden_pos]
      nlinarith [sq_nonneg (μ - Δ)]

end JansonLowerTail

/-! ### 2. Non-vacuity and sharpness witnesses -/

section NonVacuityWitnesses

/-- Positive strict-correlation Janson witness on `Fin 3` at $p = 1/2$: the overlapping pair
$B_0 = \{0, 1\}$, $B_1 = \{1, 2\}$ satisfies $\Delta = 1/4 > 0$, strict FKG inequality, and
Janson's upper bound $< 1$. -/
theorem exists_nontrivial_strict_janson_witness :
    ∃ (p : unitInterval) (B : Fin 2 → Finset (Fin 3)),
      0 < jansonDelta Set.univ p Finset.univ B ∧
      (∏ i : Fin 2, (1 - (setBer((Set.univ : Set (Fin 3)), p)).real
          {S : Set (Fin 3) | (B i : Set (Fin 3)) ⊆ S})) <
        (setBer((Set.univ : Set (Fin 3)), p)).real
          (⋂ i : Fin 2, {S : Set (Fin 3) | (B i : Set (Fin 3)) ⊆ S}ᶜ) ∧
      Real.exp (-(jansonMean Set.univ p Finset.univ B) ^ 2 /
          (2 * (jansonMean Set.univ p Finset.univ B +
            jansonDelta Set.univ p Finset.univ B))) < 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let B : Fin 2 → Finset (Fin 3) := ![{0, 1}, {1, 2}]
  have hB0_card : #(B 0) = 2 := by decide
  have hB1_card : #(B 1) = 2 := by decide
  have hB01_card : #(B 0 ∪ B 1) = 3 := by decide
  have hB10_card : #(B 1 ∪ B 0) = 3 := by decide
  have hnd01 : ¬ Disjoint (B 0) (B 1) := by decide
  have hnd10 : ¬ Disjoint (B 1) (B 0) := by decide
  have hμ : jansonMean (Set.univ : Set (Fin 3)) half Finset.univ B = 1 / 2 := by
    rw [jansonMean_eq_sum_pow half (fun _ _ ↦ Set.subset_univ _), Fin.sum_univ_two,
      hB0_card, hB1_card]
    norm_num [half]
  have hΔ : jansonDelta (Set.univ : Set (Fin 3)) half Finset.univ B = 1 / 4 := by
    rw [jansonDelta_eq_sum_pow half (fun _ _ ↦ Set.subset_univ _)]
    classical
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [ite_eq_right (by simp), ite_eq_left ⟨h10, hnd01⟩,
      ite_eq_left ⟨h01, hnd10⟩, ite_eq_right (by simp)]
    convert (by norm_num [half] : 0 + (half : ℝ) ^ 3 + ((half : ℝ) ^ 3 + 0) = 1 / 4) using 3
    exacts [congrArg ((half : ℝ) ^ ·) hB01_card, congrArg ((half : ℝ) ^ ·) hB10_card]
  refine ⟨half, B, by linarith, ?_, ?_⟩
  · have hlhs : (∏ i : Fin 2, (1 - (setBer((Set.univ : Set (Fin 3)), half)).real
        {S : Set (Fin 3) | (B i : Set (Fin 3)) ⊆ S})) = 9 / 16 := by
      rw [Fin.prod_univ_two, setBernoulli_real_subset_finset half (Set.subset_univ _),
        setBernoulli_real_subset_finset half (Set.subset_univ _), hB0_card, hB1_card]
      norm_num [half]
    let E0 : Set (Set (Fin 3)) := {S | (B 0 : Set (Fin 3)) ⊆ S}
    let E1 : Set (Set (Fin 3)) := {S | (B 1 : Set (Fin 3)) ⊆ S}
    have hm0 : MeasurableSet E0 := measurableSet_subset_finset (B 0)
    have hm1 : MeasurableSet E1 := measurableSet_subset_finset (B 1)
    have hinter_eq : (⋂ i : Fin 2, {S : Set (Fin 3) | (B i : Set (Fin 3)) ⊆ S}ᶜ) = (E0 ∪ E1)ᶜ := by
      ext S; simp [Fin.forall_fin_two, E0, E1]
    have hE01 : E0 ∩ E1 = {S | ((B 0 ∪ B 1 : Finset (Fin 3)) : Set (Fin 3)) ⊆ S} := by
      ext S; simp [E0, E1, Finset.coe_union]
    have hunion : (setBer((Set.univ : Set (Fin 3)), half)).real (E0 ∪ E1) = 3 / 8 := by
      have hinc := measureReal_union_add_inter (μ := setBer((Set.univ : Set (Fin 3)), half))
        (s := E0) hm1
      have hp0 : (setBer((Set.univ : Set (Fin 3)), half)).real E0 = 1 / 4 := by
        rw [setBernoulli_real_subset_finset half (Set.subset_univ _), hB0_card]; norm_num [half]
      have hp1 : (setBer((Set.univ : Set (Fin 3)), half)).real E1 = 1 / 4 := by
        rw [setBernoulli_real_subset_finset half (Set.subset_univ _), hB1_card]; norm_num [half]
      have hp01 : (setBer((Set.univ : Set (Fin 3)), half)).real (E0 ∩ E1) = 1 / 8 := by
        rw [hE01, setBernoulli_real_subset_finset half (Set.subset_univ _), hB01_card]
        norm_num [half]
      linarith
    have hrhs : (setBer((Set.univ : Set (Fin 3)), half)).real
        (⋂ i : Fin 2, {S : Set (Fin 3) | (B i : Set (Fin 3)) ⊆ S}ᶜ) = 5 / 8 := by
      rw [hinter_eq, probReal_compl_eq_one_sub (hm0.union hm1), hunion]; norm_num
    rw [hlhs, hrhs]; norm_num
  · rw [hμ, hΔ, Real.exp_lt_one_iff]; norm_num

/-- Disjoint-subset witness on `Fin 2` at $p = 1/2$: for $B_0 = \{0\}$ and $B_1 = \{1\}$,
$\Delta = 0$ and equality holds in the Harris–FKG lower bound. -/
theorem exists_nontrivial_disjoint_janson_witness :
    ∃ (p : unitInterval) (B : Fin 2 → Finset (Fin 2)),
      0 < jansonMean Set.univ p Finset.univ B ∧
      jansonDelta Set.univ p Finset.univ B = 0 ∧
      (setBer((Set.univ : Set (Fin 2)), p)).real
          (⋂ i : Fin 2, {S : Set (Fin 2) | (B i : Set (Fin 2)) ⊆ S}ᶜ) =
        ∏ i : Fin 2, (1 - (setBer((Set.univ : Set (Fin 2)), p)).real
          {S : Set (Fin 2) | (B i : Set (Fin 2)) ⊆ S}) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let B : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
  have hB0_card : #(B 0) = 1 := by decide
  have hB1_card : #(B 1) = 1 := by decide
  have hd01 : Disjoint (B 0) (B 1) := by decide
  have hμ : jansonMean (Set.univ : Set (Fin 2)) half Finset.univ B = 1 := by
    rw [jansonMean_eq_sum_pow half (fun _ _ ↦ Set.subset_univ _), Fin.sum_univ_two,
      hB0_card, hB1_card]; norm_num [half]
  have hΔ : jansonDelta (Set.univ : Set (Fin 2)) half Finset.univ B = 0 := by
    rw [jansonDelta_def]
    classical
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [hd01, hd01.symm]
  refine ⟨half, B, by linarith, hΔ, ?_⟩
  have hlhs : (setBer((Set.univ : Set (Fin 2)), half)).real
      (⋂ i : Fin 2, {S : Set (Fin 2) | (B i : Set (Fin 2)) ⊆ S}ᶜ) = 1 / 4 := by
    have heq : (⋂ i : Fin 2, {S : Set (Fin 2) | (B i : Set (Fin 2)) ⊆ S}ᶜ) =
        {S : Set (Fin 2) | Disjoint (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) S} := by
      ext S; simp [Fin.forall_fin_two, B, Set.disjoint_left]
    have hc : #({0, 1} : Finset (Fin 2)) = 2 := by decide
    rw [heq, setBernoulli_real_disjoint_finset half (Set.subset_univ _), hc]; norm_num [half]
  have hrhs : (∏ i : Fin 2, (1 - (setBer((Set.univ : Set (Fin 2)), half)).real
      {S : Set (Fin 2) | (B i : Set (Fin 2)) ⊆ S})) = 1 / 4 := by
    rw [Fin.prod_univ_two, setBernoulli_real_subset_finset half (Set.subset_univ _),
      setBernoulli_real_subset_finset half (Set.subset_univ _), hB0_card, hB1_card]
    norm_num [half]
  rw [hlhs, hrhs]

end NonVacuityWitnesses

end ProbabilityTheory
