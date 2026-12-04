module

public import PaperLib.Optimization.GameTheory.MatchingMarket.UniqueStability

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Karpov α-Condition and Hierarchy of Uniqueness Criteria

Develops Karpov's two-sided α-ordering condition (`QuotaMarket.HasAlphaConditionFor`,
`QuotaMarket.HasAlphaCondition`) for finite acceptable-complete marriage markets with `|M| ≤ |W|`,
proving coincidence of any α-ordered stable embedding with both proposer-proposing and
receiver-proposing Gale–Shapley matchings and hence unique stability, establishing the strict
implication hierarchy from one-sided serial dictatorships (`QuotaMarket.IsSerialDictatorshipM`,
`QuotaMarket.IsSerialDictatorshipW`) through sequential preferences
(`QuotaMarket.HasSequentialPreference`) to `HasAlphaCondition`, and exhibiting `3 × 3` and `2 × 3`
separation and unbalanced witnesses.

## Main declarations

- `PaperLib.MatchingMarket.QuotaMarket.HasAlphaConditionFor`,
  `PaperLib.MatchingMarket.QuotaMarket.HasAlphaCondition`: Karpov's two-sided α-condition relative
  to a given embedding and existentially for a stable embedding, with `_def` and `_iff` unfolding
  API.
- `PaperLib.MatchingMarket.QuotaMarket.finsetOfEmbedding_eq_galeShapley_of_hasAlphaConditionFor`,
  `QuotaMarket.finsetOfEmbedding_eq_polyGSWomanProposing_of_hasAlphaConditionFor`,
  `PaperLib.MatchingMarket.QuotaMarket.hasUniqueStableMatching_of_hasAlphaConditionFor`,
  `PaperLib.MatchingMarket.QuotaMarket.isStable_iff_eq_finsetOfEmbedding_of_hasAlphaConditionFor`,
  `PaperLib.MatchingMarket.QuotaMarket.hasUniqueStableMatching_of_hasAlphaCondition`: coincidence
  with both extremal Gale–Shapley matchings and unique stability under the α-condition.
- `PaperLib.MatchingMarket.QuotaMarket.HasSequentialPreference.hasAlphaCondition`,
  `PaperLib.MatchingMarket.QuotaMarket.IsSerialDictatorshipM.hasSequentialPreference`,
  `PaperLib.MatchingMarket.QuotaMarket.IsSerialDictatorshipM.hasAlphaCondition`,
  `PaperLib.MatchingMarket.QuotaMarket.IsSerialDictatorshipW.hasSequentialPreference`,
  `PaperLib.MatchingMarket.QuotaMarket.IsSerialDictatorshipW.hasAlphaCondition`: strict hierarchy
  from one-sided serial dictatorships (`|M| ≤ |W|`) to sequential preferences and the α-condition.
- `PaperLib.MatchingMarket.alphaNotSeqWitness3x3`,
  `PaperLib.MatchingMarket.alphaNotSeqWitness3x3_properties`,
  `PaperLib.MatchingMarket.alphaUnbalancedWitness2x3`,
  `PaperLib.MatchingMarket.alphaUnbalancedWitness2x3_properties`: `3 × 3` separation witness
  (`HasAlphaCondition ∧ ¬ HasSequentialPreference`) and `2 × 3` unbalanced witness.
-/

public section

namespace PaperLib.MatchingMarket

section AlphaConditionDefs

namespace QuotaMarket

variable {M W : Type*}

/-- Karpov's two-sided α-ordering condition relative to an injective assignment `f : M ↪ W`:
there exist enumerations `eM₁ : Fin |M| ≃ M` and `eW₁ : Fin |W| ≃ W` extending `i ↦ f (eM₁ i)`
such that every `eM₁ i` strictly prefers `f (eM₁ i)` to `eW₁ j` for `i < j`, and an enumeration
`eM₂ : Fin |M| ≃ M` such that every `f (eM₂ i)` strictly prefers `eM₂ i` to `eM₂ j` for
`i < j`. -/
def HasAlphaConditionFor (mkt : QuotaMarket M W) [Fintype M] [Fintype W] (f : M ↪ W) : Prop :=
  (∃ (eM₁ : Fin (Fintype.card M) ≃ M) (eW₁ : Fin (Fintype.card W) ≃ W),
    (∀ i : Fin (Fintype.card M),
      eW₁ ⟨i.val, lt_of_lt_of_le i.isLt (Fintype.card_le_of_injective f f.injective)⟩ =
        f (eM₁ i)) ∧
    ∀ (i : Fin (Fintype.card M)) (j : Fin (Fintype.card W)), i.val < j.val →
      (mkt.prefM (eM₁ i)).lt (some (eW₁ j)) (some (f (eM₁ i)))) ∧
  (∃ (eM₂ : Fin (Fintype.card M) ≃ M),
    ∀ (i j : Fin (Fintype.card M)), i.val < j.val →
      (mkt.prefW (f (eM₂ i))).lt (some (eM₂ j)) (some (eM₂ i)))

/-- Definitional unfolding of `QuotaMarket.HasAlphaConditionFor`. -/
theorem hasAlphaConditionFor_def (mkt : QuotaMarket M W) [Fintype M] [Fintype W]
    (f : M ↪ W) :
    mkt.HasAlphaConditionFor f ↔
      (∃ (eM₁ : Fin (Fintype.card M) ≃ M) (eW₁ : Fin (Fintype.card W) ≃ W),
        (∀ i : Fin (Fintype.card M),
          eW₁ ⟨i.val, lt_of_lt_of_le i.isLt (Fintype.card_le_of_injective f f.injective)⟩ =
            f (eM₁ i)) ∧
        ∀ (i : Fin (Fintype.card M)) (j : Fin (Fintype.card W)), i.val < j.val →
          (mkt.prefM (eM₁ i)).lt (some (eW₁ j)) (some (f (eM₁ i)))) ∧
      (∃ (eM₂ : Fin (Fintype.card M) ≃ M),
        ∀ (i j : Fin (Fintype.card M)), i.val < j.val →
          (mkt.prefW (f (eM₂ i))).lt (some (eM₂ j)) (some (eM₂ i))) :=
  Iff.rfl

/-- Bundled-quantifier characterization of `QuotaMarket.HasAlphaConditionFor`. -/
theorem hasAlphaConditionFor_iff (mkt : QuotaMarket M W) [Fintype M] [Fintype W]
    (f : M ↪ W) :
    mkt.HasAlphaConditionFor f ↔
      ∃ (eM₁ : Fin (Fintype.card M) ≃ M) (eW₁ : Fin (Fintype.card W) ≃ W)
        (eM₂ : Fin (Fintype.card M) ≃ M),
        (∀ i : Fin (Fintype.card M),
          eW₁ ⟨i.val, lt_of_lt_of_le i.isLt (Fintype.card_le_of_injective f f.injective)⟩ =
            f (eM₁ i)) ∧
        (∀ (i : Fin (Fintype.card M)) (j : Fin (Fintype.card W)), i.val < j.val →
          (mkt.prefM (eM₁ i)).lt (some (eW₁ j)) (some (f (eM₁ i)))) ∧
        ∀ (i j : Fin (Fintype.card M)), i.val < j.val →
          (mkt.prefW (f (eM₂ i))).lt (some (eM₂ j)) (some (eM₂ i)) := by
  rw [hasAlphaConditionFor_def]
  constructor
  · rintro ⟨⟨eM₁, eW₁, h1, h2⟩, ⟨eM₂, h3⟩⟩
    exact ⟨eM₁, eW₁, eM₂, h1, h2, h3⟩
  · rintro ⟨eM₁, eW₁, eM₂, h1, h2, h3⟩
    exact ⟨⟨eM₁, eW₁, h1, h2⟩, ⟨eM₂, h3⟩⟩

/-- `HasAlphaConditionFor` holds vacuously on empty proposer types. -/
@[simp] theorem hasAlphaConditionFor_of_isEmpty (mkt : QuotaMarket M W) [Fintype M] [Fintype W]
    [IsEmpty M] (f : M ↪ W) : mkt.HasAlphaConditionFor f := by
  rw [hasAlphaConditionFor_def]
  exact ⟨⟨(Fintype.equivFin M).symm, (Fintype.equivFin W).symm,
    fun i ↦ isEmptyElim ((Fintype.equivFin M).symm i),
    fun i _ _ ↦ isEmptyElim ((Fintype.equivFin M).symm i)⟩,
    ⟨(Fintype.equivFin M).symm, fun i _ _ ↦ isEmptyElim ((Fintype.equivFin M).symm i)⟩⟩

/-- A finite quota market satisfies Karpov's α-condition if there exists an embedding `f : M ↪ W`
whose induced matching `finsetOfEmbedding f` is stable and satisfies `HasAlphaConditionFor f`. -/
def HasAlphaCondition (mkt : QuotaMarket M W) [Fintype M] [Fintype W] : Prop :=
  by classical exact ∃ f : M ↪ W, mkt.IsStable (finsetOfEmbedding f) ∧ mkt.HasAlphaConditionFor f

/-- Definitional unfolding of `QuotaMarket.HasAlphaCondition`. -/
theorem hasAlphaCondition_def (mkt : QuotaMarket M W) [Fintype M] [Fintype W] :
    mkt.HasAlphaCondition ↔
      (by classical exact
        ∃ f : M ↪ W, mkt.IsStable (finsetOfEmbedding f) ∧ mkt.HasAlphaConditionFor f) :=
  Iff.rfl

/-- Characterization of `QuotaMarket.HasAlphaCondition` with explicit decidable equality. -/
theorem hasAlphaCondition_iff (mkt : QuotaMarket M W) [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] :
    mkt.HasAlphaCondition ↔
      ∃ f : M ↪ W, mkt.IsStable (finsetOfEmbedding f) ∧ mkt.HasAlphaConditionFor f := by
  rw [hasAlphaCondition_def]
  convert Iff.rfl

end QuotaMarket

end AlphaConditionDefs

section AlphaUniqueness

namespace QuotaMarket

variable {M W : Type*}

private lemma list_eq_singleton_of_coe {τ : Type*} {l : List τ} {x : τ}
    (h : (l : Multiset τ) = {x}) : l = [x] := by
  have hlen : l.length = 1 := by rw [← Multiset.coe_card, h, Multiset.card_singleton]
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hy : y ∈ ({x} : Multiset τ) := h ▸ Multiset.mem_coe.mpr (List.mem_singleton.mpr rfl)
  rw [Multiset.mem_singleton] at hy
  subst hy
  rfl

private lemma sortedPartnersM_finsetOfEmbedding [Fintype M]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (φ : M ↪ W) (m : M) :
    mkt.sortedPartnersM (finsetOfEmbedding φ) m = [some (φ m)] := by
  classical
  refine list_eq_singleton_of_coe ?_
  rw [mkt.coe_sortedPartnersM, mkt.filledM_def, partnersM_finsetOfEmbedding, hmkt.1 m]
  simp

private lemma sortedPartnersW_finsetOfEmbedding_apply [Fintype M]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (φ : M ↪ W) {a : M} {w : W} (hφ : φ a = w) :
    mkt.sortedPartnersW (finsetOfEmbedding φ) w = [some a] := by
  classical
  subst hφ
  refine list_eq_singleton_of_coe ?_
  rw [mkt.coe_sortedPartnersW, mkt.filledW_def, partnersW_finsetOfEmbedding_apply, hmkt.2 (φ a)]
  simp

private lemma prefM_le_of_manDominates_finsetOfEmbedding [Fintype M]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) {f g : M ↪ W}
    (hdom : mkt.ManDominates (finsetOfEmbedding g) (finsetOfEmbedding f)) (m : M) :
    (mkt.prefM m).le (some (f m)) (some (g m)) := by
  have h1 := sortedPartnersM_finsetOfEmbedding hmkt g m
  have h2 := sortedPartnersM_finsetOfEmbedding hmkt f m
  have hg := (mkt.manDominates_def _ _).mp hdom m 0
    (by rw [h1]; exact Nat.one_pos) (by rw [h2]; exact Nat.one_pos)
  simpa [h1, h2] using hg

private lemma prefW_le_of_womanDominates_finsetOfEmbedding [Fintype M]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) {f h : M ↪ W}
    (hdom : mkt.WomanDominates (finsetOfEmbedding h) (finsetOfEmbedding f))
    {m m' : M} (hm' : h m' = f m) :
    (mkt.prefW (f m)).le (some m) (some m') := by
  have h1 := sortedPartnersW_finsetOfEmbedding_apply hmkt h hm'
  have h2 := sortedPartnersW_finsetOfEmbedding_apply hmkt f (a := m) rfl
  have hh := (mkt.womanDominates_def _ _).mp hdom (f m) 0
    (by rw [h1]; exact Nat.one_pos) (by rw [h2]; exact Nat.one_pos)
  simpa [h1, h2] using hh

/-- In a finite strict acceptable-complete marriage market, any stable embedding satisfying the
α-condition coincides with the proposer-proposing Gale–Shapley matching `galeShapley mkt`. -/
theorem finsetOfEmbedding_eq_galeShapley_of_hasAlphaConditionFor
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict)
    (hacc : mkt.IsAcceptableComplete) {f : M ↪ W}
    (hstab : mkt.IsStable (finsetOfEmbedding f)) (hα : mkt.HasAlphaConditionFor f) :
    finsetOfEmbedding f = galeShapley mkt := by
  have hcard : Fintype.card M ≤ Fintype.card W := Fintype.card_le_of_injective f f.injective
  obtain ⟨g, hg_eq, _⟩ := exists_embedding_of_isStable hmkt hacc hcard
    (galeShapley_isFeasible mkt) (galeShapley_isStable mkt)
  rw [hg_eq]
  have hdom : mkt.ManDominates (finsetOfEmbedding g) (finsetOfEmbedding f) :=
    hg_eq ▸ galeShapley_manOptimal hstrict (isFeasible_finsetOfEmbedding hmkt f) hstab
  obtain ⟨⟨eM₁, eW₁, heW₁, hprefM⟩, _⟩ := (hasAlphaConditionFor_def mkt f).mp hα
  have heq_idx : ∀ k : ℕ, (hk : k < Fintype.card M) →
      g (eM₁ ⟨k, hk⟩) = f (eM₁ ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin (Fintype.card M) := ⟨k, hk⟩
      let j : Fin (Fintype.card W) := eW₁.symm (g (eM₁ i))
      have hj_eq : eW₁ j = g (eM₁ i) := eW₁.apply_symm_apply _
      rcases lt_trichotomy j.val k with hlt | heq | hgt
      · exfalso
        let t : Fin (Fintype.card M) := ⟨j.val, lt_trans hlt hk⟩
        have hih := ih j.val hlt t.isLt
        have hft : f (eM₁ t) = g (eM₁ i) := by
          rw [← heW₁ t]
          exact (congrArg eW₁ (Fin.ext rfl)).trans hj_eq
        have hgt_eq : g (eM₁ t) = g (eM₁ i) := hih.trans hft
        have hti : t = i := eM₁.injective (g.injective hgt_eq)
        have : j.val = k := congrArg Fin.val hti
        omega
      · have hj' : j = ⟨k, lt_of_lt_of_le hk hcard⟩ := Fin.ext heq
        rw [← hj_eq, hj', heW₁ i]
      · exfalso
        have hltM := hprefM i j hgt
        rw [hj_eq] at hltM
        exact hltM.2 (prefM_le_of_manDominates_finsetOfEmbedding hmkt hdom (eM₁ i))
  have hfg : f = g := by
    ext m
    have hm := heq_idx (eM₁.symm m).val (eM₁.symm m).isLt
    have heM : eM₁ ⟨(eM₁.symm m).val, (eM₁.symm m).isLt⟩ = m := by simp [Fin.eta]
    rw [heM] at hm
    exact hm.symm
  rw [hfg]

/-- In a finite strict acceptable-complete marriage market, any stable embedding satisfying the
α-condition coincides with the receiver-proposing Gale–Shapley matching
`polyGSWomanProposing mkt`. -/
theorem finsetOfEmbedding_eq_polyGSWomanProposing_of_hasAlphaConditionFor
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict)
    (hacc : mkt.IsAcceptableComplete) {f : M ↪ W}
    (hstab : mkt.IsStable (finsetOfEmbedding f)) (hα : mkt.HasAlphaConditionFor f) :
    finsetOfEmbedding f = polyGSWomanProposing mkt := by
  have hcard : Fintype.card M ≤ Fintype.card W := Fintype.card_le_of_injective f f.injective
  obtain ⟨h, hh_eq, _⟩ := exists_embedding_of_isStable hmkt hacc hcard
    (polyGSWomanProposing_isFeasible mkt) (polyGSWomanProposing_isStable mkt)
  rw [hh_eq]
  have hh_stab : mkt.IsStable (finsetOfEmbedding h) := hh_eq ▸ polyGSWomanProposing_isStable mkt
  have hdom : mkt.WomanDominates (finsetOfEmbedding h) (finsetOfEmbedding f) :=
    hh_eq ▸ womanDominates_polyGSWomanProposing hstrict (isFeasible_finsetOfEmbedding hmkt f) hstab
  have hunm : unmatchedArms f = unmatchedArms h :=
    unmatchedArms_eq_of_isStable hmkt hstrict hstab hh_stab
  obtain ⟨_, ⟨eM₂, hprefW⟩⟩ := (hasAlphaConditionFor_def mkt f).mp hα
  have heq_idx : ∀ k : ℕ, (hk : k < Fintype.card M) →
      h (eM₂ ⟨k, hk⟩) = f (eM₂ ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let i : Fin (Fintype.card M) := ⟨k, hk⟩
      have hnot_unm : f (eM₂ i) ∉ unmatchedArms h := by
        rw [← hunm, mem_unmatchedArms_iff_not_mem_range]
        exact not_not.mpr ⟨eM₂ i, rfl⟩
      have hmem_range : f (eM₂ i) ∈ Set.range h := by
        rwa [mem_unmatchedArms_iff_not_mem_range, not_not] at hnot_unm
      obtain ⟨m', hm'⟩ := hmem_range
      let j : Fin (Fintype.card M) := eM₂.symm m'
      have hj_eq : eM₂ j = m' := eM₂.apply_symm_apply m'
      rcases lt_trichotomy j.val k with hlt | heq | hgt
      · exfalso
        let t : Fin (Fintype.card M) := ⟨j.val, lt_trans hlt hk⟩
        have hih := ih j.val hlt t.isLt
        have het : eM₂ t = m' := by
          have : t = j := Fin.ext rfl
          rw [this, hj_eq]
        have hft : f (eM₂ t) = f (eM₂ i) := by
          rw [← hih, het, hm']
        have hti : t = i := eM₂.injective (f.injective hft)
        have : j.val = k := congrArg Fin.val hti
        omega
      · have hji : j = i := Fin.ext heq
        have hm'i : m' = eM₂ i := by rw [← hj_eq, hji]
        rw [hm'i] at hm'
        exact hm'
      · exfalso
        have hltW := hprefW i j hgt
        have hleW := prefW_le_of_womanDominates_finsetOfEmbedding hmkt hdom (hj_eq.symm ▸ hm')
        exact hltW.2 hleW
  have hfh : f = h := by
    ext m
    have hm := heq_idx (eM₂.symm m).val (eM₂.symm m).isLt
    have heM : eM₂ ⟨(eM₂.symm m).val, (eM₂.symm m).isLt⟩ = m := by simp [Fin.eta]
    rw [heM] at hm
    exact hm.symm
  rw [hfh]

/-- In a finite strict acceptable-complete marriage market, any stable embedding satisfying
`HasAlphaConditionFor f` forces unique stability of the market. -/
theorem hasUniqueStableMatching_of_hasAlphaConditionFor
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict)
    (hacc : mkt.IsAcceptableComplete) {f : M ↪ W}
    (hstab : mkt.IsStable (finsetOfEmbedding f)) (hα : mkt.HasAlphaConditionFor f) :
    mkt.HasUniqueStableMatching := by
  rw [hasUniqueStableMatching_iff_galeShapley_eq hstrict]
  have h1 := (finsetOfEmbedding_eq_galeShapley_of_hasAlphaConditionFor
    hmkt hstrict hacc hstab hα).symm
  have h2 := finsetOfEmbedding_eq_polyGSWomanProposing_of_hasAlphaConditionFor
    hmkt hstrict hacc hstab hα
  exact h1.trans h2

/-- Under the hypotheses of `hasUniqueStableMatching_of_hasAlphaConditionFor`, a matching is
feasible and stable if and only if it equals `finsetOfEmbedding f`. -/
theorem isStable_iff_eq_finsetOfEmbedding_of_hasAlphaConditionFor
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict)
    (hacc : mkt.IsAcceptableComplete) {f : M ↪ W}
    (hstab : mkt.IsStable (finsetOfEmbedding f)) (hα : mkt.HasAlphaConditionFor f)
    (μ : Finset (M × W)) :
    (mkt.IsFeasible μ ∧ mkt.IsStable μ) ↔ μ = finsetOfEmbedding f := by
  rw [isStable_iff_eq_galeShapley
    (hasUniqueStableMatching_of_hasAlphaConditionFor hmkt hstrict hacc hstab hα),
    finsetOfEmbedding_eq_galeShapley_of_hasAlphaConditionFor hmkt hstrict hacc hstab hα]

/-- Every finite strict acceptable-complete marriage market satisfying Karpov's α-condition
admits a unique stable matching. -/
theorem hasUniqueStableMatching_of_hasAlphaCondition
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict)
    (hacc : mkt.IsAcceptableComplete) (hα : mkt.HasAlphaCondition) :
    mkt.HasUniqueStableMatching := by
  obtain ⟨f, hstab, hαf⟩ := (hasAlphaCondition_iff mkt).mp hα
  exact hasUniqueStableMatching_of_hasAlphaConditionFor hmkt hstrict hacc hstab hαf

end QuotaMarket

end AlphaUniqueness

section AlphaHierarchy

namespace QuotaMarket

variable {M W : Type*}

/-- Every finite acceptable-complete marriage market satisfying the sequential-preference condition
satisfies Karpov's α-condition. -/
theorem HasSequentialPreference.hasAlphaCondition [Fintype M] [Fintype W]
    {mkt : QuotaMarket M W} (hseq : mkt.HasSequentialPreference)
    (hmkt : mkt.IsMarriage) (hacc : mkt.IsAcceptableComplete) :
    mkt.HasAlphaCondition := by
  classical
  rw [hasAlphaCondition_iff]
  obtain ⟨hcard, eM, eW, hprefM, hprefW⟩ := (hasSequentialPreference_def mkt).mp hseq
  let f : M ↪ W :=
    ⟨fun m ↦ eW ⟨(eM.symm m).val, lt_of_lt_of_le (eM.symm m).isLt hcard⟩, fun m₁ m₂ h ↦ by
      have hval : (eM.symm m₁).val = (eM.symm m₂).val := Fin.mk.inj (eW.injective h)
      exact eM.symm.injective (Fin.ext hval)⟩
  have hstab : mkt.IsStable (finsetOfEmbedding f) := by
    rw [isStable_finsetOfEmbedding_iff hmkt hacc f]
    intro i w hne hltM
    let a : Fin (Fintype.card M) := eM.symm i
    let b : Fin (Fintype.card W) := eW.symm w
    have hfa : f i = eW ⟨a.val, lt_of_lt_of_le a.isLt hcard⟩ := rfl
    have hia : eM a = i := eM.apply_symm_apply i
    have hwb : eW b = w := eW.apply_symm_apply w
    rcases lt_trichotomy a.val b.val with hab | heq | hba
    · exfalso
      have h := hprefM a b hab
      rw [hia, hwb, ← hfa] at h
      exact (mkt.prefM i).lt_asymm hltM h
    · exfalso
      apply hne
      rw [← hwb, hfa]
      exact congrArg eW (Fin.ext heq.symm)
    · let c : Fin (Fintype.card M) := ⟨b.val, lt_trans hba a.isLt⟩
      have hfc : f (eM c) = w := by
        have hc : eM.symm (eM c) = c := eM.symm_apply_apply c
        change eW ⟨(eM.symm (eM c)).val, lt_of_lt_of_le (eM.symm (eM c)).isLt hcard⟩ = w
        rw [hc, ← hwb]
      have hW := hprefW c a hba
      have hwc : eW ⟨c.val, lt_of_lt_of_le c.isLt hcard⟩ = w := by
        rw [← hwb]
      rw [hwc, hia] at hW
      exact ⟨eM c, hfc, hW.1⟩
  have hαf : mkt.HasAlphaConditionFor f := by
    rw [hasAlphaConditionFor_def]
    refine ⟨⟨eM, eW, fun i ↦ ?_, fun i j hij ↦ ?_⟩, ⟨eM, fun i j hij ↦ ?_⟩⟩
    · change eW ⟨i.val, lt_of_lt_of_le i.isLt (Fintype.card_le_of_injective f f.injective)⟩ =
        eW ⟨(eM.symm (eM i)).val, lt_of_lt_of_le (eM.symm (eM i)).isLt hcard⟩
      simp
    · have hfe : f (eM i) = eW ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩ := by
        change eW ⟨(eM.symm (eM i)).val, lt_of_lt_of_le (eM.symm (eM i)).isLt hcard⟩ = _
        simp
      rw [hfe]
      exact hprefM i j hij
    · have hfe : f (eM i) = eW ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩ := by
        change eW ⟨(eM.symm (eM i)).val, lt_of_lt_of_le (eM.symm (eM i)).isLt hcard⟩ = _
        simp
      rw [hfe]
      exact hprefW i j hij
  exact ⟨f, hstab, hαf⟩

private lemma exists_max_of_preference {β : Type*} (q : Preference β) (S : Finset β)
    (hS : S.Nonempty) : ∃ b ∈ S, ∀ b' ∈ S, q.le (some b') (some b) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | @insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨x, Finset.mem_singleton_self x, fun b' hb' ↦ ?_⟩
      rcases Finset.mem_insert.mp hb' with rfl | hb'
      · exact q.refl _
      · exact False.elim (Finset.notMem_empty _ hb')
    · obtain ⟨y, hy, hy_max⟩ := ih hs
      rcases q.total (some x) (some y) with hxy | hyx
      · refine ⟨y, Finset.mem_insert_of_mem hy, fun b' hb' ↦ ?_⟩
        rcases Finset.mem_insert.mp hb' with rfl | hb's
        · exact hxy
        · exact hy_max b' hb's
      · refine ⟨x, Finset.mem_insert_self x s, fun b' hb' ↦ ?_⟩
        rcases Finset.mem_insert.mp hb' with rfl | hb's
        · exact q.refl _
        · exact q.trans (hy_max b' hb's) hyx

private lemma exists_greedy_prefix {B : Type*} [Fintype B]
    {n : ℕ} (hn : n ≤ Fintype.card B) (p : Fin n → Preference B)
    (hp : ∀ i, (p i).IsStrict) :
    ∀ k : ℕ, (hk : k ≤ n) →
      ∃ (l : List B) (hlen : l.length = k), l.Nodup ∧
        ∀ (i : ℕ) (hi : i < k) (b : B), b ∉ l.take i → b ≠ l[i]'(hlen.symm ▸ hi) →
          (p ⟨i, lt_of_lt_of_le hi hk⟩).lt (some b) (some (l[i]'(hlen.symm ▸ hi))) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨[], rfl, List.nodup_nil, fun i hi ↦ by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨l, hlen, hnodup, hinv⟩ := ih (Nat.le_of_succ_le hk)
    have hcard_lt : l.toFinset.card < Fintype.card B := by
      calc
        l.toFinset.card ≤ l.length := List.toFinset_card_le l
        _ = k := hlen
        _ < n := hk
        _ ≤ Fintype.card B := hn
    let rem : Finset B := Finset.univ \ l.toFinset
    have hrem_pos : rem.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : Finset.univ ⊆ l.toFinset := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hle : Fintype.card B ≤ l.toFinset.card :=
        (Finset.card_univ (α := B)) ▸ Finset.card_le_card hsub
      omega
    let idx : Fin n := ⟨k, hk⟩
    obtain ⟨bk, hbk_rem, hbk_max⟩ := exists_max_of_preference (p idx) rem hrem_pos
    have hbk_not_mem : bk ∉ l := by
      intro hmem
      exact (Finset.mem_sdiff.mp hbk_rem).2 (List.mem_toFinset.mpr hmem)
    refine ⟨l ++ [bk], by simp [hlen], ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hnodup, List.nodup_singleton bk, ?_⟩
      intro a ha b hb hba
      simp only [List.mem_singleton] at hb
      exact hbk_not_mem (hb ▸ hba ▸ ha)
    · intro i hi b hb_take hb_ne
      by_cases hik : i < k
      · have htake_eq : (l ++ [bk]).take i = l.take i :=
          List.take_append_of_le_length (by omega)
        have hget_eq : (l ++ [bk])[i]'(by simp [hlen]; omega) = l[i]'(by omega) :=
          List.getElem_append_left (by omega)
        rw [htake_eq] at hb_take
        rw [hget_eq] at hb_ne ⊢
        exact hinv i hik b hb_take hb_ne
      · have hik_eq : i = k := by omega
        subst hik_eq
        have htake_eq : (l ++ [bk]).take i = l := by
          rw [← hlen]
          exact List.take_left
        have hget_eq : (l ++ [bk])[i]'(by simp [hlen]) = bk := by
          simp [hlen]
        rw [htake_eq] at hb_take
        rw [hget_eq] at hb_ne ⊢
        have hb_rem : b ∈ rem := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ b, fun hmem ↦ hb_take (List.mem_toFinset.mp hmem)⟩
        exact (hp idx).lt_iff_le_and_ne.mpr
          ⟨hbk_max b hb_rem, by simpa using hb_ne⟩

private lemma exists_greedy_equiv {B : Type*} [Fintype B]
    {n : ℕ} (hn : n ≤ Fintype.card B) (p : Fin n → Preference B)
    (hp : ∀ i, (p i).IsStrict) :
    ∃ eB : Fin (Fintype.card B) ≃ B,
      ∀ (i : Fin n) (j : Fin (Fintype.card B)), i.val < j.val →
        (p i).lt (some (eB j)) (some (eB ⟨i.val, lt_of_lt_of_le i.isLt hn⟩)) := by
  classical
  obtain ⟨l, hlen, hnodup, hinv⟩ := exists_greedy_prefix hn p hp n le_rfl
  let tail : List B := (Finset.univ \ l.toFinset).toList
  let L : List B := l ++ tail
  have htail_nodup : tail.Nodup := Finset.nodup_toList _
  have hdisj : ∀ a ∈ l, ∀ b ∈ tail, a ≠ b := by
    intro a ha b ht hab
    subst hab
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp ht)).2 (List.mem_toFinset.mpr ha)
  have hL_nodup : L.Nodup := List.nodup_append.mpr ⟨hnodup, htail_nodup, hdisj⟩
  have hL_mem : ∀ b : B, b ∈ L := by
    intro b
    by_cases hb : b ∈ l
    · exact List.mem_append_left tail hb
    · refine List.mem_append_right l (Finset.mem_toList.mpr ?_)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun h ↦ hb (List.mem_toFinset.mp h)⟩
  have hL_toFinset : L.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun b ↦ List.mem_toFinset.mpr (hL_mem b)
  have hL_len : L.length = Fintype.card B := by
    rw [← List.toFinset_card_of_nodup hL_nodup, hL_toFinset, Finset.card_univ]
  let f : Fin (Fintype.card B) → B := fun j ↦ L[j.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp heq)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩
  let eB : Fin (Fintype.card B) ≃ B := Equiv.ofBijective f hf_bij
  refine ⟨eB, fun i j hij ↦ ?_⟩
  have hi_l : i.val < l.length := hlen ▸ i.isLt
  have heBi : eB ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ = l[i.val] := by
    change L[i.val]'(by omega) = l[i.val]
    exact List.getElem_append_left hi_l
  have hb_not_take : eB j ∉ l.take i.val := by
    intro hmem
    obtain ⟨t, ht_len, ht_eq⟩ := List.mem_iff_getElem.mp hmem
    have ht_lt : t < i.val := by
      have : (l.take i.val).length ≤ i.val := List.length_take_le _ _
      omega
    have hLt : L[t]'(by omega) = eB j := by
      calc
        L[t]'(by omega) = l[t]'(by omega) := List.getElem_append_left (by omega)
        _ = (l.take i.val)[t]'ht_len := (List.getElem_take).symm
        _ = eB j := ht_eq
    have hLj : L[j.val]'(by omega) = eB j := rfl
    have htj : t = j.val :=
      (List.Nodup.getElem_inj_iff hL_nodup).mp (hLt.trans hLj.symm)
    omega
  have hb_ne : eB j ≠ l[i.val] := by
    intro heq
    have hLi : L[i.val]'(by omega) = l[i.val] :=
      List.getElem_append_left hi_l
    have hLj : L[j.val]'(by omega) = l[i.val] := heq
    have hij_eq : j.val = i.val :=
      (List.Nodup.getElem_inj_iff hL_nodup).mp (hLj.trans hLi.symm)
    omega
  rw [heBi]
  exact hinv i.val i.isLt (eB j) hb_not_take hb_ne

/-- Every finite strict market with `|M| ≤ |W|` where all proposers share a common preference
relation satisfies `HasSequentialPreference`. -/
theorem IsSerialDictatorshipM.hasSequentialPreference [Fintype M] [Fintype W]
    {mkt : QuotaMarket M W} (hsd : mkt.IsSerialDictatorshipM)
    (hstrict : mkt.IsStrict) (hcard : Fintype.card M ≤ Fintype.card W) :
    mkt.HasSequentialPreference := by
  rw [hasSequentialPreference_def]
  rw [isSerialDictatorshipM_def] at hsd
  by_cases hM : IsEmpty M
  · have h0 : Fintype.card M = 0 := Fintype.card_eq_zero
    let eM : Fin (Fintype.card M) ≃ M := (Fintype.equivFin M).symm
    let eW : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
    exact ⟨hcard, eM, eW, fun i ↦ Fin.elim0 (Fin.cast h0 i), fun i ↦ Fin.elim0 (Fin.cast h0 i)⟩
  · obtain ⟨m₀⟩ := not_isEmpty_iff.mp hM
    let pM : Preference W := mkt.prefM m₀
    have hpM_eq : ∀ m : M, mkt.prefM m = pM := fun m ↦ hsd m m₀
    obtain ⟨eW, heW⟩ := exists_greedy_equiv (le_rfl : Fintype.card W ≤ Fintype.card W)
      (fun _ : Fin (Fintype.card W) ↦ pM) (fun _ ↦ hstrict.1 m₀)
    obtain ⟨eM, heM⟩ := exists_greedy_equiv (le_rfl : Fintype.card M ≤ Fintype.card M)
      (fun i : Fin (Fintype.card M) ↦
        mkt.prefW (eW ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩))
      (fun i ↦ hstrict.2 _)
    refine ⟨hcard, eM, eW, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [hpM_eq (eM i)]
      exact heW ⟨i.val, lt_of_lt_of_le i.isLt hcard⟩ j hij
    · exact heM i j hij

/-- Every finite strict acceptable-complete marriage market with `|M| ≤ |W|` where all proposers
share a common preference relation satisfies Karpov's α-condition. -/
theorem IsSerialDictatorshipM.hasAlphaCondition [Fintype M] [Fintype W]
    {mkt : QuotaMarket M W} (hsd : mkt.IsSerialDictatorshipM)
    (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict) (hacc : mkt.IsAcceptableComplete)
    (hcard : Fintype.card M ≤ Fintype.card W) :
    mkt.HasAlphaCondition :=
  (hsd.hasSequentialPreference hstrict hcard).hasAlphaCondition hmkt hacc

/-- Every finite strict market with `|M| ≤ |W|` where all receivers share a common preference
relation satisfies `HasSequentialPreference`. -/
theorem IsSerialDictatorshipW.hasSequentialPreference [Fintype M] [Fintype W]
    {mkt : QuotaMarket M W} (hsd : mkt.IsSerialDictatorshipW)
    (hstrict : mkt.IsStrict) (hcard : Fintype.card M ≤ Fintype.card W) :
    mkt.HasSequentialPreference := by
  rw [hasSequentialPreference_def]
  rw [isSerialDictatorshipW_def] at hsd
  by_cases hM : IsEmpty M
  · have h0 : Fintype.card M = 0 := Fintype.card_eq_zero
    let eM : Fin (Fintype.card M) ≃ M := (Fintype.equivFin M).symm
    let eW : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
    exact ⟨hcard, eM, eW, fun i ↦ Fin.elim0 (Fin.cast h0 i), fun i ↦ Fin.elim0 (Fin.cast h0 i)⟩
  · have : Nonempty M := not_isEmpty_iff.mp hM
    have hW_pos : 0 < Fintype.card W := lt_of_lt_of_le Fintype.card_pos hcard
    obtain ⟨w₀⟩ := Fintype.card_pos_iff.mp hW_pos
    let pW : Preference M := mkt.prefW w₀
    have hpW_eq : ∀ w : W, mkt.prefW w = pW := fun w ↦ hsd w w₀
    obtain ⟨eM, heM⟩ := exists_greedy_equiv (le_rfl : Fintype.card M ≤ Fintype.card M)
      (fun _ : Fin (Fintype.card M) ↦ pW) (fun _ ↦ hstrict.2 w₀)
    obtain ⟨eW, heW⟩ := exists_greedy_equiv hcard
      (fun i : Fin (Fintype.card M) ↦ mkt.prefM (eM i)) (fun i ↦ hstrict.1 _)
    refine ⟨hcard, eM, eW, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · exact heW i j hij
    · rw [hpW_eq _]
      exact heM i j hij

/-- Every finite strict acceptable-complete marriage market with `|M| ≤ |W|` where all receivers
share a common preference relation satisfies Karpov's α-condition. -/
theorem IsSerialDictatorshipW.hasAlphaCondition [Fintype M] [Fintype W]
    {mkt : QuotaMarket M W} (hsd : mkt.IsSerialDictatorshipW)
    (hmkt : mkt.IsMarriage) (hstrict : mkt.IsStrict) (hacc : mkt.IsAcceptableComplete)
    (hcard : Fintype.card M ≤ Fintype.card W) :
    mkt.HasAlphaCondition :=
  (hsd.hasSequentialPreference hstrict hcard).hasAlphaCondition hmkt hacc

end QuotaMarket

end AlphaHierarchy

section AlphaWitnesses

/-- Concrete `3 × 3` strict acceptable-complete marriage market satisfying Karpov's α-condition
and admitting a unique stable matching while failing the sequential-preference condition. -/
def alphaNotSeqWitness3x3 : QuotaMarket (Fin 3) (Fin 3) :=
  QuotaMarket.ofMeanMatrices
    (fun i j ↦ if i = 2 then (if j = 0 then (0 : ℝ) else if j = 1 then 2 else 1)
      else (if j = 0 then (2 : ℝ) else if j = 1 then 1 else 0))
    (fun i j ↦ if j = 0 then (if i = 2 then (2 : ℝ) else if i = 0 then 1 else 0)
      else (if i = 1 then (2 : ℝ) else if i = 2 then 1 else 0))

/-- Definitional unfolding of `alphaNotSeqWitness3x3`. -/
theorem alphaNotSeqWitness3x3_def :
    alphaNotSeqWitness3x3 =
      QuotaMarket.ofMeanMatrices
        (fun i j ↦ if i = 2 then (if j = 0 then (0 : ℝ) else if j = 1 then 2 else 1)
          else (if j = 0 then (2 : ℝ) else if j = 1 then 1 else 0))
        (fun i j ↦ if j = 0 then (if i = 2 then (2 : ℝ) else if i = 0 then 1 else 0)
          else (if i = 1 then (2 : ℝ) else if i = 2 then 1 else 0)) := by
  rfl

/-- `alphaNotSeqWitness3x3` is a strict acceptable-complete marriage market satisfying
`HasAlphaCondition` and `HasUniqueStableMatching`, while failing `HasSequentialPreference`. -/
theorem alphaNotSeqWitness3x3_properties :
    alphaNotSeqWitness3x3.IsMarriage ∧
    alphaNotSeqWitness3x3.IsAcceptableComplete ∧
    alphaNotSeqWitness3x3.IsStrict ∧
    alphaNotSeqWitness3x3.HasAlphaCondition ∧
    alphaNotSeqWitness3x3.HasUniqueStableMatching ∧
    ¬ alphaNotSeqWitness3x3.HasSequentialPreference := by
  have hm : alphaNotSeqWitness3x3.IsMarriage := QuotaMarket.isMarriage_ofMeanMatrices _ _
  have hacc : alphaNotSeqWitness3x3.IsAcceptableComplete :=
    QuotaMarket.isAcceptableComplete_ofMeanMatrices _ _
  have hstrict : alphaNotSeqWitness3x3.IsStrict := by
    rw [alphaNotSeqWitness3x3_def, QuotaMarket.isStrict_ofMeanMatrices_iff]
    refine ⟨fun i a b h ↦ ?_, fun j a b h ↦ ?_⟩
    · fin_cases i <;> fin_cases a <;> fin_cases b <;> simp at h ⊢
    · fin_cases j <;> fin_cases a <;> fin_cases b <;> simp at h ⊢
  have hα : alphaNotSeqWitness3x3.HasAlphaCondition := by
    rw [QuotaMarket.hasAlphaCondition_iff]
    let f : Fin 3 ↪ Fin 3 := Function.Embedding.refl (Fin 3)
    have hstab : alphaNotSeqWitness3x3.IsStable (finsetOfEmbedding f) := by
      rw [QuotaMarket.isStable_finsetOfEmbedding_iff hm hacc f]
      intro i w hne hlt
      refine ⟨w, rfl, ?_⟩
      simp only [alphaNotSeqWitness3x3_def, QuotaMarket.ofMeanMatrices_prefM,
        QuotaMarket.ofMeanMatrices_prefW, Preference.ofRealScore_lt_some,
        Preference.ofRealScore_le_some, f, Function.Embedding.refl_apply] at hlt ⊢
      fin_cases i <;> fin_cases w <;> simp at hne hlt ⊢ <;> norm_num at hlt
    have hαf : alphaNotSeqWitness3x3.HasAlphaConditionFor f := by
      rw [QuotaMarket.hasAlphaConditionFor_def]
      let e3 : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := Fin.castOrderIso (by simp) |>.toEquiv
      let rot : Fin 3 ≃ Fin 3 :=
        ⟨fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 0,
         fun i ↦ if i = 0 then 2 else if i = 1 then 0 else 1,
         fun i ↦ by fin_cases i <;> rfl,
         fun i ↦ by fin_cases i <;> rfl⟩
      let eM₂ : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := e3.trans rot
      refine ⟨⟨e3, e3, fun _ ↦ rfl, fun i j hij ↦ ?_⟩, ⟨eM₂, fun i j hij ↦ ?_⟩⟩
      · have hij' : (e3 i).val < (e3 j).val := hij
        generalize e3 i = a, e3 j = b at hij' ⊢
        simp only [alphaNotSeqWitness3x3_def, QuotaMarket.ofMeanMatrices_prefM,
          Preference.ofRealScore_lt_some, f, Function.Embedding.refl_apply]
        fin_cases a <;> fin_cases b <;> (try exact absurd hij' (by decide)) <;> norm_num
      · have hij' : (e3 i).val < (e3 j).val := hij
        change (alphaNotSeqWitness3x3.prefW (f (rot (e3 i)))).lt
          (some (rot (e3 j))) (some (rot (e3 i)))
        generalize e3 i = a, e3 j = b at hij' ⊢
        simp only [alphaNotSeqWitness3x3_def, QuotaMarket.ofMeanMatrices_prefW,
          Preference.ofRealScore_lt_some, f, Function.Embedding.refl_apply]
        fin_cases a <;> fin_cases b <;> (try exact absurd hij' (by decide)) <;> simp [rot]
    exact ⟨f, hstab, hαf⟩
  have huniq : alphaNotSeqWitness3x3.HasUniqueStableMatching :=
    QuotaMarket.hasUniqueStableMatching_of_hasAlphaCondition hm hstrict hacc hα
  have hnotseq : ¬ alphaNotSeqWitness3x3.HasSequentialPreference := by
    intro hseq
    obtain ⟨hcard, eM, eW, hprefM, hprefW⟩ := (QuotaMarket.hasSequentialPreference_def _).mp hseq
    let i0 : Fin (Fintype.card (Fin 3)) := ⟨0, by simp⟩
    let m0 : Fin 3 := eM i0
    let w0 : Fin 3 := eW ⟨0, lt_of_lt_of_le i0.isLt hcard⟩
    have hm_best : ∀ w : Fin 3, w ≠ w0 →
        (alphaNotSeqWitness3x3.prefM m0).lt (some w) (some w0) := by
      intro w hw
      have hpos : i0.val < (eW.symm w).val := by
        by_contra hle
        have hval0 : (eW.symm w).val = 0 := by
          change ¬ (0 < (eW.symm w).val) at hle
          omega
        have heq0 : eW.symm w = ⟨0, lt_of_lt_of_le i0.isLt hcard⟩ := Fin.ext hval0
        exact hw ((eW.apply_symm_apply w).symm.trans (congrArg eW heq0))
      have h := hprefM i0 (eW.symm w) hpos
      simpa [m0, w0, i0] using h
    have hw_best : ∀ m : Fin 3, m ≠ m0 →
        (alphaNotSeqWitness3x3.prefW w0).lt (some m) (some m0) := by
      intro m hm_ne
      have hpos : i0.val < (eM.symm m).val := by
        by_contra hle
        have hval0 : (eM.symm m).val = 0 := by
          change ¬ (0 < (eM.symm m).val) at hle
          omega
        have heq0 : eM.symm m = i0 := Fin.ext hval0
        exact hm_ne ((eM.apply_symm_apply m).symm.trans (congrArg eM heq0))
      have h := hprefW i0 (eM.symm m) hpos
      simpa [m0, w0, i0] using h
    revert hm_best hw_best
    generalize m0 = m0'
    generalize w0 = w0'
    intro hm_best hw_best
    fin_cases m0' <;> fin_cases w0'
    · have h := hw_best 2 (by decide)
      simp [alphaNotSeqWitness3x3_def] at h
    · have h := hm_best 0 (by decide)
      simp [alphaNotSeqWitness3x3_def] at h
    · have h := hm_best 0 (by decide)
      simp [alphaNotSeqWitness3x3_def] at h
      norm_num at h
    · have h := hw_best 2 (by decide)
      simp [alphaNotSeqWitness3x3_def] at h
      norm_num at h
    · have h := hm_best 0 (by decide)
      simp [alphaNotSeqWitness3x3_def] at h
    · have h := hm_best 0 (by decide)
      simp [alphaNotSeqWitness3x3_def] at h
      norm_num at h
    · have h := hm_best 1 (by decide)
      simp [alphaNotSeqWitness3x3_def] at h
      norm_num at h
    · have h := hw_best 1 (by decide)
      simp [alphaNotSeqWitness3x3_def] at h
    · have h := hm_best 1 (by decide)
      simp [alphaNotSeqWitness3x3_def] at h
  exact ⟨hm, hacc, hstrict, hα, huniq, hnotseq⟩

/-- Concrete `2 × 3` unbalanced strict acceptable-complete marriage market satisfying Karpov's
α-condition and admitting a unique stable matching while leaving one receiver unmatched. -/
def alphaUnbalancedWitness2x3 : QuotaMarket (Fin 2) (Fin 3) :=
  uniqueWitness2x3

/-- Definitional unfolding of `alphaUnbalancedWitness2x3`. -/
theorem alphaUnbalancedWitness2x3_def :
    alphaUnbalancedWitness2x3 = uniqueWitness2x3 := by
  rfl

/-- `alphaUnbalancedWitness2x3` is an unbalanced strict acceptable-complete marriage market
satisfying Karpov's α-condition and admitting a unique stable matching. -/
theorem alphaUnbalancedWitness2x3_properties :
    alphaUnbalancedWitness2x3.IsMarriage ∧
    alphaUnbalancedWitness2x3.IsAcceptableComplete ∧
    alphaUnbalancedWitness2x3.IsStrict ∧
    alphaUnbalancedWitness2x3.HasAlphaCondition ∧
    alphaUnbalancedWitness2x3.HasUniqueStableMatching := by
  rw [alphaUnbalancedWitness2x3_def]
  obtain ⟨hm, hacc, hstrict, hseq, huniq⟩ := uniqueWitness2x3_properties
  exact ⟨hm, hacc, hstrict, hseq.hasAlphaCondition hm hacc, huniq⟩

end AlphaWitnesses

end PaperLib.MatchingMarket
