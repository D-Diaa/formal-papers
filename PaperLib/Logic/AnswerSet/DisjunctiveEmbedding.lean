module

public import PaperLib.Logic.AnswerSet.Defs
public import PaperLib.Logic.AnswerSet.Normal

/-!
# Semantic Embedding of Normal ASP into Disjunctive ASP

This module constructs the canonical semantic embedding from list-bodied normal logic programs
(`AnswerSet.Normal.Program`) into finite-set disjunctive logic programs (`AnswerSet.Program`)
whenever the ground atom type has decidable equality, and proves preservation of satisfaction,
classical models, Gelfond--Lifschitz reducts, normality, head-cycle freeness, and stable models
(answer sets).

## Main declarations

- `AnswerSet.Normal.Head.toFinset`: embeds a normal rule head (`⊥` or atom) as a `Finset α` of
  cardinality at most `1`.
- `AnswerSet.Normal.Rule.toDisjunctive`: embeds a normal rule `(head, posBody, negBody)` into a
  disjunctive rule `AnswerSet.Rule α`.
- `AnswerSet.Normal.toDisjunctive`: embeds a normal program `Program α` into a disjunctive program
  `AnswerSet.Program α`.
- `AnswerSet.Normal.isNormal_toDisjunctive`, `AnswerSet.Normal.isHeadCycleFree_toDisjunctive`,
  `AnswerSet.Normal.Rule.satisfies_toDisjunctive_iff`,
  `AnswerSet.Normal.isModel_toDisjunctive_iff`, `AnswerSet.Normal.reduct_toDisjunctive`,
  `AnswerSet.Normal.isAnswerSet_toDisjunctive_iff`,
  `AnswerSet.Normal.answerSets_toDisjunctive`: full syntactic and semantic equivalence between
  normal stable models and disjunctive answer sets on the embedded image.
-/

public section

namespace AnswerSet.Normal

universe u v

section HeadAndRuleEmbedding

/-- Embeds a normal rule head (`⊥` or `atom a`) as a `Finset α` (`∅` or `{a}`). -/
@[expose]
def Head.toFinset {α : Type u} : Head α → Finset α
  | .bot => ∅
  | .atom a => {a}

/-- Definitional unfolding of `Head.toFinset` on `Head.bot`. -/
@[simp, grind =]
lemma Head.toFinset_bot {α : Type u} : (Head.bot : Head α).toFinset = ∅ := rfl

/-- Definitional unfolding of `Head.toFinset` on `Head.atom a`. -/
@[simp, grind =]
lemma Head.toFinset_atom {α : Type u} (a : α) : (Head.atom a).toFinset = {a} := rfl

/-- Membership characterization for `Head.toFinset`. -/
@[simp, grind =]
lemma Head.mem_toFinset_iff {α : Type u} (h : Head α) (a : α) :
    a ∈ h.toFinset ↔ h = .atom a := by
  cases h with
  | bot => simp
  | atom b => simp [eq_comm]

/-- Every embedded normal head has cardinality at most `1`. -/
lemma Head.toFinset_card_le_one {α : Type u} (h : Head α) : h.toFinset.card ≤ 1 := by
  cases h with
  | bot => simp
  | atom a => simp

/-- Mapping commutes with `Head.toFinset`. -/
@[simp, grind =]
lemma Head.toFinset_map {α : Type u} {β : Type v} [DecidableEq β] (f : α → β) (h : Head α) :
    (h.map f).toFinset = h.toFinset.image f := by
  cases h with
  | bot => simp
  | atom a => simp

/-- Embeds a normal ASP rule `(head, posBody, negBody)` into a propositional disjunctive rule
`AnswerSet.Rule α`. -/
@[expose]
def Rule.toDisjunctive {α : Type u} [DecidableEq α] (r : Rule α) : AnswerSet.Rule α where
  head := r.head.toFinset
  posBody := r.posBody.toFinset
  negBody := r.negBody.toFinset

/-- Definitional unfolding of `Rule.toDisjunctive`. -/
lemma Rule.toDisjunctive_def {α : Type u} [DecidableEq α] (r : Rule α) :
    r.toDisjunctive = ⟨r.head.toFinset, r.posBody.toFinset, r.negBody.toFinset⟩ := rfl

/-- Head of `r.toDisjunctive`. -/
@[simp, grind =]
lemma Rule.toDisjunctive_head {α : Type u} [DecidableEq α] (r : Rule α) :
    r.toDisjunctive.head = r.head.toFinset := rfl

/-- Positive body of `r.toDisjunctive`. -/
@[simp, grind =]
lemma Rule.toDisjunctive_posBody {α : Type u} [DecidableEq α] (r : Rule α) :
    r.toDisjunctive.posBody = r.posBody.toFinset := rfl

/-- Negative body of `r.toDisjunctive`. -/
@[simp, grind =]
lemma Rule.toDisjunctive_negBody {α : Type u} [DecidableEq α] (r : Rule α) :
    r.toDisjunctive.negBody = r.negBody.toFinset := rfl

/-- Every embedded normal rule is normal in the disjunctive ASP sense (`head.card ≤ 1`). -/
lemma Rule.isNormal_toDisjunctive {α : Type u} [DecidableEq α] (r : Rule α) :
    r.toDisjunctive.IsNormal := by
  rw [AnswerSet.Rule.isNormal_iff, Rule.toDisjunctive_head]
  exact r.head.toFinset_card_le_one

/-- `r.toDisjunctive` is positive in the disjunctive sense iff `r` is positive. -/
lemma Rule.isPositive_toDisjunctive_iff {α : Type u} [DecidableEq α] (r : Rule α) :
    r.toDisjunctive.IsPositive ↔ r.isPositive := by
  simp [AnswerSet.Rule.isPositive_iff, Rule.isPositive_iff]

/-- `r.toDisjunctive` is a fact in the disjunctive sense iff `r` is a normal fact. -/
lemma Rule.isFact_toDisjunctive_iff {α : Type u} [DecidableEq α] (r : Rule α) :
    r.toDisjunctive.IsFact ↔ r.isFact := by
  simp [AnswerSet.Rule.isFact_iff, Rule.isFact_iff]

/-- Rule-level reduct commutes with `Rule.toDisjunctive`. -/
lemma Rule.toDisjunctive_reduct {α : Type u} [DecidableEq α] (r : Rule α) :
    (⟨r.head, r.posBody, []⟩ : Rule α).toDisjunctive = r.toDisjunctive.reduct := by
  ext a
  · simp
  · simp
  · simp

/-- Classical satisfaction is preserved and reflected by `Rule.toDisjunctive`. -/
theorem Rule.satisfies_toDisjunctive_iff {α : Type u} [DecidableEq α] (r : Rule α) (I : Set α) :
    r.toDisjunctive.Satisfies I ↔ r.Satisfies I := by
  rw [AnswerSet.Rule.satisfies_iff_forall, Rule.satisfies_iff]
  simp only [Rule.toDisjunctive_posBody, Rule.toDisjunctive_negBody, Rule.toDisjunctive_head,
    List.mem_toFinset, Head.mem_toFinset_iff]

end HeadAndRuleEmbedding

section ProgramEmbedding

/-- Embeds a normal ASP program `P : Program α` into a disjunctive ASP program
`AnswerSet.Program α` via rulewise `Rule.toDisjunctive`. -/
@[expose]
def toDisjunctive {α : Type u} [DecidableEq α] (P : Program α) : AnswerSet.Program α :=
  ⟨Rule.toDisjunctive '' P⟩

/-- Definitional unfolding of `toDisjunctive`. -/
lemma toDisjunctive_def {α : Type u} [DecidableEq α] (P : Program α) :
    toDisjunctive P = ⟨Rule.toDisjunctive '' P⟩ := rfl

/-- Membership characterization for `(toDisjunctive P).rules`. -/
lemma mem_toDisjunctive_iff {α : Type u} [DecidableEq α] (P : Program α)
    (dr : AnswerSet.Rule α) :
    dr ∈ (toDisjunctive P).rules ↔ ∃ r ∈ P, r.toDisjunctive = dr := by
  rw [toDisjunctive_def, Set.mem_image]

/-- Embedding the empty normal program yields the empty disjunctive program. -/
@[simp]
lemma toDisjunctive_empty {α : Type u} [DecidableEq α] :
    toDisjunctive (∅ : Program α) = ⟨∅⟩ := by
  ext dr
  simp [mem_toDisjunctive_iff]

/-- Program embedding distributes over program union. -/
lemma toDisjunctive_union {α : Type u} [DecidableEq α] (P Q : Program α) :
    toDisjunctive (P ∪ Q) = ⟨(toDisjunctive P).rules ∪ (toDisjunctive Q).rules⟩ := by
  ext dr
  simp only [mem_toDisjunctive_iff, Set.mem_union]
  constructor
  · rintro ⟨r, hr | hr, rfl⟩
    · exact Or.inl ⟨r, hr, rfl⟩
    · exact Or.inr ⟨r, hr, rfl⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨r, Or.inl hr, rfl⟩
    · exact ⟨r, Or.inr hr, rfl⟩

/-- Every embedded normal program is normal in the disjunctive ASP sense. -/
theorem isNormal_toDisjunctive {α : Type u} [DecidableEq α] (P : Program α) :
    (toDisjunctive P).IsNormal := by
  rintro dr hdr
  rw [mem_toDisjunctive_iff] at hdr
  obtain ⟨r, _, rfl⟩ := hdr
  exact r.isNormal_toDisjunctive

/-- Every embedded normal program is head-cycle-free. -/
theorem isHeadCycleFree_toDisjunctive {α : Type u} [DecidableEq α] (P : Program α) :
    (toDisjunctive P).IsHeadCycleFree :=
  (isNormal_toDisjunctive P).isHeadCycleFree

/-- Classical modelhood is preserved and reflected by `toDisjunctive`. -/
theorem isModel_toDisjunctive_iff {α : Type u} [DecidableEq α] (P : Program α) (I : Set α) :
    (toDisjunctive P).IsModel I ↔ IsModel P I := by
  rw [AnswerSet.Program.isModel_iff, isModel_iff]
  constructor
  · intro h r hr
    exact (Rule.satisfies_toDisjunctive_iff r I).mp
      (h r.toDisjunctive ((mem_toDisjunctive_iff P r.toDisjunctive).mpr ⟨r, hr, rfl⟩))
  · intro h dr hdr
    rw [mem_toDisjunctive_iff] at hdr
    obtain ⟨r, hr, rfl⟩ := hdr
    exact (Rule.satisfies_toDisjunctive_iff r I).mpr (h r hr)

/-- The Gelfond--Lifschitz reduct commutes with `toDisjunctive`. -/
theorem reduct_toDisjunctive {α : Type u} [DecidableEq α] (P : Program α) (I : Set α) :
    (toDisjunctive P).reduct I = toDisjunctive (reduct P I) := by
  ext dr
  rw [AnswerSet.Program.mem_reduct_iff, mem_toDisjunctive_iff]
  constructor
  · rintro ⟨dr₀, hdr₀, hdisj, rfl⟩
    rw [mem_toDisjunctive_iff] at hdr₀
    obtain ⟨r, hrP, rfl⟩ := hdr₀
    have hneg : ∀ b ∈ r.negBody, b ∉ I := by
      intro b hb hbI
      exact Set.disjoint_left.mp hdisj
        (Finset.mem_coe.mpr (Rule.toDisjunctive_negBody r ▸ List.mem_toFinset.mpr hb)) hbI
    exact ⟨⟨r.head, r.posBody, []⟩, ⟨r, hrP, hneg, rfl⟩, r.toDisjunctive_reduct⟩
  · rintro ⟨r', hr', rfl⟩
    rw [mem_reduct_iff] at hr'
    obtain ⟨r, hrP, hneg, rfl⟩ := hr'
    have hdisj : Disjoint (r.toDisjunctive.negBody : Set α) I := by
      rw [Set.disjoint_left]
      intro b hb
      rw [Finset.mem_coe, Rule.toDisjunctive_negBody, List.mem_toFinset] at hb
      exact hneg b hb
    exact ⟨r.toDisjunctive, (mem_toDisjunctive_iff P r.toDisjunctive).mpr ⟨r, hrP, rfl⟩,
      hdisj, r.toDisjunctive_reduct.symm⟩

/-- Disjunctive answer sets of `toDisjunctive P` coincide with normal stable models of `P`. -/
theorem isAnswerSet_toDisjunctive_iff {α : Type u} [DecidableEq α] (P : Program α) (I : Set α) :
    (toDisjunctive P).IsAnswerSet I ↔ IsStableModel P I := by
  rw [AnswerSet.Program.isAnswerSet_iff_minimal_reduct, isStableModel_iff,
    reduct_toDisjunctive, isModel_toDisjunctive_iff]
  constructor
  · rintro ⟨hI, hmin⟩
    refine ⟨hI, fun J hJI hJ ↦ ?_⟩
    by_contra hne
    exact hmin J (ssubset_iff_subset_ne.mpr ⟨hJI, hne⟩)
      ((isModel_toDisjunctive_iff (reduct P I) J).mpr hJ)
  · rintro ⟨hI, hmin⟩
    refine ⟨hI, fun J hss hJ ↦ ?_⟩
    exact hss.ne (hmin J hss.subset ((isModel_toDisjunctive_iff (reduct P I) J).mp hJ))

/-- Set-level answer-set preservation: `(toDisjunctive P).answerSets = answerSets P`. -/
theorem answerSets_toDisjunctive {α : Type u} [DecidableEq α] (P : Program α) :
    (toDisjunctive P).answerSets = answerSets P := by
  ext I
  rw [AnswerSet.Program.mem_answerSets_iff, mem_answerSets_iff]
  exact isAnswerSet_toDisjunctive_iff P I

end ProgramEmbedding

end AnswerSet.Normal
