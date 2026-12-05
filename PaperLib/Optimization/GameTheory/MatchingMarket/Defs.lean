module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Multiset.Sort
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FinCases

/-!
# Matching Markets: Preferences, Quotas, Stability, and Sorted Partner Lists

Foundational API for two-sided matching markets with quotas (`QuotaMarket`), complete-preorder
preferences (`Preference`) over `Option β` (`none` for unmatched, `some b` for a partner),
polymorphic linear-order score and lexicographic constructors, partner projections, quota
feasibility, filled multisets, blocking pairs, individual rationality, stability (`IsStable`,
`IsUnstableUnified`), refinement stability, side transposition (`swap`), college-admission and
marriage specializations, multiset matching equivalence, sorted partner lists, and a `2 × 2` strict
marriage witness.

## Main declarations

- `PaperLib.MatchingMarket.Preference` (`lt`, `indiff`, `IsStrict`, `Acceptable`,
  `PrefersOverSet`, `Refines`, `ofScore`, `isStrict_ofScore_iff`, `lexRefine`, `tieBreak`,
  `comap`).
- `PaperLib.MatchingMarket.partnersM`, `PaperLib.MatchingMarket.partnersW`,
  `sum_card_partnersM_eq`, `sum_card_partnersW_eq`.
- `PaperLib.MatchingMarket.QuotaMarket` (`IsFeasible`, `filledM`, `filledW`, `IsBlockingPair`,
  `IsIndividuallyRational`, `IsStable`, `IsUnstableUnified`, `isStable_iff_not_isUnstableUnified`,
  `not_isUnstableUnified_iff`, `IsStable.acceptable_of_mem`, `Refines`, `IsStable.of_refines`,
  `swap`, `isStable_swap_iff`, `isFeasible_swap_iff`, `IsCollegeAdmission`, `IsMarriage`,
  `IsStrict`).
- `PaperLib.MatchingMarket.partnersMultisetM`, `PaperLib.MatchingMarket.partnersMultisetW`,
  `QuotaMarket.IsFeasibleMultiset`, `QuotaMarket.filledMultisetM`, `QuotaMarket.filledMultisetW`,
  `QuotaMarket.IsStableMultiset`, `QuotaMarket.isFeasibleMultiset_val_iff`,
  `QuotaMarket.isStableMultiset_val_iff_of_isCollegeAdmission`.
- `QuotaMarket.sortedPartnersM`, `QuotaMarket.sortedPartnersW`,
  `QuotaMarket.sortedPartnersM_get_le`, `QuotaMarket.sortedPartnersM_strict_lt`, `witnessMarket`,
  `witnessMatching`, `witnessMarket_properties`.
-/

public section

namespace PaperLib.MatchingMarket

section Preference

/-- A complete preorder on `Option β` (`p.le a b` means `b` is at least as preferred as `a`,
with `none` representing remaining unmatched). -/
@[ext] structure Preference (β : Type*) where
  /-- Weak preference relation as a set of pairs: `(a, b) ∈ rel` means `b` is at least as
  preferred as `a`. -/
  rel : Set (Option β × Option β)
  /-- Reflexivity of weak preference. -/
  refl : ∀ a, (a, a) ∈ rel
  /-- Transitivity of weak preference. -/
  trans : ∀ {a b c}, (a, b) ∈ rel → (b, c) ∈ rel → (a, c) ∈ rel
  /-- Completeness (totality) of weak preference. -/
  total : ∀ a b, (a, b) ∈ rel ∨ (b, a) ∈ rel

namespace Preference

variable {β γ : Type*}

section WithPref
variable (p : Preference β)

/-- Weak preference relation: `p.le a b` means `b` is at least as preferred as `a`. -/
@[expose] def le (a b : Option β) : Prop := (a, b) ∈ p.rel

/-- Strict preference: `p.lt a b` means `b` is strictly preferred to `a`. -/
@[expose] def lt (a b : Option β) : Prop := p.le a b ∧ ¬ p.le b a

/-- Indifference: `p.indiff a b` means `a` and `b` are equally preferred under `p`. -/
@[expose] def indiff (a b : Option β) : Prop := p.le a b ∧ p.le b a

/-- A preference relation is strict if no two distinct options are indifferent. -/
@[expose] def IsStrict : Prop := ∀ ⦃a b⦄, p.le a b → p.le b a → a = b

/-- An option `some b` is acceptable under `p` if it is strictly preferred to `none`. -/
@[expose] def Acceptable (b : β) : Prop := p.lt none (some b)

/-- `p.PrefersOverSet a K` holds when `a` is strictly preferred to at least one element of `K`. -/
@[expose] def PrefersOverSet (a : Option β) (K : Multiset (Option β)) : Prop :=
  ∃ τ ∈ K, p.lt τ a

/-- Reflexivity of weak preference. -/
@[simp] theorem le_refl (a : Option β) : p.le a a := p.refl a

/-- Transitivity of weak preference. -/
theorem le_trans {a b c : Option β} : p.le a b → p.le b c → p.le a c := p.trans

/-- Completeness of weak preference. -/
theorem le_total (a b : Option β) : p.le a b ∨ p.le b a := p.total a b

/-- Characterization of strict preference in terms of weak preference. -/
theorem lt_def (a b : Option β) : p.lt a b ↔ p.le a b ∧ ¬ p.le b a := Iff.rfl

/-- Irreflexivity of strict preference. -/
@[simp] theorem lt_irrefl (a : Option β) : ¬ p.lt a a := fun h ↦ h.2 (p.refl a)

/-- Asymmetry of strict preference. -/
theorem lt_asymm {a b : Option β} (hab : p.lt a b) : ¬ p.lt b a := fun hba ↦ hab.2 hba.1

/-- Transitivity of strict preference. -/
theorem lt_trans {a b c : Option β} (hab : p.lt a b) (hbc : p.lt b c) : p.lt a c :=
  ⟨p.trans hab.1 hbc.1, fun hca ↦ hab.2 (p.trans hbc.1 hca)⟩

/-- Negation of strict preference is weak preference in the opposite direction. -/
@[simp] theorem not_lt_iff_le (a b : Option β) : ¬ p.lt a b ↔ p.le b a := ⟨fun h
    ↦ (p.total a b).elim (fun hab ↦ by_contra fun hnba ↦ h ⟨hab, hnba⟩) id, fun hba hab ↦ hab.2 hba⟩

/-- Mixed transitivity: strict followed by weak implies strict. -/
theorem lt_of_lt_of_le {a b c : Option β} (hab : p.lt a b) (hbc : p.le b c) : p.lt a c :=
  ⟨p.trans hab.1 hbc, fun hca ↦ hab.2 (p.trans hbc hca)⟩

/-- Mixed transitivity: weak followed by strict implies strict. -/
theorem lt_of_le_of_lt {a b c : Option β} (hab : p.le a b) (hbc : p.lt b c) : p.lt a c :=
  ⟨p.trans hab hbc.1, fun hca ↦ hbc.2 (p.trans hca hab)⟩

/-- Characterization of indifference in terms of weak preference. -/
theorem indiff_def (a b : Option β) : p.indiff a b ↔ p.le a b ∧ p.le b a := Iff.rfl

/-- Reflexivity of indifference. -/
@[simp] theorem indiff_refl (a : Option β) : p.indiff a a := ⟨p.refl a, p.refl a⟩

/-- Symmetry of indifference. -/
theorem indiff_symm {a b : Option β} : p.indiff a b ↔ p.indiff b a := and_comm

/-- Transitivity of indifference. -/
theorem indiff_trans {a b c : Option β} (hab : p.indiff a b) (hbc : p.indiff b c) :
    p.indiff a c := ⟨p.trans hab.1 hbc.1, p.trans hbc.2 hab.2⟩

/-- Characterization of strictness of a preference relation. -/
theorem isStrict_def : p.IsStrict ↔ ∀ ⦃a b⦄, p.le a b → p.le b a → a = b := Iff.rfl

/-- Characterization of acceptability. -/
theorem acceptable_def (b : β) : p.Acceptable b ↔ p.lt none (some b) := Iff.rfl

/-- Characterization of `PrefersOverSet`. -/
theorem prefersOverSet_def (a : Option β) (K : Multiset (Option β)) :
    p.PrefersOverSet a K ↔ ∃ τ ∈ K, p.lt τ a := Iff.rfl

/-- No option is strictly preferred over the empty multiset. -/
@[simp] theorem prefersOverSet_zero (a : Option β) : ¬ p.PrefersOverSet a 0 := by
  simp [prefersOverSet_def]

/-- `PrefersOverSet` on a cons multiset. -/
@[simp] theorem prefersOverSet_cons (a τ : Option β) (K : Multiset (Option β)) :
    p.PrefersOverSet a (τ ::ₘ K) ↔ p.lt τ a ∨ p.PrefersOverSet a K := by simp [prefersOverSet_def]

/-- `PrefersOverSet` on a sum of multisets. -/
@[simp] theorem prefersOverSet_add (a : Option β) (K₁ K₂ : Multiset (Option β)) :
    p.PrefersOverSet a (K₁ + K₂) ↔ p.PrefersOverSet a K₁ ∨ p.PrefersOverSet a K₂ := by
  simp only [prefersOverSet_def, Multiset.mem_add, or_and_right, exists_or]

/-- `PrefersOverSet` on a replicated multiset. -/
@[simp] theorem prefersOverSet_replicate (a τ : Option β) (n : ℕ) :
    p.PrefersOverSet a (Multiset.replicate n τ) ↔ n ≠ 0 ∧ p.lt τ a := by
  simp only [prefersOverSet_def, Multiset.mem_replicate]
  exact ⟨fun ⟨_, ⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2 ▸ h3⟩, fun ⟨h1, h2⟩ ↦ ⟨τ, ⟨h1, rfl⟩, h2⟩⟩

end WithPref

/-- `p.Refines q` means `p` refines `q`, i.e., `p` preserves every strict preference of `q`. -/
@[expose] def Refines (p q : Preference β) : Prop := ∀ ⦃a b⦄, q.lt a b → p.lt a b

/-- Under a strict preference relation, strict preference is weak preference plus inequality. -/
theorem IsStrict.lt_iff_le_and_ne {p : Preference β} (hp : p.IsStrict) {a b : Option β} :
    p.lt a b ↔ p.le a b ∧ a ≠ b :=
  ⟨fun h ↦ ⟨h.1, fun heq ↦ h.2 (heq ▸ p.refl a)⟩, fun h ↦ ⟨h.1, fun hba ↦ h.2 (hp h.1 hba)⟩⟩

/-- Under a strict preference relation, indifferent options are equal. -/
theorem IsStrict.eq_of_indiff {p : Preference β} (hp : p.IsStrict) {a b : Option β}
    (h : p.indiff a b) : a = b := hp h.1 h.2

/-- Characterization of preference refinement. -/
theorem refines_def (p q : Preference β) : p.Refines q ↔ ∀ ⦃a b⦄, q.lt a b → p.lt a b := Iff.rfl

/-- Reflexivity of preference refinement. -/
theorem Refines.refl (p : Preference β) : p.Refines p := fun _ _ h ↦ h

/-- Transitivity of preference refinement. -/
theorem Refines.trans {p q r : Preference β} (hpq : p.Refines q) (hqr : q.Refines r) :
    p.Refines r := fun _ _ h ↦ hpq (hqr h)

/-- Preference refinement preserves `PrefersOverSet`. -/
theorem Refines.prefersOverSet {p q : Preference β} (hpq : p.Refines q)
    {a : Option β} {K : Multiset (Option β)} (h : q.PrefersOverSet a K) :
    p.PrefersOverSet a K := let ⟨τ, hτ, hlt⟩ := h; ⟨τ, hτ, hpq hlt⟩

/-- Construct a preference relation on `Option β` by pulling back a linear order `α` along a
score function `score : Option β → α`. -/
@[expose] def ofScore {β α : Type*} [LinearOrder α] (score : Option β → α) : Preference β :=
  ⟨{ x | score x.1 ≤ score x.2 }, fun _ ↦ Set.mem_ofPred_eq.mpr le_rfl,
    fun hab hbc ↦ Set.mem_ofPred_eq.mpr (_root_.le_trans (Set.mem_ofPred_eq.mp hab)
      (Set.mem_ofPred_eq.mp hbc)),
    fun a b ↦ (_root_.le_total (score a) (score b)).imp Set.mem_ofPred_eq.mpr Set.mem_ofPred_eq.mpr⟩

/-- Weak preference for `ofScore` compares scores with `≤`. -/
@[simp, grind =] theorem ofScore_le {β α : Type*} [LinearOrder α] (score : Option β → α)
    (a b : Option β) : (ofScore score).le a b ↔ score a ≤ score b := Set.mem_ofPred_eq.to_iff

/-- Strict preference for `ofScore` compares scores with `<`. -/
@[simp, grind =] theorem ofScore_lt {β α : Type*} [LinearOrder α] (score : Option β → α)
    (a b : Option β) : (ofScore score).lt a b ↔ score a < score b := by
  rw [lt_def, ofScore_le, ofScore_le, lt_iff_le_not_ge]

/-- Decidability of weak preference for `Preference.ofScore`. -/
instance instDecidableRelOfScore {β α : Type*} [LinearOrder α] [DecidableLE α]
    (score : Option β → α) : DecidableRel (ofScore score).le :=
  fun a b ↦ decidable_of_iff (score a ≤ score b) (ofScore_le score a b).symm

/-- A score-induced preference `ofScore score` is strict if and only if `score` is injective. -/
theorem isStrict_ofScore_iff {β α : Type*} [LinearOrder α] (score : Option β → α) :
    (ofScore score).IsStrict ↔ Function.Injective score :=
  ⟨fun h _ _ heq ↦ h ((ofScore_le score _ _).mpr heq.le) ((ofScore_le score _ _).mpr heq.symm.le),
    fun hinj _ _ hab hba ↦
      hinj (le_antisymm ((ofScore_le score _ _).mp hab) ((ofScore_le score _ _).mp hba))⟩

/-- Lexicographic refinement of `base` by a tie-breaking preference `tie`. -/
def lexRefine {β : Type*} (base tie : Preference β) : Preference β where
  rel := { x | base.lt x.1 x.2 ∨ (base.indiff x.1 x.2 ∧ tie.le x.1 x.2) }
  refl a := Set.mem_ofPred_eq.to_iff.mpr (Or.inr ⟨base.indiff_refl a, tie.refl a⟩)
  trans {a b c} hab hbc := Set.mem_ofPred_eq.to_iff.mpr <|
    match Set.mem_ofPred_eq.mp hab, Set.mem_ofPred_eq.mp hbc with
    | Or.inl h1, Or.inl h2 => Or.inl (base.lt_trans h1 h2)
    | Or.inl h1, Or.inr h2 => Or.inl (base.lt_of_lt_of_le h1 h2.1.1)
    | Or.inr h1, Or.inl h2 => Or.inl (base.lt_of_le_of_lt h1.1.1 h2)
    | Or.inr h1, Or.inr h2 => Or.inr ⟨base.indiff_trans h1.1 h2.1, tie.trans h1.2 h2.2⟩
  total a b := by
    by_cases h1 : base.le a b <;> by_cases h2 : base.le b a
    · exact (tie.total a b).elim (fun h ↦ Or.inl (Set.mem_ofPred_eq.mpr (Or.inr ⟨⟨h1, h2⟩, h⟩)))
        (fun h ↦ Or.inr (Set.mem_ofPred_eq.mpr (Or.inr ⟨⟨h2, h1⟩, h⟩)))
    · exact Or.inl (Set.mem_ofPred_eq.mpr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Set.mem_ofPred_eq.mpr (Or.inl ⟨h2, h1⟩))
    · exact (base.total a b).elim (fun h ↦ absurd h h1) (fun h ↦ absurd h h2)

/-- Weak preference for `lexRefine`. -/
@[simp, grind =] theorem lexRefine_le {β : Type*} (base tie : Preference β) (a b : Option β) :
    (lexRefine base tie).le a b ↔ base.lt a b ∨ (base.indiff a b ∧ tie.le a b) :=
  Set.mem_ofPred_eq.to_iff

/-- Decidability of weak preference for `Preference.lexRefine`. -/
instance instDecidableRelLexRefine {β : Type*} (base tie : Preference β)
    [DecidableRel base.le] [DecidableRel tie.le] :
    DecidableRel (lexRefine base tie).le :=
  fun a b ↦ decidable_of_iff
    ((base.le a b ∧ ¬ base.le b a) ∨ ((base.le a b ∧ base.le b a) ∧ tie.le a b))
    (lexRefine_le base tie a b).symm

/-- Strict preference for `lexRefine`. -/
@[simp, grind =] theorem lexRefine_lt {β : Type*} (base tie : Preference β) (a b : Option β) :
    (lexRefine base tie).lt a b ↔ base.lt a b ∨ (base.indiff a b ∧ tie.lt a b) := by
  simp only [lt_def, lexRefine_le, indiff_def]; tauto

/-- Lexicographic refinement refines the base preference. -/
theorem lexRefine_refines {β : Type*} (base tie : Preference β) :
    (lexRefine base tie).Refines base := fun _ _ hab ↦ (lexRefine_lt base tie _ _).mpr (Or.inl hab)

/-- Lexicographic refinement with a strict tie-breaker is strict. -/
theorem IsStrict.lexRefine {β : Type*} {base tie : Preference β} (htie : tie.IsStrict) :
    (base.lexRefine tie).IsStrict := fun a b hab hba ↦ by
  rcases (lexRefine_le base tie a b).mp hab with hab | ⟨hab, htab⟩ <;>
    rcases (lexRefine_le base tie b a).mp hba with hba | ⟨hba, htba⟩
  · exact absurd hba (base.lt_asymm hab)
  · exact absurd hba.1 hab.2
  · exact absurd hab.1 hba.2
  · exact htie htab htba

/-- Weak preference in `base.lexRefine tie` implies weak preference in `base`. -/
theorem le_of_lexRefine_le {β : Type*} {base tie : Preference β} {a b : Option β} (h :
    (base.lexRefine tie).le a b) : base.le a b :=
  ((lexRefine_le base tie a b).mp h).elim (fun hlt ↦ hlt.1) (fun hind ↦ hind.1.1)

/-- Canonical strict refinement of `p` via `WellOrderingRel`. -/
noncomputable def tieBreak (p : Preference β) : Preference β := by
  classical
  exact p.lexRefine (@ofScore β (Option β) (linearOrderOfSTO WellOrderingRel) id)

/-- `p.tieBreak` is strict. -/
theorem isStrict_tieBreak (p : Preference β) : p.tieBreak.IsStrict := by
  classical
  exact ((@isStrict_ofScore_iff β (Option β) (linearOrderOfSTO WellOrderingRel) id).mpr
    Function.injective_id).lexRefine

/-- Weak preference in `p.tieBreak` implies weak preference in `p`. -/
theorem le_of_tieBreak_le {p : Preference β} {a b : Option β} (h : p.tieBreak.le a b) :
    p.le a b := le_of_lexRefine_le h

/-- `p.tieBreak` refines `p`. -/
theorem tieBreak_refines (p : Preference β) : p.tieBreak.Refines p := by
  classical exact lexRefine_refines _ _

/-- Pull back a preference relation along a map `f : Option β → Option γ`. -/
def comap {β γ : Type*} (p : Preference γ) (f : Option β → Option γ) : Preference β :=
  ⟨{ x | p.le (f x.1) (f x.2) }, fun a ↦ Set.mem_ofPred_eq.mpr (p.refl (f a)),
    fun hab hbc ↦ Set.mem_ofPred_eq.mpr
      (p.trans (Set.mem_ofPred_eq.mp hab) (Set.mem_ofPred_eq.mp hbc)),
    fun a b ↦ (p.total (f a) (f b)).imp Set.mem_ofPred_eq.mpr Set.mem_ofPred_eq.mpr⟩

/-- Weak preference for `comap`. -/
@[simp, grind =] theorem comap_le {β γ : Type*} (p : Preference γ) (f : Option β → Option γ)
    (a b : Option β) : (p.comap f).le a b ↔ p.le (f a) (f b) := Set.mem_ofPred_eq.to_iff

/-- Decidability of weak preference for `Preference.comap`. -/
instance instDecidableRelComap {β γ : Type*} (p : Preference γ) (f : Option β → Option γ)
    [DecidableRel p.le] : DecidableRel (p.comap f).le :=
  fun a b ↦ decidable_of_iff (p.le (f a) (f b)) (comap_le p f a b).symm

/-- Strict preference for `comap`. -/
@[simp, grind =] theorem comap_lt {β γ : Type*} (p : Preference γ) (f : Option β → Option γ)
    (a b : Option β) : (p.comap f).lt a b ↔ p.lt (f a) (f b) := by
  rw [lt_def, lt_def, comap_le, comap_le]

end Preference

end Preference

section Partners

variable {M W : Type*} [DecidableEq M] [DecidableEq W]

/-- The finset of partners in `W` matched to `m : M` under `μ : Finset (M × W)`. -/
def partnersM (μ : Finset (M × W)) (m : M) : Finset W := (μ.filter (fun p ↦ p.1 = m)).image Prod.snd

/-- The finset of partners in `M` matched to `w : W` under `μ : Finset (M × W)`. -/
def partnersW (μ : Finset (M × W)) (w : W) : Finset M := (μ.filter (fun p ↦ p.2 = w)).image Prod.fst

/-- Definitional unfolding of `partnersM`. -/
theorem partnersM_def (μ : Finset (M × W)) (m : M) :
    partnersM μ m = (μ.filter (fun p ↦ p.1 = m)).image Prod.snd := by rfl

/-- Definitional unfolding of `partnersW`. -/
theorem partnersW_def (μ : Finset (M × W)) (w : W) :
    partnersW μ w = (μ.filter (fun p ↦ p.2 = w)).image Prod.fst := by rfl

/-- Membership in `partnersM μ m`. -/
@[simp, grind =] theorem mem_partnersM (μ : Finset (M × W)) (m : M) (w : W) :
    w ∈ partnersM μ m ↔ (m, w) ∈ μ := by simp [partnersM_def]

/-- Membership in `partnersW μ w`. -/
@[simp, grind =] theorem mem_partnersW (μ : Finset (M × W)) (w : W) (m : M) :
    m ∈ partnersW μ w ↔ (m, w) ∈ μ := by simp [partnersW_def]

/-- Symmetry between `partnersW` and `partnersM`. -/
theorem mem_partnersW_iff_mem_partnersM (μ : Finset (M × W)) (m : M) (w : W) :
    m ∈ partnersW μ w ↔ w ∈ partnersM μ m := by rw [mem_partnersW, mem_partnersM]

/-- The empty matching has no partners for any `m : M`. -/
@[simp, grind =] theorem partnersM_empty (m : M) :
    partnersM (∅ : Finset (M × W)) m = ∅ := by ext; simp

/-- The empty matching has no partners for any `w : W`. -/
@[simp, grind =] theorem partnersW_empty (w : W) :
    partnersW (∅ : Finset (M × W)) w = ∅ := by ext; simp

/-- Effect of inserting `(m', w)` on `partnersM μ m`. -/
theorem partnersM_insert (μ : Finset (M × W)) (m m' : M) (w : W) : partnersM (insert (m', w) μ) m =
    if m' = m then insert w (partnersM μ m) else partnersM μ m := by
  ext w'; split_ifs with h
  · subst h; simp [mem_partnersM]
  · simp [mem_partnersM]; tauto

/-- Effect of inserting `(m, w')` on `partnersW μ w`. -/
theorem partnersW_insert (μ : Finset (M × W)) (w w' : W) (m : M) : partnersW (insert (m, w') μ) w =
    if w' = w then insert m (partnersW μ w) else partnersW μ w := by
  ext m'; split_ifs with h
  · subst h; simp [mem_partnersW]
  · simp [mem_partnersW]; tauto

private lemma sum_card_partners_aux {α β γ : Type*} [DecidableEq β] [DecidableEq γ] [Fintype γ]
    (μ : Finset α) (proj : α → γ) (other : α → β)
    (hinj : ∀ p q, proj p = proj q → other p = other q → p = q) :
    ∑ x : γ, ((μ.filter (fun p ↦ proj p = x)).image other).card = μ.card := by
  have hcard : ∀ x : γ, ((μ.filter (fun p ↦ proj p = x)).image other).card =
      (μ.filter (fun p ↦ proj p = x)).card := fun x ↦ Finset.card_image_of_injOn
    fun p hp q hq hpq ↦ by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
      exact hinj p q (hp.2.trans hq.2.symm) hpq
  simp_rw [hcard]; rw [Finset.sum_card_fiberwise_eq_card_filter]; simp

/-- The sum of partner counts across all `m : M` equals the cardinality of `μ`. -/
theorem sum_card_partnersM_eq [Fintype M] (μ : Finset (M × W)) : ∑ m : M, (partnersM μ m).card =
    μ.card := sum_card_partners_aux μ Prod.fst Prod.snd fun _ _ h1 h2 ↦ Prod.ext h1 h2

/-- The sum of partner counts across all `w : W` equals the cardinality of `μ`. -/
theorem sum_card_partnersW_eq [Fintype W] (μ : Finset (M × W)) : ∑ w : W, (partnersW μ w).card =
    μ.card := sum_card_partners_aux μ Prod.snd Prod.fst fun _ _ h1 h2 ↦ Prod.ext h2 h1

end Partners

section QuotaMarket

/-- A two-sided matching market with quotas on both sides `M` and `W`. -/
@[ext] structure QuotaMarket (M W : Type*) where
  /-- Preference relation of each agent `m : M` over `Option W`. -/
  prefM : M → Preference W
  /-- Preference relation of each agent `w : W` over `Option M`. -/
  prefW : W → Preference M
  /-- Maximum number of partners (quota) for each agent `m : M`. -/
  quotaM : M → ℕ
  /-- Maximum number of partners (quota) for each agent `w : W`. -/
  quotaW : W → ℕ

namespace QuotaMarket

variable {M W : Type*}

section Basic

variable [DecidableEq M] [DecidableEq W]

/-- A matching `μ` is feasible in `mkt` if no agent exceeds their quota. -/
@[expose] def IsFeasible (mkt : QuotaMarket M W) (μ : Finset (M × W)) : Prop :=
  (∀ m, (partnersM μ m).card ≤ mkt.quotaM m) ∧ (∀ w, (partnersW μ w).card ≤ mkt.quotaW w)

/-- Definitional unfolding of `IsFeasible`. -/
theorem isFeasible_def (mkt : QuotaMarket M W) (μ : Finset (M × W)) : mkt.IsFeasible μ ↔ (∀ m,
    (partnersM μ m).card ≤ mkt.quotaM m) ∧ (∀ w, (partnersW μ w).card ≤ mkt.quotaW w) := Iff.rfl

/-- The empty matching is always feasible. -/
@[simp] theorem isFeasible_empty (mkt : QuotaMarket M W) : mkt.IsFeasible ∅ := by simp [IsFeasible]

/-- The multiset of `Option W` slots held by `m` under `μ`, padded with `none` up to `quotaM m`. -/
def filledM (mkt : QuotaMarket M W) (μ : Finset (M × W)) (m : M) : Multiset (Option W) :=
  (partnersM μ m).val.map some + Multiset.replicate (mkt.quotaM m - (partnersM μ m).card) none

/-- The multiset of `Option M` slots held by `w` under `μ`, padded with `none` up to `quotaW w`. -/
def filledW (mkt : QuotaMarket M W) (μ : Finset (M × W)) (w : W) : Multiset (Option M) :=
  (partnersW μ w).val.map some + Multiset.replicate (mkt.quotaW w - (partnersW μ w).card) none

/-- Definitional unfolding of `filledM`. -/
theorem filledM_def (mkt : QuotaMarket M W) (μ : Finset (M × W)) (m : M) : mkt.filledM μ m =
    (partnersM μ m).val.map some + Multiset.replicate (mkt.quotaM m - (partnersM μ m).card) none :=
  by rfl

/-- Definitional unfolding of `filledW`. -/
theorem filledW_def (mkt : QuotaMarket M W) (μ : Finset (M × W)) (w : W) : mkt.filledW μ w =
    (partnersW μ w).val.map some + Multiset.replicate (mkt.quotaW w - (partnersW μ w).card) none :=
  by rfl

/-- Under a feasible matching, `filledM μ m` has cardinality `mkt.quotaM m`. -/
theorem card_filledM (mkt : QuotaMarket M W) (μ : Finset (M × W)) (hμ : mkt.IsFeasible μ)
    (m : M) : (mkt.filledM μ m).card = mkt.quotaM m := by
  rw [filledM_def, Multiset.card_add, Multiset.card_map, Finset.card_val, Multiset.card_replicate,
    Nat.add_sub_cancel' (hμ.1 m)]

/-- Under a feasible matching, `filledW μ w` has cardinality `mkt.quotaW w`. -/
theorem card_filledW (mkt : QuotaMarket M W) (μ : Finset (M × W)) (hμ : mkt.IsFeasible μ)
    (w : W) : (mkt.filledW μ w).card = mkt.quotaW w := by
  rw [filledW_def, Multiset.card_add, Multiset.card_map, Finset.card_val, Multiset.card_replicate,
    Nat.add_sub_cancel' (hμ.2 w)]

/-- Membership of `some w` in `filledM μ m`. -/
@[simp, grind =] theorem mem_filledM_some (mkt : QuotaMarket M W) (μ : Finset (M × W))
    (m : M) (w : W) : some w ∈ mkt.filledM μ m ↔ (m, w) ∈ μ := by
  simp [filledM_def, Multiset.mem_replicate, eq_comm]

/-- Membership of `some m` in `filledW μ w`. -/
@[simp, grind =] theorem mem_filledW_some (mkt : QuotaMarket M W) (μ : Finset (M × W))
    (w : W) (m : M) : some m ∈ mkt.filledW μ w ↔ (m, w) ∈ μ := by
  simp [filledW_def, Multiset.mem_replicate, eq_comm]

private lemma mem_filled_none_aux {α : Type*} (s : Finset α) (q : ℕ) :
    none ∈ s.val.map some + Multiset.replicate (q - s.card) none ↔ s.card < q := by
  rw [Multiset.mem_add, Multiset.mem_map, Multiset.mem_replicate]
  simp only [Option.some_ne_none, and_false, exists_false, false_or, ne_eq, and_true]; omega

/-- Membership of `none` in `filledM μ m`. -/
@[simp, grind =] theorem mem_filledM_none (mkt : QuotaMarket M W) (μ : Finset (M × W)) (m : M) :
    none ∈ mkt.filledM μ m ↔ (partnersM μ m).card < mkt.quotaM m :=
  mem_filled_none_aux (partnersM μ m) (mkt.quotaM m)

/-- Membership of `none` in `filledW μ w`. -/
@[simp, grind =] theorem mem_filledW_none (mkt : QuotaMarket M W) (μ : Finset (M × W)) (w : W) :
    none ∈ mkt.filledW μ w ↔ (partnersW μ w).card < mkt.quotaW w :=
  mem_filled_none_aux (partnersW μ w) (mkt.quotaW w)

private lemma count_filled_some_aux {α : Type*} [DecidableEq α] (s : Finset α) (q : ℕ) (x : α) :
    (s.val.map some + Multiset.replicate (q - s.card) none).count (some x) =
      if x ∈ s then 1 else 0 := by
  rw [Multiset.count_add, Multiset.count_map_eq_count' _ _ (fun _ _ h ↦ Option.some.inj h),
    Multiset.count_replicate, ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Option.some_ne_none x)),
    add_zero]
  split_ifs with h
  · exact Multiset.count_eq_one_of_mem s.nodup h
  · exact Multiset.count_eq_zero.mpr h

/-- Multiplicity of `some w` in `filledM μ m`. -/
theorem count_filledM_some (mkt : QuotaMarket M W) (μ : Finset (M × W)) (m : M) (w : W) :
    (mkt.filledM μ m).count (some w) = if (m, w) ∈ μ then 1 else 0 := by
  simpa [filledM_def] using count_filled_some_aux (partnersM μ m) (mkt.quotaM m) w

/-- Multiplicity of `some m` in `filledW μ w`. -/
theorem count_filledW_some (mkt : QuotaMarket M W) (μ : Finset (M × W)) (w : W) (m : M) :
    (mkt.filledW μ w).count (some m) = if (m, w) ∈ μ then 1 else 0 := by
  simpa [filledW_def] using count_filled_some_aux (partnersW μ w) (mkt.quotaW w) m

/-- A pair `(m, w) ∉ μ` blocks `μ` if both `m` and `w` strictly prefer each other to at least
one slot in their respective filled multisets. -/
@[expose] def IsBlockingPair (mkt : QuotaMarket M W) (μ : Finset (M × W)) (m : M) (w : W) : Prop :=
  (m, w) ∉ μ ∧ (mkt.prefM m).PrefersOverSet (some w) (mkt.filledM μ m) ∧
    (mkt.prefW w).PrefersOverSet (some m) (mkt.filledW μ w)

/-- Definitional unfolding of `IsBlockingPair`. -/
theorem isBlockingPair_def (mkt : QuotaMarket M W) (μ : Finset (M × W)) (m : M) (w : W) :
    mkt.IsBlockingPair μ m w ↔ (m, w) ∉ μ ∧
      (mkt.prefM m).PrefersOverSet (some w) (mkt.filledM μ m) ∧
      (mkt.prefW w).PrefersOverSet (some m) (mkt.filledW μ w) := Iff.rfl

/-- A matching `μ` is individually rational if no agent strictly prefers `none` over any slot
in their filled multiset. -/
@[expose] def IsIndividuallyRational (mkt : QuotaMarket M W) (μ : Finset (M × W)) : Prop :=
  (∀ m, ¬ (mkt.prefM m).PrefersOverSet none (mkt.filledM μ m)) ∧
  (∀ w, ¬ (mkt.prefW w).PrefersOverSet none (mkt.filledW μ w))

/-- Definitional unfolding of `IsIndividuallyRational`. -/
theorem isIndividuallyRational_def (mkt : QuotaMarket M W) (μ : Finset (M × W)) :
    mkt.IsIndividuallyRational μ ↔ (∀ m, ¬ (mkt.prefM m).PrefersOverSet none (mkt.filledM μ m)) ∧
      (∀ w, ¬ (mkt.prefW w).PrefersOverSet none (mkt.filledW μ w)) := Iff.rfl

/-- Individual rationality holds iff every matched pair is weakly preferred to `none` by both
agents. -/
theorem isIndividuallyRational_iff (mkt : QuotaMarket M W) (μ : Finset (M × W)) :
    mkt.IsIndividuallyRational μ ↔
      ∀ m w, (m, w) ∈ μ → (mkt.prefM m).le none (some w) ∧ (mkt.prefW w).le none (some m) := by
  rw [isIndividuallyRational_def]
  constructor
  · rintro ⟨hM, hW⟩ m w hmw
    rw [← Preference.not_lt_iff_le, ← Preference.not_lt_iff_le]
    exact ⟨fun hlt ↦ hM m ⟨some w, (mkt.mem_filledM_some μ m w).mpr hmw, hlt⟩,
      fun hlt ↦ hW w ⟨some m, (mkt.mem_filledW_some μ w m).mpr hmw, hlt⟩⟩
  · intro h
    refine ⟨fun m ⟨τ, hτ, hlt⟩ ↦ ?_, fun w ⟨τ, hτ, hlt⟩ ↦ ?_⟩
    · rcases τ with _ | w
      · exact (mkt.prefM m).lt_irrefl none hlt
      · exact ((mkt.prefM m).not_lt_iff_le (some w) none).mpr
          (h m w ((mkt.mem_filledM_some μ m w).mp hτ)).1 hlt
    · rcases τ with _ | m
      · exact (mkt.prefW w).lt_irrefl none hlt
      · exact ((mkt.prefW w).not_lt_iff_le (some m) none).mpr
          (h m w ((mkt.mem_filledW_some μ w m).mp hτ)).2 hlt

/-- The empty matching is always individually rational. -/
@[simp] theorem isIndividuallyRational_empty (mkt : QuotaMarket M W) : mkt.IsIndividuallyRational ∅
    := by simp [isIndividuallyRational_def, filledM_def, filledW_def]

/-- A matching `μ` is stable in `mkt` if it is feasible, individually rational, and admits no
blocking pair. -/
@[expose] def IsStable (mkt : QuotaMarket M W) (μ : Finset (M × W)) : Prop :=
  mkt.IsFeasible μ ∧ mkt.IsIndividuallyRational μ ∧ ∀ m w, ¬ mkt.IsBlockingPair μ m w

/-- Definitional unfolding of `IsStable`. -/
theorem isStable_def (mkt : QuotaMarket M W) (μ : Finset (M × W)) :
    mkt.IsStable μ ↔ mkt.IsFeasible μ ∧ mkt.IsIndividuallyRational μ ∧
      ∀ m w, ¬ mkt.IsBlockingPair μ m w := Iff.rfl

/-- A stable matching is feasible. -/
theorem IsStable.isFeasible {mkt : QuotaMarket M W} {μ : Finset (M × W)}
    (hμ : mkt.IsStable μ) : mkt.IsFeasible μ := hμ.1

/-- A stable matching is individually rational. -/
theorem IsStable.isIndividuallyRational {mkt : QuotaMarket M W} {μ : Finset (M × W)}
    (hμ : mkt.IsStable μ) : mkt.IsIndividuallyRational μ := hμ.2.1

/-- A stable matching admits no blocking pair. -/
theorem IsStable.not_isBlockingPair {mkt : QuotaMarket M W} {μ : Finset (M × W)}
    (hμ : mkt.IsStable μ) (m : M) (w : W) : ¬ mkt.IsBlockingPair μ m w := hμ.2.2 m w

/-- Unified instability witness over `(M × W) ⊕ M ⊕ W`: a blocking pair `(m, w)`, or a proposer
`m` or receiver `w` exceeding quota or preferring `none` over a slot in its filled multiset. -/
@[expose] def IsUnstableUnified (mkt : QuotaMarket M W) (μ : Finset (M × W)) : Prop :=
  ∃ x : (M × W) ⊕ M ⊕ W, match x with
    | Sum.inl (m, w) => mkt.IsBlockingPair μ m w
    | Sum.inr (Sum.inl m) =>
        mkt.quotaM m < (partnersM μ m).card ∨ (mkt.prefM m).PrefersOverSet none (mkt.filledM μ m)
    | Sum.inr (Sum.inr w) =>
        mkt.quotaW w < (partnersW μ w).card ∨ (mkt.prefW w).PrefersOverSet none (mkt.filledW μ w)

/-- Definitional unfolding of `IsUnstableUnified`. -/
theorem isUnstableUnified_def (mkt : QuotaMarket M W) (μ : Finset (M × W)) :
    mkt.IsUnstableUnified μ ↔ ∃ x : (M × W) ⊕ M ⊕ W, match x with
      | Sum.inl (m, w) => mkt.IsBlockingPair μ m w
      | Sum.inr (Sum.inl m) =>
          mkt.quotaM m < (partnersM μ m).card ∨
            (mkt.prefM m).PrefersOverSet none (mkt.filledM μ m)
      | Sum.inr (Sum.inr w) =>
          mkt.quotaW w < (partnersW μ w).card ∨
            (mkt.prefW w).PrefersOverSet none (mkt.filledW μ w) := Iff.rfl

/-- Stability is equivalent to the absence of a unified instability witness. -/
theorem isStable_iff_not_isUnstableUnified (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) : mkt.IsStable μ ↔ ¬ mkt.IsUnstableUnified μ := by
  rw [isStable_def, isFeasible_def, isIndividuallyRational_def, isUnstableUnified_def, not_exists]
  constructor
  · rintro ⟨⟨hqM, hqW⟩, ⟨hm, hw⟩, hbp⟩ x
    rcases x with ⟨m, w⟩ | m | w
    · exact hbp m w
    · rintro (h | h); exacts [Nat.not_lt.mpr (hqM m) h, hm m h]
    · rintro (h | h); exacts [Nat.not_lt.mpr (hqW w) h, hw w h]
  · intro h
    refine ⟨⟨fun m ↦ Nat.le_of_not_lt fun hm ↦ h (Sum.inr (Sum.inl m)) (Or.inl hm),
        fun w ↦ Nat.le_of_not_lt fun hw ↦ h (Sum.inr (Sum.inr w)) (Or.inl hw)⟩,
      ⟨fun m hm ↦ h (Sum.inr (Sum.inl m)) (Or.inr hm),
        fun w hw ↦ h (Sum.inr (Sum.inr w)) (Or.inr hw)⟩,
      fun m w ↦ h (Sum.inl (m, w))⟩

/-- Absence of a unified instability witness simplifies to `IsStable`. -/
@[simp] theorem not_isUnstableUnified_iff (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) : ¬ mkt.IsUnstableUnified μ ↔ mkt.IsStable μ :=
  (mkt.isStable_iff_not_isUnstableUnified μ).symm

/-- In a stable matching, every matched pair is weakly preferred to `none` by both agents. -/
theorem IsStable.le_none_of_mem {mkt : QuotaMarket M W} {μ : Finset (M × W)}
    (hμ : mkt.IsStable μ) {m : M} {w : W} (hmw : (m, w) ∈ μ) :
    (mkt.prefM m).le none (some w) ∧ (mkt.prefW w).le none (some m) :=
  (mkt.isIndividuallyRational_iff μ).mp hμ.2.1 m w hmw

end Basic

section Specializations

/-- A quota market is a college-admission market if every agent in `S` has quota `1`. -/
@[expose] def IsCollegeAdmission {S C : Type*} (mkt : QuotaMarket S C) : Prop :=
  ∀ s, mkt.quotaM s = 1

/-- Definitional unfolding of `IsCollegeAdmission`. -/
theorem isCollegeAdmission_def {S C : Type*} (mkt : QuotaMarket S C) :
    mkt.IsCollegeAdmission ↔ ∀ s, mkt.quotaM s = 1 := Iff.rfl

/-- A quota market is a marriage market if every agent on both sides has quota `1`. -/
@[expose] def IsMarriage (mkt : QuotaMarket M W) : Prop :=
  (∀ m, mkt.quotaM m = 1) ∧ (∀ w, mkt.quotaW w = 1)

/-- Definitional unfolding of `IsMarriage`. -/
theorem isMarriage_def (mkt : QuotaMarket M W) :
    mkt.IsMarriage ↔ (∀ m, mkt.quotaM m = 1) ∧ (∀ w, mkt.quotaW w = 1) := Iff.rfl

/-- Every marriage market is a college-admission market. -/
theorem IsMarriage.isCollegeAdmission {mkt : QuotaMarket M W} (h : mkt.IsMarriage) :
    mkt.IsCollegeAdmission := h.1

/-- A quota market is strict if every agent's preference relation is strict. -/
@[expose] def IsStrict (mkt : QuotaMarket M W) : Prop :=
  (∀ m, (mkt.prefM m).IsStrict) ∧ (∀ w, (mkt.prefW w).IsStrict)

/-- Definitional unfolding of `IsStrict`. -/
theorem isStrict_def (mkt : QuotaMarket M W) :
    mkt.IsStrict ↔ (∀ m, (mkt.prefM m).IsStrict) ∧ (∀ w, (mkt.prefW w).IsStrict) := Iff.rfl

/-- In a strict quota market, every matched pair in a stable matching is mutually acceptable. -/
theorem IsStable.acceptable_of_mem [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W} {μ : Finset (M × W)}
    (hμ : mkt.IsStable μ) (hstrict : mkt.IsStrict) {m : M} {w : W} (hmw : (m, w) ∈ μ) :
    (mkt.prefM m).Acceptable w ∧ (mkt.prefW w).Acceptable m :=
  ⟨(hstrict.1 m).lt_iff_le_and_ne.mpr ⟨(hμ.le_none_of_mem hmw).1, by simp⟩,
    (hstrict.2 w).lt_iff_le_and_ne.mpr ⟨(hμ.le_none_of_mem hmw).2, by simp⟩⟩

end Specializations

section RefinementAndSwap

/-- `mkt'.Refines mkt` means `mkt'` has the same quotas as `mkt` and every agent's preference
in `mkt'` refines their preference in `mkt`. -/
@[expose] def Refines (mkt' mkt : QuotaMarket M W) : Prop :=
  mkt'.quotaM = mkt.quotaM ∧ mkt'.quotaW = mkt.quotaW ∧
    (∀ m, (mkt'.prefM m).Refines (mkt.prefM m)) ∧ (∀ w, (mkt'.prefW w).Refines (mkt.prefW w))

/-- Definitional unfolding of `QuotaMarket.Refines`. -/
theorem refines_def (mkt' mkt : QuotaMarket M W) : mkt'.Refines mkt ↔ mkt'.quotaM = mkt.quotaM ∧
    mkt'.quotaW = mkt.quotaW ∧ (∀ m, (mkt'.prefM m).Refines (mkt.prefM m)) ∧
    (∀ w, (mkt'.prefW w).Refines (mkt.prefW w)) := Iff.rfl

/-- Stability is preserved when passing from a refined market `mkt'` to `mkt`. -/
theorem IsStable.of_refines [DecidableEq M] [DecidableEq W]
    {mkt' mkt : QuotaMarket M W} {μ : Finset (M × W)}
    (href : mkt'.Refines mkt) (hμ : mkt'.IsStable μ) : mkt.IsStable μ := by
  obtain ⟨hqM, hqW, hpM, hpW⟩ := href
  have hM : ∀ m, mkt'.filledM μ m = mkt.filledM μ m := fun m ↦ by simp [filledM_def, hqM]
  have hW : ∀ w, mkt'.filledW μ w = mkt.filledW μ w := fun w ↦ by simp [filledW_def, hqW]
  exact ⟨⟨fun m ↦ hqM ▸ hμ.1.1 m, fun w ↦ hqW ▸ hμ.1.2 w⟩,
    ⟨fun m h ↦ hμ.2.1.1 m (hM m ▸ (hpM m).prefersOverSet h),
      fun w h ↦ hμ.2.1.2 w (hW w ▸ (hpW w).prefersOverSet h)⟩,
    fun m w ⟨h1, h2, h3⟩ ↦
      hμ.2.2 m w ⟨h1, hM m ▸ (hpM m).prefersOverSet h2, hW w ▸ (hpW w).prefersOverSet h3⟩⟩

/-- Swap the two sides `M` and `W` of a quota market. -/
def swap (mkt : QuotaMarket M W) : QuotaMarket W M := ⟨mkt.prefW, mkt.prefM, mkt.quotaW, mkt.quotaM⟩

/-- `prefM` of `mkt.swap` is `mkt.prefW`. -/
@[simp, grind =] theorem swap_prefM (mkt : QuotaMarket M W) : mkt.swap.prefM = mkt.prefW := by rfl

/-- `prefW` of `mkt.swap` is `mkt.prefM`. -/
@[simp, grind =] theorem swap_prefW (mkt : QuotaMarket M W) : mkt.swap.prefW = mkt.prefM := by rfl

/-- `quotaM` of `mkt.swap` is `mkt.quotaW`. -/
@[simp, grind =] theorem swap_quotaM (mkt : QuotaMarket M W) :
    mkt.swap.quotaM = mkt.quotaW := by rfl

/-- `quotaW` of `mkt.swap` is `mkt.quotaM`. -/
@[simp, grind =] theorem swap_quotaW (mkt : QuotaMarket M W) :
    mkt.swap.quotaW = mkt.quotaM := by rfl

/-- Swapping twice returns the original quota market. -/
@[simp] theorem swap_swap (mkt : QuotaMarket M W) : mkt.swap.swap = mkt := by rfl

/-- Marriage market property is invariant under swapping sides. -/
@[simp] theorem isMarriage_swap_iff (mkt : QuotaMarket M W) :
    mkt.swap.IsMarriage ↔ mkt.IsMarriage := by simp [IsMarriage, and_comm]

/-- Strictness of a market is invariant under swapping sides. -/
@[simp] theorem isStrict_swap_iff (mkt : QuotaMarket M W) :
    mkt.swap.IsStrict ↔ mkt.IsStrict := by simp [IsStrict, and_comm]

section SwapMatching
variable [DecidableEq M] [DecidableEq W]
/-- Partner projection `partnersM` on `μ.image Prod.swap`. -/
@[simp] theorem partnersM_swap (μ : Finset (M × W)) (w : W) :
    partnersM (μ.image Prod.swap) w = partnersW μ w := by ext; simp

/-- Partner projection `partnersW` on `μ.image Prod.swap`. -/
@[simp] theorem partnersW_swap (μ : Finset (M × W)) (m : M) :
    partnersW (μ.image Prod.swap) m = partnersM μ m := by ext; simp

/-- Filled multiset `filledM` on `mkt.swap` and `μ.image Prod.swap`. -/
@[simp] theorem filledM_swap (mkt : QuotaMarket M W) (μ : Finset (M × W)) (w : W) :
    mkt.swap.filledM (μ.image Prod.swap) w = mkt.filledW μ w := by simp [filledM_def, filledW_def]

/-- Filled multiset `filledW` on `mkt.swap` and `μ.image Prod.swap`. -/
@[simp] theorem filledW_swap (mkt : QuotaMarket M W) (μ : Finset (M × W)) (m : M) :
    mkt.swap.filledW (μ.image Prod.swap) m = mkt.filledM μ m := by simp [filledM_def, filledW_def]

/-- Feasibility is invariant under swapping sides. -/
@[simp] theorem isFeasible_swap_iff (mkt : QuotaMarket M W) (μ : Finset (M × W)) :
    mkt.swap.IsFeasible (μ.image Prod.swap) ↔ mkt.IsFeasible μ := by simp [IsFeasible, and_comm]

/-- Blocking pairs correspond under swapping sides. -/
@[simp] theorem isBlockingPair_swap_iff (mkt : QuotaMarket M W) (μ : Finset (M × W))
    (w : W) (m : M) :
    mkt.swap.IsBlockingPair (μ.image Prod.swap) w m ↔ mkt.IsBlockingPair μ m w := by
  simp [isBlockingPair_def, eq_comm]; tauto

/-- Individual rationality is invariant under swapping sides. -/
@[simp] theorem isIndividuallyRational_swap_iff (mkt : QuotaMarket M W) (μ : Finset (M × W)) :
    mkt.swap.IsIndividuallyRational (μ.image Prod.swap) ↔ mkt.IsIndividuallyRational μ := by
  simp [isIndividuallyRational_def, and_comm]

/-- Stability is invariant under swapping sides. -/
theorem isStable_swap_iff (mkt : QuotaMarket M W) (μ : Finset (M × W)) :
    mkt.swap.IsStable (μ.image Prod.swap) ↔ mkt.IsStable μ := by
  simp only [isStable_def, isFeasible_swap_iff, isIndividuallyRational_swap_iff,
    isBlockingPair_swap_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_comm
end SwapMatching

end RefinementAndSwap

section RestrictedMarket

/-- Restrict a two-sided quota market `mkt` on `(M, W)` to a surviving proposer subset `S_rem`. -/
def restrictM (mkt : QuotaMarket M W) (S_rem : Finset M) : QuotaMarket S_rem W where
  prefM s := mkt.prefM s.1
  prefW w := (mkt.prefW w).comap (Option.map Subtype.val)
  quotaM s := mkt.quotaM s.1
  quotaW := mkt.quotaW

/-- Proposer preferences in `mkt.restrictM S_rem` agree with those in `mkt`. -/
@[simp, grind =] theorem restrictM_prefM (mkt : QuotaMarket M W) (S_rem : Finset M) (s : S_rem) :
    (mkt.restrictM S_rem).prefM s = mkt.prefM s.1 := by rfl

/-- Receiver preferences in `mkt.restrictM S_rem` pull back along `Option.map Subtype.val`. -/
@[simp, grind =] theorem restrictM_prefW (mkt : QuotaMarket M W) (S_rem : Finset M) (w : W) :
    (mkt.restrictM S_rem).prefW w = (mkt.prefW w).comap (Option.map Subtype.val) := by rfl

/-- Proposer quotas in `mkt.restrictM S_rem` agree with those in `mkt`. -/
@[simp, grind =] theorem restrictM_quotaM (mkt : QuotaMarket M W) (S_rem : Finset M) (s : S_rem) :
    (mkt.restrictM S_rem).quotaM s = mkt.quotaM s.1 := by rfl

/-- Receiver quotas in `mkt.restrictM S_rem` agree with those in `mkt`. -/
@[simp, grind =] theorem restrictM_quotaW (mkt : QuotaMarket M W) (S_rem : Finset M) :
    (mkt.restrictM S_rem).quotaW = mkt.quotaW := by rfl

/-- Proposer acceptability in `mkt.restrictM S_rem` agrees with acceptability in `mkt`. -/
theorem restrictM_acceptableM_iff (mkt : QuotaMarket M W) (S_rem : Finset M) (s : S_rem)
    (w : W) : ((mkt.restrictM S_rem).prefM s).Acceptable w ↔ (mkt.prefM s.1).Acceptable w := by
  simp [Preference.acceptable_def]

/-- Receiver acceptability in `mkt.restrictM S_rem` agrees with acceptability in `mkt`. -/
theorem restrictM_acceptableW_iff (mkt : QuotaMarket M W) (S_rem : Finset M) (w : W)
    (s : S_rem) : ((mkt.restrictM S_rem).prefW w).Acceptable s ↔ (mkt.prefW w).Acceptable s.1 := by
  simp [Preference.acceptable_def]

/-- Unfilled proposer slot membership in `mkt.restrictM S_rem`. -/
theorem mem_filledM_restrictM_none [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (S_rem : Finset M) (μ : Finset (S_rem × W)) (s : S_rem) :
    none ∈ (mkt.restrictM S_rem).filledM μ s ↔ (partnersM μ s).card < mkt.quotaM s.1 := by
  simp [mem_filledM_none]

/-- Unfilled receiver slot membership in `mkt.restrictM S_rem`. -/
theorem mem_filledW_restrictM_none [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (S_rem : Finset M) (μ : Finset (S_rem × W)) (w : W) :
    none ∈ (mkt.restrictM S_rem).filledW μ w ↔ (partnersW μ w).card < mkt.quotaW w := by
  simp [mem_filledW_none]

/-- Feasibility characterization in `mkt.restrictM S_rem`. -/
theorem isFeasible_restrictM_iff [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (S_rem : Finset M) (μ : Finset (S_rem × W)) :
    (mkt.restrictM S_rem).IsFeasible μ ↔
      (∀ s : S_rem, (partnersM μ s).card ≤ mkt.quotaM s.1) ∧
      (∀ w : W, (partnersW μ w).card ≤ mkt.quotaW w) := by simp [isFeasible_def]

/-- In a mutually acceptable quota market, every matching is individually rational. -/
theorem isIndividuallyRational_of_acceptable [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W)
    (hacc : ∀ m w, (mkt.prefM m).Acceptable w ∧ (mkt.prefW w).Acceptable m)
    (μ : Finset (M × W)) : mkt.IsIndividuallyRational μ := by
  rw [isIndividuallyRational_def]
  refine ⟨fun m ⟨τ, _, hlt⟩ ↦ ?_, fun w ⟨τ, _, hlt⟩ ↦ ?_⟩
  · rcases τ with _ | w
    · exact (mkt.prefM m).lt_irrefl none hlt
    · exact (mkt.prefM m).lt_asymm ((Preference.acceptable_def _ _).mp (hacc m w).1) hlt
  · rcases τ with _ | m
    · exact (mkt.prefW w).lt_irrefl none hlt
    · exact (mkt.prefW w).lt_asymm ((Preference.acceptable_def _ _).mp (hacc m w).2) hlt

end RestrictedMarket

end QuotaMarket

end QuotaMarket

section MultisetMatching

variable {M W : Type*}

/-- Multiset of partners in `W` matched to `m : M` under `μ : Multiset (M × W)`. -/
def partnersMultisetM [DecidableEq M] (μ : Multiset (M × W)) (m : M) : Multiset W :=
  (μ.filter (fun p ↦ p.1 = m)).map Prod.snd

/-- Multiset of partners in `M` matched to `w : W` under `μ : Multiset (M × W)`. -/
def partnersMultisetW [DecidableEq W] (μ : Multiset (M × W)) (w : W) : Multiset M :=
  (μ.filter (fun p ↦ p.2 = w)).map Prod.fst

/-- Definitional unfolding of `partnersMultisetM`. -/
theorem partnersMultisetM_def [DecidableEq M] (μ : Multiset (M × W)) (m : M) :
    partnersMultisetM μ m = (μ.filter (fun p ↦ p.1 = m)).map Prod.snd := by rfl

/-- Definitional unfolding of `partnersMultisetW`. -/
theorem partnersMultisetW_def [DecidableEq W] (μ : Multiset (M × W)) (w : W) :
    partnersMultisetW μ w = (μ.filter (fun p ↦ p.2 = w)).map Prod.fst := by rfl

/-- Membership in `partnersMultisetM`. -/
@[simp, grind =] theorem mem_partnersMultisetM [DecidableEq M] (μ : Multiset (M × W))
    (m : M) (w : W) : w ∈ partnersMultisetM μ m ↔ (m, w) ∈ μ := by simp [partnersMultisetM_def]

/-- Membership in `partnersMultisetW`. -/
@[simp, grind =] theorem mem_partnersMultisetW [DecidableEq W] (μ : Multiset (M × W))
    (w : W) (m : M) : m ∈ partnersMultisetW μ w ↔ (m, w) ∈ μ := by simp [partnersMultisetW_def]

private lemma partnersMultiset_val_aux {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Prop) [DecidablePred f] (g : α → β)
    (hinj : ∀ p ∈ s, ∀ q ∈ s, f p → f q → g p = g q → p = q) :
    ((s.val.filter f).map g) = ((s.filter f).image g).val := by
  classical
  refine (Multiset.Nodup.ext (Multiset.Nodup.map_on (fun p hp q hq ↦ ?_)
    (Multiset.Nodup.filter _ s.nodup)) ((s.filter f).image g).nodup).mpr fun y ↦ by simp
  simp only [Multiset.mem_filter, Finset.mem_val] at hp hq; exact hinj p hp.1 q hq.1 hp.2 hq.2

/-- For a finset matching `μ`, `partnersMultisetM μ.val m` coincides with `(partnersM μ m).val`. -/
@[simp] theorem partnersMultisetM_val [DecidableEq M] [DecidableEq W]
    (μ : Finset (M × W)) (m : M) : partnersMultisetM μ.val m = (partnersM μ m).val :=
  partnersMultiset_val_aux μ _ _ fun _ _ _ _ hp hq hpq ↦ Prod.ext (hp.trans hq.symm) hpq

/-- For a finset matching `μ`, `partnersMultisetW μ.val w` coincides with `(partnersW μ w).val`. -/
@[simp] theorem partnersMultisetW_val [DecidableEq M] [DecidableEq W]
    (μ : Finset (M × W)) (w : W) : partnersMultisetW μ.val w = (partnersW μ w).val :=
  partnersMultiset_val_aux μ _ _ fun _ _ _ _ hp hq hpq ↦ Prod.ext hpq (hp.trans hq.symm)

namespace QuotaMarket

/-- Quota-padded partner multiset for `m : M` under a multiset matching `μ`. -/
def filledMultisetM [DecidableEq M] (mkt : QuotaMarket M W) (μ : Multiset (M × W)) (m : M) :
    Multiset (Option W) := (partnersMultisetM μ m).map some +
      Multiset.replicate (mkt.quotaM m - (partnersMultisetM μ m).card) none

/-- Quota-padded partner multiset for `w : W` under a multiset matching `μ`. -/
def filledMultisetW [DecidableEq W] (mkt : QuotaMarket M W) (μ : Multiset (M × W)) (w : W) :
    Multiset (Option M) := (partnersMultisetW μ w).map some +
      Multiset.replicate (mkt.quotaW w - (partnersMultisetW μ w).card) none

/-- Definitional unfolding of `filledMultisetM`. -/
theorem filledMultisetM_def [DecidableEq M] (mkt : QuotaMarket M W) (μ : Multiset (M × W)) (m : M) :
    mkt.filledMultisetM μ m = (partnersMultisetM μ m).map some +
      Multiset.replicate (mkt.quotaM m - (partnersMultisetM μ m).card) none := by rfl

/-- Definitional unfolding of `filledMultisetW`. -/
theorem filledMultisetW_def [DecidableEq W] (mkt : QuotaMarket M W) (μ : Multiset (M × W)) (w : W) :
    mkt.filledMultisetW μ w = (partnersMultisetW μ w).map some +
      Multiset.replicate (mkt.quotaW w - (partnersMultisetW μ w).card) none := by rfl

section BothSides
variable [DecidableEq M] [DecidableEq W]
/-- A multiset matching `μ` is feasible in `mkt` if no agent exceeds their quota. -/
@[expose] def IsFeasibleMultiset (mkt : QuotaMarket M W) (μ : Multiset (M × W)) : Prop :=
  (∀ m, (partnersMultisetM μ m).card ≤ mkt.quotaM m) ∧
  (∀ w, (partnersMultisetW μ w).card ≤ mkt.quotaW w)

/-- Definitional unfolding of `IsFeasibleMultiset`. -/
theorem isFeasibleMultiset_def (mkt : QuotaMarket M W) (μ : Multiset (M × W)) :
    mkt.IsFeasibleMultiset μ ↔ (∀ m, (partnersMultisetM μ m).card ≤ mkt.quotaM m) ∧
      (∀ w, (partnersMultisetW μ w).card ≤ mkt.quotaW w) := Iff.rfl

/-- For a finset matching `μ`, `filledMultisetM μ.val m` equals `filledM μ m`. -/
@[simp] theorem filledMultisetM_val (mkt : QuotaMarket M W) (μ : Finset (M × W)) (m : M) :
    mkt.filledMultisetM μ.val m = mkt.filledM μ m := by simp [filledMultisetM_def, filledM_def]

/-- For a finset matching `μ`, `filledMultisetW μ.val w` equals `filledW μ w`. -/
@[simp] theorem filledMultisetW_val (mkt : QuotaMarket M W) (μ : Finset (M × W)) (w : W) :
    mkt.filledMultisetW μ.val w = mkt.filledW μ w := by simp [filledMultisetW_def, filledW_def]

/-- Blocking pair for a multiset matching `μ` (without a duplicate-free link guard, since
multiset matchings allow repeated links up to capacity). -/
@[expose] def IsBlockingPairMultiset (mkt : QuotaMarket M W) (μ : Multiset (M × W)) (m : M)
    (w : W) : Prop :=
  (mkt.prefM m).PrefersOverSet (some w) (mkt.filledMultisetM μ m) ∧
    (mkt.prefW w).PrefersOverSet (some m) (mkt.filledMultisetW μ w)

/-- Definitional unfolding of `IsBlockingPairMultiset`. -/
theorem isBlockingPairMultiset_def (mkt : QuotaMarket M W) (μ : Multiset (M × W)) (m : M) (w : W) :
    mkt.IsBlockingPairMultiset μ m w ↔
      (mkt.prefM m).PrefersOverSet (some w) (mkt.filledMultisetM μ m) ∧
      (mkt.prefW w).PrefersOverSet (some m) (mkt.filledMultisetW μ w) := Iff.rfl

/-- Individual rationality for a multiset matching `μ`. -/
@[expose] def IsIndividuallyRationalMultiset (mkt : QuotaMarket M W)
    (μ : Multiset (M × W)) : Prop :=
  (∀ m, ¬ (mkt.prefM m).PrefersOverSet none (mkt.filledMultisetM μ m)) ∧
  (∀ w, ¬ (mkt.prefW w).PrefersOverSet none (mkt.filledMultisetW μ w))

/-- Definitional unfolding of `IsIndividuallyRationalMultiset`. -/
theorem isIndividuallyRationalMultiset_def (mkt : QuotaMarket M W) (μ : Multiset (M × W)) :
    mkt.IsIndividuallyRationalMultiset μ ↔
      (∀ m, ¬ (mkt.prefM m).PrefersOverSet none (mkt.filledMultisetM μ m)) ∧
      (∀ w, ¬ (mkt.prefW w).PrefersOverSet none (mkt.filledMultisetW μ w)) := Iff.rfl

/-- Stability for a multiset matching `μ`. -/
@[expose] def IsStableMultiset (mkt : QuotaMarket M W) (μ : Multiset (M × W)) : Prop :=
  mkt.IsFeasibleMultiset μ ∧ mkt.IsIndividuallyRationalMultiset μ ∧
    ∀ m w, ¬ mkt.IsBlockingPairMultiset μ m w

/-- Definitional unfolding of `IsStableMultiset`. -/
theorem isStableMultiset_def (mkt : QuotaMarket M W) (μ : Multiset (M × W)) :
    mkt.IsStableMultiset μ ↔ mkt.IsFeasibleMultiset μ ∧ mkt.IsIndividuallyRationalMultiset μ ∧
      ∀ m w, ¬ mkt.IsBlockingPairMultiset μ m w := Iff.rfl

/-- Feasibility of `μ.val` as a multiset matching is equivalent to feasibility of `μ`. -/
@[simp] theorem isFeasibleMultiset_val_iff (mkt : QuotaMarket M W) (μ : Finset (M × W)) :
    mkt.IsFeasibleMultiset μ.val ↔ mkt.IsFeasible μ := by simp [IsFeasibleMultiset, IsFeasible]

/-- Every finset blocking pair of `μ` is also a multiset blocking pair of `μ.val`. -/
theorem IsBlockingPair.isBlockingPairMultiset_val {mkt : QuotaMarket M W} {μ : Finset (M × W)}
    {m : M} {w : W} (h : mkt.IsBlockingPair μ m w) : mkt.IsBlockingPairMultiset μ.val m w := by
  simpa [isBlockingPairMultiset_def] using h.2

/-- Individual rationality of `μ.val` coincides with individual rationality of `μ`. -/
@[simp] theorem isIndividuallyRationalMultiset_val_iff (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) :
    mkt.IsIndividuallyRationalMultiset μ.val ↔ mkt.IsIndividuallyRational μ := by
  simp [isIndividuallyRationalMultiset_def, isIndividuallyRational_def]

/-- Multiset stability of a duplicate-free matching `μ.val` implies finset stability of `μ`. -/
theorem IsStableMultiset.isStable_of_val {mkt : QuotaMarket M W} {μ : Finset (M × W)}
    (h : mkt.IsStableMultiset μ.val) : mkt.IsStable μ :=
  ⟨(mkt.isFeasibleMultiset_val_iff μ).mp h.1,
    (mkt.isIndividuallyRationalMultiset_val_iff μ).mp h.2.1,
    fun m w hbp ↦ h.2.2 m w hbp.isBlockingPairMultiset_val⟩

/-- In a college-admission market, multiset blocking pairs on a feasible finset matching `μ`
coincide with finset blocking pairs. -/
theorem isBlockingPairMultiset_val_iff_of_isCollegeAdmission {mkt : QuotaMarket M W}
    (hmkt : mkt.IsCollegeAdmission) {μ : Finset (M × W)} (hμ : mkt.IsFeasible μ)
    (m : M) (w : W) :
    mkt.IsBlockingPairMultiset μ.val m w ↔ mkt.IsBlockingPair μ m w := by
  refine ⟨fun ⟨hM, hW⟩ ↦ ⟨fun hmw ↦ ?_, by simpa using hM, by simpa using hW⟩,
    fun h ↦ h.isBlockingPairMultiset_val⟩
  have hsing : partnersM μ m = {w} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨(mem_partnersM μ m w).mpr hmw, fun w' hw' ↦
      Finset.card_le_one.mp (hmkt m ▸ hμ.1 m) w' hw' w ((mem_partnersM μ m w).mpr hmw)⟩
  have hfill : mkt.filledM μ m = {some w} := by simp [filledM_def, hsing, hmkt m]
  rw [filledMultisetM_val, hfill, Preference.prefersOverSet_def] at hM
  rcases hM with ⟨τ, hτ, hlt⟩
  exact (mkt.prefM m).lt_irrefl (some w) ((Multiset.mem_singleton.mp hτ) ▸ hlt)

/-- In a college-admission market, multiset stability of `μ.val` for a feasible finset matching
`μ` is equivalent to finset stability of `μ`. -/
theorem isStableMultiset_val_iff_of_isCollegeAdmission {mkt : QuotaMarket M W}
    (hmkt : mkt.IsCollegeAdmission) {μ : Finset (M × W)} (hμ : mkt.IsFeasible μ) :
    mkt.IsStableMultiset μ.val ↔ mkt.IsStable μ := by
  simp only [isStableMultiset_def, isStable_def, isFeasibleMultiset_val_iff,
    isIndividuallyRationalMultiset_val_iff,
    isBlockingPairMultiset_val_iff_of_isCollegeAdmission hmkt hμ]
end BothSides

private lemma pairwise_sortByPref {α : Type*} (p : Preference α) (s : Multiset (Option α)) :
    (@Multiset.sort (Option α) s (fun a b ↦ p.tieBreak.le b a)
      (by classical exact Classical.decRel _) ⟨fun _ _ _ hab hbc ↦ p.tieBreak.trans hbc hab⟩
      ⟨fun _ _ hab hba ↦ p.isStrict_tieBreak hba hab⟩
      ⟨fun a b ↦ p.tieBreak.total b a⟩).Pairwise (fun a b ↦ p.le b a) := by
  classical
  let q := p.tieBreak
  exact (@Multiset.pairwise_sort (Option α) _ (fun a b ↦ q.le b a) (Classical.decRel _)
    ⟨fun _ _ _ hab hbc ↦ q.trans hbc hab⟩ ⟨fun _ _ hab hba ↦ p.isStrict_tieBreak hba hab⟩
    ⟨fun a b ↦ q.total b a⟩).imp Preference.le_of_tieBreak_le

/-- The multiset `mkt.filledM μ m` sorted from most preferred to least preferred under
`mkt.prefM m`. -/
noncomputable def sortedPartnersM (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (m : M) : List (Option W) := by
  classical
  let q := (mkt.prefM m).tieBreak
  exact @Multiset.sort (Option W) (mkt.filledM μ m) (fun a b ↦ q.le b a) (Classical.decRel _)
    ⟨fun _ _ _ hab hbc ↦ q.trans hbc hab⟩
    ⟨fun _ _ hab hba ↦ (mkt.prefM m).isStrict_tieBreak hba hab⟩ ⟨fun a b ↦ q.total b a⟩

/-- The multiset `mkt.filledW μ w` sorted from most preferred to least preferred under
`mkt.prefW w`. -/
noncomputable def sortedPartnersW (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (w : W) : List (Option M) := by
  classical
  let q := (mkt.prefW w).tieBreak
  exact @Multiset.sort (Option M) (mkt.filledW μ w) (fun a b ↦ q.le b a) (Classical.decRel _)
    ⟨fun _ _ _ hab hbc ↦ q.trans hbc hab⟩
    ⟨fun _ _ hab hba ↦ (mkt.prefW w).isStrict_tieBreak hba hab⟩ ⟨fun a b ↦ q.total b a⟩

/-- `sortedPartnersM` is pairwise weakly decreasing under `mkt.prefM m`. -/
theorem pairwise_sortedPartnersM (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (m : M) :
    (mkt.sortedPartnersM μ m).Pairwise (fun a b ↦ (mkt.prefM m).le b a) := by
  dsimp [sortedPartnersM]; convert pairwise_sortByPref (mkt.prefM m) (mkt.filledM μ m)

/-- `sortedPartnersW` is pairwise weakly decreasing under `mkt.prefW w`. -/
theorem pairwise_sortedPartnersW (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (w : W) :
    (mkt.sortedPartnersW μ w).Pairwise (fun a b ↦ (mkt.prefW w).le b a) := by
  dsimp [sortedPartnersW]; convert pairwise_sortByPref (mkt.prefW w) (mkt.filledW μ w)

/-- Entries of `sortedPartnersM` are weakly decreasing in preference as index increases. -/
theorem sortedPartnersM_get_le (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (m : M)
    {i j : ℕ} (hi : i < (mkt.sortedPartnersM μ m).length)
    (hj : j < (mkt.sortedPartnersM μ m).length) (hij : i ≤ j) :
    (mkt.prefM m).le (mkt.sortedPartnersM μ m)[j] (mkt.sortedPartnersM μ m)[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt; · exact (mkt.prefM m).refl _
  exact List.pairwise_iff_getElem.mp (mkt.pairwise_sortedPartnersM μ m) i j hi hj hlt

/-- Entries of `sortedPartnersW` are weakly decreasing in preference as index increases. -/
theorem sortedPartnersW_get_le (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (w : W)
    {i j : ℕ} (hi : i < (mkt.sortedPartnersW μ w).length)
    (hj : j < (mkt.sortedPartnersW μ w).length) (hij : i ≤ j) :
    (mkt.prefW w).le (mkt.sortedPartnersW μ w)[j] (mkt.sortedPartnersW μ w)[i] := by
  rcases eq_or_lt_of_le hij with rfl | hlt; · exact (mkt.prefW w).refl _
  exact List.pairwise_iff_getElem.mp (mkt.pairwise_sortedPartnersW μ w) i j hi hj hlt

private lemma two_le_multiset_count_of_getElem_eq {α : Type*} [DecidableEq α]
    {l : List α} {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j)
    {x : α} (hxi : l[i] = x) (hxj : l[j] = x) : 2 ≤ (l : Multiset α).count x := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    rcases i with _ | i' <;> rcases j with _ | j'
    · omega
    · simp only [List.getElem_cons_zero] at hxi; simp only [List.getElem_cons_succ] at hxj
      have hpos : 1 ≤ (t : Multiset α).count x :=
        Multiset.count_pos.mpr (Multiset.mem_coe.mpr (hxj ▸ List.getElem_mem (by simpa using hj)))
      rw [← Multiset.cons_coe, hxi, Multiset.count_cons_self]; omega
    · omega
    · simp only [List.getElem_cons_succ] at hxi hxj
      rw [← Multiset.cons_coe]
      exact (ih (by simpa using hi) (by simpa using hj) (Nat.succ_lt_succ_iff.mp hij) hxi hxj).trans
        (Multiset.count_le_count_cons _ _ _)

private lemma sortedPartners_strict_lt_aux {α : Type*} [DecidableEq α]
    {p : Preference α} (hp : p.IsStrict) {l : List (Option α)}
    (hpair : l.Pairwise (fun a b ↦ p.le b a))
    (hcount : ∀ x : α, (l : Multiset (Option α)).count (some x) ≤ 1)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j)
    {x₁ x₂ : α} (hxi : l[i] = some x₁) (hxj : l[j] = some x₂) : p.lt (some x₂) (some x₁) := by
  refine hp.lt_iff_le_and_ne.mpr
    ⟨hxj ▸ hxi ▸ List.pairwise_iff_getElem.mp hpair i j hi hj hij, fun heq ↦ ?_⟩
  have h2 := two_le_multiset_count_of_getElem_eq hi hj hij hxi (hxj.trans heq)
  have h1 := hcount x₁; omega
section SortedAPI
variable [DecidableEq M] [DecidableEq W]
/-- As a multiset, `sortedPartnersM mkt μ m` equals `mkt.filledM μ m`. -/
@[simp] theorem coe_sortedPartnersM (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (m : M) : (mkt.sortedPartnersM μ m : Multiset (Option W)) =
    mkt.filledM μ m := by dsimp [sortedPartnersM]; rw [Multiset.sort_eq]; congr!

/-- As a multiset, `sortedPartnersW mkt μ w` equals `mkt.filledW μ w`. -/
@[simp] theorem coe_sortedPartnersW (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (w : W) : (mkt.sortedPartnersW μ w : Multiset (Option M)) =
    mkt.filledW μ w := by dsimp [sortedPartnersW]; rw [Multiset.sort_eq]; congr!

/-- Length of `sortedPartnersM` equals the cardinality of `filledM`. -/
@[simp] theorem length_sortedPartnersM (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (m : M) :
    (mkt.sortedPartnersM μ m).length = (mkt.filledM μ m).card := by
  rw [← Multiset.coe_card, coe_sortedPartnersM]

/-- Length of `sortedPartnersW` equals the cardinality of `filledW`. -/
@[simp] theorem length_sortedPartnersW (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (w : W) :
    (mkt.sortedPartnersW μ w).length = (mkt.filledW μ w).card := by
  rw [← Multiset.coe_card, coe_sortedPartnersW]

/-- Under a feasible matching, `sortedPartnersM` has length `mkt.quotaM m`. -/
theorem length_sortedPartnersM_of_isFeasible (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (hμ : mkt.IsFeasible μ) (m : M) :
    (mkt.sortedPartnersM μ m).length = mkt.quotaM m := by
  rw [length_sortedPartnersM, mkt.card_filledM μ hμ m]

/-- Under a feasible matching, `sortedPartnersW` has length `mkt.quotaW w`. -/
theorem length_sortedPartnersW_of_isFeasible (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (hμ : mkt.IsFeasible μ) (w : W) :
    (mkt.sortedPartnersW μ w).length = mkt.quotaW w := by
  rw [length_sortedPartnersW, mkt.card_filledW μ hμ w]

/-- Membership in `sortedPartnersM` coincides with membership in `filledM`. -/
@[simp] theorem mem_sortedPartnersM_iff (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (m : M) (x : Option W) :
    x ∈ mkt.sortedPartnersM μ m ↔ x ∈ mkt.filledM μ m := by
  rw [← Multiset.mem_coe, coe_sortedPartnersM]

/-- Membership in `sortedPartnersW` coincides with membership in `filledW`. -/
@[simp] theorem mem_sortedPartnersW_iff (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (w : W) (x : Option M) :
    x ∈ mkt.sortedPartnersW μ w ↔ x ∈ mkt.filledW μ w := by
  rw [← Multiset.mem_coe, coe_sortedPartnersW]
end SortedAPI
/-- Under strict preferences for `m`, for `some w₁` at index `i` and `some w₂` at index `j` with
`i < j`, `some w₁` is strictly preferred to `some w₂`. -/
theorem sortedPartnersM_strict_lt (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (m : M) (hm : (mkt.prefM m).IsStrict) {i j : ℕ}
    (hi : i < (mkt.sortedPartnersM μ m).length) (hj : j < (mkt.sortedPartnersM μ m).length)
    (hij : i < j) {w₁ w₂ : W} (hwi : (mkt.sortedPartnersM μ m)[i] = some w₁)
    (hwj : (mkt.sortedPartnersM μ m)[j] = some w₂) : (mkt.prefM m).lt (some w₂) (some w₁) := by
  classical
  exact sortedPartners_strict_lt_aux hm (mkt.pairwise_sortedPartnersM μ m)
    (fun x ↦ by rw [coe_sortedPartnersM, count_filledM_some]; split_ifs <;> omega) hi hj hij hwi hwj

/-- Under strict preferences for `w`, for `some m₁` at index `i` and `some m₂` at index `j` with
`i < j`, `some m₁` is strictly preferred to `some m₂`. -/
theorem sortedPartnersW_strict_lt (mkt : QuotaMarket M W)
    (μ : Finset (M × W)) (w : W) (hw : (mkt.prefW w).IsStrict) {i j : ℕ}
    (hi : i < (mkt.sortedPartnersW μ w).length) (hj : j < (mkt.sortedPartnersW μ w).length)
    (hij : i < j) {m₁ m₂ : M} (hmi : (mkt.sortedPartnersW μ w)[i] = some m₁)
    (hmj : (mkt.sortedPartnersW μ w)[j] = some m₂) : (mkt.prefW w).lt (some m₂) (some m₁) := by
  classical
  exact sortedPartners_strict_lt_aux hw (mkt.pairwise_sortedPartnersW μ w)
    (fun x ↦ by rw [coe_sortedPartnersW, count_filledW_some]; split_ifs <;> omega) hi hj hij hmi hmj
end QuotaMarket
end MultisetMatching
section Witness
/-- Canonical `2 × 2` strict marriage market witnessing joint satisfiability of `QuotaMarket`,
`IsMarriage`, `IsStrict`, `IsFeasible`, and `IsStable`. -/
@[expose] def witnessMarket : QuotaMarket (Fin 2) (Fin 2) where
  prefM m := Preference.ofScore fun | none => (0 : ℤ) | some w => if w = m then 2 else 1
  prefW w := Preference.ofScore fun | none => (0 : ℤ) | some m => if m = w then 2 else 1
  quotaM _ := 1; quotaW _ := 1

/-- Canonical matching `{(0, 0), (1, 1)}` in `witnessMarket`. -/
@[expose] def witnessMatching : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}

/-- Decidability of proposer preferences in `witnessMarket`. -/
instance instDecidableRelWitnessMarketM (m : Fin 2) : DecidableRel (witnessMarket.prefM m).le :=
  Preference.instDecidableRelOfScore _

/-- Decidability of receiver preferences in `witnessMarket`. -/
instance instDecidableRelWitnessMarketW (w : Fin 2) : DecidableRel (witnessMarket.prefW w).le :=
  Preference.instDecidableRelOfScore _

private lemma witnessScore_strict (k : Fin 2) : (Preference.ofScore fun
    | none => (0 : ℤ) | some j => if j = k then 2 else 1).IsStrict :=
  (Preference.isStrict_ofScore_iff _).mpr fun a b h ↦ by
    rcases a with _ | a <;> rcases b with _ | b <;> dsimp only at h
    · rfl
    · split_ifs at h <;> omega
    · split_ifs at h <;> omega
    · fin_cases a <;> fin_cases b <;> fin_cases k <;> simp_all

/-- `witnessMarket` is a strict marriage market and `witnessMatching` is feasible and stable. -/
theorem witnessMarket_properties :
    witnessMarket.IsMarriage ∧ witnessMarket.IsStrict ∧
      witnessMarket.IsFeasible witnessMatching ∧ witnessMarket.IsStable witnessMatching := by
  have hcardM : ∀ k : Fin 2, (partnersM witnessMatching k).card = 1 := by decide
  have hcardW : ∀ k : Fin 2, (partnersW witnessMatching k).card = 1 := by decide
  have hfeas : witnessMarket.IsFeasible witnessMatching :=
    ⟨fun m ↦ by fin_cases m <;> decide, fun w ↦ by fin_cases w <;> decide⟩
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ⟨witnessScore_strict, witnessScore_strict⟩, hfeas,
    ⟨hfeas, ⟨fun m ⟨τ, hτ, hlt⟩ ↦ ?_, fun w ⟨τ, hτ, hlt⟩ ↦ ?_⟩,
      fun m w ⟨hmem, ⟨τ, hτ, hlt⟩, _⟩ ↦ ?_⟩⟩
  · rcases τ with _ | τ
    · rw [QuotaMarket.mem_filledM_none, hcardM m] at hτ; exact Nat.lt_irrefl 1 hτ
    · fin_cases m <;> fin_cases τ <;>
        simp_all [witnessMarket, witnessMatching, QuotaMarket.filledM_def]
  · rcases τ with _ | τ
    · rw [QuotaMarket.mem_filledW_none, hcardW w] at hτ; exact Nat.lt_irrefl 1 hτ
    · fin_cases w <;> fin_cases τ <;>
        simp_all [witnessMarket, witnessMatching, QuotaMarket.filledW_def]
  · rcases τ with _ | τ
    · rw [QuotaMarket.mem_filledM_none, hcardM m] at hτ; exact Nat.lt_irrefl 1 hτ
    · fin_cases m <;> fin_cases w <;> fin_cases τ <;>
        simp_all [witnessMarket, witnessMatching, QuotaMarket.filledM_def]

example : let mkt : QuotaMarket (Fin 2) (Fin 2) :=
      { prefM := witnessMarket.prefM, prefW := witnessMarket.prefW,
        quotaM := fun _ ↦ 0, quotaW := fun _ ↦ 0 }
    ¬ mkt.IsStable witnessMatching ∧ ¬ mkt.IsStableMultiset witnessMatching.val := by
  intro mkt
  have hcard : (partnersM witnessMatching 0).card = 1 := by decide
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := h.1.1 0
    simp only [mkt, hcard] at h0; omega
  · have h0 := h.1.1 0
    rw [partnersMultisetM_val, Finset.card_val, hcard] at h0
    simp only [mkt] at h0; omega
end Witness

end PaperLib.MatchingMarket
