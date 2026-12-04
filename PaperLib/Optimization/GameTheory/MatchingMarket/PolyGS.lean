module

public import PaperLib.Optimization.GameTheory.MatchingMarket.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.SetTheory.Cardinal.Order

/-!
# Polygamous Gale–Shapley Algorithm

Formalizes the nondeterministic (order-parametric) polygamous Gale–Shapley deferred acceptance
algorithm on two-sided quota markets (`QuotaMarket`), proves termination via a strictly decreasing
natural-number potential function, establishes the inductive invariants, proves feasibility and
stability of every terminal state (including under tie-breaking refinements), and provides a
computable deterministic execution engine `polyGSExec`.

## Main declarations

- `PaperLib.MatchingMarket.PolyGSState`: execution state recording proposals, current engagements,
  and self-matched slots, with `init`, `manEngaged`, `usedQuotaM`, `toMatching`, `potential`, and
  `IsTerminal`.
- `PaperLib.MatchingMarket.PolyGSStep`: four-branch transition relation (`proposeSelf`,
  `proposeAcceptFree`, `proposeSwap`, `proposeReject`).
- `PaperLib.MatchingMarket.PolyGSInvariant`: loop invariant preserved along `PolyGSStep` and
  implying feasibility and stability at terminal states
  (`PolyGSInvariant.isFeasible_and_isStable`).
- `PaperLib.MatchingMarket.polyGS`: noncomputable terminal matching with `polyGS_spec`,
  `polyGS_isFeasible`, `polyGS_isStable`, `exists_isFeasible_isStable`, and
  `polyGS_tieBreak_isStable`.
- `PaperLib.MatchingMarket.polyGSExec`: computable execution engine with
  `polyGSExec_reaches_terminal`, `polyGSExec_isFeasible`, `polyGSExec_isStable`, and
  `witnessMarket_polyGSExec`.
-/

public section

namespace PaperLib.MatchingMarket

section State

variable {M W : Type*}

/-- Execution state of the polygamous Gale–Shapley algorithm with `M` proposing to `W`. -/
@[ext] structure PolyGSState (M W : Type*) where
  /-- Set of agents in `W` to whom `m : M` has proposed so far. -/
  proposed : M → Finset W
  /-- Set of agents in `M` currently tentatively engaged to `w : W`. -/
  engaged : W → Finset M
  /-- Number of capacity slots of `m : M` committed to remaining unmatched. -/
  selfMatches : M → ℕ

namespace PolyGSState

/-- Initial state with no proposals, no engagements, and zero self-matches. -/
def init : PolyGSState M W where
  proposed := fun _ ↦ ∅
  engaged := fun _ ↦ ∅
  selfMatches := fun _ ↦ 0

/-- Proposals in `PolyGSState.init` are empty. -/
@[simp, grind =] theorem init_proposed (m : M) :
    (init : PolyGSState M W).proposed m = ∅ := by rfl

/-- Engagements in `PolyGSState.init` are empty. -/
@[simp, grind =] theorem init_engaged (w : W) :
    (init : PolyGSState M W).engaged w = ∅ := by rfl

/-- Self-matches in `PolyGSState.init` are zero. -/
@[simp, grind =] theorem init_selfMatches (m : M) :
    (init : PolyGSState M W).selfMatches m = 0 := by rfl

/-- Set of agents in `W` currently engaged to `m : M`. -/
def manEngaged [Fintype W] [DecidableEq M] (s : PolyGSState M W) (m : M) : Finset W :=
  Finset.univ.filter (fun w ↦ m ∈ s.engaged w)

/-- Definitional unfolding of `manEngaged`. -/
theorem manEngaged_def [Fintype W] [DecidableEq M] (s : PolyGSState M W) (m : M) :
    s.manEngaged m = Finset.univ.filter (fun w ↦ m ∈ s.engaged w) := by rfl

/-- Membership in `s.manEngaged m`. -/
@[simp, grind =] theorem mem_manEngaged [Fintype W] [DecidableEq M] (s : PolyGSState M W)
    (m : M) (w : W) : w ∈ s.manEngaged m ↔ m ∈ s.engaged w := by simp [manEngaged_def]

/-- In `PolyGSState.init`, `manEngaged m` is empty. -/
@[simp] theorem manEngaged_init [Fintype W] [DecidableEq M] (m : M) :
    (init : PolyGSState M W).manEngaged m = ∅ := by ext w; simp

/-- Total capacity of `m : M` currently committed to tentative engagements or self-matches. -/
def usedQuotaM [Fintype W] [DecidableEq M] (s : PolyGSState M W) (m : M) : ℕ :=
  (s.manEngaged m).card + s.selfMatches m

/-- Definitional unfolding of `usedQuotaM`. -/
theorem usedQuotaM_def [Fintype W] [DecidableEq M] (s : PolyGSState M W) (m : M) :
    s.usedQuotaM m = (s.manEngaged m).card + s.selfMatches m := by rfl

/-- In `PolyGSState.init`, `usedQuotaM m` is zero. -/
@[simp] theorem usedQuotaM_init [Fintype W] [DecidableEq M] (m : M) :
    (init : PolyGSState M W).usedQuotaM m = 0 := by simp [usedQuotaM_def]

/-- Current matching `Finset (M × W)` induced by tentative engagements. -/
def toMatching [Fintype M] [Fintype W] [DecidableEq M] (s : PolyGSState M W) : Finset (M × W) :=
  (Finset.univ.product Finset.univ).filter (fun p ↦ p.1 ∈ s.engaged p.2)

/-- Definitional unfolding of `toMatching`. -/
theorem toMatching_def [Fintype M] [Fintype W] [DecidableEq M] (s : PolyGSState M W) :
    s.toMatching = (Finset.univ.product Finset.univ).filter (fun p ↦ p.1 ∈ s.engaged p.2) :=
  by rfl

/-- Membership in `s.toMatching`. -/
@[simp, grind =] theorem mem_toMatching [Fintype M] [Fintype W] [DecidableEq M]
    (s : PolyGSState M W) (m : M) (w : W) : (m, w) ∈ s.toMatching ↔ m ∈ s.engaged w := by
  simp [toMatching_def, Finset.mem_product]

/-- In `PolyGSState.init`, `toMatching` is empty. -/
@[simp] theorem toMatching_init [Fintype M] [Fintype W] [DecidableEq M] :
    (init : PolyGSState M W).toMatching = ∅ := by ext ⟨m, w⟩; simp

/-- Partners in `W` of `m : M` under `s.toMatching` coincide with `s.manEngaged m`. -/
@[simp] theorem partnersM_toMatching [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (s : PolyGSState M W) (m : M) :
    partnersM s.toMatching m = s.manEngaged m := by ext w; simp [mem_partnersM]

/-- Partners in `M` of `w : W` under `s.toMatching` coincide with `s.engaged w`. -/
@[simp] theorem partnersW_toMatching [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (s : PolyGSState M W) (w : W) :
    partnersW s.toMatching w = s.engaged w := by ext m; simp [mem_partnersW]

/-- Natural-number termination potential counting unproposed pairs and remaining self-matches. -/
def potential (s : PolyGSState M W) (mkt : QuotaMarket M W) [Fintype M] [Fintype W] : ℕ :=
  (∑ m : M, (Fintype.card W - (s.proposed m).card)) +
    (∑ m : M, (mkt.quotaM m - s.selfMatches m))

/-- Definitional unfolding of `potential`. -/
theorem potential_def (s : PolyGSState M W) (mkt : QuotaMarket M W) [Fintype M] [Fintype W] :
    s.potential mkt = (∑ m : M, (Fintype.card W - (s.proposed m).card)) +
      (∑ m : M, (mkt.quotaM m - s.selfMatches m)) := by rfl

/-- In `PolyGSState.init`, `potential` equals `Fintype.card M * Fintype.card W +
∑ m, mkt.quotaM m`. -/
@[simp] theorem potential_init (mkt : QuotaMarket M W) [Fintype M] [Fintype W] :
    (init : PolyGSState M W).potential mkt =
      Fintype.card M * Fintype.card W + ∑ m : M, mkt.quotaM m := by simp [potential_def]

/-- Termination predicate: every proposer has filled all `mkt.quotaM m` capacity slots. -/
def IsTerminal (mkt : QuotaMarket M W) [Fintype W] [DecidableEq M]
    (s : PolyGSState M W) : Prop :=
  ∀ m, s.usedQuotaM m = mkt.quotaM m

/-- Definitional unfolding of `IsTerminal`. -/
theorem isTerminal_def (mkt : QuotaMarket M W) [Fintype W]
    [DecidableEq M] (s : PolyGSState M W) :
    s.IsTerminal mkt ↔ ∀ m, s.usedQuotaM m = mkt.quotaM m := Iff.rfl

end PolyGSState

end State

section StepAndInvariant

variable {M W : Type*}

/-- Nondeterministic transition relation of the polygamous Gale–Shapley algorithm. -/
inductive PolyGSStep (mkt : QuotaMarket M W) [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] : PolyGSState M W → PolyGSState M W → Prop
  | proposeSelf (s : PolyGSState M W) (m : M)
      (hq : s.usedQuotaM m < mkt.quotaM m)
      (hprop : ∀ w, (mkt.prefM m).Acceptable w → w ∈ s.proposed m) :
      PolyGSStep mkt s
        { s with selfMatches := Function.update s.selfMatches m (s.selfMatches m + 1) }
  | proposeAcceptFree (s : PolyGSState M W) (m : M) (w : W)
      (hqM : s.usedQuotaM m < mkt.quotaM m)
      (hnotprop : w ∉ s.proposed m)
      (haccM : (mkt.prefM m).Acceptable w)
      (hmax : ∀ w', w' ∉ s.proposed m → (mkt.prefM m).Acceptable w' →
        (mkt.prefM m).le (some w') (some w))
      (haccW : (mkt.prefW w).Acceptable m)
      (hqW : (s.engaged w).card < mkt.quotaW w) :
      PolyGSStep mkt s
        { s with
          proposed := Function.update s.proposed m (insert w (s.proposed m))
          engaged := Function.update s.engaged w (insert m (s.engaged w)) }
  | proposeSwap (s : PolyGSState M W) (m : M) (w : W) (m' : M)
      (hqM : s.usedQuotaM m < mkt.quotaM m)
      (hnotprop : w ∉ s.proposed m)
      (haccM : (mkt.prefM m).Acceptable w)
      (hmax : ∀ w', w' ∉ s.proposed m → (mkt.prefM m).Acceptable w' →
        (mkt.prefM m).le (some w') (some w))
      (hqW : (s.engaged w).card = mkt.quotaW w)
      (hm' : m' ∈ s.engaged w)
      (hmin : ∀ m'', m'' ∈ s.engaged w → (mkt.prefW w).le (some m') (some m''))
      (hlt : (mkt.prefW w).lt (some m') (some m)) :
      PolyGSStep mkt s
        { s with
          proposed := Function.update s.proposed m (insert w (s.proposed m))
          engaged := Function.update s.engaged w (insert m ((s.engaged w).erase m')) }
  | proposeReject (s : PolyGSState M W) (m : M) (w : W)
      (hqM : s.usedQuotaM m < mkt.quotaM m)
      (hnotprop : w ∉ s.proposed m)
      (haccM : (mkt.prefM m).Acceptable w)
      (hmax : ∀ w', w' ∉ s.proposed m → (mkt.prefM m).Acceptable w' →
        (mkt.prefM m).le (some w') (some w))
      (hrej : ¬ (mkt.prefW w).Acceptable m ∨
        ((s.engaged w).card = mkt.quotaW w ∧
          ∀ m'' ∈ s.engaged w, (mkt.prefW w).le (some m) (some m''))) :
      PolyGSStep mkt s
        { s with proposed := Function.update s.proposed m (insert w (s.proposed m)) }

/-- Inductive loop invariant for `PolyGSStep`. -/
structure PolyGSInvariant (mkt : QuotaMarket M W) [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] (s : PolyGSState M W) : Prop where
  /-- Every engaged pair has been proposed. -/
  engaged_subset_proposed : ∀ m w, m ∈ s.engaged w → w ∈ s.proposed m
  /-- Every engaged pair is mutually acceptable. -/
  engaged_acceptable :
    ∀ m w, m ∈ s.engaged w → (mkt.prefM m).Acceptable w ∧ (mkt.prefW w).Acceptable m
  /-- Each proposer's used quota does not exceed their quota. -/
  quotaM_le : ∀ m, s.usedQuotaM m ≤ mkt.quotaM m
  /-- Each receiver's engaged count does not exceed their quota. -/
  quotaW_le : ∀ w, (s.engaged w).card ≤ mkt.quotaW w
  /-- Any proposer with positive self-matches has proposed to all acceptable women. -/
  selfMatches_implies_proposed :
    ∀ m, 0 < s.selfMatches m → ∀ w, (mkt.prefM m).Acceptable w → w ∈ s.proposed m
  /-- Every rejected proposal is either unacceptable to the receiver or dominated by full quota. -/
  rejected_woman_monotone : ∀ m w, w ∈ s.proposed m → m ∉ s.engaged w →
    ¬ (mkt.prefW w).Acceptable m ∨
      ((s.engaged w).card = mkt.quotaW w ∧
        ∀ m' ∈ s.engaged w, (mkt.prefW w).le (some m) (some m'))
  /-- Proposers propose to acceptable partners in weakly decreasing preference order. -/
  proposed_order : ∀ m w₁ w₂,
    w₁ ∈ s.proposed m → w₂ ∉ s.proposed m → (mkt.prefM m).Acceptable w₂ →
      (mkt.prefM m).le (some w₂) (some w₁)

/-- `PolyGSState.init` satisfies `PolyGSInvariant`. -/
theorem polyGSInvariant_init (mkt : QuotaMarket M W) [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] : PolyGSInvariant mkt PolyGSState.init where
  engaged_subset_proposed _ _ h := by simp at h
  engaged_acceptable _ _ h := by simp at h
  quotaM_le _ := by simp
  quotaW_le _ := by simp
  selfMatches_implies_proposed _ h := by simp at h
  rejected_woman_monotone _ _ h := by simp at h
  proposed_order _ _ _ h := by simp at h

private lemma manEngaged_update_insert [Fintype W] [DecidableEq M] [DecidableEq W]
    (s : PolyGSState M W) (m : M) (w : W) (p' : M → Finset W) (sm' : M → ℕ)
    (hnot : m ∉ s.engaged w) :
    (PolyGSState.mk p' (Function.update s.engaged w (insert m (s.engaged w))) sm').manEngaged m =
      insert w (s.manEngaged m) ∧
      (∀ m₀ ≠ m, (PolyGSState.mk p'
        (Function.update s.engaged w (insert m (s.engaged w))) sm').manEngaged m₀ =
        s.manEngaged m₀) ∧
      ((PolyGSState.mk p'
        (Function.update s.engaged w (insert m (s.engaged w))) sm').manEngaged m).card =
        (s.manEngaged m).card + 1 := by
  have hm_eq : (PolyGSState.mk p'
      (Function.update s.engaged w (insert m (s.engaged w))) sm').manEngaged m =
      insert w (s.manEngaged m) := by
    ext w'; simp only [PolyGSState.mem_manEngaged, Function.update_apply, Finset.mem_insert]
    split_ifs with hw <;> simp [hw]
  have hm_ne : ∀ m₀ ≠ m, (PolyGSState.mk p'
      (Function.update s.engaged w (insert m (s.engaged w))) sm').manEngaged m₀ =
      s.manEngaged m₀ := by
    intro m₀ hm₀; ext w'; simp only [PolyGSState.mem_manEngaged, Function.update_apply]
    split_ifs with hw <;> simp [hw, hm₀]
  exact ⟨hm_eq, hm_ne, hm_eq ▸ Finset.card_insert_of_notMem (by simpa using hnot)⟩

private lemma manEngaged_update_swap [Fintype W] [DecidableEq M] [DecidableEq W]
    (s : PolyGSState M W) (m m' : M) (w : W) (p' : M → Finset W) (sm' : M → ℕ)
    (hnot : m ∉ s.engaged w) (hm' : m' ∈ s.engaged w) :
    (PolyGSState.mk p'
      (Function.update s.engaged w (insert m ((s.engaged w).erase m'))) sm').manEngaged m =
      insert w (s.manEngaged m) ∧
      (PolyGSState.mk p'
        (Function.update s.engaged w (insert m ((s.engaged w).erase m'))) sm').manEngaged m' =
        (s.manEngaged m').erase w ∧
      (∀ m₀, m₀ ≠ m → m₀ ≠ m' → (PolyGSState.mk p'
        (Function.update s.engaged w (insert m ((s.engaged w).erase m'))) sm').manEngaged m₀ =
        s.manEngaged m₀) ∧
      ((PolyGSState.mk p'
        (Function.update s.engaged w (insert m ((s.engaged w).erase m'))) sm').manEngaged m).card =
        (s.manEngaged m).card + 1 := by
  have hm_ne_m' : m ≠ m' := fun h ↦ hnot (h ▸ hm')
  have hm_eq : (PolyGSState.mk p'
      (Function.update s.engaged w (insert m ((s.engaged w).erase m'))) sm').manEngaged m =
      insert w (s.manEngaged m) := by
    ext w'; simp only [PolyGSState.mem_manEngaged, Function.update_apply, Finset.mem_insert]
    split_ifs with hw <;> simp [hw]
  have hm'_eq : (PolyGSState.mk p'
      (Function.update s.engaged w (insert m ((s.engaged w).erase m'))) sm').manEngaged m' =
      (s.manEngaged m').erase w := by
    ext w'; simp only [PolyGSState.mem_manEngaged, Function.update_apply, Finset.mem_erase]
    split_ifs with hw <;> simp [hw, hm_ne_m'.symm]
  have hm_other : ∀ m₀, m₀ ≠ m → m₀ ≠ m' → (PolyGSState.mk p'
      (Function.update s.engaged w (insert m ((s.engaged w).erase m'))) sm').manEngaged m₀ =
      s.manEngaged m₀ := by
    intro m₀ h1 h2; ext w'; simp only [PolyGSState.mem_manEngaged, Function.update_apply]
    split_ifs with hw <;> simp [hw, h1, h2]
  exact ⟨hm_eq, hm'_eq, hm_other, hm_eq ▸ Finset.card_insert_of_notMem (by simpa using hnot)⟩

private lemma proposed_order_insert {M W : Type*} [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (prop : M → Finset W)
    (hord : ∀ m w₁ w₂, w₁ ∈ prop m → w₂ ∉ prop m → (mkt.prefM m).Acceptable w₂ →
      (mkt.prefM m).le (some w₂) (some w₁))
    (m : M) (w : W)
    (hmax : ∀ w', w' ∉ prop m → (mkt.prefM m).Acceptable w' →
      (mkt.prefM m).le (some w') (some w)) :
    ∀ m₀ w₁ w₂, w₁ ∈ Function.update prop m (insert w (prop m)) m₀ →
      w₂ ∉ Function.update prop m (insert w (prop m)) m₀ →
      (mkt.prefM m₀).Acceptable w₂ → (mkt.prefM m₀).le (some w₂) (some w₁) := by
  intro m₀ w₁ w₂ hw₁ hw₂ hacc
  by_cases hm₀ : m₀ = m
  · subst hm₀
    rw [Function.update_self] at hw₁ hw₂
    have hw₂_not : w₂ ∉ prop m₀ := fun h ↦ hw₂ (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.mp hw₁ with rfl | hw₁'
    · exact hmax w₂ hw₂_not hacc
    · exact hord m₀ w₁ w₂ hw₁' hw₂_not hacc
  · rw [Function.update_of_ne hm₀] at hw₁ hw₂
    exact hord m₀ w₁ w₂ hw₁ hw₂ hacc

private lemma selfMatches_proposed_insert {M W : Type*} [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (prop : M → Finset W) (sm : M → ℕ)
    (hsm_prop : ∀ m, 0 < sm m → ∀ w, (mkt.prefM m).Acceptable w → w ∈ prop m)
    (m : M) (w : W) :
    ∀ m₀, 0 < sm m₀ → ∀ w₀, (mkt.prefM m₀).Acceptable w₀ →
      w₀ ∈ Function.update prop m (insert w (prop m)) m₀ := by
  intro m₀ hsm w₀ hw₀
  by_cases hm₀ : m₀ = m
  · subst hm₀; rw [Function.update_self]; exact Finset.mem_insert_of_mem (hsm_prop m₀ hsm w₀ hw₀)
  · rw [Function.update_of_ne hm₀]; exact hsm_prop m₀ hsm w₀ hw₀

private lemma engaged_subset_proposed_insert {M W : Type*} [DecidableEq M] [DecidableEq W]
    (prop : M → Finset W) (eng : W → Finset M)
    (hsub : ∀ m w, m ∈ eng w → w ∈ prop m) (m : M) (w : W) (S : Finset M)
    (hS : ∀ m₀ ∈ S, m₀ = m ∨ m₀ ∈ eng w) :
    ∀ m₀ w₀, m₀ ∈ Function.update eng w S w₀ →
      w₀ ∈ Function.update prop m (insert w (prop m)) m₀ := by
  intro m₀ w₀ hm₀
  by_cases hw₀ : w₀ = w
  · subst hw₀; rw [Function.update_self] at hm₀
    rcases hS m₀ hm₀ with rfl | hm₀'
    · rw [Function.update_self]; exact Finset.mem_insert_self w₀ _
    · by_cases hm₀'' : m₀ = m
      · subst hm₀''; rw [Function.update_self]; exact Finset.mem_insert_self w₀ _
      · rw [Function.update_of_ne hm₀'']; exact hsub m₀ w₀ hm₀'
  · rw [Function.update_of_ne hw₀] at hm₀
    by_cases hm₀' : m₀ = m
    · subst hm₀'; rw [Function.update_self]; exact Finset.mem_insert_of_mem (hsub m₀ w₀ hm₀)
    · rw [Function.update_of_ne hm₀']; exact hsub m₀ w₀ hm₀

private lemma rejected_woman_monotone_update {M W : Type*} [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W) (prop : M → Finset W) (eng : W → Finset M)
    (hrej : ∀ m w, w ∈ prop m → m ∉ eng w → ¬ (mkt.prefW w).Acceptable m ∨
      (eng w).card = mkt.quotaW w ∧ ∀ m' ∈ eng w, (mkt.prefW w).le (some m) (some m'))
    (m : M) (w : W) (S : Finset M) (hmS : m ∈ S)
    (hw_rej : ∀ m₀, m₀ ∉ S → w ∈ prop m₀ → ¬ (mkt.prefW w).Acceptable m₀ ∨
      S.card = mkt.quotaW w ∧ ∀ m' ∈ S, (mkt.prefW w).le (some m₀) (some m')) :
    ∀ m₀ w₀, w₀ ∈ Function.update prop m (insert w (prop m)) m₀ →
      m₀ ∉ Function.update eng w S w₀ → ¬ (mkt.prefW w₀).Acceptable m₀ ∨
      (Function.update eng w S w₀).card = mkt.quotaW w₀ ∧
        ∀ m' ∈ Function.update eng w S w₀, (mkt.prefW w₀).le (some m₀) (some m') := by
  intro m₀ w₀ hw₀ hm₀
  by_cases hm₀' : m₀ = m <;> by_cases hw₀' : w₀ = w
  · subst hm₀' hw₀'; rw [Function.update_self] at hm₀; exact absurd hmS hm₀
  · subst hm₀'; rw [Function.update_self] at hw₀; rw [Function.update_of_ne hw₀'] at hm₀ ⊢
    exact hrej m₀ w₀ (Finset.mem_of_mem_insert_of_ne hw₀ hw₀') hm₀
  · subst hw₀'; rw [Function.update_of_ne hm₀'] at hw₀; rw [Function.update_self] at hm₀ ⊢
    exact hw_rej m₀ hm₀ hw₀
  · rw [Function.update_of_ne hm₀'] at hw₀; rw [Function.update_of_ne hw₀'] at hm₀ ⊢
    exact hrej m₀ w₀ hw₀ hm₀

private lemma engaged_acceptable_update {M W : Type*} [DecidableEq W]
    (mkt : QuotaMarket M W) (eng : W → Finset M)
    (hacc : ∀ m w, m ∈ eng w → (mkt.prefM m).Acceptable w ∧ (mkt.prefW w).Acceptable m)
    (w : W) (S : Finset M)
    (hS : ∀ m₀ ∈ S, (mkt.prefM m₀).Acceptable w ∧ (mkt.prefW w).Acceptable m₀) :
    ∀ m₀ w₀, m₀ ∈ Function.update eng w S w₀ →
      (mkt.prefM m₀).Acceptable w₀ ∧ (mkt.prefW w₀).Acceptable m₀ := by
  intro m₀ w₀ hm₀
  by_cases hw₀ : w₀ = w
  · subst hw₀; rw [Function.update_self] at hm₀; exact hS m₀ hm₀
  · rw [Function.update_of_ne hw₀] at hm₀; exact hacc m₀ w₀ hm₀

private lemma quotaW_le_update {M W : Type*} [DecidableEq W]
    (mkt : QuotaMarket M W) (eng : W → Finset M) (hq : ∀ w, (eng w).card ≤ mkt.quotaW w)
    (w : W) (S : Finset M) (hS : S.card ≤ mkt.quotaW w) :
    ∀ w₀, (Function.update eng w S w₀).card ≤ mkt.quotaW w₀ := by
  intro w₀
  by_cases hw₀ : w₀ = w
  · subst hw₀; rw [Function.update_self]; exact hS
  · rw [Function.update_of_ne hw₀]; exact hq w₀

/-- `PolyGSInvariant` is preserved by every `PolyGSStep` transition. -/
theorem PolyGSInvariant.step {mkt : QuotaMarket M W} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] {s s' : PolyGSState M W}
    (hs : PolyGSInvariant mkt s) (hstep : PolyGSStep mkt s s') :
    PolyGSInvariant mkt s' := by
  cases hstep with
  | proposeSelf m hq hprop =>
    refine ⟨hs.engaged_subset_proposed, hs.engaged_acceptable, fun m₀ ↦ ?_, hs.quotaW_le,
      fun m₀ hsm w hw ↦ ?_, hs.rejected_woman_monotone, hs.proposed_order⟩
    · by_cases hm₀ : m₀ = m
      · subst hm₀; rw [PolyGSState.usedQuotaM_def]
        change ((PolyGSState.mk s.proposed s.engaged
          (Function.update s.selfMatches m₀ (s.selfMatches m₀ + 1))).manEngaged m₀).card +
          Function.update s.selfMatches m₀ (s.selfMatches m₀ + 1) m₀ ≤ mkt.quotaM m₀
        have hman : (PolyGSState.mk s.proposed s.engaged
            (Function.update s.selfMatches m₀ (s.selfMatches m₀ + 1))).manEngaged m₀ =
            s.manEngaged m₀ := rfl
        rw [hman, Function.update_self]
        have := hs.quotaM_le m₀; rw [PolyGSState.usedQuotaM_def] at this hq; omega
      · simp only [PolyGSState.usedQuotaM_def, Function.update_of_ne hm₀]; exact hs.quotaM_le m₀
    · by_cases hm₀ : m₀ = m
      · subst hm₀; exact hprop w hw
      · exact hs.selfMatches_implies_proposed m₀
          (by simpa [Function.update_of_ne hm₀] using hsm) w hw
  | proposeAcceptFree m w hqM hnotprop haccM hmax haccW hqW =>
    have hm_not_eng : m ∉ s.engaged w := fun h ↦ hnotprop (hs.engaged_subset_proposed m w h)
    obtain ⟨_, hm_ne, hcardM⟩ := manEngaged_update_insert s m w
      (Function.update s.proposed m (insert w (s.proposed m))) s.selfMatches hm_not_eng
    refine ⟨engaged_subset_proposed_insert s.proposed s.engaged hs.engaged_subset_proposed m w
        (insert m (s.engaged w)) (fun _ ↦ Finset.mem_insert.mp),
      engaged_acceptable_update mkt s.engaged hs.engaged_acceptable w (insert m (s.engaged w))
        (fun m₀ h ↦ (Finset.mem_insert.mp h).elim (fun e ↦ e ▸ ⟨haccM, haccW⟩)
          (fun h' ↦ hs.engaged_acceptable m₀ w h')),
      fun m₀ ↦ ?_, quotaW_le_update mkt s.engaged hs.quotaW_le w _
        (by rw [Finset.card_insert_of_notMem hm_not_eng]; omega),
      selfMatches_proposed_insert mkt s.proposed s.selfMatches hs.selfMatches_implies_proposed m w,
      rejected_woman_monotone_update mkt s.proposed s.engaged hs.rejected_woman_monotone m w
        (insert m (s.engaged w)) (Finset.mem_insert_self m _) (fun m₀ hm₀ hw₀ ↦
          (hs.rejected_woman_monotone m₀ w hw₀ (fun h ↦ hm₀ (Finset.mem_insert_of_mem h))).elim
            Or.inl (fun ⟨hfull, _⟩ ↦ by omega)),
      proposed_order_insert mkt s.proposed hs.proposed_order m w hmax⟩
    rw [PolyGSState.usedQuotaM_def]; by_cases hm₀ : m₀ = m
    · subst hm₀; dsimp only at hcardM ⊢; rw [hcardM]
      have := hs.quotaM_le m₀; rw [PolyGSState.usedQuotaM_def] at this hqM; omega
    · dsimp only; rw [hm_ne m₀ hm₀]; exact hs.quotaM_le m₀
  | proposeSwap m w m' hqM hnotprop haccM hmax hqW hm' hmin hlt =>
    have hm_not_eng : m ∉ s.engaged w := fun h ↦ hnotprop (hs.engaged_subset_proposed m w h)
    have hcard_swap : (insert m ((s.engaged w).erase m')).card = mkt.quotaW w := by
      have hnot_er : m ∉ (s.engaged w).erase m' := fun h ↦ hm_not_eng (Finset.erase_subset _ _ h)
      have hpos : 0 < (s.engaged w).card := Finset.card_pos.mpr ⟨m', hm'⟩
      rw [Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hm']; omega
    have haccW_m : (mkt.prefW w).Acceptable m := (mkt.prefW w).acceptable_def m |>.mpr
      ((mkt.prefW w).lt_trans ((mkt.prefW w).acceptable_def m' |>.mp
        (hs.engaged_acceptable m' w hm').2) hlt)
    obtain ⟨_, hm'_eq, hm_other, hcardM⟩ := manEngaged_update_swap s m m' w
      (Function.update s.proposed m (insert w (s.proposed m))) s.selfMatches hm_not_eng hm'
    refine ⟨engaged_subset_proposed_insert s.proposed s.engaged hs.engaged_subset_proposed m w
        (insert m ((s.engaged w).erase m'))
        (fun m₀ h ↦ (Finset.mem_insert.mp h).imp_right (fun h' ↦ Finset.erase_subset _ _ h')),
      engaged_acceptable_update mkt s.engaged hs.engaged_acceptable w
        (insert m ((s.engaged w).erase m')) (fun m₀ h ↦ (Finset.mem_insert.mp h).elim
          (fun e ↦ e ▸ ⟨haccM, haccW_m⟩)
          (fun h' ↦ hs.engaged_acceptable m₀ w (Finset.erase_subset _ _ h'))),
      fun m₀ ↦ ?_, quotaW_le_update mkt s.engaged hs.quotaW_le w _ hcard_swap.le,
      selfMatches_proposed_insert mkt s.proposed s.selfMatches hs.selfMatches_implies_proposed m w,
      rejected_woman_monotone_update mkt s.proposed s.engaged hs.rejected_woman_monotone m w
        (insert m ((s.engaged w).erase m')) (Finset.mem_insert_self m _) (fun m₀ hm₀ hw₀ ↦ by
          by_cases hm₀_m' : m₀ = m'
          · subst hm₀_m'
            exact Or.inr ⟨hcard_swap, fun m'' hm'' ↦ (Finset.mem_insert.mp hm'').elim
              (fun h ↦ by subst h; exact hlt.1) (fun h ↦ hmin m'' (Finset.erase_subset _ _ h))⟩
          · have hm₀_not : m₀ ∉ s.engaged w := fun h ↦
              hm₀ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hm₀_m', h⟩))
            exact (hs.rejected_woman_monotone m₀ w hw₀ hm₀_not).elim Or.inl fun ⟨_, hle⟩ ↦
              Or.inr ⟨hcard_swap, fun m'' hm'' ↦ (Finset.mem_insert.mp hm'').elim
                (fun h ↦ by subst h; exact (mkt.prefW w).trans (hle m' hm') hlt.1)
                (fun h ↦ hle m'' (Finset.erase_subset _ _ h))⟩),
      proposed_order_insert mkt s.proposed hs.proposed_order m w hmax⟩
    rw [PolyGSState.usedQuotaM_def]; by_cases hm₀ : m₀ = m
    · subst hm₀; dsimp only at hcardM ⊢; rw [hcardM]
      have := hs.quotaM_le m₀; rw [PolyGSState.usedQuotaM_def] at this hqM; omega
    · by_cases hm₀' : m₀ = m'
      · subst hm₀'; dsimp only at hm'_eq ⊢; rw [hm'_eq]
        have := hs.quotaM_le m₀; rw [PolyGSState.usedQuotaM_def] at this
        exact le_trans (Nat.add_le_add_right Finset.card_erase_le _) this
      · dsimp only; rw [hm_other m₀ hm₀ hm₀']; exact hs.quotaM_le m₀
  | proposeReject m w hqM hnotprop haccM hmax hrej =>
    refine ⟨fun m₀ w₀ hm₀ ↦ ?_, hs.engaged_acceptable, hs.quotaM_le, hs.quotaW_le,
      selfMatches_proposed_insert mkt s.proposed s.selfMatches hs.selfMatches_implies_proposed m w,
      fun m₀ w₀ hw₀ hm₀ ↦ ?_, proposed_order_insert mkt s.proposed hs.proposed_order m w hmax⟩
    · have hprop := hs.engaged_subset_proposed m₀ w₀ hm₀
      dsimp only; by_cases hm₀ : m₀ = m
      · subst hm₀; rw [Function.update_self]; exact Finset.mem_insert_of_mem hprop
      · rw [Function.update_of_ne hm₀]; exact hprop
    · dsimp only at hw₀; by_cases hm₀' : m₀ = m
      · subst hm₀'; rw [Function.update_self] at hw₀
        exact (Finset.mem_insert.mp hw₀).elim (fun h ↦ h ▸ hrej)
          (fun hw₀' ↦ hs.rejected_woman_monotone m₀ w₀ hw₀' hm₀)
      · rw [Function.update_of_ne hm₀'] at hw₀; exact hs.rejected_woman_monotone m₀ w₀ hw₀ hm₀

/-- Every state reachable from `PolyGSState.init` satisfies `PolyGSInvariant`. -/
theorem PolyGSInvariant.reflTransGen {mkt : QuotaMarket M W} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] {s : PolyGSState M W}
    (h : Relation.ReflTransGen (PolyGSStep mkt) PolyGSState.init s) :
    PolyGSInvariant mkt s := by
  induction h with
  | refl => exact polyGSInvariant_init mkt
  | tail _ hstep ih => exact ih.step hstep

/-- Every terminal state satisfying `PolyGSInvariant` induces a feasible and stable matching. -/
theorem PolyGSInvariant.isFeasible_and_isStable {mkt : QuotaMarket M W} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] {s : PolyGSState M W}
    (hs : PolyGSInvariant mkt s) (hterm : s.IsTerminal mkt) :
    mkt.IsFeasible s.toMatching ∧ mkt.IsStable s.toMatching := by
  have hfeas : mkt.IsFeasible s.toMatching := by
    rw [mkt.isFeasible_def]
    refine ⟨fun m ↦ ?_, fun w ↦ by rw [PolyGSState.partnersW_toMatching]; exact hs.quotaW_le w⟩
    rw [PolyGSState.partnersM_toMatching]
    have hle := hs.quotaM_le m; rw [PolyGSState.usedQuotaM_def] at hle; omega
  refine ⟨hfeas, ?_⟩
  rw [mkt.isStable_def, mkt.isIndividuallyRational_def]
  refine ⟨hfeas, ⟨fun m ⟨τ, hτ, hlt⟩ ↦ ?_, fun w ⟨τ, hτ, hlt⟩ ↦ ?_⟩, fun m w hbp ↦ ?_⟩
  · rcases τ with _ | w
    · exact (mkt.prefM m).lt_irrefl none hlt
    · rw [mkt.mem_filledM_some, PolyGSState.mem_toMatching] at hτ
      exact (mkt.prefM m).lt_asymm ((mkt.prefM m).acceptable_def w |>.mp
        (hs.engaged_acceptable m w hτ).1) hlt
  · rcases τ with _ | m
    · exact (mkt.prefW w).lt_irrefl none hlt
    · rw [mkt.mem_filledW_some, PolyGSState.mem_toMatching] at hτ
      exact (mkt.prefW w).lt_asymm ((mkt.prefW w).acceptable_def m |>.mp
        (hs.engaged_acceptable m w hτ).2) hlt
  · rw [mkt.isBlockingPair_def, PolyGSState.mem_toMatching,
      (mkt.prefM m).prefersOverSet_def, (mkt.prefW w).prefersOverSet_def] at hbp
    rcases hbp with ⟨hm_not_eng, ⟨τ, hτ, hltM⟩, ⟨σ, hσ, hltW⟩⟩
    have hw_prop : w ∈ s.proposed m := by
      rcases τ with _ | w'
      · rw [mkt.mem_filledM_none, PolyGSState.partnersM_toMatching] at hτ
        have hterm_m := hterm m; rw [PolyGSState.usedQuotaM_def] at hterm_m
        exact hs.selfMatches_implies_proposed m (by omega) w
          ((mkt.prefM m).acceptable_def w |>.mpr hltM)
      · rw [mkt.mem_filledM_some, PolyGSState.mem_toMatching] at hτ
        have hacc_w : (mkt.prefM m).Acceptable w := (mkt.prefM m).acceptable_def w |>.mpr
          ((mkt.prefM m).lt_trans ((mkt.prefM m).acceptable_def w' |>.mp
            (hs.engaged_acceptable m w' hτ).1) hltM)
        by_contra hw_not
        exact hltM.2 (hs.proposed_order m w' w (hs.engaged_subset_proposed m w' hτ) hw_not hacc_w)
    rcases hs.rejected_woman_monotone m w hw_prop hm_not_eng with hnotacc | ⟨hfull, hle⟩
    · rcases σ with _ | m'
      · exact hnotacc ((mkt.prefW w).acceptable_def m |>.mpr hltW)
      · rw [mkt.mem_filledW_some, PolyGSState.mem_toMatching] at hσ
        exact hnotacc ((mkt.prefW w).acceptable_def m |>.mpr ((mkt.prefW w).lt_trans
          ((mkt.prefW w).acceptable_def m' |>.mp (hs.engaged_acceptable m' w hσ).2) hltW))
    · rcases σ with _ | m'
      · rw [mkt.mem_filledW_none, PolyGSState.partnersW_toMatching] at hσ; omega
      · rw [mkt.mem_filledW_some, PolyGSState.mem_toMatching] at hσ; exact hltW.2 (hle m' hσ)

end StepAndInvariant

section TerminationAndExistence

variable {M W : Type*}

private lemma sum_sub_update_add_one {M : Type*} [Fintype M] [DecidableEq M]
    (f g : M → ℕ) (m : M) (hlt : g m < f m) :
    (∑ x : M, (f x - Function.update g m (g m + 1) x)) + 1 = ∑ x : M, (f x - g x) := by
  have h1 := (Finset.add_sum_erase (Finset.univ : Finset M)
    (fun x ↦ f x - Function.update g m (g m + 1) x) (Finset.mem_univ m)).symm
  have h2 := (Finset.add_sum_erase (Finset.univ : Finset M)
    (fun x ↦ f x - g x) (Finset.mem_univ m)).symm
  have hrest : (∑ x ∈ (Finset.univ : Finset M).erase m,
      (f x - Function.update g m (g m + 1) x)) =
      ∑ x ∈ (Finset.univ : Finset M).erase m, (f x - g x) :=
    Finset.sum_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [h1, h2, hrest, Function.update_self]; omega

private lemma sum_sub_card_insert {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W]
    (prop : M → Finset W) (m : M) (w : W) (hnot : w ∉ prop m) :
    (∑ x : M, (Fintype.card W - (Function.update prop m (insert w (prop m)) x).card)) + 1 =
      ∑ x : M, (Fintype.card W - (prop x).card) := by
  have hcard_le : (insert w (prop m)).card ≤ Fintype.card W := Finset.card_le_univ _
  have hcard_ins : (insert w (prop m)).card = (prop m).card + 1 :=
    Finset.card_insert_of_notMem hnot
  have hfn : ∀ x, (Function.update prop m (insert w (prop m)) x).card =
      Function.update (fun x ↦ (prop x).card) m ((prop m).card + 1) x := fun x ↦ by
    by_cases hx : x = m <;> simp [hx, hcard_ins]
  simp_rw [hfn]
  exact sum_sub_update_add_one (fun _ ↦ Fintype.card W) (fun x ↦ (prop x).card) m (by omega)

/-- Every `PolyGSStep` strictly decreases `PolyGSState.potential` by `1`. -/
theorem polyGSStep_potential_add_one {mkt : QuotaMarket M W} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] {s s' : PolyGSState M W}
    (h : PolyGSStep mkt s s') : s'.potential mkt + 1 = s.potential mkt := by
  rw [PolyGSState.potential_def, PolyGSState.potential_def]
  cases h with
  | proposeSelf m hq _ =>
    have hsm_lt : s.selfMatches m < mkt.quotaM m := by
      rw [PolyGSState.usedQuotaM_def] at hq; omega
    dsimp only; rw [add_assoc, sum_sub_update_add_one mkt.quotaM s.selfMatches m hsm_lt]
  | proposeAcceptFree m w _ hnot _ _ _ _ =>
    dsimp only; rw [← sum_sub_card_insert s.proposed m w hnot]; omega
  | proposeSwap m w m' _ hnot _ _ _ _ _ _ =>
    dsimp only; rw [← sum_sub_card_insert s.proposed m w hnot]; omega
  | proposeReject m w _ hnot _ _ _ =>
    dsimp only; rw [← sum_sub_card_insert s.proposed m w hnot]; omega

/-- Every `PolyGSStep` strictly decreases `PolyGSState.potential`. -/
theorem polyGSStep_potential_lt {mkt : QuotaMarket M W} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] {s s' : PolyGSState M W}
    (h : PolyGSStep mkt s s') : s'.potential mkt < s.potential mkt := by
  have := polyGSStep_potential_add_one h; omega

/-- Boolean decision procedure for strict preference `p.lt a b`. -/
def decidePrefLt {α : Type*} (p : Preference α) [DecidableRel p.le] (a b : Option α) :
    Bool :=
  decide (p.le a b) && !decide (p.le b a)

private lemma decidePrefLt_eq_true {α : Type*} (p : Preference α) [DecidableRel p.le]
    (a b : Option α) : decidePrefLt p a b = true ↔ p.lt a b := by
  simp [decidePrefLt, p.lt_def]

/-- Boolean decision procedure for acceptability `p.Acceptable b`. -/
def decideAcceptable {α : Type*} (p : Preference α) [DecidableRel p.le] (b : α) : Bool :=
  decidePrefLt p none (some b)

private lemma decideAcceptable_eq_true {α : Type*} (p : Preference α) [DecidableRel p.le]
    (b : α) : decideAcceptable p b = true ↔ p.Acceptable b := by
  simp [decideAcceptable, decidePrefLt_eq_true, p.acceptable_def]

private def tieLe {α : Type*} (p : Preference α) [LinearOrder α] (a b : α) : Prop :=
  p.lt (some a) (some b) ∨ (p.indiff (some a) (some b) ∧ a ≤ b)

private lemma tieLe_trans {α : Type*} (p : Preference α) [LinearOrder α] {a b c : α}
    (hab : tieLe p a b) (hbc : tieLe p b c) : tieLe p a c := by
  rcases hab with h1 | ⟨h1, hle1⟩ <;> rcases hbc with h2 | ⟨h2, hle2⟩
  · exact Or.inl (p.lt_trans h1 h2)
  · exact Or.inl (p.lt_of_lt_of_le h1 h2.1)
  · exact Or.inl (p.lt_of_le_of_lt h1.1 h2)
  · exact Or.inr ⟨p.indiff_trans h1 h2, _root_.le_trans hle1 hle2⟩

private lemma tieLe_antisymm {α : Type*} (p : Preference α) [LinearOrder α] {a b : α}
    (hab : tieLe p a b) (hba : tieLe p b a) : a = b := by
  rcases hab with h1 | ⟨h1, hle1⟩ <;> rcases hba with h2 | ⟨h2, hle2⟩
  · exact absurd h2 (p.lt_asymm h1)
  · exact absurd h2.1 h1.2
  · exact absurd h1.1 h2.2
  · exact _root_.le_antisymm hle1 hle2

private lemma tieLe_total {α : Type*} (p : Preference α) [LinearOrder α] (a b : α) :
    tieLe p a b ∨ tieLe p b a := by
  by_cases h1 : p.le (some a) (some b) <;> by_cases h2 : p.le (some b) (some a)
  · exact (_root_.le_total a b).elim
      (fun h ↦ Or.inl (Or.inr ⟨⟨h1, h2⟩, h⟩)) (fun h ↦ Or.inr (Or.inr ⟨⟨h2, h1⟩, h⟩))
  · exact Or.inl (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inl ⟨h2, h1⟩)
  · exact (p.total (some a) (some b)).elim (fun h ↦ absurd h h1) (fun h ↦ absurd h h2)

/-- Boolean decision procedure comparing `a` and `b` by `p` with linear-order tie-breaking. -/
def decideTieLe {α : Type*} (p : Preference α) [LinearOrder α] [DecidableRel p.le]
    (a b : α) : Bool :=
  decidePrefLt p (some a) (some b) ||
    (decide (p.le (some a) (some b)) && decide (p.le (some b) (some a)) && decide (a ≤ b))

private lemma decideTieLe_eq_true {α : Type*} (p : Preference α) [LinearOrder α]
    [DecidableRel p.le] (a b : α) : decideTieLe p a b = true ↔ tieLe p a b := by
  simp [decideTieLe, decidePrefLt_eq_true, tieLe, p.indiff_def, and_assoc]

/-- Binary maximum selector for `p` with linear-order tie-breaking. -/
def prefMaxOp {α : Type*} (p : Preference α) [LinearOrder α] [DecidableRel p.le]
    (a b : α) : α :=
  if decideTieLe p a b then b else a

/-- Binary minimum selector for `p` with linear-order tie-breaking. -/
def prefMinOp {α : Type*} (p : Preference α) [LinearOrder α] [DecidableRel p.le]
    (a b : α) : α :=
  if decideTieLe p a b then a else b

/-- Lift a binary operation `op` on `α` to `Option α` with `none` as neutral element. -/
def optFoldOp {α : Type*} (op : α → α → α) : Option α → Option α → Option α
  | none, y => y
  | x, none => x
  | some a, some b => some (op a b)

/-- Commutativity of `optFoldOp op` when `op` is commutative. -/
instance instCommOptFold {α : Type*} (op : α → α → α) [Std.Commutative op] :
    Std.Commutative (optFoldOp op) where
  comm x y := by
    rcases x with _ | a <;> rcases y with _ | b <;> simp [optFoldOp, Std.Commutative.comm]

/-- Associativity of `optFoldOp op` when `op` is associative. -/
instance instAssocOptFold {α : Type*} (op : α → α → α) [Std.Associative op] :
    Std.Associative (optFoldOp op) where
  assoc x y z := by
    rcases x with _ | a <;> rcases y with _ | b <;> rcases z with _ | c <;>
      simp [optFoldOp, Std.Associative.assoc]

private lemma tie_select_comm {α : Type*} (p : Preference α) [LinearOrder α] [DecidableRel p.le]
    (sel : Bool → α → α → α) (hsel : ∀ a b, sel true a b = sel false b a) (a b : α) :
    sel (decideTieLe p a b) a b = sel (decideTieLe p b a) b a := by
  by_cases hab : decideTieLe p a b = true <;> by_cases hba : decideTieLe p b a = true
  · obtain rfl := tieLe_antisymm p ((decideTieLe_eq_true p a b).mp hab)
      ((decideTieLe_eq_true p b a).mp hba)
    rfl
  · simp [hab, hba, hsel]
  · simp [hab, hba, hsel]
  · exact absurd (tieLe_total p a b) (by simp [← decideTieLe_eq_true, hab, hba])

/-- Commutativity of `prefMaxOp p` for `Finset.fold`. -/
instance instCommPrefMax {α : Type*} (p : Preference α) [LinearOrder α]
    [DecidableRel p.le] : Std.Commutative (prefMaxOp p) where
  comm := tie_select_comm p (fun t a b ↦ if t then b else a) (fun _ _ ↦ rfl)

/-- Associativity of `prefMaxOp p` for `Finset.fold`. -/
instance instAssocPrefMax {α : Type*} (p : Preference α) [LinearOrder α]
    [DecidableRel p.le] : Std.Associative (prefMaxOp p) where
  assoc a b c := by
    dsimp only [prefMaxOp]
    by_cases hab : decideTieLe p a b = true <;> by_cases hbc : decideTieLe p b c = true <;>
      by_cases hac : decideTieLe p a c = true <;>
      simp only [hab, hbc, hac, ↓reduceIte, Bool.false_eq_true]
    · exact absurd (tieLe_trans p ((decideTieLe_eq_true p a b).mp hab)
        ((decideTieLe_eq_true p b c).mp hbc)) (by simp [← decideTieLe_eq_true, hac])
    · have hba := (tieLe_total p a b).resolve_left (by simp [← decideTieLe_eq_true, hab])
      have hcb := (tieLe_total p b c).resolve_left (by simp [← decideTieLe_eq_true, hbc])
      exact tieLe_antisymm p (tieLe_trans p hcb hba) ((decideTieLe_eq_true p a c).mp hac)

/-- Commutativity of `prefMinOp p` for `Finset.fold`. -/
instance instCommPrefMin {α : Type*} (p : Preference α) [LinearOrder α]
    [DecidableRel p.le] : Std.Commutative (prefMinOp p) where
  comm := tie_select_comm p (fun t a b ↦ if t then a else b) (fun _ _ ↦ rfl)

/-- Associativity of `prefMinOp p` for `Finset.fold`. -/
instance instAssocPrefMin {α : Type*} (p : Preference α) [LinearOrder α]
    [DecidableRel p.le] : Std.Associative (prefMinOp p) where
  assoc a b c := by
    dsimp only [prefMinOp]
    by_cases hab : decideTieLe p a b = true <;> by_cases hbc : decideTieLe p b c = true <;>
      by_cases hac : decideTieLe p a c = true <;>
      simp only [hab, hbc, hac, ↓reduceIte, Bool.false_eq_true]
    · exact absurd (tieLe_trans p ((decideTieLe_eq_true p a b).mp hab)
        ((decideTieLe_eq_true p b c).mp hbc)) (by simp [← decideTieLe_eq_true, hac])
    · have hba := (tieLe_total p a b).resolve_left (by simp [← decideTieLe_eq_true, hab])
      have hcb := (tieLe_total p b c).resolve_left (by simp [← decideTieLe_eq_true, hbc])
      exact tieLe_antisymm p (tieLe_trans p hcb hba) ((decideTieLe_eq_true p a c).mp hac)

private lemma optFold_none {α : Type*} (op : α → α → α)
    [Std.Commutative op] [Std.Associative op]
    (S : Finset α) (h : S.fold (optFoldOp op) none some = none) : S = ∅ := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a s ha _ =>
    rw [Finset.fold_insert ha] at h
    cases hfold : s.fold (optFoldOp op) none some <;> rw [hfold] at h <;> simp [optFoldOp] at h

private lemma optFold_some {α : Type*} (op : α → α → α) [Std.Commutative op] [Std.Associative op]
    (R : α → α → Prop) (hrefl : ∀ a, R a a) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hclosed : ∀ a b, op a b = a ∨ op a b = b) (hdom : ∀ a b, R a (op a b) ∧ R b (op a b))
    (S : Finset α) {x : α} (h : S.fold (optFoldOp op) none some = some x) :
    x ∈ S ∧ ∀ y ∈ S, R y x := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty => simp at h
  | insert a s ha ih =>
    rw [Finset.fold_insert ha] at h
    cases hfold : s.fold (optFoldOp op) none some with
    | none =>
      rw [hfold] at h; dsimp only [optFoldOp] at h; obtain rfl := Option.some.inj h
      have hemp := optFold_none op s hfold; subst hemp
      exact ⟨Finset.mem_singleton_self a, fun y hy ↦ (Finset.mem_singleton.mp hy) ▸ hrefl a⟩
    | some b =>
      rw [hfold] at h; dsimp only [optFoldOp] at h; obtain rfl := Option.some.inj h
      obtain ⟨hb_mem, hb_dom⟩ := ih hfold
      refine ⟨?_, fun y hy ↦ ?_⟩
      · rcases hclosed a b with hab | hab <;> rw [hab]
        · exact Finset.mem_insert_self a s
        · exact Finset.mem_insert_of_mem hb_mem
      · rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact (hdom y b).1
        · exact htrans (hb_dom y hy') (hdom a b).2

private lemma prefMaxOp_fold_spec {α : Type*} [LinearOrder α] (p : Preference α) [DecidableRel p.le]
    (S : Finset α) {w : α} (h : S.fold (optFoldOp (prefMaxOp p)) none some = some w) :
    w ∈ S ∧ ∀ w' ∈ S, p.le (some w') (some w) := by
  refine optFold_some (prefMaxOp p) (fun a b ↦ p.le (some a) (some b)) (fun a ↦ p.refl _)
    (fun hab hbc ↦ p.trans hab hbc) (fun a b ↦ by dsimp only [prefMaxOp]; split_ifs <;> simp)
    (fun a b ↦ ?_) S h
  dsimp only [prefMaxOp]
  by_cases hab : decideTieLe p a b
  · simp only [hab, ↓reduceIte]
    exact ⟨((decideTieLe_eq_true _ _ _).mp hab).elim (fun x ↦ x.1) (fun x ↦ x.1.1), p.refl _⟩
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    exact ⟨p.refl _, ((tieLe_total p a b).resolve_left
      (by simp [← decideTieLe_eq_true, hab])).elim (fun x ↦ x.1) (fun x ↦ x.1.1)⟩

private lemma prefMinOp_fold_spec {α : Type*} [LinearOrder α] (p : Preference α) [DecidableRel p.le]
    (S : Finset α) {m' : α} (h : S.fold (optFoldOp (prefMinOp p)) none some = some m') :
    m' ∈ S ∧ ∀ m'' ∈ S, p.le (some m') (some m'') := by
  refine optFold_some (prefMinOp p) (fun a b ↦ p.le (some b) (some a)) (fun a ↦ p.refl _)
    (fun hab hbc ↦ p.trans hbc hab) (fun a b ↦ by dsimp only [prefMinOp]; split_ifs <;> simp)
    (fun a b ↦ ?_) S h
  dsimp only [prefMinOp]
  by_cases hab : decideTieLe p a b
  · simp only [hab, ↓reduceIte]
    exact ⟨p.refl _, ((decideTieLe_eq_true _ _ _).mp hab).elim (fun x ↦ x.1) (fun x ↦ x.1.1)⟩
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    exact ⟨((tieLe_total p a b).resolve_left
      (by simp [← decideTieLe_eq_true, hab])).elim (fun x ↦ x.1) (fun x ↦ x.1.1), p.refl _⟩

/-- Deterministic transition executed for a selected active proposer `m`. -/
def pickPolyGSStepForM (mkt : QuotaMarket M W) [Fintype W]
    [LinearOrder M] [LinearOrder W]
    [∀ m, DecidableRel (mkt.prefM m).le] [∀ w, DecidableRel (mkt.prefW w).le]
    (s : PolyGSState M W) (m : M) : PolyGSState M W :=
  let candW := (Finset.univ : Finset W).filter
    (fun w ↦ decide (w ∉ s.proposed m) && decideAcceptable (mkt.prefM m) w)
  match candW.fold (optFoldOp (prefMaxOp (mkt.prefM m))) none some with
  | none => { s with selfMatches := Function.update s.selfMatches m (s.selfMatches m + 1) }
  | some w =>
    let prop' := Function.update s.proposed m (insert w (s.proposed m))
    if decideAcceptable (mkt.prefW w) m then
      if (s.engaged w).card < mkt.quotaW w then
        { s with
          proposed := prop'
          engaged := Function.update s.engaged w (insert m (s.engaged w)) }
      else
        match (s.engaged w).fold (optFoldOp (prefMinOp (mkt.prefW w))) none some with
        | none => { s with proposed := prop' }
        | some m' =>
          if decidePrefLt (mkt.prefW w) (some m') (some m) then
            { s with
              proposed := prop'
              engaged := Function.update s.engaged w (insert m ((s.engaged w).erase m')) }
          else { s with proposed := prop' }
    else { s with proposed := prop' }

section ComputableExec

variable (mkt : QuotaMarket M W) [Fintype M] [Fintype W]
  [LinearOrder M] [LinearOrder W]
  [∀ m, DecidableRel (mkt.prefM m).le] [∀ w, DecidableRel (mkt.prefW w).le]

/-- Deterministic single-step transition selector for polygamous Gale–Shapley. -/
def pickPolyGSStep (s : PolyGSState M W) : Option (PolyGSState M W) :=
  (((Finset.univ : Finset M).filter (fun m ↦ s.usedQuotaM m < mkt.quotaM m)).fold
    (optFoldOp min) none some).map (pickPolyGSStepForM mkt s)

private lemma pickPolyGSStepForM_step (s : PolyGSState M W) (m : M)
    (hm : s.usedQuotaM m < mkt.quotaM m) (hqW : ∀ w, (s.engaged w).card ≤ mkt.quotaW w) :
    PolyGSStep mkt s (pickPolyGSStepForM mkt s m) := by
  dsimp only [pickPolyGSStepForM]
  let candW := (Finset.univ : Finset W).filter
    (fun w ↦ decide (w ∉ s.proposed m) && decideAcceptable (mkt.prefM m) w)
  cases hw_fold : candW.fold (optFoldOp (prefMaxOp (mkt.prefM m))) none some with
  | none =>
    refine PolyGSStep.proposeSelf s m hm (fun w hacc ↦ by
      by_contra hnot
      have hw_in : w ∈ candW := Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, by simp [hnot, hacc, decideAcceptable_eq_true]⟩
      simp [optFold_none (prefMaxOp (mkt.prefM m)) candW hw_fold] at hw_in)
  | some w =>
    obtain ⟨hw_mem, hmax_all⟩ := prefMaxOp_fold_spec (mkt.prefM m) candW hw_fold
    have hw_f := Finset.mem_filter.mp hw_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, decideAcceptable_eq_true] at hw_f
    obtain ⟨hnotprop, haccM⟩ := hw_f.2
    have hmax : ∀ w', w' ∉ s.proposed m → (mkt.prefM m).Acceptable w' →
        (mkt.prefM m).le (some w') (some w) := fun w' h1 h2 ↦ hmax_all w'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ w', by simp [h1, h2, decideAcceptable_eq_true]⟩)
    dsimp only
    by_cases haccW : decideAcceptable (mkt.prefW w) m = true
    · simp only [haccW, ↓reduceIte]; rw [decideAcceptable_eq_true] at haccW
      by_cases hcard : (s.engaged w).card < mkt.quotaW w
      · simp only [hcard, ↓reduceIte]
        exact PolyGSStep.proposeAcceptFree s m w hm hnotprop haccM hmax haccW hcard
      · simp only [hcard, ↓reduceIte]
        have hq_eq : (s.engaged w).card = mkt.quotaW w :=
          Nat.le_antisymm (hqW w) (Nat.le_of_not_lt hcard)
        cases hm'_fold :
            (s.engaged w).fold (optFoldOp (prefMinOp (mkt.prefW w))) none some with
        | none =>
          exact PolyGSStep.proposeReject s m w hm hnotprop haccM hmax
            (Or.inr ⟨hq_eq, fun m'' hm'' ↦ by simp [optFold_none _ _ hm'_fold] at hm''⟩)
        | some m' =>
          dsimp only
          obtain ⟨hm'_mem, hmin_all⟩ := prefMinOp_fold_spec (mkt.prefW w) (s.engaged w) hm'_fold
          by_cases hlt : decidePrefLt (mkt.prefW w) (some m') (some m) = true
          · simp only [hlt, ↓reduceIte]; rw [decidePrefLt_eq_true] at hlt
            exact PolyGSStep.proposeSwap s m w m' hm hnotprop haccM hmax hq_eq hm'_mem hmin_all hlt
          · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
            exact PolyGSStep.proposeReject s m w hm hnotprop haccM hmax
              (Or.inr ⟨hq_eq, fun m'' hm'' ↦ (mkt.prefW w).trans
                (((mkt.prefW w).not_lt_iff_le _ _).mp (by simp [← decidePrefLt_eq_true, hlt]))
                (hmin_all m'' hm'')⟩)
    · simp only [haccW, Bool.false_eq_true, ↓reduceIte]
      exact PolyGSStep.proposeReject s m w hm hnotprop haccM hmax
        (Or.inl (by simp [← decideAcceptable_eq_true, haccW]))

private lemma pickPolyGSStep_some {s s' : PolyGSState M W}
    (hqW : ∀ w, (s.engaged w).card ≤ mkt.quotaW w)
    (h : pickPolyGSStep mkt s = some s') : PolyGSStep mkt s s' := by
  obtain ⟨m, hm_fold, rfl⟩ := Option.map_eq_some_iff.mp h
  exact pickPolyGSStepForM_step mkt s m (Finset.mem_filter.mp (optFold_some min (fun _ _ ↦ True)
    (fun _ ↦ trivial) (fun {_ _ _} _ _ ↦ trivial) (fun a b ↦ min_choice a b)
    (fun _ _ ↦ ⟨trivial, trivial⟩) _ hm_fold).1).2 hqW

private lemma pickPolyGSStep_none {s : PolyGSState M W}
    (hqM : ∀ m, s.usedQuotaM m ≤ mkt.quotaM m)
    (h : pickPolyGSStep mkt s = none) : s.IsTerminal mkt := by
  have hemp := optFold_none min _ (Option.map_eq_none_iff.mp h)
  intro m
  refine Nat.le_antisymm (hqM m) (Nat.le_of_not_lt fun hlt ↦ ?_)
  have hm_in : m ∈ (Finset.univ : Finset M).filter (fun m ↦ s.usedQuotaM m < mkt.quotaM m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ m, hlt⟩
  rw [hemp] at hm_in; simp at hm_in

end ComputableExec

section MarketExec

variable (mkt : QuotaMarket M W) [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]

/-- Any non-terminal state satisfying the quota bounds admits a valid `PolyGSStep` transition. -/
theorem exists_polyGSStep_of_not_isTerminal {s : PolyGSState M W} (hterm : ¬ s.IsTerminal mkt)
    (hqM : ∀ m, s.usedQuotaM m ≤ mkt.quotaM m) (hqW : ∀ w, (s.engaged w).card ≤ mkt.quotaW w) :
    ∃ s', PolyGSStep mkt s s' := by
  classical
  let linM : LinearOrder M := linearOrderOfSTO WellOrderingRel
  let linW : LinearOrder W := linearOrderOfSTO WellOrderingRel
  have heqM : linM.toDecidableEq = ‹DecidableEq M› := Subsingleton.elim _ _
  have heqW : linW.toDecidableEq = ‹DecidableEq W› := Subsingleton.elim _ _
  cases hpick : @pickPolyGSStep M W mkt _ _ linM linW _ _ s with
  | none =>
    exact absurd (@pickPolyGSStep_none M W mkt _ _ linM linW _ _ s
      (by convert hqM) hpick) (by convert hterm)
  | some s' =>
    exact ⟨s', by convert @pickPolyGSStep_some M W mkt _ _ linM linW _ _ s s' hqW hpick⟩

/-- Any invariant state admits a `PolyGSStep` transition whenever it is not terminal. -/
theorem PolyGSInvariant.exists_step {s : PolyGSState M W}
    (hs : PolyGSInvariant mkt s) (hterm : ¬ s.IsTerminal mkt) :
    ∃ s', PolyGSStep mkt s s' :=
  exists_polyGSStep_of_not_isTerminal mkt hterm hs.quotaM_le hs.quotaW_le

private lemma exists_terminal_from (s : PolyGSState M W) (hs : PolyGSInvariant mkt s) :
    ∃ s', Relation.ReflTransGen (PolyGSStep mkt) s s' ∧ s'.IsTerminal mkt := by
  induction hpot : s.potential mkt using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases hterm : s.IsTerminal mkt
    · exact ⟨s, Relation.ReflTransGen.refl, hterm⟩
    · obtain ⟨s₁, hstep⟩ := hs.exists_step mkt hterm
      obtain ⟨s', hrtc, hs'⟩ := ih (s₁.potential mkt) (hpot ▸ polyGSStep_potential_lt hstep)
        s₁ (hs.step hstep) rfl
      exact ⟨s', Relation.ReflTransGen.head hstep hrtc, hs'⟩

/-- Every quota market admits a terminal state reachable from `PolyGSState.init`. -/
theorem exists_terminal_polyGSState :
    ∃ s, Relation.ReflTransGen (PolyGSStep mkt) PolyGSState.init s ∧ s.IsTerminal mkt :=
  exists_terminal_from mkt PolyGSState.init (polyGSInvariant_init mkt)

/-- Noncomputable polygamous Gale–Shapley matching selected from a terminal execution state. -/
noncomputable def polyGS : Finset (M × W) :=
  (Classical.choose (exists_terminal_polyGSState mkt)).toMatching

/-- Specification of `polyGS`: it equals `s.toMatching` for a reachable terminal state `s`. -/
theorem polyGS_spec :
    ∃ s, Relation.ReflTransGen (PolyGSStep mkt) PolyGSState.init s ∧
      s.IsTerminal mkt ∧ polyGS mkt = s.toMatching :=
  ⟨_, (Classical.choose_spec (exists_terminal_polyGSState mkt)).1,
    (Classical.choose_spec (exists_terminal_polyGSState mkt)).2, rfl⟩

/-- The matching `polyGS mkt` is feasible in `mkt`. -/
theorem polyGS_isFeasible : mkt.IsFeasible (polyGS mkt) := by
  obtain ⟨s, hrtc, hterm, hmatch⟩ := polyGS_spec mkt
  rw [hmatch]; exact (PolyGSInvariant.reflTransGen hrtc).isFeasible_and_isStable hterm |>.1

/-- The matching `polyGS mkt` is stable in `mkt`. -/
theorem polyGS_isStable : mkt.IsStable (polyGS mkt) := by
  obtain ⟨s, hrtc, hterm, hmatch⟩ := polyGS_spec mkt
  rw [hmatch]; exact (PolyGSInvariant.reflTransGen hrtc).isFeasible_and_isStable hterm |>.2

/-- Every pair matched in `polyGS mkt` is strictly acceptable to both agents. -/
theorem polyGS_acceptable_of_mem {m : M} {w : W} (hmw : (m, w) ∈ polyGS mkt) :
    (mkt.prefM m).Acceptable w ∧ (mkt.prefW w).Acceptable m := by
  obtain ⟨s, hrtc, _, hmatch⟩ := polyGS_spec mkt
  rw [hmatch, PolyGSState.mem_toMatching] at hmw
  exact (PolyGSInvariant.reflTransGen hrtc).engaged_acceptable m w hmw

end MarketExec

/-- Every finite quota market admits a feasible and stable matching. -/
theorem exists_isFeasible_isStable (mkt : QuotaMarket M W) [Finite M] [Finite W]
    [DecidableEq M] [DecidableEq W] : ∃ μ, mkt.IsFeasible μ ∧ mkt.IsStable μ := by
  have := Fintype.ofFinite M; have := Fintype.ofFinite W
  exact ⟨polyGS mkt, polyGS_isFeasible mkt, polyGS_isStable mkt⟩

/-- Running `polyGS` on any refinement `mkt'` of `mkt` yields a matching feasible and stable in
`mkt`. -/
theorem polyGS_tieBreak_isStable {mkt' mkt : QuotaMarket M W} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] (href : mkt'.Refines mkt) :
    mkt.IsFeasible (polyGS mkt') ∧ mkt.IsStable (polyGS mkt') := by
  have hfeas' := polyGS_isFeasible mkt'; have hstab' := polyGS_isStable mkt'
  rw [QuotaMarket.refines_def] at href
  obtain ⟨hqM, hqW, hpM, hpW⟩ := href
  have hfeas : mkt.IsFeasible (polyGS mkt') := by
    rw [mkt.isFeasible_def]; rw [mkt'.isFeasible_def] at hfeas'
    rw [hqM, hqW] at hfeas'; exact hfeas'
  exact ⟨hfeas, hstab'.of_refines ⟨hqM, hqW, hpM, hpW⟩⟩

/-- Canonical strict tie-breaking refinement of a quota market `mkt`. -/
noncomputable def QuotaMarket.tieBreak (mkt : QuotaMarket M W) : QuotaMarket M W where
  prefM m := (mkt.prefM m).tieBreak
  prefW w := (mkt.prefW w).tieBreak
  quotaM := mkt.quotaM
  quotaW := mkt.quotaW

/-- `mkt.tieBreak` is strict. -/
theorem QuotaMarket.tieBreak_isStrict (mkt : QuotaMarket M W) : mkt.tieBreak.IsStrict :=
  (QuotaMarket.isStrict_def _).mpr
    ⟨fun m ↦ (mkt.prefM m).isStrict_tieBreak, fun w ↦ (mkt.prefW w).isStrict_tieBreak⟩

/-- `mkt.tieBreak` refines `mkt`. -/
theorem QuotaMarket.tieBreak_refines (mkt : QuotaMarket M W) : mkt.tieBreak.Refines mkt :=
  (QuotaMarket.refines_def _ _).mpr
    ⟨rfl, rfl, fun m ↦ (mkt.prefM m).tieBreak_refines, fun w ↦ (mkt.prefW w).tieBreak_refines⟩

/-- Running `polyGS` on the canonical tie-break `mkt.tieBreak` yields a matching feasible and
stable in `mkt`. -/
theorem polyGS_tieBreak_spec (mkt : QuotaMarket M W) [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] :
    mkt.IsFeasible (polyGS mkt.tieBreak) ∧ mkt.IsStable (polyGS mkt.tieBreak) :=
  polyGS_tieBreak_isStable mkt.tieBreak_refines

section ComputableLoop

variable (mkt : QuotaMarket M W) [Fintype M] [Fintype W]
  [LinearOrder M] [LinearOrder W]
  [∀ m, DecidableRel (mkt.prefM m).le] [∀ w, DecidableRel (mkt.prefW w).le]

/-- Fuel-bounded computable loop for deterministic polygamous Gale–Shapley execution. -/
def polyGSExecLoop : ℕ → PolyGSState M W → PolyGSState M W
  | 0, s => s
  | fuel + 1, s =>
    match pickPolyGSStep mkt s with
    | none => s
    | some s' => polyGSExecLoop fuel s'

/-- Computable terminal state of the deterministic polygamous Gale–Shapley execution. -/
def polyGSExecState : PolyGSState M W :=
  polyGSExecLoop mkt (PolyGSState.init.potential mkt) PolyGSState.init

/-- Computable matching returned by the deterministic polygamous Gale–Shapley algorithm. -/
def polyGSExec : Finset (M × W) := (polyGSExecState mkt).toMatching

private lemma polyGSExecLoop_reaches_terminal (fuel : ℕ) (s : PolyGSState M W)
    (hs : PolyGSInvariant mkt s) (hpot : s.potential mkt ≤ fuel) :
    Relation.ReflTransGen (PolyGSStep mkt) s (polyGSExecLoop mkt fuel s) ∧
      (polyGSExecLoop mkt fuel s).IsTerminal mkt := by
  induction fuel generalizing s with
  | zero =>
    dsimp only [polyGSExecLoop]; cases hpick : pickPolyGSStep mkt s with
    | none => exact ⟨Relation.ReflTransGen.refl, pickPolyGSStep_none mkt hs.quotaM_le hpick⟩
    | some _ => have := polyGSStep_potential_lt (pickPolyGSStep_some mkt hs.quotaW_le hpick); omega
  | succ fuel ih =>
    dsimp only [polyGSExecLoop]; cases hpick : pickPolyGSStep mkt s with
    | none => exact ⟨Relation.ReflTransGen.refl, pickPolyGSStep_none mkt hs.quotaM_le hpick⟩
    | some s' =>
      have hstep := pickPolyGSStep_some mkt hs.quotaW_le hpick
      obtain ⟨hrtc, hterm⟩ := ih s' (hs.step hstep)
        (by have := polyGSStep_potential_lt hstep; omega)
      exact ⟨Relation.ReflTransGen.head hstep hrtc, hterm⟩

/-- `polyGSExec mkt` is the matching of a terminal state reachable from `PolyGSState.init`. -/
theorem polyGSExec_reaches_terminal :
    ∃ s, Relation.ReflTransGen (PolyGSStep mkt) PolyGSState.init s ∧
      s.IsTerminal mkt ∧ polyGSExec mkt = s.toMatching :=
  ⟨polyGSExecState mkt, (polyGSExecLoop_reaches_terminal mkt (PolyGSState.init.potential mkt)
    PolyGSState.init (polyGSInvariant_init mkt) le_rfl).1,
    (polyGSExecLoop_reaches_terminal mkt (PolyGSState.init.potential mkt)
      PolyGSState.init (polyGSInvariant_init mkt) le_rfl).2, rfl⟩

private lemma polyGSExec_isFeasible_and_isStable :
    mkt.IsFeasible (polyGSExec mkt) ∧ mkt.IsStable (polyGSExec mkt) := by
  obtain ⟨s, hrtc, hterm, hmatch⟩ := polyGSExec_reaches_terminal mkt
  rw [hmatch]; exact (PolyGSInvariant.reflTransGen hrtc).isFeasible_and_isStable hterm

/-- The computable matching `polyGSExec mkt` is feasible in `mkt`. -/
theorem polyGSExec_isFeasible : mkt.IsFeasible (polyGSExec mkt) :=
  (polyGSExec_isFeasible_and_isStable mkt).1

/-- The computable matching `polyGSExec mkt` is stable in `mkt`. -/
theorem polyGSExec_isStable : mkt.IsStable (polyGSExec mkt) :=
  (polyGSExec_isFeasible_and_isStable mkt).2

end ComputableLoop

/-- Concrete evaluation check: `polyGSExec witnessMarket` computes `witnessMatching`. -/
theorem witnessMarket_polyGSExec :
    polyGSExec witnessMarket = witnessMatching := by
  rw [Finset.ext_iff, Prod.forall, Fin.forall_fin_two]; decide

end TerminationAndExistence

end PaperLib.MatchingMarket
