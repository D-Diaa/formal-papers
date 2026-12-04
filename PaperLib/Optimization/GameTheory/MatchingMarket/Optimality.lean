module

public import PaperLib.Optimization.GameTheory.MatchingMarket.Defs
public import PaperLib.Optimization.GameTheory.MatchingMarket.PolyGS
public import PaperLib.Optimization.GameTheory.MatchingMarket.CollegeAdmission
public import Mathlib.Data.Fintype.Sigma

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Erase

/-!
# Optimality, Pessimality, Uniqueness, and Dual Corollaries in Quota Markets

Develops the optimality, receiver-pessimality, order-independence, uniqueness, and
matched-cardinality invariance theory for the polygamous Gale–Shapley algorithm under strict
preferences, together with the receiver-proposing dual and specializations to college admission
and one-to-one marriage markets.

## Main declarations

- `PaperLib.MatchingMarket.QuotaMarket.ManDominates`,
  `PaperLib.MatchingMarket.QuotaMarket.WomanDominates`,
  `PaperLib.MatchingMarket.QuotaMarket.ManDominates.antisymm`,
  `PaperLib.MatchingMarket.QuotaMarket.WomanDominates.antisymm`: pointwise dominance on sorted
  filled partner lists and antisymmetry on feasible matchings under strict preferences.
- `PaperLib.MatchingMarket.QuotaMarket.IsAchievable`,
  `PaperLib.MatchingMarket.not_rejected_achievable_of_polyGS`,
  `PaperLib.MatchingMarket.manDominates_of_polyGS_terminal`,
  `PaperLib.MatchingMarket.manDominates_polyGS`: achievable partners, no proposer is ever rejected
  by an achievable partner during polygamous Gale–Shapley execution, yielding proposer-optimality
  of every terminal state.
- `PaperLib.MatchingMarket.toMatching_eq_of_polyGS_terminal`,
  `PaperLib.MatchingMarket.polyGSExec_eq_polyGS`,
  `PaperLib.MatchingMarket.eq_polyGS_of_manDominates`,
  `PaperLib.MatchingMarket.eq_polyGS_of_womanPessimal`: order-independence of terminal matchings,
  coincidence with computable execution `polyGSExec`, and uniqueness of the proposer-optimal and
  receiver-pessimal stable matching.
- `PaperLib.MatchingMarket.womanPessimal_of_polyGS_terminal`,
  `PaperLib.MatchingMarket.womanPessimal_polyGS`,
  `PaperLib.MatchingMarket.card_eq_of_isStable_of_isStrict`,
  `PaperLib.MatchingMarket.card_partnersM_eq_of_isStable_of_isStrict`,
  `PaperLib.MatchingMarket.card_partnersW_eq_of_isStable_of_isStrict`,
  `PaperLib.MatchingMarket.partnersM_eq_of_card_lt_of_isStable_of_isStrict`,
  `PaperLib.MatchingMarket.partnersW_eq_of_card_lt_of_isStable_of_isStrict`: receiver-pessimality
  and the Rural Hospitals theorem (matched-cardinality invariance and unfilled-quota rigidity).
- `PaperLib.MatchingMarket.polyGSWomanProposing`,
  `PaperLib.MatchingMarket.collegeAdmissionAlgorithm`, `PaperLib.MatchingMarket.galeShapley`,
  `PaperLib.MatchingMarket.galeShapleyMarriageMatching`: receiver-proposing dual, college
  admission reduction equivalence (`collegeAdmissionAlgorithm_eq_polyGS`), and classical
  one-to-one marriage theorems.
-/

public section

namespace PaperLib.MatchingMarket

section Dominance

namespace QuotaMarket

variable {M W : Type*}

/-- Pointwise dominance on sorted filled partner lists for side `M`: `μ₁` man-dominates `μ₂` if
every proposer weakly prefers their `i`-th partner in `μ₁` to their `i`-th partner in `μ₂`. -/
def ManDominates (mkt : QuotaMarket M W) (μ₁ μ₂ : Finset (M × W)) : Prop :=
  ∀ (m : M) (i : ℕ) (h₁ : i < (mkt.sortedPartnersM μ₁ m).length)
    (h₂ : i < (mkt.sortedPartnersM μ₂ m).length),
    (mkt.prefM m).le (mkt.sortedPartnersM μ₂ m)[i] (mkt.sortedPartnersM μ₁ m)[i]

/-- Pointwise dominance on sorted filled partner lists for side `W`: `μ₁` woman-dominates `μ₂` if
every receiver weakly prefers their `i`-th partner in `μ₁` to their `i`-th partner in `μ₂`. -/
def WomanDominates (mkt : QuotaMarket M W) (μ₁ μ₂ : Finset (M × W)) : Prop :=
  ∀ (w : W) (i : ℕ) (h₁ : i < (mkt.sortedPartnersW μ₁ w).length)
    (h₂ : i < (mkt.sortedPartnersW μ₂ w).length),
    (mkt.prefW w).le (mkt.sortedPartnersW μ₂ w)[i] (mkt.sortedPartnersW μ₁ w)[i]

/-- Definitional unfolding of `QuotaMarket.ManDominates`. -/
theorem manDominates_def (mkt : QuotaMarket M W) (μ₁ μ₂ : Finset (M × W)) :
    mkt.ManDominates μ₁ μ₂ ↔
      ∀ (m : M) (i : ℕ) (h₁ : i < (mkt.sortedPartnersM μ₁ m).length)
        (h₂ : i < (mkt.sortedPartnersM μ₂ m).length),
        (mkt.prefM m).le (mkt.sortedPartnersM μ₂ m)[i] (mkt.sortedPartnersM μ₁ m)[i] := by
  rfl

/-- Definitional unfolding of `QuotaMarket.WomanDominates`. -/
theorem womanDominates_def (mkt : QuotaMarket M W) (μ₁ μ₂ : Finset (M × W)) :
    mkt.WomanDominates μ₁ μ₂ ↔
      ∀ (w : W) (i : ℕ) (h₁ : i < (mkt.sortedPartnersW μ₁ w).length)
        (h₂ : i < (mkt.sortedPartnersW μ₂ w).length),
        (mkt.prefW w).le (mkt.sortedPartnersW μ₂ w)[i] (mkt.sortedPartnersW μ₁ w)[i] := by
  rfl

/-- Reflexivity of `QuotaMarket.ManDominates`. -/
theorem ManDominates.refl (mkt : QuotaMarket M W) (μ : Finset (M × W)) :
    mkt.ManDominates μ μ :=
  fun m _ _ _ ↦ (mkt.prefM m).refl _

/-- Self-dominance holds unconditionally for `QuotaMarket.ManDominates`. -/
@[simp] theorem manDominates_self (mkt : QuotaMarket M W) (μ : Finset (M × W)) :
    mkt.ManDominates μ μ ↔ True :=
  iff_true_intro (ManDominates.refl mkt μ)

/-- Reflexivity of `QuotaMarket.WomanDominates`. -/
theorem WomanDominates.refl (mkt : QuotaMarket M W) (μ : Finset (M × W)) :
    mkt.WomanDominates μ μ :=
  fun w _ _ _ ↦ (mkt.prefW w).refl _

/-- Self-dominance holds unconditionally for `QuotaMarket.WomanDominates`. -/
@[simp] theorem womanDominates_self (mkt : QuotaMarket M W) (μ : Finset (M × W)) :
    mkt.WomanDominates μ μ ↔ True :=
  iff_true_intro (WomanDominates.refl mkt μ)

/-- Transitivity of `QuotaMarket.ManDominates` on feasible matchings. -/
theorem ManDominates.trans {mkt : QuotaMarket M W} [DecidableEq M] [DecidableEq W]
    {μ₁ μ₂ μ₃ : Finset (M × W)}
    (h₁ : mkt.IsFeasible μ₁) (h₂ : mkt.IsFeasible μ₂)
    (h12 : mkt.ManDominates μ₁ μ₂) (h23 : mkt.ManDominates μ₂ μ₃) :
    mkt.ManDominates μ₁ μ₃ := fun m i hi1 hi3 ↦ by
  have hi2 : i < (mkt.sortedPartnersM μ₂ m).length := by
    rw [mkt.length_sortedPartnersM_of_isFeasible μ₂ h₂ m]
    rw [mkt.length_sortedPartnersM_of_isFeasible μ₁ h₁ m] at hi1
    exact hi1
  exact (mkt.prefM m).trans (h23 m i hi2 hi3) (h12 m i hi1 hi2)

/-- Transitivity of `QuotaMarket.WomanDominates` on feasible matchings. -/
theorem WomanDominates.trans {mkt : QuotaMarket M W} [DecidableEq M] [DecidableEq W]
    {μ₁ μ₂ μ₃ : Finset (M × W)}
    (h₁ : mkt.IsFeasible μ₁) (h₂ : mkt.IsFeasible μ₂)
    (h12 : mkt.WomanDominates μ₁ μ₂) (h23 : mkt.WomanDominates μ₂ μ₃) :
    mkt.WomanDominates μ₁ μ₃ := fun w i hi1 hi3 ↦ by
  have hi2 : i < (mkt.sortedPartnersW μ₂ w).length := by
    rw [mkt.length_sortedPartnersW_of_isFeasible μ₂ h₂ w]
    rw [mkt.length_sortedPartnersW_of_isFeasible μ₁ h₁ w] at hi1
    exact hi1
  exact (mkt.prefW w).trans (h23 w i hi2 hi3) (h12 w i hi1 hi2)

/-- Antisymmetry of `QuotaMarket.ManDominates` on feasible matchings under strict preferences. -/
theorem ManDominates.antisymm {mkt : QuotaMarket M W} [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ₁ μ₂ : Finset (M × W)} (h₁ : mkt.IsFeasible μ₁) (h₂ : mkt.IsFeasible μ₂)
    (h12 : mkt.ManDominates μ₁ μ₂) (h21 : mkt.ManDominates μ₂ μ₁) : μ₁ = μ₂ := by
  have hfill : ∀ m, mkt.filledM μ₁ m = mkt.filledM μ₂ m := fun m ↦ by
    have hlen : (mkt.sortedPartnersM μ₁ m).length = (mkt.sortedPartnersM μ₂ m).length := by
      rw [mkt.length_sortedPartnersM_of_isFeasible μ₁ h₁ m,
        mkt.length_sortedPartnersM_of_isFeasible μ₂ h₂ m]
    have hlist := List.ext_getElem hlen fun i hi1 hi2 ↦
      (hstrict.1 m) (h21 m i hi2 hi1) (h12 m i hi1 hi2)
    rw [← mkt.coe_sortedPartnersM μ₁ m, ← mkt.coe_sortedPartnersM μ₂ m, hlist]
  ext ⟨m, w⟩
  rw [← mkt.mem_filledM_some μ₁ m w, ← mkt.mem_filledM_some μ₂ m w, hfill m]

/-- Antisymmetry of `QuotaMarket.WomanDominates` on feasible matchings under strict preferences. -/
theorem WomanDominates.antisymm {mkt : QuotaMarket M W} [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ₁ μ₂ : Finset (M × W)} (h₁ : mkt.IsFeasible μ₁) (h₂ : mkt.IsFeasible μ₂)
    (h12 : mkt.WomanDominates μ₁ μ₂) (h21 : mkt.WomanDominates μ₂ μ₁) : μ₁ = μ₂ := by
  have hfill : ∀ w, mkt.filledW μ₁ w = mkt.filledW μ₂ w := fun w ↦ by
    have hlen : (mkt.sortedPartnersW μ₁ w).length = (mkt.sortedPartnersW μ₂ w).length := by
      rw [mkt.length_sortedPartnersW_of_isFeasible μ₁ h₁ w,
        mkt.length_sortedPartnersW_of_isFeasible μ₂ h₂ w]
    have hlist := List.ext_getElem hlen fun i hi1 hi2 ↦
      (hstrict.2 w) (h21 w i hi2 hi1) (h12 w i hi1 hi2)
    rw [← mkt.coe_sortedPartnersW μ₁ w, ← mkt.coe_sortedPartnersW μ₂ w, hlist]
  ext ⟨m, w⟩
  rw [← mkt.mem_filledW_some μ₁ w m, ← mkt.mem_filledW_some μ₂ w m, hfill w]

end QuotaMarket

private lemma sortedList_dominates_of_filter_card_le {α : Type*} (p : Preference α)
    {l₁ l₂ : List (Option α)}
    (hl₁ : l₁.Pairwise (fun a b ↦ p.le b a)) (hl₂ : l₂.Pairwise (fun a b ↦ p.le b a))
    (hcard : ∀ x : Option α, ∀ [DecidablePred (fun u ↦ p.le x u)],
      ((l₂ : Multiset (Option α)).filter (fun u ↦ p.le x u)).card ≤
        ((l₁ : Multiset (Option α)).filter (fun u ↦ p.le x u)).card) :
    ∀ (i : ℕ) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), p.le l₂[i] l₁[i] := by
  classical
  intro i hi₁ hi₂
  by_contra hnot
  set x := l₂[i]
  have htake₂ : (l₂.take (i + 1) : Multiset (Option α)).filter (fun u ↦ p.le x u) =
      (l₂.take (i + 1) : Multiset (Option α)) := by
    refine Multiset.filter_eq_self.mpr fun u hu ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (Multiset.mem_coe.mp hu)
    have hj' : j ≤ i := by have : (l₂.take (i + 1)).length = i + 1 :=
      List.length_take_of_le (by omega); omega
    rw [List.getElem_take]
    rcases eq_or_lt_of_le hj' with rfl | hlt
    · exact p.refl _
    · exact List.pairwise_iff_getElem.mp hl₂ j i (by omega) hi₂ hlt
  have hdrop₁ : (l₁.drop i : Multiset (Option α)).filter (fun u ↦ p.le x u) = 0 := by
    refine (Multiset.eq_zero_iff_forall_notMem).mpr fun u hu ↦ ?_
    obtain ⟨hu_mem, hle⟩ := Multiset.mem_filter.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (Multiset.mem_coe.mp hu_mem)
    have hlen : (l₁.drop i).length = l₁.length - i := List.length_drop
    rw [List.getElem_drop] at hle
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact hnot hle
    · exact hnot (p.trans hle
        (List.pairwise_iff_getElem.mp hl₁ i (i + j) hi₁ (by omega) (by omega)))
  have hlt₂ : (l₂.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  have hlt₁ : (l₁.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi₁)
  have hc₂ : i + 1 ≤ ((l₂ : Multiset (Option α)).filter (fun u ↦ p.le x u)).card := by
    rw [← List.take_append_drop (i + 1) l₂, ← Multiset.coe_add, Multiset.filter_add,
      Multiset.card_add, htake₂, Multiset.coe_card, hlt₂]
    omega
  have hc₁ : ((l₁ : Multiset (Option α)).filter (fun u ↦ p.le x u)).card ≤ i := by
    rw [← List.take_append_drop i l₁, ← Multiset.coe_add, Multiset.filter_add, Multiset.card_add,
      hdrop₁, Multiset.card_zero, add_zero]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq
      (by rw [Multiset.coe_card, hlt₁])
  have hcmp := hcard x
  omega

private lemma card_filled_eq {α : Type*} (S : Finset α) (q : ℕ) (h : S.card ≤ q) :
    (S.val.map some + Multiset.replicate (q - S.card) none).card = q := by
  rw [Multiset.card_add, Multiset.card_map, Finset.card_val, Multiset.card_replicate]
  omega

private lemma sortedList_dominates_of_replacement {α : Type*}
    (p : Preference α) (q : ℕ) (S₁ S₂ : Finset α)
    (hcard₁ : S₁.card ≤ q) (hcard₂ : S₂.card ≤ q)
    (hacc₁ : ∀ a ∈ S₁, p.Acceptable a)
    (hrep : ∀ a ∈ S₂, a ∉ S₁ → S₁.card = q ∧ ∀ a' ∈ S₁, p.le (some a) (some a'))
    {l₁ l₂ : List (Option α)}
    (hl₁_coe : (l₁ : Multiset (Option α)) = S₁.val.map some + Multiset.replicate (q - S₁.card) none)
    (hl₂_coe : (l₂ : Multiset (Option α)) = S₂.val.map some + Multiset.replicate (q - S₂.card) none)
    (hl₁_pair : l₁.Pairwise (fun a b ↦ p.le b a))
    (hl₂_pair : l₂.Pairwise (fun a b ↦ p.le b a)) :
    ∀ (i : ℕ) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), p.le l₂[i] l₁[i] := by
  classical
  refine sortedList_dominates_of_filter_card_le p hl₁_pair hl₂_pair fun x _ ↦ ?_
  rw [hl₁_coe, hl₂_coe]
  by_cases hx : p.le x none
  · have hall₁ : (S₁.val.map some + Multiset.replicate (q - S₁.card) none).filter
        (fun u ↦ p.le x u) = S₁.val.map some + Multiset.replicate (q - S₁.card) none := by
      refine Multiset.filter_eq_self.mpr fun u hu ↦ ?_
      rcases Multiset.mem_add.mp hu with hu | hu
      · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hu; exact p.trans hx (hacc₁ a ha).1
      · obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hu; exact hx
    rw [hall₁]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq
      ((card_filled_eq S₂ q hcard₂).trans (card_filled_eq S₁ q hcard₁).symm)
  · have hfilt : ∀ S : Finset α,
        ((S.val.map some + Multiset.replicate (q - S.card) none).filter (fun u ↦ p.le x u)).card =
          (S.filter (fun a ↦ p.le x (some a))).card := fun S ↦ by
      have hrep_zero : (Multiset.replicate (q - S.card) none).filter (fun u ↦ p.le x u) = 0 := by
        refine (Multiset.eq_zero_iff_forall_notMem).mpr fun u hu ↦ ?_
        obtain ⟨hmem, hle⟩ := Multiset.mem_filter.mp hu
        obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hmem
        exact hx hle
      rw [Multiset.filter_add, hrep_zero, add_zero, Multiset.filter_map, Multiset.card_map]
      rfl
    rw [hfilt S₂, hfilt S₁]
    set A := S₂.filter (fun a ↦ p.le x (some a))
    set B := S₁.filter (fun a ↦ p.le x (some a))
    by_cases hsub : A ⊆ B
    · exact Finset.card_le_card hsub
    · obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp hsub
      obtain ⟨haS₂, hxa⟩ := Finset.mem_filter.mp haA
      obtain ⟨hfull, hle⟩ := hrep a haS₂ (fun h ↦ haB (Finset.mem_filter.mpr ⟨h, hxa⟩))
      have hB_eq : B = S₁ := Finset.filter_eq_self.mpr fun a' ha' ↦ p.trans hxa (hle a' ha')
      rw [hB_eq, hfull]
      exact (Finset.card_filter_le _ _).trans hcard₂

private lemma manDominates_of_replacement {M W : Type*} [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W}
    {μ₁ μ₂ : Finset (M × W)} (h₁ : mkt.IsFeasible μ₁) (h₂ : mkt.IsFeasible μ₂)
    (hstab₁ : mkt.IsStable μ₁) (hstrict : mkt.IsStrict)
    (hrep : ∀ m, ∀ w ∈ partnersM μ₂ m, w ∉ partnersM μ₁ m →
      (partnersM μ₁ m).card = mkt.quotaM m ∧
        ∀ w' ∈ partnersM μ₁ m, (mkt.prefM m).le (some w) (some w')) :
    mkt.ManDominates μ₁ μ₂ := fun m i hi₁ hi₂ ↦
  sortedList_dominates_of_replacement (mkt.prefM m) (mkt.quotaM m)
    (partnersM μ₁ m) (partnersM μ₂ m) (h₁.1 m) (h₂.1 m)
    (fun w hw ↦ (hstab₁.acceptable_of_mem hstrict ((mem_partnersM μ₁ m w).mp hw)).1)
    (hrep m) (by rw [mkt.coe_sortedPartnersM, mkt.filledM_def])
    (by rw [mkt.coe_sortedPartnersM, mkt.filledM_def])
    (mkt.pairwise_sortedPartnersM μ₁ m) (mkt.pairwise_sortedPartnersM μ₂ m) i hi₁ hi₂

private lemma womanDominates_of_replacement {M W : Type*} [DecidableEq M] [DecidableEq W]
    {mkt : QuotaMarket M W}
    {μ₁ μ₂ : Finset (M × W)} (h₁ : mkt.IsFeasible μ₁) (h₂ : mkt.IsFeasible μ₂)
    (hstab₁ : mkt.IsStable μ₁) (hstrict : mkt.IsStrict)
    (hrep : ∀ w, ∀ m ∈ partnersW μ₂ w, m ∉ partnersW μ₁ w →
      (partnersW μ₁ w).card = mkt.quotaW w ∧
        ∀ m' ∈ partnersW μ₁ w, (mkt.prefW w).le (some m) (some m')) :
    mkt.WomanDominates μ₁ μ₂ := fun w i hi₁ hi₂ ↦
  sortedList_dominates_of_replacement (mkt.prefW w) (mkt.quotaW w)
    (partnersW μ₁ w) (partnersW μ₂ w) (h₁.2 w) (h₂.2 w)
    (fun m hm ↦ (hstab₁.acceptable_of_mem hstrict ((mem_partnersW μ₁ w m).mp hm)).2)
    (hrep w) (by rw [mkt.coe_sortedPartnersW, mkt.filledW_def])
    (by rw [mkt.coe_sortedPartnersW, mkt.filledW_def])
    (mkt.pairwise_sortedPartnersW μ₁ w) (mkt.pairwise_sortedPartnersW μ₂ w) i hi₁ hi₂

end Dominance

section ProposerOptimality

variable {M W : Type*}

private lemma exists_seq_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) :
    ∃ (n : ℕ) (f : ℕ → α), f 0 = a ∧ f n = b ∧ ∀ k < n, r (f k) (f (k + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ ↦ a, rfl, rfl, fun k hk ↦ by omega⟩
  | @tail c d _ hcd ih =>
    obtain ⟨n, f, hf0, hfn, hstep⟩ := ih
    refine ⟨n + 1, fun k ↦ if k ≤ n then f k else d, by simp [hf0], by simp, fun k hk ↦ ?_⟩
    by_cases hkn : k < n
    · have hk0 : k ≤ n := Nat.le_of_lt hkn
      have hk1 : k + 1 ≤ n := hkn
      simp only [hk0, ↓reduceIte, hk1]; exact hstep k hkn
    · obtain rfl : k = n := by omega
      have hnot : ¬ (k + 1 ≤ k) := by omega
      simpa [hnot, hfn] using hcd

private lemma reflTransGen_of_seq {α : Type*} {r : α → α → Prop} {f : ℕ → α} {n : ℕ}
    (hstep : ∀ k < n, r (f k) (f (k + 1))) :
    ∀ k ≤ n, Relation.ReflTransGen r (f 0) (f k) := by
  intro k hk
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih => exact (ih (by omega)).tail (hstep k (by omega))

private lemma exists_first_bad_step {α : Type*} {r : α → α → Prop} {a b : α}
    (hrtc : Relation.ReflTransGen r a b) (P : α → Prop) (h0 : ¬ P a) (hb : P b) :
    ∃ s₀ s₁, Relation.ReflTransGen r a s₀ ∧ r s₀ s₁ ∧ ¬ P s₀ ∧ P s₁ := by
  classical
  obtain ⟨n, f, hf0, hfn, hstep⟩ := exists_seq_of_reflTransGen hrtc
  have hPn : P (f n) := hfn ▸ hb
  let t := Nat.find (⟨n, hPn⟩ : ∃ k, P (f k))
  have ht_le : t ≤ n := Nat.find_le hPn
  have ht_pos : 0 < t := by
    by_contra hzero
    have ht0 : t = 0 := by omega
    have hspec : P (f t) := Nat.find_spec (⟨n, hPn⟩ : ∃ k, P (f k))
    rw [ht0, hf0] at hspec
    exact h0 hspec
  obtain ⟨t₀, ht_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp ht_pos)
  have hmin : ¬ P (f t₀) := Nat.find_min (⟨n, hPn⟩ : ∃ k, P (f k)) (by omega : t₀ < t)
  have hspec : P (f t) := Nat.find_spec (⟨n, hPn⟩ : ∃ k, P (f k))
  rw [ht_eq] at hspec ht_le
  exact ⟨f t₀, f (t₀ + 1), hf0 ▸ reflTransGen_of_seq hstep t₀ (by omega),
    hstep t₀ (by omega), hmin, hspec⟩

private lemma mem_update_insert_ne {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → Finset β) (a a' : α) (b b' : β) (hb : b' ≠ b)
    (h : b ∈ Function.update f a' (insert b' (f a')) a) : b ∈ f a := by
  by_cases ha : a = a'
  · subst ha; rw [Function.update_self, Finset.mem_insert] at h; exact h.resolve_left hb.symm
  · rwa [Function.update_of_ne ha] at h

private lemma mem_update_insert_iff_of_ne {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → Finset β) (a a' : α) (b b' : β) (hb : b ≠ b') :
    b ∈ Function.update f a' (insert b' (f a')) a ↔ b ∈ f a := by
  by_cases ha : a = a'
  · subst ha; simp [Function.update_self, hb]
  · simp [Function.update_of_ne ha]

private lemma prefersOverSet_filledM_of_engaged {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {s : PolyGSState M W} (hs : PolyGSInvariant mkt s)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ')
    {m : M} {w : W} (hmw_eng : m ∈ s.engaged w) (hmw_not : (m, w) ∉ μ')
    (hnotrej : ∀ w', (m, w') ∈ μ' → w' ∈ s.proposed m → m ∈ s.engaged w') :
    (mkt.prefM m).PrefersOverSet (some w) (mkt.filledM μ' m) := by
  rw [(mkt.prefM m).prefersOverSet_def]
  have hacc_w : (mkt.prefM m).Acceptable w := (hs.engaged_acceptable m w hmw_eng).1
  by_cases hcard : (partnersM μ' m).card < mkt.quotaM m
  · exact ⟨none, (mkt.mem_filledM_none μ' m).mpr hcard, hacc_w⟩
  · have hcard_eq : (partnersM μ' m).card = mkt.quotaM m :=
      Nat.le_antisymm (hfeas.1 m) (Nat.le_of_not_lt hcard)
    have hw_in : w ∈ partnersM s.toMatching m := by simp [hmw_eng]
    have hw_not : w ∉ partnersM μ' m := by simp [hmw_not]
    have hnot_sub : ¬ (partnersM μ' m ⊆ partnersM s.toMatching m) := fun hsub ↦ by
      have hs_le : (partnersM s.toMatching m).card ≤ mkt.quotaM m := by
        rw [PolyGSState.partnersM_toMatching]
        have hq := hs.quotaM_le m
        rw [PolyGSState.usedQuotaM_def] at hq
        omega
      exact hw_not (Finset.eq_of_subset_of_card_le hsub (by omega) ▸ hw_in)
    have hex_notprop : ∃ w' ∈ partnersM μ' m, w' ∉ s.proposed m := by
      by_contra hall
      push Not at hall
      apply hnot_sub
      intro w' hw'
      rw [PolyGSState.partnersM_toMatching, PolyGSState.mem_manEngaged]
      exact hnotrej w' ((mem_partnersM μ' m w').mp hw') (hall w' hw')
    obtain ⟨w', hw'_in, hw'_not_prop⟩ := hex_notprop
    have hmw' : (m, w') ∈ μ' := (mem_partnersM μ' m w').mp hw'_in
    have hle := hs.proposed_order m w w' (hs.engaged_subset_proposed m w hmw_eng)
      hw'_not_prop (hstab.acceptable_of_mem hstrict hmw').1
    have hne : (some w' : Option W) ≠ some w := fun h ↦ hw_not (Option.some.inj h ▸ hw'_in)
    exact ⟨some w', (mkt.mem_filledM_some μ' m w').mpr hmw',
      (hstrict.1 m).lt_iff_le_and_ne.mpr ⟨hle, hne⟩⟩

private lemma step_rejection_witness {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {s₀ s₁ : PolyGSState M W}
    (hs₀ : PolyGSInvariant mkt s₀) (hstep : PolyGSStep mkt s₀ s₁)
    {μ' : Finset (M × W)} (hstab : mkt.IsStable μ')
    (hnotP₀ : ∀ m' w', (m', w') ∈ μ' → ¬ (w' ∈ s₀.proposed m' ∧ m' ∉ s₀.engaged w'))
    {m : M} {w : W} (hmw : (m, w) ∈ μ')
    (hw_prop₁ : w ∈ s₁.proposed m) (hm_not_eng₁ : m ∉ s₁.engaged w) :
    (s₁.engaged w).card = mkt.quotaW w ∧
      (∀ m'' ∈ s₁.engaged w, (mkt.prefW w).lt (some m) (some m'')) ∧
      (∀ w' ≠ w, s₁.engaged w' = s₀.engaged w' ∧
        ∀ m'', w' ∈ s₁.proposed m'' ↔ w' ∈ s₀.proposed m'') := by
  have haccW_m : (mkt.prefW w).Acceptable m := (hstab.acceptable_of_mem hstrict hmw).2
  have hs₁ : PolyGSInvariant mkt s₁ := hs₀.step hstep
  have hrej_mon : (s₁.engaged w).card = mkt.quotaW w ∧
      ∀ m'' ∈ s₁.engaged w, (mkt.prefW w).lt (some m) (some m'') := by
    rcases hs₁.rejected_woman_monotone m w hw_prop₁ hm_not_eng₁ with hnotacc | ⟨hfull, hle⟩
    · exact absurd haccW_m hnotacc
    · refine ⟨hfull, fun m'' hm'' ↦ ?_⟩
      have hne : (some m : Option M) ≠ some m'' := fun h ↦ hm_not_eng₁ (Option.some.inj h ▸ hm'')
      exact (hstrict.2 w).lt_iff_le_and_ne.mpr ⟨hle m'' hm'', hne⟩
  refine ⟨hrej_mon.1, hrej_mon.2, fun w' hw' ↦ ?_⟩
  cases hstep with
  | proposeSelf _ _ _ => exact ⟨rfl, fun _ ↦ Iff.rfl⟩
  | proposeAcceptFree m_act w_act _ _ _ _ _ _ =>
    have hw_eq : w_act = w := by
      by_contra hne
      have hm₀ : m ∉ s₀.engaged w := by
        simpa [Function.update_of_ne (Ne.symm hne)] using hm_not_eng₁
      exact hnotP₀ m w hmw ⟨mem_update_insert_ne _ m m_act w w_act hne hw_prop₁, hm₀⟩
    obtain rfl := hw_eq.symm
    exact ⟨Function.update_of_ne hw' _ _,
      fun m'' ↦ mem_update_insert_iff_of_ne _ m'' m_act w' w hw'⟩
  | proposeSwap m_act w_act m' _ _ _ _ _ _ _ _ =>
    have hw_eq : w_act = w := by
      by_contra hne
      have hm₀ : m ∉ s₀.engaged w := by
        simpa [Function.update_of_ne (Ne.symm hne)] using hm_not_eng₁
      exact hnotP₀ m w hmw ⟨mem_update_insert_ne _ m m_act w w_act hne hw_prop₁, hm₀⟩
    obtain rfl := hw_eq.symm
    exact ⟨Function.update_of_ne hw' _ _,
      fun m'' ↦ mem_update_insert_iff_of_ne _ m'' m_act w' w hw'⟩
  | proposeReject m_act w_act _ _ _ _ _ =>
    have hw_eq : w_act = w := by
      by_contra hne
      exact hnotP₀ m w hmw ⟨mem_update_insert_ne _ m m_act w w_act hne hw_prop₁, hm_not_eng₁⟩
    obtain rfl := hw_eq.symm
    exact ⟨rfl, fun m'' ↦ mem_update_insert_iff_of_ne _ m'' m_act w' w hw'⟩

/-- Partner `w` is achievable for proposer `m` in `mkt` if some feasible and stable matching
pairs `m` with `w`. -/
def QuotaMarket.IsAchievable (mkt : QuotaMarket M W) [DecidableEq M] [DecidableEq W]
    (m : M) (w : W) : Prop :=
  ∃ μ' : Finset (M × W), mkt.IsFeasible μ' ∧ mkt.IsStable μ' ∧ (m, w) ∈ μ'

/-- Definitional unfolding of `QuotaMarket.IsAchievable`. -/
theorem QuotaMarket.isAchievable_iff (mkt : QuotaMarket M W) [DecidableEq M] [DecidableEq W]
    (m : M) (w : W) :
    mkt.IsAchievable m w ↔
      ∃ μ' : Finset (M × W), mkt.IsFeasible μ' ∧ mkt.IsStable μ' ∧ (m, w) ∈ μ' := by rfl

/-- Under strict preferences, no proposer is ever rejected by an achievable partner during any
execution of the polygamous Gale–Shapley algorithm starting from `PolyGSState.init`. -/
theorem not_rejected_achievable_of_polyGS {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {s : PolyGSState M W}
    (hrtc : Relation.ReflTransGen (PolyGSStep mkt) PolyGSState.init s)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ')
    {m : M} {w : W} (hmw : (m, w) ∈ μ') :
    ¬ (w ∈ s.proposed m ∧ m ∉ s.engaged w) := by
  intro hbad
  let P : PolyGSState M W → Prop := fun st ↦
    ∃ m' w', (m', w') ∈ μ' ∧ w' ∈ st.proposed m' ∧ m' ∉ st.engaged w'
  have h0 : ¬ P PolyGSState.init := by rintro ⟨m', w', _, hp, _⟩; simp at hp
  obtain ⟨s₀, s₁, hrtc₀, hstep, hnotP₀, m₀, w₀, hm₀w₀, hw₀_prop, hm₀_not_eng⟩ :=
    exists_first_bad_step hrtc P h0 ⟨m, w, hmw, hbad⟩
  have hnotP₀' : ∀ m' w', (m', w') ∈ μ' → ¬ (w' ∈ s₀.proposed m' ∧ m' ∉ s₀.engaged w') :=
    fun m' w' h1 h2 ↦ hnotP₀ ⟨m', w', h1, h2⟩
  have hs₀ : PolyGSInvariant mkt s₀ := PolyGSInvariant.reflTransGen hrtc₀
  have hs₁ : PolyGSInvariant mkt s₁ := hs₀.step hstep
  obtain ⟨hcard_w₀, hlt_w₀, hother⟩ := step_rejection_witness hstrict hs₀
    hstep hstab hnotP₀' hm₀w₀ hw₀_prop hm₀_not_eng
  have hnot_sub : ¬ (s₁.engaged w₀ ⊆ partnersW μ' w₀) := fun hsub ↦
    hm₀_not_eng (Finset.eq_of_subset_of_card_le hsub (by have := hfeas.2 w₀; omega) ▸
      (mem_partnersW μ' w₀ m₀).mpr hm₀w₀)
  obtain ⟨m₁, hm₁_eng, hm₁_not_in⟩ := Finset.not_subset.mp hnot_sub
  have hm₁w₀_not : (m₁, w₀) ∉ μ' := fun h ↦ hm₁_not_in ((mem_partnersW μ' w₀ m₁).mpr h)
  have hprefM : (mkt.prefM m₁).PrefersOverSet (some w₀) (mkt.filledM μ' m₁) := by
    refine prefersOverSet_filledM_of_engaged hstrict hs₁ hfeas hstab hm₁_eng hm₁w₀_not
      fun w' hm₁w' hw'_prop ↦ by_contra fun hm₁_not_eng ↦ ?_
    obtain ⟨heng_eq, hprop_iff⟩ := hother w' (fun heq ↦ hm₁w₀_not (heq ▸ hm₁w'))
    exact hnotP₀' m₁ w' hm₁w' ⟨(hprop_iff m₁).mp hw'_prop, heng_eq ▸ hm₁_not_eng⟩
  have hprefW : (mkt.prefW w₀).PrefersOverSet (some m₁) (mkt.filledW μ' w₀) :=
    ⟨some m₀, (mkt.mem_filledW_some μ' w₀ m₀).mpr hm₀w₀, hlt_w₀ m₁ hm₁_eng⟩
  exact hstab.not_isBlockingPair m₁ w₀ ⟨hm₁w₀_not, hprefM, hprefW⟩

/-- Achievable-partner formulation of `not_rejected_achievable_of_polyGS`. -/
theorem QuotaMarket.IsAchievable.not_rejected_of_polyGS {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {s : PolyGSState M W}
    (hrtc : Relation.ReflTransGen (PolyGSStep mkt) PolyGSState.init s)
    {m : M} {w : W} (hach : mkt.IsAchievable m w) :
    ¬ (w ∈ s.proposed m ∧ m ∉ s.engaged w) := by
  obtain ⟨μ', hfeas, hstab, hmw⟩ := hach
  exact not_rejected_achievable_of_polyGS hstrict hrtc hfeas hstab hmw

private lemma partnersM_subset_or_forall_lt_of_polyGS_terminal {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {s : PolyGSState M W}
    (hrtc : Relation.ReflTransGen (PolyGSStep mkt) PolyGSState.init s)
    (hterm : s.IsTerminal mkt)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') (m : M) :
    ∀ w ∈ partnersM μ' m, w ∉ partnersM s.toMatching m →
      (partnersM s.toMatching m).card = mkt.quotaM m ∧
        ∀ w' ∈ partnersM s.toMatching m, (mkt.prefM m).le (some w) (some w') := by
  intro w hw_in hw_not
  have hs := PolyGSInvariant.reflTransGen hrtc
  have hmw : (m, w) ∈ μ' := (mem_partnersM μ' m w).mp hw_in
  have hm_not_eng : m ∉ s.engaged w := fun h ↦
    hw_not (by rw [PolyGSState.partnersM_toMatching, PolyGSState.mem_manEngaged]; exact h)
  have hw_not_prop : w ∉ s.proposed m :=
    fun hp ↦ not_rejected_achievable_of_polyGS hstrict hrtc hfeas hstab hmw ⟨hp, hm_not_eng⟩
  have hacc : (mkt.prefM m).Acceptable w := (hstab.acceptable_of_mem hstrict hmw).1
  have hsm_zero : s.selfMatches m = 0 := by
    by_contra hpos
    exact hw_not_prop (hs.selfMatches_implies_proposed m (Nat.pos_of_ne_zero hpos) w hacc)
  have hcard_eq : (partnersM s.toMatching m).card = mkt.quotaM m := by
    rw [PolyGSState.partnersM_toMatching]
    have hterm_m := (PolyGSState.isTerminal_def mkt s).mp hterm m
    rw [PolyGSState.usedQuotaM_def, hsm_zero, add_zero] at hterm_m
    exact hterm_m
  refine ⟨hcard_eq, fun w' hw' ↦ ?_⟩
  rw [PolyGSState.partnersM_toMatching, PolyGSState.mem_manEngaged] at hw'
  exact hs.proposed_order m w' w (hs.engaged_subset_proposed m w' hw') hw_not_prop hacc

/-- Proposer-optimality for arbitrary terminal states of polygamous Gale–Shapley under strict
preferences: every reachable terminal matching man-dominates every stable matching. -/
theorem manDominates_of_polyGS_terminal {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {s : PolyGSState M W}
    (hrtc : Relation.ReflTransGen (PolyGSStep mkt) PolyGSState.init s)
    (hterm : s.IsTerminal mkt)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') :
    mkt.ManDominates s.toMatching μ' := by
  obtain ⟨hfeas_s, hstab_s⟩ := (PolyGSInvariant.reflTransGen hrtc).isFeasible_and_isStable hterm
  exact manDominates_of_replacement hfeas_s hfeas hstab_s hstrict
    (partnersM_subset_or_forall_lt_of_polyGS_terminal hstrict hrtc hterm hfeas hstab)

/-- Proposer-optimality of `polyGS mkt` under strict preferences: `polyGS mkt` man-dominates every
feasible stable matching `μ'`. -/
theorem manDominates_polyGS {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') :
    mkt.ManDominates (polyGS mkt) μ' := by
  obtain ⟨s, hrtc, hterm, hmatch⟩ := polyGS_spec mkt
  rw [hmatch]
  exact manDominates_of_polyGS_terminal hstrict hrtc hterm hfeas hstab

end ProposerOptimality

section UniquenessAndOrderIndependence

variable {M W : Type*}

/-- Order-independence of polygamous Gale–Shapley under strict preferences: any two reachable
terminal states induce the exact same matching. -/
theorem toMatching_eq_of_polyGS_terminal {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {s₁ s₂ : PolyGSState M W}
    (hrtc₁ : Relation.ReflTransGen (PolyGSStep mkt) PolyGSState.init s₁)
    (hterm₁ : s₁.IsTerminal mkt)
    (hrtc₂ : Relation.ReflTransGen (PolyGSStep mkt) PolyGSState.init s₂)
    (hterm₂ : s₂.IsTerminal mkt) :
    s₁.toMatching = s₂.toMatching := by
  classical
  obtain ⟨hfeas₁, hstab₁⟩ := (PolyGSInvariant.reflTransGen hrtc₁).isFeasible_and_isStable hterm₁
  obtain ⟨hfeas₂, hstab₂⟩ := (PolyGSInvariant.reflTransGen hrtc₂).isFeasible_and_isStable hterm₂
  exact QuotaMarket.ManDominates.antisymm hstrict hfeas₁ hfeas₂
    (manDominates_of_polyGS_terminal hstrict hrtc₁ hterm₁ hfeas₂ hstab₂)
    (manDominates_of_polyGS_terminal hstrict hrtc₂ hterm₂ hfeas₁ hstab₁)

/-- Under strict preferences, the computable deterministic execution `polyGSExec mkt` coincides
with `polyGS mkt`. -/
theorem polyGSExec_eq_polyGS (mkt : QuotaMarket M W)
    [Fintype M] [Fintype W] [LinearOrder M] [LinearOrder W]
    [∀ m, DecidableRel (mkt.prefM m).le] [∀ w, DecidableRel (mkt.prefW w).le]
    (hstrict : mkt.IsStrict) :
    polyGSExec mkt = polyGS mkt := by
  obtain ⟨s₁, hrtc₁, hterm₁, hmatch₁⟩ := polyGSExec_reaches_terminal mkt
  obtain ⟨s₂, hrtc₂, hterm₂, hmatch₂⟩ := polyGS_spec mkt
  rw [hmatch₁, hmatch₂]
  exact toMatching_eq_of_polyGS_terminal hstrict hrtc₁ hterm₁ hrtc₂ hterm₂

/-- Uniqueness of the proposer-optimal stable matching under strict preferences. -/
theorem eq_polyGS_of_manDominates {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {μ : Finset (M × W)}
    (hfeas : mkt.IsFeasible μ) (hstab : mkt.IsStable μ)
    (hopt : ∀ μ', mkt.IsFeasible μ' → mkt.IsStable μ' → mkt.ManDominates μ μ') :
    μ = polyGS mkt :=
  QuotaMarket.ManDominates.antisymm hstrict hfeas (polyGS_isFeasible mkt)
    (hopt (polyGS mkt) (polyGS_isFeasible mkt) (polyGS_isStable mkt))
    (manDominates_polyGS hstrict hfeas hstab)

end UniquenessAndOrderIndependence

section ReceiverPessimalityAndRuralHospitals

variable {M W : Type*}

private lemma partnersW_subset_or_forall_lt_of_polyGS_terminal {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {s : PolyGSState M W}
    (hrtc : Relation.ReflTransGen (PolyGSStep mkt) PolyGSState.init s)
    (_hterm : s.IsTerminal mkt)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') (w : W) :
    ∀ m ∈ partnersW s.toMatching w, m ∉ partnersW μ' w →
      (partnersW μ' w).card = mkt.quotaW w ∧
        ∀ m' ∈ partnersW μ' w, (mkt.prefW w).le (some m) (some m') := by
  intro m hm_in hm_not
  have hs := PolyGSInvariant.reflTransGen hrtc
  have hm_eng : m ∈ s.engaged w := by rwa [PolyGSState.partnersW_toMatching] at hm_in
  have hmw_not : (m, w) ∉ μ' := fun h ↦ hm_not ((mem_partnersW μ' w m).mpr h)
  have hprefM : (mkt.prefM m).PrefersOverSet (some w) (mkt.filledM μ' m) :=
    prefersOverSet_filledM_of_engaged hstrict hs hfeas hstab hm_eng hmw_not
      fun w' hmw' hw'_prop ↦ by_contra fun hm_not_eng ↦
        not_rejected_achievable_of_polyGS hstrict hrtc hfeas hstab hmw' ⟨hw'_prop, hm_not_eng⟩
  have hnot_prefW : ¬ (mkt.prefW w).PrefersOverSet (some m) (mkt.filledW μ' w) :=
    fun hprefW ↦ hstab.not_isBlockingPair m w ⟨hmw_not, hprefM, hprefW⟩
  have haccW : (mkt.prefW w).Acceptable m := (hs.engaged_acceptable m w hm_eng).2
  have hcard_eq : (partnersW μ' w).card = mkt.quotaW w :=
    Nat.le_antisymm (hfeas.2 w) (Nat.le_of_not_lt fun hlt ↦
      hnot_prefW ⟨none, (mkt.mem_filledW_none μ' w).mpr hlt, haccW⟩)
  refine ⟨hcard_eq, fun m' hm' ↦ ?_⟩
  rw [← (mkt.prefW w).not_lt_iff_le]
  exact fun hlt ↦
    hnot_prefW ⟨some m', (mkt.mem_filledW_some μ' w m').mpr ((mem_partnersW μ' w m').mp hm'), hlt⟩

/-- Receiver-pessimality for arbitrary terminal states of polygamous Gale–Shapley under strict
preferences: every feasible stable matching `μ'` woman-dominates every reachable terminal
matching. -/
theorem womanPessimal_of_polyGS_terminal {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {s : PolyGSState M W}
    (hrtc : Relation.ReflTransGen (PolyGSStep mkt) PolyGSState.init s)
    (hterm : s.IsTerminal mkt)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') :
    mkt.WomanDominates μ' s.toMatching := by
  obtain ⟨hfeas_s, hstab_s⟩ := (PolyGSInvariant.reflTransGen hrtc).isFeasible_and_isStable hterm
  exact womanDominates_of_replacement hfeas hfeas_s hstab hstrict
    (partnersW_subset_or_forall_lt_of_polyGS_terminal hstrict hrtc hterm hfeas hstab)

/-- Receiver-pessimality of `polyGS mkt` under strict preferences: every feasible stable matching
`μ'` woman-dominates `polyGS mkt`. -/
theorem womanPessimal_polyGS {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') :
    mkt.WomanDominates μ' (polyGS mkt) := by
  obtain ⟨s, hrtc, hterm, hmatch⟩ := polyGS_spec mkt
  rw [hmatch]
  exact womanPessimal_of_polyGS_terminal hstrict hrtc hterm hfeas hstab

/-- Uniqueness of the receiver-pessimal stable matching under strict preferences. -/
theorem eq_polyGS_of_womanPessimal {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {μ : Finset (M × W)}
    (hfeas : mkt.IsFeasible μ) (hstab : mkt.IsStable μ)
    (hpess : ∀ μ', mkt.IsFeasible μ' → mkt.IsStable μ' → mkt.WomanDominates μ' μ) :
    μ = polyGS mkt :=
  QuotaMarket.WomanDominates.antisymm hstrict hfeas (polyGS_isFeasible mkt)
    (womanPessimal_polyGS hstrict hfeas hstab)
    (hpess (polyGS mkt) (polyGS_isFeasible mkt) (polyGS_isStable mkt))

private lemma card_fin_filter_getElem {τ : Type*} (l : List τ) (P : τ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin l.length ↦ P l[i])).card =
      ((l : Multiset τ).filter P).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [← Multiset.cons_coe]
    have huniv : (Finset.univ : Finset (Fin (a :: t).length)) =
        insert 0 ((Finset.univ : Finset (Fin t.length)).map
          ⟨Fin.succ, Fin.succ_injective t.length⟩) := by
      ext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp
    rw [huniv, Finset.filter_insert]
    split_ifs with ha
    · change P a at ha
      rw [Finset.card_insert_of_notMem (by simp), Finset.filter_map, Finset.card_map,
        Multiset.filter_cons_of_pos _ ha, Multiset.card_cons]
      simpa [Function.comp_def] using ih
    · change ¬ P a at ha
      rw [Finset.filter_map, Finset.card_map, Multiset.filter_cons_of_neg _ ha]
      simpa [Function.comp_def] using ih

private lemma card_partners_le_of_sorted {α : Type*} (p : Preference α) (q : ℕ)
    (S₁ S₂ : Finset α) (hcard₁ : S₁.card ≤ q) (hcard₂ : S₂.card ≤ q)
    (hacc₁ : ∀ a ∈ S₁, p.Acceptable a) (hacc₂ : ∀ a ∈ S₂, p.Acceptable a)
    {l₁ l₂ : List (Option α)}
    (hl₁_coe : (l₁ : Multiset (Option α)) = S₁.val.map some + Multiset.replicate (q - S₁.card) none)
    (hl₂_coe : (l₂ : Multiset (Option α)) = S₂.val.map some + Multiset.replicate (q - S₂.card) none)
    (hdom : ∀ (i : ℕ) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length), p.le l₂[i] l₁[i]) :
    S₂.card ≤ S₁.card := by
  classical
  have hlen₁ : l₁.length = q := by
    rw [← Multiset.coe_card, hl₁_coe]
    exact card_filled_eq S₁ q hcard₁
  have hlen₂ : l₂.length = q := by
    rw [← Multiset.coe_card, hl₂_coe]
    exact card_filled_eq S₂ q hcard₂
  have hcount : ∀ (S : Finset α) (l : List (Option α)), (∀ a ∈ S, p.Acceptable a) →
      (l : Multiset (Option α)) = S.val.map some + Multiset.replicate (q - S.card) none →
      (Finset.univ.filter (fun i : Fin l.length ↦ p.lt none l[i])).card = S.card := by
    intro S l hacc hcoe
    have hfilt_eq : Finset.univ.filter (fun i : Fin l.length ↦ p.lt none l[i]) =
        @Finset.filter (Fin l.length) (fun i ↦ p.lt none l[i])
          (fun i ↦ Classical.decPred (fun u ↦ p.lt none u) l[i]) Finset.univ :=
      Finset.filter_congr_decidable Finset.univ (fun i : Fin l.length ↦ p.lt none l[i])
        (fun i ↦ Classical.decPred (fun u ↦ p.lt none u) l[i])
    rw [hfilt_eq, @card_fin_filter_getElem _ l (fun u ↦ p.lt none u) (Classical.decPred _),
      hcoe, Multiset.filter_add]
    have hrep : (Multiset.replicate (q - S.card) none).filter (fun u ↦ p.lt none u) = 0 := by
      refine (Multiset.eq_zero_iff_forall_notMem).mpr fun u hu ↦ ?_
      obtain ⟨hmem, hlt⟩ := Multiset.mem_filter.mp hu
      obtain ⟨_, rfl⟩ := Multiset.mem_replicate.mp hmem
      exact p.lt_irrefl none hlt
    have hsome : (S.val.map some).filter (fun u ↦ p.lt none u) = S.val.map some :=
      Multiset.filter_eq_self.mpr fun u hu ↦ by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hu; exact hacc a ha
    rw [hrep, add_zero, hsome, Multiset.card_map, Finset.card_val]
  rw [← hcount S₂ l₂ hacc₂ hl₂_coe, ← hcount S₁ l₁ hacc₁ hl₁_coe]
  let e : Fin l₂.length ≃ Fin l₁.length := (Fin.castOrderIso (hlen₂.trans hlen₁.symm)).toEquiv
  refine Finset.card_le_card_of_injOn (fun i ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
  rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
  exact ⟨Finset.mem_univ _, p.lt_of_lt_of_le hi.2 (hdom i.1 (e i).2 i.2)⟩

private lemma card_partnersM_le_polyGS {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {μ' : Finset (M × W)}
    (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') (m : M) :
    (partnersM μ' m).card ≤ (partnersM (polyGS mkt) m).card := by
  classical
  exact card_partners_le_of_sorted (mkt.prefM m) (mkt.quotaM m)
    (partnersM (polyGS mkt) m) (partnersM μ' m)
    ((polyGS_isFeasible mkt).1 m) (hfeas.1 m)
    (fun w hw ↦ ((polyGS_isStable mkt).acceptable_of_mem hstrict ((mem_partnersM _ m w).mp hw)).1)
    (fun w hw ↦ (hstab.acceptable_of_mem hstrict ((mem_partnersM _ m w).mp hw)).1)
    (by rw [mkt.coe_sortedPartnersM, mkt.filledM_def])
    (by rw [mkt.coe_sortedPartnersM, mkt.filledM_def])
    (manDominates_polyGS hstrict hfeas hstab m)

private lemma card_partnersW_polyGS_le {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {μ' : Finset (M × W)}
    (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') (w : W) :
    (partnersW (polyGS mkt) w).card ≤ (partnersW μ' w).card := by
  classical
  exact card_partners_le_of_sorted (mkt.prefW w) (mkt.quotaW w)
    (partnersW μ' w) (partnersW (polyGS mkt) w)
    (hfeas.2 w) ((polyGS_isFeasible mkt).2 w)
    (fun m hm ↦ (hstab.acceptable_of_mem hstrict ((mem_partnersW _ w m).mp hm)).2)
    (fun m hm ↦ ((polyGS_isStable mkt).acceptable_of_mem hstrict ((mem_partnersW _ w m).mp hm)).2)
    (by rw [mkt.coe_sortedPartnersW, mkt.filledW_def])
    (by rw [mkt.coe_sortedPartnersW, mkt.filledW_def])
    (womanPessimal_polyGS hstrict hfeas hstab w)

/-- Rural Hospitals theorem (proposer partner-count invariance): under strict preferences, every
proposer matches with the exact same number of partners in every stable matching as in
`polyGS mkt`. -/
theorem card_partnersM_eq_of_isStable_of_isStrict {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') (m : M) :
    (partnersM μ' m).card = (partnersM (polyGS mkt) m).card := by
  have hM := card_partnersM_le_polyGS hstrict hfeas hstab
  have hW := card_partnersW_polyGS_le hstrict hfeas hstab
  have hsumM := Finset.sum_le_sum (fun m₀ (_ : m₀ ∈ Finset.univ) ↦ hM m₀)
  have hsumW := Finset.sum_le_sum (fun w₀ (_ : w₀ ∈ Finset.univ) ↦ hW w₀)
  rw [sum_card_partnersM_eq, sum_card_partnersM_eq] at hsumM
  rw [sum_card_partnersW_eq, sum_card_partnersW_eq] at hsumW
  have hsum_eq : ∑ m₀ ∈ (Finset.univ : Finset M), (partnersM μ' m₀).card =
      ∑ m₀ ∈ (Finset.univ : Finset M), (partnersM (polyGS mkt) m₀).card := by
    rw [sum_card_partnersM_eq, sum_card_partnersM_eq]
    omega
  exact (Finset.sum_eq_sum_iff_of_le (fun m₀ _ ↦ hM m₀)).mp hsum_eq m (Finset.mem_univ m)

/-- Rural Hospitals theorem (receiver partner-count invariance): under strict preferences, every
receiver matches with the exact same number of partners in every stable matching as in
`polyGS mkt`. -/
theorem card_partnersW_eq_of_isStable_of_isStrict {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') (w : W) :
    (partnersW μ' w).card = (partnersW (polyGS mkt) w).card := by
  have hW := card_partnersW_polyGS_le hstrict hfeas hstab
  have hsum_eq : ∑ w₀ ∈ (Finset.univ : Finset W), (partnersW (polyGS mkt) w₀).card =
      ∑ w₀ ∈ (Finset.univ : Finset W), (partnersW μ' w₀).card := by
    simp_rw [sum_card_partnersW_eq, ← sum_card_partnersM_eq]
    exact Finset.sum_congr rfl fun m₀ _ ↦
      (card_partnersM_eq_of_isStable_of_isStrict hstrict hfeas hstab m₀).symm
  exact ((Finset.sum_eq_sum_iff_of_le (fun w₀ _ ↦ hW w₀)).mp hsum_eq w (Finset.mem_univ w)).symm

/-- Rural Hospitals theorem (total matched-cardinality invariance): under strict preferences, every
feasible stable matching has the exact same cardinality as `polyGS mkt`. -/
theorem card_eq_of_isStable_of_isStrict {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') :
    μ'.card = (polyGS mkt).card := by
  rw [← sum_card_partnersM_eq μ', ← sum_card_partnersM_eq (polyGS mkt)]
  exact Finset.sum_congr rfl fun m _ ↦
    card_partnersM_eq_of_isStable_of_isStrict hstrict hfeas hstab m

/-- Rural Hospitals theorem (unfilled proposer quota rigidity): under strict preferences, if a
proposer does not fill their quota in a stable matching `μ'`, their partner set in `μ'` is
identical to their partner set in `polyGS mkt`. -/
theorem partnersM_eq_of_card_lt_of_isStable_of_isStrict {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ')
    {m : M} (hlt : (partnersM μ' m).card < mkt.quotaM m) :
    partnersM μ' m = partnersM (polyGS mkt) m := by
  obtain ⟨s, hrtc, hterm, hmatch⟩ := polyGS_spec mkt
  have hcard_eq := card_partnersM_eq_of_isStable_of_isStrict hstrict hfeas hstab m
  rw [hmatch] at hcard_eq ⊢
  refine Finset.eq_of_subset_of_card_le (fun w hw ↦ ?_) hcard_eq.ge
  by_contra hw_not
  have hfull := (partnersM_subset_or_forall_lt_of_polyGS_terminal hstrict hrtc hterm hfeas hstab m
    w hw hw_not).1
  omega

/-- Rural Hospitals theorem (unfilled receiver quota rigidity): under strict preferences, if a
receiver does not fill their quota in a stable matching `μ'`, their partner set in `μ'` is
identical to their partner set in `polyGS mkt`. -/
theorem partnersW_eq_of_card_lt_of_isStable_of_isStrict {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ')
    {w : W} (hlt : (partnersW μ' w).card < mkt.quotaW w) :
    partnersW μ' w = partnersW (polyGS mkt) w := by
  obtain ⟨s, hrtc, hterm, hmatch⟩ := polyGS_spec mkt
  have hcard_eq := card_partnersW_eq_of_isStable_of_isStrict hstrict hfeas hstab w
  rw [hmatch] at hcard_eq ⊢
  refine (Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_) hcard_eq.le).symm
  by_contra hm_not
  have hfull := (partnersW_subset_or_forall_lt_of_polyGS_terminal hstrict hrtc hterm hfeas hstab w
    m hm hm_not).1
  omega

end ReceiverPessimalityAndRuralHospitals

section DualAndSpecializations

variable {M W S C : Type*}

/-- Receiver-proposing polygamous Gale–Shapley matching obtained by running `polyGS` on the
role-swapped market `mkt.swap` and transposing pairs back to `M × W`. -/
noncomputable def polyGSWomanProposing (mkt : QuotaMarket M W)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] : Finset (M × W) :=
  (polyGS mkt.swap).image Prod.swap

/-- Definitional unfolding of `polyGSWomanProposing`. -/
theorem polyGSWomanProposing_def (mkt : QuotaMarket M W)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] :
    polyGSWomanProposing mkt = (polyGS mkt.swap).image Prod.swap := by rfl

/-- Membership in `polyGSWomanProposing mkt`. -/
@[simp] theorem mem_polyGSWomanProposing (mkt : QuotaMarket M W)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] (m : M) (w : W) :
    (m, w) ∈ polyGSWomanProposing mkt ↔ (w, m) ∈ polyGS mkt.swap := by
  simp [polyGSWomanProposing_def]

/-- `polyGSWomanProposing mkt` is feasible in `mkt`. -/
theorem polyGSWomanProposing_isFeasible (mkt : QuotaMarket M W)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] :
    mkt.IsFeasible (polyGSWomanProposing mkt) := by
  rw [polyGSWomanProposing_def, ← mkt.isFeasible_swap_iff]
  simpa [Finset.image_image] using polyGS_isFeasible mkt.swap

/-- `polyGSWomanProposing mkt` is stable in `mkt`. -/
theorem polyGSWomanProposing_isStable (mkt : QuotaMarket M W)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] :
    mkt.IsStable (polyGSWomanProposing mkt) := by
  rw [polyGSWomanProposing_def, ← mkt.isStable_swap_iff]
  simpa [Finset.image_image] using polyGS_isStable mkt.swap

private lemma sortedPartnersW_swap_getElem {M W : Type*} [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W)
    (hstrict : mkt.IsStrict) (ν : Finset (W × M)) (w : W) (i : ℕ)
    (hi : i < (mkt.sortedPartnersW (ν.image Prod.swap) w).length) :
    ∃ hi' : i < (mkt.swap.sortedPartnersM ν w).length,
      (mkt.sortedPartnersW (ν.image Prod.swap) w)[i]'hi =
        (mkt.swap.sortedPartnersM ν w)[i]'hi' := by
  have hperm : (mkt.sortedPartnersW (ν.image Prod.swap) w).Perm
      (mkt.swap.sortedPartnersM ν w) := by
    rw [← Multiset.coe_eq_coe, mkt.coe_sortedPartnersW, mkt.swap.coe_sortedPartnersM,
      ← mkt.filledM_swap (ν.image Prod.swap) w, Finset.image_image]
    simp
  have heq := hperm.eq_of_pairwise (fun _ _ _ _ hxy hyx ↦ (hstrict.2 w) hyx hxy)
    (mkt.pairwise_sortedPartnersW (ν.image Prod.swap) w)
    (by simpa using mkt.swap.pairwise_sortedPartnersM ν w)
  exact ⟨heq ▸ hi, by simp [heq]⟩

private lemma sortedPartnersM_swap_getElem {M W : Type*} [DecidableEq M] [DecidableEq W]
    (mkt : QuotaMarket M W)
    (hstrict : mkt.IsStrict) (ν : Finset (W × M)) (m : M) (i : ℕ)
    (hi : i < (mkt.sortedPartnersM (ν.image Prod.swap) m).length) :
    ∃ hi' : i < (mkt.swap.sortedPartnersW ν m).length,
      (mkt.sortedPartnersM (ν.image Prod.swap) m)[i]'hi =
        (mkt.swap.sortedPartnersW ν m)[i]'hi' := by
  have hperm : (mkt.sortedPartnersM (ν.image Prod.swap) m).Perm
      (mkt.swap.sortedPartnersW ν m) := by
    rw [← Multiset.coe_eq_coe, mkt.coe_sortedPartnersM, mkt.swap.coe_sortedPartnersW,
      ← mkt.filledW_swap (ν.image Prod.swap) m, Finset.image_image]
    simp
  have heq := hperm.eq_of_pairwise (fun _ _ _ _ hxy hyx ↦ (hstrict.1 m) hyx hxy)
    (mkt.pairwise_sortedPartnersM (ν.image Prod.swap) m)
    (by simpa using mkt.swap.pairwise_sortedPartnersW ν m)
  exact ⟨heq ▸ hi, by simp [heq]⟩

/-- Receiver-optimality of `polyGSWomanProposing mkt` under strict preferences:
`polyGSWomanProposing mkt` woman-dominates every feasible stable matching `μ'`. -/
theorem womanDominates_polyGSWomanProposing {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') :
    mkt.WomanDominates (polyGSWomanProposing mkt) μ' := by
  have hdom := manDominates_polyGS (mkt.isStrict_swap_iff.mpr hstrict)
    ((mkt.isFeasible_swap_iff μ').mpr hfeas) ((mkt.isStable_swap_iff μ').mpr hstab)
  have hμ'_eq : (μ'.image Prod.swap).image Prod.swap = μ' := by simp [Finset.image_image]
  rw [← hμ'_eq, polyGSWomanProposing_def]
  intro w i hi₁ hi₂
  obtain ⟨hi₁', hget₁⟩ := sortedPartnersW_swap_getElem mkt hstrict (polyGS mkt.swap) w i hi₁
  obtain ⟨hi₂', hget₂⟩ := sortedPartnersW_swap_getElem mkt hstrict (μ'.image Prod.swap) w i hi₂
  rw [hget₁, hget₂]
  simpa using hdom w i hi₁' hi₂'

/-- Proposer-pessimality of `polyGSWomanProposing mkt` under strict preferences: every feasible
stable matching `μ'` man-dominates `polyGSWomanProposing mkt`. -/
theorem manPessimal_polyGSWomanProposing {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') :
    mkt.ManDominates μ' (polyGSWomanProposing mkt) := by
  have hpess := womanPessimal_polyGS (mkt.isStrict_swap_iff.mpr hstrict)
    ((mkt.isFeasible_swap_iff μ').mpr hfeas) ((mkt.isStable_swap_iff μ').mpr hstab)
  have hμ'_eq : (μ'.image Prod.swap).image Prod.swap = μ' := by simp [Finset.image_image]
  rw [← hμ'_eq, polyGSWomanProposing_def]
  intro m i hi₁ hi₂
  obtain ⟨hi₁', hget₁⟩ := sortedPartnersM_swap_getElem mkt hstrict (μ'.image Prod.swap) m i hi₁
  obtain ⟨hi₂', hget₂⟩ := sortedPartnersM_swap_getElem mkt hstrict (polyGS mkt.swap) m i hi₂
  rw [hget₁, hget₂]
  simpa using hpess m i hi₁' hi₂'

/-- College admission algorithm via unit-capacity college replication: runs `polyGS` on
`extendedMarket mkt` and projects the resulting matching back to `S × C`. -/
noncomputable def collegeAdmissionAlgorithm (mkt : QuotaMarket S C)
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C] : Finset (S × C) :=
  mapFromExtendedMarket (polyGS (extendedMarket mkt))

/-- Definitional unfolding of `collegeAdmissionAlgorithm`. -/
theorem collegeAdmissionAlgorithm_def (mkt : QuotaMarket S C)
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C] :
    collegeAdmissionAlgorithm mkt = mapFromExtendedMarket (polyGS (extendedMarket mkt)) := by rfl

/-- Membership in `collegeAdmissionAlgorithm mkt`. -/
@[simp] theorem mem_collegeAdmissionAlgorithm (mkt : QuotaMarket S C)
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C] (s : S) (c : C) :
    (s, c) ∈ collegeAdmissionAlgorithm mkt ↔
      ∃ i : Fin (mkt.quotaW c), (s, ⟨c, i⟩) ∈ polyGS (extendedMarket mkt) := by
  simp [collegeAdmissionAlgorithm_def]

/-- `collegeAdmissionAlgorithm mkt` is feasible in any college admission market. -/
theorem collegeAdmissionAlgorithm_isFeasible {mkt : QuotaMarket S C}
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    (hmkt : mkt.IsCollegeAdmission) :
    mkt.IsFeasible (collegeAdmissionAlgorithm mkt) :=
  isFeasible_mapFromExtendedMarket hmkt (polyGS_isFeasible (extendedMarket mkt))

/-- `collegeAdmissionAlgorithm mkt` is stable in any college admission market. -/
theorem collegeAdmissionAlgorithm_isStable {mkt : QuotaMarket S C}
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    (hmkt : mkt.IsCollegeAdmission) :
    mkt.IsStable (collegeAdmissionAlgorithm mkt) :=
  (isStable_mapFromExtendedMarket_iff hmkt (polyGS_isFeasible (extendedMarket mkt))).mpr
    (polyGS_isStable (extendedMarket mkt))

/-- Every finite college admission market admits a feasible and stable matching. -/
theorem collegeAdmission_exists_isFeasible_isStable (mkt : QuotaMarket S C)
    [Finite S] [Finite C] [DecidableEq S] [DecidableEq C]
    (hmkt : mkt.IsCollegeAdmission) :
    ∃ μ, mkt.IsFeasible μ ∧ mkt.IsStable μ := by
  have := Fintype.ofFinite S
  have := Fintype.ofFinite C
  exact ⟨collegeAdmissionAlgorithm mkt, collegeAdmissionAlgorithm_isFeasible hmkt,
    collegeAdmissionAlgorithm_isStable hmkt⟩

private lemma step_rejection_witness_extended {mkt : QuotaMarket S C}
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    (hstrict : mkt.IsStrict)
    {s₀ s₁ : PolyGSState S (Σ c : C, Fin (mkt.quotaW c))}
    (hs₀ : PolyGSInvariant (extendedMarket mkt) s₀)
    (hstep : PolyGSStep (extendedMarket mkt) s₀ s₁)
    {ν : Finset (S × C)} (hstab : mkt.IsStable ν)
    {s : S} {c : C} (hsc : (s, c) ∈ ν)
    (hall : ∀ j : Fin (mkt.quotaW c), ⟨c, j⟩ ∈ s₁.proposed s ∧ s ∉ s₁.engaged ⟨c, j⟩)
    (i₀ : Fin (mkt.quotaW c))
    (hi₀ : ¬ (⟨c, i₀⟩ ∈ s₀.proposed s ∧ s ∉ s₀.engaged ⟨c, i₀⟩)) :
    (∀ j : Fin (mkt.quotaW c), ∃ s_j ∈ s₁.engaged ⟨c, j⟩,
      (mkt.prefW c).lt (some s) (some s_j)) ∧
    (∀ c' ≠ c, ∀ (j' : Fin (mkt.quotaW c')) (s' : S),
      ⟨c', j'⟩ ∈ s₁.proposed s' ↔ ⟨c', j'⟩ ∈ s₀.proposed s') ∧
    (∀ c' ≠ c, ∀ (j' : Fin (mkt.quotaW c')),
      s₁.engaged ⟨c', j'⟩ = s₀.engaged ⟨c', j'⟩) := by
  have haccW_s : (mkt.prefW c).Acceptable s := (hstab.acceptable_of_mem hstrict hsc).2
  have hs₁ : PolyGSInvariant (extendedMarket mkt) s₁ := hs₀.step hstep
  have hne_pair : ∀ c' ≠ c, ∀ (j' : Fin (mkt.quotaW c')),
      (⟨c', j'⟩ : Σ c'' : C, Fin (mkt.quotaW c'')) ≠ ⟨c, i₀⟩ :=
    fun _ hc' _ h ↦ hc' (Sigma.mk.inj_iff.mp h).1
  refine ⟨fun j ↦ ?_, ?_⟩
  · rcases hs₁.rejected_woman_monotone s ⟨c, j⟩ (hall j).1 (hall j).2 with
        hnotacc | ⟨hfull, hle⟩
    · exact absurd haccW_s (by simpa using hnotacc)
    · rw [extendedMarket_quotaW] at hfull
      obtain ⟨s_j, hs_j⟩ := Finset.card_eq_one.mp hfull
      have hs_j_mem : s_j ∈ s₁.engaged ⟨c, j⟩ := hs_j ▸ Finset.mem_singleton_self s_j
      have hne_s : (some s : Option S) ≠ some s_j :=
        fun h ↦ (hall j).2 (Option.some.inj h ▸ hs_j_mem)
      exact ⟨s_j, hs_j_mem, (hstrict.2 c).lt_iff_le_and_ne.mpr
        ⟨by simpa using hle s_j hs_j_mem, hne_s⟩⟩
  · cases hstep with
    | proposeSelf _ _ _ => exact ⟨fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ ↦ rfl⟩
    | proposeAcceptFree m_act w_act _ _ _ _ _ _ =>
      have hw_eq : w_act = ⟨c, i₀⟩ := by
        by_contra hne
        have hs₀_not : s ∉ s₀.engaged ⟨c, i₀⟩ := by
          simpa [Function.update_of_ne (Ne.symm hne)] using (hall i₀).2
        exact hi₀ ⟨mem_update_insert_ne _ s m_act ⟨c, i₀⟩ w_act hne (hall i₀).1, hs₀_not⟩
      obtain rfl := hw_eq.symm
      exact ⟨fun c' hc' j' s' ↦ mem_update_insert_iff_of_ne _ s' m_act _ _ (hne_pair c' hc' j'),
        fun c' hc' j' ↦ Function.update_of_ne (hne_pair c' hc' j') _ _⟩
    | proposeSwap m_act w_act m' _ _ _ _ _ _ _ _ =>
      have hw_eq : w_act = ⟨c, i₀⟩ := by
        by_contra hne
        have hs₀_not : s ∉ s₀.engaged ⟨c, i₀⟩ := by
          simpa [Function.update_of_ne (Ne.symm hne)] using (hall i₀).2
        exact hi₀ ⟨mem_update_insert_ne _ s m_act ⟨c, i₀⟩ w_act hne (hall i₀).1, hs₀_not⟩
      obtain rfl := hw_eq.symm
      exact ⟨fun c' hc' j' s' ↦ mem_update_insert_iff_of_ne _ s' m_act _ _ (hne_pair c' hc' j'),
        fun c' hc' j' ↦ Function.update_of_ne (hne_pair c' hc' j') _ _⟩
    | proposeReject m_act w_act _ _ _ _ _ =>
      have hw_eq : w_act = ⟨c, i₀⟩ := by
        by_contra hne
        exact hi₀ ⟨mem_update_insert_ne _ s m_act ⟨c, i₀⟩ w_act hne (hall i₀).1, (hall i₀).2⟩
      obtain rfl := hw_eq.symm
      exact ⟨fun c' hc' j' s' ↦ mem_update_insert_iff_of_ne _ s' m_act _ _ (hne_pair c' hc' j'),
        fun _ _ _ ↦ rfl⟩

private lemma not_rejected_achievable_extended {mkt : QuotaMarket S C}
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    (hmkt : mkt.IsCollegeAdmission) (hstrict : mkt.IsStrict)
    {st : PolyGSState S (Σ c : C, Fin (mkt.quotaW c))}
    (hrtc : Relation.ReflTransGen (PolyGSStep (extendedMarket mkt)) PolyGSState.init st)
    {ν : Finset (S × C)} (hfeas : mkt.IsFeasible ν) (hstab : mkt.IsStable ν)
    {s : S} {c : C} (hsc : (s, c) ∈ ν) :
    ¬ (∀ j : Fin (mkt.quotaW c), ⟨c, j⟩ ∈ st.proposed s ∧ s ∉ st.engaged ⟨c, j⟩) := by
  intro hbad
  let Bad : PolyGSState S (Σ c : C, Fin (mkt.quotaW c)) → Prop := fun st' ↦
    ∃ s' c', (s', c') ∈ ν ∧
      ∀ j : Fin (mkt.quotaW c'), ⟨c', j⟩ ∈ st'.proposed s' ∧ s' ∉ st'.engaged ⟨c', j⟩
  have h0 : ¬ Bad PolyGSState.init := by
    rintro ⟨s', c', hs'c', hall⟩
    have hpos : 0 < mkt.quotaW c' := Nat.lt_of_lt_of_le
      (Finset.card_pos.mpr ⟨s', (mem_partnersW ν c' s').mpr hs'c'⟩) (hfeas.2 c')
    simpa using (hall ⟨0, hpos⟩).1
  obtain ⟨st₀, st₁, hrtc₀, hstep, hnotBad₀, s₀, c₀, hs₀c₀, hall⟩ :=
    exists_first_bad_step hrtc Bad h0 ⟨s, c, hsc, hbad⟩
  have hnotBad₀' : ∀ s' c', (s', c') ∈ ν →
      ¬ (∀ j : Fin (mkt.quotaW c'), ⟨c', j⟩ ∈ st₀.proposed s' ∧ s' ∉ st₀.engaged ⟨c', j⟩) :=
    fun s' c' h1 h2 ↦ hnotBad₀ ⟨s', c', h1, h2⟩
  have hi₀_ex : ∃ i₀ : Fin (mkt.quotaW c₀),
      ¬ (⟨c₀, i₀⟩ ∈ st₀.proposed s₀ ∧ s₀ ∉ st₀.engaged ⟨c₀, i₀⟩) := by
    by_contra hno
    push Not at hno
    exact hnotBad₀' s₀ c₀ hs₀c₀ hno
  obtain ⟨i₀, hi₀⟩ := hi₀_ex
  have hs₀ : PolyGSInvariant (extendedMarket mkt) st₀ := PolyGSInvariant.reflTransGen hrtc₀
  have hs₁ : PolyGSInvariant (extendedMarket mkt) st₁ := hs₀.step hstep
  obtain ⟨hwit, hprop_other, heng_other⟩ := step_rejection_witness_extended hstrict hs₀
    hstep hstab hs₀c₀ hall i₀ hi₀
  choose sj hsj_eng hsj_lt using hwit
  have hsj_inj : Function.Injective sj := fun j₁ j₂ heq ↦ by
    have hqM := hs₁.quotaM_le (sj j₁)
    rw [PolyGSState.usedQuotaM_def, extendedMarket_quotaM] at hqM
    have hle1 : (st₁.manEngaged (sj j₁)).card ≤ 1 := by omega
    have hm1 : (⟨c₀, j₁⟩ : Σ c' : C, Fin (mkt.quotaW c')) ∈ st₁.manEngaged (sj j₁) :=
      (PolyGSState.mem_manEngaged _ _ _).mpr (hsj_eng j₁)
    have hm2 : (⟨c₀, j₂⟩ : Σ c' : C, Fin (mkt.quotaW c')) ∈ st₁.manEngaged (sj j₁) :=
      (PolyGSState.mem_manEngaged _ _ _).mpr (heq ▸ hsj_eng j₂)
    exact eq_of_heq (Sigma.mk.inj_iff.mp (Finset.card_le_one.mp hle1 _ hm1 _ hm2)).2
  set S_eng := (Finset.univ : Finset (Fin (mkt.quotaW c₀))).image sj
  have hS_eng_card : S_eng.card = mkt.quotaW c₀ := by
    rw [Finset.card_image_of_injective _ hsj_inj, Finset.card_fin]
  have hnot_sub : ¬ (S_eng ⊆ partnersW ν c₀) := fun hsub ↦ by
    have heq : S_eng = partnersW ν c₀ :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hS_eng_card]; exact hfeas.2 c₀)
    obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp (heq ▸ (mem_partnersW ν c₀ s₀).mpr hs₀c₀)
    exact (hall j).2 (hj_eq ▸ hsj_eng j)
  obtain ⟨s_miss, hs_miss_in, hs_miss_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs_miss_in
  have hsjc₀_not : (sj j, c₀) ∉ ν := fun h ↦ hs_miss_not ((mem_partnersW ν c₀ (sj j)).mpr h)
  have hprefW : (mkt.prefW c₀).PrefersOverSet (some (sj j)) (mkt.filledW ν c₀) :=
    ⟨some s₀, (mkt.mem_filledW_some ν c₀ s₀).mpr hs₀c₀, hsj_lt j⟩
  have hprefM : (mkt.prefM (sj j)).PrefersOverSet (some c₀) (mkt.filledM ν (sj j)) := by
    rw [(mkt.prefM (sj j)).prefersOverSet_def]
    have haccM : (mkt.prefM (sj j)).Acceptable c₀ := by
      simpa [Preference.acceptable_def] using (hs₁.engaged_acceptable (sj j) ⟨c₀, j⟩ (hsj_eng j)).1
    by_cases hcard : (partnersM ν (sj j)).card < mkt.quotaM (sj j)
    · exact ⟨none, (mkt.mem_filledM_none ν (sj j)).mpr hcard, haccM⟩
    · have hq1 : mkt.quotaM (sj j) = 1 := hmkt (sj j)
      have hcard1 : (partnersM ν (sj j)).card = 1 := by have := hfeas.1 (sj j); omega
      obtain ⟨c', hc'⟩ := Finset.card_eq_one.mp hcard1
      have hsjc' : (sj j, c') ∈ ν :=
        (mem_partnersM ν (sj j) c').mp (hc' ▸ Finset.mem_singleton_self c')
      have hc'_ne : c' ≠ c₀ := fun heq ↦ hsjc₀_not (heq ▸ hsjc')
      have hex_j' : ∃ j' : Fin (mkt.quotaW c'),
          ⟨c', j'⟩ ∉ st₀.proposed (sj j) ∨ sj j ∈ st₀.engaged ⟨c', j'⟩ := by
        by_contra hno
        push Not at hno
        exact hnotBad₀' (sj j) c' hsjc' hno
      obtain ⟨j', hj'⟩ := hex_j'
      have hsj_not_eng₀ : sj j ∉ st₀.engaged ⟨c', j'⟩ := by
        rw [← heng_other c' hc'_ne j']
        intro hmem
        have hqM := hs₁.quotaM_le (sj j)
        rw [PolyGSState.usedQuotaM_def, extendedMarket_quotaM] at hqM
        have hle1 : (st₁.manEngaged (sj j)).card ≤ 1 := by omega
        have hm1 : (⟨c₀, j⟩ : Σ c'' : C, Fin (mkt.quotaW c'')) ∈ st₁.manEngaged (sj j) :=
          (PolyGSState.mem_manEngaged _ _ _).mpr (hsj_eng j)
        have hm2 : (⟨c', j'⟩ : Σ c'' : C, Fin (mkt.quotaW c'')) ∈ st₁.manEngaged (sj j) :=
          (PolyGSState.mem_manEngaged _ _ _).mpr hmem
        exact hc'_ne (Sigma.mk.inj_iff.mp (Finset.card_le_one.mp hle1 _ hm1 _ hm2)).1.symm
      have hj'_not_prop₁ : ⟨c', j'⟩ ∉ st₁.proposed (sj j) := fun hp ↦
        (hj'.resolve_right hsj_not_eng₀) ((hprop_other c' hc'_ne j' (sj j)).mp hp)
      have hle := hs₁.proposed_order (sj j) ⟨c₀, j⟩ ⟨c', j'⟩
        (hs₁.engaged_subset_proposed (sj j) ⟨c₀, j⟩ (hsj_eng j)) hj'_not_prop₁
        (by simpa [Preference.acceptable_def] using (hstab.acceptable_of_mem hstrict hsjc').1)
      simp only [extendedMarket_prefM, Preference.comap_le, Option.map_some] at hle
      have hne : (some c' : Option C) ≠ some c₀ := fun h ↦ hc'_ne (Option.some.inj h)
      exact ⟨some c', (mkt.mem_filledM_some ν (sj j) c').mpr hsjc',
        (hstrict.1 (sj j)).lt_iff_le_and_ne.mpr ⟨hle, hne⟩⟩
  exact hstab.not_isBlockingPair (sj j) c₀ ⟨hsjc₀_not, hprefM, hprefW⟩

/-- In a strict college admission market, `collegeAdmissionAlgorithm mkt` (projected from the
extended unit-capacity marriage market) coincides with `polyGS mkt`. -/
theorem collegeAdmissionAlgorithm_eq_polyGS {mkt : QuotaMarket S C}
    [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    (hmkt : mkt.IsCollegeAdmission) (hstrict : mkt.IsStrict) :
    collegeAdmissionAlgorithm mkt = polyGS mkt := by
  classical
  set μ := collegeAdmissionAlgorithm mkt
  set ν := polyGS mkt
  have hfeas_μ : mkt.IsFeasible μ := collegeAdmissionAlgorithm_isFeasible hmkt
  have hstab_μ : mkt.IsStable μ := collegeAdmissionAlgorithm_isStable hmkt
  have hfeas_ν : mkt.IsFeasible ν := polyGS_isFeasible mkt
  have hstab_ν : mkt.IsStable ν := polyGS_isStable mkt
  have hdom_νμ : mkt.ManDominates ν μ := manDominates_polyGS hstrict hfeas_μ hstab_μ
  have hdom_μν : mkt.ManDominates μ ν := by
    refine manDominates_of_replacement hfeas_μ hfeas_ν hstab_μ hstrict fun s c' hc'_in hc'_not ↦ ?_
    have hsc' : (s, c') ∈ ν := (mem_partnersM ν s c').mp hc'_in
    have hsc'_not : (s, c') ∉ μ := fun h ↦ hc'_not ((mem_partnersM μ s c').mpr h)
    obtain ⟨st, hrtc, hterm, hmatch⟩ := polyGS_spec (extendedMarket mkt)
    have hst := PolyGSInvariant.reflTransGen hrtc
    have hex_j : ∃ j : Fin (mkt.quotaW c'),
        ⟨c', j⟩ ∉ st.proposed s ∨ s ∈ st.engaged ⟨c', j⟩ := by
      by_contra hno
      push Not at hno
      exact not_rejected_achievable_extended hmkt hstrict hrtc hfeas_ν hstab_ν hsc' hno
    obtain ⟨j, hj⟩ := hex_j
    have hj_not_prop : ⟨c', j⟩ ∉ st.proposed s := by
      refine hj.resolve_right fun hs_eng ↦ hsc'_not ?_
      dsimp only [μ]
      rw [collegeAdmissionAlgorithm_def, hmatch, mem_mapFromExtendedMarket]
      exact ⟨j, (PolyGSState.mem_toMatching st s ⟨c', j⟩).mpr hs_eng⟩
    have haccM : ((extendedMarket mkt).prefM s).Acceptable ⟨c', j⟩ := by
      simpa [Preference.acceptable_def] using (hstab_ν.acceptable_of_mem hstrict hsc').1
    have hsm_zero : st.selfMatches s = 0 := by
      by_contra hpos
      exact hj_not_prop (hst.selfMatches_implies_proposed s (Nat.pos_of_ne_zero hpos) ⟨c', j⟩ haccM)
    have hterm_s := (PolyGSState.isTerminal_def (extendedMarket mkt) st).mp hterm s
    rw [PolyGSState.usedQuotaM_def, extendedMarket_quotaM, hsm_zero, add_zero] at hterm_s
    obtain ⟨⟨c, i⟩, hci⟩ := Finset.card_eq_one.mp hterm_s
    have hs_eng_ci : s ∈ st.engaged ⟨c, i⟩ :=
      (PolyGSState.mem_manEngaged st s ⟨c, i⟩).mp (hci ▸ Finset.mem_singleton_self _)
    have hsc_μ : (s, c) ∈ μ := by
      dsimp only [μ]
      rw [collegeAdmissionAlgorithm_def, hmatch, mem_mapFromExtendedMarket]
      exact ⟨i, (PolyGSState.mem_toMatching st s ⟨c, i⟩).mpr hs_eng_ci⟩
    have hsing_μ : partnersM μ s = {c} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(mem_partnersM μ s c).mpr hsc_μ, fun c'' hc'' ↦ Finset.card_le_one.mp
        (hmkt s ▸ hfeas_μ.1 s) c'' hc'' c ((mem_partnersM μ s c).mpr hsc_μ)⟩
    refine ⟨by rw [hsing_μ, Finset.card_singleton, hmkt s], fun c'' hc'' ↦ ?_⟩
    rw [hsing_μ, Finset.mem_singleton] at hc''
    obtain rfl := hc''.symm
    have hle := hst.proposed_order s ⟨c, i⟩ ⟨c', j⟩
      (hst.engaged_subset_proposed s ⟨c, i⟩ hs_eng_ci) hj_not_prop haccM
    simpa [extendedMarket_prefM] using hle
  exact QuotaMarket.ManDominates.antisymm hstrict hfeas_μ hfeas_ν hdom_μν hdom_νμ

/-- Classical Gale–Shapley matching for a one-to-one marriage market (`polyGS mkt`). -/
noncomputable def galeShapley (mkt : QuotaMarket M W)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] : Finset (M × W) :=
  polyGS mkt

/-- Definitional unfolding of `galeShapley`. -/
theorem galeShapley_def (mkt : QuotaMarket M W)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] :
    galeShapley mkt = polyGS mkt := by rfl

/-- Membership in `galeShapley mkt`. -/
@[simp] theorem mem_galeShapley (mkt : QuotaMarket M W)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] (m : M) (w : W) :
    (m, w) ∈ galeShapley mkt ↔ (m, w) ∈ polyGS mkt := by
  rfl

/-- Correspondence representation `MarriageMatching M W` of `galeShapley mkt` in a marriage
market. -/
noncomputable def galeShapleyMarriageMatching (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] : MarriageMatching M W :=
  MarriageMatching.ofFeasible mkt hmkt (galeShapley mkt) (polyGS_isFeasible mkt)

/-- Underlying finset of `galeShapleyMarriageMatching mkt hmkt`. -/
@[simp] theorem toFinset_galeShapleyMarriageMatching (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] :
    (galeShapleyMarriageMatching mkt hmkt).toFinset = galeShapley mkt :=
  MarriageMatching.toFinset_ofFeasible mkt hmkt (galeShapley mkt) (polyGS_isFeasible mkt)

/-- `galeShapley mkt` is feasible in `mkt`. -/
theorem galeShapley_isFeasible (mkt : QuotaMarket M W)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] :
    mkt.IsFeasible (galeShapley mkt) :=
  polyGS_isFeasible mkt

/-- `galeShapley mkt` is stable in `mkt`. -/
theorem galeShapley_isStable (mkt : QuotaMarket M W)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] :
    mkt.IsStable (galeShapley mkt) :=
  polyGS_isStable mkt

/-- `galeShapleyMarriageMatching mkt hmkt` is stable in `mkt`. -/
theorem galeShapleyMarriageMatching_isStable (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] :
    (galeShapleyMarriageMatching mkt hmkt).IsStable mkt := by
  rw [marriageMatching_isStable_iff mkt hmkt]
  have h := MarriageMatching.toFinset_ofFeasible mkt hmkt (galeShapley mkt) (polyGS_isFeasible mkt)
  change mkt.IsStable (MarriageMatching.ofFeasible mkt hmkt (galeShapley mkt)
    (polyGS_isFeasible mkt)).toFinset
  rw [h]
  exact galeShapley_isStable mkt

/-- Proposer-optimality of `galeShapley mkt` under strict preferences. -/
theorem galeShapley_manOptimal {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') :
    mkt.ManDominates (galeShapley mkt) μ' :=
  manDominates_polyGS hstrict hfeas hstab

/-- Receiver-pessimality of `galeShapley mkt` under strict preferences. -/
theorem galeShapley_womanPessimal {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') :
    mkt.WomanDominates μ' (galeShapley mkt) :=
  womanPessimal_polyGS hstrict hfeas hstab

/-- Uniqueness of the proposer-optimal stable matching in a marriage market under strict
preferences. -/
theorem galeShapley_unique {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {μ : Finset (M × W)}
    (hfeas : mkt.IsFeasible μ) (hstab : mkt.IsStable μ)
    (hopt : ∀ μ', mkt.IsFeasible μ' → mkt.IsStable μ' → mkt.ManDominates μ μ') :
    μ = galeShapley mkt :=
  eq_polyGS_of_manDominates hstrict hfeas hstab hopt

private lemma list_eq_singleton_of_coe {τ : Type*} {l : List τ} {x : τ}
    (h : (l : Multiset τ) = {x}) : l = [x] := by
  have hlen : l.length = 1 := by rw [← Multiset.coe_card, h, Multiset.card_singleton]
  obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hy : y ∈ ({x} : Multiset τ) := h ▸ Multiset.mem_coe.mpr (List.mem_singleton.mpr rfl)
  rw [Multiset.mem_singleton] at hy
  subst hy
  rfl

private lemma sortedList_get_zero_of_quota_one {α : Type*}
    (S : Finset α) (hcard : S.card ≤ 1) (opt : Option α)
    (hspec : ∀ a, opt = some a ↔ a ∈ S) (hnone : opt = none ↔ S = ∅)
    {l : List (Option α)}
    (hcoe : (l : Multiset (Option α)) = S.val.map some + Multiset.replicate (1 - S.card) none) :
    ∀ hlen : 0 < l.length, l[0]'hlen = opt := by
  classical
  intro hlen
  rcases hopt : opt with _ | a
  · obtain rfl := hnone.mp hopt
    have hsing : l = [none] := list_eq_singleton_of_coe (by simpa using hcoe)
    subst hsing; rfl
  · have ha : a ∈ S := (hspec a).mp hopt
    have hS : S = {a} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨ha, fun b hb ↦ Finset.card_le_one.mp hcard b hb a ha⟩
    subst hS
    have hsing : l = [some a] := list_eq_singleton_of_coe (by simpa using hcoe)
    subst hsing; rfl

private lemma sortedPartnersM_get_zero_of_marriage {mkt : QuotaMarket M W}
    (hmkt : mkt.IsMarriage) [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (μ : MarriageMatching M W) (m : M) :
    (mkt.sortedPartnersM μ.toFinset m)[0]'(by
      rw [mkt.length_sortedPartnersM_of_isFeasible _
        (MarriageMatching.isFeasible_toFinset mkt hmkt μ) m, hmkt.1 m]
      exact Nat.one_pos) = μ.partnerM m := by
  have hfeas := MarriageMatching.isFeasible_toFinset mkt hmkt μ
  refine sortedList_get_zero_of_quota_one (partnersM μ.toFinset m) (hmkt.1 m ▸ hfeas.1 m)
    (μ.partnerM m) (fun w ↦ by rw [mem_partnersM, MarriageMatching.mem_toFinset_iff_partnerM])
    ?_ (by rw [mkt.coe_sortedPartnersM, mkt.filledM_def, hmkt.1 m]) _
  rw [Finset.eq_empty_iff_forall_notMem]
  simp_rw [mem_partnersM, MarriageMatching.mem_toFinset_iff_partnerM]
  rcases μ.partnerM m with _ | w <;> simp

private lemma sortedPartnersW_get_zero_of_marriage {mkt : QuotaMarket M W}
    (hmkt : mkt.IsMarriage) [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (μ : MarriageMatching M W) (w : W) :
    (mkt.sortedPartnersW μ.toFinset w)[0]'(by
      rw [mkt.length_sortedPartnersW_of_isFeasible _
        (MarriageMatching.isFeasible_toFinset mkt hmkt μ) w, hmkt.2 w]
      exact Nat.one_pos) = μ.partnerW w := by
  have hfeas := MarriageMatching.isFeasible_toFinset mkt hmkt μ
  refine sortedList_get_zero_of_quota_one (partnersW μ.toFinset w) (hmkt.2 w ▸ hfeas.2 w)
    (μ.partnerW w) (fun m ↦ by rw [mem_partnersW, MarriageMatching.mem_toFinset_iff_partnerW])
    ?_ (by rw [mkt.coe_sortedPartnersW, mkt.filledW_def, hmkt.2 w]) _
  rw [Finset.eq_empty_iff_forall_notMem]
  simp_rw [mem_partnersW, MarriageMatching.mem_toFinset_iff_partnerW]
  rcases μ.partnerW w with _ | m <;> simp

/-- Pointwise proposer-optimality of `galeShapleyMarriageMatching` on `MarriageMatching M W` under
strict preferences. -/
theorem galeShapleyMarriageMatching_manOptimal {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {μ' : MarriageMatching M W} (hstab : μ'.IsStable mkt) (m : M) :
    (mkt.prefM m).le (μ'.partnerM m) ((galeShapleyMarriageMatching mkt hmkt).partnerM m) := by
  classical
  have hdom := galeShapley_manOptimal hstrict (MarriageMatching.isFeasible_toFinset mkt hmkt μ')
    ((marriageMatching_isStable_iff mkt hmkt μ').mp hstab)
  have hgs_eq : (galeShapleyMarriageMatching mkt hmkt).toFinset = galeShapley mkt :=
    MarriageMatching.toFinset_ofFeasible mkt hmkt (galeShapley mkt) (polyGS_isFeasible mkt)
  have h1 := sortedPartnersM_get_zero_of_marriage hmkt (galeShapleyMarriageMatching mkt hmkt) m
  have h2 := sortedPartnersM_get_zero_of_marriage hmkt μ' m
  simp_rw [hgs_eq] at h1
  exact h1 ▸ h2 ▸ hdom m 0 _ _

/-- Pointwise receiver-pessimality of `galeShapleyMarriageMatching` on `MarriageMatching M W` under
strict preferences. -/
theorem galeShapleyMarriageMatching_womanPessimal {mkt : QuotaMarket M W} (hmkt : mkt.IsMarriage)
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {μ' : MarriageMatching M W} (hstab : μ'.IsStable mkt) (w : W) :
    (mkt.prefW w).le ((galeShapleyMarriageMatching mkt hmkt).partnerW w) (μ'.partnerW w) := by
  classical
  have hdom := galeShapley_womanPessimal hstrict (MarriageMatching.isFeasible_toFinset mkt hmkt μ')
    ((marriageMatching_isStable_iff mkt hmkt μ').mp hstab)
  have hgs_eq : (galeShapleyMarriageMatching mkt hmkt).toFinset = galeShapley mkt :=
    MarriageMatching.toFinset_ofFeasible mkt hmkt (galeShapley mkt) (polyGS_isFeasible mkt)
  have h1 := sortedPartnersW_get_zero_of_marriage hmkt μ' w
  have h2 := sortedPartnersW_get_zero_of_marriage hmkt (galeShapleyMarriageMatching mkt hmkt) w
  simp_rw [hgs_eq] at h2
  exact h1 ▸ h2 ▸ hdom w 0 _ _

/-- Under strict preferences, every stable matching matches the exact same set of proposers as
`polyGS mkt`. -/
theorem nonempty_partnersM_iff_of_isStable_of_isStrict {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') (m : M) :
    (partnersM μ' m).Nonempty ↔ (partnersM (polyGS mkt) m).Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos,
    card_partnersM_eq_of_isStable_of_isStrict hstrict hfeas hstab m]

/-- Under strict preferences, every stable matching matches the exact same set of receivers as
`polyGS mkt`. -/
theorem nonempty_partnersW_iff_of_isStable_of_isStrict {mkt : QuotaMarket M W}
    [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict)
    {μ' : Finset (M × W)} (hfeas : mkt.IsFeasible μ') (hstab : mkt.IsStable μ') (w : W) :
    (partnersW μ' w).Nonempty ↔ (partnersW (polyGS mkt) w).Nonempty := by
  rw [← Finset.card_pos, ← Finset.card_pos,
    card_partnersW_eq_of_isStable_of_isStrict hstrict hfeas hstab w]

/-- In a strict marriage market, a proposer is matched in a stable correspondence `μ'` if and
only if they are matched in `galeShapleyMarriageMatching mkt hmkt`. -/
theorem galeShapleyMarriageMatching_partnerM_ne_none_iff {mkt : QuotaMarket M W}
    (hmkt : mkt.IsMarriage) [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {μ' : MarriageMatching M W} (hstab : μ'.IsStable mkt) (m : M) :
    μ'.partnerM m ≠ none ↔ (galeShapleyMarriageMatching mkt hmkt).partnerM m ≠ none := by
  have hiff := nonempty_partnersM_iff_of_isStable_of_isStrict hstrict
    (MarriageMatching.isFeasible_toFinset mkt hmkt μ')
    ((marriageMatching_isStable_iff mkt hmkt μ').mp hstab) m
  have hgs_eq : (galeShapleyMarriageMatching mkt hmkt).toFinset = polyGS mkt :=
    MarriageMatching.toFinset_ofFeasible mkt hmkt (polyGS mkt) (polyGS_isFeasible mkt)
  simp_rw [Finset.Nonempty, mem_partnersM, ← hgs_eq,
    MarriageMatching.mem_toFinset_iff_partnerM] at hiff
  rw [Option.ne_none_iff_exists', Option.ne_none_iff_exists']
  exact hiff

/-- In a strict marriage market, a receiver is matched in a stable correspondence `μ'` if and
only if they are matched in `galeShapleyMarriageMatching mkt hmkt`. -/
theorem galeShapleyMarriageMatching_partnerW_ne_none_iff {mkt : QuotaMarket M W}
    (hmkt : mkt.IsMarriage) [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (hstrict : mkt.IsStrict) {μ' : MarriageMatching M W} (hstab : μ'.IsStable mkt) (w : W) :
    μ'.partnerW w ≠ none ↔ (galeShapleyMarriageMatching mkt hmkt).partnerW w ≠ none := by
  have hiff := nonempty_partnersW_iff_of_isStable_of_isStrict hstrict
    (MarriageMatching.isFeasible_toFinset mkt hmkt μ')
    ((marriageMatching_isStable_iff mkt hmkt μ').mp hstab) w
  have hgs_eq : (galeShapleyMarriageMatching mkt hmkt).toFinset = polyGS mkt :=
    MarriageMatching.toFinset_ofFeasible mkt hmkt (polyGS mkt) (polyGS_isFeasible mkt)
  simp_rw [Finset.Nonempty, mem_partnersW, ← hgs_eq,
    MarriageMatching.mem_toFinset_iff_partnerW] at hiff
  rw [Option.ne_none_iff_exists', Option.ne_none_iff_exists']
  exact hiff

end DualAndSpecializations

section Witness

/-- Concrete verification on `witnessMarket`: `polyGS`, `collegeAdmissionAlgorithm`, and
`galeShapley` all coincide with `witnessMatching`. -/
theorem witnessMarket_optimality_properties :
    polyGS witnessMarket = witnessMatching ∧
      collegeAdmissionAlgorithm witnessMarket = witnessMatching ∧
      galeShapley witnessMarket = witnessMatching := by
  have hpoly : polyGS witnessMarket = witnessMatching :=
    (polyGSExec_eq_polyGS witnessMarket witnessMarket_properties.2.1).symm.trans
      witnessMarket_polyGSExec
  have hcol : collegeAdmissionAlgorithm witnessMarket = witnessMatching :=
    (collegeAdmissionAlgorithm_eq_polyGS witnessMarket_properties.1.isCollegeAdmission
      witnessMarket_properties.2.1).trans hpoly
  exact ⟨hpoly, hcol, hpoly⟩

end Witness

end PaperLib.MatchingMarket
