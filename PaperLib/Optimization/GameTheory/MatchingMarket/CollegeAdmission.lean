module

public import PaperLib.Optimization.GameTheory.MatchingMarket.Defs
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange

/-!
# College Admission Reduction and Marriage Correspondence

Marriage-market correspondence representation (`MarriageMatching`), unguarded college-admission
instability (`QuotaMarket.IsCollegeUnstable`), unit-capacity college replication (`extendedMarket`,
`mapFromExtendedMarket`, `mapToExtendedMarket`) reducing many-to-one college admission markets to
one-to-one marriage markets, and two-sided unit-capacity agent replication (`extendedBothMarket`,
`mapFromExtendedBothMarket`, `mapToExtendedBothMarket`) relating general two-sided quota markets to
multiset matchings.

## Main declarations

- `PaperLib.MatchingMarket.MarriageMatching`: correspondence `M ⊕ W → M ⊕ W` pairing opposite-side
  agents symmetrically or fixing unmatched agents, with `partnerM`, `partnerW`, `toFinset`,
  `ofFeasible`, `marriageMatchingEquivFeasible`, `MarriageMatching.IsStable`, and
  `marriageMatching_isStable_iff`.
- `PaperLib.MatchingMarket.QuotaMarket.IsCollegeUnstable`,
  `PaperLib.MatchingMarket.QuotaMarket.isStable_iff_not_isCollegeUnstable`: equivalence between
  `IsStable` and absence of unguarded college-admission blocking pairs or individual-rationality
  violations.
- `PaperLib.MatchingMarket.extendedMarket`, `PaperLib.MatchingMarket.isMarriage_extendedMarket`,
  `PaperLib.MatchingMarket.mapFromExtendedMarket`, `PaperLib.MatchingMarket.mapToExtendedMarket`,
  `PaperLib.MatchingMarket.isFeasible_mapFromExtendedMarket`,
  `PaperLib.MatchingMarket.isStable_mapFromExtendedMarket_iff`,
  `PaperLib.MatchingMarket.exists_lift_extendedMarket`: unit-capacity replication of colleges into
  indifferent copies and bidirectional preservation of feasibility and stability.
- `PaperLib.MatchingMarket.extendedBothMarket`,
  `PaperLib.MatchingMarket.isMarriage_extendedBothMarket`,
  `PaperLib.MatchingMarket.mapFromExtendedBothMarket`,
  `PaperLib.MatchingMarket.mapToExtendedBothMarket`,
  `PaperLib.MatchingMarket.isFeasibleMultiset_mapFromExtendedBothMarket`,
  `PaperLib.MatchingMarket.isStableMultiset_mapFromExtendedBothMarket_iff`,
  `PaperLib.MatchingMarket.exists_lift_extendedBothMarket`: two-sided unit-capacity replication
  and bidirectional multiset feasibility and stability equivalence.
-/

public section

namespace PaperLib.MatchingMarket

section MarriageCorrespondence

/-- A one-to-one marriage correspondence on `M ⊕ W` mapping each agent either to an opposite-side
partner symmetrically or to itself when unmatched. -/
@[ext] structure MarriageMatching (M W : Type*) where
  /-- Underlying self-map on `M ⊕ W`. -/
  toFun : M ⊕ W → M ⊕ W
  /-- Each `m : M` is mapped either to some `w : W` or to `Sum.inl m`. -/
  map_inl : ∀ m, (∃ w, toFun (Sum.inl m) = Sum.inr w) ∨ toFun (Sum.inl m) = Sum.inl m
  /-- Each `w : W` is mapped either to some `m : M` or to `Sum.inr w`. -/
  map_inr : ∀ w, (∃ m, toFun (Sum.inr w) = Sum.inl m) ∨ toFun (Sum.inr w) = Sum.inr w
  /-- Symmetry between cross-side images. -/
  symm : ∀ m w, toFun (Sum.inl m) = Sum.inr w ↔ toFun (Sum.inr w) = Sum.inl m

/-- Coercion from `MarriageMatching` to functions on `M ⊕ W`. -/
instance instDFunLikeMarriageMatching {M W : Type*} :
    DFunLike (MarriageMatching M W) (M ⊕ W) (fun _ ↦ M ⊕ W) where
  coe := MarriageMatching.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace MarriageMatching

section Basic
variable {M W : Type*}

@[simp] theorem toFun_eq_coe (μ : MarriageMatching M W) : μ.toFun = μ := rfl

/-- Symmetry of cross-side images via function coercion. -/
theorem symm_coe (μ : MarriageMatching M W) (m : M) (w : W) :
    μ (Sum.inl m) = Sum.inr w ↔ μ (Sum.inr w) = Sum.inl m := μ.symm m w

/-- Extensionality for `MarriageMatching` via pointwise equality on `M ⊕ W`. -/
theorem ext_apply {μ ν : MarriageMatching M W} (h : ∀ x, μ x = ν x) : μ = ν :=
  DFunLike.ext μ ν h

/-- The partner in `W` assigned to `m : M` under `μ`, or `none` if `m` is self-matched. -/
def partnerM (μ : MarriageMatching M W) (m : M) : Option W :=
  match μ (Sum.inl m) with
  | Sum.inr w => some w
  | Sum.inl _ => none

/-- The partner in `M` assigned to `w : W` under `μ`, or `none` if `w` is self-matched. -/
def partnerW (μ : MarriageMatching M W) (w : W) : Option M :=
  match μ (Sum.inr w) with
  | Sum.inl m => some m
  | Sum.inr _ => none

@[simp, grind =] theorem partnerM_eq_some (μ : MarriageMatching M W) (m : M) (w : W) :
    μ.partnerM m = some w ↔ μ (Sum.inl m) = Sum.inr w := by
  rcases h : μ (Sum.inl m) with m' | w'
  · simp [partnerM, h]
  · simp [partnerM, h, eq_comm]

@[simp, grind =] theorem partnerW_eq_some (μ : MarriageMatching M W) (w : W) (m : M) :
    μ.partnerW w = some m ↔ μ (Sum.inr w) = Sum.inl m := by
  rcases h : μ (Sum.inr w) with m' | w'
  · simp [partnerW, h, eq_comm]
  · simp [partnerW, h]

@[simp, grind =] theorem partnerM_eq_none (μ : MarriageMatching M W) (m : M) :
    μ.partnerM m = none ↔ μ (Sum.inl m) = Sum.inl m := by
  have h := μ.map_inl m
  rw [toFun_eq_coe] at h
  rcases h with ⟨w, hw⟩ | hm
  · simp [partnerM, hw]
  · simp [partnerM, hm]

@[simp, grind =] theorem partnerW_eq_none (μ : MarriageMatching M W) (w : W) :
    μ.partnerW w = none ↔ μ (Sum.inr w) = Sum.inr w := by
  have h := μ.map_inr w
  rw [toFun_eq_coe] at h
  rcases h with ⟨m, hm⟩ | hw
  · simp [partnerW, hm]
  · simp [partnerW, hw]

/-- Symmetry of partner assignments between `partnerM` and `partnerW`. -/
theorem partnerM_eq_some_iff_partnerW_eq_some (μ : MarriageMatching M W) (m : M) (w : W) :
    μ.partnerM m = some w ↔ μ.partnerW w = some m := by
  rw [partnerM_eq_some, partnerW_eq_some, μ.symm_coe]

end Basic

section OptionHelpers

/-- Head of a list if its length is at most `1`, and `none` otherwise. -/
def listHeadIfLeOne {α : Type*} (l : List α) : Option α :=
  if l.length ≤ 1 then l.head? else none

/-- Permutation invariance of `listHeadIfLeOne`. -/
theorem listHeadIfLeOne_perm {α : Type*} {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    listHeadIfLeOne l₁ = listHeadIfLeOne l₂ := by
  by_cases h1 : l₁.length ≤ 1
  · rcases l₁ with _ | ⟨a, _ | ⟨b, t⟩⟩
    · simp [List.perm_nil.mp h.symm]
    · simp [List.perm_singleton.mp h.symm]
    · simp at h1
  · have h2 : ¬ l₂.length ≤ 1 := h.length_eq ▸ h1
    simp [listHeadIfLeOne, h1, h2]

/-- Extract the unique element of a `Finset` of cardinality at most `1`, or `none` if empty. -/
def optionOfCardLeOne {α : Type*} (s : Finset α) : Option α :=
  Quot.liftOn s.val listHeadIfLeOne (fun _ _ h ↦ listHeadIfLeOne_perm h)

private lemma optionOfCardLeOne_eq_some {α : Type*} {s : Finset α} (hs : s.card ≤ 1) (a : α) :
    optionOfCardLeOne s = some a ↔ a ∈ s := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := Quot.exists_rep s.val
    have hlen : l.length ≤ 1 := by simpa [Finset.card_def, ← hl] using hs
    have hhead : listHeadIfLeOne l = some a := by simpa [optionOfCardLeOne, ← hl] using h
    rcases l with _ | ⟨b, _ | ⟨c, t⟩⟩
    · simp [listHeadIfLeOne] at hhead
    · simp only [listHeadIfLeOne, List.length_singleton, Nat.reduceLeDiff, ↓reduceIte,
        List.head?_cons, Option.some.injEq] at hhead
      subst hhead; exact Finset.mem_def.mpr (hl ▸ List.mem_cons_self)
    · simp at hlen
  · intro ha
    have hsing : s = {a} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨ha, fun b hb ↦ Finset.card_le_one.mp hs b hb a ha⟩
    subst hsing; rfl

private lemma optionOfCardLeOne_eq_none {α : Type*} {s : Finset α} (hs : s.card ≤ 1) :
    optionOfCardLeOne s = none ↔ s = ∅ := by
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have hsome := (optionOfCardLeOne_eq_some hs a).mpr ha
    rw [h] at hsome; cases hsome
  · rintro rfl; rfl

end OptionHelpers

section OfFeasible
variable {M W : Type*} [DecidableEq M] [DecidableEq W]

private lemma ofFeasible_inl_aux (μ : Finset (M × W)) (m : M) (w : W)
    (hm : (partnersM μ m).card ≤ 1) :
    (match optionOfCardLeOne (partnersM μ m) with
      | some w' => Sum.inr w' | none => Sum.inl m) = Sum.inr w ↔ (m, w) ∈ μ := by
  cases hopt : optionOfCardLeOne (partnersM μ m) with
  | none =>
    simp only [reduceCtorEq, false_iff]; intro hmem
    have hsome := (optionOfCardLeOne_eq_some hm w).mpr ((mem_partnersM μ m w).mpr hmem)
    rw [hopt] at hsome; cases hsome
  | some w' =>
    simp only [Sum.inr.injEq]
    rw [← mem_partnersM μ m w, ← optionOfCardLeOne_eq_some hm w, hopt, Option.some.injEq, eq_comm]

private lemma ofFeasible_inr_aux (μ : Finset (M × W)) (w : W) (m : M)
    (hw : (partnersW μ w).card ≤ 1) :
    (match optionOfCardLeOne (partnersW μ w) with
      | some m' => Sum.inl m' | none => Sum.inr w) = Sum.inl m ↔ (m, w) ∈ μ := by
  cases hopt : optionOfCardLeOne (partnersW μ w) with
  | none =>
    simp only [reduceCtorEq, false_iff]; intro hmem
    have hsome := (optionOfCardLeOne_eq_some hw m).mpr ((mem_partnersW μ w m).mpr hmem)
    rw [hopt] at hsome; cases hsome
  | some m' =>
    simp only [Sum.inl.injEq]
    rw [← mem_partnersW μ w m, ← optionOfCardLeOne_eq_some hw m, hopt, Option.some.injEq, eq_comm]

/-- Construct a `MarriageMatching M W` from a feasible finset matching in a marriage market. -/
def ofFeasible (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage) (μ : Finset (M × W))
    (hμ : mkt.IsFeasible μ) : MarriageMatching M W where
  toFun
    | Sum.inl m => match optionOfCardLeOne (partnersM μ m) with
      | some w => Sum.inr w | none => Sum.inl m
    | Sum.inr w => match optionOfCardLeOne (partnersW μ w) with
      | some m => Sum.inl m | none => Sum.inr w
  map_inl m := by
    cases h : optionOfCardLeOne (partnersM μ m) with
    | some w => exact Or.inl ⟨w, by simp [h]⟩
    | none => exact Or.inr (by simp [h])
  map_inr w := by
    cases h : optionOfCardLeOne (partnersW μ w) with
    | some m => exact Or.inl ⟨m, by simp [h]⟩
    | none => exact Or.inr (by simp [h])
  symm m w := by
    have hm : (partnersM μ m).card ≤ 1 :=
      ((QuotaMarket.isFeasible_def mkt μ).mp hμ).1 m |>.trans_eq
        (((QuotaMarket.isMarriage_def mkt).mp hmkt).1 m)
    have hw : (partnersW μ w).card ≤ 1 :=
      ((QuotaMarket.isFeasible_def mkt μ).mp hμ).2 w |>.trans_eq
        (((QuotaMarket.isMarriage_def mkt).mp hmkt).2 w)
    exact (ofFeasible_inl_aux μ m w hm).trans (ofFeasible_inr_aux μ w m hw).symm

private lemma ofFeasible_inl_self_aux (μ : Finset (M × W)) (m : M)
    (hm : (partnersM μ m).card ≤ 1) :
    (match optionOfCardLeOne (partnersM μ m) with
      | some w' => Sum.inr w' | none => Sum.inl m) = Sum.inl m ↔ partnersM μ m = ∅ := by
  cases hopt : optionOfCardLeOne (partnersM μ m) with
  | none => simp [(optionOfCardLeOne_eq_none hm).mp hopt]
  | some w' =>
    simp only [reduceCtorEq, false_iff]; intro hemp
    have hnone := (optionOfCardLeOne_eq_none hm).mpr hemp
    rw [hopt] at hnone; cases hnone

private lemma ofFeasible_inr_self_aux (μ : Finset (M × W)) (w : W)
    (hw : (partnersW μ w).card ≤ 1) :
    (match optionOfCardLeOne (partnersW μ w) with
      | some m' => Sum.inl m' | none => Sum.inr w) = Sum.inr w ↔ partnersW μ w = ∅ := by
  cases hopt : optionOfCardLeOne (partnersW μ w) with
  | none => simp [(optionOfCardLeOne_eq_none hw).mp hopt]
  | some m' =>
    simp only [reduceCtorEq, false_iff]; intro hemp
    have hnone := (optionOfCardLeOne_eq_none hw).mpr hemp
    rw [hopt] at hnone; cases hnone

@[simp] theorem ofFeasible_inl_eq_inr (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    (μ : Finset (M × W)) (hμ : mkt.IsFeasible μ) (m : M) (w : W) :
    ofFeasible mkt hmkt μ hμ (Sum.inl m) = Sum.inr w ↔ (m, w) ∈ μ :=
  ofFeasible_inl_aux μ m w (((QuotaMarket.isFeasible_def mkt μ).mp hμ).1 m |>.trans_eq
    (((QuotaMarket.isMarriage_def mkt).mp hmkt).1 m))

@[simp] theorem ofFeasible_inr_eq_inl (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    (μ : Finset (M × W)) (hμ : mkt.IsFeasible μ) (w : W) (m : M) :
    ofFeasible mkt hmkt μ hμ (Sum.inr w) = Sum.inl m ↔ (m, w) ∈ μ := by
  rw [← (ofFeasible mkt hmkt μ hμ).symm_coe, ofFeasible_inl_eq_inr]

@[simp] theorem ofFeasible_inl_eq_self (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    (μ : Finset (M × W)) (hμ : mkt.IsFeasible μ) (m : M) :
    ofFeasible mkt hmkt μ hμ (Sum.inl m) = Sum.inl m ↔ partnersM μ m = ∅ :=
  ofFeasible_inl_self_aux μ m (((QuotaMarket.isFeasible_def mkt μ).mp hμ).1 m |>.trans_eq
    (((QuotaMarket.isMarriage_def mkt).mp hmkt).1 m))

@[simp] theorem ofFeasible_inr_eq_self (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    (μ : Finset (M × W)) (hμ : mkt.IsFeasible μ) (w : W) :
    ofFeasible mkt hmkt μ hμ (Sum.inr w) = Sum.inr w ↔ partnersW μ w = ∅ :=
  ofFeasible_inr_self_aux μ w (((QuotaMarket.isFeasible_def mkt μ).mp hμ).2 w |>.trans_eq
    (((QuotaMarket.isMarriage_def mkt).mp hmkt).2 w))

/-- Partner in `W` assigned to `m` under `ofFeasible mkt hmkt μ hμ`. -/
theorem partnerM_ofFeasible (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    (μ : Finset (M × W)) (hμ : mkt.IsFeasible μ) (m : M) (w : W) :
    (ofFeasible mkt hmkt μ hμ).partnerM m = some w ↔ (m, w) ∈ μ := by simp

/-- Partner in `M` assigned to `w` under `ofFeasible mkt hmkt μ hμ`. -/
theorem partnerW_ofFeasible (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    (μ : Finset (M × W)) (hμ : mkt.IsFeasible μ) (w : W) (m : M) :
    (ofFeasible mkt hmkt μ hμ).partnerW w = some m ↔ (m, w) ∈ μ := by simp

end OfFeasible

section ToFinset
variable {M W : Type*} [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]

/-- Convert a `MarriageMatching M W` into the finite set of cross-side matched pairs. -/
def toFinset (μ : MarriageMatching M W) : Finset (M × W) :=
  (Finset.univ : Finset (M × W)).filter fun p ↦ μ (Sum.inl p.1) = Sum.inr p.2

@[simp, grind =] theorem mem_toFinset (μ : MarriageMatching M W) (m : M) (w : W) :
    (m, w) ∈ μ.toFinset ↔ μ (Sum.inl m) = Sum.inr w := by simp [toFinset]

/-- Membership in `μ.toFinset` in terms of `μ.partnerM`. -/
theorem mem_toFinset_iff_partnerM (μ : MarriageMatching M W) (m : M) (w : W) :
    (m, w) ∈ μ.toFinset ↔ μ.partnerM m = some w := by simp

/-- Membership in `μ.toFinset` in terms of `μ.partnerW`. -/
theorem mem_toFinset_iff_partnerW (μ : MarriageMatching M W) (m : M) (w : W) :
    (m, w) ∈ μ.toFinset ↔ μ.partnerW w = some m := by simp [μ.symm_coe]

private lemma partnersM_toFinset_eq_singleton (μ : MarriageMatching M W) {m : M} {w : W}
    (h : μ.partnerM m = some w) : partnersM μ.toFinset m = {w} := by
  ext w'; simp only [mem_partnersM, mem_toFinset, Finset.mem_singleton]
  rw [← partnerM_eq_some, h, Option.some.injEq, eq_comm]

private lemma partnersM_toFinset_eq_empty (μ : MarriageMatching M W) {m : M}
    (h : μ.partnerM m = none) : partnersM μ.toFinset m = ∅ := by
  ext w'; simp only [mem_partnersM, mem_toFinset, Finset.notMem_empty, iff_false]
  rw [← partnerM_eq_some, h]; simp

private lemma partnersW_toFinset_eq_singleton (μ : MarriageMatching M W) {w : W} {m : M}
    (h : μ.partnerW w = some m) : partnersW μ.toFinset w = {m} := by
  ext m'; simp only [mem_partnersW, mem_toFinset, Finset.mem_singleton]
  rw [μ.symm_coe, ← partnerW_eq_some, h, Option.some.injEq, eq_comm]

private lemma partnersW_toFinset_eq_empty (μ : MarriageMatching M W) {w : W}
    (h : μ.partnerW w = none) : partnersW μ.toFinset w = ∅ := by
  ext m'; simp only [mem_partnersW, mem_toFinset, Finset.notMem_empty, iff_false]
  rw [μ.symm_coe, ← partnerW_eq_some, h]; simp

/-- The finset matching `μ.toFinset` is feasible in any marriage market. -/
@[simp] theorem isFeasible_toFinset (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    (μ : MarriageMatching M W) : mkt.IsFeasible μ.toFinset := by
  rw [QuotaMarket.isFeasible_def]
  obtain ⟨hm, hw⟩ := (QuotaMarket.isMarriage_def mkt).mp hmkt
  refine ⟨fun m ↦ ?_, fun w ↦ ?_⟩
  · rw [hm m]; rcases h : μ.partnerM m with _ | w
    · simp [partnersM_toFinset_eq_empty μ h]
    · simp [partnersM_toFinset_eq_singleton μ h]
  · rw [hw w]; rcases h : μ.partnerW w with _ | m
    · simp [partnersW_toFinset_eq_empty μ h]
    · simp [partnersW_toFinset_eq_singleton μ h]

private lemma filledM_toFinset (mkt : QuotaMarket M W) (μ : MarriageMatching M W)
    {m : M} (hq : mkt.quotaM m = 1) : mkt.filledM μ.toFinset m = {μ.partnerM m} := by
  rcases h : μ.partnerM m with _ | w
  · simp [QuotaMarket.filledM_def, partnersM_toFinset_eq_empty μ h, hq]
  · simp [QuotaMarket.filledM_def, partnersM_toFinset_eq_singleton μ h, hq]

private lemma filledW_toFinset (mkt : QuotaMarket M W) (μ : MarriageMatching M W)
    {w : W} (hq : mkt.quotaW w = 1) : mkt.filledW μ.toFinset w = {μ.partnerW w} := by
  rcases h : μ.partnerW w with _ | m
  · simp [QuotaMarket.filledW_def, partnersW_toFinset_eq_empty μ h, hq]
  · simp [QuotaMarket.filledW_def, partnersW_toFinset_eq_singleton μ h, hq]

@[simp] theorem toFinset_ofFeasible (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    (μ : Finset (M × W)) (hμ : mkt.IsFeasible μ) :
    (ofFeasible mkt hmkt μ hμ).toFinset = μ := by ext ⟨m, w⟩; simp

@[simp] theorem ofFeasible_toFinset (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    (μ : MarriageMatching M W) (h : mkt.IsFeasible μ.toFinset) :
    ofFeasible mkt hmkt μ.toFinset h = μ := by
  ext x
  rcases x with m | w
  · rcases μ.map_inl m with ⟨w, hw⟩ | hm
    · exact ((ofFeasible_inl_eq_inr mkt hmkt μ.toFinset h m w).mpr
        ((mem_toFinset μ m w).mpr hw)).trans hw.symm
    · have hemp : partnersM μ.toFinset m = ∅ :=
        partnersM_toFinset_eq_empty μ ((partnerM_eq_none μ m).mpr hm)
      exact ((ofFeasible_inl_eq_self mkt hmkt μ.toFinset h m).mpr hemp).trans hm.symm
  · rcases μ.map_inr w with ⟨m, hm⟩ | hw
    · exact ((ofFeasible_inr_eq_inl mkt hmkt μ.toFinset h w m).mpr
        ((mem_toFinset_iff_partnerW μ m w).mpr ((partnerW_eq_some μ w m).mpr hm))).trans hm.symm
    · have hemp : partnersW μ.toFinset w = ∅ :=
        partnersW_toFinset_eq_empty μ ((partnerW_eq_none μ w).mpr hw)
      exact ((ofFeasible_inr_eq_self mkt hmkt μ.toFinset h w).mpr hemp).trans hw.symm

end ToFinset

/-- Equivalence between `MarriageMatching M W` and feasible finset matchings in a marriage
market. -/
def marriageMatchingEquivFeasible {M W : Type*} (mkt : QuotaMarket M W)
    (hmkt : mkt.IsMarriage) [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W] :
    MarriageMatching M W ≃ {μ : Finset (M × W) // mkt.IsFeasible μ} where
  toFun μ := ⟨μ.toFinset, MarriageMatching.isFeasible_toFinset mkt hmkt μ⟩
  invFun μ := MarriageMatching.ofFeasible mkt hmkt μ.1 μ.2
  left_inv μ := MarriageMatching.ofFeasible_toFinset mkt hmkt μ _
  right_inv μ := Subtype.ext (MarriageMatching.toFinset_ofFeasible mkt hmkt μ.1 μ.2)

@[simp] theorem marriageMatchingEquivFeasible_apply {M W : Type*} (mkt : QuotaMarket M W)
    (hmkt : mkt.IsMarriage) [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (μ : MarriageMatching M W) :
    (marriageMatchingEquivFeasible mkt hmkt μ : Finset (M × W)) = μ.toFinset := by rfl

@[simp] theorem marriageMatchingEquivFeasible_symm_apply {M W : Type*} (mkt : QuotaMarket M W)
    (hmkt : mkt.IsMarriage) [Fintype M] [Fintype W] [DecidableEq M] [DecidableEq W]
    (μ : {μ : Finset (M × W) // mkt.IsFeasible μ}) :
    (marriageMatchingEquivFeasible mkt hmkt).symm μ =
      MarriageMatching.ofFeasible mkt hmkt μ.1 μ.2 := by rfl

/-- Stability of a `MarriageMatching` in `mkt`: no agent prefers remaining unmatched to their
assigned partner, and no pair `(m, w)` strictly prefers each other to their assigned partners. -/
@[expose] def IsStable {M W : Type*} (mkt : QuotaMarket M W) (μ : MarriageMatching M W) : Prop :=
  (∀ m, ¬ (mkt.prefM m).lt (μ.partnerM m) none) ∧
  (∀ w, ¬ (mkt.prefW w).lt (μ.partnerW w) none) ∧
  ∀ m w, ¬ ((mkt.prefM m).lt (μ.partnerM m) (some w) ∧
    (mkt.prefW w).lt (μ.partnerW w) (some m))

/-- Definitional unfolding of `MarriageMatching.IsStable`. -/
theorem isStable_def {M W : Type*} (mkt : QuotaMarket M W) (μ : MarriageMatching M W) :
    μ.IsStable mkt ↔
      (∀ m, ¬ (mkt.prefM m).lt (μ.partnerM m) none) ∧
      (∀ w, ¬ (mkt.prefW w).lt (μ.partnerW w) none) ∧
      ∀ m w, ¬ ((mkt.prefM m).lt (μ.partnerM m) (some w) ∧
        (mkt.prefW w).lt (μ.partnerW w) (some m)) := Iff.rfl

end MarriageMatching

/-- Stability of a marriage correspondence `μ` in a marriage market `mkt` coincides with
stability of `μ.toFinset`. -/
theorem marriageMatching_isStable_iff {M W : Type*} [Fintype M] [Fintype W]
    [DecidableEq M] [DecidableEq W] (mkt : QuotaMarket M W) (hmkt : mkt.IsMarriage)
    (μ : MarriageMatching M W) : μ.IsStable mkt ↔ mkt.IsStable μ.toFinset := by
  obtain ⟨hm, hw⟩ := (QuotaMarket.isMarriage_def mkt).mp hmkt
  rw [MarriageMatching.isStable_def, QuotaMarket.isStable_def,
    and_iff_right (MarriageMatching.isFeasible_toFinset mkt hmkt μ),
    QuotaMarket.isIndividuallyRational_def, and_assoc]
  simp only [QuotaMarket.isBlockingPair_def, Preference.prefersOverSet_def,
    MarriageMatching.filledM_toFinset mkt μ (hm _),
    MarriageMatching.filledW_toFinset mkt μ (hw _),
    Multiset.mem_singleton, exists_eq_left]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun m w ↦ not_congr ?_))
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hmem ↦ ?_, h1, h2⟩
    rw [(MarriageMatching.mem_toFinset_iff_partnerM μ m w).mp hmem] at h1
    exact (mkt.prefM m).lt_irrefl (some w) h1
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩

end MarriageCorrespondence

section CollegeStability

namespace QuotaMarket
variable {S C : Type*} [DecidableEq S] [DecidableEq C]

/-- Unguarded instability witness for a college admission market over `(S × C) ⊕ S ⊕ C`,
omitting `(s, c) ∉ μ` in the cross-pair clause. -/
def IsCollegeUnstable (mkt : QuotaMarket S C) (μ : Finset (S × C)) : Prop :=
  ∃ x : (S × C) ⊕ S ⊕ C, match x with
    | Sum.inl (s, c) =>
      (mkt.prefM s).PrefersOverSet (some c) (mkt.filledM μ s) ∧
      (mkt.prefW c).PrefersOverSet (some s) (mkt.filledW μ c)
    | Sum.inr (Sum.inl s) => (mkt.prefM s).PrefersOverSet none (mkt.filledM μ s)
    | Sum.inr (Sum.inr c) => (mkt.prefW c).PrefersOverSet none (mkt.filledW μ c)

/-- Definitional unfolding of `IsCollegeUnstable`. -/
theorem isCollegeUnstable_def (mkt : QuotaMarket S C) (μ : Finset (S × C)) :
    mkt.IsCollegeUnstable μ ↔ ∃ x : (S × C) ⊕ S ⊕ C, match x with
      | Sum.inl (s, c) =>
        (mkt.prefM s).PrefersOverSet (some c) (mkt.filledM μ s) ∧
        (mkt.prefW c).PrefersOverSet (some s) (mkt.filledW μ c)
      | Sum.inr (Sum.inl s) => (mkt.prefM s).PrefersOverSet none (mkt.filledM μ s)
      | Sum.inr (Sum.inr c) => (mkt.prefW c).PrefersOverSet none (mkt.filledW μ c) := Iff.rfl

/-- Disjunctive characterization of `IsCollegeUnstable`. -/
theorem isCollegeUnstable_iff (mkt : QuotaMarket S C) (μ : Finset (S × C)) :
    mkt.IsCollegeUnstable μ ↔
      (∃ s c, (mkt.prefM s).PrefersOverSet (some c) (mkt.filledM μ s) ∧
        (mkt.prefW c).PrefersOverSet (some s) (mkt.filledW μ c)) ∨
      (∃ s, (mkt.prefM s).PrefersOverSet none (mkt.filledM μ s)) ∨
      (∃ c, (mkt.prefW c).PrefersOverSet none (mkt.filledW μ c)) := by
  rw [isCollegeUnstable_def]
  constructor
  · rintro ⟨⟨s, c⟩ | s | c, h⟩
    · exact Or.inl ⟨s, c, h⟩
    · exact Or.inr (Or.inl ⟨s, h⟩)
    · exact Or.inr (Or.inr ⟨c, h⟩)
  · rintro (⟨s, c, h⟩ | ⟨s, h⟩ | ⟨c, h⟩)
    · exact ⟨Sum.inl (s, c), h⟩
    · exact ⟨Sum.inr (Sum.inl s), h⟩
    · exact ⟨Sum.inr (Sum.inr c), h⟩

private lemma not_mem_of_prefersOverSet_filledM {mkt : QuotaMarket S C}
    (hmkt : mkt.IsCollegeAdmission) {μ : Finset (S × C)} (hμ : mkt.IsFeasible μ)
    {s : S} {c : C} (hpref : (mkt.prefM s).PrefersOverSet (some c) (mkt.filledM μ s)) :
    (s, c) ∉ μ := by
  intro hmem
  have hq : mkt.quotaM s = 1 := (isCollegeAdmission_def mkt).mp hmkt s
  have hle : (partnersM μ s).card ≤ 1 := hq ▸ ((isFeasible_def mkt μ).mp hμ).1 s
  have hsing : partnersM μ s = {c} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨(mem_partnersM μ s c).mpr hmem, fun c' hc' ↦
        Finset.card_le_one.mp hle c' hc' c ((mem_partnersM μ s c).mpr hmem)⟩
  rw [Preference.prefersOverSet_def] at hpref
  obtain ⟨τ, hτ, hlt⟩ := hpref
  have hfill : mkt.filledM μ s = {some c} := by simp [filledM_def, hsing, hq]
  rw [hfill, Multiset.mem_singleton] at hτ
  subst hτ; exact (mkt.prefM s).lt_irrefl (some c) hlt

/-- For a feasible matching in a college admission market, `IsStable` is equivalent to
`¬ IsCollegeUnstable`. -/
theorem isStable_iff_not_isCollegeUnstable {mkt : QuotaMarket S C}
    (hmkt : mkt.IsCollegeAdmission) {μ : Finset (S × C)} (hμ : mkt.IsFeasible μ) :
    mkt.IsStable μ ↔ ¬ mkt.IsCollegeUnstable μ := by
  rw [isStable_iff_not_isUnstableUnified]
  refine not_congr ?_
  rw [isUnstableUnified_def, isCollegeUnstable_def]
  obtain ⟨hfeasM, hfeasW⟩ := (isFeasible_def mkt μ).mp hμ
  constructor
  · rintro ⟨x, h⟩
    rcases x with ⟨s, c⟩ | s | c
    · change mkt.IsBlockingPair μ s c at h; rw [isBlockingPair_def] at h
      exact ⟨Sum.inl (s, c), h.2⟩
    · rcases h with hlt | hpref
      · exact absurd (hfeasM s) (Nat.not_le_of_lt hlt)
      · exact ⟨Sum.inr (Sum.inl s), hpref⟩
    · rcases h with hlt | hpref
      · exact absurd (hfeasW c) (Nat.not_le_of_lt hlt)
      · exact ⟨Sum.inr (Sum.inr c), hpref⟩
  · rintro ⟨x, h⟩
    rcases x with ⟨s, c⟩ | s | c
    · exact ⟨Sum.inl (s, c), (isBlockingPair_def mkt μ s c).mpr
        ⟨not_mem_of_prefersOverSet_filledM hmkt hμ h.1, h⟩⟩
    · exact ⟨Sum.inr (Sum.inl s), Or.inr h⟩
    · exact ⟨Sum.inr (Sum.inr c), Or.inr h⟩

end QuotaMarket

end CollegeStability

section ExtendedMarket

/-- The extended one-to-one marriage market associated with `mkt : QuotaMarket S C`, replacing
each `c : C` by `mkt.quotaW c` indifferent unit-capacity copies `(c, i)`. -/
def extendedMarket {S C : Type*} (mkt : QuotaMarket S C) :
    QuotaMarket S (Σ c : C, Fin (mkt.quotaW c)) where
  prefM s := (mkt.prefM s).comap (Option.map Sigma.fst)
  prefW ci := mkt.prefW ci.1
  quotaM _ := 1
  quotaW _ := 1

@[simp, grind =] theorem extendedMarket_prefM {S C : Type*} (mkt : QuotaMarket S C) (s : S) :
    (extendedMarket mkt).prefM s = (mkt.prefM s).comap (Option.map Sigma.fst) := by rfl

@[simp, grind =] theorem extendedMarket_prefW {S C : Type*} (mkt : QuotaMarket S C)
    (ci : Σ c : C, Fin (mkt.quotaW c)) :
    (extendedMarket mkt).prefW ci = mkt.prefW ci.1 := by rfl

@[simp, grind =] theorem extendedMarket_quotaM {S C : Type*} (mkt : QuotaMarket S C) (s : S) :
    (extendedMarket mkt).quotaM s = 1 := by rfl

@[simp, grind =] theorem extendedMarket_quotaW {S C : Type*} (mkt : QuotaMarket S C)
    (ci : Σ c : C, Fin (mkt.quotaW c)) :
    (extendedMarket mkt).quotaW ci = 1 := by rfl

/-- The extended market is always a one-to-one marriage market. -/
@[simp] theorem isMarriage_extendedMarket {S C : Type*} (mkt : QuotaMarket S C) :
    (extendedMarket mkt).IsMarriage :=
  (QuotaMarket.isMarriage_def (extendedMarket mkt)).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every student `s : S` is indifferent between any two replicas of the same college `c : C`
in `extendedMarket mkt`. -/
theorem extendedMarket_indiff_replicas {S C : Type*} (mkt : QuotaMarket S C) (s : S) (c : C)
    (i j : Fin (mkt.quotaW c)) :
    ((extendedMarket mkt).prefM s).indiff (some ⟨c, i⟩) (some ⟨c, j⟩) := by
  simp [Preference.indiff_def]

section ExtendedMaps
variable {S C : Type*} [DecidableEq S] [DecidableEq C]

/-- Project a matching in `extendedMarket mkt` down to `S × C` by forgetting replica indices. -/
def mapFromExtendedMarket {mkt : QuotaMarket S C}
    (μ_ext : Finset (S × (Σ c : C, Fin (mkt.quotaW c)))) : Finset (S × C) :=
  μ_ext.image (fun p ↦ (p.1, p.2.1))

@[simp, grind =] theorem mem_mapFromExtendedMarket {mkt : QuotaMarket S C}
    (μ_ext : Finset (S × (Σ c : C, Fin (mkt.quotaW c)))) (s : S) (c : C) :
    (s, c) ∈ mapFromExtendedMarket μ_ext ↔ ∃ i : Fin (mkt.quotaW c), (s, ⟨c, i⟩) ∈ μ_ext := by
  simp only [mapFromExtendedMarket, Finset.mem_image, Prod.exists, Sigma.exists]
  constructor
  · rintro ⟨s', c', i, hmem, hpair⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair; exact ⟨i, hmem⟩
  · rintro ⟨i, hmem⟩; exact ⟨s, c, i, hmem, rfl⟩

@[simp] theorem mapFromExtendedMarket_empty (mkt : QuotaMarket S C) :
    mapFromExtendedMarket (∅ : Finset (S × (Σ c : C, Fin (mkt.quotaW c)))) = ∅ := by
  ext ⟨s, c⟩; simp

private lemma partnersM_mapFromExtendedMarket {mkt : QuotaMarket S C}
    (μ_ext : Finset (S × (Σ c : C, Fin (mkt.quotaW c)))) (s : S) :
    partnersM (mapFromExtendedMarket μ_ext) s = (partnersM μ_ext s).image Sigma.fst := by
  ext c; simp only [mem_partnersM, mem_mapFromExtendedMarket, Finset.mem_image, Sigma.exists]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨c, i, h, rfl⟩, fun ⟨_, i, h, rfl⟩ ↦ ⟨i, h⟩⟩

private lemma partnersW_mapFromExtendedMarket {mkt : QuotaMarket S C}
    (μ_ext : Finset (S × (Σ c : C, Fin (mkt.quotaW c)))) (c : C) :
    partnersW (mapFromExtendedMarket μ_ext) c =
      (Finset.univ : Finset (Fin (mkt.quotaW c))).biUnion (fun i ↦ partnersW μ_ext ⟨c, i⟩) := by
  ext s; simp

/-- Projecting a feasible matching of `extendedMarket mkt` yields a feasible matching of `mkt`. -/
theorem isFeasible_mapFromExtendedMarket {mkt : QuotaMarket S C} (hmkt : mkt.IsCollegeAdmission)
    {μ_ext : Finset (S × (Σ c : C, Fin (mkt.quotaW c)))}
    (hμ : (extendedMarket mkt).IsFeasible μ_ext) :
    mkt.IsFeasible (mapFromExtendedMarket μ_ext) := by
  rw [QuotaMarket.isFeasible_def] at hμ ⊢
  refine ⟨fun s ↦ ?_, fun c ↦ ?_⟩
  · rw [partnersM_mapFromExtendedMarket, (QuotaMarket.isCollegeAdmission_def mkt).mp hmkt s]
    exact Finset.card_image_le.trans (hμ.1 s)
  · rw [partnersW_mapFromExtendedMarket]
    calc
      ((Finset.univ : Finset (Fin (mkt.quotaW c))).biUnion
          (fun i ↦ partnersW μ_ext ⟨c, i⟩)).card
          ≤ ∑ i : Fin (mkt.quotaW c), (partnersW μ_ext ⟨c, i⟩).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin (mkt.quotaW c), 1 := Finset.sum_le_sum fun i _ ↦ hμ.2 ⟨c, i⟩
      _ = mkt.quotaW c := by simp

private lemma filledM_mapFromExtendedMarket_map {mkt : QuotaMarket S C}
    (hmkt : mkt.IsCollegeAdmission) {μ_ext : Finset (S × (Σ c : C, Fin (mkt.quotaW c)))}
    (hμ : (extendedMarket mkt).IsFeasible μ_ext) (s : S) :
    ((extendedMarket mkt).filledM μ_ext s).map (Option.map Sigma.fst) =
      mkt.filledM (mapFromExtendedMarket μ_ext) s := by
  have hle : (partnersM μ_ext s).card ≤ 1 :=
    ((QuotaMarket.isFeasible_def (extendedMarket mkt) μ_ext).mp hμ).1 s
  have hq : mkt.quotaM s = 1 := (QuotaMarket.isCollegeAdmission_def mkt).mp hmkt s
  rcases (partnersM μ_ext s).eq_empty_or_nonempty with hemp | ⟨⟨c, i⟩, hmem⟩
  · have hemp' : partnersM (mapFromExtendedMarket μ_ext) s = ∅ := by
      rw [partnersM_mapFromExtendedMarket, hemp, Finset.image_empty]
    simp [QuotaMarket.filledM_def, hemp, hemp', hq]
  · have hsing : partnersM μ_ext s = {⟨c, i⟩} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hmem, fun x hx ↦ Finset.card_le_one.mp hle x hx ⟨c, i⟩ hmem⟩
    have hsing' : partnersM (mapFromExtendedMarket μ_ext) s = {c} := by
      rw [partnersM_mapFromExtendedMarket, hsing, Finset.image_singleton]
    simp [QuotaMarket.filledM_def, hsing, hsing', hq]

private lemma prefersOverSet_extendedMarket_M {mkt : QuotaMarket S C}
    (hmkt : mkt.IsCollegeAdmission) {μ_ext : Finset (S × (Σ c : C, Fin (mkt.quotaW c)))}
    (hμ : (extendedMarket mkt).IsFeasible μ_ext) (s : S)
    (x : Option (Σ c : C, Fin (mkt.quotaW c))) :
    ((extendedMarket mkt).prefM s).PrefersOverSet x ((extendedMarket mkt).filledM μ_ext s) ↔
      (mkt.prefM s).PrefersOverSet (Option.map Sigma.fst x)
        (mkt.filledM (mapFromExtendedMarket μ_ext) s) := by
  rw [Preference.prefersOverSet_def, Preference.prefersOverSet_def,
    ← filledM_mapFromExtendedMarket_map hmkt hμ s]
  simp only [Multiset.mem_map, exists_exists_and_eq_and, extendedMarket_prefM, Preference.comap_lt]

private lemma prefersOverSet_extendedMarket_W_none (mkt : QuotaMarket S C)
    (μ_ext : Finset (S × (Σ c : C, Fin (mkt.quotaW c)))) :
    (∃ ci : Σ c : C, Fin (mkt.quotaW c),
        ((extendedMarket mkt).prefW ci).PrefersOverSet none
          ((extendedMarket mkt).filledW μ_ext ci)) ↔
      (∃ c : C, (mkt.prefW c).PrefersOverSet none
        (mkt.filledW (mapFromExtendedMarket μ_ext) c)) := by
  simp only [Preference.prefersOverSet_def, extendedMarket_prefW]
  constructor
  · rintro ⟨⟨c, i⟩, τ, hτ, hlt⟩
    rcases τ with _ | s
    · exact absurd hlt ((mkt.prefW c).lt_irrefl none)
    · rw [QuotaMarket.mem_filledW_some (extendedMarket mkt) μ_ext ⟨c, i⟩ s] at hτ
      exact ⟨c, some s, (QuotaMarket.mem_filledW_some mkt _ c s).mpr
        ((mem_mapFromExtendedMarket μ_ext s c).mpr ⟨i, hτ⟩), hlt⟩
  · rintro ⟨c, τ, hτ, hlt⟩
    rcases τ with _ | s
    · exact absurd hlt ((mkt.prefW c).lt_irrefl none)
    · rw [QuotaMarket.mem_filledW_some mkt _ c s, mem_mapFromExtendedMarket] at hτ
      obtain ⟨i, hi⟩ := hτ
      exact ⟨⟨c, i⟩, some s,
        (QuotaMarket.mem_filledW_some (extendedMarket mkt) μ_ext ⟨c, i⟩ s).mpr hi, hlt⟩

private lemma exists_empty_replica_iff {mkt : QuotaMarket S C}
    {μ_ext : Finset (S × (Σ c : C, Fin (mkt.quotaW c)))}
    (hμ : (extendedMarket mkt).IsFeasible μ_ext) (c : C) :
    (∃ i : Fin (mkt.quotaW c), partnersW μ_ext ⟨c, i⟩ = ∅) ↔
      (partnersW (mapFromExtendedMarket μ_ext) c).card < mkt.quotaW c := by
  have hfeasW := ((QuotaMarket.isFeasible_def (extendedMarket mkt) μ_ext).mp hμ).2
  have hfeasM := ((QuotaMarket.isFeasible_def (extendedMarket mkt) μ_ext).mp hμ).1
  constructor
  · rintro ⟨i₀, hi₀⟩
    rw [partnersW_mapFromExtendedMarket]
    have hsub : (Finset.univ : Finset (Fin (mkt.quotaW c))).biUnion
        (fun i ↦ partnersW μ_ext ⟨c, i⟩) =
        ((Finset.univ : Finset (Fin (mkt.quotaW c))).erase i₀).biUnion
          (fun i ↦ partnersW μ_ext ⟨c, i⟩) := by
      ext s
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, fun heq ↦ by subst heq; simp [hi₀] at hi, hi⟩,
        fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
    rw [hsub]
    calc
      (((Finset.univ : Finset (Fin (mkt.quotaW c))).erase i₀).biUnion
          (fun i ↦ partnersW μ_ext ⟨c, i⟩)).card
          ≤ ∑ i ∈ (Finset.univ : Finset (Fin (mkt.quotaW c))).erase i₀,
              (partnersW μ_ext ⟨c, i⟩).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin (mkt.quotaW c))).erase i₀, 1 :=
          Finset.sum_le_sum fun i _ ↦ hfeasW ⟨c, i⟩
      _ = mkt.quotaW c - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
      _ < mkt.quotaW c := Nat.sub_lt (Fin.pos i₀) Nat.one_pos
  · intro hlt
    by_contra hnone; push Not at hnone
    have hex : ∀ i : Fin (mkt.quotaW c), ∃ s : S, (s, ⟨c, i⟩) ∈ μ_ext := fun i ↦
      let ⟨s, hs⟩ := hnone i; ⟨s, (mem_partnersW μ_ext ⟨c, i⟩ s).mp hs⟩
    classical
    let f : Fin (mkt.quotaW c) → S := fun i ↦ Classical.choose (hex i)
    have hfmem : ∀ i, (f i, ⟨c, i⟩) ∈ μ_ext := fun i ↦ Classical.choose_spec (hex i)
    have hfinj : Function.Injective f := by
      intro i₁ i₂ heq
      have h1 : (⟨c, i₁⟩ : Σ c' : C, Fin (mkt.quotaW c')) ∈ partnersM μ_ext (f i₁) :=
        (mem_partnersM μ_ext (f i₁) ⟨c, i₁⟩).mpr (hfmem i₁)
      have h2 : (⟨c, i₂⟩ : Σ c' : C, Fin (mkt.quotaW c')) ∈ partnersM μ_ext (f i₁) :=
        (mem_partnersM μ_ext (f i₁) ⟨c, i₂⟩).mpr (heq ▸ hfmem i₂)
      exact eq_of_heq (Sigma.mk.inj_iff.mp
        (Finset.card_le_one.mp (hfeasM (f i₁)) _ h1 _ h2)).2
    have hcard : mkt.quotaW c ≤ (partnersW (mapFromExtendedMarket μ_ext) c).card := by
      have hsub : (Finset.univ : Finset (Fin (mkt.quotaW c))).image f ⊆
          partnersW (mapFromExtendedMarket μ_ext) c := by
        intro s hs; rw [Finset.mem_image] at hs; obtain ⟨i, _, rfl⟩ := hs
        exact (mem_partnersW _ c (f i)).mpr ((mem_mapFromExtendedMarket μ_ext (f i) c).mpr
          ⟨i, hfmem i⟩)
      have himg : ((Finset.univ : Finset (Fin (mkt.quotaW c))).image f).card = mkt.quotaW c := by
        rw [Finset.card_image_of_injective _ hfinj]; simp
      exact himg ▸ Finset.card_le_card hsub
    omega

private lemma prefersOverSet_extendedMarket_W_some {mkt : QuotaMarket S C}
    {μ_ext : Finset (S × (Σ c : C, Fin (mkt.quotaW c)))}
    (hμ : (extendedMarket mkt).IsFeasible μ_ext) (s : S) (c : C) :
    (∃ i : Fin (mkt.quotaW c), ((extendedMarket mkt).prefW ⟨c, i⟩).PrefersOverSet (some s)
        ((extendedMarket mkt).filledW μ_ext ⟨c, i⟩)) ↔
      (mkt.prefW c).PrefersOverSet (some s) (mkt.filledW (mapFromExtendedMarket μ_ext) c) := by
  simp only [Preference.prefersOverSet_def, extendedMarket_prefW]
  constructor
  · rintro ⟨i, τ, hτ, hlt⟩
    rcases τ with _ | s'
    · rw [QuotaMarket.mem_filledW_none (extendedMarket mkt) μ_ext ⟨c, i⟩,
        extendedMarket_quotaW] at hτ
      have hlt_card : (partnersW (mapFromExtendedMarket μ_ext) c).card < mkt.quotaW c :=
        (exists_empty_replica_iff hμ c).mp ⟨i, Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hτ)⟩
      exact ⟨none, (QuotaMarket.mem_filledW_none mkt _ c).mpr hlt_card, hlt⟩
    · rw [QuotaMarket.mem_filledW_some (extendedMarket mkt) μ_ext ⟨c, i⟩ s'] at hτ
      exact ⟨some s', (QuotaMarket.mem_filledW_some mkt _ c s').mpr
        ((mem_mapFromExtendedMarket μ_ext s' c).mpr ⟨i, hτ⟩), hlt⟩
  · rintro ⟨τ, hτ, hlt⟩
    rcases τ with _ | s'
    · rw [QuotaMarket.mem_filledW_none mkt _ c] at hτ
      obtain ⟨i, hi⟩ := (exists_empty_replica_iff hμ c).mpr hτ
      exact ⟨i, none,
        (QuotaMarket.mem_filledW_none (extendedMarket mkt) μ_ext ⟨c, i⟩).mpr (by simp [hi]), hlt⟩
    · rw [QuotaMarket.mem_filledW_some mkt _ c s', mem_mapFromExtendedMarket] at hτ
      obtain ⟨i, hi⟩ := hτ
      exact ⟨i, some s',
        (QuotaMarket.mem_filledW_some (extendedMarket mkt) μ_ext ⟨c, i⟩ s').mpr hi, hlt⟩

/-- Stability of a feasible matching `μ_ext` in `extendedMarket mkt` is equivalent to stability
of its projection `mapFromExtendedMarket μ_ext` in `mkt`. -/
theorem isStable_mapFromExtendedMarket_iff {mkt : QuotaMarket S C}
    (hmkt : mkt.IsCollegeAdmission) {μ_ext : Finset (S × (Σ c : C, Fin (mkt.quotaW c)))}
    (hμ : (extendedMarket mkt).IsFeasible μ_ext) :
    mkt.IsStable (mapFromExtendedMarket μ_ext) ↔ (extendedMarket mkt).IsStable μ_ext := by
  have hfeas : mkt.IsFeasible (mapFromExtendedMarket μ_ext) :=
    isFeasible_mapFromExtendedMarket hmkt hμ
  rw [QuotaMarket.isStable_iff_not_isCollegeUnstable hmkt hfeas,
    QuotaMarket.isStable_iff_not_isCollegeUnstable
      (isMarriage_extendedMarket mkt).isCollegeAdmission hμ]
  refine not_congr ?_
  rw [QuotaMarket.isCollegeUnstable_iff, QuotaMarket.isCollegeUnstable_iff]
  have hIR_M : (∃ s : S, (mkt.prefM s).PrefersOverSet none
      (mkt.filledM (mapFromExtendedMarket μ_ext) s)) ↔
      (∃ s : S, ((extendedMarket mkt).prefM s).PrefersOverSet none
        ((extendedMarket mkt).filledM μ_ext s)) :=
    exists_congr fun s ↦ (prefersOverSet_extendedMarket_M hmkt hμ s none).symm
  have hIR_W : (∃ c : C, (mkt.prefW c).PrefersOverSet none
      (mkt.filledW (mapFromExtendedMarket μ_ext) c)) ↔
      (∃ ci : Σ c : C, Fin (mkt.quotaW c), ((extendedMarket mkt).prefW ci).PrefersOverSet none
        ((extendedMarket mkt).filledW μ_ext ci)) :=
    (prefersOverSet_extendedMarket_W_none mkt μ_ext).symm
  have hBP : (∃ s c, (mkt.prefM s).PrefersOverSet (some c)
      (mkt.filledM (mapFromExtendedMarket μ_ext) s) ∧
      (mkt.prefW c).PrefersOverSet (some s)
        (mkt.filledW (mapFromExtendedMarket μ_ext) c)) ↔
      (∃ s : S, ∃ ci : Σ c : C, Fin (mkt.quotaW c),
        ((extendedMarket mkt).prefM s).PrefersOverSet (some ci)
          ((extendedMarket mkt).filledM μ_ext s) ∧
        ((extendedMarket mkt).prefW ci).PrefersOverSet (some s)
          ((extendedMarket mkt).filledW μ_ext ci)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨s, c, hM, hW⟩
      obtain ⟨i, hi⟩ := (prefersOverSet_extendedMarket_W_some hμ s c).mpr hW
      exact ⟨s, ⟨c, i⟩, (prefersOverSet_extendedMarket_M hmkt hμ s (some ⟨c, i⟩)).mpr hM, hi⟩
    · rintro ⟨s, ⟨c, i⟩, hM, hW⟩
      exact ⟨s, c, (prefersOverSet_extendedMarket_M hmkt hμ s (some ⟨c, i⟩)).mp hM,
        (prefersOverSet_extendedMarket_W_some hμ s c).mp ⟨i, hW⟩⟩
  rw [hBP, hIR_M, hIR_W]

/-- Lift a matching `μ` in `mkt` to `extendedMarket mkt` by enumerating each college's matched
students across replicas `(c, i)`. -/
noncomputable def mapToExtendedMarket (mkt : QuotaMarket S C) (μ : Finset (S × C)) :
    Finset (S × (Σ c : C, Fin (mkt.quotaW c))) :=
  (μ.image Prod.snd).biUnion fun c ↦
    let l := (partnersW μ c).toList
    (Finset.univ : Finset (Fin (min l.length (mkt.quotaW c)))).image fun i ↦
      (l[i.1]'(Nat.lt_of_lt_of_le i.2 (Nat.min_le_left _ _)),
        ⟨c, Fin.castLE (Nat.min_le_right _ _) i⟩)

private lemma mem_mapToExtendedMarket {mkt : QuotaMarket S C} {μ : Finset (S × C)}
    (s : S) (c : C) (i : Fin (mkt.quotaW c)) :
    (s, ⟨c, i⟩) ∈ mapToExtendedMarket mkt μ ↔
      ∃ hi : i.1 < (partnersW μ c).toList.length, (partnersW μ c).toList[i.1] = s := by
  rw [mapToExtendedMarket, Finset.mem_biUnion]
  constructor
  · rintro ⟨c', _, hj⟩
    rw [Finset.mem_image] at hj; obtain ⟨j, _, hpair⟩ := hj
    cases (Sigma.mk.inj_iff.mp (Prod.mk.inj hpair).2).1
    have hjval : j.1 = i.1 :=
      congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp (Prod.mk.inj hpair).2).2)
    refine ⟨hjval ▸ Nat.lt_of_lt_of_le j.2 (Nat.min_le_left _ _), ?_⟩
    simpa [hjval] using (Prod.mk.inj hpair).1
  · rintro ⟨hi, hs⟩
    have hc : c ∈ μ.image Prod.snd :=
      Finset.mem_image.mpr ⟨(s, c), (mem_partnersW μ c s).mp
        (Finset.mem_toList.mp (hs ▸ List.getElem_mem hi)), rfl⟩
    refine ⟨c, hc, Finset.mem_image.mpr ⟨⟨i.1, lt_min hi i.2⟩, Finset.mem_univ _, ?_⟩⟩
    exact Prod.ext hs (Sigma.ext rfl (heq_of_eq (Fin.ext rfl)))

/-- Projecting `mapToExtendedMarket mkt μ` recovers any feasible matching `μ`. -/
@[simp] theorem mapFromExtendedMarket_mapToExtendedMarket {mkt : QuotaMarket S C}
    {μ : Finset (S × C)} (hμ : mkt.IsFeasible μ) :
    mapFromExtendedMarket (mapToExtendedMarket mkt μ) = μ := by
  ext ⟨s, c⟩; rw [mem_mapFromExtendedMarket]
  have hle : (partnersW μ c).toList.length ≤ mkt.quotaW c := by
    rw [Finset.length_toList]; exact ((QuotaMarket.isFeasible_def mkt μ).mp hμ).2 c
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨hidx, hs⟩ := (mem_mapToExtendedMarket s c i).mp hi
    exact (mem_partnersW μ c s).mp (Finset.mem_toList.mp (hs ▸ List.getElem_mem hidx))
  · intro hmem
    obtain ⟨k, hk, hs⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr
      ((mem_partnersW μ c s).mpr hmem))
    exact ⟨⟨k, Nat.lt_of_lt_of_le hk hle⟩,
      (mem_mapToExtendedMarket s c ⟨k, Nat.lt_of_lt_of_le hk hle⟩).mpr ⟨hk, hs⟩⟩

/-- Lifting a feasible matching of `mkt` via `mapToExtendedMarket` yields a feasible matching of
`extendedMarket mkt`. -/
theorem isFeasible_mapToExtendedMarket {mkt : QuotaMarket S C} (hmkt : mkt.IsCollegeAdmission)
    {μ : Finset (S × C)} (hμ : mkt.IsFeasible μ) :
    (extendedMarket mkt).IsFeasible (mapToExtendedMarket mkt μ) := by
  rw [QuotaMarket.isFeasible_def]
  refine ⟨fun s ↦ ?_, fun ⟨c, i⟩ ↦ ?_⟩
  · rw [extendedMarket_quotaM, Finset.card_le_one]
    intro ⟨c₁, i₁⟩ h1 ⟨c₂, i₂⟩ h2
    rw [mem_partnersM] at h1 h2
    have hproj := mapFromExtendedMarket_mapToExtendedMarket hμ
    have hmem1 : c₁ ∈ partnersM μ s :=
      (mem_partnersM μ s c₁).mpr (hproj ▸ (mem_mapFromExtendedMarket _ s c₁).mpr ⟨i₁, h1⟩)
    have hmem2 : c₂ ∈ partnersM μ s :=
      (mem_partnersM μ s c₂).mpr (hproj ▸ (mem_mapFromExtendedMarket _ s c₂).mpr ⟨i₂, h2⟩)
    have hle : (partnersM μ s).card ≤ 1 :=
      ((QuotaMarket.isCollegeAdmission_def mkt).mp hmkt s) ▸
        ((QuotaMarket.isFeasible_def mkt μ).mp hμ).1 s
    have hc : c₁ = c₂ := Finset.card_le_one.mp hle c₁ hmem1 c₂ hmem2
    subst hc
    obtain ⟨_, hs1⟩ := (mem_mapToExtendedMarket s c₁ i₁).mp h1
    obtain ⟨_, hs2⟩ := (mem_mapToExtendedMarket s c₁ i₂).mp h2
    have hval : i₁.1 = i₂.1 :=
      (List.Nodup.getElem_inj_iff (Finset.nodup_toList (partnersW μ c₁))).mp (hs1.trans hs2.symm)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))
  · rw [extendedMarket_quotaW, Finset.card_le_one]
    intro s₁ h1 s₂ h2; rw [mem_partnersW] at h1 h2
    obtain ⟨_, hs1⟩ := (mem_mapToExtendedMarket s₁ c i).mp h1
    obtain ⟨_, hs2⟩ := (mem_mapToExtendedMarket s₂ c i).mp h2
    exact hs1.symm.trans hs2

/-- A feasible matching `μ` is stable in `mkt` if and only if its lift `mapToExtendedMarket mkt μ`
is stable in `extendedMarket mkt`. -/
theorem isStable_mapToExtendedMarket_iff {mkt : QuotaMarket S C}
    (hmkt : mkt.IsCollegeAdmission) {μ : Finset (S × C)} (hμ : mkt.IsFeasible μ) :
    (extendedMarket mkt).IsStable (mapToExtendedMarket mkt μ) ↔ mkt.IsStable μ := by
  have h := isStable_mapFromExtendedMarket_iff hmkt (isFeasible_mapToExtendedMarket hmkt hμ)
  rw [mapFromExtendedMarket_mapToExtendedMarket hμ] at h; exact h.symm

/-- Every feasible matching `μ` in a college admission market `mkt` lifts to a feasible matching
`μ_ext` in `extendedMarket mkt` projecting onto `μ` and preserving stability. -/
theorem exists_lift_extendedMarket {mkt : QuotaMarket S C} (hmkt : mkt.IsCollegeAdmission)
    {μ : Finset (S × C)} (hμ : mkt.IsFeasible μ) :
    ∃ μ_ext, (extendedMarket mkt).IsFeasible μ_ext ∧ mapFromExtendedMarket μ_ext = μ ∧
      ((extendedMarket mkt).IsStable μ_ext ↔ mkt.IsStable μ) :=
  ⟨mapToExtendedMarket mkt μ, isFeasible_mapToExtendedMarket hmkt hμ,
    mapFromExtendedMarket_mapToExtendedMarket hμ,
    isStable_mapToExtendedMarket_iff hmkt hμ⟩

end ExtendedMaps

end ExtendedMarket

section ExtendedBothMarket

/-- The two-sided extended one-to-one marriage market associated with `mkt : QuotaMarket S C`,
replacing each `s : S` by `mkt.quotaM s` indifferent unit-capacity copies `(s, i)` and each
`c : C` by `mkt.quotaW c` indifferent unit-capacity copies `(c, j)`. -/
def extendedBothMarket {S C : Type*} (mkt : QuotaMarket S C) :
    QuotaMarket (Σ s : S, Fin (mkt.quotaM s)) (Σ c : C, Fin (mkt.quotaW c)) where
  prefM si := (mkt.prefM si.1).comap (Option.map Sigma.fst)
  prefW ci := (mkt.prefW ci.1).comap (Option.map Sigma.fst)
  quotaM _ := 1
  quotaW _ := 1

/-- Definitional unfolding of `extendedBothMarket`. -/
theorem extendedBothMarket_def {S C : Type*} (mkt : QuotaMarket S C) :
    extendedBothMarket mkt =
      { prefM := fun si ↦ (mkt.prefM si.1).comap (Option.map Sigma.fst)
        prefW := fun ci ↦ (mkt.prefW ci.1).comap (Option.map Sigma.fst)
        quotaM := fun _ ↦ 1
        quotaW := fun _ ↦ 1 } := by rfl

@[simp, grind =] theorem extendedBothMarket_prefM {S C : Type*} (mkt : QuotaMarket S C)
    (si : Σ s : S, Fin (mkt.quotaM s)) :
    (extendedBothMarket mkt).prefM si =
      (mkt.prefM si.1).comap (Option.map Sigma.fst) := by rfl

@[simp, grind =] theorem extendedBothMarket_prefW {S C : Type*} (mkt : QuotaMarket S C)
    (ci : Σ c : C, Fin (mkt.quotaW c)) :
    (extendedBothMarket mkt).prefW ci =
      (mkt.prefW ci.1).comap (Option.map Sigma.fst) := by rfl

@[simp, grind =] theorem extendedBothMarket_quotaM {S C : Type*} (mkt : QuotaMarket S C)
    (si : Σ s : S, Fin (mkt.quotaM s)) :
    (extendedBothMarket mkt).quotaM si = 1 := by rfl

@[simp, grind =] theorem extendedBothMarket_quotaW {S C : Type*} (mkt : QuotaMarket S C)
    (ci : Σ c : C, Fin (mkt.quotaW c)) :
    (extendedBothMarket mkt).quotaW ci = 1 := by rfl

/-- The two-sided extended market is always a one-to-one marriage market. -/
@[simp] theorem isMarriage_extendedBothMarket {S C : Type*} (mkt : QuotaMarket S C) :
    (extendedBothMarket mkt).IsMarriage :=
  (QuotaMarket.isMarriage_def (extendedBothMarket mkt)).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every proposer copy is indifferent between any two replicas of the same receiver in
`extendedBothMarket mkt`. -/
theorem extendedBothMarket_indiff_W {S C : Type*} (mkt : QuotaMarket S C)
    (si : Σ s : S, Fin (mkt.quotaM s)) (c : C) (i j : Fin (mkt.quotaW c)) :
    ((extendedBothMarket mkt).prefM si).indiff (some ⟨c, i⟩) (some ⟨c, j⟩) := by
  simp [Preference.indiff_def]

/-- Every receiver copy is indifferent between any two replicas of the same proposer in
`extendedBothMarket mkt`. -/
theorem extendedBothMarket_indiff_M {S C : Type*} (mkt : QuotaMarket S C)
    (ci : Σ c : C, Fin (mkt.quotaW c)) (s : S) (i j : Fin (mkt.quotaM s)) :
    ((extendedBothMarket mkt).prefW ci).indiff (some ⟨s, i⟩) (some ⟨s, j⟩) := by
  simp [Preference.indiff_def]

/-- Project a matching in `extendedBothMarket mkt` down to a multiset on `S × C` by forgetting
both replica indices (preserving multiplicity). -/
def mapFromExtendedBothMarket {S C : Type*} {mkt : QuotaMarket S C}
    (μ_ext : Finset ((Σ s : S, Fin (mkt.quotaM s)) × (Σ c : C, Fin (mkt.quotaW c)))) :
    Multiset (S × C) :=
  μ_ext.val.map fun p ↦ (p.1.1, p.2.1)

@[simp] theorem mapFromExtendedBothMarket_empty {S C : Type*} (mkt : QuotaMarket S C) :
    mapFromExtendedBothMarket
      (∅ : Finset ((Σ s : S, Fin (mkt.quotaM s)) × (Σ c : C, Fin (mkt.quotaW c)))) =
      0 := by rfl

@[simp, grind =] theorem mem_mapFromExtendedBothMarket {S C : Type*} {mkt : QuotaMarket S C}
    (μ_ext : Finset ((Σ s : S, Fin (mkt.quotaM s)) × (Σ c : C, Fin (mkt.quotaW c))))
    (s : S) (c : C) :
    (s, c) ∈ mapFromExtendedBothMarket μ_ext ↔
      ∃ (i : Fin (mkt.quotaM s)) (j : Fin (mkt.quotaW c)), (⟨s, i⟩, ⟨c, j⟩) ∈ μ_ext := by
  simp only [mapFromExtendedBothMarket, Multiset.mem_map, Finset.mem_val, Prod.exists, Sigma.exists]
  constructor
  · rintro ⟨s', i, c', j, hmem, hpair⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨i, j, hmem⟩
  · rintro ⟨i, j, hmem⟩
    exact ⟨s, i, c, j, hmem, rfl⟩

section ExtendedBothMaps
variable {S C : Type*} [DecidableEq S] [DecidableEq C]

private lemma filter_fst_bind_fin {α β : Type*} [DecidableEq α]
    {qA : α → ℕ} {qB : β → ℕ}
    (m : Multiset ((Σ a : α, Fin (qA a)) × (Σ b : β, Fin (qB b)))) (a : α) :
    ((m.map fun p ↦ (p.1.1, p.2.1)).filter (fun q ↦ q.1 = a)).map Prod.snd =
      (Finset.univ : Finset (Fin (qA a))).val.bind fun i ↦
        (m.filter (fun p ↦ p.1 = ⟨a, i⟩)).map (fun p ↦ p.2.1) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rcases x with ⟨⟨a', i₀⟩, ⟨b', j₀⟩⟩
    by_cases ha : a' = a
    · subst ha
      rw [Multiset.map_cons, Multiset.filter_cons_of_pos (p := fun q : α × β ↦ q.1 = a') _ rfl,
        Multiset.map_cons, ih]
      have hu : (Finset.univ : Finset (Fin (qA a'))).val =
          i₀ ::ₘ ((Finset.univ : Finset (Fin (qA a'))).erase i₀).val := by
        rw [← Finset.insert_val_of_notMem (Finset.notMem_erase i₀ _),
          Finset.insert_erase (Finset.mem_univ i₀)]
      conv_rhs =>
        rw [hu, Multiset.cons_bind,
          Multiset.filter_cons_of_pos
            (p := fun p : (Σ a : α, Fin (qA a)) × (Σ b : β, Fin (qB b)) ↦ p.1 = ⟨a', i₀⟩) _ rfl,
          Multiset.map_cons]
      conv_lhs => rw [hu, Multiset.cons_bind]
      have hrest : (((Finset.univ : Finset (Fin (qA a'))).erase i₀).val.bind fun i ↦
          (((⟨a', i₀⟩, ⟨b', j₀⟩) ::ₘ m).filter (fun p ↦ p.1 = ⟨a', i⟩)).map (fun p ↦ p.2.1)) =
          (((Finset.univ : Finset (Fin (qA a'))).erase i₀).val.bind fun i ↦
          (m.filter (fun p ↦ p.1 = ⟨a', i⟩)).map (fun p ↦ p.2.1)) := by
        refine Multiset.bind_congr fun i hi ↦ ?_
        have hne : (⟨a', i₀⟩ : Σ a : α, Fin (qA a)) ≠ ⟨a', i⟩ := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_val.mp hi)).1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
        rw [Multiset.filter_cons_of_neg
          (p := fun p : (Σ a : α, Fin (qA a)) × (Σ b : β, Fin (qB b)) ↦ p.1 = ⟨a', i⟩) _ hne]
      rw [hrest, Multiset.cons_add]
    · rw [Multiset.map_cons, Multiset.filter_cons_of_neg (p := fun q : α × β ↦ q.1 = a) _ ha, ih]
      symm
      refine Multiset.bind_congr fun i _ ↦ ?_
      have hne : (⟨a', i₀⟩ : Σ a : α, Fin (qA a)) ≠ ⟨a, i⟩ := fun h ↦ ha (congrArg Sigma.fst h)
      rw [Multiset.filter_cons_of_neg
        (p := fun p : (Σ a : α, Fin (qA a)) × (Σ b : β, Fin (qB b)) ↦ p.1 = ⟨a, i⟩) _ hne]

private lemma partnersMultisetM_mapFromExtendedBothMarket {mkt : QuotaMarket S C}
    (μ_ext : Finset ((Σ s : S, Fin (mkt.quotaM s)) × (Σ c : C, Fin (mkt.quotaW c)))) (s : S) :
    partnersMultisetM (mapFromExtendedBothMarket μ_ext) s =
      (Finset.univ : Finset (Fin (mkt.quotaM s))).val.bind fun i ↦
        (partnersM μ_ext ⟨s, i⟩).val.map Sigma.fst := by
  rw [partnersMultisetM_def, mapFromExtendedBothMarket, filter_fst_bind_fin]
  refine Multiset.bind_congr fun i _ ↦ ?_
  rw [← partnersMultisetM_val μ_ext ⟨s, i⟩, partnersMultisetM_def, Multiset.map_map]
  rfl

private lemma filter_snd_bind_fin {α β : Type*} [DecidableEq β]
    {qA : α → ℕ} {qB : β → ℕ}
    (m : Multiset ((Σ a : α, Fin (qA a)) × (Σ b : β, Fin (qB b)))) (b : β) :
    ((m.map fun p ↦ (p.1.1, p.2.1)).filter (fun q ↦ q.2 = b)).map Prod.fst =
      (Finset.univ : Finset (Fin (qB b))).val.bind fun j ↦
        (m.filter (fun p ↦ p.2 = ⟨b, j⟩)).map (fun p ↦ p.1.1) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    rcases x with ⟨⟨a', i₀⟩, ⟨b', j₀⟩⟩
    by_cases hb : b' = b
    · subst hb
      rw [Multiset.map_cons, Multiset.filter_cons_of_pos (p := fun q : α × β ↦ q.2 = b') _ rfl,
        Multiset.map_cons, ih]
      have hu : (Finset.univ : Finset (Fin (qB b'))).val =
          j₀ ::ₘ ((Finset.univ : Finset (Fin (qB b'))).erase j₀).val := by
        rw [← Finset.insert_val_of_notMem (Finset.notMem_erase j₀ _),
          Finset.insert_erase (Finset.mem_univ j₀)]
      conv_rhs =>
        rw [hu, Multiset.cons_bind,
          Multiset.filter_cons_of_pos
            (p := fun p : (Σ a : α, Fin (qA a)) × (Σ b : β, Fin (qB b)) ↦ p.2 = ⟨b', j₀⟩) _ rfl,
          Multiset.map_cons]
      conv_lhs => rw [hu, Multiset.cons_bind]
      have hrest : (((Finset.univ : Finset (Fin (qB b'))).erase j₀).val.bind fun j ↦
          (((⟨a', i₀⟩, ⟨b', j₀⟩) ::ₘ m).filter (fun p ↦ p.2 = ⟨b', j⟩)).map (fun p ↦ p.1.1)) =
          (((Finset.univ : Finset (Fin (qB b'))).erase j₀).val.bind fun j ↦
          (m.filter (fun p ↦ p.2 = ⟨b', j⟩)).map (fun p ↦ p.1.1)) := by
        refine Multiset.bind_congr fun j hj ↦ ?_
        have hne : (⟨b', j₀⟩ : Σ b : β, Fin (qB b)) ≠ ⟨b', j⟩ := fun h ↦
          (Finset.mem_erase.mp (Finset.mem_val.mp hj)).1 (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
        rw [Multiset.filter_cons_of_neg
          (p := fun p : (Σ a : α, Fin (qA a)) × (Σ b : β, Fin (qB b)) ↦ p.2 = ⟨b', j⟩) _ hne]
      rw [hrest, Multiset.cons_add]
    · rw [Multiset.map_cons, Multiset.filter_cons_of_neg (p := fun q : α × β ↦ q.2 = b) _ hb, ih]
      symm
      refine Multiset.bind_congr fun j _ ↦ ?_
      have hne : (⟨b', j₀⟩ : Σ b : β, Fin (qB b)) ≠ ⟨b, j⟩ := fun h ↦ hb (congrArg Sigma.fst h)
      rw [Multiset.filter_cons_of_neg
        (p := fun p : (Σ a : α, Fin (qA a)) × (Σ b : β, Fin (qB b)) ↦ p.2 = ⟨b, j⟩) _ hne]

private lemma partnersMultisetW_mapFromExtendedBothMarket {mkt : QuotaMarket S C}
    (μ_ext : Finset ((Σ s : S, Fin (mkt.quotaM s)) × (Σ c : C, Fin (mkt.quotaW c)))) (c : C) :
    partnersMultisetW (mapFromExtendedBothMarket μ_ext) c =
      (Finset.univ : Finset (Fin (mkt.quotaW c))).val.bind fun j ↦
        (partnersW μ_ext ⟨c, j⟩).val.map Sigma.fst := by
  rw [partnersMultisetW_def, mapFromExtendedBothMarket, filter_snd_bind_fin]
  refine Multiset.bind_congr fun j _ ↦ ?_
  rw [← partnersMultisetW_val μ_ext ⟨c, j⟩, partnersMultisetW_def, Multiset.map_map]
  rfl

private lemma multiset_bind_add {α β : Type*} (u : Multiset α) (f g : α → Multiset β) :
    (u.bind fun a ↦ f a + g a) = u.bind f + u.bind g := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih => rw [Multiset.cons_bind, Multiset.cons_bind, Multiset.cons_bind, ih]; ac_rfl

private lemma multiset_bind_replicate {α β : Type*} (u : Multiset α) (k : α → ℕ) (b : β) :
    (u.bind fun a ↦ Multiset.replicate (k a) b) = Multiset.replicate (u.map k).sum b := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih => rw [Multiset.cons_bind, Multiset.map_cons, Multiset.sum_cons, ih,
      Multiset.replicate_add]

/-- Projecting a feasible matching of `extendedBothMarket mkt` yields a feasible multiset matching
of `mkt`. -/
theorem isFeasibleMultiset_mapFromExtendedBothMarket {mkt : QuotaMarket S C}
    {μ_ext : Finset ((Σ s : S, Fin (mkt.quotaM s)) × (Σ c : C, Fin (mkt.quotaW c)))}
    (hμ : (extendedBothMarket mkt).IsFeasible μ_ext) :
    mkt.IsFeasibleMultiset (mapFromExtendedBothMarket μ_ext) := by
  rw [QuotaMarket.isFeasibleMultiset_def]
  obtain ⟨hM, hW⟩ := (QuotaMarket.isFeasible_def _ _).mp hμ
  refine ⟨fun s ↦ ?_, fun c ↦ ?_⟩
  · rw [partnersMultisetM_mapFromExtendedBothMarket, Multiset.card_bind]
    have hsum : ((Finset.univ : Finset (Fin (mkt.quotaM s))).val.map
        (Multiset.card ∘ fun i ↦ (partnersM μ_ext ⟨s, i⟩).val.map Sigma.fst)).sum =
        ∑ i : Fin (mkt.quotaM s), (partnersM μ_ext ⟨s, i⟩).card := by
      simp [Function.comp_def, Finset.sum_eq_multiset_sum]
    rw [hsum]
    calc ∑ i : Fin (mkt.quotaM s), (partnersM μ_ext ⟨s, i⟩).card
      _ ≤ ∑ _i : Fin (mkt.quotaM s), 1 := Finset.sum_le_sum fun i _ ↦ hM ⟨s, i⟩
      _ = mkt.quotaM s := by simp
  · rw [partnersMultisetW_mapFromExtendedBothMarket, Multiset.card_bind]
    have hsum : ((Finset.univ : Finset (Fin (mkt.quotaW c))).val.map
        (Multiset.card ∘ fun j ↦ (partnersW μ_ext ⟨c, j⟩).val.map Sigma.fst)).sum =
        ∑ j : Fin (mkt.quotaW c), (partnersW μ_ext ⟨c, j⟩).card := by
      simp [Function.comp_def, Finset.sum_eq_multiset_sum]
    rw [hsum]
    calc ∑ j : Fin (mkt.quotaW c), (partnersW μ_ext ⟨c, j⟩).card
      _ ≤ ∑ _j : Fin (mkt.quotaW c), 1 := Finset.sum_le_sum fun j _ ↦ hW ⟨c, j⟩
      _ = mkt.quotaW c := by simp

private lemma filledMultisetM_mapFromExtendedBothMarket {mkt : QuotaMarket S C}
    {μ_ext : Finset ((Σ s : S, Fin (mkt.quotaM s)) × (Σ c : C, Fin (mkt.quotaW c)))}
    (hμ : (extendedBothMarket mkt).IsFeasible μ_ext) (s : S) :
    mkt.filledMultisetM (mapFromExtendedBothMarket μ_ext) s =
      (Finset.univ : Finset (Fin (mkt.quotaM s))).val.bind fun i ↦
        ((extendedBothMarket mkt).filledM μ_ext ⟨s, i⟩).map (Option.map Sigma.fst) := by
  have hM := ((QuotaMarket.isFeasible_def _ _).mp hμ).1
  have hstep : ∀ i : Fin (mkt.quotaM s),
      ((extendedBothMarket mkt).filledM μ_ext ⟨s, i⟩).map (Option.map Sigma.fst) =
        ((partnersM μ_ext ⟨s, i⟩).val.map Sigma.fst).map some +
          Multiset.replicate (1 - (partnersM μ_ext ⟨s, i⟩).card) none := by
    intro i
    rw [QuotaMarket.filledM_def, extendedBothMarket_quotaM, Multiset.map_add,
      Multiset.map_map, Multiset.map_map, Multiset.map_replicate]
    rfl
  simp_rw [hstep]
  rw [multiset_bind_add, multiset_bind_replicate, QuotaMarket.filledMultisetM_def,
    partnersMultisetM_mapFromExtendedBothMarket]
  have hmap : (((Finset.univ : Finset (Fin (mkt.quotaM s))).val.bind fun i ↦
      (partnersM μ_ext ⟨s, i⟩).val.map Sigma.fst).map some) =
      ((Finset.univ : Finset (Fin (mkt.quotaM s))).val.bind fun i ↦
        ((partnersM μ_ext ⟨s, i⟩).val.map Sigma.fst).map some) := by
    induction (Finset.univ : Finset (Fin (mkt.quotaM s))).val using Multiset.induction_on with
    | empty => simp
    | cons i u ih => simp [ih]
  rw [hmap]
  congr 2
  have hcard : ((Finset.univ : Finset (Fin (mkt.quotaM s))).val.bind fun i ↦
      (partnersM μ_ext ⟨s, i⟩).val.map Sigma.fst).card =
      ∑ i : Fin (mkt.quotaM s), (partnersM μ_ext ⟨s, i⟩).card := by
    rw [Multiset.card_bind]; simp [Function.comp_def, Finset.sum_eq_multiset_sum]
  have hrep : ((Finset.univ : Finset (Fin (mkt.quotaM s))).val.map fun i ↦
      1 - (partnersM μ_ext ⟨s, i⟩).card).sum =
      ∑ i : Fin (mkt.quotaM s), (1 - (partnersM μ_ext ⟨s, i⟩).card) := by
    simp [Finset.sum_eq_multiset_sum]
  rw [hcard, hrep]
  have htot : ∑ i : Fin (mkt.quotaM s), (partnersM μ_ext ⟨s, i⟩).card +
      ∑ i : Fin (mkt.quotaM s), (1 - (partnersM μ_ext ⟨s, i⟩).card) = mkt.quotaM s := by
    rw [← Finset.sum_add_distrib]
    calc ∑ i : Fin (mkt.quotaM s),
          ((partnersM μ_ext ⟨s, i⟩).card + (1 - (partnersM μ_ext ⟨s, i⟩).card))
      _ = ∑ _i : Fin (mkt.quotaM s), 1 := Finset.sum_congr rfl fun i _ ↦ by
          have hle : (partnersM μ_ext ⟨s, i⟩).card ≤ 1 := hM ⟨s, i⟩; omega
      _ = mkt.quotaM s := by simp
  omega

private lemma filledMultisetW_mapFromExtendedBothMarket {mkt : QuotaMarket S C}
    {μ_ext : Finset ((Σ s : S, Fin (mkt.quotaM s)) × (Σ c : C, Fin (mkt.quotaW c)))}
    (hμ : (extendedBothMarket mkt).IsFeasible μ_ext) (c : C) :
    mkt.filledMultisetW (mapFromExtendedBothMarket μ_ext) c =
      (Finset.univ : Finset (Fin (mkt.quotaW c))).val.bind fun j ↦
        ((extendedBothMarket mkt).filledW μ_ext ⟨c, j⟩).map (Option.map Sigma.fst) := by
  have hW := ((QuotaMarket.isFeasible_def _ _).mp hμ).2
  have hstep : ∀ j : Fin (mkt.quotaW c),
      ((extendedBothMarket mkt).filledW μ_ext ⟨c, j⟩).map (Option.map Sigma.fst) =
        ((partnersW μ_ext ⟨c, j⟩).val.map Sigma.fst).map some +
          Multiset.replicate (1 - (partnersW μ_ext ⟨c, j⟩).card) none := by
    intro j
    rw [QuotaMarket.filledW_def, extendedBothMarket_quotaW, Multiset.map_add,
      Multiset.map_map, Multiset.map_map, Multiset.map_replicate]
    rfl
  simp_rw [hstep]
  rw [multiset_bind_add, multiset_bind_replicate, QuotaMarket.filledMultisetW_def,
    partnersMultisetW_mapFromExtendedBothMarket]
  have hmap : (((Finset.univ : Finset (Fin (mkt.quotaW c))).val.bind fun j ↦
      (partnersW μ_ext ⟨c, j⟩).val.map Sigma.fst).map some) =
      ((Finset.univ : Finset (Fin (mkt.quotaW c))).val.bind fun j ↦
        ((partnersW μ_ext ⟨c, j⟩).val.map Sigma.fst).map some) := by
    induction (Finset.univ : Finset (Fin (mkt.quotaW c))).val using Multiset.induction_on with
    | empty => simp
    | cons j u ih => simp [ih]
  rw [hmap]
  congr 2
  have hcard : ((Finset.univ : Finset (Fin (mkt.quotaW c))).val.bind fun j ↦
      (partnersW μ_ext ⟨c, j⟩).val.map Sigma.fst).card =
      ∑ j : Fin (mkt.quotaW c), (partnersW μ_ext ⟨c, j⟩).card := by
    rw [Multiset.card_bind]; simp [Function.comp_def, Finset.sum_eq_multiset_sum]
  have hrep : ((Finset.univ : Finset (Fin (mkt.quotaW c))).val.map fun j ↦
      1 - (partnersW μ_ext ⟨c, j⟩).card).sum =
      ∑ j : Fin (mkt.quotaW c), (1 - (partnersW μ_ext ⟨c, j⟩).card) := by
    simp [Finset.sum_eq_multiset_sum]
  rw [hcard, hrep]
  have htot : ∑ j : Fin (mkt.quotaW c), (partnersW μ_ext ⟨c, j⟩).card +
      ∑ j : Fin (mkt.quotaW c), (1 - (partnersW μ_ext ⟨c, j⟩).card) = mkt.quotaW c := by
    rw [← Finset.sum_add_distrib]
    calc ∑ j : Fin (mkt.quotaW c),
          ((partnersW μ_ext ⟨c, j⟩).card + (1 - (partnersW μ_ext ⟨c, j⟩).card))
      _ = ∑ _j : Fin (mkt.quotaW c), 1 := Finset.sum_congr rfl fun j _ ↦ by
          have hle : (partnersW μ_ext ⟨c, j⟩).card ≤ 1 := hW ⟨c, j⟩; omega
      _ = mkt.quotaW c := by simp
  omega

/-- For any feasible matching `μ_ext` in `extendedBothMarket mkt`, its multiset projection
`mapFromExtendedBothMarket μ_ext` is multiset-stable in `mkt` if and only if `μ_ext` is stable in
`extendedBothMarket mkt`. -/
theorem isStableMultiset_mapFromExtendedBothMarket_iff {mkt : QuotaMarket S C}
    {μ_ext : Finset ((Σ s : S, Fin (mkt.quotaM s)) × (Σ c : C, Fin (mkt.quotaW c)))}
    (hμ : (extendedBothMarket mkt).IsFeasible μ_ext) :
    mkt.IsStableMultiset (mapFromExtendedBothMarket μ_ext) ↔
      (extendedBothMarket mkt).IsStable μ_ext := by
  have hcol : (extendedBothMarket mkt).IsCollegeAdmission :=
    (isMarriage_extendedBothMarket mkt).isCollegeAdmission
  rw [QuotaMarket.isStable_iff_not_isCollegeUnstable hcol hμ,
    QuotaMarket.isCollegeUnstable_iff, QuotaMarket.isStableMultiset_def,
    and_iff_right (isFeasibleMultiset_mapFromExtendedBothMarket hμ),
    QuotaMarket.isIndividuallyRationalMultiset_def]
  simp only [not_or, not_exists]
  have hIRM : (∀ s, ¬ (mkt.prefM s).PrefersOverSet none
      (mkt.filledMultisetM (mapFromExtendedBothMarket μ_ext) s)) ↔
      ∀ si, ¬ ((extendedBothMarket mkt).prefM si).PrefersOverSet none
        ((extendedBothMarket mkt).filledM μ_ext si) := by
    simp only [Sigma.forall, Preference.prefersOverSet_def,
      filledMultisetM_mapFromExtendedBothMarket hμ, Multiset.mem_bind, Finset.mem_val,
      Finset.mem_univ, true_and, Multiset.mem_map, extendedBothMarket_prefM,
      Preference.comap_lt, Option.map_none]
    exact ⟨fun h s i ⟨τ, hτ, hlt⟩ ↦ h s ⟨τ.map Sigma.fst, ⟨i, τ, hτ, rfl⟩, hlt⟩,
      fun h s ⟨_, ⟨i, τ, hτ, rfl⟩, hlt⟩ ↦ h s i ⟨τ, hτ, hlt⟩⟩
  have hIRW : (∀ c, ¬ (mkt.prefW c).PrefersOverSet none
      (mkt.filledMultisetW (mapFromExtendedBothMarket μ_ext) c)) ↔
      ∀ ci, ¬ ((extendedBothMarket mkt).prefW ci).PrefersOverSet none
        ((extendedBothMarket mkt).filledW μ_ext ci) := by
    simp only [Sigma.forall, Preference.prefersOverSet_def,
      filledMultisetW_mapFromExtendedBothMarket hμ, Multiset.mem_bind, Finset.mem_val,
      Finset.mem_univ, true_and, Multiset.mem_map, extendedBothMarket_prefW,
      Preference.comap_lt, Option.map_none]
    exact ⟨fun h c j ⟨σ, hσ, hlt⟩ ↦ h c ⟨σ.map Sigma.fst, ⟨j, σ, hσ, rfl⟩, hlt⟩,
      fun h c ⟨_, ⟨j, σ, hσ, rfl⟩, hlt⟩ ↦ h c j ⟨σ, hσ, hlt⟩⟩
  have hBP : (∀ s c, ¬ mkt.IsBlockingPairMultiset (mapFromExtendedBothMarket μ_ext) s c) ↔
      ∀ si ci, ¬ (((extendedBothMarket mkt).prefM si).PrefersOverSet (some ci)
          ((extendedBothMarket mkt).filledM μ_ext si) ∧
        ((extendedBothMarket mkt).prefW ci).PrefersOverSet (some si)
          ((extendedBothMarket mkt).filledW μ_ext ci)) := by
    simp only [Sigma.forall, QuotaMarket.isBlockingPairMultiset_def, Preference.prefersOverSet_def,
      filledMultisetM_mapFromExtendedBothMarket hμ, filledMultisetW_mapFromExtendedBothMarket hμ,
      Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and, Multiset.mem_map,
      extendedBothMarket_prefM, extendedBothMarket_prefW, Preference.comap_lt, Option.map_some]
    constructor
    · intro h s i c j ⟨⟨τ, hτ, hltM⟩, ⟨σ, hσ, hltW⟩⟩
      exact h s c ⟨⟨τ.map Sigma.fst, ⟨i, τ, hτ, rfl⟩, hltM⟩,
        ⟨σ.map Sigma.fst, ⟨j, σ, hσ, rfl⟩, hltW⟩⟩
    · intro h s c ⟨⟨_, ⟨i, τ, hτ, rfl⟩, hltM⟩, ⟨_, ⟨j, σ, hσ, rfl⟩, hltW⟩⟩
      exact h s i c j ⟨⟨τ, hτ, hltM⟩, ⟨σ, hσ, hltW⟩⟩
  rw [hIRM, hIRW, hBP]
  tauto

private lemma take_filter_length_lt {α : Type*} (l : List α) (P : α → Bool) {k : ℕ}
    (hk : k < l.length) (hP : P l[k] = true) :
    ((l.take k).filter P).length < (l.filter P).length := by
  have hsplit : l = l.take k ++ l[k] :: l.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  conv_rhs => rw [hsplit]
  simp only [List.filter_append, List.filter_cons, hP, ↓reduceIte, List.length_append,
    List.length_cons]
  omega

private lemma take_filter_length_strictMono {α : Type*} (l : List α) (P : α → Bool) {k₁ k₂ : ℕ}
    (hk₁ : k₁ < k₂) (hk₂ : k₂ < l.length) (hP : P l[k₁] = true) :
    ((l.take k₁).filter P).length < ((l.take k₂).filter P).length := by
  have hk₁_lt : k₁ < l.length := hk₁.trans hk₂
  have hsplit : l.take k₂ =
      (l.take k₁ ++ [l[k₁]]) ++ (l.drop (k₁ + 1)).take (k₂ - (k₁ + 1)) := by
    rw [← List.take_succ_eq_append_getElem hk₁_lt, ← List.take_add, Nat.add_sub_of_le hk₁]
  conv_rhs => rw [hsplit]
  simp only [List.filter_append, List.filter_cons, List.filter_nil, hP, ↓reduceIte,
    List.length_append, List.length_singleton]
  omega

private lemma fin_val_eq_of_sigma_eq {α : Type*} {q : α → ℕ} {a₁ a₂ : α}
    {i₁ : Fin (q a₁)} {i₂ : Fin (q a₂)} (h : (⟨a₁, i₁⟩ : Σ a, Fin (q a)) = ⟨a₂, i₂⟩) :
    i₁.1 = i₂.1 := by
  cases h; rfl

private lemma eq_of_take_filter_eq {α β : Type*} [DecidableEq β] (l : List α) (f : α → β)
    {k₁ k₂ : Fin l.length} (hf : f l[k₁] = f l[k₂])
    (hlen : ((l.take k₁.1).filter (fun p ↦ decide (f p = f l[k₁]))).length =
      ((l.take k₂.1).filter (fun p ↦ decide (f p = f l[k₂]))).length) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
  · exfalso
    have hmono := take_filter_length_strictMono l
      (fun p ↦ decide (f p = f l[k₁])) hlt k₂.2 (by simp)
    rw [← hf] at hlen; omega
  · exact Fin.ext heq
  · exfalso
    have hmono := take_filter_length_strictMono l
      (fun p ↦ decide (f p = f l[k₂])) hgt k₁.2 (by simp)
    rw [hf] at hlen; omega

omit [DecidableEq C] in
private lemma filter_length_eq_partnersMultisetM_card (l : List (S × C)) (s₀ : S) :
    (l.filter (fun p : S × C ↦ decide (p.1 = s₀))).length =
      (partnersMultisetM (l : Multiset (S × C)) s₀).card := by
  rw [partnersMultisetM_def, Multiset.card_map, Multiset.filter_coe, Multiset.coe_card]

omit [DecidableEq S] in
private lemma filter_length_eq_partnersMultisetW_card (l : List (S × C)) (c₀ : C) :
    (l.filter (fun p : S × C ↦ decide (p.2 = c₀))).length =
      (partnersMultisetW (l : Multiset (S × C)) c₀).card := by
  rw [partnersMultisetW_def, Multiset.card_map, Multiset.filter_coe, Multiset.coe_card]

/-- Lift a multiset matching `μ` in `mkt` to `extendedBothMarket mkt` by assigning consecutive
replica indices along `μ.toList`. -/
noncomputable def mapToExtendedBothMarket (mkt : QuotaMarket S C) (μ : Multiset (S × C)) :
    Finset ((Σ s : S, Fin (mkt.quotaM s)) × (Σ c : C, Fin (mkt.quotaW c))) :=
  let l := μ.toList
  Finset.image
    (fun x ↦
      (⟨(l[x.1]).1, ⟨((l.take x.1.1).filter (fun p : S × C ↦ decide (p.1 = (l[x.1]).1))).length,
        (Finset.mem_filter.mp x.2).2.1⟩⟩,
       ⟨(l[x.1]).2, ⟨((l.take x.1.1).filter (fun p : S × C ↦ decide (p.2 = (l[x.1]).2))).length,
        (Finset.mem_filter.mp x.2).2.2⟩⟩))
    ((Finset.univ : Finset (Fin l.length)).filter fun k : Fin l.length ↦
      ((l.take k.1).filter (fun p : S × C ↦ decide (p.1 = (l[k]).1))).length <
        mkt.quotaM (l[k]).1 ∧
      ((l.take k.1).filter (fun p : S × C ↦ decide (p.2 = (l[k]).2))).length <
        mkt.quotaW (l[k]).2).attach

/-- Lifting any multiset `μ` via `mapToExtendedBothMarket` produces a feasible matching in
`extendedBothMarket mkt`. -/
theorem isFeasible_mapToExtendedBothMarket (mkt : QuotaMarket S C) (μ : Multiset (S × C)) :
    (extendedBothMarket mkt).IsFeasible (mapToExtendedBothMarket mkt μ) := by
  rw [QuotaMarket.isFeasible_def]
  refine ⟨fun si ↦ ?_, fun ci ↦ ?_⟩
  · rw [extendedBothMarket_quotaM, Finset.card_le_one]
    intro ci₁ h1 ci₂ h2
    rw [mem_partnersM, mapToExtendedBothMarket, Finset.mem_image] at h1 h2
    obtain ⟨⟨k₁, hk₁⟩, _, hp₁⟩ := h1
    obtain ⟨⟨k₂, hk₂⟩, _, hp₂⟩ := h2
    have hf12 := (Prod.mk.inj hp₁).1.trans (Prod.mk.inj hp₂).1.symm
    have hk_eq := eq_of_take_filter_eq μ.toList Prod.fst (congrArg Sigma.fst hf12)
      (fin_val_eq_of_sigma_eq hf12)
    subst hk_eq
    exact (Prod.mk.inj hp₁).2.symm.trans (Prod.mk.inj hp₂).2
  · rw [extendedBothMarket_quotaW, Finset.card_le_one]
    intro si₁ h1 si₂ h2
    rw [mem_partnersW, mapToExtendedBothMarket, Finset.mem_image] at h1 h2
    obtain ⟨⟨k₁, hk₁⟩, _, hp₁⟩ := h1
    obtain ⟨⟨k₂, hk₂⟩, _, hp₂⟩ := h2
    have hs12 := (Prod.mk.inj hp₁).2.trans (Prod.mk.inj hp₂).2.symm
    have hk_eq := eq_of_take_filter_eq μ.toList Prod.snd (congrArg Sigma.fst hs12)
      (fin_val_eq_of_sigma_eq hs12)
    subst hk_eq
    exact (Prod.mk.inj hp₁).1.symm.trans (Prod.mk.inj hp₂).1

/-- Projecting `mapToExtendedBothMarket mkt μ` recovers any feasible multiset matching `μ`. -/
@[simp] theorem mapFromExtendedBothMarket_mapToExtendedBothMarket {mkt : QuotaMarket S C}
    {μ : Multiset (S × C)} (hμ : mkt.IsFeasibleMultiset μ) :
    mapFromExtendedBothMarket (mapToExtendedBothMarket mkt μ) = μ := by
  have hcardM : ∀ s₀ : S,
      (μ.toList.filter (fun p : S × C ↦ decide (p.1 = s₀))).length =
        (partnersMultisetM μ s₀).card := fun s₀ ↦ by
    simpa [Multiset.coe_toList] using filter_length_eq_partnersMultisetM_card μ.toList s₀
  have hcardW : ∀ c₀ : C,
      (μ.toList.filter (fun p : S × C ↦ decide (p.2 = c₀))).length =
        (partnersMultisetW μ c₀).card := fun c₀ ↦ by
    simpa [Multiset.coe_toList] using filter_length_eq_partnersMultisetW_card μ.toList c₀
  let l := μ.toList
  have hM : ∀ k : Fin l.length,
      ((l.take k.1).filter (fun p : S × C ↦ decide (p.1 = (l[k]).1))).length <
        mkt.quotaM (l[k]).1 := fun k ↦
    (take_filter_length_lt l (fun p : S × C ↦ decide (p.1 = (l[k]).1)) k.2
      (by simp)).trans_le ((hcardM (l[k]).1) ▸ hμ.1 (l[k]).1)
  have hW : ∀ k : Fin l.length,
      ((l.take k.1).filter (fun p : S × C ↦ decide (p.2 = (l[k]).2))).length <
        mkt.quotaW (l[k]).2 := fun k ↦
    (take_filter_length_lt l (fun p : S × C ↦ decide (p.2 = (l[k]).2)) k.2
      (by simp)).trans_le ((hcardW (l[k]).2) ▸ hμ.2 (l[k]).2)
  let V := (Finset.univ : Finset (Fin l.length)).filter fun k : Fin l.length ↦
    ((l.take k.1).filter (fun p : S × C ↦ decide (p.1 = (l[k]).1))).length <
      mkt.quotaM (l[k]).1 ∧
    ((l.take k.1).filter (fun p : S × C ↦ decide (p.2 = (l[k]).2))).length <
      mkt.quotaW (l[k]).2
  have hV : V = Finset.univ := Finset.ext fun k ↦
    ⟨fun _ ↦ Finset.mem_univ k, fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hM k, hW k⟩⟩
  let g : {k // k ∈ V} → (Σ s : S, Fin (mkt.quotaM s)) × (Σ c : C, Fin (mkt.quotaW c)) :=
    fun x ↦
      (⟨(l[x.1]).1, ⟨((l.take x.1.1).filter (fun p : S × C ↦ decide (p.1 = (l[x.1]).1))).length,
        (Finset.mem_filter.mp x.2).2.1⟩⟩,
       ⟨(l[x.1]).2, ⟨((l.take x.1.1).filter (fun p : S × C ↦ decide (p.2 = (l[x.1]).2))).length,
        (Finset.mem_filter.mp x.2).2.2⟩⟩)
  have hinj : Set.InjOn g ↑V.attach := by
    intro ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ _ heq
    have hf12 := (Prod.mk.inj heq).1
    exact Subtype.ext (eq_of_take_filter_eq l Prod.fst (congrArg Sigma.fst hf12)
      (fin_val_eq_of_sigma_eq hf12))
  change ((Finset.image g V.attach).val.map fun p ↦ (p.1.1, p.2.1)) = μ
  rw [Finset.image_val_of_injOn hinj, Multiset.map_map]
  have hcomp : ((fun p : (Σ s : S, Fin (mkt.quotaM s)) × (Σ c : C, Fin (mkt.quotaW c)) ↦
      (p.1.1, p.2.1)) ∘ g) = fun x : {k // k ∈ V} ↦ l[x.1] := by
    funext ⟨k, _⟩; exact Prod.eta l[k]
  rw [hcomp]
  have hatt : (V.attach.val.map fun x : {k // k ∈ V} ↦ l[x.1]) =
      (V.val.map fun k : Fin l.length ↦ l[k]) := by
    conv_rhs => rw [← V.attach_map_val]
    rw [Finset.map_val, Multiset.map_map]
    rfl
  rw [hatt, hV, Fin.univ_def]
  change Multiset.map (fun k : Fin l.length ↦ l[k]) ↑(List.finRange l.length) = μ
  rw [Multiset.map_coe, ← List.ofFn_eq_map]
  simp only [Fin.getElem_fin, List.ofFn_getElem]
  exact Multiset.coe_toList μ

/-- A feasible multiset matching `μ` is multiset-stable in `mkt` if and only if its lift
`mapToExtendedBothMarket mkt μ` is stable in `extendedBothMarket mkt`. -/
theorem isStable_mapToExtendedBothMarket_iff {mkt : QuotaMarket S C}
    {μ : Multiset (S × C)} (hμ : mkt.IsFeasibleMultiset μ) :
    (extendedBothMarket mkt).IsStable (mapToExtendedBothMarket mkt μ) ↔
      mkt.IsStableMultiset μ := by
  have h := isStableMultiset_mapFromExtendedBothMarket_iff
    (isFeasible_mapToExtendedBothMarket mkt μ)
  rw [mapFromExtendedBothMarket_mapToExtendedBothMarket hμ] at h
  exact h.symm

/-- Every feasible multiset matching `μ` in `mkt` lifts to a feasible matching `μ_ext` in
`extendedBothMarket mkt` projecting onto `μ` and preserving stability. -/
theorem exists_lift_extendedBothMarket {mkt : QuotaMarket S C}
    {μ : Multiset (S × C)} (hμ : mkt.IsFeasibleMultiset μ) :
    ∃ μ_ext, (extendedBothMarket mkt).IsFeasible μ_ext ∧
      mapFromExtendedBothMarket μ_ext = μ ∧
      ((extendedBothMarket mkt).IsStable μ_ext ↔ mkt.IsStableMultiset μ) :=
  ⟨mapToExtendedBothMarket mkt μ, isFeasible_mapToExtendedBothMarket mkt μ,
    mapFromExtendedBothMarket_mapToExtendedBothMarket hμ,
    isStable_mapToExtendedBothMarket_iff hμ⟩

end ExtendedBothMaps

end ExtendedBothMarket

end PaperLib.MatchingMarket
