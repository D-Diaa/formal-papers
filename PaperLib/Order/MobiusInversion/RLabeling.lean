module

public import PaperLib.Order.MobiusInversion.MaximalChainBound
public import Mathlib.Data.Finset.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# R-Labelings and Björner's Möbius Theorem

This module develops ranked posets, edge labelings along maximal chains, maximal-chain splitting
and concatenation, $R$-labelings, and Björner's Möbius function theorem.

## Main declarations

- Ranked posets & chain sequences: `PosetChain.IsRankedBy`, `PosetChain.chainSeq`,
  `PosetChain.chainEdgeLabels`, `PosetChain.IsWeaklyIncreasingChain`,
  `PosetChain.IsStrictlyDecreasingChain`, `PosetChain.IsChainInjective`.
- $R$-labelings & chain decomposition: `PosetChain.IsRLabeling`, `PosetChain.fallingChainsIcc`,
  `PosetChain.risingChain`, `PosetChain.maximalChainFinsetsIcc_union`,
  `PosetChain.maximalChainFinsetsIcc_filter_le`, `PosetChain.maximalChainFinsetsIcc_filter_ge`,
  `PosetChain.split_maximalChain_at_rank`.
- Björner's Möbius theorem: `IncidenceAlgebra.signed_mu_eq_card_fallingChains`.
-/

public section

open Finset

/-! ### 1. Ranked posets and maximal chain sequences -/

namespace PosetChain

section Ranked

/-- A partial order `α` is *ranked* by `rk : α → ℕ` if every cover increases rank by `1`. -/
def IsRankedBy (α : Type*) [PartialOrder α] (rk : α → ℕ) : Prop :=
  ∀ ⦃a b : α⦄, a ⋖ b → rk b = rk a + 1

variable {α : Type*} [PartialOrder α]

/-- Unfolding characterization of `PosetChain.IsRankedBy`. -/
theorem isRankedBy_iff {rk : α → ℕ} :
    IsRankedBy α rk ↔ ∀ ⦃a b : α⦄, a ⋖ b → rk b = rk a + 1 := Iff.rfl

/-- In a locally finite ranked poset, `a < b` implies `rk a < rk b`. -/
theorem rk_lt_of_lt [LocallyFiniteOrder α] {rk : α → ℕ} (hrk : IsRankedBy α rk)
    {a b : α} (hab : a < b) : rk a < rk b := by
  classical
  induction hn : #(Icc a b) using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases hcov : a ⋖ b
    · rw [hrk hcov]; exact Nat.lt_succ_self _
    · obtain ⟨c, hac, hcb⟩ : ∃ c : α, a < c ∧ c < b :=
        by_contra fun h ↦ by push Not at h; exact hcov ⟨hab, h⟩
      have hle := hac.le.trans hcb.le
      exact (ih _ (hn ▸ card_lt_card (Icc_ssubset_Icc_right hle le_rfl hcb)) hac rfl).trans
        (ih _ (hn ▸ card_lt_card (Icc_ssubset_Icc_left hle hac le_rfl)) hcb rfl)

/-- In a locally finite ranked poset, `a ≤ b` implies `rk a ≤ rk b`. -/
theorem rk_le_of_le [LocallyFiniteOrder α] {rk : α → ℕ} (hrk : IsRankedBy α rk)
    {a b : α} (hab : a ≤ b) : rk a ≤ rk b :=
  hab.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun h ↦ (rk_lt_of_lt hrk h).le

/-- In a locally finite ranked poset, comparable elements of equal rank are equal. -/
theorem eq_of_le_of_rk_eq [LocallyFiniteOrder α] {rk : α → ℕ} (hrk : IsRankedBy α rk)
    {a b : α} (hab : a ≤ b) (heq : rk a = rk b) : a = b :=
  hab.eq_or_lt.elim id fun h ↦ ((rk_lt_of_lt hrk h).ne heq).elim

end Ranked

section ChainSeq

variable {α : Type*} [PartialOrder α]

/-- Canonical sorted sequence `Fin C.card → α` of a strict chain `C`. -/
noncomputable def chainSeq (C : Finset α) : Fin C.card → α := by
  classical exact if hC : IsChain (· < ·) (C : Set α) then
    let _ : LinearOrder ↥C := hC.linearOrder
    fun i ↦ ((Finset.univ : Finset ↥C).sort (· ≤ ·))[i.1]'(by simp [i.2])
  else fun i ↦ (Finset.card_pos.1 (Nat.zero_lt_of_lt i.2)).choose

/-- Low-level definitional equation for `PosetChain.chainSeq`; prefer `PosetChain.chainSeq_mem`
and `PosetChain.chainSeq_strictMono`. -/
theorem chainSeq_def (C : Finset α) :
    chainSeq C = (by classical exact if hC : IsChain (· < ·) (C : Set α) then
      let _ : LinearOrder ↥C := hC.linearOrder
      fun i ↦ ((Finset.univ : Finset ↥C).sort (· ≤ ·))[i.1]'(by simp [i.2])
    else fun i ↦ (Finset.card_pos.1 (Nat.zero_lt_of_lt i.2)).choose) := by rfl

/-- Every value of `PosetChain.chainSeq C` belongs to `C`. -/
@[simp]
theorem chainSeq_mem (C : Finset α) (i : Fin C.card) : chainSeq C i ∈ C := by
  classical
  rw [chainSeq_def]; split_ifs with hC
  · let _ : LinearOrder ↥C := hC.linearOrder
    exact (((Finset.univ : Finset ↥C).sort (· ≤ ·))[i.1]'(by simp [i.2])).2
  · exact (Finset.card_pos.1 (Nat.zero_lt_of_lt i.2)).choose_spec

/-- When `C` is a strict chain, `PosetChain.chainSeq C` is strictly monotone. -/
theorem chainSeq_strictMono {C : Finset α} (hC : IsChain (· < ·) (C : Set α)) :
    StrictMono (chainSeq C) := by
  classical
  intro i j hij; rw [chainSeq_def]; split_ifs
  let _ : LinearOrder ↥C := hC.linearOrder
  have hlt := ((Finset.univ : Finset ↥C).orderEmbOfFin (by simp)).strictMono hij
  simp only [Finset.orderEmbOfFin_apply, Fin.getElem_fin] at hlt
  exact lt_of_le_not_ge hlt.le hlt.not_ge

/-- When `C` is a strict chain, the image of `Finset.univ` under `chainSeq C` equals `C`. -/
@[simp]
theorem image_chainSeq_univ {C : Finset α} [DecidableEq α] (hC : IsChain (· < ·) (C : Set α)) :
    Finset.univ.image (chainSeq C) = C := by
  refine eq_of_subset_of_card_le (fun _ hx ↦ ?_) ?_
  · rcases mem_image.1 hx with ⟨i, _, rfl⟩; exact chainSeq_mem C i
  · rw [card_image_of_injective _ (chainSeq_strictMono hC).injective, card_univ, Fintype.card_fin]

/-- Any strictly monotone map `f : Fin k → α` with image `C` agrees with `chainSeq C`. -/
theorem chainSeq_eq_of_strictMono {C : Finset α} {k : ℕ} {f : Fin k → α}
    (hf : StrictMono f) (himg : ∀ x : α, x ∈ C ↔ ∃ i : Fin k, f i = x) :
    ∃ hk : C.card = k, ∀ i : Fin C.card, chainSeq C i = f (Fin.cast hk i) := by
  classical
  have hC : IsChain (· < ·) (C : Set α) := fun x hx y hy hne ↦ by
    rcases (himg x).1 hx with ⟨i, rfl⟩; rcases (himg y).1 hy with ⟨j, rfl⟩
    exact (lt_trichotomy i j).elim (fun h ↦ Or.inl (hf h))
      fun h ↦ h.elim (fun he ↦ (hne (congrArg f he)).elim) fun h ↦ Or.inr (hf h)
  have hk : C.card = k := by rw [show C = univ.image f from by ext x; simp [himg x],
    card_image_of_injective _ hf.injective, card_univ, Fintype.card_fin]
  refine ⟨hk, fun i ↦ ?_⟩; let _ : LinearOrder ↥C := hC.linearOrder
  have hval : f (Fin.cast hk i) = ((Finset.univ : Finset ↥C).orderEmbOfFin
      (by simp [hk]) (Fin.cast hk i)).1 := congrArg (fun g ↦ (g (Fin.cast hk i)).1)
    (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset ↥C)) (by simp [hk])
      (fun _ ↦ mem_univ _) (fun _ _ h ↦ lt_of_le_not_ge (hf h).le (hf h).not_ge :
        StrictMono fun j : Fin k ↦ (⟨f j, (himg _).2 ⟨j, rfl⟩⟩ : ↥C)))
  rw [hval, Finset.orderEmbOfFin_apply, chainSeq_def]; split_ifs; rfl

/-- Consecutive elements in `chainSeq C` of a maximal chain in `[a, b]` form a cover. -/
theorem chainSeq_covBy_succ_of_mem_maximalChainFinsetsIcc [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] {a b : α} {C : Finset α}
    (hC : C ∈ maximalChainFinsetsIcc a b) (i : ℕ) (hi : i + 1 < C.card) :
    chainSeq C ⟨i, by omega⟩ ⋖ chainSeq C ⟨i + 1, hi⟩ := by
  rcases mem_maximalChainFinsetsIcc.1 hC with ⟨hCstr, hCmax⟩
  rcases mem_strictChainFinsetsIcc.1 hCstr with ⟨hsub, hch, _, _⟩
  have hm := chainSeq_strictMono hch
  refine ⟨hm (Fin.lt_def.2 (Nat.lt_succ_self i)), fun z hz₁ hz₂ ↦ hCmax z (mem_Icc.2
    ⟨(mem_Icc.1 (hsub (chainSeq_mem C _))).1.trans hz₁.le, hz₂.le.trans (mem_Icc.1 (hsub
      (chainSeq_mem C _))).2⟩) (fun hzC ↦ by
    rcases mem_image.1 ((image_chainSeq_univ hch).symm ▸ hzC) with ⟨j, _, rfl⟩
    have h1 : i < j.1 := hm.lt_iff_lt.1 hz₁
    have h2 : j.1 < i + 1 := hm.lt_iff_lt.1 hz₂
    omega)
    (coe_insert z C ▸ hch.insert fun y hy _ ↦ by
      rcases mem_image.1 ((image_chainSeq_univ hch).symm ▸ hy) with ⟨j, _, rfl⟩
      exact (le_or_gt j.1 i).elim (fun h ↦ Or.inr (lt_of_le_of_lt (hm.monotone h) hz₁))
        fun h ↦ Or.inl (lt_of_lt_of_le hz₂ (hm.monotone h)))⟩

/-- First element of `chainSeq C` for `C ∈ strictChainFinsetsIcc a b` is `a`. -/
theorem chainSeq_zero_of_mem_strictChainFinsetsIcc [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] {a b : α} {C : Finset α}
    (hC : C ∈ strictChainFinsetsIcc a b) (h0 : 0 < C.card) : chainSeq C ⟨0, h0⟩ = a := by
  rcases mem_strictChainFinsetsIcc.1 hC with ⟨hsub, hch, haC, _⟩
  rcases mem_image.1 ((image_chainSeq_univ hch).symm ▸ haC) with ⟨j, _, hj⟩
  exact le_antisymm (hj ▸ (chainSeq_strictMono hch).monotone (Fin.le_def.2 (Nat.zero_le j.1)))
    (mem_Icc.1 (hsub (chainSeq_mem C _))).1

/-- Last element of `chainSeq C` for `C ∈ strictChainFinsetsIcc a b` is `b`. -/
theorem chainSeq_last_of_mem_strictChainFinsetsIcc [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] {a b : α} {C : Finset α}
    (hC : C ∈ strictChainFinsetsIcc a b) (h0 : 0 < C.card) :
    chainSeq C ⟨C.card - 1, Nat.sub_lt h0 Nat.zero_lt_one⟩ = b := by
  rcases mem_strictChainFinsetsIcc.1 hC with ⟨hsub, hch, _, hbC⟩
  rcases mem_image.1 ((image_chainSeq_univ hch).symm ▸ hbC) with ⟨j, _, hj⟩
  exact le_antisymm (mem_Icc.1 (hsub (chainSeq_mem C _))).2
    (hj ▸ (chainSeq_strictMono hch).monotone (Fin.le_def.2 (Nat.le_sub_one_of_lt j.2)))

/-- Rank formula along any maximal chain in `[a, b]` of a ranked poset. -/
theorem rk_chainSeq_of_mem_maximalChainFinsetsIcc [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] {rk : α → ℕ} (hrk : IsRankedBy α rk)
    {a b : α} {C : Finset α} (hC : C ∈ maximalChainFinsetsIcc a b) (i : Fin C.card) :
    rk (chainSeq C i) = rk a + i.1 := by
  suffices h : ∀ m (hm : m < C.card), rk (chainSeq C ⟨m, hm⟩) = rk a + m from h i.1 i.2
  intro m; induction m with
  | zero => intro hm; rw [chainSeq_zero_of_mem_strictChainFinsetsIcc
      (mem_maximalChainFinsetsIcc.1 hC).1 hm, add_zero]
  | succ m ih => intro hm; rw [hrk (chainSeq_covBy_succ_of_mem_maximalChainFinsetsIcc hC m hm),
      ih (by omega), add_assoc]

/-- Every maximal chain in `[a, b]` of a ranked poset has cardinality `rk b - rk a + 1`. -/
theorem card_eq_rk_sub_add_one_of_mem_maximalChainFinsetsIcc [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] {rk : α → ℕ} (hrk : IsRankedBy α rk)
    {a b : α} {C : Finset α} (hC : C ∈ maximalChainFinsetsIcc a b) :
    C.card = rk b - rk a + 1 := by
  have hCstr := (mem_maximalChainFinsetsIcc.1 hC).1
  have hpos := card_pos_of_mem_strictChainFinsetsIcc hCstr
  have hrk_last := rk_chainSeq_of_mem_maximalChainFinsetsIcc hrk hC
    ⟨C.card - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  rw [chainSeq_last_of_mem_strictChainFinsetsIcc hCstr hpos] at hrk_last; dsimp at hrk_last; omega

/-- Position of an element `z ∈ M` inside `PosetChain.chainSeq M`. -/
theorem chainSeq_rk_sub [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] {rk : α → ℕ}
    (hrk : IsRankedBy α rk) {a b z : α} {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b)
    (hz : z ∈ M) : ∃ hk : rk z - rk a < M.card, chainSeq M ⟨rk z - rk a, hk⟩ = z := by
  have hsub := (mem_strictChainFinsetsIcc.1 (mem_maximalChainFinsetsIcc.1 hM).1).1
  have hch := (mem_strictChainFinsetsIcc.1 (mem_maximalChainFinsetsIcc.1 hM).1).2.1
  have := rk_le_of_le hrk (mem_Icc.1 (hsub hz)).1
  rcases mem_image.1 ((image_chainSeq_univ hch).symm ▸ hz) with ⟨j, _, hj⟩
  have hrk_j := rk_chainSeq_of_mem_maximalChainFinsetsIcc hrk hM j; rw [hj] at hrk_j
  exact ⟨by omega, by rw [← (Fin.ext (by dsimp; omega) : j = ⟨rk z - rk a, _⟩), hj]⟩

/-- Edge-label sequence `Fin (rk b - rk a) → β` along a chain `C`. -/
noncomputable def chainEdgeLabels {β : Type*} (rk : α → ℕ) (lam : α → α → β)
    (a b : α) (C : Finset α) : Fin (rk b - rk a) → β :=
  fun i ↦ if h : i.1 + 1 < C.card then
    lam (chainSeq C ⟨i.1, by omega⟩) (chainSeq C ⟨i.1 + 1, h⟩) else lam a b

/-- Low-level definitional equation for `PosetChain.chainEdgeLabels`; prefer
`PosetChain.chainEdgeLabels_apply_of_mem_maximalChainFinsetsIcc`. -/
theorem chainEdgeLabels_def {β : Type*} (rk : α → ℕ) (lam : α → α → β) (a b : α) (C : Finset α) :
    chainEdgeLabels rk lam a b C = fun i ↦ if h : i.1 + 1 < C.card then
      lam (chainSeq C ⟨i.1, by omega⟩) (chainSeq C ⟨i.1 + 1, h⟩) else lam a b := by rfl

/-- Evaluation of `PosetChain.chainEdgeLabels` on a maximal chain of a ranked poset. -/
theorem chainEdgeLabels_apply_of_mem_maximalChainFinsetsIcc {β : Type*}
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    {rk : α → ℕ} (hrk : IsRankedBy α rk) (lam : α → α → β) {a b : α} {C : Finset α}
    (hC : C ∈ maximalChainFinsetsIcc a b) (i : Fin (rk b - rk a)) :
    chainEdgeLabels rk lam a b C i = lam
      (chainSeq C ⟨i.1, by
        have := card_eq_rk_sub_add_one_of_mem_maximalChainFinsetsIcc hrk hC; omega⟩)
      (chainSeq C ⟨i.1 + 1, by
        have := card_eq_rk_sub_add_one_of_mem_maximalChainFinsetsIcc hrk hC; omega⟩) := by
  have := card_eq_rk_sub_add_one_of_mem_maximalChainFinsetsIcc hrk hC
  rw [chainEdgeLabels_def]; dsimp; split_ifs <;> first | rfl | omega

end ChainSeq

section Helpers
variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
private lemma maxStrict {a b : α} {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) :
    M ∈ strictChainFinsetsIcc a b := (mem_maximalChainFinsetsIcc.1 hM).1

private lemma maxSub {a b : α} {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) :
    M ⊆ Icc a b := (mem_strictChainFinsetsIcc.1 (maxStrict hM)).1

private lemma maxChain {a b : α} {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) :
    IsChain (· < ·) (M : Set α) := (mem_strictChainFinsetsIcc.1 (maxStrict hM)).2.1

private lemma maxLeft {a b : α} {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) :
    a ∈ M := (mem_strictChainFinsetsIcc.1 (maxStrict hM)).2.2.1

private lemma maxRight {a b : α} {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) :
    b ∈ M := (mem_strictChainFinsetsIcc.1 (maxStrict hM)).2.2.2

private lemma maxCard {rk : α → ℕ} (hrk : IsRankedBy α rk) {a b : α} {M : Finset α}
    (hM : M ∈ maximalChainFinsetsIcc a b) : M.card = rk b - rk a + 1 :=
  card_eq_rk_sub_add_one_of_mem_maximalChainFinsetsIcc hrk hM

private lemma maxLbl {β : Type*} {rk : α → ℕ} (hrk : IsRankedBy α rk) (lam : α → α → β)
    {a b : α} {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) (i : Fin (rk b - rk a)) :
    chainEdgeLabels rk lam a b M i = lam (chainSeq M ⟨i.1, by have := maxCard hrk hM; omega⟩)
      (chainSeq M ⟨i.1 + 1, by have := maxCard hrk hM; omega⟩) :=
  chainEdgeLabels_apply_of_mem_maximalChainFinsetsIcc hrk lam hM i
end Helpers

section EdgePredicates

variable {α β : Type*} [PartialOrder α]

private lemma mem_maximalChainFinsetsIcc_dec [LocallyFiniteOrder α]
    (d₁ d₂ : DecidableEq α) (l₁ l₂ : DecidableLT α) {a b : α} {C : Finset α} :
    C ∈ @maximalChainFinsetsIcc α _ _ d₁ l₁ a b ↔
      C ∈ @maximalChainFinsetsIcc α _ _ d₂ l₂ a b := by
  cases Subsingleton.elim d₁ d₂; cases Subsingleton.elim l₁ l₂; rfl

/-- A set `C` is *weakly increasing* for `lam` if consecutive triples have `lam x y ≤ lam y z`. -/
def IsWeaklyIncreasingChain [LE β] (lam : α → α → β) (C : Finset α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x < y → y < z →
    (∀ u ∈ C, ¬ (x < u ∧ u < y)) → (∀ v ∈ C, ¬ (y < v ∧ v < z)) → lam x y ≤ lam y z

/-- Unfolding characterization of `PosetChain.IsWeaklyIncreasingChain`. -/
theorem isWeaklyIncreasingChain_iff [LE β] {lam : α → α → β} {C : Finset α} :
    IsWeaklyIncreasingChain lam C ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x < y → y < z →
        (∀ u ∈ C, ¬ (x < u ∧ u < y)) → (∀ v ∈ C, ¬ (y < v ∧ v < z)) → lam x y ≤ lam y z :=
  Iff.rfl

/-- A set `C` is *strictly decreasing* for `lam` if consecutive triples have
`lam y z < lam x y`. -/
def IsStrictlyDecreasingChain [LT β] (lam : α → α → β) (C : Finset α) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x < y → y < z →
    (∀ u ∈ C, ¬ (x < u ∧ u < y)) → (∀ v ∈ C, ¬ (y < v ∧ v < z)) → lam y z < lam x y

/-- Unfolding characterization of `PosetChain.IsStrictlyDecreasingChain`. -/
theorem isStrictlyDecreasingChain_iff [LT β] {lam : α → α → β} {C : Finset α} :
    IsStrictlyDecreasingChain lam C ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x < y → y < z →
        (∀ u ∈ C, ¬ (x < u ∧ u < y)) → (∀ v ∈ C, ¬ (y < v ∧ v < z)) → lam y z < lam x y :=
  Iff.rfl

/-- `lam` is *chain-injective* on `[bot, top]` if edges along any maximal chain are distinct. -/
def IsChainInjective [LocallyFiniteOrder α] (lam : α → α → β) (bot top : α) : Prop :=
  let _ := Classical.decEq α; let _ := Classical.decRel (α := α) (· < ·)
  ∀ M ∈ maximalChainFinsetsIcc bot top, ∀ x₁ y₁ x₂ y₂, x₁ ∈ M → y₁ ∈ M → x₂ ∈ M → y₂ ∈ M →
    x₁ ⋖ y₁ → x₂ ⋖ y₂ → lam x₁ y₁ = lam x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂

/-- Unfolding characterization of `PosetChain.IsChainInjective`. -/
theorem isChainInjective_iff [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    {lam : α → α → β} {bot top : α} :
    IsChainInjective lam bot top ↔
      ∀ M ∈ maximalChainFinsetsIcc bot top, ∀ x₁ y₁ x₂ y₂, x₁ ∈ M → y₁ ∈ M → x₂ ∈ M → y₂ ∈ M →
        x₁ ⋖ y₁ → x₂ ⋖ y₂ → lam x₁ y₁ = lam x₂ y₂ → x₁ = x₂ ∧ y₁ = y₂ :=
  forall_congr' fun _ ↦ imp_congr (mem_maximalChainFinsetsIcc_dec _ _ _ _) Iff.rfl

private lemma consecutive_chainSeq_iff {C : Finset α} (hC : IsChain (· < ·) (C : Set α))
    {x y : α} (hx : x ∈ C) (hy : y ∈ C) :
    (x < y ∧ ∀ u ∈ C, ¬ (x < u ∧ u < y)) ↔ ∃ (i : ℕ) (h : i + 1 < C.card),
      x = chainSeq C ⟨i, by omega⟩ ∧ y = chainSeq C ⟨i + 1, h⟩ := by
  classical
  have hm := chainSeq_strictMono hC; have himg := (image_chainSeq_univ hC).symm
  refine ⟨fun ⟨hxy, hno⟩ ↦ ?_, fun ⟨i, _, ex, ey⟩ ↦ ex ▸ ey ▸ ⟨hm (Fin.lt_def.2
    (Nat.lt_succ_self i)), fun u hu ⟨h1, h2⟩ ↦ by
      rcases mem_image.1 (himg ▸ hu) with ⟨j, _, rfl⟩
      have h1' : i < j.1 := hm.lt_iff_lt.1 h1
      have h2' : j.1 < i + 1 := hm.lt_iff_lt.1 h2
      omega⟩⟩
  rcases mem_image.1 (himg ▸ hx) with ⟨i, _, rfl⟩
  rcases mem_image.1 (himg ▸ hy) with ⟨j, _, rfl⟩
  have hij : i.1 < j.1 := hm.lt_iff_lt.1 hxy
  have hs : j.1 = i.1 + 1 := by_contra fun _ ↦ hno (chainSeq C ⟨i.1 + 1, by omega⟩)
    (chainSeq_mem C _) ⟨hm (Fin.lt_def.2 (Nat.lt_succ_self _)),
      hm (Fin.lt_def.2 (show i.1 + 1 < j.1 by omega))⟩
  exact ⟨i.1, hs ▸ j.2, rfl, congrArg (chainSeq C) (Fin.ext hs)⟩

private lemma chain_step_rel_iff {C : Finset α} (hC : IsChain (· < ·) (C : Set α))
    (r : α → α → α → α → Prop) :
    (∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x < y → y < z →
        (∀ u ∈ C, ¬ (x < u ∧ u < y)) → (∀ v ∈ C, ¬ (y < v ∧ v < z)) → r x y y z) ↔
      ∀ (i : ℕ) (h : i + 2 < C.card), r (chainSeq C ⟨i, by omega⟩) (chainSeq C ⟨i + 1, by omega⟩)
        (chainSeq C ⟨i + 1, by omega⟩) (chainSeq C ⟨i + 2, h⟩) := by
  refine ⟨fun h i hi ↦ ?_, fun h x hx y hy z hz hxy hyz hnx hny ↦ ?_⟩
  · have h1 := (consecutive_chainSeq_iff hC (chainSeq_mem C _) (chainSeq_mem C _)).2
      ⟨i, by omega, rfl, rfl⟩
    have h2 := (consecutive_chainSeq_iff hC (chainSeq_mem C _) (chainSeq_mem C _)).2
      ⟨i + 1, hi, rfl, rfl⟩
    exact h _ (chainSeq_mem C _) _ (chainSeq_mem C _) _ (chainSeq_mem C _) h1.1 h2.1 h1.2 h2.2
  · obtain ⟨i, _, rfl, rfl⟩ := (consecutive_chainSeq_iff hC hx hy).1 ⟨hxy, hnx⟩
    obtain ⟨j, hj1, heq, rfl⟩ := (consecutive_chainSeq_iff hC hy hz).1 ⟨hyz, hny⟩
    have hij : j = i + 1 := by
      simpa [Fin.ext_iff] using ((chainSeq_strictMono hC).injective heq).symm
    subst hij; exact h i hj1

/-- Chain-sequence characterization of `PosetChain.IsWeaklyIncreasingChain`. -/
theorem isWeaklyIncreasingChain_iff_chainSeq [LE β] {lam : α → α → β} {C : Finset α}
    (hC : IsChain (· < ·) (C : Set α)) :
    IsWeaklyIncreasingChain lam C ↔
      ∀ (i : ℕ) (h : i + 2 < C.card),
        lam (chainSeq C ⟨i, by omega⟩) (chainSeq C ⟨i + 1, by omega⟩) ≤
          lam (chainSeq C ⟨i + 1, by omega⟩) (chainSeq C ⟨i + 2, h⟩) :=
  chain_step_rel_iff hC (fun x y u v ↦ lam x y ≤ lam u v)

/-- Chain-sequence characterization of `PosetChain.IsStrictlyDecreasingChain`. -/
theorem isStrictlyDecreasingChain_iff_chainSeq [LT β] {lam : α → α → β} {C : Finset α}
    (hC : IsChain (· < ·) (C : Set α)) :
    IsStrictlyDecreasingChain lam C ↔
      ∀ (i : ℕ) (h : i + 2 < C.card),
        lam (chainSeq C ⟨i + 1, by omega⟩) (chainSeq C ⟨i + 2, h⟩) <
          lam (chainSeq C ⟨i, by omega⟩) (chainSeq C ⟨i + 1, by omega⟩) :=
  chain_step_rel_iff hC (fun x y u v ↦ lam u v < lam x y)

private lemma fin_rel_of_succ {n : ℕ} {r : β → β → Prop}
    (htrans : ∀ ⦃x y z : β⦄, r x y → r y z → r x z) (f : Fin n → β)
    (hf : ∀ (i : ℕ) (h : i + 1 < n), r (f ⟨i, by omega⟩) (f ⟨i + 1, h⟩))
    {i j : Fin n} (hij : i < j) : r (f i) (f j) := by
  have hs (d : ℕ) : ∀ a b (ha : a < n) (hb : b < n),
      b = a + d + 1 → r (f ⟨a, ha⟩) (f ⟨b, hb⟩) := by
    induction d with
    | zero =>
      intro a b ha hb h; subst h; exact hf a hb
    | succ d ih =>
      intro a b ha hb h; subst h
      exact htrans (ih a (a + d + 1) ha (by omega) rfl) (hf (a + d + 1) hb)
  have hlt : i.1 < j.1 := hij; exact hs (j.1 - i.1 - 1) i.1 j.1 i.2 j.2 (by omega)

private lemma chainEdgeLabels_rel_iff [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α]
    {rk : α → ℕ} (hrk : IsRankedBy α rk) (lam : α → α → β) {a b : α} {C : Finset α}
    (hC : C ∈ maximalChainFinsetsIcc a b) (r : β → β → Prop)
    (htrans : ∀ ⦃x y z : β⦄, r x y → r y z → r x z) :
    (∀ (i : ℕ) (h : i + 2 < C.card), r (lam (chainSeq C ⟨i, by omega⟩)
        (chainSeq C ⟨i + 1, by omega⟩)) (lam (chainSeq C ⟨i + 1, by omega⟩)
        (chainSeq C ⟨i + 2, h⟩))) ↔
      ∀ ⦃i j : Fin (rk b - rk a)⦄, i < j →
        r (chainEdgeLabels rk lam a b C i) (chainEdgeLabels rk lam a b C j) := by
  have hc := maxCard hrk hC
  refine ⟨fun h _ _ hij ↦ fin_rel_of_succ htrans _ (fun k hk ↦ ?_) hij, fun h i hi ↦ ?_⟩
  · rw [maxLbl hrk lam hC ⟨k, by omega⟩, maxLbl hrk lam hC ⟨k + 1, hk⟩]; exact h k (by omega)
  · have h1 := @h ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Fin.lt_def.2 (Nat.lt_succ_self i))
    rwa [maxLbl hrk lam hC, maxLbl hrk lam hC] at h1

/-- `IsWeaklyIncreasingChain` on a maximal chain equals monotonicity of `chainEdgeLabels`. -/
theorem isWeaklyIncreasingChain_iff_monotone_chainEdgeLabels [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] [Preorder β] {rk : α → ℕ} (hrk : IsRankedBy α rk)
    {lam : α → α → β} {a b : α} {C : Finset α} (hC : C ∈ maximalChainFinsetsIcc a b) :
    IsWeaklyIncreasingChain lam C ↔ Monotone (chainEdgeLabels rk lam a b C) := by
  rw [isWeaklyIncreasingChain_iff_chainSeq (maxChain hC),
    chainEdgeLabels_rel_iff hrk lam hC (· ≤ ·) (fun _ _ _ ↦ le_trans), monotone_iff_forall_lt]

/-- `IsStrictlyDecreasingChain` on a maximal chain equals strict antitonicity of
`chainEdgeLabels`. -/
theorem isStrictlyDecreasingChain_iff_strictAnti_chainEdgeLabels [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] [Preorder β] {rk : α → ℕ} (hrk : IsRankedBy α rk)
    {lam : α → α → β} {a b : α} {C : Finset α} (hC : C ∈ maximalChainFinsetsIcc a b) :
    IsStrictlyDecreasingChain lam C ↔ StrictAnti (chainEdgeLabels rk lam a b C) := by
  rw [isStrictlyDecreasingChain_iff_chainSeq (maxChain hC),
    chainEdgeLabels_rel_iff hrk lam hC (fun x y ↦ y < x) (fun _ _ _ h1 h2 ↦ h2.trans h1)]; rfl

/-- `IsChainInjective` equals injectivity of `chainEdgeLabels` along every maximal chain. -/
theorem isChainInjective_iff_injective_chainEdgeLabels [LocallyFiniteOrder α]
    [DecidableEq α] [DecidableLT α] {rk : α → ℕ} (hrk : IsRankedBy α rk)
    {lam : α → α → β} {bot top : α} :
    IsChainInjective lam bot top ↔
      ∀ M ∈ maximalChainFinsetsIcc bot top,
        Function.Injective (chainEdgeLabels rk lam bot top M) := by
  rw [isChainInjective_iff]
  refine ⟨fun h M hM i j heq ↦ ?_, fun h M hM x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hc₁ hc₂ heq ↦ ?_⟩
  · rw [maxLbl hrk lam hM i, maxLbl hrk lam hM j] at heq; have := maxCard hrk hM
    have ⟨hxy, _⟩ := h M hM _ _ _ _ (chainSeq_mem M _) (chainSeq_mem M _) (chainSeq_mem M _)
      (chainSeq_mem M _) (chainSeq_covBy_succ_of_mem_maximalChainFinsetsIcc hM i.1 (by omega))
      (chainSeq_covBy_succ_of_mem_maximalChainFinsetsIcc hM j.1 (by omega)) heq
    exact Fin.ext (by simpa [Fin.ext_iff] using (chainSeq_strictMono (maxChain hM)).injective hxy)
  · have hch := maxChain hM; have := maxCard hrk hM
    obtain ⟨i, _, rfl, rfl⟩ :=
      (consecutive_chainSeq_iff hch hx₁ hy₁).1 ⟨hc₁.lt, fun _ _ ⟨h1, h2⟩ ↦ hc₁.2 h1 h2⟩
    obtain ⟨j, _, rfl, rfl⟩ :=
      (consecutive_chainSeq_iff hch hx₂ hy₂).1 ⟨hc₂.lt, fun _ _ ⟨h1, h2⟩ ↦ hc₂.2 h1 h2⟩
    have hij : i = j := by
      simpa [Fin.ext_iff] using @h M hM ⟨i, by omega⟩ ⟨j, by omega⟩
        (by rw [maxLbl hrk lam hM, maxLbl hrk lam hM]; exact heq)
    exact ⟨congrArg (chainSeq M) (Fin.ext hij),
      congrArg (chainSeq M) (Fin.ext (show i + 1 = j + 1 by omega))⟩

end EdgePredicates

/-! ### 2. R-labelings, chain splitting, and Björner's Möbius theorem -/

section RLabeling

variable {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α]

/-- An edge labeling `lam : α → α → β` is an *$R$-labeling* if every interval `[a, b]`
(`a ≤ b`) admits a unique weakly increasing maximal chain. -/
def IsRLabeling [LinearOrder β] (lam : α → α → β) : Prop :=
  let _ := Classical.decEq α; let _ := Classical.decRel (α := α) (· < ·)
  ∀ ⦃a b : α⦄, a ≤ b →
    ∃! C : Finset α, C ∈ maximalChainFinsetsIcc a b ∧ IsWeaklyIncreasingChain lam C

/-- Unfolding characterization of `PosetChain.IsRLabeling`. -/
theorem isRLabeling_iff [DecidableEq α] [DecidableLT α] [LinearOrder β] {lam : α → α → β} :
    IsRLabeling lam ↔
      ∀ ⦃a b : α⦄, a ≤ b →
        ∃! C : Finset α, C ∈ maximalChainFinsetsIcc a b ∧ IsWeaklyIncreasingChain lam C :=
  forall₃_congr fun _ _ _ ↦ existsUnique_congr fun _ ↦
    and_congr_left' (mem_maximalChainFinsetsIcc_dec _ _ _ _)

/-- The finite set of falling (strictly decreasing) maximal chains in `[a, b]`. -/
noncomputable def fallingChainsIcc [DecidableEq α] [DecidableLT α] [LT β] (lam : α → α → β)
    (a b : α) : Finset (Finset α) :=
  let _ := Classical.decPred (IsStrictlyDecreasingChain lam)
  (maximalChainFinsetsIcc a b).filter (IsStrictlyDecreasingChain lam)

/-- Low-level definitional expansion of `PosetChain.fallingChainsIcc`; prefer
`PosetChain.mem_fallingChainsIcc`. -/
theorem fallingChainsIcc_def [DecidableEq α] [DecidableLT α] [LT β] (lam : α → α → β)
    (a b : α) : fallingChainsIcc lam a b =
      let _ := Classical.decPred (IsStrictlyDecreasingChain lam)
      (maximalChainFinsetsIcc a b).filter (IsStrictlyDecreasingChain lam) := by rfl

/-- Membership characterization for `PosetChain.fallingChainsIcc`. -/
@[simp, grind =]
theorem mem_fallingChainsIcc [DecidableEq α] [DecidableLT α] [LT β] {lam : α → α → β}
    {a b : α} {C : Finset α} :
    C ∈ fallingChainsIcc lam a b ↔
      C ∈ maximalChainFinsetsIcc a b ∧ IsStrictlyDecreasingChain lam C := by
  classical rw [fallingChainsIcc_def, mem_filter]

/-- On a singleton interval `[a, a]`, the unique falling maximal chain is `{a}`. -/
@[simp]
theorem fallingChainsIcc_self [DecidableEq α] [DecidableLT α] [LT β] (lam : α → α → β) (a : α) :
    fallingChainsIcc lam a a = {{a}} := by
  ext C; simp only [mem_fallingChainsIcc, maximalChainFinsetsIcc_self, mem_singleton]
  refine ⟨And.left, ?_⟩; rintro rfl; refine ⟨rfl, fun x hx y hy _ _ hxy _ _ _ ↦ ?_⟩
  simp only [mem_singleton] at hx hy; subst hx hy; exact (lt_irrefl _ hxy).elim

/-- Whenever `a ⋖ b`, the unique maximal chain `{a, b}` is falling. -/
theorem fallingChainsIcc_of_covBy [DecidableEq α] [DecidableLT α] [LT β] (lam : α → α → β)
    {a b : α} (h : a ⋖ b) : fallingChainsIcc lam a b = {{a, b}} := by
  ext C; simp only [mem_fallingChainsIcc, maximalChainFinsetsIcc_of_covBy h, mem_singleton]
  refine ⟨And.left, ?_⟩; rintro rfl; refine ⟨rfl, fun x hx y hy z hz hxy hyz _ _ ↦ ?_⟩
  simp only [mem_insert, mem_singleton] at hx hy hz
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    exact (lt_irrefl _ (by first | exact hxy | exact hyz | exact hxy.trans hyz)).elim

/-- The unique weakly increasing maximal chain in `[a, b]` for an $R$-labeling `lam`. -/
noncomputable def risingChain [DecidableEq α] [DecidableLT α] [LinearOrder β]
    {lam : α → α → β} (hlam : IsRLabeling lam) {a b : α} (hab : a ≤ b) : Finset α := by
  classical exact ((isRLabeling_iff.1 hlam hab).exists).choose

/-- Low-level definitional equation for `PosetChain.risingChain`; prefer
`PosetChain.risingChain_mem` and `PosetChain.risingChain_isWeaklyIncreasing`. -/
theorem risingChain_def [DecidableEq α] [DecidableLT α] [LinearOrder β]
    {lam : α → α → β} (hlam : IsRLabeling lam) {a b : α} (hab : a ≤ b) :
    risingChain hlam hab =
      (by classical exact ((isRLabeling_iff.1 hlam hab).exists).choose) := by rfl

/-- `PosetChain.risingChain` is a maximal chain in `[a, b]`. -/
theorem risingChain_mem [DecidableEq α] [DecidableLT α] [LinearOrder β]
    {lam : α → α → β} (hlam : IsRLabeling lam) {a b : α} (hab : a ≤ b) :
    risingChain hlam hab ∈ maximalChainFinsetsIcc a b := by
  classical exact (((isRLabeling_iff.1 hlam hab).exists).choose_spec).1

/-- `PosetChain.risingChain` is weakly increasing for `lam`. -/
theorem risingChain_isWeaklyIncreasing [DecidableEq α] [DecidableLT α] [LinearOrder β]
    {lam : α → α → β} (hlam : IsRLabeling lam) {a b : α} (hab : a ≤ b) :
    IsWeaklyIncreasingChain lam (risingChain hlam hab) := by
  classical exact (((isRLabeling_iff.1 hlam hab).exists).choose_spec).2

private lemma sum_cut_alt_sign_eq_ite [LinearOrder β] (n : ℕ) (l : Fin (n + 1) → β) :
    ∑ k : Fin (n + 1), (if (∀ j : Fin n, j.1 + 1 < k.1 → l j.succ < l j.castSucc) ∧
        (∀ j : Fin n, k.1 ≤ j.1 → l j.castSucc ≤ l j.succ)
      then (-1 : ℤ) ^ (n - k.1) else 0) =
      if (∀ j : Fin n, l j.succ < l j.castSucc) then 1 else 0 := by
  by_cases hfall : ∀ j : Fin n, l j.succ < l j.castSucc
  · rw [ite_eq_left_iff.2 fun h ↦ (h hfall).elim, ← sum_filter, show (univ.filter fun k :
        Fin (n + 1) ↦ (∀ j : Fin n, j.1 + 1 < k.1 → l j.succ < l j.castSucc) ∧
        (∀ j : Fin n, k.1 ≤ j.1 → l j.castSucc ≤ l j.succ)) = {⟨n, Nat.lt_succ_self n⟩} from by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun ⟨_, hr⟩ ↦ Fin.ext (by_contra fun hne ↦ by
        dsimp at hne
        have hk_lt : k.1 < n := by have := k.2; omega
        exact (hr ⟨k.1, hk_lt⟩ le_rfl).not_gt (hfall ⟨k.1, hk_lt⟩)),
        fun h ↦ h ▸ ⟨fun j _ ↦ hfall j, fun j hj ↦ by dsimp at hj; omega⟩⟩]; simp
  · rw [ite_eq_right_iff.2 fun h ↦ (hfall h).elim]; push Not at hfall
    let B := (univ : Finset (Fin n)).filter fun j ↦ l j.castSucc ≤ l j.succ
    have hB : B.Nonempty := hfall.imp fun j h ↦ mem_filter.2 ⟨mem_univ _, h⟩
    let j₀ := B.min' hB; have := j₀.2; have hj₀ := (mem_filter.1 (B.min'_mem hB)).2
    have hmin : ∀ j : Fin n, j.1 < j₀.1 → l j.succ < l j.castSucc := fun j hj ↦ by_contra fun
      h ↦ (Fin.le_def.1 (B.min'_le j (mem_filter.2 ⟨mem_univ _, not_lt.1 h⟩))).not_gt hj
    by_cases htail : ∀ j : Fin n, j₀.1 ≤ j.1 → l j.castSucc ≤ l j.succ
    · rw [← sum_filter, show (univ.filter fun k : Fin (n + 1) ↦
          (∀ j : Fin n, j.1 + 1 < k.1 → l j.succ < l j.castSucc) ∧
          (∀ j : Fin n, k.1 ≤ j.1 → l j.castSucc ≤ l j.succ)) =
          {⟨j₀.1, by omega⟩, ⟨j₀.1 + 1, by omega⟩} from by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
        · have : j₀.1 ≤ k.1 := by_contra fun hk ↦
            (hmin ⟨k.1, by omega⟩ (by dsimp; omega)).not_ge (h2 ⟨k.1, by omega⟩ le_rfl)
          have : k.1 ≤ j₀.1 + 1 := by_contra fun hk ↦ (h1 j₀ (by omega)).not_ge hj₀
          exact (show k.1 = j₀.1 ∨ k.1 = j₀.1 + 1 by omega).imp Fin.ext Fin.ext
        · rintro (rfl | rfl) <;> exact ⟨fun j hj ↦ hmin j (by dsimp at hj; omega),
            fun j hj ↦ htail j (by dsimp at hj; omega)⟩]
      rw [sum_pair (by simp [Fin.ext_iff]), show n - j₀.1 = n - (j₀.1 + 1) + 1 by omega, pow_succ]
      ring
    · push Not at htail; obtain ⟨j₁, hj₁_ge, hj₁_lt⟩ := htail
      exact sum_eq_zero fun k _ ↦ ite_eq_right_iff.2 fun ⟨h1, h2⟩ ↦ (le_or_gt k.1 j₁.1).elim
        (fun hk ↦ (hj₁_lt.not_ge (h2 j₁ hk)).elim) fun hk ↦ (hj₁_ge.eq_or_lt.elim
          (fun h ↦ hj₁_lt.not_ge ((Fin.ext h : j₀ = j₁) ▸ hj₀))
          fun _ ↦ hj₀.not_gt (h1 j₀ (by omega))).elim

section ChainDecomposition
variable [DecidableEq α] [DecidableLT α]

/-- Concatenation of maximal chains in `[a, z]` and `[z, b]` is a maximal chain in `[a, b]`. -/
theorem maximalChainFinsetsIcc_union {a z b : α} (haz : a ≤ z) (hzb : z ≤ b)
    {C₁ C₂ : Finset α} (hC₁ : C₁ ∈ maximalChainFinsetsIcc a z)
    (hC₂ : C₂ ∈ maximalChainFinsetsIcc z b) : C₁ ∪ C₂ ∈ maximalChainFinsetsIcc a b := by
  have h1s := maxSub hC₁; have h2s := maxSub hC₂
  refine mem_maximalChainFinsetsIcc.2 ⟨mem_strictChainFinsetsIcc.2 ⟨union_subset
    (h1s.trans (Icc_subset_Icc_right hzb)) (h2s.trans (Icc_subset_Icc_left haz)),
    coe_union C₁ C₂ ▸ isChain_union.2 ⟨maxChain hC₁, maxChain hC₂, fun x hx y hy hxy ↦
      Or.inl (lt_of_le_of_ne ((mem_Icc.1 (h1s hx)).2.trans (mem_Icc.1 (h2s hy)).1) hxy)⟩,
    mem_union_left _ (maxLeft hC₁), mem_union_right _ (maxRight hC₂)⟩, fun w hw hwn hwch ↦ ?_⟩
  rcases hwch (mem_coe.2 (mem_insert_self _ _)) (mem_coe.2 (mem_insert_of_mem
    (mem_union_right _ (maxLeft hC₂)))) (fun h ↦ hwn (h ▸ mem_union_right _ (maxLeft hC₂))) with
    hlt | hgt
  · exact (mem_maximalChainFinsetsIcc.1 hC₁).2 w (mem_Icc.2 ⟨(mem_Icc.1 hw).1, hlt.le⟩)
      (fun h ↦ hwn (mem_union_left _ h)) (hwch.mono (coe_subset.2 (insert_subset_insert _
        subset_union_left)))
  · exact (mem_maximalChainFinsetsIcc.1 hC₂).2 w (mem_Icc.2 ⟨hgt.le, (mem_Icc.1 hw).2⟩)
      (fun h ↦ hwn (mem_union_right _ h)) (hwch.mono (coe_subset.2 (insert_subset_insert _
        subset_union_right)))

section DecLE
variable [DecidableLE α]

/-- Lower prefix `M.filter (· ≤ z)` of a maximal chain in `[a, b]` is maximal in `[a, z]`. -/
theorem maximalChainFinsetsIcc_filter_le {a b z : α} {M : Finset α}
    (hM : M ∈ maximalChainFinsetsIcc a b) (hz : z ∈ M) :
    M.filter (· ≤ z) ∈ maximalChainFinsetsIcc a z := by
  have hzI := mem_Icc.1 (maxSub hM hz)
  refine mem_maximalChainFinsetsIcc.2 ⟨mem_strictChainFinsetsIcc.2 ⟨fun x hx ↦
    mem_Icc.2 ⟨(mem_Icc.1 (maxSub hM (mem_filter.1 hx).1)).1, (mem_filter.1 hx).2⟩,
    (maxChain hM).mono (coe_subset.2 (filter_subset _ _)), mem_filter.2 ⟨maxLeft hM, hzI.1⟩,
    mem_filter.2 ⟨hz, le_rfl⟩⟩, fun w hw hwn hwch ↦ (mem_maximalChainFinsetsIcc.1 hM).2 w
    (Icc_subset_Icc_right hzI.2 hw) (fun h ↦ hwn (mem_filter.2 ⟨h, (mem_Icc.1 hw).2⟩))
    (coe_insert w M ▸ (maxChain hM).insert fun y hy hwy ↦ if hyz : y ≤ z then hwch (mem_coe.2
      (mem_insert_self _ _)) (mem_coe.2 (mem_insert_of_mem (mem_filter.2 ⟨hy, hyz⟩))) hwy
    else Or.inl (lt_of_le_of_lt (mem_Icc.1 hw).2
      ((maxChain hM hz hy fun h ↦ hyz (h ▸ le_rfl)).elim id fun h ↦ (hyz h.le).elim)))⟩

/-- Upper suffix `M.filter (z ≤ ·)` of a maximal chain in `[a, b]` is maximal in `[z, b]`. -/
theorem maximalChainFinsetsIcc_filter_ge {a b z : α} {M : Finset α}
    (hM : M ∈ maximalChainFinsetsIcc a b) (hz : z ∈ M) :
    M.filter (z ≤ ·) ∈ maximalChainFinsetsIcc z b := by
  have hzI := mem_Icc.1 (maxSub hM hz)
  refine mem_maximalChainFinsetsIcc.2 ⟨mem_strictChainFinsetsIcc.2 ⟨fun x hx ↦
    mem_Icc.2 ⟨(mem_filter.1 hx).2, (mem_Icc.1 (maxSub hM (mem_filter.1 hx).1)).2⟩,
    (maxChain hM).mono (coe_subset.2 (filter_subset _ _)), mem_filter.2 ⟨hz, le_rfl⟩,
    mem_filter.2 ⟨maxRight hM, hzI.2⟩⟩, fun w hw hwn hwch ↦ (mem_maximalChainFinsetsIcc.1 hM).2
    w (Icc_subset_Icc_left hzI.1 hw) (fun h ↦ hwn (mem_filter.2 ⟨h, (mem_Icc.1 hw).1⟩))
    (coe_insert w M ▸ (maxChain hM).insert fun y hy hwy ↦ if hzy : z ≤ y then hwch (mem_coe.2
      (mem_insert_self _ _)) (mem_coe.2 (mem_insert_of_mem (mem_filter.2 ⟨hy, hzy⟩))) hwy
    else Or.inr (lt_of_lt_of_le ((maxChain hM hy hz fun h ↦ hzy (h ▸ le_rfl)).elim id fun h ↦
      (hzy h.le).elim) (mem_Icc.1 hw).1))⟩

/-- Filtering `C₁ ∪ C₂` by `· ≤ z` and `z ≤ ·` recovers `C₁` and `C₂`. -/
theorem maximalChainFinsetsIcc_union_filter {a z b : α} {C₁ C₂ : Finset α}
    (hC₁ : C₁ ∈ strictChainFinsetsIcc a z) (hC₂ : C₂ ∈ strictChainFinsetsIcc z b) :
    (C₁ ∪ C₂).filter (· ≤ z) = C₁ ∧ (C₁ ∪ C₂).filter (z ≤ ·) = C₂ := by
  rcases mem_strictChainFinsetsIcc.1 hC₁ with ⟨h1s, _, _, hz1⟩
  rcases mem_strictChainFinsetsIcc.1 hC₂ with ⟨h2s, _, hz2, _⟩
  refine ⟨?_, ?_⟩ <;> ext x <;> simp only [mem_filter, mem_union]
  · exact ⟨fun ⟨hx, hxz⟩ ↦ hx.elim id fun h2 ↦ le_antisymm hxz (mem_Icc.1 (h2s h2)).1 ▸ hz1,
      fun hx ↦ ⟨Or.inl hx, (mem_Icc.1 (h1s hx)).2⟩⟩
  · exact ⟨fun ⟨hx, hzx⟩ ↦ hx.elim (fun h1 ↦ le_antisymm (mem_Icc.1 (h1s h1)).2 hzx ▸ hz2) id,
      fun hx ↦ ⟨Or.inr hx, (mem_Icc.1 (h2s hx)).1⟩⟩

/-- Splitting a maximal chain `M` at any `z ∈ M` via `· ≤ z` and `z ≤ ·` reconstructs `M`. -/
theorem maximalChainFinsetsIcc_filter_union_filter {a b z : α} {M : Finset α}
    (hM : M ∈ maximalChainFinsetsIcc a b) (hz : z ∈ M) :
    M.filter (· ≤ z) ∪ M.filter (z ≤ ·) = M := by
  ext x; simp only [mem_union, mem_filter]
  exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ if hxz : x = z then Or.inl ⟨hx, hxz.le⟩
    else (maxChain hM hx hz hxz).elim (fun h ↦ Or.inl ⟨hx, h.le⟩) (fun h ↦ Or.inr ⟨hx, h.le⟩)⟩

/-- Restriction of `chainEdgeLabels` to the lower prefix `M.filter (· ≤ z)`. -/
theorem chainEdgeLabels_filter_le {rk : α → ℕ} (hrk : IsRankedBy α rk) (lam : α → α → β)
    {a b z : α} {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) (hz : z ∈ M)
    (i : Fin (rk z - rk a)) : chainEdgeLabels rk lam a z (M.filter (· ≤ z)) i =
      chainEdgeLabels rk lam a b M ⟨i.1, by
        have := rk_le_of_le hrk (mem_Icc.1 (maxSub hM hz)).2; omega⟩ := by
  have hLm := maximalChainFinsetsIcc_filter_le hM hz; obtain ⟨_, hze⟩ := chainSeq_rk_sub hrk hM hz
  have hm := chainSeq_strictMono (maxChain hM); have := maxCard hrk hLm; have := maxCard hrk hM
  obtain ⟨_, hle⟩ := chainSeq_eq_of_strictMono (C := M.filter (· ≤ z))
    (f := fun j : Fin (rk z - rk a + 1) ↦ chainSeq M ⟨j.1, by omega⟩) (fun _ _ h ↦ hm h)
    fun x ↦ by
      simp only [mem_filter]; refine ⟨fun ⟨hxM, hxz⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸
        ⟨chainSeq_mem M _, (hm.monotone (Fin.le_def.2 (Nat.le_of_lt_succ j.2))).trans_eq hze⟩⟩
      rcases mem_image.1 ((image_chainSeq_univ (maxChain hM)).symm ▸ hxM) with ⟨j, _, rfl⟩
      exact ⟨⟨j.1, Nat.lt_succ_of_le (Fin.le_def.1 (hm.le_iff_le.1 (hxz.trans_eq hze.symm)))⟩,
        rfl⟩
  rw [maxLbl hrk lam hLm, maxLbl hrk lam hM, hle ⟨i.1, by omega⟩, hle ⟨i.1 + 1, by omega⟩]; rfl

/-- Restriction of `chainEdgeLabels` to the upper suffix `M.filter (z ≤ ·)`. -/
theorem chainEdgeLabels_filter_ge {rk : α → ℕ} (hrk : IsRankedBy α rk) (lam : α → α → β)
    {a b z : α} {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) (hz : z ∈ M)
    (i : Fin (rk b - rk z)) : chainEdgeLabels rk lam z b (M.filter (z ≤ ·)) i =
      chainEdgeLabels rk lam a b M ⟨(rk z - rk a) + i.1, by
        have hzI := mem_Icc.1 (maxSub hM hz)
        have := rk_le_of_le hrk hzI.1; have := rk_le_of_le hrk hzI.2; omega⟩ := by
  have hRm := maximalChainFinsetsIcc_filter_ge hM hz; obtain ⟨_, hze⟩ := chainSeq_rk_sub hrk hM hz
  have hm := chainSeq_strictMono (maxChain hM); have := maxCard hrk hRm; have := maxCard hrk hM
  have hzI := mem_Icc.1 (maxSub hM hz); have := rk_le_of_le hrk hzI.1
  have := rk_le_of_le hrk hzI.2
  obtain ⟨_, hge⟩ := chainSeq_eq_of_strictMono (C := M.filter (z ≤ ·))
    (f := fun j : Fin (M.card - (rk z - rk a)) ↦ chainSeq M ⟨(rk z - rk a) + j.1, by omega⟩)
    (fun _ _ h ↦ hm (Fin.lt_def.2 (Nat.add_lt_add_left h _))) fun x ↦ by
      simp only [mem_filter]; refine ⟨fun ⟨hxM, hzx⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ ⟨chainSeq_mem M _,
        hze.symm.trans_le (hm.monotone (Fin.le_def.2 (Nat.le_add_right _ _)))⟩⟩
      rcases mem_image.1 ((image_chainSeq_univ (maxChain hM)).symm ▸ hxM) with ⟨j, _, rfl⟩
      have hkj : rk z - rk a ≤ j.1 := Fin.le_def.1 (hm.le_iff_le.1 (hze.trans_le hzx))
      exact ⟨⟨j.1 - (rk z - rk a), by omega⟩, congrArg (chainSeq M) (Fin.ext (by dsimp; omega))⟩
  rw [maxLbl hrk lam hRm, maxLbl hrk lam hM, hge ⟨i.1, by omega⟩, hge ⟨i.1 + 1, by omega⟩]
  simp only [Fin.cast_mk, show (rk z - rk a) + (i.1 + 1) = (rk z - rk a) + i.1 + 1 by omega]

end DecLE

/-- Uniqueness of splitting a concatenated maximal chain at a given rank. -/
theorem union_eq_splits_and_mid {rk : α → ℕ} (hrk : IsRankedBy α rk) {a b w₁ w₂ : α}
    (haw₁ : a ≤ w₁) (hwb₁ : w₁ ≤ b) (haw₂ : a ≤ w₂) (hwb₂ : w₂ ≤ b) {M₁ M₂ N₁ N₂ : Finset α}
    (hM₁ : M₁ ∈ maximalChainFinsetsIcc a w₁) (hM₂ : M₂ ∈ maximalChainFinsetsIcc w₁ b)
    (hN₁ : N₁ ∈ maximalChainFinsetsIcc a w₂) (hN₂ : N₂ ∈ maximalChainFinsetsIcc w₂ b)
    (hM : M₁ ∪ M₂ = N₁ ∪ N₂) (hrk_eq : rk w₁ - rk a = rk w₂ - rk a) :
    w₁ = w₂ ∧ M₁ = N₁ ∧ M₂ = N₂ := by
  classical
  have hMm := maximalChainFinsetsIcc_union haw₁ hwb₁ hM₁ hM₂
  obtain ⟨_, he1⟩ := chainSeq_rk_sub hrk hMm (mem_union_right _ (maxLeft hM₂))
  obtain ⟨_, he2⟩ := chainSeq_rk_sub hrk hMm (hM ▸ mem_union_right _ (maxLeft hN₂))
  have hw : w₁ = w₂ := by rw [← he1, ← he2]; exact congrArg (chainSeq _) (Fin.ext hrk_eq)
  subst hw; have hs₁ := maximalChainFinsetsIcc_union_filter (maxStrict hM₁) (maxStrict hM₂)
  have hs₂ := maximalChainFinsetsIcc_union_filter (maxStrict hN₁) (maxStrict hN₂)
  exact ⟨rfl, by rw [← hs₁.1, ← hs₂.1, hM], by rw [← hs₁.2, ← hs₂.2, hM]⟩

/-- Lower-half `chainEdgeLabels` on a concatenated maximal chain `M₁ ∪ M₂`. -/
theorem chainEdgeLabels_union_left {rk : α → ℕ} (hrk : IsRankedBy α rk) (lam : α → α → β)
    {a w b : α} (haw : a ≤ w) (hwb : w ≤ b) {M₁ M₂ : Finset α}
    (hM₁ : M₁ ∈ maximalChainFinsetsIcc a w) (hM₂ : M₂ ∈ maximalChainFinsetsIcc w b)
    (i : Fin (rk b - rk a)) (hi : i.1 < rk w - rk a) :
    chainEdgeLabels rk lam a b (M₁ ∪ M₂) i = chainEdgeLabels rk lam a w M₁ ⟨i.1, hi⟩ := by
  classical
  have h := chainEdgeLabels_filter_le hrk lam (maximalChainFinsetsIcc_union haw hwb hM₁ hM₂)
    (mem_union_right _ (maxLeft hM₂)) ⟨i.1, hi⟩
  rwa [(maximalChainFinsetsIcc_union_filter (maxStrict hM₁) (maxStrict hM₂)).1, eq_comm] at h

/-- Upper-half `chainEdgeLabels` on a concatenated maximal chain `M₁ ∪ M₂`. -/
theorem chainEdgeLabels_union_right {rk : α → ℕ} (hrk : IsRankedBy α rk) (lam : α → α → β)
    {a w b : α} (haw : a ≤ w) (hwb : w ≤ b) {M₁ M₂ : Finset α}
    (hM₁ : M₁ ∈ maximalChainFinsetsIcc a w) (hM₂ : M₂ ∈ maximalChainFinsetsIcc w b)
    (i : Fin (rk b - rk a)) (hi : rk w - rk a ≤ i.1) :
    chainEdgeLabels rk lam a b (M₁ ∪ M₂) i = chainEdgeLabels rk lam w b M₂
      ⟨i.1 - (rk w - rk a), by have := rk_le_of_le hrk haw; have := i.2; omega⟩ := by
  classical
  have := rk_le_of_le hrk haw
  have h := chainEdgeLabels_filter_ge hrk lam (maximalChainFinsetsIcc_union haw hwb hM₁ hM₂)
    (mem_union_right _ (maxLeft hM₂)) ⟨i.1 - (rk w - rk a), by have := i.2; omega⟩
  rw [(maximalChainFinsetsIcc_union_filter (maxStrict hM₁) (maxStrict hM₂)).2] at h
  rwa [(Fin.ext (by dsimp; omega) :
    (⟨(rk w - rk a) + (i.1 - (rk w - rk a)), by omega⟩ : Fin (rk b - rk a)) = i), eq_comm] at h

/-- Concatenating a falling prefix chain with `risingChain` produces a maximal chain with strictly
decreasing left prefix and weakly increasing right suffix. -/
theorem falling_union_rising_spec [LinearOrder β] {rk : α → ℕ}
    (hrk : IsRankedBy α rk) {lam : α → α → β} (hlam : IsRLabeling lam) {a z b : α} (haz : a ≤ z)
    (hzb : z ≤ b) {F : Finset α} (hF : F ∈ fallingChainsIcc lam a z) :
    let M := F ∪ risingChain hlam hzb
    M ∈ maximalChainFinsetsIcc a b ∧
      (∀ (j : ℕ) (hj : j + 1 < rk b - rk a), j + 1 < rk z - rk a →
        chainEdgeLabels rk lam a b M ⟨j + 1, hj⟩ < chainEdgeLabels rk lam a b M ⟨j, by omega⟩) ∧
      (∀ (j : ℕ) (hj : j + 1 < rk b - rk a), rk z - rk a ≤ j →
        chainEdgeLabels rk lam a b M ⟨j, by omega⟩ ≤
          chainEdgeLabels rk lam a b M ⟨j + 1, hj⟩) := by
  rcases mem_fallingChainsIcc.1 hF with ⟨hFm, hFdec⟩
  have hRm := risingChain_mem hlam hzb; have hRi := risingChain_isWeaklyIncreasing hlam hzb
  have := rk_le_of_le hrk haz; have := rk_le_of_le hrk hzb
  refine ⟨maximalChainFinsetsIcc_union haz hzb hFm hRm, fun j hj hlt ↦ ?_, fun j hj hge ↦ ?_⟩
  · rw [chainEdgeLabels_union_left hrk lam haz hzb hFm hRm ⟨j + 1, hj⟩ hlt,
      chainEdgeLabels_union_left hrk lam haz hzb hFm hRm ⟨j, by omega⟩ (by dsimp; omega)]
    exact (isStrictlyDecreasingChain_iff_strictAnti_chainEdgeLabels hrk hFm).1 hFdec
      (Fin.lt_def.2 (by dsimp; omega))
  · rw [chainEdgeLabels_union_right hrk lam haz hzb hFm hRm ⟨j, by omega⟩ (by dsimp; omega),
      chainEdgeLabels_union_right hrk lam haz hzb hFm hRm ⟨j + 1, hj⟩ (by dsimp; omega)]
    exact (isWeaklyIncreasingChain_iff_monotone_chainEdgeLabels hrk hRm).1 hRi
      (Fin.le_def.2 (by dsimp; omega))

/-- Splitting a maximal chain `M` at rank offset `k` where prefix edges fall and suffix edges rise
decomposes `M` into a falling chain in `[a, z]` and `risingChain` in `[z, b]`. -/
theorem split_maximalChain_at_rank [DecidableLE α] [LinearOrder β] {rk : α → ℕ}
    (hrk : IsRankedBy α rk) {lam : α → α → β} (hlam : IsRLabeling lam) {a b : α} {M : Finset α}
    (hM : M ∈ maximalChainFinsetsIcc a b) {k : ℕ} (hk : k ≤ rk b - rk a) (hkM : k < M.card)
    (hdec : ∀ (j : ℕ) (hj : j + 1 < k),
      chainEdgeLabels rk lam a b M ⟨j + 1, by omega⟩ < chainEdgeLabels rk lam a b M ⟨j, by omega⟩)
    (hinc : ∀ (j : ℕ) (hj : j + 1 < rk b - rk a), k ≤ j →
      chainEdgeLabels rk lam a b M ⟨j, by omega⟩ ≤ chainEdgeLabels rk lam a b M ⟨j + 1, hj⟩) :
    let z := chainSeq M ⟨k, hkM⟩
    ∃ hzIcc : z ∈ Icc a b, rk z = rk a + k ∧ M.filter (· ≤ z) ∈ fallingChainsIcc lam a z ∧
      M.filter (· ≤ z) ∪ risingChain hlam (mem_Icc.1 hzIcc).2 = M := by
  let z := chainSeq M ⟨k, hkM⟩; have hzM : z ∈ M := chainSeq_mem M _; have hzIcc := maxSub hM hzM
  have hrk_z : rk z = rk a + k := rk_chainSeq_of_mem_maximalChainFinsetsIcc hrk hM ⟨k, hkM⟩
  have := rk_le_of_le hrk (mem_Icc.1 hzIcc).1; have := rk_le_of_le hrk (mem_Icc.1 hzIcc).2
  have hLm := maximalChainFinsetsIcc_filter_le hM hzM
  have hRm := maximalChainFinsetsIcc_filter_ge hM hzM
  have hLdec : IsStrictlyDecreasingChain lam (M.filter (· ≤ z)) :=
    (isStrictlyDecreasingChain_iff_strictAnti_chainEdgeLabels hrk hLm).2 fun _ _ hij ↦
      fin_rel_of_succ (r := fun x y ↦ y < x) (fun _ _ _ h1 h2 ↦ h2.trans h1) _ (fun m hm ↦ by
        rw [chainEdgeLabels_filter_le hrk lam hM hzM ⟨m, by omega⟩,
          chainEdgeLabels_filter_le hrk lam hM hzM ⟨m + 1, hm⟩]; exact hdec m (by omega)) hij
  have hRinc : IsWeaklyIncreasingChain lam (M.filter (z ≤ ·)) :=
    (isWeaklyIncreasingChain_iff_monotone_chainEdgeLabels hrk hRm).2 <|
      monotone_iff_forall_lt.2 fun _ _ hij ↦ fin_rel_of_succ (r := (· ≤ ·))
        (fun _ _ _ ↦ le_trans) _ (fun m hm ↦ by
          rw [chainEdgeLabels_filter_ge hrk lam hM hzM ⟨m, by omega⟩,
            chainEdgeLabels_filter_ge hrk lam hM hzM ⟨m + 1, hm⟩]
          simpa only [show (rk z - rk a) + m = k + m by omega,
            show (rk z - rk a) + (m + 1) = k + m + 1 by omega] using hinc (k + m) (by omega)
            (by omega)) hij
  exact ⟨hzIcc, hrk_z, mem_fallingChainsIcc.2 ⟨hLm, hLdec⟩, by
    rw [← (isRLabeling_iff.1 hlam (mem_Icc.1 hzIcc).2).unique ⟨hRm, hRinc⟩
      ⟨risingChain_mem hlam _, risingChain_isWeaklyIncreasing hlam _⟩,
      maximalChainFinsetsIcc_filter_union_filter hM hzM]⟩

end ChainDecomposition

end RLabeling

end PosetChain

namespace IncidenceAlgebra

open PosetChain

/-- **Björner's $R$-labeling Möbius theorem**: in a locally finite ranked poset with an
$R$-labeling `lam`, `(-1) ^ (rk b - rk a) * mu ℤ a b` equals `#(fallingChainsIcc lam a b)`. -/
theorem signed_mu_eq_card_fallingChains {α β : Type*} [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] [DecidableLT α] [LinearOrder β]
    {rk : α → ℕ} {lam : α → α → β} (hrk : IsRankedBy α rk) (hlam : IsRLabeling lam) :
    ∀ a b : α, a ≤ b →
      (-1 : ℤ) ^ (rk b - rk a) * mu ℤ a b = ((fallingChainsIcc lam a b).card : ℤ) := by
  intro a b hab; induction hr : rk b - rk a using Nat.strong_induction_on generalizing b with
  | _ r ih =>
    cases r with
    | zero =>
      obtain rfl := eq_of_le_of_rk_eq hrk hab (by have := rk_le_of_le hrk hab; omega)
      simp [fallingChainsIcc_self]
    | succ n =>
      classical
      have hlt : a < b := lt_of_le_of_ne hab fun h ↦ by subst h; simp at hr
      rw [mu_eq_neg_sum_Ico_of_ne hlt.ne]
      have hlhs : (-1 : ℤ) ^ (n + 1) * (-∑ z ∈ Ico a b, mu ℤ a z) =
          ∑ p ∈ (Ico a b).sigma (fallingChainsIcc lam a), (-1 : ℤ) ^ (n - (rk p.1 - rk a)) := by
        rw [pow_succ, mul_neg_one, neg_mul_neg, mul_sum, ← sum_sigma' (s := Ico a b)
          (t := fallingChainsIcc lam a) (f := fun z _ ↦ (-1 : ℤ) ^ (n - (rk z - rk a)))]
        refine sum_congr rfl fun z hz ↦ ?_; have haz := (mem_Ico.1 hz).1
        have := rk_le_of_le hrk haz; have := rk_lt_of_lt hrk (mem_Ico.1 hz).2
        rw [sum_const, nsmul_eq_mul, ← ih (rk z - rk a) (by omega) z haz rfl,
          mul_comm _ ((-1 : ℤ) ^ _), ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      let l : Finset α → Fin (n + 1) → β :=
        fun M i ↦ chainEdgeLabels rk lam a b M ⟨i.1, hr.symm ▸ i.2⟩
      let P := ((univ : Finset (Fin (n + 1))) ×ˢ maximalChainFinsetsIcc a b).filter fun p ↦
        (∀ j : Fin n, j.1 + 1 < p.1.1 → l p.2 j.succ < l p.2 j.castSucc) ∧
        (∀ j : Fin n, p.1.1 ≤ j.1 → l p.2 j.castSucc ≤ l p.2 j.succ)
      have hcardM {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) : M.card = n + 2 := by
        rw [card_eq_rk_sub_add_one_of_mem_maximalChainFinsetsIcc hrk hM, hr]
      have hchM {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) :
          IsChain (· < ·) (M : Set α) :=
        (mem_strictChainFinsetsIcc.1 (mem_maximalChainFinsetsIcc.1 hM).1).2.1
      have hEM {M : Finset α} (hM : M ∈ maximalChainFinsetsIcc a b) (i : Fin (rk b - rk a)) :
          chainEdgeLabels rk lam a b M i = lam
            (chainSeq M ⟨i.1, by
              have := card_eq_rk_sub_add_one_of_mem_maximalChainFinsetsIcc hrk hM; omega⟩)
            (chainSeq M ⟨i.1 + 1, by
              have := card_eq_rk_sub_add_one_of_mem_maximalChainFinsetsIcc hrk hM; omega⟩) :=
        chainEdgeLabels_apply_of_mem_maximalChainFinsetsIcc hrk lam hM i
      have hrhs : ((fallingChainsIcc lam a b).card : ℤ) = ∑ p ∈ P, (-1 : ℤ) ^ (n - p.1.1) := by
        rw [fallingChainsIcc_def, card_filter, Nat.cast_sum]
        calc ∑ M ∈ maximalChainFinsetsIcc a b,
              ((if IsStrictlyDecreasingChain lam M then 1 else 0 : ℕ) : ℤ)
            = ∑ M ∈ maximalChainFinsetsIcc a b,
                if ∀ j : Fin n, l M j.succ < l M j.castSucc then (1 : ℤ) else 0 :=
              sum_congr rfl fun M hM ↦ by
                have := hcardM hM; have hE := hEM hM
                simp only [apply_ite (Nat.cast (R := ℤ)), Nat.cast_one, Nat.cast_zero]
                refine if_congr ⟨fun h j ↦ ?_, fun h ↦ ?_⟩ rfl rfl <;>
                  rw [isStrictlyDecreasingChain_iff_chainSeq (hchM hM)] at *
                · dsimp [l]; rw [hE, hE]; exact h j.1 (by omega)
                · intro j hj; have h' := h ⟨j, by omega⟩; dsimp [l] at h'; rwa [hE, hE] at h'
          _ = ∑ p ∈ P, (-1 : ℤ) ^ (n - p.1.1) := by
              simp_rw [← sum_cut_alt_sign_eq_ite n (l _)]
              rw [sum_comm, ← sum_product', ← sum_filter]
      rw [hlhs, hrhs]
      refine sum_bij (fun p hp ↦ (⟨rk p.1 - rk a, by
          have := rk_le_of_le hrk (mem_Ico.1 (mem_sigma.1 hp).1).1
          have := rk_lt_of_lt hrk (mem_Ico.1 (mem_sigma.1 hp).1).2; omega⟩,
        p.2 ∪ risingChain hlam (mem_Ico.1 (mem_sigma.1 hp).1).2.le)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨z, C⟩ hp; rcases mem_sigma.1 hp with ⟨hz, hC⟩; obtain ⟨haz, hzb⟩ := mem_Ico.1 hz
        have hs := falling_union_rising_spec hrk hlam haz hzb.le hC
        exact mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, hs.1⟩,
          fun j hj ↦ hs.2.1 j.1 (by omega) hj, fun j hj ↦ hs.2.2 j.1 (by omega) hj⟩
      · rintro ⟨z₁, C₁⟩ hp₁ ⟨z₂, C₂⟩ hp₂ heq; rcases Prod.ext_iff.1 heq with ⟨hk, hM⟩
        obtain ⟨haz₁, hzb₁⟩ := mem_Ico.1 (mem_sigma.1 hp₁).1
        obtain ⟨haz₂, hzb₂⟩ := mem_Ico.1 (mem_sigma.1 hp₂).1
        obtain ⟨rfl, hCeq, _⟩ := union_eq_splits_and_mid hrk haz₁ hzb₁.le haz₂ hzb₂.le
          (mem_fallingChainsIcc.1 (mem_sigma.1 hp₁).2).1 (risingChain_mem hlam _)
          (mem_fallingChainsIcc.1 (mem_sigma.1 hp₂).2).1 (risingChain_mem hlam _)
          hM (by simpa [Fin.ext_iff] using hk)
        subst hCeq; rfl
      · rintro ⟨k, M⟩ hp; rcases mem_filter.1 hp with ⟨hp', hdec, hinc⟩
        have hMm := (mem_product.1 hp').2; have hcM := hcardM hMm
        have hkM : k.1 < M.card := by rw [hcM]; exact Nat.lt_succ_of_lt k.2
        obtain ⟨hzIcc, hrk_z, hLm, hunion⟩ := split_maximalChain_at_rank hrk hlam hMm
          (by have := k.2; omega) hkM
          (fun j hj ↦ hdec ⟨j, by omega⟩ (by dsimp; omega))
          (fun j hj _ ↦ hinc ⟨j, by omega⟩ (by dsimp; omega))
        have hzb : chainSeq M ⟨k.1, hkM⟩ < b :=
          lt_of_le_of_ne (mem_Icc.1 hzIcc).2 fun h ↦ by rw [h] at hrk_z; have := k.2; omega
        refine ⟨⟨chainSeq M ⟨k.1, hkM⟩, M.filter (· ≤ chainSeq M ⟨k.1, hkM⟩)⟩,
          mem_sigma.2 ⟨mem_Ico.2 ⟨(mem_Icc.1 hzIcc).1, hzb⟩, hLm⟩, Prod.ext (Fin.ext ?_) hunion⟩
        dsimp; rw [hrk_z]; omega

end IncidenceAlgebra

namespace PosetChain

/-- Concrete evaluation of Björner's Möbius theorem on `Fin 3` with rank `Fin.val` and
edge labeling `lam _ y = (y.1 : ℤ) + 1`. -/
theorem fin3_bjorner_mobius_witness :
    let lam : Fin 3 → Fin 3 → ℤ := fun _ y ↦ (y.1 : ℤ) + 1
    IsRankedBy (Fin 3) Fin.val ∧ IsRLabeling lam ∧
      fallingChainsIcc lam (0 : Fin 3) 2 = ∅ ∧ IncidenceAlgebra.mu ℤ (0 : Fin 3) 2 = 0 := by
  let lam : Fin 3 → Fin 3 → ℤ := fun _ y ↦ (y.1 : ℤ) + 1
  have hrk : IsRankedBy (Fin 3) Fin.val := fun _ _ _ ↦ by decide +revert
  have hlam : IsRLabeling lam := isRLabeling_iff.2 fun a b hab ↦ ⟨Icc a b,
    ⟨mem_maximalChainFinsetsIcc.2 ⟨mem_strictChainFinsetsIcc.2 ⟨Subset.rfl, fun _ _ _ _ h ↦
      lt_or_gt_of_ne h, left_mem_Icc.2 hab, right_mem_Icc.2 hab⟩, fun _ h n _ ↦ (n h).elim⟩,
      fun _ _ _ _ _ _ _ hyz _ _ ↦ by dsimp [lam]; have := hyz; omega⟩,
    fun C ⟨hC, _⟩ ↦ Subset.antisymm (mem_strictChainFinsetsIcc.1
      (mem_maximalChainFinsetsIcc.1 hC).1).1 fun x hx ↦ by_contra fun hnx ↦
      (mem_maximalChainFinsetsIcc.1 hC).2 x hx hnx fun _ _ _ _ hne ↦ lt_or_gt_of_ne hne⟩
  have hmax : maximalChainFinsetsIcc (0 : Fin 3) 2 = {{0, 1, 2}} := by decide
  have hf : fallingChainsIcc lam (0 : Fin 3) 2 = ∅ := eq_empty_iff_forall_notMem.2 fun M hM ↦ by
    rcases mem_fallingChainsIcc.1 hM with ⟨hMm, hdec⟩; rw [hmax, mem_singleton] at hMm; subst hMm
    have h01 := hdec 0 (by decide) 1 (by decide) 2 (by decide) (by decide) (by decide)
      (fun u _ ⟨h1, h2⟩ ↦ by revert u; decide) (fun v _ ⟨h1, h2⟩ ↦ by revert v; decide)
    dsimp [lam] at h01; omega
  have hmu : IncidenceAlgebra.mu ℤ (0 : Fin 3) 2 = 0 := by
    have h02 := IncidenceAlgebra.signed_mu_eq_card_fallingChains hrk hlam (0 : Fin 3) 2 (by decide)
    rw [hf, card_empty, Nat.cast_zero] at h02; simpa using h02
  exact ⟨hrk, hlam, hf, hmu⟩

end PosetChain
