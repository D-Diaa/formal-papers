module

public import PaperLib.Combinatorics.Matroid.Union.EdmondsUnion
public import Mathlib.Combinatorics.Digraph.Basic

import PaperLib.Combinatorics.Matroid.BasisExchange
import PaperLib.Combinatorics.Matroid.ExchangeDigraph
import PaperLib.Combinatorics.Matroid.FinsetUnion
import PaperLib.Combinatorics.Matroid.Intersection
import PaperLib.Combinatorics.Matroid.Rank
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Edmonds' Matroid Intersection and Edmonds–Fulkerson Matroid Union

Formalizes two core min–max pillars of matroid combinatorics under standard Lean axioms:
1. **Edmonds' matroid intersection min–max theorem** (`edmonds_matroidIntersection_minMax`) via
   the bipartite exchange digraph `intersectionExchangeDigraph`, reachability cut `augCutSet`,
   and shortest augmenting walks (`exists_augment_of_hasAugmentingWalk`).
2. **Edmonds–Fulkerson matroid union, covering, and base packing**
   (`indexedUnion_rk_attainment`, `exists_mixed_indep_cover_iff`,
   `exists_indep_cover_ground_iff`, `exists_disjoint_bases_iff`,
   `edmondsFulkerson_matroidUnion_rank`).
3. **Non-vacuity and sharpness witnesses** on `Fin 4` (strict intersection gap with explicit
   reachability cut, and non-trivial length-2 augmenting walk) and on `unif 2 5` (`Fin 5`,
   covering, base packing, mixed covering, and strict union rank subadditivity).
-/

public section

namespace Combinatorics.ZaslavskyWhitneyEdmonds

open Matroid Set Function

/-! ### 1. Edmonds' Matroid Intersection Min–Max Theorem via Augmenting Walks -/

section MatroidIntersection

variable {α : Type*}

/-- Bipartite Edmonds intersection exchange digraph on `α` for matroids `M₁, M₂` and `I`:
arcs `x → y` (`x ∈ I, y ∈ M₁.E \ I`, `M₁.Indep (insert y (I \ {x}))`) and `y → x`
(`y ∈ M₂.E \ I, x ∈ I`, `M₂.Indep (insert y (I \ {x}))`). -/
def intersectionExchangeDigraph (M₁ M₂ : Matroid α) (I : Set α) : Digraph α :=
  ⟨fun u v ↦ (u ∈ I ∧ v ∈ M₁.E \ I ∧ M₁.Indep (insert v (I \ {u}))) ∨
    (u ∈ M₂.E \ I ∧ v ∈ I ∧ M₂.Indep (insert u (I \ {v})))⟩

theorem intersectionExchangeDigraph_def (M₁ M₂ : Matroid α) (I : Set α) :
    intersectionExchangeDigraph M₁ M₂ I =
      ⟨fun u v ↦ (u ∈ I ∧ v ∈ M₁.E \ I ∧ M₁.Indep (insert v (I \ {u}))) ∨
        (u ∈ M₂.E \ I ∧ v ∈ I ∧ M₂.Indep (insert u (I \ {v})))⟩ := by rfl

@[simp] theorem intersectionExchangeDigraph_adj {M₁ M₂ : Matroid α} {I : Set α} {u v : α} :
    (intersectionExchangeDigraph M₁ M₂ I).Adj u v ↔
      (u ∈ I ∧ v ∈ M₁.E \ I ∧ M₁.Indep (insert v (I \ {u}))) ∨
      (u ∈ M₂.E \ I ∧ v ∈ I ∧ M₂.Indep (insert u (I \ {v}))) := by exact Iff.rfl

/-- Source set `X₁` for Edmonds' intersection exchange digraph. -/
def exchangeSourceSet (M₁ M₂ : Matroid α) (I : Set α) : Set α :=
  {e ∈ (M₁.E ∩ M₂.E) \ I | M₁.Indep (insert e I)}

theorem exchangeSourceSet_def (M₁ M₂ : Matroid α) (I : Set α) :
    exchangeSourceSet M₁ M₂ I = {e ∈ (M₁.E ∩ M₂.E) \ I | M₁.Indep (insert e I)} := by rfl

@[simp] theorem mem_exchangeSourceSet_iff {M₁ M₂ : Matroid α} {I : Set α} {e : α} :
    e ∈ exchangeSourceSet M₁ M₂ I ↔ e ∈ (M₁.E ∩ M₂.E) \ I ∧ M₁.Indep (insert e I) := by
  exact Iff.rfl

/-- Sink set `X₂` for Edmonds' intersection exchange digraph. -/
def exchangeSinkSet (M₁ M₂ : Matroid α) (I : Set α) : Set α :=
  {e ∈ (M₁.E ∩ M₂.E) \ I | M₂.Indep (insert e I)}

theorem exchangeSinkSet_def (M₁ M₂ : Matroid α) (I : Set α) :
    exchangeSinkSet M₁ M₂ I = {e ∈ (M₁.E ∩ M₂.E) \ I | M₂.Indep (insert e I)} := by rfl

@[simp] theorem mem_exchangeSinkSet_iff {M₁ M₂ : Matroid α} {I : Set α} {e : α} :
    e ∈ exchangeSinkSet M₁ M₂ I ↔ e ∈ (M₁.E ∩ M₂.E) \ I ∧ M₂.Indep (insert e I) := by
  exact Iff.rfl

/-- Existence of an augmenting walk from `exchangeSourceSet M₁ M₂ I` to
`exchangeSinkSet M₁ M₂ I` in `intersectionExchangeDigraph M₁ M₂ I`. -/
def HasAugmentingWalk (M₁ M₂ : Matroid α) (I : Set α) : Prop :=
  ∃ s ∈ exchangeSourceSet M₁ M₂ I, ∃ t ∈ exchangeSinkSet M₁ M₂ I,
    Relation.ReflTransGen (intersectionExchangeDigraph M₁ M₂ I).Adj s t

theorem hasAugmentingWalk_def (M₁ M₂ : Matroid α) (I : Set α) :
    HasAugmentingWalk M₁ M₂ I =
      (∃ s ∈ exchangeSourceSet M₁ M₂ I, ∃ t ∈ exchangeSinkSet M₁ M₂ I,
        Relation.ReflTransGen (intersectionExchangeDigraph M₁ M₂ I).Adj s t) := by rfl

@[simp] theorem hasAugmentingWalk_iff {M₁ M₂ : Matroid α} {I : Set α} :
    HasAugmentingWalk M₁ M₂ I ↔
      ∃ s ∈ exchangeSourceSet M₁ M₂ I, ∃ t ∈ exchangeSinkSet M₁ M₂ I,
        Relation.ReflTransGen (intersectionExchangeDigraph M₁ M₂ I).Adj s t := by exact Iff.rfl

/-- Canonical Edmonds reachability cut `M₁.E \ R`, where `R` is reachable from `X₁`. -/
def augCutSet (M₁ M₂ : Matroid α) (I : Set α) : Set α :=
  M₁.E \ {z | ∃ s ∈ exchangeSourceSet M₁ M₂ I,
    Relation.ReflTransGen (intersectionExchangeDigraph M₁ M₂ I).Adj s z}

theorem augCutSet_def (M₁ M₂ : Matroid α) (I : Set α) :
    augCutSet M₁ M₂ I = M₁.E \ {z | ∃ s ∈ exchangeSourceSet M₁ M₂ I,
      Relation.ReflTransGen (intersectionExchangeDigraph M₁ M₂ I).Adj s z} := by rfl

@[simp] theorem mem_augCutSet_iff {M₁ M₂ : Matroid α} {I : Set α} {z : α} :
    z ∈ augCutSet M₁ M₂ I ↔ z ∈ M₁.E ∧ ¬ ∃ s ∈ exchangeSourceSet M₁ M₂ I,
      Relation.ReflTransGen (intersectionExchangeDigraph M₁ M₂ I).Adj s z := by exact Iff.rfl

theorem augCutSet_subset_ground (M₁ M₂ : Matroid α) (I : Set α) :
    augCutSet M₁ M₂ I ⊆ M₁.E := by rw [augCutSet_def]; exact sdiff_subset

private lemma reachable_exchangeDigraph_subset_ground {M₁ M₂ : Matroid α} {I : Set α}
    (hI₁ : M₁.Indep I) {s z : α} (hs : s ∈ exchangeSourceSet M₁ M₂ I)
    (hsz : Relation.ReflTransGen (intersectionExchangeDigraph M₁ M₂ I).Adj s z) :
    z ∈ M₁.E := by
  induction hsz with
  | refl => exact hs.1.1.1
  | tail _ hbc _ =>
    rcases intersectionExchangeDigraph_adj.mp hbc with ⟨_, hvc, _⟩ | ⟨_, hvc, _⟩
    exacts [hvc.1, hI₁.subset_ground hvc]

private lemma rk_eq_ncard_inter_of_subset_closure {α : Type*} {M : Matroid α} [M.RankFinite]
    {I U : Set α} (hI : M.Indep I) (hU : U ⊆ M.closure (I ∩ U)) : M.rk U = (I ∩ U).ncard := by
  have h1 : M.rk U ≤ M.rk (I ∩ U) := by rw [← M.rk_closure_eq (I ∩ U)]; exact M.rk_mono hU
  rw [le_antisymm h1 (M.rk_mono inter_subset_right), (hI.inter_right U).rk_eq_ncard]

/-- **Augmenting-Path Cut Certificate**: if `I` is a common independent set of finite matroids
`M₁, M₂` on `M₁.E = M₂.E` with no augmenting walk, then `U := augCutSet M₁ M₂ I` satisfies
`U ⊆ M₁.E` and `I.ncard = M₁.rk U + M₂.rk (M₁.E \ U)`. -/
theorem augCutSet_card_eq_of_not_hasAugmentingWalk {M₁ M₂ : Matroid α}
    [M₁.Finite] [M₂.Finite] (hE : M₁.E = M₂.E) {I : Set α}
    (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I) (hno : ¬ HasAugmentingWalk M₁ M₂ I) :
    augCutSet M₁ M₂ I ⊆ M₁.E ∧
      I.ncard = M₁.rk (augCutSet M₁ M₂ I) + M₂.rk (M₁.E \ augCutSet M₁ M₂ I) := by
  let R : Set α := {z | ∃ s ∈ exchangeSourceSet M₁ M₂ I,
    Relation.ReflTransGen (intersectionExchangeDigraph M₁ M₂ I).Adj s z}
  let U : Set α := augCutSet M₁ M₂ I
  have hRE : R ⊆ M₁.E := fun _ ⟨_, hs, hsz⟩ ↦ reachable_exchangeDigraph_subset_ground hI₁ hs hsz
  have hCompl : M₁.E \ U = R := by
    ext z; simp only [U, mem_augCutSet_iff, mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hzE, hz⟩ ↦ by by_contra hnot; exact hnot (hz hzE),
      fun hzR ↦ ⟨hRE hzR, fun _ ↦ hzR⟩⟩
  have hU_cl : U ⊆ M₁.closure (I ∩ U) := by
    intro e heU; rw [mem_augCutSet_iff] at heU
    by_cases heI : e ∈ I
    · exact M₁.subset_closure (I ∩ U) (inter_subset_left.trans hI₁.subset_ground)
        ⟨heI, mem_augCutSet_iff.mpr heU⟩
    · have he_cl : e ∈ M₁.closure I := by
        by_contra hnc; exact heU.2 ⟨e, ⟨⟨⟨heU.1, hE ▸ heU.1⟩, heI⟩,
          (hI₁.insert_indep_iff_of_notMem heI).mpr ⟨heU.1, hnc⟩⟩, .refl⟩
      refine M₁.closure_subset_closure ?_ (hI₁.mem_closure_inNeighbors_exchangeDigraph he_cl heI)
      intro x hx; rw [Set.mem_ofPred_eq, Matroid.exchangeDigraph_adj] at hx
      exact ⟨hx.1, mem_augCutSet_iff.mpr ⟨hI₁.subset_ground hx.1,
        fun ⟨s, hs, hsx⟩ ↦ heU.2 ⟨s, hs, hsx.tail (Or.inl hx)⟩⟩⟩
  have hR_cl : R ⊆ M₂.closure (I ∩ R) := by
    intro e heR
    by_cases heI : e ∈ I
    · exact M₂.subset_closure (I ∩ R) (inter_subset_left.trans hI₂.subset_ground) ⟨heI, heR⟩
    · have heE₂ : e ∈ M₂.E := hE ▸ hRE heR
      have he_cl : e ∈ M₂.closure I := by
        by_contra hnc; obtain ⟨s, hs, hse⟩ := heR
        exact hno ⟨s, hs, e, ⟨⟨⟨hRE ⟨s, hs, hse⟩, heE₂⟩, heI⟩,
          (hI₂.insert_indep_iff_of_notMem heI).mpr ⟨heE₂, hnc⟩⟩, hse⟩
      refine M₂.closure_subset_closure ?_
        (hI₂.mem_closure_inNeighbors_exchangeDigraph he_cl heI)
      intro x hx; rw [Set.mem_ofPred_eq, Matroid.exchangeDigraph_adj] at hx
      obtain ⟨s, hs, hse⟩ := heR
      exact ⟨hx.1, s, hs, hse.tail (Or.inr ⟨hx.2.1, hx.1, hx.2.2⟩)⟩
  have hrk₁ := rk_eq_ncard_inter_of_subset_closure hI₁ hU_cl
  have hrk₂ : M₂.rk (M₁.E \ U) = (I ∩ R).ncard := by
    rw [hCompl]; exact rk_eq_ncard_inter_of_subset_closure hI₂ hR_cl
  have hI_split : (I ∩ U).ncard + (I ∩ R).ncard = I.ncard := by
    have hIU : I ∩ U = I \ R := by
      ext x; simp only [U, mem_inter_iff, mem_augCutSet_iff, mem_sdiff]
      exact ⟨fun ⟨hxI, _, hxR⟩ ↦ ⟨hxI, hxR⟩,
        fun ⟨hxI, hxR⟩ ↦ ⟨hxI, hI₁.subset_ground hxI, hxR⟩⟩
    rw [hIU, add_comm]; exact Set.ncard_inter_add_ncard_sdiff_eq_ncard I R hI₁.finite
  exact ⟨augCutSet_subset_ground M₁ M₂ I, by rw [hrk₁, hrk₂, hI_split]⟩

private def IsAugList (M₁ M₂ : Matroid α) (I : Set α) (l : List α) : Prop :=
  l.IsChain (intersectionExchangeDigraph M₁ M₂ I).Adj ∧
    (∃ s ∈ exchangeSourceSet M₁ M₂ I, l.head? = some s) ∧
    (∃ t ∈ exchangeSinkSet M₁ M₂ I, l.getLast? = some t)

private lemma exists_list_of_reflTransGen {D : Digraph α} {a b : α}
    (h : Relation.ReflTransGen D.Adj a b) :
    ∃ l : List α, l.IsChain D.Adj ∧ l.head? = some a ∧ l.getLast? = some b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], List.isChain_singleton b, rfl, rfl⟩
  | @head x c hxc _ ih =>
    obtain ⟨l, hl_chain, hl_head, hl_last⟩ := ih
    cases l with
    | nil => simp at hl_head
    | cons c' l' =>
      simp only [List.head?_cons, Option.some.injEq] at hl_head; subst hl_head
      exact ⟨x :: c' :: l', List.isChain_cons_cons.mpr ⟨hxc, hl_chain⟩, rfl,
        by simpa using hl_last⟩

private lemma head?_drop_eq {l : List α} {j : ℕ} (hj : j < l.length) :
    (l.drop j).head? = some l[j] := by rw [List.head?_drop, List.getElem?_eq_getElem hj]

private lemma getLast?_take_succ_eq {l : List α} {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).getLast? = some l[i] := by
  have hne : l.take (i + 1) ≠ [] := List.ne_nil_of_length_pos (by simp [hi])
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
  congr 1; simp [List.getElem_take, Nat.min_eq_left (Nat.succ_le_of_lt hi)]

private lemma getLast?_drop_eq {l : List α} {j : ℕ} (hj : j < l.length) :
    (l.drop j).getLast? = l.getLast? := by
  have hne : l.drop j ≠ [] := List.ne_nil_of_length_pos (by simp [hj])
  have := congrArg List.getLast? (List.take_append_drop j l)
  rwa [List.getLast?_append_of_ne_nil _ hne] at this

private lemma head?_append_of_ne_nil {l₁ l₂ : List α} (h : l₁ ≠ []) :
    (l₁ ++ l₂).head? = l₁.head? := by cases l₁ with | nil => contradiction | cons _ _ => rfl

private lemma exists_lt_of_perm_ne_one {k : ℕ} (σ : Equiv.Perm (Fin k)) (hne : σ ≠ 1) :
    ∃ j : Fin k, j < σ j := by
  by_contra! hle
  have hsum : ∑ j : Fin k, (σ j).1 = ∑ j : Fin k, j.1 := Equiv.sum_comp σ fun j : Fin k ↦ j.1
  have heq : ∀ j : Fin k, j ∈ Finset.univ → (σ j).1 = j.1 := by
    by_contra! hex; obtain ⟨j₀, _, hj₀⟩ := hex
    have hslt : ∑ j : Fin k, (σ j).1 < ∑ j : Fin k, j.1 := Finset.sum_lt_sum
      (fun j _ ↦ Fin.le_def.mp (hle j))
      ⟨j₀, Finset.mem_univ _, lt_of_le_of_ne (Fin.le_def.mp (hle j₀)) hj₀⟩
    omega
  exact hne (Equiv.ext fun j ↦ Fin.ext (heq j (Finset.mem_univ _)))

private lemma exists_apply_lt_of_perm_ne_one {k : ℕ} (π : Equiv.Perm (Fin k)) (hne : π ≠ 1) :
    ∃ j : Fin k, π j < j := by
  obtain ⟨i, hi⟩ :=
    exists_lt_of_perm_ne_one π⁻¹ (fun h ↦ hne (inv_injective (h.trans inv_one.symm)))
  exact ⟨π⁻¹ i, by simpa using hi⟩

private lemma indep_of_exchange_chain {α : Type*} {M : Matroid α} {I : Set α} (hI : M.Indep I)
    (hIfin : I.Finite) {e₀ : α} (he₀_E : e₀ ∈ M.E) (he₀_I : e₀ ∉ I)
    (he₀_ind : M.Indep (insert e₀ I)) {k : ℕ} (x y : Fin k → α) (hxI : ∀ j, x j ∈ I)
    (hx_inj : Function.Injective x) (hyE : ∀ j, y j ∈ M.E \ I) (hy_inj : Function.Injective y)
    (hy_cl : ∀ j, ¬ M.Indep (insert (y j) I)) (harc : ∀ j, M.Indep (insert (y j) (I \ {x j})))
    (huniq_arc : ∀ σ : Equiv.Perm (Fin k),
      (∀ j, M.Indep (insert (y (σ j)) (I \ {x j}))) → σ = 1)
    {I' : Set α} (hsdiffL : insert e₀ I \ I' = Set.range x)
    (hsdiffR : I' \ insert e₀ I = Set.range y) : M.Indep I' := by
  let e₁ : Fin k ≃ ↑(insert e₀ I \ I') := Equiv.ofBijective (fun j ↦ ⟨x j, hsdiffL ▸ ⟨j, rfl⟩⟩)
    ⟨fun _ _ h ↦ hx_inj (congrArg Subtype.val h),
      fun ⟨_, hz⟩ ↦ by obtain ⟨j, rfl⟩ := hsdiffL ▸ hz; exact ⟨j, rfl⟩⟩
  let e₂ : Fin k ≃ ↑(I' \ insert e₀ I) := Equiv.ofBijective (fun j ↦ ⟨y j, hsdiffR ▸ ⟨j, rfl⟩⟩)
    ⟨fun _ _ h ↦ hy_inj (congrArg Subtype.val h),
      fun ⟨_, hz⟩ ↦ by obtain ⟨j, rfl⟩ := hsdiffR ▸ hz; exact ⟨j, rfl⟩⟩
  let f₀ : ↑(insert e₀ I \ I') ≃ ↑(I' \ insert e₀ I) := e₁.symm.trans e₂
  have hf₀ : M.IsExchangeMatching (insert e₀ I) I' f₀ := by
    rw [isExchangeMatching_iff]; intro u; obtain ⟨j, rfl⟩ := e₁.surjective u
    have hy_mem : y j ∈ M.closure I := by
      by_contra hnc
      exact hy_cl j ((hI.insert_indep_iff_of_notMem (hyE j).2).mpr ⟨(hyE j).1, hnc⟩)
    have he₀_not_cl : e₀ ∉ M.closure (insert (y j) (I \ {x j})) := by
      intro hmem
      have hsub : M.closure (insert (y j) (I \ {x j})) ⊆ M.closure I := by
        rw [M.closure_subset_closure_iff_subset_closure
          (insert_subset (hyE j).1 (sdiff_subset.trans hI.subset_ground))]
        rintro z (rfl | hz); exacts [hy_mem, M.subset_closure I hI.subset_ground hz.1]
      exact ((hI.insert_indep_iff_of_notMem he₀_I).mp he₀_ind).2 (hsub hmem)
    have hne : e₀ ≠ x j := fun h ↦ he₀_I (h ▸ hxI j)
    have hins : insert (y j) (insert e₀ I \ {x j}) = insert e₀ (insert (y j) (I \ {x j})) := by
      ext z; simp only [mem_insert_iff, mem_sdiff, mem_singleton_iff]
      rcases eq_or_ne z e₀ with rfl | h
      · simp [hne]
      · simp [h]
    have he₁_val : (e₁ j).1 = x j := rfl
    have hf₀_val : (f₀ (e₁ j)).1 = y j := by dsimp [f₀]; rw [e₁.symm_apply_apply]; rfl
    rw [exchangeDigraph_adj]
    refine ⟨(e₁ j).2.1, ⟨hf₀_val ▸ (hyE j).1, (f₀ (e₁ j)).2.2⟩, ?_⟩
    rw [hf₀_val, he₁_val, hins]
    exact ((harc j).insert_indep_iff).mpr (Or.inl ⟨he₀_E, he₀_not_cl⟩)
  have huniq : M.IsUniqueExchangeMatching (insert e₀ I) I' := by
    rw [isUniqueExchangeMatching_iff]; refine ⟨f₀, hf₀, fun f hf ↦ ?_⟩
    dsimp at hf; rw [isExchangeMatching_iff] at hf
    let σ : Equiv.Perm (Fin k) := (e₁.trans f).trans e₂.symm
    have hσ : σ = 1 := huniq_arc σ fun j ↦ by
      have hadj := hf (e₁ j); rw [exchangeDigraph_adj] at hadj
      have hfy : (f (e₁ j)).1 = y (σ j) := by
        have h' : e₂ (σ j) = f (e₁ j) := by simp [σ]
        rw [← h']; rfl
      refine hadj.2.2.subset ?_; rw [hfy]
      rintro z (rfl | ⟨hzI, hz⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr hzI, hz⟩
    ext u; obtain ⟨j, rfl⟩ := e₁.surjective u
    have h1 : σ j = j := by rw [hσ]; rfl
    have h2 : e₂ (σ j) = f (e₁ j) := by simp [σ]
    rw [← h2, h1]; dsimp [f₀]; rw [e₁.symm_apply_apply]
  exact he₀_ind.indep_of_sdiff_finite_unique_exchangeMatching (hIfin.insert e₀).sdiff huniq

/-- **Shortest-Augmenting-Path Augmentation Lemma**: if `I` is a common independent set of finite
matroids `M₁, M₂` on `M₁.E = M₂.E` and admits an augmenting walk, symmetric difference along a
shortest augmenting walk gives a common independent set `I'` with `I'.ncard = I.ncard + 1`. -/
theorem exists_augment_of_hasAugmentingWalk {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    (hE : M₁.E = M₂.E) {I : Set α} (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I)
    (hwalk : HasAugmentingWalk M₁ M₂ I) :
    ∃ I', M₁.Indep I' ∧ M₂.Indep I' ∧ I'.ncard = I.ncard + 1 := by
  classical
  have hex : ∃ n : ℕ, ∃ l : List α, l.length = n ∧ IsAugList M₁ M₂ I l := by
    obtain ⟨s, hs, t, ht, hst⟩ := hwalk
    obtain ⟨l, h1, h2, h3⟩ := exists_list_of_reflTransGen hst
    exact ⟨l.length, l, rfl, h1, ⟨s, hs, h2⟩, ⟨t, ht, h3⟩⟩
  obtain ⟨l, hlen, hl_chain, ⟨s₀, hs₀, hl_head⟩, ⟨t₀, ht₀, hl_last⟩⟩ := Nat.find_spec hex
  have hmin : ∀ l' : List α, IsAugList M₁ M₂ I l' → l.length ≤ l'.length := fun l' hl' ↦
    hlen ▸ Nat.find_min' hex ⟨l', rfl, hl'⟩
  have hl_pos : 0 < l.length := by cases l with | nil => simp at hl_head | cons _ _ => simp
  have hl0_eq : l[0] = s₀ := by
    rcases List.head?_eq_some_iff.mp hl_head with ⟨l', hl'⟩; subst hl'; rfl
  have hllast_eq : l[l.length - 1] = t₀ := by
    rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos hl_pos), Option.some.injEq,
      List.getLast_eq_getElem] at hl_last; exact hl_last
  have hno_chord : ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), i + 1 < j →
      ¬ (intersectionExchangeDigraph M₁ M₂ I).Adj l[i] l[j] := by
    intro i j hi hj hij hadj
    let l' := l.take (i + 1) ++ l.drop j
    have haug' : IsAugList M₁ M₂ I l' := by
      refine ⟨List.isChain_append.mpr ⟨hl_chain.take (i + 1), hl_chain.drop j, ?_⟩, ?_, ?_⟩
      · intro x hx y hy; rw [getLast?_take_succ_eq hi] at hx; rw [head?_drop_eq hj] at hy
        cases hx; cases hy; exact hadj
      · refine ⟨s₀, hs₀, ?_⟩
        rw [head?_append_of_ne_nil (List.ne_nil_of_length_pos (by simp [hi])), List.head?_take]
        simpa using hl_head
      · refine ⟨t₀, ht₀, ?_⟩
        rw [List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp [hj])),
          getLast?_drop_eq hj]; exact hl_last
    have hle := hmin l' haug'; simp [l', List.length_append, List.length_take,
      List.length_drop] at hle; omega
  have hno_mid_src : ∀ {i : ℕ}, 0 < i → (hi : i < l.length) →
      l[i] ∉ exchangeSourceSet M₁ M₂ I := fun {i} hi0 hi hmem ↦ by
    have hle := hmin (l.drop i) ⟨hl_chain.drop i, ⟨l[i], hmem, head?_drop_eq hi⟩,
      ⟨t₀, ht₀, (getLast?_drop_eq hi).trans hl_last⟩⟩
    simp [List.length_drop] at hle; omega
  have hno_mid_sink : ∀ {i : ℕ} (hi : i + 1 < l.length),
      (l[i]'(by omega)) ∉ exchangeSinkSet M₁ M₂ I := fun {i} hi hmem ↦ by
    have hle := hmin (l.take (i + 1)) ⟨hl_chain.take (i + 1),
      ⟨s₀, hs₀, by rw [List.head?_take]; simpa using hl_head⟩,
      ⟨l[i], hmem, getLast?_take_succ_eq (by omega)⟩⟩
    simp [List.length_take] at hle; omega
  have hparity : ∀ i, (hi : i < l.length) →
      (Even i → l[i] ∈ M₁.E \ I) ∧ (Odd i → l[i] ∈ I) := by
    intro i; induction i with
    | zero => intro _; exact ⟨fun _ ↦ hl0_eq ▸ ⟨hs₀.1.1.1, hs₀.1.2⟩, fun h ↦ absurd h (by decide)⟩
    | succ i ih =>
      intro hi; obtain ⟨hpe, hpo⟩ := ih (by omega)
      have hadj := List.isChain_iff_getElem.mp hl_chain i hi
      refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
      · have hliI := hpo (Nat.odd_iff.mpr (by have := Nat.even_iff.mp hev; omega))
        rcases intersectionExchangeDigraph_adj.mp hadj with ⟨_, h2, _⟩ | ⟨h1, _, _⟩
        exacts [h2, absurd hliI h1.2]
      · have hli_notI := (hpe (Nat.even_iff.mpr (by have := Nat.odd_iff.mp hodd; omega))).2
        rcases intersectionExchangeDigraph_adj.mp hadj with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
        exacts [absurd h1 hli_notI, h2]
  have hnodup : l.Nodup := by
    have haux : ∀ {a b : ℕ} (ha : a < l.length) (hb : b < l.length), a < b → l[a] ≠ l[b] := by
      intro a b ha hb hab heq
      have hne_succ : a + 1 ≠ b := by
        rintro rfl; have hadj := List.isChain_iff_getElem.mp hl_chain a hb; rw [heq] at hadj
        rcases intersectionExchangeDigraph_adj.mp hadj with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
        exacts [h2.2 h1, h1.2 h2]
      by_cases hblast : b + 1 = l.length
      · have hlb : l[b] = l[l.length - 1] := by congr 1; omega
        exact absurd (by rw [heq, hlb, hllast_eq]; exact ht₀ :
          l[a] ∈ exchangeSinkSet M₁ M₂ I) (hno_mid_sink (by omega))
      · have hb1 : b + 1 < l.length := by omega
        have hadj := List.isChain_iff_getElem.mp hl_chain b hb1; rw [← heq] at hadj
        exact absurd hadj (hno_chord ha hb1 (by omega))
    rw [List.nodup_iff_injective_getElem]; intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    rcases lt_trichotomy i j with hij | rfl | hij
    exacts [absurd heq (haux hi hj hij), rfl, absurd heq.symm (haux hj hi hij)]
  have hlast_even : Even (l.length - 1) := by
    by_contra hnot
    exact ht₀.1.2
      (hllast_eq ▸ (hparity (l.length - 1) (by omega)).2 (Nat.not_even_iff_odd.mp hnot))
  obtain ⟨k, hk⟩ := hlast_even; have hl_len : l.length = 2 * k + 1 := by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have h0_eq : s₀ = t₀ := by
      have hidx : l[0] = l[l.length - 1] := by congr 1; omega
      rw [← hl0_eq, ← hllast_eq, hidx]
    exact ⟨insert s₀ I, hs₀.2, h0_eq ▸ ht₀.2, ncard_insert_of_notMem hs₀.1.2 hI₁.finite⟩
  · let Lset : Set α := {x | x ∈ l}; let I' : Set α := (I \ Lset) ∪ (Lset \ I)
    let I₁ : Set α := insert s₀ I; let I₂ : Set α := insert t₀ I
    have hget_inj : ∀ {a b : ℕ} (ha : a < l.length) (hb : b < l.length),
        l[a] = l[b] → a = b := fun {a b} ha hb h ↦
      Fin.val_eq_of_eq ((List.nodup_iff_injective_getElem.mp hnodup)
        (show (fun x : Fin l.length ↦ l[x]) ⟨a, ha⟩ = (fun x : Fin l.length ↦ l[x]) ⟨b, hb⟩
          from h))
    let xseq : Fin k → α := fun j ↦ l[2 * j.1 + 1]
    let eseq : Fin (k + 1) → α := fun j ↦ l[2 * j.1]
    let yseq₁ : Fin k → α := fun j ↦ l[2 * j.1 + 2]
    let yseq₂ : Fin k → α := fun j ↦ l[2 * j.1]
    have hxI : ∀ j, xseq j ∈ I := fun j ↦
      (hparity (2 * j.1 + 1) (by omega)).2 (Nat.odd_iff.mpr (by omega))
    have hx_inj : Function.Injective xseq := fun _ _ h ↦ by
      ext; have := hget_inj (by omega) (by omega) h; omega
    have he_notI : ∀ j, eseq j ∈ M₁.E \ I := fun j ↦
      (hparity (2 * j.1) (by omega)).1 (Nat.even_iff.mpr (by omega))
    have he_inj : Function.Injective eseq := fun _ _ h ↦ by
      ext; have := hget_inj (by omega) (by omega) h; omega
    have hy₁E : ∀ j, yseq₁ j ∈ M₁.E \ I := fun j ↦ he_notI ⟨j.1 + 1, by omega⟩
    have hy₁_inj : Function.Injective yseq₁ := fun _ _ h ↦ by
      ext; have := hget_inj (by omega) (by omega) h; omega
    have hy₂E₂ : ∀ j, yseq₂ j ∈ M₂.E \ I := fun j ↦
      ⟨hE ▸ (he_notI j.castSucc).1, (he_notI j.castSucc).2⟩
    have hy₂_inj : Function.Injective yseq₂ := fun _ _ h ↦ by
      ext; have := hget_inj (by omega) (by omega) h; omega
    have hI_sdiff_I' : I \ I' = Set.range xseq := by
      ext z; simp only [I', Lset, mem_sdiff, mem_union, not_or, not_and, not_not,
        Set.mem_ofPred_eq, mem_range]
      refine ⟨fun ⟨hzI, h1, _⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ ⟨hxI j, fun _ ↦ List.getElem_mem _,
        fun _ ↦ hxI j⟩⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp (h1 hzI)
      have hm_odd : Odd m := by
        by_contra hnot; exact ((hparity m hm).1 (Nat.not_odd_iff_even.mp hnot)).2 hzI
      have hm_mod : m % 2 = 1 := Nat.odd_iff.mp hm_odd
      exact ⟨⟨m / 2, by omega⟩, by dsimp [xseq]; congr 1; omega⟩
    have hI'_sdiff_I : I' \ I = Set.range eseq := by
      ext z; simp only [I', Lset, mem_sdiff, mem_union, Set.mem_ofPred_eq, mem_range]
      refine ⟨fun ⟨h1, hzI⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ ⟨Or.inr ⟨List.getElem_mem _,
        (he_notI j).2⟩, (he_notI j).2⟩⟩
      rcases h1 with ⟨hzI', _⟩ | ⟨hzL, _⟩
      · exact absurd hzI' hzI
      · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hzL
        have hm_even : Even m := by
          by_contra hnot; exact hzI ((hparity m hm).2 (Nat.not_even_iff_odd.mp hnot))
        have hm_mod : m % 2 = 0 := Nat.even_iff.mp hm_even
        exact ⟨⟨m / 2, by omega⟩, by dsimp [eseq]; congr 1; omega⟩
    have hsdiff_left : ∀ {e₀ : α}, e₀ ∈ I' \ I → insert e₀ I \ I' = Set.range xseq :=
      fun {e₀} he₀ ↦ by
      rw [← hI_sdiff_I']; ext z; simp only [mem_sdiff, mem_insert_iff]
      exact ⟨fun ⟨hz, hzn⟩ ↦ ⟨hz.elim (fun h ↦ absurd (h ▸ he₀.1) hzn) id, hzn⟩,
        fun ⟨hz, hzn⟩ ↦ ⟨Or.inr hz, hzn⟩⟩
    have hs₀_mem : s₀ ∈ I' \ I := hI'_sdiff_I.symm.subset ⟨⟨0, by omega⟩, hl0_eq⟩
    have ht₀_mem : t₀ ∈ I' \ I :=
      hI'_sdiff_I.symm.subset ⟨⟨k, by omega⟩, by dsimp [eseq]; rw [← hllast_eq]; congr 1; omega⟩
    have hI'I₁_R : I' \ I₁ = Set.range yseq₁ := by
      ext z; simp only [I₁, mem_sdiff, mem_insert_iff, not_or, mem_range]
      refine ⟨fun ⟨hzI', hzs₀, hzI⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · obtain ⟨j, rfl⟩ := hI'_sdiff_I.subset ⟨hzI', hzI⟩
        have hj0 : j.1 ≠ 0 := fun h0 ↦ hzs₀ (by
          have hj' : j = 0 := Fin.ext h0; subst hj'; exact hl0_eq)
        exact ⟨⟨j.1 - 1, by omega⟩, by dsimp [yseq₁, eseq]; congr 1; omega⟩
      · subst hj; have hm := hI'_sdiff_I.symm.subset ⟨⟨j.1 + 1, by omega⟩, rfl⟩
        exact ⟨hm.1, fun h ↦ by
          have := hget_inj (by omega) hl_pos (h.trans hl0_eq.symm); omega, hm.2⟩
    have hI'I₂_R : I' \ I₂ = Set.range yseq₂ := by
      ext z; simp only [I₂, mem_sdiff, mem_insert_iff, not_or, mem_range]
      refine ⟨fun ⟨hzI', hzt₀, hzI⟩ ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · obtain ⟨j, rfl⟩ := hI'_sdiff_I.subset ⟨hzI', hzI⟩
        have hjk : j.1 ≠ k := fun _ ↦ hzt₀ (by dsimp [eseq]; rw [← hllast_eq]; congr 1; omega)
        exact ⟨⟨j.1, by omega⟩, rfl⟩
      · subst hj; have hm := hI'_sdiff_I.symm.subset ⟨j.castSucc, rfl⟩
        exact ⟨hm.1, fun h ↦ by
          have := hget_inj (by omega) (by omega) (h.trans hllast_eq.symm); omega, hm.2⟩
    have hM₁_I' : M₁.Indep I' := by
      refine indep_of_exchange_chain hI₁ hI₁.finite hs₀.1.1.1 hs₀.1.2 hs₀.2 xseq yseq₁ hxI hx_inj
        hy₁E hy₁_inj ?_ ?_ ?_ (hsdiff_left hs₀_mem) hI'I₁_R
      · intro j h; exact hno_mid_src (by omega) (by omega)
          ⟨⟨⟨(hy₁E j).1, hE ▸ (hy₁E j).1⟩, (hy₁E j).2⟩, h⟩
      · intro j; have hadj := List.isChain_iff_getElem.mp hl_chain (2 * j.1 + 1) (by omega)
        rcases intersectionExchangeDigraph_adj.mp hadj with ⟨_, _, h⟩ | ⟨h1, _, _⟩
        exacts [h, absurd h1.2 (not_not.mpr (hxI j))]
      · intro σ hσ; by_contra hne; obtain ⟨j, hj⟩ := exists_lt_of_perm_ne_one σ hne
        exact hno_chord (by omega) (by omega) (by have := Fin.lt_def.mp hj; omega)
          (Or.inl ⟨hxI j, hy₁E (σ j), hσ j⟩)
    have hM₂_I' : M₂.Indep I' := by
      refine indep_of_exchange_chain hI₂ hI₂.finite ht₀.1.1.2 ht₀.1.2 ht₀.2 xseq yseq₂ hxI hx_inj
        hy₂E₂ hy₂_inj ?_ ?_ ?_ (hsdiff_left ht₀_mem) hI'I₂_R
      · intro j h; have hj := j.isLt
        exact hno_mid_sink (i := 2 * j.1) (by omega)
          ⟨⟨⟨(he_notI ⟨j.1, by omega⟩).1, (hy₂E₂ j).1⟩, (hy₂E₂ j).2⟩, h⟩
      · intro j; have hadj := List.isChain_iff_getElem.mp hl_chain (2 * j.1) (by omega)
        rcases intersectionExchangeDigraph_adj.mp hadj with ⟨h1, _, _⟩ | ⟨_, _, h⟩
        exacts [absurd h1 (hy₂E₂ j).2, h]
      · intro π hπ; by_contra hne; obtain ⟨j, hj⟩ := exists_apply_lt_of_perm_ne_one π hne
        exact hno_chord (by omega) (by omega) (by have := Fin.lt_def.mp hj; omega)
          (Or.inr ⟨hy₂E₂ (π j), hxI j, hπ j⟩)
    refine ⟨I', hM₁_I', hM₂_I', ?_⟩
    have hcard_I := Set.ncard_inter_add_ncard_sdiff_eq_ncard I I' hI₁.finite
    have hcard_I' := Set.ncard_inter_add_ncard_sdiff_eq_ncard I' I hM₁_I'.finite
    rw [inter_comm I' I] at hcard_I'
    have hl_c : (I \ I').ncard = k := by
      rw [hI_sdiff_I', ncard_range_of_injective hx_inj, Nat.card_fin]
    have hr_c : (I' \ I).ncard = k + 1 := by
      rw [hI'_sdiff_I, ncard_range_of_injective he_inj, Nat.card_fin]
    change I'.ncard = I.ncard + 1; omega

/-- **Augmenting-Path Optimality Equivalence**: `I` has max size iff it has no augmenting walk. -/
theorem isGreatest_common_indep_iff_not_hasAugmentingWalk {M₁ M₂ : Matroid α}
    [M₁.Finite] [M₂.Finite] (hE : M₁.E = M₂.E) {I : Set α}
    (hI₁ : M₁.Indep I) (hI₂ : M₂.Indep I) :
    IsGreatest (Set.ncard '' {J | M₁.Indep J ∧ M₂.Indep J}) I.ncard ↔
      ¬ HasAugmentingWalk M₁ M₂ I := by
  refine ⟨fun hmax hwalk ↦ ?_, fun hno ↦ ?_⟩
  · obtain ⟨I', hI'₁, hI'₂, hcard⟩ := exists_augment_of_hasAugmentingWalk hE hI₁ hI₂ hwalk
    have hle := hmax.2 ⟨I', ⟨hI'₁, hI'₂⟩, rfl⟩; omega
  · obtain ⟨hUE, heq⟩ := augCutSet_card_eq_of_not_hasAugmentingWalk hE hI₁ hI₂ hno
    exact ⟨⟨I, ⟨hI₁, hI₂⟩, rfl⟩, fun _ ⟨J, ⟨hJ₁, hJ₂⟩, hJ⟩ ↦
      hJ ▸ heq ▸ hJ₁.ncard_le_rk_add_rk_compl hJ₂ (augCutSet M₁ M₂ I)⟩

/-- **Edmonds' Matroid Intersection Min–Max Theorem**: strong submodularity,
`sSup {|I|} = sInf (r₁(U) + r₂(E \ U))`, attainment, and augmenting-walk optimality equivalence. -/
theorem edmonds_matroidIntersection_minMax (M₁ M₂ : Matroid α) [M₁.Finite] [M₂.Finite]
    (hE : M₁.E = M₂.E) :
    (∀ A B : Set α, M₁.rk (A ∩ B) + M₁.rk (A ∪ B) ≤ M₁.rk A + M₁.rk B) ∧
    (∀ A B : Set α, M₂.rk (A ∩ B) + M₂.rk (A ∪ B) ≤ M₂.rk A + M₂.rk B) ∧
    sSup (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I}) =
      sInf ((fun U ↦ M₁.rk U + M₂.rk (M₁.E \ U)) '' {U | U ⊆ M₁.E}) ∧
    (∃ k, IsGreatest (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I}) k ∧
      IsLeast ((fun U ↦ M₁.rk U + M₂.rk (M₁.E \ U)) '' {U | U ⊆ M₁.E}) k) ∧
    (∀ I, M₁.Indep I → M₂.Indep I →
      (IsGreatest (Set.ncard '' {J | M₁.Indep J ∧ M₂.Indep J}) I.ncard ↔
        ¬ HasAugmentingWalk M₁ M₂ I)) := by
  have hne : (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I}).Nonempty :=
    ⟨0, ⟨∅, ⟨M₁.empty_indep, M₂.empty_indep⟩, ncard_empty α⟩⟩
  have hbdd : BddAbove (Set.ncard '' {I | M₁.Indep I ∧ M₂.Indep I}) :=
    ⟨M₁.E.ncard, fun _ ⟨_, ⟨hJ₁, _⟩, hJ⟩ ↦ hJ ▸ ncard_le_ncard hJ₁.subset_ground M₁.ground_finite⟩
  obtain ⟨I, ⟨hI₁, hI₂⟩, hIk⟩ := Nat.sSup_mem hne hbdd
  have hmax : IsGreatest (Set.ncard '' {J | M₁.Indep J ∧ M₂.Indep J}) I.ncard :=
    ⟨⟨I, ⟨hI₁, hI₂⟩, rfl⟩, fun _ hj ↦ hIk.symm ▸ le_csSup hbdd hj⟩
  have hno : ¬ HasAugmentingWalk M₁ M₂ I :=
    (isGreatest_common_indep_iff_not_hasAugmentingWalk hE hI₁ hI₂).mp hmax
  obtain ⟨hUE, heq⟩ := augCutSet_card_eq_of_not_hasAugmentingWalk hE hI₁ hI₂ hno
  have hmin : IsLeast ((fun U ↦ M₁.rk U + M₂.rk (M₁.E \ U)) '' {U | U ⊆ M₁.E}) I.ncard :=
    ⟨⟨augCutSet M₁ M₂ I, hUE, heq.symm⟩, fun _ ⟨U, _, hU⟩ ↦
      hU ▸ hI₁.ncard_le_rk_add_rk_compl hI₂ U⟩
  exact ⟨fun A B ↦ M₁.rk_submod A B, fun A B ↦ M₂.rk_submod A B,
    hmax.csSup_eq.trans hmin.csInf_eq.symm, ⟨I.ncard, hmax, hmin⟩,
    fun J hJ₁ hJ₂ ↦ isGreatest_common_indep_iff_not_hasAugmentingWalk hE hJ₁ hJ₂⟩

end MatroidIntersection

/-! ### 2. Edmonds–Fulkerson Matroid Union, Covering, and Base Packing -/

section MatroidUnion

private lemma indexedUnion_rk_le_sum_ncard {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).Finite] {X U : Set α} (hXfin : X.Finite) (hUfin : U.Finite) :
    (Matroid.indexedUnion M).rk X ≤ (∑ i, (M i).rk U) + (X \ U).ncard := by
  have hle := Matroid.indexedUnion_eRk_le M X U
  have h1 : ((Matroid.indexedUnion M).rk X : ℕ∞) = (Matroid.indexedUnion M).eRk X :=
    cast_rk_eq ((Matroid.indexedUnion M).isRkFinite_of_finite hXfin)
  have h2 : ∀ i, ((M i).rk U : ℕ∞) = (M i).eRk U := fun i ↦
    cast_rk_eq ((M i).isRkFinite_of_finite hUfin)
  rw [← h1, Finset.sum_congr rfl (fun i _ ↦ (h2 i).symm), ← hXfin.sdiff.cast_ncard_eq,
    ← Nat.cast_sum, ← Nat.cast_add] at hle
  exact Nat.cast_le.mp hle

/-- Rank min–max attainment for finite-indexed matroid union `Matroid.indexedUnion M`. -/
theorem indexedUnion_rk_attainment {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).Finite] {X : Set α} (hX : X ⊆ ⋃ i, (M i).E) :
    (Matroid.indexedUnion M).rk X =
      sInf ((fun U ↦ (∑ i, (M i).rk U) + (X \ U).ncard) '' {U | U ⊆ X}) ∧
    ∃ U ⊆ X, IsLeast ((fun U ↦ (∑ i, (M i).rk U) + (X \ U).ncard) '' {U | U ⊆ X})
      ((Matroid.indexedUnion M).rk X) ∧
      (Matroid.indexedUnion M).rk X = (∑ i, (M i).rk U) + (X \ U).ncard := by
  have hXfin : X.Finite := (finite_iUnion fun i ↦ (M i).ground_finite).subset hX
  have hsInf := Matroid.indexedUnion_rk_eq M X; rw [inter_eq_left.mpr hX] at hsInf
  obtain ⟨U, hUX, hUeq⟩ := Matroid.exists_indexedUnion_eRk_eq M X
  have hUrk_nat : (Matroid.indexedUnion M).rk X = (∑ i, (M i).rk U) + (X \ U).ncard := by
    have h1 : ((Matroid.indexedUnion M).rk X : ℕ∞) = (Matroid.indexedUnion M).eRk X :=
      cast_rk_eq ((Matroid.indexedUnion M).isRkFinite_of_finite hXfin)
    have h2 : ∀ i, ((M i).rk U : ℕ∞) = (M i).eRk U := fun i ↦
      cast_rk_eq ((M i).isRkFinite_of_finite (hXfin.subset hUX))
    rw [hUeq, Finset.sum_congr rfl (fun i _ ↦ (h2 i).symm), ← hXfin.sdiff.cast_ncard_eq,
      ← Nat.cast_sum, ← Nat.cast_add] at h1
    exact Nat.cast_injective h1
  refine ⟨hsInf, U, hUX, ⟨⟨U, hUX, hUrk_nat.symm⟩, ?_⟩, hUrk_nat⟩
  rintro _ ⟨V, hVX, rfl⟩; exact indexedUnion_rk_le_sum_ncard M hXfin (hXfin.subset hVX)

/-- **Mixed-Matroid Covering Theorem**: `⋃ i, (M i).E` is covered by independent sets
`Is i` of `M i` iff `U.ncard ≤ ∑ i, (M i).rk U` for all `U ⊆ ⋃ i, (M i).E`. -/
theorem exists_mixed_indep_cover_iff {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).Finite] :
    (∃ Is : ι → Set α, (∀ i, (M i).Indep (Is i)) ∧ ⋃ i, Is i = ⋃ i, (M i).E) ↔
      ∀ U ⊆ ⋃ i, (M i).E, U.ncard ≤ ∑ i, (M i).rk U := by
  set E := ⋃ i, (M i).E; have hEfin : E.Finite := finite_iUnion fun i ↦ (M i).ground_finite
  have hind_iff : (Matroid.indexedUnion M).Indep E ↔
      ∃ Is : ι → Set α, (∀ i, (M i).Indep (Is i)) ∧ ⋃ i, Is i = E := by
    rw [Matroid.indexedUnion_indep_iff]; exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
  rw [← hind_iff]; refine ⟨fun hE_ind U hUE ↦ ?_, fun hall ↦ ?_⟩
  · have hle := indexedUnion_rk_le_sum_ncard M hEfin (hEfin.subset hUE)
    have hcard := ncard_sdiff_add_ncard_of_subset hUE hEfin; rw [hE_ind.rk_eq_ncard] at hle; omega
  · obtain ⟨-, U, hUE, -, hUeq⟩ := indexedUnion_rk_attainment M (X := E) Subset.rfl
    have hcard := ncard_sdiff_add_ncard_of_subset hUE hEfin; have hUle := hall U hUE
    obtain ⟨B, hB⟩ := (Matroid.indexedUnion M).exists_isBasis E
    have hB_card : B.ncard = E.ncard := by
      have h1 := hB.rk_eq_ncard
      have hle' : (Matroid.indexedUnion M).rk E ≤ E.ncard := Matroid.rk_le_ncard hEfin; omega
    rw [← eq_of_subset_of_ncard_le hB.subset hB_card.ge hEfin]; exact hB.indep

/-- **Edmonds' Matroid Covering Theorem**: `M.E` is covered by `k` independent sets iff
`∀ U ⊆ M.E, U.ncard ≤ k * M.rk U`. -/
theorem exists_indep_cover_ground_iff {α : Type*} (M : Matroid α) [M.Finite] (k : ℕ) :
    (∃ Is : Fin k → Set α, (∀ i, M.Indep (Is i)) ∧ ⋃ i, Is i = M.E) ↔
      ∀ U ⊆ M.E, U.ncard ≤ k * M.rk U := Matroid.exists_indep_iUnion_eq_ground_iff M k

/-- **Edmonds' Matroid Base Packing Theorem**: `M` has `k` pairwise disjoint bases iff
`∀ U ⊆ M.E, k * (M.rank - M.rk U) ≤ (M.E \ U).ncard`. -/
theorem exists_disjoint_bases_iff {α : Type*} (M : Matroid α) [M.Finite] (k : ℕ) :
    (∃ Bs : Fin k → Set α, (∀ i, M.IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs)) ↔
      ∀ U ⊆ M.E, k * (M.rank - M.rk U) ≤ (M.E \ U).ncard :=
  Matroid.exists_pairwiseDisjoint_isBase_iff M k

/-- **Edmonds–Fulkerson Matroid Union Rank, Covering, and Packing Theorem**. -/
theorem edmondsFulkerson_matroidUnion_rank {ι α : Type*} [Fintype ι] (M : ι → Matroid α)
    [∀ i, (M i).Finite] :
    (∀ X ⊆ ⋃ i, (M i).E,
      (Matroid.indexedUnion M).rk X =
        sInf ((fun U ↦ (∑ i, (M i).rk U) + (X \ U).ncard) '' {U | U ⊆ X}) ∧
      ∃ U ⊆ X, IsLeast ((fun U ↦ (∑ i, (M i).rk U) + (X \ U).ncard) '' {U | U ⊆ X})
        ((Matroid.indexedUnion M).rk X)) ∧
    ((∃ Is : ι → Set α, (∀ i, (M i).Indep (Is i)) ∧ ⋃ i, Is i = ⋃ i, (M i).E) ↔
      ∀ U ⊆ ⋃ i, (M i).E, U.ncard ≤ ∑ i, (M i).rk U) ∧
    (∀ (N : Matroid α) [N.Finite] (k : ℕ),
      ((∃ Is : Fin k → Set α, (∀ i, N.Indep (Is i)) ∧ ⋃ i, Is i = N.E) ↔
        ∀ U ⊆ N.E, U.ncard ≤ k * N.rk U) ∧
      ((∃ Bs : Fin k → Set α, (∀ i, N.IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs)) ↔
        ∀ U ⊆ N.E, k * (N.rank - N.rk U) ≤ (N.E \ U).ncard)) := by
  refine ⟨fun X hX ↦ ?_, exists_mixed_indep_cover_iff M, fun N _ k ↦
    ⟨exists_indep_cover_ground_iff N k, exists_disjoint_bases_iff N k⟩⟩
  obtain ⟨h1, U, hUX, h2, _⟩ := indexedUnion_rk_attainment M hX; exact ⟨h1, U, hUX, h2⟩

end MatroidUnion

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 4` matroid intersection witness demonstrating strict inequality
`sSup {|I|} = 1 < 2 = min M₁.rank M₂.rank`, achieved by `I = {0}` with explicit reachability cut
`augCutSet M₁ M₂ {0} = {0, 1, 2}` and `¬ HasAugmentingWalk M₁ M₂ {0}`. -/
theorem exists_edmondsIntersection_strict_lt_rank_fin_four :
    ∃ (M₁ M₂ : Matroid (Fin 4)) (_ : M₁.Finite) (_ : M₂.Finite),
      M₁.E = Set.univ ∧ M₂.E = Set.univ ∧
      M₁.rank = 2 ∧ M₂.rank = 2 ∧
      M₁.Indep ({0} : Set (Fin 4)) ∧ M₂.Indep ({0} : Set (Fin 4)) ∧
      ¬ HasAugmentingWalk M₁ M₂ ({0} : Set (Fin 4)) ∧
      augCutSet M₁ M₂ ({0} : Set (Fin 4)) = {0, 1, 2} ∧
      M₁.rk (augCutSet M₁ M₂ ({0} : Set (Fin 4))) +
        M₂.rk (M₁.E \ augCutSet M₁ M₂ ({0} : Set (Fin 4))) = 1 ∧
      IsGreatest (Set.ncard '' {J | M₁.Indep J ∧ M₂.Indep J}) 1 ∧
      IsLeast ((fun U ↦ M₁.rk U + M₂.rk (M₁.E \ U)) '' {U | U ⊆ M₁.E}) 1 ∧
      sSup (Set.ncard '' {J | M₁.Indep J ∧ M₂.Indep J}) = 1 ∧
      sSup (Set.ncard '' {J | M₁.Indep J ∧ M₂.Indep J}) < min M₁.rank M₂.rank := by
  let A : Set (Fin 4) := {0, 1, 2}
  let B : Set (Fin 4) := {3}
  have hdisj : Disjoint A B := by
    rw [disjoint_left]; intro x hxA hxB
    rcases hxA with rfl | rfl | rfl <;> exact absurd hxB (by simp [B])
  have hAB : A ∪ B = Set.univ := by
    ext x; simp only [mem_union, mem_univ, iff_true]
    fin_cases x
    · exact Or.inl (by simp [A])
    · exact Or.inl (by simp [A])
    · exact Or.inl (by simp [A])
    · exact Or.inr (by simp [B])
  have hdisj₁ : Disjoint (unifOn A 1).E (unifOn B 1).E := by simpa using hdisj
  have hdisj₂ : Disjoint (unifOn A 2).E (loopyOn B).E := by simpa using hdisj
  let M₁ : Matroid (Fin 4) := (unifOn A 1).disjointSum (unifOn B 1) hdisj₁
  let M₂ : Matroid (Fin 4) := (unifOn A 2).disjointSum (loopyOn B) hdisj₂
  have hfin₁ : M₁.Finite := ⟨Set.toFinite _⟩
  have hfin₂ : M₂.Finite := ⟨Set.toFinite _⟩
  have hAcard : A.encard = 3 := by
    have h : A = ({0, 1, 2} : Finset (Fin 4)) := by ext x; simp [A]
    rw [h, encard_coe_eq_coe_finsetCard]; decide
  have hBcard : B.encard = 1 := encard_singleton 3
  have hE₁ : M₁.E = Set.univ := by
    change ((unifOn A 1).disjointSum (unifOn B 1) hdisj₁).E = Set.univ
    rw [disjointSum_ground_eq, unifOn_ground, unifOn_ground, hAB]
  have hE₂ : M₂.E = Set.univ := by
    change ((unifOn A 2).disjointSum (loopyOn B) hdisj₂).E = Set.univ
    rw [disjointSum_ground_eq, unifOn_ground, loopyOn_ground, hAB]
  have hE : M₁.E = M₂.E := hE₁.trans hE₂.symm
  have hr₁ : M₁.rank = 2 := by
    change ((unifOn A 1).disjointSum (unifOn B 1) hdisj₁).rank = 2
    rw [disjointSum_rank]
    have h1 : (unifOn A 1).rank = 1 := by rw [rank_def, unifOn_eRank_eq, hAcard]; decide
    have h2 : (unifOn B 1).rank = 1 := by rw [rank_def, unifOn_eRank_eq, hBcard]; decide
    rw [h1, h2]
  have hr₂ : M₂.rank = 2 := by
    change ((unifOn A 2).disjointSum (loopyOn B) hdisj₂).rank = 2
    rw [disjointSum_rank]
    have h1 : (unifOn A 2).rank = 2 := by rw [rank_def, unifOn_eRank_eq, hAcard]; decide
    have h2 : (loopyOn B).rank = 0 := by rw [rank_def, eRank_loopyOn]; rfl
    rw [h1, h2]
  have h0B : ({0} : Set (Fin 4)) ∩ B = ∅ := by ext x; simp [B]
  have h0ind₁ : M₁.Indep ({0} : Set (Fin 4)) := by
    change ((unifOn A 1).disjointSum (unifOn B 1) hdisj₁).Indep {0}
    rw [disjointSum_indep_iff]
    refine ⟨?_, ?_, by simp [hAB]⟩
    · rw [unifOn_ground, unifOn_indep_iff]
      exact ⟨inter_subset_right, (encard_le_encard inter_subset_left).trans (by simp)⟩
    · rw [unifOn_ground, h0B, unifOn_indep_iff]
      exact ⟨empty_subset _, by simp⟩
  have h0ind₂ : M₂.Indep ({0} : Set (Fin 4)) := by
    change ((unifOn A 2).disjointSum (loopyOn B) hdisj₂).Indep {0}
    rw [disjointSum_indep_iff]
    refine ⟨?_, ?_, by simp [hAB]⟩
    · rw [unifOn_ground, unifOn_indep_iff]
      exact ⟨inter_subset_right, (encard_le_encard inter_subset_left).trans (by simp)⟩
    · rw [loopyOn_ground, h0B, loopyOn_indep_iff]
  have hsrc_eq : ∀ e : Fin 4, e ∈ exchangeSourceSet M₁ M₂ ({0} : Set (Fin 4)) ↔ e = 3 := by
    intro e
    rw [mem_exchangeSourceSet_iff, hE₁, hE₂, inter_self, mem_sdiff, mem_singleton_iff]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨hne0, hind⟩
      change ((unifOn A 1).disjointSum (unifOn B 1) hdisj₁).Indep (insert e {0}) at hind
      rw [disjointSum_indep_iff, unifOn_ground, unifOn_indep_iff] at hind
      fin_cases e
      · exact absurd rfl hne0
      · exfalso
        have hsub : ({1, 0} : Set (Fin 4)) ⊆ insert 1 {0} ∩ A := by
          intro x hx; rcases hx with rfl | rfl <;> simp [A]
        have hle := (encard_le_encard hsub).trans hind.1.2
        rw [encard_pair (by decide : (1 : Fin 4) ≠ 0)] at hle; exact absurd hle (by decide)
      · exfalso
        have hsub : ({2, 0} : Set (Fin 4)) ⊆ insert 2 {0} ∩ A := by
          intro x hx; rcases hx with rfl | rfl <;> simp [A]
        have hle := (encard_le_encard hsub).trans hind.1.2
        rw [encard_pair (by decide : (2 : Fin 4) ≠ 0)] at hle; exact absurd hle (by decide)
      · rfl
    · rintro rfl
      refine ⟨by decide, ?_⟩
      change ((unifOn A 1).disjointSum (unifOn B 1) hdisj₁).Indep (insert 3 {0})
      rw [disjointSum_indep_iff, unifOn_ground, unifOn_ground, unifOn_indep_iff, unifOn_indep_iff]
      have hiA : (insert (3 : Fin 4) {0}) ∩ A = {0} := by ext x; simp [A]; omega
      have hiB : (insert (3 : Fin 4) {0}) ∩ B = {3} := by ext x; simp [B]
      refine ⟨⟨inter_subset_right, by rw [hiA]; simp⟩, ⟨inter_subset_right, by rw [hiB]; simp⟩,
        by simp [hAB]⟩
  have hno_adj3 : ∀ v : Fin 4,
    ¬ (intersectionExchangeDigraph M₁ M₂ ({0} : Set (Fin 4))).Adj 3 v := by
    intro v hadj
    rw [intersectionExchangeDigraph_adj] at hadj
    rcases hadj with ⟨h3, _, _⟩ | ⟨_, hv0, hind⟩
    · exact absurd h3 (by decide)
    · rw [mem_singleton_iff] at hv0; subst hv0
      simp only [Set.sdiff_self, insert_empty_eq] at hind
      change ((unifOn A 2).disjointSum (loopyOn B) hdisj₂).Indep {3} at hind
      rw [disjointSum_indep_iff, loopyOn_ground, loopyOn_indep_iff] at hind
      have h3mem : (3 : Fin 4) ∈ ({3} : Set (Fin 4)) ∩ B := ⟨rfl, rfl⟩
      rw [hind.2.1] at h3mem; exact h3mem
  have hreach3 : ∀ s z : Fin 4, s ∈ exchangeSourceSet M₁ M₂ ({0} : Set (Fin 4)) →
      Relation.ReflTransGen (intersectionExchangeDigraph M₁ M₂ ({0} : Set (Fin 4))).Adj s z →
      z = 3 := by
    intro s z hs hsz
    rw [hsrc_eq] at hs; subst hs
    induction hsz with
    | refl => rfl
    | @tail b c _ hbc hb => subst hb; exact absurd hbc (hno_adj3 c)
  have hno_walk : ¬ HasAugmentingWalk M₁ M₂ ({0} : Set (Fin 4)) := by
    rintro ⟨s, hs, t, ht, hst⟩
    have ht3 : t = 3 := hreach3 s t hs hst
    subst ht3
    rw [mem_exchangeSinkSet_iff] at ht
    have ht2 := ht.2
    change ((unifOn A 2).disjointSum (loopyOn B) hdisj₂).Indep (insert 3 {0}) at ht2
    rw [disjointSum_indep_iff, loopyOn_ground, loopyOn_indep_iff] at ht2
    have h3mem : (3 : Fin 4) ∈ insert (3 : Fin 4) {0} ∩ B := ⟨Or.inl rfl, rfl⟩
    rw [ht2.2.1] at h3mem; exact h3mem
  have hcut_eq : augCutSet M₁ M₂ ({0} : Set (Fin 4)) = A := by
    ext z; rw [mem_augCutSet_iff, hE₁]; simp only [mem_univ, true_and]
    constructor
    · intro hnot
      by_contra hzA
      have hz3 : z = 3 := by fin_cases z <;> simp_all [A]
      subst hz3
      exact hnot ⟨3, (hsrc_eq 3).mpr rfl, .refl⟩
    · rintro hzA ⟨s, hs, hsz⟩
      have hz3 : z = 3 := hreach3 s z hs hsz
      subst hz3; exact absurd hzA (by simp [A])
  obtain ⟨_, hcut_card⟩ := augCutSet_card_eq_of_not_hasAugmentingWalk hE h0ind₁ h0ind₂ hno_walk
  rw [ncard_singleton] at hcut_card
  have hmax : IsGreatest (Set.ncard '' {J | M₁.Indep J ∧ M₂.Indep J}) 1 := by
    have := (isGreatest_common_indep_iff_not_hasAugmentingWalk hE h0ind₁ h0ind₂).mpr hno_walk
    rwa [ncard_singleton] at this
  have hmin : IsLeast ((fun U ↦ M₁.rk U + M₂.rk (M₁.E \ U)) '' {U | U ⊆ M₁.E}) 1 := by
    refine ⟨⟨augCutSet M₁ M₂ ({0} : Set (Fin 4)), augCutSet_subset_ground M₁ M₂ _, hcut_card.symm⟩,
      ?_⟩
    rintro _ ⟨U, _, rfl⟩
    have hle := h0ind₁.ncard_le_rk_add_rk_compl h0ind₂ U
    rwa [ncard_singleton] at hle
  refine ⟨M₁, M₂, hfin₁, hfin₂, hE₁, hE₂, hr₁, hr₂, h0ind₁, h0ind₂, hno_walk, hcut_eq,
    hcut_card.symm, hmax, hmin, hmax.csSup_eq, ?_⟩
  rw [hmax.csSup_eq, hr₁, hr₂]; decide

/-- Concrete `Fin 4` augmenting-walk witness where `I₀ = {0}` is inclusion-maximal as a common
independent set (`exchangeSourceSet` and `exchangeSinkSet` are disjoint), admits a length-2
augmenting walk `1 → 0 → 2`, and augments to an optimal common independent set `{1, 2}` of size `2`.
-/
theorem exists_hasAugmentingWalk_and_augment_fin_four :
    ∃ (M₁ M₂ : Matroid (Fin 4)) (_ : M₁.Finite) (_ : M₂.Finite),
      M₁.E = M₂.E ∧ M₁.rank = 2 ∧ M₂.rank = 2 ∧
      M₁.Indep ({0} : Set (Fin 4)) ∧ M₂.Indep ({0} : Set (Fin 4)) ∧
      (∀ e : Fin 4, e ∉ ({0} : Set (Fin 4)) →
        ¬ (M₁.Indep (insert e {0}) ∧ M₂.Indep (insert e {0}))) ∧
      (intersectionExchangeDigraph M₁ M₂ ({0} : Set (Fin 4))).Adj 1 0 ∧
      (intersectionExchangeDigraph M₁ M₂ ({0} : Set (Fin 4))).Adj 0 2 ∧
      HasAugmentingWalk M₁ M₂ ({0} : Set (Fin 4)) ∧
      M₁.Indep ({1, 2} : Set (Fin 4)) ∧ M₂.Indep ({1, 2} : Set (Fin 4)) ∧
      ({1, 2} : Set (Fin 4)).ncard = ({0} : Set (Fin 4)).ncard + 1 ∧
      ¬ HasAugmentingWalk M₁ M₂ ({1, 2} : Set (Fin 4)) := by
  let A₁ : Set (Fin 4) := {0, 2, 3}
  let B₁ : Set (Fin 4) := {1}
  let A₂ : Set (Fin 4) := {0, 1, 3}
  let B₂ : Set (Fin 4) := {2}
  have hdisj₁' : Disjoint A₁ B₁ := by
    rw [disjoint_left]; intro x hxA hxB
    rcases hxA with rfl | rfl | rfl <;> exact absurd hxB (by simp [B₁])
  have hdisj₂' : Disjoint A₂ B₂ := by
    rw [disjoint_left]; intro x hxA hxB
    rcases hxA with rfl | rfl | rfl <;> exact absurd hxB (by simp [B₂])
  have hAB₁ : A₁ ∪ B₁ = Set.univ := by
    ext x; simp only [mem_union, mem_univ, iff_true]
    fin_cases x <;> simp [A₁, B₁]
  have hAB₂ : A₂ ∪ B₂ = Set.univ := by
    ext x; simp only [mem_union, mem_univ, iff_true]
    fin_cases x <;> simp [A₂, B₂]
  have hdisj₁ : Disjoint (unifOn A₁ 1).E (unifOn B₁ 1).E := by simpa using hdisj₁'
  have hdisj₂ : Disjoint (unifOn A₂ 1).E (unifOn B₂ 1).E := by simpa using hdisj₂'
  let M₁ : Matroid (Fin 4) := (unifOn A₁ 1).disjointSum (unifOn B₁ 1) hdisj₁
  let M₂ : Matroid (Fin 4) := (unifOn A₂ 1).disjointSum (unifOn B₂ 1) hdisj₂
  have hfin₁ : M₁.Finite := ⟨Set.toFinite _⟩
  have hfin₂ : M₂.Finite := ⟨Set.toFinite _⟩
  have hE₁ : M₁.E = Set.univ := by
    change ((unifOn A₁ 1).disjointSum (unifOn B₁ 1) hdisj₁).E = Set.univ
    rw [disjointSum_ground_eq, unifOn_ground, unifOn_ground, hAB₁]
  have hE₂ : M₂.E = Set.univ := by
    change ((unifOn A₂ 1).disjointSum (unifOn B₂ 1) hdisj₂).E = Set.univ
    rw [disjointSum_ground_eq, unifOn_ground, unifOn_ground, hAB₂]
  have hE : M₁.E = M₂.E := hE₁.trans hE₂.symm
  have hA₁c : A₁.encard = 3 := by
    have h : A₁ = ({0, 2, 3} : Finset (Fin 4)) := by ext x; simp [A₁]
    rw [h, encard_coe_eq_coe_finsetCard]; decide
  have hA₂c : A₂.encard = 3 := by
    have h : A₂ = ({0, 1, 3} : Finset (Fin 4)) := by ext x; simp [A₂]
    rw [h, encard_coe_eq_coe_finsetCard]; decide
  have hB₁c : B₁.encard = 1 := encard_singleton 1
  have hB₂c : B₂.encard = 1 := encard_singleton 2
  have hr₁ : M₁.rank = 2 := by
    change ((unifOn A₁ 1).disjointSum (unifOn B₁ 1) hdisj₁).rank = 2
    rw [disjointSum_rank]
    have h1 : (unifOn A₁ 1).rank = 1 := by rw [rank_def, unifOn_eRank_eq, hA₁c]; decide
    have h2 : (unifOn B₁ 1).rank = 1 := by rw [rank_def, unifOn_eRank_eq, hB₁c]; decide
    rw [h1, h2]
  have hr₂ : M₂.rank = 2 := by
    change ((unifOn A₂ 1).disjointSum (unifOn B₂ 1) hdisj₂).rank = 2
    rw [disjointSum_rank]
    have h1 : (unifOn A₂ 1).rank = 1 := by rw [rank_def, unifOn_eRank_eq, hA₂c]; decide
    have h2 : (unifOn B₂ 1).rank = 1 := by rw [rank_def, unifOn_eRank_eq, hB₂c]; decide
    rw [h1, h2]
  have h0ind₁ : M₁.Indep ({0} : Set (Fin 4)) := by
    change ((unifOn A₁ 1).disjointSum (unifOn B₁ 1) hdisj₁).Indep {0}
    rw [disjointSum_indep_iff, unifOn_ground, unifOn_ground, unifOn_indep_iff, unifOn_indep_iff]
    have hiB : ({0} : Set (Fin 4)) ∩ B₁ = ∅ := by ext x; simp [B₁]
    exact ⟨⟨inter_subset_right, (encard_le_encard inter_subset_left).trans (by simp)⟩,
      ⟨inter_subset_right, by rw [hiB]; simp⟩, by simp [hAB₁]⟩
  have h0ind₂ : M₂.Indep ({0} : Set (Fin 4)) := by
    change ((unifOn A₂ 1).disjointSum (unifOn B₂ 1) hdisj₂).Indep {0}
    rw [disjointSum_indep_iff, unifOn_ground, unifOn_ground, unifOn_indep_iff, unifOn_indep_iff]
    have hiB : ({0} : Set (Fin 4)) ∩ B₂ = ∅ := by ext x; simp [B₂]
    exact ⟨⟨inter_subset_right, (encard_le_encard inter_subset_left).trans (by simp)⟩,
      ⟨inter_subset_right, by rw [hiB]; simp⟩, by simp [hAB₂]⟩
  have hmax_0 : ∀ e : Fin 4, e ∉ ({0} : Set (Fin 4)) →
      ¬ (M₁.Indep (insert e {0}) ∧ M₂.Indep (insert e {0})) := by
    intro e he ⟨h1, h2⟩
    change ((unifOn A₁ 1).disjointSum (unifOn B₁ 1) hdisj₁).Indep (insert e {0}) at h1
    change ((unifOn A₂ 1).disjointSum (unifOn B₂ 1) hdisj₂).Indep (insert e {0}) at h2
    rw [disjointSum_indep_iff, unifOn_ground, unifOn_indep_iff] at h1 h2
    fin_cases e
    · exact absurd rfl he
    · have hsub : ({1, 0} : Set (Fin 4)) ⊆ insert 1 {0} ∩ A₂ := by
        intro x hx; rcases hx with rfl | rfl <;> simp [A₂]
      have hle := (encard_le_encard hsub).trans h2.1.2
      rw [encard_pair (by decide : (1 : Fin 4) ≠ 0)] at hle; exact absurd hle (by decide)
    · have hsub : ({2, 0} : Set (Fin 4)) ⊆ insert 2 {0} ∩ A₁ := by
        intro x hx; rcases hx with rfl | rfl <;> simp [A₁]
      have hle := (encard_le_encard hsub).trans h1.1.2
      rw [encard_pair (by decide : (2 : Fin 4) ≠ 0)] at hle; exact absurd hle (by decide)
    · have hsub : ({3, 0} : Set (Fin 4)) ⊆ insert 3 {0} ∩ A₁ := by
        intro x hx; rcases hx with rfl | rfl <;> simp [A₁]
      have hle := (encard_le_encard hsub).trans h1.1.2
      rw [encard_pair (by decide : (3 : Fin 4) ≠ 0)] at hle; exact absurd hle (by decide)
  have h1ind₁ : M₁.Indep (insert (1 : Fin 4) {0}) := by
    change ((unifOn A₁ 1).disjointSum (unifOn B₁ 1) hdisj₁).Indep (insert 1 {0})
    rw [disjointSum_indep_iff, unifOn_ground, unifOn_ground, unifOn_indep_iff, unifOn_indep_iff]
    have hiA : insert (1 : Fin 4) {0} ∩ A₁ = {0} := by ext x; simp [A₁]; omega
    have hiB : insert (1 : Fin 4) {0} ∩ B₁ = {1} := by ext x; simp [B₁]
    exact ⟨⟨inter_subset_right, by rw [hiA]; simp⟩, ⟨inter_subset_right, by rw [hiB]; simp⟩,
      by simp [hAB₁]⟩
  have h2ind₂ : M₂.Indep (insert (2 : Fin 4) {0}) := by
    change ((unifOn A₂ 1).disjointSum (unifOn B₂ 1) hdisj₂).Indep (insert 2 {0})
    rw [disjointSum_indep_iff, unifOn_ground, unifOn_ground, unifOn_indep_iff, unifOn_indep_iff]
    have hiA : insert (2 : Fin 4) {0} ∩ A₂ = {0} := by ext x; simp [A₂]; omega
    have hiB : insert (2 : Fin 4) {0} ∩ B₂ = {2} := by ext x; simp [B₂]
    exact ⟨⟨inter_subset_right, by rw [hiA]; simp⟩, ⟨inter_subset_right, by rw [hiB]; simp⟩,
      by simp [hAB₂]⟩
  have hadj10 : (intersectionExchangeDigraph M₁ M₂ ({0} : Set (Fin 4))).Adj 1 0 := by
    rw [intersectionExchangeDigraph_adj]
    refine Or.inr ⟨⟨hE₂ ▸ mem_univ _, by decide⟩, rfl, ?_⟩
    simp only [sdiff_self, insert_empty_eq]
    change ((unifOn A₂ 1).disjointSum (unifOn B₂ 1) hdisj₂).Indep {1}
    rw [disjointSum_indep_iff, unifOn_ground, unifOn_ground, unifOn_indep_iff, unifOn_indep_iff]
    have hiB : ({1} : Set (Fin 4)) ∩ B₂ = ∅ := by ext x; simp [B₂]
    exact ⟨⟨inter_subset_right, (encard_le_encard inter_subset_left).trans (by simp)⟩,
      ⟨inter_subset_right, by rw [hiB]; simp⟩, by simp [hAB₂]⟩
  have hadj02 : (intersectionExchangeDigraph M₁ M₂ ({0} : Set (Fin 4))).Adj 0 2 := by
    rw [intersectionExchangeDigraph_adj]
    refine Or.inl ⟨rfl, ⟨hE₁ ▸ mem_univ _, by decide⟩, ?_⟩
    simp only [sdiff_self, insert_empty_eq]
    change ((unifOn A₁ 1).disjointSum (unifOn B₁ 1) hdisj₁).Indep {2}
    rw [disjointSum_indep_iff, unifOn_ground, unifOn_ground, unifOn_indep_iff, unifOn_indep_iff]
    have hiB : ({2} : Set (Fin 4)) ∩ B₁ = ∅ := by ext x; simp [B₁]
    exact ⟨⟨inter_subset_right, (encard_le_encard inter_subset_left).trans (by simp)⟩,
      ⟨inter_subset_right, by rw [hiB]; simp⟩, by simp [hAB₁]⟩
  have hwalk0 : HasAugmentingWalk M₁ M₂ ({0} : Set (Fin 4)) := by
    refine ⟨1, ⟨⟨⟨hE₁ ▸ mem_univ _, hE₂ ▸ mem_univ _⟩, by decide⟩, h1ind₁⟩,
      2, ⟨⟨⟨hE₁ ▸ mem_univ _, hE₂ ▸ mem_univ _⟩, by decide⟩, h2ind₂⟩, ?_⟩
    exact (Relation.ReflTransGen.single hadj10).tail hadj02
  have h12ind₁ : M₁.Indep ({1, 2} : Set (Fin 4)) := by
    change ((unifOn A₁ 1).disjointSum (unifOn B₁ 1) hdisj₁).Indep {1, 2}
    rw [disjointSum_indep_iff, unifOn_ground, unifOn_ground, unifOn_indep_iff, unifOn_indep_iff]
    have hiA : ({1, 2} : Set (Fin 4)) ∩ A₁ = {2} := by ext x; simp [A₁]; omega
    have hiB : ({1, 2} : Set (Fin 4)) ∩ B₁ = {1} := by ext x; simp [B₁]
    exact ⟨⟨inter_subset_right, by rw [hiA]; simp⟩, ⟨inter_subset_right, by rw [hiB]; simp⟩,
      by simp [hAB₁]⟩
  have h12ind₂ : M₂.Indep ({1, 2} : Set (Fin 4)) := by
    change ((unifOn A₂ 1).disjointSum (unifOn B₂ 1) hdisj₂).Indep {1, 2}
    rw [disjointSum_indep_iff, unifOn_ground, unifOn_ground, unifOn_indep_iff, unifOn_indep_iff]
    have hiA : ({1, 2} : Set (Fin 4)) ∩ A₂ = {1} := by ext x; simp [A₂]; omega
    have hiB : ({1, 2} : Set (Fin 4)) ∩ B₂ = {2} := by ext x; simp [B₂]
    exact ⟨⟨inter_subset_right, by rw [hiA]; simp⟩, ⟨inter_subset_right, by rw [hiB]; simp⟩,
      by simp [hAB₂]⟩
  have hcard12 : ({1, 2} : Set (Fin 4)).ncard = ({0} : Set (Fin 4)).ncard + 1 := by
    rw [ncard_pair (by decide : (1 : Fin 4) ≠ 2), ncard_singleton]
  have hno_walk12 : ¬ HasAugmentingWalk M₁ M₂ ({1, 2} : Set (Fin 4)) := by
    rw [← isGreatest_common_indep_iff_not_hasAugmentingWalk hE h12ind₁ h12ind₂]
    refine ⟨⟨{1, 2}, ⟨h12ind₁, h12ind₂⟩, rfl⟩, ?_⟩
    rintro _ ⟨J, ⟨hJ₁, _⟩, rfl⟩
    have hle := (Matroid.Indep.rk_eq_ncard hJ₁).symm.trans_le (M₁.rk_le_rank J)
    rw [hr₁] at hle; rw [ncard_pair (by decide : (1 : Fin 4) ≠ 2)]; exact hle
  exact ⟨M₁, M₂, hfin₁, hfin₂, hE, hr₁, hr₂, h0ind₁, h0ind₂, hmax_0, hadj10, hadj02, hwalk0,
    h12ind₁, h12ind₂, hcard12, hno_walk12⟩

/-- Concrete covering, base-packing, mixed-covering, and strict rank-subadditivity witnesses on
`unif 2 5` (`Fin 5`). -/
theorem unif_two_five_covering_packing_and_union_witness :
    (∃ Is : Fin 3 → Set (Fin 5),
      (∀ i, (unif 2 5).Indep (Is i)) ∧ ⋃ i, Is i = (unif 2 5).E) ∧
    (¬ ∃ Is : Fin 2 → Set (Fin 5),
      (∀ i, (unif 2 5).Indep (Is i)) ∧ ⋃ i, Is i = (unif 2 5).E) ∧
    (∃ Bs : Fin 2 → Set (Fin 5),
      (∀ i, (unif 2 5).IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs)) ∧
    (¬ ∃ Bs : Fin 3 → Set (Fin 5),
      (∀ i, (unif 2 5).IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs)) ∧
    (let M_cov : Fin 3 → Matroid (Fin 5) := ![unif 2 5, unif 2 5, unif 1 5];
      ∃ Is : Fin 3 → Set (Fin 5),
        (∀ i, (M_cov i).Indep (Is i)) ∧ ⋃ i, Is i = ⋃ i, (M_cov i).E) ∧
    (let M_pair : Fin 2 → Matroid (Fin 5) := ![unif 2 5, unif 2 5];
      ¬ ∃ Is : Fin 2 → Set (Fin 5),
        (∀ i, (M_pair i).Indep (Is i)) ∧ ⋃ i, Is i = ⋃ i, (M_pair i).E) ∧
    (let M : Fin 3 → Matroid (Fin 5) := fun _ ↦ unif 2 5;
      (Matroid.indexedUnion M).E = Set.univ ∧
      (Matroid.indexedUnion M).rank = 5 ∧
      (∑ i : Fin 3, (M i).rank) = 6 ∧
      (Matroid.indexedUnion M).rank < ∑ i : Fin 3, (M i).rank) := by
  have huniv_card : (Set.univ : Set (Fin 5)).ncard = 5 := by rw [ncard_univ, Nat.card_fin]
  have hcov3 : ∃ Is : Fin 3 → Set (Fin 5),
      (∀ i, (unif 2 5).Indep (Is i)) ∧ ⋃ i, Is i = (unif 2 5).E := by
    rw [exists_indep_cover_ground_iff (unif 2 5) 3]
    intro U hUE
    rw [unif_rk_eq]
    have hU5 : U.ncard ≤ 5 := by
      simpa [huniv_card] using ncard_le_ncard (subset_univ U) finite_univ
    omega
  have hnocov2 : ¬ ∃ Is : Fin 2 → Set (Fin 5),
      (∀ i, (unif 2 5).Indep (Is i)) ∧ ⋃ i, Is i = (unif 2 5).E := by
    rw [exists_indep_cover_ground_iff (unif 2 5) 2]
    intro hall
    have hle := hall Set.univ (by simp [unif_ground])
    rw [unif_rk_eq, huniv_card] at hle; omega
  have hpack2 : ∃ Bs : Fin 2 → Set (Fin 5),
      (∀ i, (unif 2 5).IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs) := by
    rw [exists_disjoint_bases_iff (unif 2 5) 2]
    intro U _
    rw [unif_ground, unif_rank_eq, unif_rk_eq]
    have hsplit := ncard_sdiff_add_ncard_of_subset (subset_univ U)
      (finite_univ : (Set.univ : Set (Fin 5)).Finite)
    rw [huniv_card] at hsplit; omega
  have hnopack3 : ¬ ∃ Bs : Fin 3 → Set (Fin 5),
      (∀ i, (unif 2 5).IsBase (Bs i)) ∧ Pairwise (Disjoint on Bs) := by
    rw [exists_disjoint_bases_iff (unif 2 5) 3]
    intro hall
    have hle := hall ∅ (empty_subset _)
    rw [unif_ground, unif_rank_eq, unif_rk_eq, ncard_empty, sdiff_empty, huniv_card] at hle
    omega
  have hmix_cov : (∃ Is : Fin 3 → Set (Fin 5),
      (∀ i, (![unif 2 5, unif 2 5, unif 1 5] i).Indep (Is i)) ∧
        ⋃ i, Is i = ⋃ i, (![unif 2 5, unif 2 5, unif 1 5] i).E) := by
    rw [exists_mixed_indep_cover_iff ![unif 2 5, unif 2 5, unif 1 5]]
    intro U _
    rw [Fin.sum_univ_three]
    change U.ncard ≤ (unif 2 5).rk U + (unif 2 5).rk U + (unif 1 5).rk U
    rw [unif_rk_eq, unif_rk_eq]
    have hU5 : U.ncard ≤ 5 := by
      simpa [huniv_card] using ncard_le_ncard (subset_univ U) finite_univ
    omega
  have hmix_nocov : ¬ ∃ Is : Fin 2 → Set (Fin 5),
      (∀ i, (![unif 2 5, unif 2 5] i).Indep (Is i)) ∧
        ⋃ i, Is i = ⋃ i, (![unif 2 5, unif 2 5] i).E := by
    rw [exists_mixed_indep_cover_iff ![unif 2 5, unif 2 5]]
    intro hall
    have hEuniv : ⋃ i : Fin 2, (![unif 2 5, unif 2 5] i).E = Set.univ := by
      ext x; simp [Fin.exists_fin_two, unif_ground]
    have hle := hall Set.univ (hEuniv ▸ Subset.rfl)
    rw [Fin.sum_univ_two] at hle
    change (Set.univ : Set (Fin 5)).ncard ≤ (unif 2 5).rk Set.univ + (unif 2 5).rk Set.univ at hle
    rw [unif_rk_eq, huniv_card] at hle; omega
  let M : Fin 3 → Matroid (Fin 5) := fun _ ↦ unif 2 5
  have hME : (Matroid.indexedUnion M).E = Set.univ := by
    rw [indexedUnion_ground]
    ext x; simp [M, unif_ground]
  have hMrank : (Matroid.indexedUnion M).rank = 5 := by
    have hind : (Matroid.indexedUnion M).Indep Set.univ := by
      rw [indexedUnion_indep_iff]
      obtain ⟨Is, hIs, hU⟩ := hcov3
      refine ⟨Is, hIs, ?_⟩
      simpa [unif_ground] using hU.symm
    have hbase : (Matroid.indexedUnion M).IsBase Set.univ :=
      hind.isBase_of_ground_subset_closure (by rw [hME]; exact subset_closure _ _)
    rw [← hbase.ncard_eq_rank, huniv_card]
  have hMsum : (∑ i : Fin 3, (M i).rank) = 6 := by
    rw [Fin.sum_univ_three]; simp [M, unif_rank_eq]
  exact ⟨hcov3, hnocov2, hpack2, hnopack3, hmix_cov, hmix_nocov, hME, hMrank, hMsum,
    by change (Matroid.indexedUnion M).rank < ∑ i : Fin 3, (M i).rank; rw [hMrank, hMsum]; decide⟩

end Witnesses

end Combinatorics.ZaslavskyWhitneyEdmonds
