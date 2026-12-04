module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.List.FinRange
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Promotion and Evacuation of Labeled Graphs

Foundational theory of promotion and evacuation for finite labeled graphs (Malvenuto–Reutenauer,
*Evacuation of labelled graphs*, Discrete Mathematics 132 (1994), 137–143) on canonical Mathlib
`SimpleGraph (Fin h)` and `SimpleGraph α` carriers:

1. **Promotion track of a labeled graph (`PaperLib.SimpleGraph.promotionTrack`)**: greedy strictly
   increasing path starting at vertex `0` and advancing at each step to the least greater neighbor,
   together with its structural invariants and uniqueness characterization
   `promotionTrack_eq_of_spec`.
2. **Graph promotion permutation (`PaperLib.SimpleGraph.promotionPerm`)**: bijection
   `Equiv.Perm (Fin h)` shifting off-track vertices down by one, mapping each non-final track
   vertex `v_a` to `v_{a + 1} - 1`, and sending the final track vertex to `h - 1`.
3. **Sequence promotion and adjacent swap operators (`PaperLib.SimpleGraph.promoteSeq`,
   `PaperLib.SimpleGraph.adjSwapPerm`, `PaperLib.SimpleGraph.swapStep`)**: action on sequences
   `f : Fin h → α` via the pullback graph `Γ.comap f`, involutivity and distant commutation of
   adjacent swap operators, and Malvenuto–Reutenauer's sweep factorization
   `promoteSeq_eq_fold_swapStep`.
4. **Prefix promotion, evacuation, and subgraph track invariance
   (`PaperLib.SimpleGraph.prefixPromoteSeq`, `PaperLib.SimpleGraph.evacuatePrefixSeq`,
   `PaperLib.SimpleGraph.evacuateSeq`)**: general evacuation involution lemma
   `involutive_evacuate_of_involutive_comm`, Malvenuto–Reutenauer's evacuation involution theorem
   `evacuateSeq_involutive`, permutation/injectivity/range preservation, and the subgraph
   intermediate-neighbor track-equality criterion `promotionTrack_eq_of_le_of_intermediate`.
5. **Non-vacuity witnesses**: explicit computations on `Fin 3` and `Fin 4` demonstrating nontrivial
   tracks, non-identity promotion permutations, non-identity involutive evacuation, and strict
   subgraphs with distinct tracks and distinct promotion permutations.

## Main declarations

- `PaperLib.SimpleGraph.promotionTrack`, `promotionTrack_zero`, `promotionTrack_ne_nil`,
  `promotionTrack_head`, `zero_mem_promotionTrack`, `promotionTrack_pairwise_lt`,
  `promotionTrack_nodup`, `promotionTrack_adj_succ`, `promotionTrack_min_succ`,
  `promotionTrack_last_maximal`, `promotionTrack_eq_of_spec`
- `PaperLib.SimpleGraph.promotionPerm`, `promotionPerm_zero`, `promotionPerm_apply_of_notMem`,
  `promotionPerm_apply_track`, `promotionPerm_apply_track_last`,
  `promotionPerm_eq_of_promotionTrack_eq`
- `PaperLib.SimpleGraph.promoteSeq`, `PaperLib.SimpleGraph.adjSwapPerm`,
  `PaperLib.SimpleGraph.swapStep`, `swapStep_involutive`, `swapStep_comm`,
  `promoteSeq_eq_fold_swapStep`
- `PaperLib.SimpleGraph.prefixPromoteSeq`, `prefixPromoteSeq_zero`, `prefixPromoteSeq_one`,
  `prefixPromoteSeq_self`, `prefixPromoteSeq_eq_fold_swapStep`,
  `PaperLib.SimpleGraph.sweepFwd`, `PaperLib.SimpleGraph.evacuateOp`,
  `involutive_evacuate_of_involutive_comm`, `PaperLib.SimpleGraph.evacuatePrefixSeq`,
  `PaperLib.SimpleGraph.evacuateSeq`, `evacuateSeq_involutive`
- `exists_perm_promoteSeq`, `promoteSeq_injective_iff`, `range_promoteSeq`,
  `exists_perm_prefixPromoteSeq`, `prefixPromoteSeq_injective_iff`, `range_prefixPromoteSeq`,
  `exists_perm_evacuateSeq`, `evacuateSeq_injective_iff`, `range_evacuateSeq`
- `promotionTrack_eq_of_le_of_intermediate`, `promotionPerm_eq_of_le_of_intermediate`,
  `promoteSeq_eq_of_le_of_intermediate`
-/

public section

open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Track of a labeled graph -/

section PromotionTrack

variable {h : ℕ}

private noncomputable def nextTrackSet (G : SimpleGraph (Fin h)) (v : Fin h) : Finset (Fin h) :=
  @Finset.filter (Fin h) (fun j ↦ v < j ∧ G.Adj v j) (Classical.decPred _) Finset.univ

private lemma mem_nextTrackSet {G : SimpleGraph (Fin h)} {v j : Fin h} :
    j ∈ nextTrackSet G v ↔ v < j ∧ G.Adj v j := by
  simp [nextTrackSet]

private noncomputable def nextTrackVertex (G : SimpleGraph (Fin h)) (v : Fin h) :
    Option (Fin h) :=
  if hs : (nextTrackSet G v).Nonempty then some ((nextTrackSet G v).min' hs) else none

private lemma nextTrackVertex_eq_some_iff {G : SimpleGraph (Fin h)} {v w : Fin h} :
    nextTrackVertex G v = some w ↔
      v < w ∧ G.Adj v w ∧ ∀ j : Fin h, v < j → G.Adj v j → w ≤ j := by
  unfold nextTrackVertex
  split_ifs with hs
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      have hmem := mem_nextTrackSet.mp (Finset.min'_mem _ hs)
      exact ⟨hmem.1, hmem.2, fun j hj hadj ↦ Finset.min'_le _ j (mem_nextTrackSet.mpr ⟨hj, hadj⟩)⟩
    · rintro ⟨hvw, hadj, hmin⟩
      have hmem := mem_nextTrackSet.mp (Finset.min'_mem _ hs)
      exact le_antisymm (Finset.min'_le _ w (mem_nextTrackSet.mpr ⟨hvw, hadj⟩))
        (hmin _ hmem.1 hmem.2)
  · simp only [false_iff]
    exact fun ⟨hvw, hadj, _⟩ ↦ hs ⟨w, mem_nextTrackSet.mpr ⟨hvw, hadj⟩⟩

private lemma nextTrackVertex_eq_none_iff {G : SimpleGraph (Fin h)} {v : Fin h} :
    nextTrackVertex G v = none ↔ ∀ j : Fin h, v < j → ¬ G.Adj v j := by
  unfold nextTrackVertex
  split_ifs with hs
  · simp only [false_iff, not_forall, not_not]
    rcases hs with ⟨w, hw⟩
    exact ⟨w, (mem_nextTrackSet.mp hw).1, (mem_nextTrackSet.mp hw).2⟩
  · simp only [true_iff]
    exact fun j hj hadj ↦ hs ⟨j, mem_nextTrackSet.mpr ⟨hj, hadj⟩⟩

private noncomputable def promotionTrackFrom (G : SimpleGraph (Fin h)) (v : Fin h) :
    List (Fin h) :=
  match hnext : nextTrackVertex G v with
  | none => [v]
  | some w =>
      have : h - w.val < h - v.val := by
        have hv : v < w := (nextTrackVertex_eq_some_iff.mp hnext).1
        omega
      v :: promotionTrackFrom G w
termination_by h - v.val

private lemma promotionTrackFrom_eq_singleton_of_none {G : SimpleGraph (Fin h)} {v : Fin h}
    (hnext : nextTrackVertex G v = none) : promotionTrackFrom G v = [v] := by
  rw [promotionTrackFrom]; split <;> simp_all

private lemma promotionTrackFrom_eq_cons_of_some {G : SimpleGraph (Fin h)} {v w : Fin h}
    (hnext : nextTrackVertex G v = some w) :
    promotionTrackFrom G v = v :: promotionTrackFrom G w := by
  rw [promotionTrackFrom]; split <;> simp_all

private lemma promotionTrackFrom_ne_nil (G : SimpleGraph (Fin h)) (v : Fin h) :
    promotionTrackFrom G v ≠ [] := by
  cases hnext : nextTrackVertex G v with
  | none => simp [promotionTrackFrom_eq_singleton_of_none hnext]
  | some _ => simp [promotionTrackFrom_eq_cons_of_some hnext]

private lemma promotionTrackFrom_head (G : SimpleGraph (Fin h)) (v : Fin h) :
    (promotionTrackFrom G v).head (promotionTrackFrom_ne_nil G v) = v := by
  cases hnext : nextTrackVertex G v with
  | none => simp [promotionTrackFrom_eq_singleton_of_none hnext]
  | some _ => simp [promotionTrackFrom_eq_cons_of_some hnext]

private lemma promotionTrackFrom_ge (G : SimpleGraph (Fin h)) (v : Fin h) :
    ∀ u ∈ promotionTrackFrom G v, v ≤ u := by
  cases hnext : nextTrackVertex G v with
  | none => simp [promotionTrackFrom_eq_singleton_of_none hnext]
  | some w =>
      have hvw : v < w := (nextTrackVertex_eq_some_iff.mp hnext).1
      have : h - w.val < h - v.val := by omega
      rw [promotionTrackFrom_eq_cons_of_some hnext]
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact le_rfl
      · exact le_trans (le_of_lt hvw) (promotionTrackFrom_ge G w u hu')
termination_by h - v.val

private lemma promotionTrackFrom_pairwise_lt (G : SimpleGraph (Fin h)) (v : Fin h) :
    (promotionTrackFrom G v).Pairwise (· < ·) := by
  cases hnext : nextTrackVertex G v with
  | none => simp [promotionTrackFrom_eq_singleton_of_none hnext]
  | some w =>
      have hvw : v < w := (nextTrackVertex_eq_some_iff.mp hnext).1
      have : h - w.val < h - v.val := by omega
      rw [promotionTrackFrom_eq_cons_of_some hnext, List.pairwise_cons]
      exact ⟨fun u hu ↦ lt_of_lt_of_le hvw (promotionTrackFrom_ge G w u hu),
        promotionTrackFrom_pairwise_lt G w⟩
termination_by h - v.val

private lemma promotionTrackFrom_next_succ (G : SimpleGraph (Fin h)) (v : Fin h) :
    ∀ (a : ℕ) (ha : a + 1 < (promotionTrackFrom G v).length),
      nextTrackVertex G (promotionTrackFrom G v)[a] = some (promotionTrackFrom G v)[a + 1] := by
  cases hnext : nextTrackVertex G v with
  | none =>
      intro a ha
      simp [promotionTrackFrom_eq_singleton_of_none hnext] at ha
  | some w =>
      have hvw : v < w := (nextTrackVertex_eq_some_iff.mp hnext).1
      have : h - w.val < h - v.val := by omega
      have hcons := promotionTrackFrom_eq_cons_of_some hnext
      intro a ha
      cases a with
      | zero =>
          have h0 : (promotionTrackFrom G v)[0]'(by omega) = v := by simp [hcons]
          have h1 : (promotionTrackFrom G v)[1]'ha =
              (promotionTrackFrom G w)[0]'(by simp [hcons] at ha; omega) := by simp [hcons]
          have hhead := promotionTrackFrom_head G w
          rw [List.head_eq_getElem_zero] at hhead
          rw [h0, h1, hhead]
          exact hnext
      | succ a' =>
          have ha' : a' + 1 < (promotionTrackFrom G w).length := by simp [hcons] at ha; omega
          have h0 : (promotionTrackFrom G v)[a' + 1]'(by omega) =
              (promotionTrackFrom G w)[a']'(by omega) := by simp [hcons]
          have h1 : (promotionTrackFrom G v)[a' + 1 + 1]'ha =
              (promotionTrackFrom G w)[a' + 1]'ha' := by simp [hcons]
          rw [h0, h1]
          exact promotionTrackFrom_next_succ G w a' ha'
termination_by h - v.val

private lemma promotionTrackFrom_last_none (G : SimpleGraph (Fin h)) (v : Fin h) :
    nextTrackVertex G ((promotionTrackFrom G v).getLast (promotionTrackFrom_ne_nil G v)) =
      none := by
  cases hnext : nextTrackVertex G v with
  | none => simpa [promotionTrackFrom_eq_singleton_of_none hnext] using hnext
  | some w =>
      have hvw : v < w := (nextTrackVertex_eq_some_iff.mp hnext).1
      have : h - w.val < h - v.val := by omega
      have hcons := promotionTrackFrom_eq_cons_of_some hnext
      have hlast : (promotionTrackFrom G v).getLast (promotionTrackFrom_ne_nil G v) =
          (promotionTrackFrom G w).getLast (promotionTrackFrom_ne_nil G w) := by
        simp [hcons, List.getLast_cons (promotionTrackFrom_ne_nil G w)]
      rw [hlast]
      exact promotionTrackFrom_last_none G w
termination_by h - v.val

private lemma promotionTrackFrom_eq_of_spec (G : SimpleGraph (Fin h)) :
    ∀ (L : List (Fin h)) (v : Fin h) (hne : L ≠ []),
      L.head hne = v →
      L.Pairwise (· < ·) →
      (∀ (a : ℕ) (ha : a + 1 < L.length), G.Adj L[a] L[a + 1]) →
      (∀ (a : ℕ) (ha : a + 1 < L.length) {j : Fin h},
        L[a] < j → j < L[a + 1] → ¬ G.Adj L[a] j) →
      (∀ {j : Fin h}, L.getLast hne < j → ¬ G.Adj (L.getLast hne) j) →
      promotionTrackFrom G v = L
  | [], _, hne, _, _, _, _, _ => (hne rfl).elim
  | [x], v, _, hhead, _, _, _, hlast => by
      simp only [List.head_cons] at hhead
      subst hhead
      exact promotionTrackFrom_eq_singleton_of_none
        (nextTrackVertex_eq_none_iff.mpr fun j hj ↦ hlast (by simpa using hj))
  | x :: y :: rest, v, _, hhead, hpair, hadj, hmin, hlast => by
      simp only [List.head_cons] at hhead
      subst hhead
      have hnext : nextTrackVertex G x = some y := by
        rw [nextTrackVertex_eq_some_iff]
        refine ⟨(List.pairwise_cons.mp hpair).1 y (by simp), hadj 0 (by simp), fun j hj hadj' ↦ ?_⟩
        by_contra hlt
        push Not at hlt
        exact hmin 0 (by simp) hj hlt hadj'
      rw [promotionTrackFrom_eq_cons_of_some hnext]
      congr 1
      refine promotionTrackFrom_eq_of_spec G (y :: rest) y (List.cons_ne_nil _ _) rfl
        (List.pairwise_cons.mp hpair).2
        (fun a ha ↦ hadj (a + 1) (by simpa using ha))
        (fun a ha j h1 h2 ↦ hmin (a + 1) (by simpa using ha) h1 h2)
        (fun hj ↦ ?_)
      have hgl : (x :: y :: rest).getLast (List.cons_ne_nil _ _) =
          (y :: rest).getLast (List.cons_ne_nil _ _) :=
        List.getLast_cons (List.cons_ne_nil _ _)
      rw [← hgl]
      exact hlast (by simpa [hgl] using hj)

/-- The promotion track of a labeled simple graph `G` on `Fin h`: empty when `h = 0`, and
otherwise the greedy strictly increasing sequence starting at `0` where each successive vertex
is the least greater neighbor of the previous vertex in `G`. -/
noncomputable def promotionTrack (G : SimpleGraph (Fin h)) : List (Fin h) :=
  if hh : 0 < h then promotionTrackFrom G ⟨0, hh⟩ else []

/-- The promotion track of a graph on `Fin 0` is empty. -/
@[simp]
theorem promotionTrack_zero (G : SimpleGraph (Fin 0)) : (promotionTrack G) = [] := by
  simp [promotionTrack]

/-- The promotion track is empty if and only if `h = 0`. -/
theorem promotionTrack_eq_nil_iff (G : SimpleGraph (Fin h)) :
    (promotionTrack G) = [] ↔ h = 0 := by
  by_cases hh : 0 < h
  · simp [promotionTrack, hh, promotionTrackFrom_ne_nil, Nat.ne_of_gt hh]
  · have h0 : h = 0 := by omega
    subst h0; simp [promotionTrack]

/-- The promotion track of a graph on `Fin h` with `0 < h` is nonempty. -/
theorem promotionTrack_ne_nil (G : SimpleGraph (Fin h)) (hh : 0 < h) :
    (promotionTrack G) ≠ [] := by
  rw [ne_eq, promotionTrack_eq_nil_iff]; omega

/-- For `0 < h`, the promotion track of `G` starts at vertex `0`. -/
@[simp]
theorem promotionTrack_head (G : SimpleGraph (Fin h)) (hh : 0 < h) :
    (promotionTrack G).head ((promotionTrack_ne_nil G) hh) = ⟨0, hh⟩ := by
  simp [promotionTrack, hh, promotionTrackFrom_head]

/-- For `0 < h`, vertex `0` belongs to `(promotionTrack G)`. -/
theorem zero_mem_promotionTrack (G : SimpleGraph (Fin h)) (hh : 0 < h) :
    (⟨0, hh⟩ : Fin h) ∈ (promotionTrack G) := by
  rw [← (promotionTrack_head G) hh]
  exact List.head_mem ((promotionTrack_ne_nil G) hh)

/-- The vertices of `(promotionTrack G)` are strictly increasing. -/
theorem promotionTrack_pairwise_lt (G : SimpleGraph (Fin h)) :
    (promotionTrack G).Pairwise (· < ·) := by
  unfold promotionTrack
  split_ifs with hh
  · exact promotionTrackFrom_pairwise_lt G ⟨0, hh⟩
  · exact List.Pairwise.nil

/-- The vertices of `(promotionTrack G)` are pairwise distinct. -/
theorem promotionTrack_nodup (G : SimpleGraph (Fin h)) : (promotionTrack G).Nodup :=
  (promotionTrack_pairwise_lt G).imp ne_of_lt

/-- Indexing into `(promotionTrack G)` is strictly monotone. -/
theorem promotionTrack_strictMono (G : SimpleGraph (Fin h)) {a b : ℕ}
    (ha : a < (promotionTrack G).length) (hb : b < (promotionTrack G).length) (hab : a < b) :
    (promotionTrack G)[a] < (promotionTrack G)[b] :=
  List.pairwise_iff_getElem.mp (promotionTrack_pairwise_lt G) a b ha hb hab

/-- Consecutive vertices of `(promotionTrack G)` are strictly increasing and adjacent in `G`. -/
theorem promotionTrack_adj_succ (G : SimpleGraph (Fin h)) (a : ℕ)
    (ha : a + 1 < (promotionTrack G).length) :
    (promotionTrack G)[a] < (promotionTrack G)[a + 1] ∧
      G.Adj (promotionTrack G)[a] (promotionTrack G)[a + 1] := by
  by_cases hh : 0 < h
  · have htrack : (promotionTrack G) = promotionTrackFrom G ⟨0, hh⟩ := by simp [promotionTrack, hh]
    have ha' : a + 1 < (promotionTrackFrom G ⟨0, hh⟩).length := by simpa [htrack] using ha
    have hspec := nextTrackVertex_eq_some_iff.mp (promotionTrackFrom_next_succ G ⟨0, hh⟩ a ha')
    simpa [htrack] using ⟨hspec.1, hspec.2.1⟩
  · simp [promotionTrack, hh] at ha

/-- No vertex strictly between consecutive vertices of `(promotionTrack G)` is adjacent in `G`
to the earlier vertex. -/
theorem promotionTrack_min_succ (G : SimpleGraph (Fin h)) (a : ℕ)
    (ha : a + 1 < (promotionTrack G).length) {j : Fin h}
    (h1 : (promotionTrack G)[a] < j) (h2 : j < (promotionTrack G)[a + 1]) :
    ¬ G.Adj (promotionTrack G)[a] j := by
  by_cases hh : 0 < h
  · have htrack : (promotionTrack G) = promotionTrackFrom G ⟨0, hh⟩ := by simp [promotionTrack, hh]
    have ha' : a + 1 < (promotionTrackFrom G ⟨0, hh⟩).length := by simpa [htrack] using ha
    have hmin := (nextTrackVertex_eq_some_iff.mp
      (promotionTrackFrom_next_succ G ⟨0, hh⟩ a ha')).2.2
    intro hadj
    have hle : (promotionTrack G)[a + 1] ≤ j := by
      simpa [htrack] using hmin j (by simpa [htrack] using h1) (by simpa [htrack] using hadj)
    exact not_lt_of_ge hle h2
  · simp [promotionTrack, hh] at ha

/-- The last vertex of `(promotionTrack G)` has no greater neighbor in `G`. -/
theorem promotionTrack_last_maximal (G : SimpleGraph (Fin h)) (hh : 0 < h) {j : Fin h}
    (hj : (promotionTrack G).getLast ((promotionTrack_ne_nil G) hh) < j) :
    ¬ G.Adj ((promotionTrack G).getLast ((promotionTrack_ne_nil G) hh)) j := by
  have htrack : (promotionTrack G) = promotionTrackFrom G ⟨0, hh⟩ := by simp [promotionTrack, hh]
  have hmax := nextTrackVertex_eq_none_iff.mp (promotionTrackFrom_last_none G ⟨0, hh⟩)
  have hgl : (promotionTrack G).getLast ((promotionTrack_ne_nil G) hh) =
      (promotionTrackFrom G ⟨0, hh⟩).getLast (promotionTrackFrom_ne_nil G ⟨0, hh⟩) := by
    simp [htrack]
  rw [hgl] at hj ⊢
  exact hmax j hj

/-- Uniqueness characterization of `(promotionTrack G)`: any strictly increasing list on `Fin h`
that (when `0 < h`) starts at `0`, steps to the least greater neighbor at each consecutive pair,
and ends at a vertex with no greater neighbor equals `(promotionTrack G)`. -/
theorem promotionTrack_eq_of_spec (G : SimpleGraph (Fin h)) {L : List (Fin h)}
    (h0 : ∀ hh : 0 < h, ∃ hne : L ≠ [], L.head hne = ⟨0, hh⟩)
    (hpair : L.Pairwise (· < ·))
    (hadj : ∀ (a : ℕ) (ha : a + 1 < L.length), G.Adj L[a] L[a + 1])
    (hmin : ∀ (a : ℕ) (ha : a + 1 < L.length) {j : Fin h},
      L[a] < j → j < L[a + 1] → ¬ G.Adj L[a] j)
    (hlast : ∀ (hne : L ≠ []) {j : Fin h}, L.getLast hne < j → ¬ G.Adj (L.getLast hne) j) :
    (promotionTrack G) = L := by
  by_cases hh : 0 < h
  · rcases h0 hh with ⟨hne, hhead⟩
    simp only [promotionTrack, hh, ↓reduceDIte]
    exact promotionTrackFrom_eq_of_spec G L ⟨0, hh⟩ hne hhead hpair hadj hmin (hlast hne)
  · have hzero : h = 0 := by omega
    subst hzero
    cases L with
    | nil => simp
    | cons x _ => exact Fin.elim0 x

end PromotionTrack

/-! ### 2. Graph promotion permutation -/

section PromotionPerm

variable {h : ℕ}

private noncomputable def promotionFun (G : SimpleGraph (Fin h)) (i : Fin h) : Fin h :=
  let T := (promotionTrack G)
  if hi : i ∈ T then
    if ha : T.idxOf i + 1 < T.length then
      ⟨T[T.idxOf i + 1].val - 1, by have := T[T.idxOf i + 1].isLt; omega⟩
    else
      ⟨h - 1, by have := i.isLt; omega⟩
  else
    ⟨i.val - 1, by have := i.isLt; omega⟩

private lemma promotionFun_of_notMem (G : SimpleGraph (Fin h)) {i : Fin h}
    (hi : i ∉ (promotionTrack G)) : (promotionFun G i).val = i.val - 1 := by
  simp [promotionFun, hi]

private lemma promotionFun_of_track (G : SimpleGraph (Fin h)) (a : ℕ)
    (ha : a + 1 < (promotionTrack G).length) :
    (promotionFun G (promotionTrack G)[a]).val = (promotionTrack G)[a + 1].val - 1 := by
  have hmem : (promotionTrack G)[a] ∈ (promotionTrack G) := List.getElem_mem (by omega)
  have hidx : (promotionTrack G).idxOf (promotionTrack G)[a] = a :=
    List.Nodup.idxOf_getElem (promotionTrack_nodup G) a (by omega)
  simp [promotionFun, hmem, hidx, ha]

private lemma promotionFun_of_track_last (G : SimpleGraph (Fin h)) (hh : 0 < h) :
    (promotionFun G ((promotionTrack G).getLast ((promotionTrack_ne_nil G) hh))).val = h - 1 := by
  have hne : (promotionTrack G) ≠ [] := (promotionTrack_ne_nil G) hh
  have hpos : 0 < (promotionTrack G).length := List.length_pos_of_ne_nil hne
  have hgl : (promotionTrack G).getLast hne =
      (promotionTrack G)[(promotionTrack G).length - 1]'(by omega) := List.getLast_eq_getElem hne
  have hmem : (promotionTrack G).getLast hne ∈ (promotionTrack G) := List.getLast_mem hne
  have hidx : (promotionTrack G).idxOf ((promotionTrack G).getLast hne) =
      (promotionTrack G).length - 1 := by
    rw [hgl]
    exact List.Nodup.idxOf_getElem (promotionTrack_nodup G)
      ((promotionTrack G).length - 1) (by omega)
  have hnot : ¬ ((promotionTrack G).idxOf ((promotionTrack G).getLast hne) + 1 <
      (promotionTrack G).length) := by omega
  simp [promotionFun, hmem, hnot]

private noncomputable def promotionInvFun (G : SimpleGraph (Fin h)) (k : Fin h) : Fin h :=
  let T := (promotionTrack G)
  if hk : k.val + 1 < h then
    let k1 : Fin h := ⟨k.val + 1, hk⟩
    if hmem : k1 ∈ T then
      T[T.idxOf k1 - 1]'(by have := List.idxOf_lt_length_of_mem hmem; omega)
    else
      k1
  else
    if hh : 0 < h then T.getLast ((promotionTrack_ne_nil G) hh) else k

private lemma promotionInvFun_leftInverse (G : SimpleGraph (Fin h)) :
    Function.LeftInverse (promotionInvFun G) (promotionFun G) := by
  intro i
  have hh : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  by_cases hi : i ∈ (promotionTrack G)
  · let a := (promotionTrack G).idxOf i
    have ha_lt : a < (promotionTrack G).length := List.idxOf_lt_length_of_mem hi
    have hai : (promotionTrack G)[a] = i := List.getElem_idxOf ha_lt
    by_cases ha' : a + 1 < (promotionTrack G).length
    · have hval : (promotionFun G i).val = (promotionTrack G)[a + 1].val - 1 := by
        simpa [hai] using promotionFun_of_track G a ha'
      have hpos : 0 < (promotionTrack G)[a + 1].val :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) ((promotionTrack_adj_succ G) a ha').1
      have hlt : (promotionFun G i).val + 1 < h := by
        have := (promotionTrack G)[a + 1].isLt; omega
      have hk1 : (⟨(promotionFun G i).val + 1, hlt⟩ : Fin h) = (promotionTrack G)[a + 1] :=
        Fin.ext (by simp; omega)
      have hmem : (promotionTrack G)[a + 1] ∈ (promotionTrack G) := List.getElem_mem ha'
      have hidx : (promotionTrack G).idxOf (promotionTrack G)[a + 1] = a + 1 :=
        List.Nodup.idxOf_getElem (promotionTrack_nodup G) (a + 1) ha'
      simp [promotionInvFun, hlt, hk1, hmem, hidx, hai]
    · have hi_last : i = (promotionTrack G).getLast ((promotionTrack_ne_nil G) hh) := by
        rw [List.getLast_eq_getElem]
        have : a = (promotionTrack G).length - 1 := by omega
        simpa [this] using hai.symm
      have hval : (promotionFun G i).val = h - 1 := by
        simpa [hi_last] using promotionFun_of_track_last G hh
      have hnot : ¬ ((promotionFun G i).val + 1 < h) := by omega
      simp only [promotionInvFun, hnot, ↓reduceDIte, hh]
      exact hi_last.symm
  · have hpos : 0 < i.val := by
      by_contra h0
      have hi0 : i = ⟨0, hh⟩ := by ext; simpa using Nat.eq_zero_of_not_pos h0
      exact hi (hi0 ▸ (zero_mem_promotionTrack G) hh)
    have hval : (promotionFun G i).val = i.val - 1 := promotionFun_of_notMem G hi
    have hlt : (promotionFun G i).val + 1 < h := by have := i.isLt; omega
    have hk1 : (⟨(promotionFun G i).val + 1, hlt⟩ : Fin h) = i := Fin.ext (by simp; omega)
    simp [promotionInvFun, hlt, hk1, hi]

/-- The promotion permutation `∂_G : Equiv.Perm (Fin h)` of a labeled simple graph `G` on `Fin h`:
off-track vertices `i` map to `i - 1`, non-final track vertices `v_a` map to `v_{a + 1} - 1`, and
the final track vertex maps to `h - 1`. -/
noncomputable def promotionPerm (G : SimpleGraph (Fin h)) : Equiv.Perm (Fin h) :=
  Equiv.ofBijective (promotionFun G)
    (Finite.injective_iff_bijective.mp (promotionInvFun_leftInverse G).injective)

/-- The promotion permutation of a graph on `Fin 0` is the identity. -/
@[simp]
theorem promotionPerm_zero (G : SimpleGraph (Fin 0)) : (promotionPerm G) = 1 :=
  Subsingleton.elim _ _

/-- For an off-track vertex `i ∉ (promotionTrack G)`, `((promotionPerm G) i).val = i.val - 1`. -/
theorem promotionPerm_apply_of_notMem (G : SimpleGraph (Fin h)) {i : Fin h}
    (hi : i ∉ (promotionTrack G)) : ((promotionPerm G) i).val = i.val - 1 :=
  promotionFun_of_notMem G hi

/-- For a non-final track vertex `v_a = (promotionTrack G)[a]`,
`((promotionPerm G) v_a).val = v_{a + 1}.val - 1`. -/
theorem promotionPerm_apply_track (G : SimpleGraph (Fin h)) (a : ℕ)
    (ha : a + 1 < (promotionTrack G).length) :
    ((promotionPerm G) (promotionTrack G)[a]).val = (promotionTrack G)[a + 1].val - 1 :=
  promotionFun_of_track G a ha

/-- For `0 < h`, the last vertex of `promotionTrack G` maps to `h - 1` under
`promotionPerm G`. -/
theorem promotionPerm_apply_track_last (G : SimpleGraph (Fin h)) (hh : 0 < h) :
    ((promotionPerm G) ((promotionTrack G).getLast ((promotionTrack_ne_nil G) hh))).val = h - 1 :=
  promotionFun_of_track_last G hh

/-- Two labeled graphs on `Fin h` with the same promotion track have the same promotion
permutation. -/
theorem promotionPerm_eq_of_promotionTrack_eq {G₁ G₂ : SimpleGraph (Fin h)}
    (htrack : (promotionTrack G₁) = (promotionTrack G₂)) :
    (promotionPerm G₁) = (promotionPerm G₂) := by
  ext i
  change (promotionFun G₁ i).val = (promotionFun G₂ i).val
  simp only [promotionFun, htrack]

end PromotionPerm

/-! ### 3. Sequence promotion and adjacent swap operators -/

section SwapOperators

variable {α : Type*} {h : ℕ}

/-- The graph-promotion operator on sequences `f : Fin h → α` induced by a base graph
`Γ : SimpleGraph α`: permutes entries by `(promotionPerm (Γ.comap f)).symm`. -/
noncomputable def promoteSeq (Γ : SimpleGraph α) (f : Fin h → α) : Fin h → α :=
  fun i ↦ f ((promotionPerm (Γ.comap f)).symm i)

/-- Evaluation of `(promoteSeq Γ) f` at index `i`. -/
theorem promoteSeq_apply (Γ : SimpleGraph α) (f : Fin h → α) (i : Fin h) :
    (promoteSeq Γ) f i = f ((promotionPerm (Γ.comap f)).symm i) := by rfl

/-- Evaluating `(promoteSeq Γ) f` at `(promotionPerm (Γ.comap f)) i` recovers `f i`. -/
@[simp]
theorem promoteSeq_apply_promotionPerm (Γ : SimpleGraph α) (f : Fin h → α) (i : Fin h) :
    (promoteSeq Γ) f ((promotionPerm (Γ.comap f)) i) = f i := by
  simp [promoteSeq]

/-- The `i`-th adjacent conditional swap permutation `s_i^G ∈ Equiv.Perm (Fin h)` of a labeled
graph `G : SimpleGraph (Fin h)`: the identity if `i` and `i + 1` are adjacent in `G`, and the
adjacent transposition `Equiv.swap i (i + 1)` otherwise. -/
noncomputable def adjSwapPerm (G : SimpleGraph (Fin h)) (i : Fin (h - 1)) : Equiv.Perm (Fin h) :=
  @ite _ (G.Adj ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) (Classical.propDecidable _)
    1 (Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)

/-- If `i` and `i + 1` are adjacent in `G`, then `(adjSwapPerm G) i = 1`. -/
theorem adjSwapPerm_of_adj (G : SimpleGraph (Fin h)) (i : Fin (h - 1))
    (hadj : G.Adj ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) :
    (adjSwapPerm G) i = 1 := by
  simp [adjSwapPerm, hadj]

/-- If `i` and `i + 1` are non-adjacent in `G`, then `(adjSwapPerm G) i` swaps `i` and `i + 1`. -/
theorem adjSwapPerm_of_not_adj (G : SimpleGraph (Fin h)) (i : Fin (h - 1))
    (hnadj : ¬ G.Adj ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩) :
    (adjSwapPerm G) i = Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  simp [adjSwapPerm, hnadj]

/-- Every adjacent swap permutation is self-inverse. -/
@[simp]
theorem adjSwapPerm_symm (G : SimpleGraph (Fin h)) (i : Fin (h - 1)) :
    ((adjSwapPerm G) i).symm = (adjSwapPerm G) i := by
  unfold adjSwapPerm
  split_ifs
  · rfl
  · exact Equiv.symm_swap _ _

/-- The `i`-th adjacent conditional swap operator `s_i^Γ` on sequences `f : Fin h → α`: leaves `f`
unchanged if `f i` and `f (i + 1)` are adjacent in `Γ`, and swaps positions `i` and `i + 1`
otherwise. -/
noncomputable def swapStep (Γ : SimpleGraph α) (i : Fin (h - 1)) (f : Fin h → α) : Fin h → α :=
  fun j ↦ f (((adjSwapPerm (Γ.comap f)) i).symm j)

/-- Evaluation of `(swapStep Γ) i f` at index `j`. -/
theorem swapStep_apply (Γ : SimpleGraph α) (i : Fin (h - 1)) (f : Fin h → α) (j : Fin h) :
    (swapStep Γ) i f j = f (((adjSwapPerm (Γ.comap f)) i).symm j) := by rfl

/-- If `f i` and `f (i + 1)` are adjacent in `Γ`, then `(swapStep Γ) i f = f`. -/
theorem swapStep_of_adj (Γ : SimpleGraph α) (i : Fin (h - 1)) (f : Fin h → α)
    (hadj : Γ.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)) :
    (swapStep Γ) i f = f := by
  funext j
  simp only [swapStep, adjSwapPerm_of_adj (Γ.comap f) i hadj]
  rfl

/-- If `f i` and `f (i + 1)` are not adjacent in `Γ`, then `(swapStep Γ) i f` swaps entries
`i` and `i + 1`. -/
theorem swapStep_of_not_adj (Γ : SimpleGraph α) (i : Fin (h - 1)) (f : Fin h → α)
    (hnadj : ¬ Γ.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)) :
    (swapStep Γ) i f = f ∘ Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  funext j
  simp [swapStep, adjSwapPerm_of_not_adj (Γ.comap f) i hnadj]

/-- `(swapStep Γ) i f` agrees with `f` at every index other than `i` and `i + 1`. -/
theorem swapStep_apply_of_ne (Γ : SimpleGraph α) (i : Fin (h - 1)) (f : Fin h → α) {j : Fin h}
    (hj0 : j.val ≠ i.val) (hj1 : j.val ≠ i.val + 1) :
    (swapStep Γ) i f j = f j := by
  by_cases hadj : Γ.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)
  · rw [swapStep_of_adj Γ i f hadj]
  · rw [swapStep_of_not_adj Γ i f hadj, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne (fun heq ↦ hj0 (congrArg Fin.val heq))
        (fun heq ↦ hj1 (congrArg Fin.val heq))]

/-- Every adjacent swap operator `(swapStep Γ) i` is an involution. -/
@[simp]
theorem swapStep_involutive (Γ : SimpleGraph α) (i : Fin (h - 1)) (f : Fin h → α) :
    (swapStep Γ) i ((swapStep Γ) i f) = f := by
  by_cases hadj : Γ.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)
  · rw [swapStep_of_adj Γ i f hadj, swapStep_of_adj Γ i f hadj]
  · let a : Fin h := ⟨i.val, by omega⟩
    let b : Fin h := ⟨i.val + 1, by omega⟩
    have hstep : (swapStep Γ) i f = f ∘ Equiv.swap a b := swapStep_of_not_adj Γ i f hadj
    have hnadj' : ¬ Γ.Adj (((swapStep Γ) i f) a) (((swapStep Γ) i f) b) := by
      rw [hstep, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      exact fun hba ↦ hadj (Γ.adj_symm hba)
    rw [swapStep_of_not_adj Γ i ((swapStep Γ) i f) hnadj', hstep]
    funext k
    change f (Equiv.swap a b (Equiv.swap a b k)) = f k
    rw [Equiv.swap_apply_self]

private lemma swap_comm_of_disjoint {n : ℕ} {a b c d : Fin n}
    (hab_c : a ≠ c) (hab_d : a ≠ d) (hbb_c : b ≠ c) (hbb_d : b ≠ d) (k : Fin n) :
    Equiv.swap c d (Equiv.swap a b k) = Equiv.swap a b (Equiv.swap c d k) := by
  by_cases h1 : k = a
  · subst h1; simp [Equiv.swap_apply_of_ne_of_ne, hab_c, hab_d, hbb_c, hbb_d]
  · by_cases h2 : k = b
    · subst h2; simp [Equiv.swap_apply_of_ne_of_ne, hab_c, hab_d, hbb_c, hbb_d]
    · by_cases h3 : k = c
      · subst h3
        simp [Equiv.swap_apply_of_ne_of_ne, hab_c.symm, hbb_c.symm, hab_d.symm, hbb_d.symm]
      · by_cases h4 : k = d
        · subst h4
          simp [Equiv.swap_apply_of_ne_of_ne, hab_c.symm, hbb_c.symm, hab_d.symm, hbb_d.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]

/-- Non-adjacent swap operators commute: if `i.val + 2 ≤ j.val`, then
`(swapStep Γ) i ((swapStep Γ) j f) = (swapStep Γ) j ((swapStep Γ) i f)`. -/
theorem swapStep_comm (Γ : SimpleGraph α) {i j : Fin (h - 1)} (hij : i.val + 2 ≤ j.val)
    (f : Fin h → α) :
    (swapStep Γ) i ((swapStep Γ) j f) = (swapStep Γ) j ((swapStep Γ) i f) := by
  let ai : Fin h := ⟨i.val, by omega⟩
  let bi : Fin h := ⟨i.val + 1, by omega⟩
  let aj : Fin h := ⟨j.val, by omega⟩
  let bj : Fin h := ⟨j.val + 1, by omega⟩
  have hai_val : ai.val = i.val := rfl
  have hbi_val : bi.val = i.val + 1 := rfl
  have haj_val : aj.val = j.val := rfl
  have hbj_val : bj.val = j.val + 1 := rfl
  have hsi_aj : (swapStep Γ) i f aj = f aj := swapStep_apply_of_ne Γ i f (by omega) (by omega)
  have hsi_bj : (swapStep Γ) i f bj = f bj := swapStep_apply_of_ne Γ i f (by omega) (by omega)
  have hsj_ai : (swapStep Γ) j f ai = f ai := swapStep_apply_of_ne Γ j f (by omega) (by omega)
  have hsj_bi : (swapStep Γ) j f bi = f bi := swapStep_apply_of_ne Γ j f (by omega) (by omega)
  by_cases hi : Γ.Adj (f ai) (f bi) <;> by_cases hj : Γ.Adj (f aj) (f bj)
  · rw [swapStep_of_adj Γ j f hj, swapStep_of_adj Γ i f hi, swapStep_of_adj Γ j f hj]
  · have hi' : Γ.Adj (swapStep Γ j f ai) (swapStep Γ j f bi) := by
      simpa [hsj_ai, hsj_bi] using hi
    rw [swapStep_of_adj Γ i f hi, swapStep_of_adj Γ i ((swapStep Γ) j f) hi']
  · have hj' : Γ.Adj (swapStep Γ i f aj) (swapStep Γ i f bj) := by
      simpa [hsi_aj, hsi_bj] using hj
    rw [swapStep_of_adj Γ j f hj, swapStep_of_adj Γ j ((swapStep Γ) i f) hj']
  · have hi' : ¬ Γ.Adj (swapStep Γ j f ai) (swapStep Γ j f bi) := by
      simpa [hsj_ai, hsj_bi] using hi
    have hj' : ¬ Γ.Adj (swapStep Γ i f aj) (swapStep Γ i f bj) := by
      simpa [hsi_aj, hsi_bj] using hj
    rw [swapStep_of_not_adj Γ i ((swapStep Γ) j f) hi', swapStep_of_not_adj Γ j f hj,
      swapStep_of_not_adj Γ j ((swapStep Γ) i f) hj', swapStep_of_not_adj Γ i f hi]
    funext k
    change f (Equiv.swap aj bj (Equiv.swap ai bi k)) = f (Equiv.swap ai bi (Equiv.swap aj bj k))
    congr 1
    exact swap_comm_of_disjoint
      (fun e ↦ by have := congrArg Fin.val e; omega)
      (fun e ↦ by have := congrArg Fin.val e; omega)
      (fun e ↦ by have := congrArg Fin.val e; omega)
      (fun e ↦ by have := congrArg Fin.val e; omega) k

private lemma finRange_take_succ {n k : ℕ} (hk : k < n) :
    (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
  rw [List.take_add_one]
  simp [List.getElem?_eq_getElem (by simpa using hk : k < (List.finRange n).length)]

private lemma promoteSeq_fold_invariant (Γ : SimpleGraph α) (f : Fin h → α)
    (m : ℕ) (hm : m < h) :
    ∃ (a : ℕ) (ha : a < (promotionTrack (Γ.comap f)).length),
      ((promotionTrack (Γ.comap f))[a]).val ≤ m ∧
      (∀ ha' : a + 1 < (promotionTrack (Γ.comap f)).length,
        m < ((promotionTrack (Γ.comap f))[a + 1]).val) ∧
      (∀ k : Fin h, k.val < m →
        ((List.finRange (h - 1)).take m).foldl (fun u i ↦ (swapStep Γ) i u) f k =
          f ((promotionPerm (Γ.comap f)).symm k)) ∧
      ((List.finRange (h - 1)).take m).foldl (fun u i ↦ (swapStep Γ) i u) f ⟨m, hm⟩ =
        f ((promotionTrack (Γ.comap f))[a]) ∧
      (∀ k : Fin h, m < k.val →
        ((List.finRange (h - 1)).take m).foldl (fun u i ↦ (swapStep Γ) i u) f k = f k) := by
  induction m with
  | zero =>
      have hpos : 0 < (promotionTrack (Γ.comap f)).length :=
        List.length_pos_of_ne_nil ((promotionTrack_ne_nil (Γ.comap f)) hm)
      have hT0 : (promotionTrack (Γ.comap f))[0] = ⟨0, hm⟩ := by
        simpa [List.head_eq_getElem_zero] using (promotionTrack_head (Γ.comap f)) hm
      have hT0_val : ((promotionTrack (Γ.comap f))[0]).val = 0 := congrArg Fin.val hT0
      refine ⟨0, hpos, by omega, fun ha' ↦ ?_, fun k hk ↦ by omega, by simp [hT0], fun _ _ ↦ rfl⟩
      have hlt : ((promotionTrack (Γ.comap f))[0]).val <
          ((promotionTrack (Γ.comap f))[0 + 1]).val :=
        ((promotionTrack_adj_succ (Γ.comap f)) 0 ha').1
      omega
  | succ m ih =>
      rcases ih (by omega) with ⟨a, ha, hTa_le, hTa_next, hlt_m, hat_m, hgt_m⟩
      set gm := ((List.finRange (h - 1)).take m).foldl (fun u i ↦ (swapStep Γ) i u) f
      have hm1 : m < h - 1 := by omega
      have hfold : ((List.finRange (h - 1)).take (m + 1)).foldl (fun u i ↦ (swapStep Γ) i u) f =
          (swapStep Γ) ⟨m, hm1⟩ gm := by
        rw [finRange_take_succ hm1, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      let km : Fin h := ⟨m, by omega⟩
      let km1 : Fin h := ⟨m + 1, hm⟩
      have hkm_val : km.val = m := rfl
      have hkm1_val : km1.val = m + 1 := rfl
      have hgm_m : gm km = f ((promotionTrack (Γ.comap f))[a]) := hat_m
      have hgm_m1 : gm km1 = f km1 := hgt_m km1 (by omega)
      by_cases hstep : ∃ ha' : a + 1 < (promotionTrack (Γ.comap f)).length,
          (promotionTrack (Γ.comap f))[a + 1] = km1
      · rcases hstep with ⟨ha', hTa1⟩
        have hTa1_val : ((promotionTrack (Γ.comap f))[a + 1]).val = m + 1 := congrArg Fin.val hTa1
        have hadj : Γ.Adj (gm km) (gm km1) := by
          rw [hgm_m, hgm_m1, ← hTa1]; exact ((promotionTrack_adj_succ (Γ.comap f)) a ha').2
        rw [swapStep_of_adj Γ ⟨m, hm1⟩ gm hadj]
        refine ⟨a + 1, ha', by omega, fun ha'' ↦ ?_, fun k hk ↦ ?_, hTa1.symm ▸ hgm_m1,
          fun k hk ↦ hgt_m k (by omega)⟩
        · have hlt : ((promotionTrack (Γ.comap f))[a + 1]).val <
              ((promotionTrack (Γ.comap f))[a + 1 + 1]).val :=
            ((promotionTrack_adj_succ (Γ.comap f)) (a + 1) ha'').1
          omega
        · by_cases hkm : k.val < m
          · exact hlt_m k hkm
          · have hkeq : k = km := Fin.ext (by omega)
            have hperm : (promotionPerm (Γ.comap f)) ((promotionTrack (Γ.comap f))[a]) = km := by
              apply Fin.ext; rw [(promotionPerm_apply_track (Γ.comap f)) a ha']; omega
            rw [hkeq, hgm_m, (Equiv.symm_apply_eq (promotionPerm (Γ.comap f))).mpr hperm.symm]
      · push Not at hstep
        have hlt_Ta : (promotionTrack (Γ.comap f))[a] < km1 := by
          change ((promotionTrack (Γ.comap f))[a]).val < m + 1; omega
        have hnadj : ¬ Γ.Adj (gm km) (gm km1) := by
          rw [hgm_m, hgm_m1]
          by_cases ha' : a + 1 < (promotionTrack (Γ.comap f)).length
          · have hne : (promotionTrack (Γ.comap f))[a + 1] ≠ km1 := hstep ha'
            have hlt_next : km1 < (promotionTrack (Γ.comap f))[a + 1] := by
              have hle := hTa_next ha'
              have hneq : ((promotionTrack (Γ.comap f))[a + 1]).val ≠ m + 1 :=
                fun hval ↦ hne (Fin.ext hval)
              change m + 1 < ((promotionTrack (Γ.comap f))[a + 1]).val; omega
            exact (promotionTrack_min_succ (Γ.comap f)) a ha' hlt_Ta hlt_next
          · have hh : 0 < h := by omega
            have hlast : (promotionTrack (Γ.comap f)).getLast
                ((promotionTrack_ne_nil (Γ.comap f)) hh) = (promotionTrack (Γ.comap f))[a] := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            rw [← hlast] at hlt_Ta ⊢
            exact (promotionTrack_last_maximal (Γ.comap f)) hh hlt_Ta
        have hkm1_notMem : km1 ∉ (promotionTrack (Γ.comap f)) := by
          intro hmem
          rcases List.getElem_of_mem hmem with ⟨b, hb, hTb⟩
          have hab : a < b := by
            by_contra hba
            have hle : (promotionTrack (Γ.comap f))[b] ≤ (promotionTrack (Γ.comap f))[a] := by
              by_cases heq : b = a
              · simp [heq]
              · exact le_of_lt ((promotionTrack_strictMono (Γ.comap f)) hb ha (by omega))
            exact not_lt_of_ge (hTb ▸ hle) hlt_Ta
          have ha' : a + 1 < (promotionTrack (Γ.comap f)).length := by omega
          have hle1 : (promotionTrack (Γ.comap f))[a + 1] ≤ (promotionTrack (Γ.comap f))[b] := by
            by_cases heq : a + 1 = b
            · simp [heq]
            · exact le_of_lt ((promotionTrack_strictMono (Γ.comap f)) ha' hb (by omega))
          have hlt1 := hTa_next ha'
          rw [hTb] at hle1
          have hle1' : ((promotionTrack (Γ.comap f))[a + 1]).val ≤ m + 1 := hle1
          exact hstep ha' (Fin.ext (by omega))
        rw [swapStep_of_not_adj Γ ⟨m, hm1⟩ gm hnadj]
        refine ⟨a, ha, by omega, fun ha' ↦ ?_, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_⟩
        · have hle := hTa_next ha'
          have hne : ((promotionTrack (Γ.comap f))[a + 1]).val ≠ m + 1 :=
            fun hval ↦ hstep ha' (Fin.ext hval)
          omega
        · simp only [Function.comp_apply]
          by_cases hkm : k.val < m
          · rw [Equiv.swap_apply_of_ne_of_ne (fun e ↦ by have := congrArg Fin.val e; omega)
                (fun e ↦ by have := congrArg Fin.val e; omega)]
            exact hlt_m k hkm
          · have hkeq : k = km := Fin.ext (by omega)
            have hperm : (promotionPerm (Γ.comap f)) km1 = km := by
              apply Fin.ext
              rw [(promotionPerm_apply_of_notMem (Γ.comap f)) hkm1_notMem]; simp [km, km1]
            rw [hkeq, Equiv.swap_apply_left, hgm_m1,
              (Equiv.symm_apply_eq (promotionPerm (Γ.comap f))).mpr hperm.symm]
        · change gm (Equiv.swap km km1 km1) = f ((promotionTrack (Γ.comap f))[a])
          rw [Equiv.swap_apply_right]; exact hgm_m
        · simp only [Function.comp_apply]
          rw [Equiv.swap_apply_of_ne_of_ne (fun e ↦ by have := congrArg Fin.val e; omega)
              (fun e ↦ by have := congrArg Fin.val e; omega)]
          exact hgt_m k (by omega)

/-- Malvenuto–Reutenauer's sweep factorization of graph promotion: promoting a sequence
`f : Fin h → α` with respect to `Γ` equals successively applying the adjacent conditional swap
operators `s_0^Γ, s_1^Γ, ..., s_{h - 2}^Γ`. -/
theorem promoteSeq_eq_fold_swapStep (Γ : SimpleGraph α) (f : Fin h → α) :
    (promoteSeq Γ) f = (List.finRange (h - 1)).foldl (fun g i ↦ (swapStep Γ) i g) f := by
  by_cases hh : 0 < h
  · have hm : h - 1 < h := by omega
    rcases promoteSeq_fold_invariant Γ f (h - 1) hm with ⟨a, ha, _, hTa_next, hlt_m, hat_m, _⟩
    have htake : (List.finRange (h - 1)).take (h - 1) = List.finRange (h - 1) := by simp
    rw [htake] at hlt_m hat_m
    funext k
    by_cases hkl : k.val < h - 1
    · exact (hlt_m k hkl).symm
    · have hk_lt : k.val < h := k.isLt
      have hkeq : k = ⟨h - 1, hm⟩ := by ext; simp only; omega
      have halast : a = (promotionTrack (Γ.comap f)).length - 1 := by
        by_contra hne
        have ha' : a + 1 < (promotionTrack (Γ.comap f)).length := by omega
        have := hTa_next ha'
        have := ((promotionTrack (Γ.comap f))[a + 1]).isLt
        omega
      have hgl : (promotionTrack (Γ.comap f)).getLast ((promotionTrack_ne_nil (Γ.comap f)) hh) =
          (promotionTrack (Γ.comap f))[a] := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hperm : (promotionPerm (Γ.comap f)) ((promotionTrack (Γ.comap f))[a]) = ⟨h - 1, hm⟩ := by
        apply Fin.ext; rw [← hgl, (promotionPerm_apply_track_last (Γ.comap f)) hh]
      rw [hkeq, hat_m]
      simp only [promoteSeq, (Equiv.symm_apply_eq (promotionPerm (Γ.comap f))).mpr hperm.symm]
  · have h0 : h = 0 := by omega
    subst h0; exact Subsingleton.elim _ _

end SwapOperators

/-! ### 4. Prefix promotion, evacuation, and Malvenuto–Reutenauer's involution theorem -/

section PrefixPromotionAndEvacuation

variable {α : Type*} {h : ℕ}

/-- Prefix `r`-promotion of a sequence `f : Fin h → α` with respect to `Γ`: applies `(promoteSeq Γ)`
to the length-`r` prefix and leaves indices `≥ r` unchanged. -/
noncomputable def prefixPromoteSeq (Γ : SimpleGraph α) (r : ℕ) (hr : r ≤ h) (f : Fin h → α) :
    Fin h → α :=
  fun j ↦
    if hj : j.val < r then
      (promoteSeq Γ) (fun k : Fin r ↦ f ⟨k.val, lt_of_lt_of_le k.isLt hr⟩) ⟨j.val, hj⟩
    else
      f j

/-- Prefix `0`-promotion is the identity. -/
@[simp]
theorem prefixPromoteSeq_zero (Γ : SimpleGraph α) (f : Fin h → α) :
    (prefixPromoteSeq Γ) 0 (Nat.zero_le h) f = f := by
  funext j; simp [prefixPromoteSeq]

/-- Prefix `1`-promotion is the identity. -/
@[simp]
theorem prefixPromoteSeq_one (Γ : SimpleGraph α) (h1 : 1 ≤ h) (f : Fin h → α) :
    (prefixPromoteSeq Γ) 1 h1 f = f := by
  funext j
  unfold prefixPromoteSeq
  split_ifs with hj
  · have hk0 : (promotionPerm (Γ.comap (fun k : Fin 1 ↦ f ⟨k.val, lt_of_lt_of_le k.isLt h1⟩))).symm
        ⟨j.val, hj⟩ = 0 := Subsingleton.elim _ _
    simp only [promoteSeq, hk0]
    congr 1; ext; simp only [Fin.val_zero]; omega
  · rfl

/-- Full-length prefix promotion coincides with `(promoteSeq Γ)`. -/
@[simp]
theorem prefixPromoteSeq_self (Γ : SimpleGraph α) (f : Fin h → α) :
    (prefixPromoteSeq Γ) h le_rfl f = (promoteSeq Γ) f := by
  funext j; simp [prefixPromoteSeq]

/-- Prefix `r`-promotion leaves entries at indices `≥ r` unchanged. -/
theorem prefixPromoteSeq_apply_of_le (Γ : SimpleGraph α) (r : ℕ) (hr : r ≤ h) (f : Fin h → α)
    {j : Fin h} (hj : r ≤ j.val) :
    (prefixPromoteSeq Γ) r hr f j = f j := by
  simp [prefixPromoteSeq, Nat.not_lt.mpr hj]

/-- At an index `j` with `j.val < r`, `(prefixPromoteSeq Γ) r hr f j` evaluates `(promoteSeq Γ)`
on the length-`r` prefix of `f`. -/
theorem prefixPromoteSeq_apply_of_lt (Γ : SimpleGraph α) (r : ℕ) (hr : r ≤ h) (f : Fin h → α)
    {j : Fin h} (hj : j.val < r) :
    (prefixPromoteSeq Γ) r hr f j =
      (promoteSeq Γ) (fun k : Fin r ↦ f ⟨k.val, lt_of_lt_of_le k.isLt hr⟩) ⟨j.val, hj⟩ := by
  simp [prefixPromoteSeq, hj]

private lemma swapStep_prefix_restrict (Γ : SimpleGraph α) {r : ℕ} (hr : r ≤ h)
    (i : Fin (h - 1)) (hi : i.val < r - 1) (f : Fin h → α) :
    (fun k : Fin r ↦ (swapStep Γ) i f ⟨k.val, lt_of_lt_of_le k.isLt hr⟩) =
      (swapStep Γ) ⟨i.val, hi⟩ (fun k : Fin r ↦ f ⟨k.val, lt_of_lt_of_le k.isLt hr⟩) := by
  let fr : Fin r → α := fun k ↦ f ⟨k.val, lt_of_lt_of_le k.isLt hr⟩
  by_cases hadj : Γ.Adj (f ⟨i.val, by omega⟩) (f ⟨i.val + 1, by omega⟩)
  · rw [swapStep_of_adj Γ i f hadj, swapStep_of_adj Γ ⟨i.val, hi⟩ fr hadj]
  · rw [swapStep_of_not_adj Γ i f hadj, swapStep_of_not_adj Γ ⟨i.val, hi⟩ fr hadj]
    funext k
    simp only [Function.comp_apply, fr]
    congr 1; ext
    let a1 : Fin h := ⟨i.val, by omega⟩
    let b1 : Fin h := ⟨i.val + 1, by omega⟩
    let a2 : Fin r := ⟨i.val, by omega⟩
    let b2 : Fin r := ⟨i.val + 1, by omega⟩
    let kh : Fin h := ⟨k.val, lt_of_lt_of_le k.isLt hr⟩
    change (Equiv.swap a1 b1 kh).val = (Equiv.swap a2 b2 k).val
    by_cases h1 : k.val = i.val
    · rw [show kh = a1 from Fin.ext h1, show k = a2 from Fin.ext h1,
        Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases h2 : k.val = i.val + 1
      · rw [show kh = b1 from Fin.ext h2, show k = b2 from Fin.ext h2,
          Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (fun e ↦ h1 (congrArg Fin.val e))
            (fun e ↦ h2 (congrArg Fin.val e)),
          Equiv.swap_apply_of_ne_of_ne (fun e ↦ h1 (congrArg Fin.val e))
            (fun e ↦ h2 (congrArg Fin.val e))]

private lemma fold_swapStep_prefix_eq (Γ : SimpleGraph α) {r : ℕ} (hr : r ≤ h) (f : Fin h → α)
    (m : ℕ) (hm : m ≤ r - 1) :
    let g := ((List.finRange (h - 1)).take m).foldl (fun u i ↦ (swapStep Γ) i u) f
    let gr := ((List.finRange (r - 1)).take m).foldl (fun u i ↦ (swapStep Γ) i u)
      (fun k : Fin r ↦ f ⟨k.val, lt_of_lt_of_le k.isLt hr⟩)
    (∀ k : Fin r, g ⟨k.val, lt_of_lt_of_le k.isLt hr⟩ = gr k) ∧
      (∀ j : Fin h, r ≤ j.val → g j = f j) := by
  induction m with
  | zero => exact ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ m ih =>
      rcases ih (by omega) with ⟨hpref, hsuff⟩
      have hm_r : m < r - 1 := by omega
      have hm_h : m < h - 1 := by omega
      dsimp only
      simp only [finRange_take_succ hm_h, finRange_take_succ hm_r, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      set gm := ((List.finRange (h - 1)).take m).foldl (fun u i ↦ (swapStep Γ) i u) f
      refine ⟨fun k ↦ ?_, fun j hj ↦ ?_⟩
      · simpa [funext hpref] using congrFun (swapStep_prefix_restrict Γ hr ⟨m, hm_h⟩ hm_r gm) k
      · rw [swapStep_apply_of_ne Γ ⟨m, hm_h⟩ gm (by simp; omega) (by simp; omega)]
        exact hsuff j hj

/-- Prefix `r`-promotion equals folding the first `r - 1` adjacent swap operators over `Fin h`. -/
theorem prefixPromoteSeq_eq_fold_swapStep (Γ : SimpleGraph α) (r : ℕ) (hr : r ≤ h)
    (f : Fin h → α) :
    (prefixPromoteSeq Γ) r hr f =
      ((List.finRange (h - 1)).take (r - 1)).foldl (fun g i ↦ (swapStep Γ) i g) f := by
  rcases fold_swapStep_prefix_eq Γ hr f (r - 1) le_rfl with ⟨hpref, hsuff⟩
  have htake : (List.finRange (r - 1)).take (r - 1) = List.finRange (r - 1) := by simp
  rw [htake] at hpref
  funext j
  unfold prefixPromoteSeq
  split_ifs with hj
  · rw [promoteSeq_eq_fold_swapStep]; exact (hpref ⟨j.val, hj⟩).symm
  · exact (hsuff j (by omega)).symm

/-- Successive forward application of the first `k` operators from a family `τ : Fin n → β → β`:
`((List.finRange n).take k).foldl (fun y i ↦ τ i y) x`. -/
def sweepFwd {n : ℕ} {β : Type*} (τ : Fin n → β → β) (k : ℕ) (x : β) : β :=
  ((List.finRange n).take k).foldl (fun y i ↦ τ i y) x

/-- Forward sweep of depth `0` is the identity. -/
@[simp]
theorem sweepFwd_zero {n : ℕ} {β : Type*} (τ : Fin n → β → β) (x : β) :
    sweepFwd τ 0 x = x := by rfl

/-- Forward sweep of depth `k + 1` applies `τ k` after `sweepFwd τ k`. -/
theorem sweepFwd_succ {n : ℕ} {β : Type*} (τ : Fin n → β → β) {k : ℕ} (hk : k < n) (x : β) :
    sweepFwd τ (k + 1) x = τ ⟨k, hk⟩ (sweepFwd τ k x) := by
  simp [sweepFwd, finRange_take_succ hk]

private def sweepBwd {n : ℕ} {β : Type*} (τ : Fin n → β → β) : (k : ℕ) → k ≤ n → β → β
  | 0, _, x => x
  | k + 1, hk, x => sweepBwd τ k (Nat.le_of_succ_le hk) (τ ⟨k, hk⟩ x)

/-- Iterated prefix-sweep evacuation operator of depth `k` for a family `τ : Fin n → β → β`:
`evacuateOp τ 0 = id` and `evacuateOp τ (k + 1) = evacuateOp τ k ∘ sweepFwd τ (k + 1)`. -/
def evacuateOp {n : ℕ} {β : Type*} (τ : Fin n → β → β) : ℕ → β → β
  | 0, x => x
  | k + 1, x => evacuateOp τ k (sweepFwd τ (k + 1) x)

/-- Depth-`0` abstract evacuation is the identity. -/
@[simp]
theorem evacuateOp_zero {n : ℕ} {β : Type*} (τ : Fin n → β → β) (x : β) :
    evacuateOp τ 0 x = x := by rfl

/-- Depth-`(k + 1)` abstract evacuation applies `evacuateOp τ k` to `sweepFwd τ (k + 1) x`. -/
@[simp]
theorem evacuateOp_succ {n : ℕ} {β : Type*} (τ : Fin n → β → β) (k : ℕ) (x : β) :
    evacuateOp τ (k + 1) x = evacuateOp τ k (sweepFwd τ (k + 1) x) := by rfl

private def evacuateOpInv {n : ℕ} {β : Type*} (τ : Fin n → β → β) : (k : ℕ) → k ≤ n → β → β
  | 0, _, x => x
  | k + 1, hk, x => sweepBwd τ (k + 1) hk (evacuateOpInv τ k (Nat.le_of_succ_le hk) x)

private lemma sweepBwd_comp_sweepFwd {n : ℕ} {β : Type*} (τ : Fin n → β → β)
    (hinv : ∀ i x, τ i (τ i x) = x) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : β), sweepBwd τ k hk (sweepFwd τ k x) = x
  | 0, _, _ => rfl
  | k + 1, hk, x => by
      simp only [sweepBwd, sweepFwd_succ τ hk, hinv]
      exact sweepBwd_comp_sweepFwd τ hinv k (Nat.le_of_succ_le hk) x

private lemma evacuateOpInv_comp_evacuateOp {n : ℕ} {β : Type*} (τ : Fin n → β → β)
    (hinv : ∀ i x, τ i (τ i x) = x) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : β), evacuateOpInv τ k hk (evacuateOp τ k x) = x
  | 0, _, _ => rfl
  | k + 1, hk, x => by
      simp only [evacuateOpInv, evacuateOp_succ]
      rw [evacuateOpInv_comp_evacuateOp τ hinv k (Nat.le_of_succ_le hk),
        sweepBwd_comp_sweepFwd τ hinv (k + 1) hk]

private lemma comm_sweepFwd {n : ℕ} {β : Type*} (τ : Fin n → β → β)
    (hcomm : ∀ {i j : Fin n}, i.val + 2 ≤ j.val → ∀ x, τ i (τ j x) = τ j (τ i x))
    {i : Fin n} :
    ∀ (r : ℕ), r + 1 ≤ i.val → ∀ x, τ i (sweepFwd τ r x) = sweepFwd τ r (τ i x)
  | 0, _, _ => rfl
  | r + 1, hr, x => by
      have hrn : r < n := by omega
      rw [sweepFwd_succ τ hrn, sweepFwd_succ τ hrn, ← hcomm (by omega) (sweepFwd τ r x),
        comm_sweepFwd τ hcomm r (by omega) x]

private lemma comm_evacuateOp {n : ℕ} {β : Type*} (τ : Fin n → β → β)
    (hcomm : ∀ {i j : Fin n}, i.val + 2 ≤ j.val → ∀ x, τ i (τ j x) = τ j (τ i x))
    {i : Fin n} :
    ∀ (m : ℕ), m + 1 ≤ i.val → ∀ x, τ i (evacuateOp τ m x) = evacuateOp τ m (τ i x)
  | 0, _, _ => rfl
  | m + 1, hm, x => by
      simp only [evacuateOp_succ]
      rw [comm_evacuateOp τ hcomm m (by omega), comm_sweepFwd τ hcomm (m + 1) hm]

private lemma evacuateOpInv_eq_evacuateOp {n : ℕ} {β : Type*} (τ : Fin n → β → β)
    (hcomm : ∀ {i j : Fin n}, i.val + 2 ≤ j.val → ∀ x, τ i (τ j x) = τ j (τ i x)) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : β), evacuateOpInv τ k hk x = evacuateOp τ k x
  | 0, _, _ => rfl
  | 1, hk, x => by simp [evacuateOpInv, sweepBwd, sweepFwd_succ τ hk]
  | m + 2, hk, x => by
      have hm1 : m + 1 ≤ n := by omega
      have hm0 : m ≤ n := by omega
      calc
        evacuateOpInv τ (m + 2) hk x
            = sweepBwd τ (m + 1) hm1 (τ ⟨m + 1, hk⟩ (evacuateOpInv τ (m + 1) hm1 x)) := rfl
        _ = sweepBwd τ (m + 1) hm1 (τ ⟨m + 1, hk⟩ (evacuateOp τ (m + 1) x)) := by
            rw [evacuateOpInv_eq_evacuateOp τ hcomm (m + 1) hm1 x]
        _ = sweepBwd τ (m + 1) hm1 (τ ⟨m + 1, hk⟩ (evacuateOp τ m (sweepFwd τ (m + 1) x))) := rfl
        _ = sweepBwd τ (m + 1) hm1 (evacuateOp τ m (τ ⟨m + 1, hk⟩ (sweepFwd τ (m + 1) x))) := by
            rw [comm_evacuateOp τ hcomm m (by simp)]
        _ = sweepBwd τ (m + 1) hm1 (evacuateOpInv τ m hm0 (sweepFwd τ (m + 2) x)) := by
            rw [← evacuateOpInv_eq_evacuateOp τ hcomm m hm0, ← sweepFwd_succ τ hk]
        _ = evacuateOpInv τ (m + 1) hm1 (sweepFwd τ (m + 2) x) := rfl
        _ = evacuateOp τ (m + 1) (sweepFwd τ (m + 2) x) :=
            evacuateOpInv_eq_evacuateOp τ hcomm (m + 1) hm1 _
        _ = evacuateOp τ (m + 2) x := rfl

/-- For any family of involutions `τ : Fin n → β → β` whose non-adjacent members commute
(`i.val + 2 ≤ j.val → τ i (τ j x) = τ j (τ i x)`), the depth-`k` iterated prefix-sweep operator
`evacuateOp τ k` is an involution whenever `k ≤ n`. -/
theorem involutive_evacuate_of_involutive_comm {n : ℕ} {β : Type*} (τ : Fin n → β → β)
    (hinv : ∀ i x, τ i (τ i x) = x)
    (hcomm : ∀ {i j : Fin n}, i.val + 2 ≤ j.val → ∀ x, τ i (τ j x) = τ j (τ i x))
    {k : ℕ} (hk : k ≤ n) (x : β) :
    evacuateOp τ k (evacuateOp τ k x) = x := by
  rw [← evacuateOpInv_eq_evacuateOp τ hcomm k hk]
  exact evacuateOpInv_comp_evacuateOp τ hinv k hk x

/-- Iterated prefix evacuation of depth `m ≤ h` on sequences `f : Fin h → α`:
applies prefix `m`-promotion, then prefix `(m - 1)`-promotion, down to prefix `1`-promotion. -/
noncomputable def evacuatePrefixSeq (Γ : SimpleGraph α) :
    (m : ℕ) → m ≤ h → (Fin h → α) → (Fin h → α)
  | 0, _, f => f
  | m + 1, hm, f =>
      (evacuatePrefixSeq Γ) m (Nat.le_of_succ_le hm) ((prefixPromoteSeq Γ) (m + 1) hm f)

/-- Depth-`0` prefix evacuation is the identity. -/
@[simp]
theorem evacuatePrefixSeq_zero (Γ : SimpleGraph α) (hm : 0 ≤ h) (f : Fin h → α) :
    (evacuatePrefixSeq Γ) 0 hm f = f := by rfl

/-- Depth-`(m + 1)` prefix evacuation promotes the `(m + 1)`-prefix and then evacuates the
`m`-prefix. -/
@[simp]
theorem evacuatePrefixSeq_succ (Γ : SimpleGraph α) (m : ℕ) (hm : m + 1 ≤ h) (f : Fin h → α) :
    (evacuatePrefixSeq Γ) (m + 1) hm f =
      (evacuatePrefixSeq Γ) m (Nat.le_of_succ_le hm) ((prefixPromoteSeq Γ) (m + 1) hm f) := by rfl

/-- Graph evacuation `ε_Γ` on sequences `f : Fin h → α`, defined as
`∂_{1,Γ} ∘ ∂_{2,Γ} ∘ ⋯ ∘ ∂_{h,Γ}`. -/
noncomputable def evacuateSeq (Γ : SimpleGraph α) (f : Fin h → α) : Fin h → α :=
  (evacuatePrefixSeq Γ) h le_rfl f

/-- Unfolding equation for `(evacuateSeq Γ)`. -/
theorem evacuateSeq_def (Γ : SimpleGraph α) (f : Fin h → α) :
    (evacuateSeq Γ) f = (evacuatePrefixSeq Γ) h le_rfl f := by rfl

private lemma evacuatePrefixSeq_succ_eq_evacuateOp (Γ : SimpleGraph α) :
    ∀ (m : ℕ) (hm : m + 1 ≤ h) (f : Fin h → α),
      (evacuatePrefixSeq Γ) (m + 1) hm f = evacuateOp (fun i ↦ (swapStep Γ) i) m f
  | 0, hm, f => by simp [evacuatePrefixSeq, evacuateOp]
  | m + 1, hm, f => by
      rw [evacuatePrefixSeq, evacuatePrefixSeq_succ_eq_evacuateOp Γ m (Nat.le_of_succ_le hm),
        prefixPromoteSeq_eq_fold_swapStep Γ (m + 2) hm f]
      rfl

/-- Malvenuto–Reutenauer's evacuation theorem: graph evacuation `(evacuateSeq Γ)` is an involution
on sequences `Fin h → α`. -/
@[simp]
theorem evacuateSeq_involutive (Γ : SimpleGraph α) (f : Fin h → α) :
    (evacuateSeq Γ) ((evacuateSeq Γ) f) = f := by
  cases h with
  | zero => exact Subsingleton.elim _ _
  | succ n =>
      unfold evacuateSeq
      rw [evacuatePrefixSeq_succ_eq_evacuateOp Γ n le_rfl,
        evacuatePrefixSeq_succ_eq_evacuateOp Γ n le_rfl]
      exact involutive_evacuate_of_involutive_comm
        (fun i : Fin n ↦ @swapStep α (n + 1) Γ i)
        (fun i g ↦ @swapStep_involutive α (n + 1) Γ i g)
        (fun hij g ↦ @swapStep_comm α (n + 1) Γ _ _ hij g)
        le_rfl f

end PrefixPromotionAndEvacuation

/-! ### 5. Permutation equivalence, injectivity, and range preservation -/

section PermEquivalence

variable {α : Type*} {h : ℕ}

private lemma range_eq_of_exists_perm {f g : Fin h → α}
    (hperm : ∃ σ : Equiv.Perm (Fin h), g = f ∘ σ) :
    Set.range g = Set.range f := by
  rcases hperm with ⟨σ, rfl⟩
  ext y
  simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨σ x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨σ.symm x, by simpa using hx⟩⟩

/-- `(promoteSeq Γ) f` is obtained from `f` by precomposition with a permutation of `Fin h`. -/
theorem exists_perm_promoteSeq (Γ : SimpleGraph α) (f : Fin h → α) :
    ∃ σ : Equiv.Perm (Fin h), (promoteSeq Γ) f = f ∘ σ :=
  ⟨(promotionPerm (Γ.comap f)).symm, rfl⟩

/-- `(promoteSeq Γ) f` is injective if and only if `f` is injective. -/
theorem promoteSeq_injective_iff (Γ : SimpleGraph α) (f : Fin h → α) :
    Function.Injective ((promoteSeq Γ) f) ↔ Function.Injective f := by
  rcases (exists_perm_promoteSeq Γ) f with ⟨σ, hσ⟩
  exact hσ ▸ σ.injective_comp f

/-- `(promoteSeq Γ) f` has the same range as `f`. -/
@[simp]
theorem range_promoteSeq (Γ : SimpleGraph α) (f : Fin h → α) :
    Set.range ((promoteSeq Γ) f) = Set.range f :=
  range_eq_of_exists_perm ((exists_perm_promoteSeq Γ) f)

/-- `(swapStep Γ) i f` is obtained from `f` by precomposition with a permutation of `Fin h`. -/
theorem exists_perm_swapStep (Γ : SimpleGraph α) (i : Fin (h - 1)) (f : Fin h → α) :
    ∃ σ : Equiv.Perm (Fin h), (swapStep Γ) i f = f ∘ σ :=
  ⟨((adjSwapPerm (Γ.comap f)) i).symm, rfl⟩

private lemma exists_perm_foldl_swapStep (Γ : SimpleGraph α) (L : List (Fin (h - 1))) :
    ∀ f : Fin h → α, ∃ σ : Equiv.Perm (Fin h),
      L.foldl (fun g i ↦ (swapStep Γ) i g) f = f ∘ σ := by
  induction L with
  | nil => exact fun _ ↦ ⟨Equiv.refl _, rfl⟩
  | cons i L ih =>
      intro f
      rcases (exists_perm_swapStep Γ) i f with ⟨σ₁, hσ₁⟩
      rcases ih ((swapStep Γ) i f) with ⟨σ₂, hσ₂⟩
      exact ⟨σ₂.trans σ₁, by rw [List.foldl_cons, hσ₂, hσ₁]; rfl⟩

/-- `(prefixPromoteSeq Γ) r hr f` is obtained from `f` by precomposition with a permutation of
`Fin h`. -/
theorem exists_perm_prefixPromoteSeq (Γ : SimpleGraph α) (r : ℕ) (hr : r ≤ h) (f : Fin h → α) :
    ∃ σ : Equiv.Perm (Fin h), (prefixPromoteSeq Γ) r hr f = f ∘ σ := by
  rw [prefixPromoteSeq_eq_fold_swapStep]
  exact exists_perm_foldl_swapStep Γ _ f

/-- `(prefixPromoteSeq Γ) r hr f` is injective if and only if `f` is injective. -/
theorem prefixPromoteSeq_injective_iff (Γ : SimpleGraph α) (r : ℕ) (hr : r ≤ h) (f : Fin h → α) :
    Function.Injective ((prefixPromoteSeq Γ) r hr f) ↔ Function.Injective f := by
  rcases (exists_perm_prefixPromoteSeq Γ) r hr f with ⟨σ, hσ⟩
  exact hσ ▸ σ.injective_comp f

/-- `(prefixPromoteSeq Γ) r hr f` has the same range as `f`. -/
@[simp]
theorem range_prefixPromoteSeq (Γ : SimpleGraph α) (r : ℕ) (hr : r ≤ h) (f : Fin h → α) :
    Set.range ((prefixPromoteSeq Γ) r hr f) = Set.range f :=
  range_eq_of_exists_perm ((exists_perm_prefixPromoteSeq Γ) r hr f)

/-- `(evacuatePrefixSeq Γ) m hm f` is obtained from `f` by precomposition with a permutation of
`Fin h`. -/
theorem exists_perm_evacuatePrefixSeq (Γ : SimpleGraph α) :
    ∀ (m : ℕ) (hm : m ≤ h) (f : Fin h → α),
      ∃ σ : Equiv.Perm (Fin h), (evacuatePrefixSeq Γ) m hm f = f ∘ σ
  | 0, _, _ => ⟨Equiv.refl _, rfl⟩
  | m + 1, hm, f => by
      rcases (exists_perm_prefixPromoteSeq Γ) (m + 1) hm f with ⟨σ₁, hσ₁⟩
      rcases (exists_perm_evacuatePrefixSeq Γ) m (Nat.le_of_succ_le hm)
        ((prefixPromoteSeq Γ) (m + 1) hm f) with ⟨σ₂, hσ₂⟩
      exact ⟨σ₂.trans σ₁, by rw [evacuatePrefixSeq, hσ₂, hσ₁]; rfl⟩

/-- `(evacuateSeq Γ) f` is obtained from `f` by precomposition with a permutation of `Fin h`. -/
theorem exists_perm_evacuateSeq (Γ : SimpleGraph α) (f : Fin h → α) :
    ∃ σ : Equiv.Perm (Fin h), (evacuateSeq Γ) f = f ∘ σ :=
  (exists_perm_evacuatePrefixSeq Γ) h le_rfl f

/-- `(evacuateSeq Γ) f` is injective if and only if `f` is injective. -/
theorem evacuateSeq_injective_iff (Γ : SimpleGraph α) (f : Fin h → α) :
    Function.Injective ((evacuateSeq Γ) f) ↔ Function.Injective f := by
  rcases (exists_perm_evacuateSeq Γ) f with ⟨σ, hσ⟩
  exact hσ ▸ σ.injective_comp f

/-- `(evacuateSeq Γ) f` has the same range as `f`. -/
@[simp]
theorem range_evacuateSeq (Γ : SimpleGraph α) (f : Fin h → α) :
    Set.range ((evacuateSeq Γ) f) = Set.range f :=
  range_eq_of_exists_perm ((exists_perm_evacuateSeq Γ) f)

end PermEquivalence

/-! ### 6. Subgraph track-equality criterion -/

section SubgraphTrackEquality

variable {α : Type*} {h : ℕ}

/-- Subgraph track equality criterion: if `G₁ ≤ G₂` on `Fin h` and every missing forward edge
`i < j` of `G₂` not in `G₁` admits an intermediate forward neighbor `z` of `i` in `G₁` with
`i < z < j`, then `G₁` and `G₂` have the same promotion track. -/
theorem promotionTrack_eq_of_le_of_intermediate {G₁ G₂ : SimpleGraph (Fin h)} (hle : G₁ ≤ G₂)
    (hinter : ∀ {i j : Fin h}, i < j → G₂.Adj i j → ¬ G₁.Adj i j →
      ∃ z : Fin h, i < z ∧ z < j ∧ G₁.Adj i z) :
    (promotionTrack G₁) = (promotionTrack G₂) := by
  apply (promotionTrack_eq_of_spec G₁)
  · exact fun hh ↦ ⟨(promotionTrack_ne_nil G₂) hh, (promotionTrack_head G₂) hh⟩
  · exact (promotionTrack_pairwise_lt G₂)
  · intro a ha
    have hsucc := (promotionTrack_adj_succ G₂) a ha
    by_contra hnadj
    rcases hinter hsucc.1 hsucc.2 hnadj with ⟨z, hz1, hz2, hadj1⟩
    exact (promotionTrack_min_succ G₂) a ha hz1 hz2 (hle hadj1)
  · exact fun a ha _ h1 h2 hadj1 ↦ (promotionTrack_min_succ G₂) a ha h1 h2 (hle hadj1)
  · intro hne j hj hadj1
    have hh : 0 < h := by
      by_contra h0
      have hzero : h = 0 := by omega
      subst hzero; exact hne (promotionTrack_zero G₂)
    exact (promotionTrack_last_maximal G₂) hh hj (hle hadj1)

/-- Under the subgraph intermediate-neighbor hypothesis of
`promotionTrack_eq_of_le_of_intermediate`, `G₁` and `G₂` have the same promotion permutation. -/
theorem promotionPerm_eq_of_le_of_intermediate {G₁ G₂ : SimpleGraph (Fin h)} (hle : G₁ ≤ G₂)
    (hinter : ∀ {i j : Fin h}, i < j → G₂.Adj i j → ¬ G₁.Adj i j →
      ∃ z : Fin h, i < z ∧ z < j ∧ G₁.Adj i z) :
    (promotionPerm G₁) = (promotionPerm G₂) :=
  promotionPerm_eq_of_promotionTrack_eq (promotionTrack_eq_of_le_of_intermediate hle hinter)

/-- Sequence promotion equality criterion: if `Γ₁.comap f ≤ Γ₂.comap f` and every missing forward
edge of `Γ₂.comap f` admits an intermediate forward neighbor in `Γ₁.comap f`, then
`(promoteSeq Γ₁) f = (promoteSeq Γ₂) f`. -/
theorem promoteSeq_eq_of_le_of_intermediate {Γ₁ Γ₂ : SimpleGraph α} {f : Fin h → α}
    (hle : Γ₁.comap f ≤ Γ₂.comap f)
    (hinter : ∀ {i j : Fin h}, i < j → Γ₂.Adj (f i) (f j) → ¬ Γ₁.Adj (f i) (f j) →
      ∃ z : Fin h, i < z ∧ z < j ∧ Γ₁.Adj (f i) (f z)) :
    (promoteSeq Γ₁) f = (promoteSeq Γ₂) f := by
  have hperm := promotionPerm_eq_of_le_of_intermediate hle hinter
  funext i; simp [promoteSeq, hperm]

end SubgraphTrackEquality

/-! ### 7. Concrete non-vacuity witnesses -/

section Witnesses

private def edgeGraphFin3 : SimpleGraph (Fin 3) :=
  fromRel (fun a b : Fin 3 ↦ a = 0 ∧ b = 2)

private lemma edgeGraphFin3_adj (a b : Fin 3) :
    edgeGraphFin3.Adj a b ↔ (a = 0 ∧ b = 2) ∨ (b = 0 ∧ a = 2) := by
  fin_cases a <;> fin_cases b <;> simp [edgeGraphFin3]

private lemma edgeGraphFin3_promotionTrack : (promotionTrack edgeGraphFin3) = [0, 2] := by
  apply (promotionTrack_eq_of_spec edgeGraphFin3) (fun _ ↦ ⟨by simp, rfl⟩) (by decide)
  · intro a ha
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0; simp [edgeGraphFin3_adj]
  · intro a ha j h1 h2
    have ha0 : a = 0 := by simp at ha; omega
    subst ha0
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    subst hj1; simp [edgeGraphFin3_adj]
  · intro _ j hj; fin_cases j <;> simp_all

private lemma topFin3_promotionTrack : (promotionTrack (⊤ : SimpleGraph (Fin 3))) = [0, 1, 2] := by
  apply (promotionTrack_eq_of_spec (⊤ : SimpleGraph (Fin 3))) (fun _ ↦ ⟨by simp, rfl⟩) (by decide)
  · intro a ha
    have : a = 0 ∨ a = 1 := by simp at ha; omega
    rcases this with rfl | rfl <;> simp
  · intro a ha j h1 h2
    have : a = 0 ∨ a = 1 := by simp at ha; omega
    rcases this with rfl | rfl <;> fin_cases j <;> simp_all
  · intro _ j hj; fin_cases j <;> simp_all

/-- Non-vacuity witness on `Fin 3`: there exist strict subgraphs `G₁ < G₂` on `Fin 3` with
distinct promotion tracks, distinct promotion permutations, and `(promotionPerm G₁) ≠ 1`. -/
theorem exists_strict_lt_distinct_promotionTrack_fin3 :
    ∃ G₁ G₂ : SimpleGraph (Fin 3),
      G₁ < G₂ ∧
      (promotionTrack G₁) ≠ (promotionTrack G₂) ∧
      (promotionPerm G₁) ≠ (promotionPerm G₂) ∧
      (promotionPerm G₁) ≠ 1 := by
  have hp1 : ((promotionPerm edgeGraphFin3) 0).val = 1 := by
    simpa [edgeGraphFin3_promotionTrack] using
      (promotionPerm_apply_track edgeGraphFin3) 0 (by simp [edgeGraphFin3_promotionTrack])
  have hp2 : ((promotionPerm (⊤ : SimpleGraph (Fin 3))) 0).val = 0 := by
    simpa [topFin3_promotionTrack] using
      (promotionPerm_apply_track (⊤ : SimpleGraph (Fin 3))) 0 (by simp [topFin3_promotionTrack])
  refine ⟨edgeGraphFin3, ⊤, lt_of_le_of_ne le_top ?_, ?_, ?_, ?_⟩
  · intro heq
    have h01 : edgeGraphFin3.Adj 0 1 := by rw [heq]; simp
    simp [edgeGraphFin3_adj] at h01
  · rw [edgeGraphFin3_promotionTrack, topFin3_promotionTrack]; decide
  · intro heq; rw [heq] at hp1; omega
  · intro heq; rw [heq] at hp1; simp at hp1

private def edgeGraphFin4 : SimpleGraph (Fin 4) :=
  fromRel (fun a b : Fin 4 ↦ a = 0 ∧ b = 2)

private lemma edgeGraphFin4_adj (a b : Fin 4) :
    edgeGraphFin4.Adj a b ↔ (a = 0 ∧ b = 2) ∨ (b = 0 ∧ a = 2) := by
  fin_cases a <;> fin_cases b <;> simp [edgeGraphFin4]

private def vec4 (a b c d : Fin 4) : Fin 4 → Fin 4
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

private lemma edgeGraphFin4_promoteSeq_id :
    (promoteSeq edgeGraphFin4) id = vec4 1 0 3 2 := by
  rw [promoteSeq_eq_fold_swapStep, show List.finRange 3 = [0, 1, 2] by decide]
  simp only [List.foldl_cons, List.foldl_nil]
  have h0 : (swapStep edgeGraphFin4) 0 id = vec4 1 0 2 3 := by
    rw [swapStep_of_not_adj edgeGraphFin4 0 id (by simp [edgeGraphFin4_adj])]
    funext j; fin_cases j <;> rfl
  rw [h0, swapStep_of_adj edgeGraphFin4 1 _ (by simp [vec4, edgeGraphFin4_adj]),
    swapStep_of_not_adj edgeGraphFin4 2 _ (by simp [vec4, edgeGraphFin4_adj])]
  funext j; fin_cases j <;> rfl

/-- Non-vacuity witness on `Fin 4`: there exist a graph `Γ` and sequence `f : Fin 4 → Fin 4`
such that `promoteSeq Γ f ≠ f`, `evacuateSeq Γ f ≠ f`, and
`evacuateSeq Γ (evacuateSeq Γ f) = f`. -/
theorem exists_nontrivial_evacuateSeq_fin4 :
    ∃ (Γ : SimpleGraph (Fin 4)) (f : Fin 4 → Fin 4),
      (promoteSeq Γ) f ≠ f ∧
      (evacuateSeq Γ) f ≠ f ∧
      (evacuateSeq Γ) ((evacuateSeq Γ) f) = f := by
  refine ⟨edgeGraphFin4, id, ?_, ?_, (evacuateSeq_involutive edgeGraphFin4) id⟩
  · intro heq
    have h0 := congrFun (edgeGraphFin4_promoteSeq_id.symm.trans heq) 0
    simp [vec4] at h0
  · have hp4 : @prefixPromoteSeq (Fin 4) 4 edgeGraphFin4 4 le_rfl id = vec4 1 0 3 2 := by
      rw [prefixPromoteSeq_self, edgeGraphFin4_promoteSeq_id]
    have hp3 : @prefixPromoteSeq (Fin 4) 4 edgeGraphFin4 3 (by decide) (vec4 1 0 3 2) =
        vec4 0 3 1 2 := by
      rw [prefixPromoteSeq_eq_fold_swapStep,
        show (List.finRange 3).take 2 = [0, 1] by decide]
      simp only [List.foldl_cons, List.foldl_nil]
      have h0 : (swapStep edgeGraphFin4) 0 (vec4 1 0 3 2) = vec4 0 1 3 2 := by
        rw [swapStep_of_not_adj edgeGraphFin4 0 _ (by simp [vec4, edgeGraphFin4_adj])]
        funext j; fin_cases j <;> rfl
      rw [h0, swapStep_of_not_adj edgeGraphFin4 1 _ (by simp [vec4, edgeGraphFin4_adj])]
      funext j; fin_cases j <;> rfl
    have hp2 : @prefixPromoteSeq (Fin 4) 4 edgeGraphFin4 2 (by decide) (vec4 0 3 1 2) =
        vec4 3 0 1 2 := by
      rw [prefixPromoteSeq_eq_fold_swapStep,
        show (List.finRange 3).take 1 = [0] by decide]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [swapStep_of_not_adj edgeGraphFin4 0 _ (by simp [vec4, edgeGraphFin4_adj])]
      funext j; fin_cases j <;> rfl
    have hevac : (evacuateSeq edgeGraphFin4) id = vec4 3 0 1 2 := by
      change (evacuatePrefixSeq edgeGraphFin4) 4 le_rfl id = vec4 3 0 1 2
      rw [evacuatePrefixSeq, hp4, evacuatePrefixSeq, hp3, evacuatePrefixSeq, hp2,
        evacuatePrefixSeq, prefixPromoteSeq_one, evacuatePrefixSeq]
    intro heq
    have h0 := congrFun (hevac.symm.trans heq) 0
    simp [vec4] at h0

end Witnesses

end PaperLib.SimpleGraph
