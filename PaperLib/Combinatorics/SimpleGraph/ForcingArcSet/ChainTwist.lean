/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ForcingArcSet.Basic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chain-Twist Walk Reduction, Forcing Arc Set Characterization, and Fiber Contraction

This module develops structural theory for forcing arc sets and chain twists on simple graphs
(`SimpleGraph V`): reduction of non-backtracking closed chain-twist walks to simple chain twists,
the exact characterization of forcing arc sets on finite graphs via absence of chain twists, the
general fiber-contraction projection lemma for chain twists, and concrete witnesses on
`cycleGraph 4` and `hypercubeGraph 2`.

## Main definitions

- `PaperLib.SimpleGraph.cycleGraphFourWalk`, `PaperLib.SimpleGraph.cycleGraphFourDoubleWalk`,
  `PaperLib.SimpleGraph.hypercubeTwoCycle`: concrete 4-cycle and double-walk witnesses.

## Main results

- `PaperLib.SimpleGraph.Walk.IsNonBacktracking.exists_isChainTwist_of_isChainTwistWalk`:
  reduction of non-backtracking closed chain-twist walks to simple chain twists.
- `PaperLib.SimpleGraph.IsForcingArcSet.not_exists_isChainTwist`,
  `PaperLib.SimpleGraph.IsChainArcSet.isForcingArcSet_iff_not_exists_isChainTwist`,
  `PaperLib.SimpleGraph.isForcingArcSet_iff_isChainArcSet_and_not_exists_isChainTwist`:
  finite forcing arc set characterization via absence of chain twists.
- `PaperLib.SimpleGraph.Walk.IsChainTwist.exists_isChainTwist_proj`: fiber-contraction
  projection lemma for chain twists.

## References

- L. Hogben, J. C.-H. Lin, B. L. Shader, *Inverse Problems and Zero Forcing for Graphs*,
  AMS, 2022. DOI: `10.1090/surv/270`.
- R. Diestel, *Graph Theory*, Springer, 2017. DOI: `10.1007/978-3-662-53622-3`.
- F. Barioli et al., *Zero forcing sets and the minimum rank of graphs*,
  Linear Algebra Appl. (2007). DOI: `10.1016/j.laa.2007.10.009`.
- C. J. Edholm et al., *Vertex and edge spread of zero forcing number...*,
  Linear Algebra Appl. (2010). DOI: `10.1016/j.laa.2010.10.015`.
- F. Barioli et al., *Parameters Related to Tree-Width, Zero Forcing, and Maximum Nullity*,
  J. Graph Theory (2012). DOI: `10.1002/jgt.21637`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Cyclic Dart Helpers and Closed Chain-Twist Walk Reduction -/

namespace Walk

open _root_.SimpleGraph.Walk

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma darts_snd_eq_darts_fst_next {u : V} (w : G.Walk u u)
    (i : Fin w.darts.length) :
    w.darts[i].snd = (w.darts[(i.1 + 1) % w.darts.length]'(Nat.mod_lt _ i.pos)).fst := by
  have hi : i.1 < w.darts.length := i.2
  rcases (by omega : i.1 + 1 < w.darts.length ∨ i.1 + 1 = w.darts.length) with hlt | heq
  · simp only [Fin.getElem_fin, Nat.mod_eq_of_lt hlt, darts_getElem_eq_getVert _ hi,
      darts_getElem_eq_getVert _ hlt]
  · have hmod : (i.1 + 1) % w.darts.length = 0 := by rw [heq, Nat.mod_self]
    have hlen : i.1 + 1 = w.length := by simpa [length_darts] using heq
    have h1 : w.darts[i].snd = w.getVert (i.1 + 1) :=
      congrArg (fun d : G.Dart ↦ d.snd) (darts_getElem_eq_getVert i.1 hi)
    have h2 : (w.darts[(i.1 + 1) % w.darts.length]'(Nat.mod_lt _ i.pos)).fst = w.getVert 0 := by
      simp only [hmod]
      exact congrArg (fun d : G.Dart ↦ d.fst) (darts_getElem_eq_getVert 0 i.pos)
    rw [h1, h2, hlen, getVert_length, getVert_zero]

private lemma isChainTwistWalk_iff_isChainTwistPath_and_wrap {F : Set (V × V)} {u : V}
    (w : G.Walk u u) :
    IsChainTwistWalk F w ↔
      0 < w.darts.length ∧ IsChainTwistPath F w ∧
        (∀ hpos : 0 < w.darts.length,
          w.darts[w.darts.length - 1].toProd ∉ F → w.darts[0].toProd ∈ F) := by
  refine ⟨fun hw ↦ ⟨((isChainTwistWalk_iff F w).mp hw).1, hw.isChainTwistPath,
      fun hpos hmem ↦ ?_⟩, fun ⟨hpos, hpath, hwrap⟩ ↦ (isChainTwistWalk_iff F w).mpr
      ⟨hpos, fun i hmem ↦ ?_⟩⟩
  · have hmod : ((w.darts.length - 1) + 1) % w.darts.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    have h := ((isChainTwistWalk_iff F w).mp hw).2 ⟨w.darts.length - 1,
      Nat.sub_lt hpos Nat.one_pos⟩ hmem
    simpa only [hmod] using h
  · rcases (by omega : i.1 + 1 < w.darts.length ∨ i.1 + 1 = w.darts.length) with hlt | heq
    · simpa only [Nat.mod_eq_of_lt hlt] using ((isChainTwistPath_iff F w).mp hpath) i.1 hlt hmem
    · have hmod : (i.1 + 1) % w.darts.length = 0 := by rw [heq, Nat.mod_self]
      have hisub : i.1 = w.darts.length - 1 := by omega
      simp only [hmod]; exact hwrap hpos (by simpa [hisub] using hmem)

private lemma two_le_length_of_length_pos {u : V} (w : G.Walk u u) (hpos : 0 < w.darts.length) :
    2 ≤ w.darts.length := by
  by_contra hlt
  have h1 : w.darts.length = 1 := by omega
  have hadj : G.Adj (w.getVert 0) (w.getVert 1) :=
    w.adj_getVert_succ (by rw [← length_darts]; exact hpos)
  have hlen : 1 = w.length := by simpa [length_darts] using h1.symm
  rw [getVert_zero, hlen, getVert_length] at hadj
  exact G.loopless.irrefl u hadj

lemma IsChainTwistWalk.exists_mem_darts {F : Set (V × V)} {u : V} {w : G.Walk u u}
    (hw : IsChainTwistWalk F w) : ∃ d ∈ w.darts, d.toProd ∈ F := by
  have hpos := ((isChainTwistWalk_iff F w).mp hw).1
  have h2 := two_le_length_of_length_pos w hpos
  by_cases h0 : w.darts[0].toProd ∈ F
  · exact ⟨w.darts[0], List.getElem_mem _, h0⟩
  · exact ⟨w.darts[1], List.getElem_mem _,
      ((isChainTwistPath_iff F w).mp hw.isChainTwistPath) 0 (by omega) h0⟩

private def IsInteriorNonBacktracking {u v : V} (p : G.Walk u v) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < p.darts.length) →
    p.darts[i + 1] ≠ (p.darts[i]'(Nat.lt_of_succ_lt hi)).symm

private lemma IsNonBacktracking.isInteriorNonBacktracking {u : V} {w : G.Walk u u}
    (hnb : IsNonBacktracking w) : IsInteriorNonBacktracking w := fun i hi ↦ by
  have h := ((isNonBacktracking_iff w).mp hnb).2 ⟨i, Nat.lt_of_succ_lt hi⟩
  simpa only [Fin.getElem_fin, Nat.mod_eq_of_lt hi] using h

private lemma IsInteriorNonBacktracking.of_isSubwalk {u₁ v₁ u₂ v₂ : V}
    {p₁ : G.Walk u₁ v₁} {p₂ : G.Walk u₂ v₂} (h₂ : IsInteriorNonBacktracking p₂)
    (hsub : p₁.IsSubwalk p₂) : IsInteriorNonBacktracking p₁ := by
  obtain ⟨s, t, hst⟩ := hsub.darts_isInfix
  intro i hi heq
  have hi2 : s.length + i + 1 < p₂.darts.length := by
    rw [← hst, List.length_append, List.length_append]; omega
  have h1 : p₂.darts[s.length + i]'(Nat.lt_of_succ_lt hi2) = p₁.darts[i] := by
    simp only [← hst, List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, List.getElem_append_left (Nat.lt_of_succ_lt hi)]
  have h2 : p₂.darts[s.length + i + 1]'hi2 = p₁.darts[i + 1] := by
    have hidx : s.length + i + 1 = s.length + (i + 1) := by omega
    have h1' : (s ++ (p₁.darts ++ t))[s.length + (i + 1)]'(by
        rw [List.length_append, List.length_append]; omega) = p₁.darts[i + 1] := by
      simp only [List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem_append_left hi]
    simpa only [← hst, List.append_assoc, hidx] using h1'
  exact h₂ (s.length + i) hi2 (by rw [h1, h2, heq])

private lemma isNonBacktracking_of_isInteriorNonBacktracking {u : V} {w : G.Walk u u}
    (h3 : 3 ≤ w.darts.length) (hint : IsInteriorNonBacktracking w)
    (hwrap : w.darts[0] ≠ (w.darts[w.darts.length - 1]).symm) : IsNonBacktracking w := by
  refine (isNonBacktracking_iff w).mpr ⟨h3, fun i heq ↦ ?_⟩
  rcases (by omega : i.1 + 1 < w.darts.length ∨ i.1 + 1 = w.darts.length) with hlt | heq'
  · simp only [Fin.getElem_fin, Nat.mod_eq_of_lt hlt] at heq; exact hint i.1 hlt heq
  · have hmod : (i.1 + 1) % w.darts.length = 0 := by rw [heq', Nat.mod_self]
    have hisub : i.1 = w.darts.length - 1 := by omega
    simp only [Fin.getElem_fin, hmod] at heq; exact hwrap (by simpa [hisub] using heq)

private lemma peel_chainTwistWalk {F : Set (V × V)} (hF : IsArcSet G F) :
    ∀ n : ℕ, ∀ {y : V} (W : G.Walk y y), W.length = n →
      3 ≤ W.darts.length → IsChainTwistWalk F W → IsInteriorNonBacktracking W →
      ∃ (z : V) (w' : G.Walk z z), w'.length ≤ W.length ∧
        IsNonBacktracking w' ∧ IsChainTwistWalk F w' := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y W hWlen h3 hct hint
    have hct_pos : 0 < W.darts.length := ((isChainTwistWalk_iff F W).mp hct).1
    by_cases hwrap : W.darts[0] = (W.darts[W.darts.length - 1]).symm
    · have hWne1 : W.length ≠ 1 := by rw [← length_darts]; omega
      have hlast_fst : W.darts[W.darts.length - 1].fst = W.penultimate :=
        (congrArg (fun d : G.Dart ↦ d.fst)
          (darts_getElem_eq_getVert (W.darts.length - 1) (Nat.sub_lt hct_pos Nat.one_pos))).trans
          (congrArg (fun k ↦ W.getVert (k - 1)) (length_darts W))
      have h0_snd : W.darts[0].snd = W.snd :=
        congrArg (fun d : G.Dart ↦ d.snd) (darts_getElem_eq_getVert 0 hct_pos)
      have hend : W.tail.penultimate = W.snd := by
        rw [penultimate_tail_eq_penultimate hWne1, ← hlast_fst, ← h0_snd]
        exact congrArg (fun d : G.Dart ↦ d.snd) hwrap.symm
      let W' : G.Walk W.snd W.snd := W.tail.dropLast.copy rfl hend
      have hW'sub : W'.IsSubwalk W := ((isSubwalk_drop W 1).dropLast).copy rfl hend rfl rfl
      have hW'darts : W'.darts = W.darts.tail.dropLast := by simp [W']
      have hW'dlen : W'.darts.length = W.darts.length - 2 := by
        rw [hW'darts, List.length_dropLast, List.length_tail]; omega
      have hW'get : ∀ i (hi : i < W'.darts.length),
          W'.darts[i] = W.darts[i + 1]'(by omega) := fun i hi ↦ by
        simp only [hW'darts, List.getElem_dropLast, List.getElem_tail]
      have hW'pos : 0 < W'.darts.length := by omega
      have hW'2 : 2 ≤ W'.darts.length := two_le_length_of_length_pos W' hW'pos
      have hW'3 : 3 ≤ W'.darts.length := by
        by_contra hlt2
        have hlen2 : W'.darts.length = 2 := by omega
        have h1lt : 1 < W'.darts.length := by omega
        have hd0 : W'.darts[0].fst = W.snd :=
          (congrArg (fun d : G.Dart ↦ d.fst)
            (darts_getElem_eq_getVert (p := W') 0 hW'pos)).trans (getVert_zero W')
        have hd1 : W'.darts[1].snd = W.snd := by
          have hlen2' : 1 + 1 = W'.length := by rw [← length_darts]; exact hlen2.symm
          have h := congrArg (fun d : G.Dart ↦ d.snd) (darts_getElem_eq_getVert (p := W') 1 h1lt)
          exact h.trans (by dsimp only; rw [hlen2', getVert_length])
        have hdmid : W'.darts[1].fst = W'.darts[0].snd := by
          have h0 := congrArg (fun d : G.Dart ↦ d.snd) (darts_getElem_eq_getVert (p := W') 0 hW'pos)
          have h1 := congrArg (fun d : G.Dart ↦ d.fst) (darts_getElem_eq_getVert (p := W') 1 h1lt)
          exact h1.trans h0.symm
        have hback : W'.darts[1] = W'.darts[0].symm := by
          apply Dart.ext; exact Prod.ext hdmid (hd1.trans hd0.symm)
        rw [hW'get 0 hW'pos, hW'get 1 h1lt] at hback; exact hint 1 (by omega) hback
      have hW'path : IsChainTwistPath F W' := hct.isChainTwistPath.of_isSubwalk hW'sub
      have hW'int : IsInteriorNonBacktracking W' := hint.of_isSubwalk hW'sub
      have hW'wrap : W'.darts[W'.darts.length - 1].toProd ∉ F → W'.darts[0].toProd ∈ F := by
        intro hlast
        by_contra h0
        have hW0 : W.darts[0].toProd ∈ F := by
          by_contra hnot
          have h1 := ((isChainTwistPath_iff F W).mp hct.isChainTwistPath) 0 (by omega) hnot
          rw [← hW'get 0 hW'pos] at h1; exact h0 h1
        have hlast_eq : W'.darts[W'.darts.length - 1]'(Nat.sub_lt hW'pos Nat.one_pos) =
            W.darts[W.darts.length - 2]'(by omega) := by
          rw [hW'get _ (Nat.sub_lt hW'pos Nat.one_pos)]; congr 1; omega
        have hWlast_sub : (W.darts[W.darts.length - 2]'(by omega)).toProd ∉ F := by
          rw [← hlast_eq]; exact hlast
        have hWlast : (W.darts[W.darts.length - 1]'(Nat.sub_lt hct_pos Nat.one_pos)).toProd ∈
            F := by
          have h := ((isChainTwistPath_iff F W).mp hct.isChainTwistPath)
            (W.darts.length - 2) (by omega) hWlast_sub
          have heq_idx : W.darts[W.darts.length - 2 + 1]'(by omega) =
              W.darts[W.darts.length - 1]'(Nat.sub_lt hct_pos Nat.one_pos) := by congr 1; omega
          rwa [← heq_idx]
        have hsymm : (W.darts[W.darts.length - 1]'(Nat.sub_lt hct_pos Nat.one_pos)).toProd =
            (W.darts[0].snd, W.darts[0].fst) := by
          have hs := congrArg Dart.toProd hwrap
          exact Prod.ext (congrArg Prod.snd hs).symm (congrArg Prod.fst hs).symm
        rw [hsymm] at hWlast; exact hF.symm_notMem hW0 hWlast
      have hW'ct : IsChainTwistWalk F W' :=
        (isChainTwistWalk_iff_isChainTwistPath_and_wrap W').mpr ⟨hW'pos, hW'path, fun _ ↦ hW'wrap⟩
      have hW'lt : W'.length < n := by
        rw [← length_darts, hW'dlen, ← hWlen, ← length_darts]; omega
      obtain ⟨z, w', hw'le, hw'nb, hw'ct⟩ := ih W'.length hW'lt W' rfl hW'3 hW'ct hW'int
      exact ⟨z, w', hw'le.trans (by omega), hw'nb, hw'ct⟩
    · exact ⟨y, W, le_rfl, isNonBacktracking_of_isInteriorNonBacktracking h3 hint hwrap, hct⟩

/-- **Closed chain-twist walk reduction**: if `G` admits a non-backtracking closed chain-twist
walk with respect to an arc set `F`, then `G` admits a simple chain twist with respect to `F`. -/
theorem IsNonBacktracking.exists_isChainTwist_of_isChainTwistWalk {F : Set (V × V)}
    (hF : IsArcSet G F) {u : V} {w : G.Walk u u} (hnb : IsNonBacktracking w)
    (hw : IsChainTwistWalk F w) : ∃ (v : V) (c : G.Walk v v), IsChainTwist F c := by
  classical
  have hmain : ∀ n : ℕ, ∀ {u : V} (w : G.Walk u u), w.length = n →
      IsNonBacktracking w → IsChainTwistWalk F w →
      ∃ (v : V) (c : G.Walk v v), IsChainTwist F c := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u w hlen hnb hw
      by_cases hpath : w.dropLast.IsPath
      · exact ⟨u, w, (isChainTwist_iff F w).mpr
          ⟨isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨hpath, hnb.three_le_length⟩, hw⟩⟩
      · have hnotnodup : ¬ w.dropLast.support.Nodup := fun hnd ↦ hpath (IsPath.mk' hnd)
        rw [List.nodup_iff_count_le_one] at hnotnodup; push Not at hnotnodup
        obtain ⟨x, hxcount⟩ := hnotnodup
        have h3w : 3 ≤ w.length := hnb.three_le_length
        have hwnil : ¬ w.Nil := not_nil_iff_lt_length.mpr (by omega)
        have hxdl : x ∈ w.dropLast.support := List.count_pos_iff.mp (by omega)
        have hx : x ∈ w.support := (isSubwalk_take w (w.length - 1)).support_subset hxdl
        let w₁ : G.Walk x x := w.rotate x hx
        have hw₁len : w₁.length = w.length := length_rotate w x hx
        have hnb₁ : IsNonBacktracking w₁ := hnb.rotate hx
        have hw₁ct : IsChainTwistWalk F w₁ := hw.rotate hx
        have hw₁nil : ¬ w₁.Nil := not_nil_iff_lt_length.mpr (by rw [hw₁len]; omega)
        have hperm : List.Perm w₁.dropLast.support w.dropLast.support := by
          rw [support_dropLast hw₁nil, support_dropLast hwnil]
          exact w₁.tail_support_perm_dropLast_support.symm.trans
            ((w.support_rotate x hx).perm.trans w.tail_support_perm_dropLast_support)
        have hxcount₁ : 2 ≤ w₁.dropLast.support.count x := by rw [hperm.count_eq]; exact hxcount
        have hne_nil : w₁.dropLast.support ≠ [] := support_ne_nil _
        have hcons : w₁.dropLast.support = x :: w₁.dropLast.support.tail := by
          have hc := (List.cons_head_tail hne_nil).symm
          rwa [List.head_eq_getElem_zero, support_getElem_zero] at hc
        have hxtail : x ∈ w₁.dropLast.support.tail := by
          rw [hcons, List.count_cons_self] at hxcount₁; exact List.count_pos_iff.mp (by omega)
        obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hxtail
        let j : ℕ := k + 1
        have hjsupp : j < w₁.dropLast.support.length := by rw [List.length_tail] at hk; omega
        have hjlt : j < w₁.length := by
          rw [length_support, length_dropLast] at hjsupp
          have h3 : 3 ≤ w₁.length := hnb₁.three_le_length; omega
        have hxj : w₁.getVert j = x := by
          have h1 : w₁.dropLast.getVert j = w₁.dropLast.support[j] :=
            getVert_eq_support_getElem _ (by rw [length_dropLast]; omega)
          have h2 : w₁.dropLast.support.tail[k] = w₁.dropLast.support[j] := by simp [j]
          rw [← getVert_dropLast hjlt, h1, ← h2, hkeq]
        have hjne1 : j ≠ 1 := fun hj1 ↦ by
          have hadj := w₁.adj_getVert_succ (by omega : 0 < w₁.length)
          rw [Nat.zero_add, getVert_zero, ← hj1, hxj] at hadj; exact G.loopless.irrefl x hadj
        have hjne_last : j ≠ w₁.length - 1 := fun heq ↦ by
          have hadj := w₁.adj_getVert_succ hjlt
          rw [show j + 1 = w₁.length by omega, getVert_length, hxj] at hadj
          exact G.loopless.irrefl x hadj
        have hjne2 : j ≠ 2 := fun hj2 ↦ by
          have h3 : 3 ≤ w₁.darts.length := ((isNonBacktracking_iff w₁).mp hnb₁).1
          have hback : w₁.darts[1] = (w₁.darts[0]).symm := by
            apply Dart.ext; rw [hj2] at hxj
            simp only [darts_getElem_eq_getVert, getVert_zero, hxj]; rfl
          have hnb0 := ((isNonBacktracking_iff w₁).mp hnb₁).2 ⟨0, by omega⟩
          simp only [Fin.getElem_fin, Nat.zero_add,
            Nat.mod_eq_of_lt (by omega : 1 < w₁.darts.length)] at hnb0
          exact hnb0 hback
        have hjne_pen : j ≠ w₁.length - 2 := fun heq ↦ by
          have h3 : 3 ≤ w₁.darts.length := ((isNonBacktracking_iff w₁).mp hnb₁).1
          have hj1 : j + 1 < w₁.darts.length := by rw [length_darts]; omega
          have hj2 : j + 2 = w₁.length := by omega
          have hback : w₁.darts[j + 1] = (w₁.darts[j]).symm := by
            apply Dart.ext
            simp only [darts_getElem_eq_getVert _ (by omega : j < w₁.darts.length),
              darts_getElem_eq_getVert _ hj1, hj2, getVert_length, hxj]; rfl
          have hnbj := ((isNonBacktracking_iff w₁).mp hnb₁).2 ⟨j, by omega⟩
          simp only [Fin.getElem_fin, Nat.mod_eq_of_lt hj1] at hnbj; exact hnbj hback
        have ⟨hj3, hjup⟩ : 3 ≤ j ∧ j + 3 ≤ w₁.length := by omega
        let W₁ : G.Walk x x := (w₁.take j).copy rfl hxj
        let W₂ : G.Walk x x := (w₁.drop j).copy hxj rfl
        have hW₁len : W₁.length = j := by simp [W₁, take_length, Nat.min_eq_left hjlt.le]
        have hW₂len : W₂.length = w₁.length - j := by simp [W₂, drop_length]
        have hW₁dlen : W₁.darts.length = j := by rw [length_darts, hW₁len]
        have hW₂dlen : W₂.darts.length = w₁.length - j := by rw [length_darts, hW₂len]
        have hW₁sub : W₁.IsSubwalk w₁ := (w₁.isSubwalk_take j).copy rfl hxj rfl rfl
        have hW₂sub : W₂.IsSubwalk w₁ := (w₁.isSubwalk_drop j).copy hxj rfl rfl rfl
        have hW₁path : IsChainTwistPath F W₁ := hw₁ct.isChainTwistPath.of_isSubwalk hW₁sub
        have hW₂path : IsChainTwistPath F W₂ := hw₁ct.isChainTwistPath.of_isSubwalk hW₂sub
        have hW₁int : IsInteriorNonBacktracking W₁ :=
          hnb₁.isInteriorNonBacktracking.of_isSubwalk hW₁sub
        have hW₂int : IsInteriorNonBacktracking W₂ :=
          hnb₁.isInteriorNonBacktracking.of_isSubwalk hW₂sub
        have hW₁dartlast : W₁.darts[W₁.darts.length - 1]'(by omega) =
            w₁.darts[j - 1]'(by rw [length_darts]; omega) := by
          simp [W₁, darts_take, Nat.min_eq_left hjlt.le]
        have hW₂dart0 : W₂.darts[0]'(by omega) = w₁.darts[j]'(by rw [length_darts]; omega) := by
          simp [W₂, darts_drop]
        have hjunc : (w₁.darts[j - 1]'(by rw [length_darts]; omega)).toProd ∉ F →
            (w₁.darts[j]'(by rw [length_darts]; omega)).toProd ∈ F := fun hnot ↦ by
          have := ((isChainTwistPath_iff F w₁).mp hw₁ct.isChainTwistPath) (j - 1)
            (by rw [length_darts]; omega) hnot
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using this
        by_cases hmem : (w₁.darts[j - 1]'(by rw [length_darts]; omega)).toProd ∈ F
        · have hW₁ct : IsChainTwistWalk F W₁ :=
            (isChainTwistWalk_iff_isChainTwistPath_and_wrap W₁).mpr
              ⟨by omega, hW₁path, fun _ hnot ↦ absurd (hW₁dartlast ▸ hmem) hnot⟩
          obtain ⟨z, w', _, hw'nb, hw'ct⟩ :=
            peel_chainTwistWalk hF W₁.length W₁ rfl (by omega) hW₁ct hW₁int
          exact ih w'.length (by omega) w' rfl hw'nb hw'ct
        · have hW₂ct : IsChainTwistWalk F W₂ :=
            (isChainTwistWalk_iff_isChainTwistPath_and_wrap W₂).mpr
              ⟨by omega, hW₂path, fun _ _ ↦ hW₂dart0 ▸ hjunc hmem⟩
          obtain ⟨z, w', _, hw'nb, hw'ct⟩ :=
            peel_chainTwistWalk hF W₂.length W₂ rfl (by omega) hW₂ct hW₂int
          exact ih w'.length (by omega) w' rfl hw'nb hw'ct
  exact hmain w.length w rfl hnb hw

end Walk

/-! ### 2. Characterization of Forcing Arc Sets via Chain Twists -/

section Characterization

open _root_.SimpleGraph.Walk

variable {V : Type*}

private lemma mem_forcingPrefix_lt_of_eq_snd {G : SimpleGraph V} {B : Set V}
    {L : List (V × V)} (hL : G.IsForcingSeq B L) {i j : ℕ} (hj : j < L.length)
    (hx : L[j].snd ∈ forcingPrefix B L i) : j < i := by
  rcases hx with hxB | hxL
  · have hmem : L[j].snd ∈ {v : V | v ∈ L.map Prod.snd} :=
      List.mem_map.mpr ⟨L[j], List.getElem_mem hj, rfl⟩
    exact absurd hmem (Set.disjoint_left.mp hL.disjoint_targets hxB)
  · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hxL
    obtain ⟨m, hm, hmeq⟩ := List.mem_take_iff_getElem.mp hp
    have hmlt : m < L.length := lt_of_lt_of_le hm (Nat.min_le_right _ _)
    have hinj := List.nodup_iff_injective_getElem.mp hL.nodup_map_snd
    have hsnd : (L.map Prod.snd)[j]'(by simpa using hj) =
        (L.map Prod.snd)[m]'(by simpa using hmlt) := by simp [hmeq, hpeq]
    have hjm : j = m := Fin.val_eq_of_eq (hinj (a₁ := ⟨j, by simpa using hj⟩)
      (a₂ := ⟨m, by simpa using hmlt⟩) hsnd)
    rw [hjm]; exact lt_of_lt_of_le hm (Nat.min_le_left _ _)

/-- No forcing arc set can admit a chain twist. -/
theorem IsForcingArcSet.not_exists_isChainTwist {G : SimpleGraph V} {F : Set (V × V)}
    (hF : IsForcingArcSet G F) : ¬ ∃ (v : V) (c : G.Walk v v), Walk.IsChainTwist F c := by
  classical
  rintro ⟨v, c, hc⟩
  obtain ⟨B, L, hL, _, hmem⟩ := (isForcingArcSet_iff G F).mp hF
  obtain ⟨d₀, hd₀, hd₀F⟩ := hc.isChainTwistWalk.exists_mem_darts
  have hex : ∃ i : ℕ, ∃ hi : i < L.length, ∃ k : Fin c.darts.length, c.darts[k].toProd = L[i] := by
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hd₀
    obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp ((hmem _).mp (hkeq ▸ hd₀F))
    exact ⟨i, hi, ⟨k, hk⟩, hieq.symm⟩
  let i := Nat.find hex
  obtain ⟨hi, k, hk⟩ := Nat.find_spec hex
  have hmin : ∀ j < i, ∀ (hj : j < L.length) (m : Fin c.darts.length),
      c.darts[m].toProd ≠ L[j] := fun j hji hj m hm ↦ Nat.find_min hex hji ⟨hj, m, hm⟩
  let N := c.darts.length
  have h3 : 3 ≤ N := ((Walk.isNonBacktracking_iff c).mp hc.isNonBacktracking).1
  let k₁ : Fin N := ⟨(k.1 + N - 1) % N, Nat.mod_lt _ k.pos⟩
  let k₂ : Fin N := ⟨(k.1 + N - 2) % N, Nat.mod_lt _ k.pos⟩
  have hk₁_next : (k₁.1 + 1) % N = k.1 := by
    dsimp [k₁]; rw [Nat.mod_add_mod, show k.1 + N - 1 + 1 = k.1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt k.2]
  have hk₂_next : (k₂.1 + 1) % N = k₁.1 := by
    dsimp [k₁, k₂]; rw [Nat.mod_add_mod, show k.1 + N - 2 + 1 = k.1 + N - 1 by omega]
  let d := c.darts[k]; let d₁ := c.darts[k₁]; let d₂ := c.darts[k₂]
  have hd₁_snd : d₁.snd = d.fst := by
    have h := Walk.darts_snd_eq_darts_fst_next c k₁
    dsimp only [d, d₁]; dsimp only [N] at hk₁_next; simpa only [Fin.getElem_fin, hk₁_next] using h
  have hd₂_snd : d₂.snd = d₁.fst := by
    have h := Walk.darts_snd_eq_darts_fst_next c k₂
    dsimp only [d₁, d₂]; dsimp only [N] at hk₂_next; simpa only [Fin.getElem_fin, hk₂_next] using h
  have hnb1 : d ≠ d₁.symm := by
    have h := ((Walk.isNonBacktracking_iff c).mp hc.isNonBacktracking).2 k₁
    dsimp only [d, d₁]; dsimp only [N] at hk₁_next; simp only [Fin.getElem_fin, hk₁_next] at h
    exact fun heq ↦ h heq
  have hne_snd : d₁.fst ≠ d.snd := fun heq ↦
    hnb1 (by apply Dart.ext; exact Prod.ext hd₁_snd.symm heq.symm)
  have hadj : G.Adj d.fst d₁.fst := (hd₁_snd ▸ d₁.adj).symm
  have hzf : G.ZeroForces (forcingPrefix B L i) d.fst d.snd := by
    have hLi := hL ⟨i, hi⟩; change G.ZeroForces (forcingPrefix B L i) L[i].1 L[i].2 at hLi
    rwa [← hk] at hLi
  have hd₁_fst_mem : d₁.fst ∈ forcingPrefix B L i := by
    by_contra hnot; exact hne_snd (hzf.2.2.2 d₁.fst hadj hnot)
  by_cases hd₁F : d₁.toProd ∈ F
  · obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((hmem _).mp hd₁F)
    have hjsnd : L[j].snd = d.fst := by
      have hs := congrArg Prod.snd hjeq; dsimp only [d₁, d] at hd₁_snd; rwa [← hs] at hd₁_snd
    exact hmin j (mem_forcingPrefix_lt_of_eq_snd hL hj (hjsnd ▸ hzf.1)) hj k₁ hjeq.symm
  · have hd₂F : d₂.toProd ∈ F := by
      by_contra hd₂_notF
      have hct := ((Walk.isChainTwistWalk_iff F c).mp hc.isChainTwistWalk).2 k₂
        (by dsimp only [d₂] at hd₂_notF; exact hd₂_notF)
      dsimp only [d₁] at hd₁F; dsimp only [N] at hk₂_next; simp only [hk₂_next] at hct
      exact hd₁F hct
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp ((hmem _).mp hd₂F)
    have hjsnd : L[j].snd = d₁.fst := by
      have hs := congrArg Prod.snd hjeq; dsimp only [d₂, d₁] at hd₂_snd; rwa [← hs] at hd₂_snd
    exact hmin j (mem_forcingPrefix_lt_of_eq_snd hL hj (hjsnd ▸ hd₁_fst_mem)) hj k₂ hjeq.symm

private def DepStep (G : SimpleGraph V) (a b : V × V) : Prop :=
  a.2 = b.1 ∨ (G.Adj b.1 a.2 ∧ a.2 ≠ b.2)

private def IsDepCycle (G : SimpleGraph V) (F : Set (V × V)) (C : List (V × V)) : Prop :=
  C ≠ [] ∧ (∀ p ∈ C, p ∈ F) ∧ ∀ i : Fin C.length,
    DepStep G C[i] (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ i.pos))

private lemma IsDepCycle.rotate {G : SimpleGraph V} {F : Set (V × V)} {C : List (V × V)}
    (hC : IsDepCycle G F C) (n : ℕ) : IsDepCycle G F (C.rotate n) := by
  refine ⟨by simpa using hC.1, fun p hp ↦ hC.2.1 p ((List.IsRotated.forall C n).perm.mem_iff.mp hp),
    fun i ↦ ?_⟩
  have hlen : (C.rotate n).length = C.length := List.length_rotate C n
  have hpos : 0 < C.length := hlen ▸ i.pos
  let j : Fin C.length := ⟨(i.1 + n) % C.length, Nat.mod_lt _ hpos⟩
  have hmod : (j.1 + 1) % C.length = ((i.1 + 1) % (C.rotate n).length + n) % C.length := by
    simp only [j, hlen]; rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  simp only [Fin.getElem_fin, List.getElem_rotate]; simpa [j, hmod] using hC.2.2 j

private lemma exists_isDepCycle_of_finite [Finite V] {G : SimpleGraph V} {F R : Set (V × V)}
    (hRne : R.Nonempty) (hRF : R ⊆ F) (hpred : ∀ a ∈ R, ∃ b ∈ R, DepStep G b a) :
    ∃ C : List (V × V), IsDepCycle G F C := by
  classical
  let step : {a : V × V // a ∈ R} → {a : V × V // a ∈ R} :=
    fun a ↦ ⟨Classical.choose (hpred a.1 a.2), (Classical.choose_spec (hpred a.1 a.2)).1⟩
  have hstep : ∀ a : {a : V × V // a ∈ R}, DepStep G (step a).1 a.1 :=
    fun a ↦ (Classical.choose_spec (hpred a.1 a.2)).2
  obtain ⟨a₀, ha₀⟩ := hRne
  let f : ℕ → {a : V × V // a ∈ R} := fun n ↦ step^[n] ⟨a₀, ha₀⟩
  obtain ⟨p, q, hne, hpq⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog hlt : p < q generalizing p q
  · exact this q p hne.symm hpq.symm (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm)
  let m : ℕ := q - p; have hm0 : 0 < m := Nat.sub_pos_of_lt hlt
  let C : List (V × V) := (List.range m).map fun k ↦ (f (q - k)).1
  have hClen : C.length = m := by simp [C]
  refine ⟨C, by intro hnil; rw [← List.length_eq_zero_iff, hClen] at hnil; omega,
    fun x hx ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact hRF (f (q - k)).2
  · have hi : i.1 < m := lt_of_lt_of_eq i.2 hClen
    have hCi : C[i.1] = (f (q - i.1)).1 := by simp [C]
    rcases (by omega : i.1 + 1 < m ∨ i.1 + 1 = m) with hlt1 | heq1
    · have hmod : (i.1 + 1) % C.length = i.1 + 1 :=
        Nat.mod_eq_of_lt (lt_of_lt_of_eq hlt1 hClen.symm)
      have hCn : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ i.pos) = (f (q - (i.1 + 1))).1 := by
        simp only [hmod, C, List.getElem_map, List.getElem_range]
      simp only [Fin.getElem_fin]; rw [hCi, hCn, show q - i.1 = (q - (i.1 + 1)) + 1 by omega]
      simpa [f, Function.iterate_succ_apply'] using hstep (f (q - (i.1 + 1)))
    · have hmod : (i.1 + 1) % C.length = 0 :=
        (congrArg (· % C.length) (calc i.1 + 1 = m := heq1
          _ = C.length := hClen.symm)).trans (Nat.mod_self _)
      have hCn : C[(i.1 + 1) % C.length]'(Nat.mod_lt _ i.pos) = (f q).1 := by
        simp only [hmod, C, List.getElem_map, List.getElem_range, Nat.sub_zero]
      simp only [Fin.getElem_fin]; rw [hCi, hCn, show q - i.1 = p + 1 by omega, ← hpq]
      simpa [f, Function.iterate_succ_apply'] using hstep (f p)

private lemma min_isDepCycle_nodup {G : SimpleGraph V} {F : Set (V × V)} {C : List (V × V)}
    (hC : IsDepCycle G F C) (hmin : ∀ C', IsDepCycle G F C' → C.length ≤ C'.length) : C.Nodup := by
  classical
  by_contra hnot
  obtain ⟨i, j, hij, hlt, heq⟩ : ∃ i j : ℕ, i < j ∧ j < C.length ∧ C[i]? = C[j]? := by
    rw [List.nodup_iff_injective_getElem] at hnot
    simp only [Function.Injective, not_forall, exists_prop] at hnot
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := hnot
    rcases lt_trichotomy i j with hlt | hEq | hgt
    · exact ⟨i, j, hlt, hj, by simp [hi, hj, heq]⟩
    · exact absurd hEq (fun h ↦ hne (Fin.ext h))
    · exact ⟨j, i, hgt, hi, by simp [hi, hj, heq]⟩
  have hi : i < C.length := lt_trans hij hlt
  have hCij : C[i] = C[j] := by simpa [hi, hlt] using heq
  let C₁ := C.rotate i; have hC₁ : IsDepCycle G F C₁ := hC.rotate i
  have hC₁len : C₁.length = C.length := List.length_rotate C i
  let d : ℕ := j - i; have hd0 : 0 < d := Nat.sub_pos_of_lt hij
  have hdlt : d < C₁.length := by rw [hC₁len]; omega
  have h0d : C₁[0]'(by omega) = C₁[d]'hdlt := by
    simp only [C₁, List.getElem_rotate]
    have hA : C[(0 + i) % C.length]'(Nat.mod_lt _ (by omega)) = C[i] := by
      congr 1; simp [Nat.mod_eq_of_lt hi]
    have hB : C[(d + i) % C.length]'(Nat.mod_lt _ (by omega)) = C[j] := by
      congr 1; rw [show d + i = j by omega, Nat.mod_eq_of_lt hlt]
    rw [hA, hB, hCij]
  let C₂ := C₁.take d; have hC₂len : C₂.length = d := List.length_take_of_le hdlt.le
  have hC₂ : IsDepCycle G F C₂ := by
    refine ⟨by intro hn; rw [← List.length_eq_zero_iff, hC₂len] at hn; omega,
      fun p hp ↦ hC₁.2.1 p (List.take_subset _ _ hp), fun k ↦ ?_⟩
    have hk : k.1 < d := lt_of_lt_of_eq k.2 hC₂len
    have hC₂k : C₂[k.1] = C₁[k.1]'(by omega) := by simp [C₂, List.getElem_take]
    rcases (by omega : k.1 + 1 < d ∨ k.1 + 1 = d) with hlt1 | heq1
    · have hmod : (k.1 + 1) % C₂.length = k.1 + 1 :=
        Nat.mod_eq_of_lt (lt_of_lt_of_eq hlt1 hC₂len.symm)
      have hC₂kn : C₂[(k.1 + 1) % C₂.length]'(Nat.mod_lt _ k.pos) = C₁[k.1 + 1]'(by omega) := by
        simp only [hmod, C₂, List.getElem_take]
      have hmod1 : (k.1 + 1) % C₁.length = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [Fin.getElem_fin]; rw [hC₂k, hC₂kn]
      simpa only [Fin.getElem_fin, hmod1] using hC₁.2.2 ⟨k.1, by omega⟩
    · have hmod : (k.1 + 1) % C₂.length = 0 :=
        (congrArg (· % C₂.length) (calc k.1 + 1 = d := heq1
          _ = C₂.length := hC₂len.symm)).trans (Nat.mod_self _)
      have hC₂kn : C₂[(k.1 + 1) % C₂.length]'(Nat.mod_lt _ k.pos) = C₁[0]'(by omega) := by
        simp only [hmod, C₂, List.getElem_take]
      have hmod1 : (k.1 + 1) % C₁.length = d := by
        rw [Nat.mod_eq_of_lt (by omega : k.1 + 1 < C₁.length), heq1]
      simp only [Fin.getElem_fin]; rw [hC₂k, hC₂kn, h0d]
      simpa only [Fin.getElem_fin, hmod1] using hC₁.2.2 ⟨k.1, by omega⟩
  have hle := hmin C₂ hC₂; rw [hC₂len] at hle; omega

private lemma min_isDepCycle_two_le {G : SimpleGraph V} {F : Set (V × V)}
    (hF : IsChainArcSet G F) {C : List (V × V)} (hC : IsDepCycle G F C) : 2 ≤ C.length := by
  have hpos : 0 < C.length := List.length_pos_of_ne_nil hC.1
  by_contra hlt; have h1 : C.length = 1 := by omega
  have h0 := hC.2.2 ⟨0, hpos⟩
  have hmod : (0 + 1) % C.length = 0 := by rw [h1, Nat.mod_self]
  simp only [Fin.getElem_fin, hmod, DepStep] at h0
  rcases h0 with heq | ⟨_, hne⟩
  · exact hF.isArcSet.ne_of_mem (hC.2.1 _ (List.getElem_mem hpos)) heq.symm
  · exact hne rfl

private lemma min_isDepCycle_next_of_snd_eq_fst {G : SimpleGraph V} {F : Set (V × V)}
    (hF : IsChainArcSet G F) {C : List (V × V)} (hC : IsDepCycle G F C)
    (hmin : ∀ C', IsDepCycle G F C' → C.length ≤ C'.length)
    {i j : Fin C.length} (hij : C[i].2 = C[j].1) : j.1 = (i.1 + 1) % C.length := by
  have h2 := min_isDepCycle_two_le hF hC; by_contra hne
  let C₁ := C.rotate i.1; have hC₁ : IsDepCycle G F C₁ := hC.rotate i.1
  have hC₁len : C₁.length = C.length := List.length_rotate C i.1
  let j' : ℕ := (j.1 + C.length - i.1) % C.length
  have hj'lt : j' < C₁.length := by rw [hC₁len]; exact Nat.mod_lt _ i.pos
  have hj'eq : C₁[j']'hj'lt = C[j] := by
    simp only [C₁, List.getElem_rotate, j', Nat.mod_add_mod]
    have hsum : (j.1 + C.length - i.1 + i.1) % C.length = j.1 := by
      rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    simp [hsum]
  have h0eq : C₁[0]'(by omega) = C[i] := by simp [C₁, List.getElem_rotate, Nat.mod_eq_of_lt i.2]
  have hj'ne0 : j' ≠ 0 := fun hj'0 ↦ by
    have hCi : C[j] = C[i] := by rw [← hj'eq]; simp [hj'0, h0eq]
    rw [← hCi] at hij; exact hF.isArcSet.ne_of_mem (hC.2.1 _ (List.getElem_mem j.2)) hij.symm
  have hj'ne1 : j' ≠ 1 := fun hj'1 ↦ hne (by
    have hmod : (j' + i.1) % C.length = (i.1 + 1) % C.length := by rw [hj'1, Nat.add_comm]
    have hmod2 : (j' + i.1) % C.length = j.1 := by
      dsimp [j']; rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
        Nat.mod_eq_of_lt j.2]
    exact hmod2.symm.trans hmod)
  have hj'2 : 2 ≤ j' := by omega
  let C₂ := C₁.drop j' ++ [C₁[0]'(by omega)]
  have hC₂len : C₂.length = C₁.length - j' + 1 := by simp [C₂, List.length_drop]
  have hC₂ne : C₂ ≠ [] := by simp [C₂]
  have hC₂mem : ∀ p ∈ C₂, p ∈ F := fun p hp ↦ by
    simp only [C₂, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hC₁.2.1 p (List.mem_of_mem_drop hp)
    · exact hC₁.2.1 _ (List.getElem_mem _)
  have hC₂cyc : IsDepCycle G F C₂ := by
    refine ⟨hC₂ne, hC₂mem, fun k ↦ ?_⟩
    have hdrop : (C₁.drop j').length = C₁.length - j' := List.length_drop
    have hk : k.1 < C₁.length - j' + 1 := lt_of_lt_of_eq k.2 hC₂len
    by_cases hklt : k.1 + 1 < C₁.length - j'
    · have hmod : (k.1 + 1) % C₂.length = k.1 + 1 :=
        Nat.mod_eq_of_lt (lt_of_lt_of_eq (by omega) hC₂len.symm)
      have hC₂k : C₂[k.1] = C₁[j' + k.1]'(by omega) := by
        rw [List.getElem_append_left (by rw [hdrop]; omega), List.getElem_drop]
      have hC₂kn : C₂[(k.1 + 1) % C₂.length]'(Nat.mod_lt _ k.pos) =
          C₁[j' + k.1 + 1]'(by omega) := by
        simp only [hmod]
        rw [List.getElem_append_left (by rw [hdrop]; omega), List.getElem_drop]; congr 1
      have hmod1 : ((j' + k.1) + 1) % C₁.length = j' + k.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [Fin.getElem_fin]; rw [hC₂k, hC₂kn]
      simpa only [Fin.getElem_fin, hmod1] using hC₁.2.2 ⟨j' + k.1, by omega⟩
    · by_cases hkeq : k.1 + 1 = C₁.length - j'
      · have hmod : (k.1 + 1) % C₂.length = k.1 + 1 :=
          Nat.mod_eq_of_lt (lt_of_lt_of_eq (by omega) hC₂len.symm)
        have hC₂k : C₂[k.1] = C₁[C₁.length - 1]'(by omega) := by
          rw [List.getElem_append_left (by rw [hdrop]; omega), List.getElem_drop]; congr 1; omega
        have hC₂kn : C₂[(k.1 + 1) % C₂.length]'(Nat.mod_lt _ k.pos) = C₁[0]'(by omega) := by
          simp only [hmod]; rw [List.getElem_append_right (by rw [hdrop]; omega)]
          simp [hdrop, hkeq]
        have hmod1 : ((C₁.length - 1) + 1) % C₁.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp only [Fin.getElem_fin]; rw [hC₂k, hC₂kn]
        simpa only [Fin.getElem_fin, hmod1] using hC₁.2.2 ⟨C₁.length - 1, by omega⟩
      · have hklast : k.1 = C₁.length - j' := by omega
        have hmod : (k.1 + 1) % C₂.length = 0 := by
          rw [hklast, show C₁.length - j' + 1 = C₂.length from hC₂len.symm, Nat.mod_self]
        have hC₂k : C₂[k.1] = C₁[0]'(by omega) := by
          rw [List.getElem_append_right (by rw [hdrop]; omega)]; simp [hdrop, hklast]
        have hC₂kn : C₂[(k.1 + 1) % C₂.length]'(Nat.mod_lt _ k.pos) = C₁[j']'hj'lt := by
          simp only [hmod]; rw [List.getElem_append_left (by rw [hdrop]; omega)]; simp
        simp only [Fin.getElem_fin]; rw [hC₂k, hC₂kn]; exact Or.inl (by rw [h0eq, hj'eq, hij])
  have hle := hmin C₂ hC₂cyc; rw [hC₂len, hC₁len] at hle; omega

private def linkWalk [DecidableEq V] {G : SimpleGraph V} (a b : V × V) (ha : G.Adj a.1 a.2)
    (hab : DepStep G a b) : G.Walk a.1 b.1 :=
  if h : a.2 = b.1 then (cons ha nil).copy rfl h
  else cons ha (cons ((hab.resolve_left h).1.symm) nil)

private lemma linkWalk_not_nil [DecidableEq V] {G : SimpleGraph V} (a b : V × V)
    (ha : G.Adj a.1 a.2) (hab : DepStep G a b) : ¬ (linkWalk a b ha hab).Nil := by
  dsimp [linkWalk]; split_ifs <;> simp

private lemma linkWalk_head_dart [DecidableEq V] {G : SimpleGraph V} (a b : V × V)
    (ha : G.Adj a.1 a.2) (hab : DepStep G a b) :
    ((linkWalk a b ha hab).darts[0]'(by
      rw [length_darts]
      exact not_nil_iff_lt_length.mp (linkWalk_not_nil a b ha hab))).toProd = a := by
  dsimp [linkWalk]; split_ifs <;> simp

private lemma linkWalk_isChainTwistPath [DecidableEq V] {G : SimpleGraph V} {F : Set (V × V)}
    (a b : V × V) (ha : G.Adj a.1 a.2) (hab : DepStep G a b) (haF : a ∈ F) :
    Walk.IsChainTwistPath F (linkWalk a b ha hab) := by
  rw [Walk.isChainTwistPath_iff]
  dsimp [linkWalk]; split_ifs with h
  · intro i hi
    simp only [darts_copy, darts_cons, darts_nil, List.length_singleton] at hi; omega
  · intro i hi hnot
    simp only [darts_cons, darts_nil, List.length_cons, List.length_nil] at hi
    have hi0 : i = 0 := by omega
    subst hi0; exact absurd haF hnot

private def depTagSeg [DecidableEq V] (a b : V × V) : List ((V × V) × Bool) :=
  if a.2 = b.1 then [(a, false)] else [(a, false), (a, true)]

private lemma linkWalk_map_fst [DecidableEq V] {G : SimpleGraph V} (a b : V × V)
    (ha : G.Adj a.1 a.2) (hab : DepStep G a b) :
    (linkWalk a b ha hab).darts.map (fun d : G.Dart ↦ d.fst) =
      (depTagSeg a b).map (fun x : (V × V) × Bool ↦ if x.2 then x.1.2 else x.1.1) := by
  dsimp [linkWalk, depTagSeg]; split_ifs <;> simp

private def depWalk [DecidableEq V] {G : SimpleGraph V} {F : Set (V × V)} (harc : IsArcSet G F) :
    ∀ (l : List (V × V)) (hne : l ≠ []), (∀ p ∈ l, p ∈ F) → l.IsChain (DepStep G) →
      ∀ (e : V × V), DepStep G (l.getLast hne) e → G.Walk (l.head hne).1 e.1
  | [a], _, hlF, _, e, hlast => linkWalk a e (harc.adj_of_mem (hlF a (by simp))) hlast
  | a :: b :: t, _, hlF, hch, e, hlast =>
      (linkWalk a b (harc.adj_of_mem (hlF a (by simp))) hch.rel).append
        (depWalk harc (b :: t) (List.cons_ne_nil b t) (fun p hp ↦ hlF p (by simp [hp]))
          hch.of_cons e (List.getLast_cons (List.cons_ne_nil b t) ▸ hlast))

private def depTagList [DecidableEq V] : List (V × V) → V × V → List ((V × V) × Bool)
  | [], _ => []
  | [a], e => depTagSeg a e
  | a :: b :: t, e => depTagSeg a b ++ depTagList (b :: t) e

private lemma depWalk_not_nil [DecidableEq V] {G : SimpleGraph V} {F : Set (V × V)}
    (harc : IsArcSet G F) :
    ∀ (l : List (V × V)) (hne : l ≠ []) (hlF : ∀ p ∈ l, p ∈ F) (hch : l.IsChain (DepStep G))
      (e : V × V) (hlast : DepStep G (l.getLast hne) e), ¬ (depWalk harc l hne hlF hch e hlast).Nil
  | [a], _, hlF, _, e, hlast => linkWalk_not_nil a e _ hlast
  | a :: b :: t, _, hlF, hch, e, hlast => by
      let p1 := linkWalk a b (harc.adj_of_mem (hlF a (by simp))) hch.rel
      let p2 : G.Walk b.1 e.1 := depWalk harc (b :: t) (List.cons_ne_nil b t)
        (fun p hp ↦ hlF p (by simp [hp])) hch.of_cons e
        (List.getLast_cons (List.cons_ne_nil b t) ▸ hlast)
      change ¬ (p1.append p2).Nil
      rw [nil_append_iff]; exact fun h ↦ absurd h.1 (linkWalk_not_nil a b _ hch.rel)

private lemma depWalk_head_dart [DecidableEq V] {G : SimpleGraph V} {F : Set (V × V)}
    (harc : IsArcSet G F) :
    ∀ (l : List (V × V)) (hne : l ≠ []) (hlF : ∀ p ∈ l, p ∈ F) (hch : l.IsChain (DepStep G))
      (e : V × V) (hlast : DepStep G (l.getLast hne) e),
      ((depWalk harc l hne hlF hch e hlast).darts[0]'(by
        rw [length_darts]
        exact not_nil_iff_lt_length.mp (depWalk_not_nil harc l hne hlF hch e hlast))).toProd =
        l.head hne
  | [a], _, hlF, _, e, hlast => linkWalk_head_dart a e _ hlast
  | a :: b :: t, _, hlF, hch, e, hlast => by
      let p1 := linkWalk a b (harc.adj_of_mem (hlF a (by simp))) hch.rel
      let p2 : G.Walk b.1 e.1 := depWalk harc (b :: t) (List.cons_ne_nil b t)
        (fun p hp ↦ hlF p (by simp [hp])) hch.of_cons e
        (List.getLast_cons (List.cons_ne_nil b t) ▸ hlast)
      have h1len : 0 < p1.darts.length := by
        rw [length_darts]; exact not_nil_iff_lt_length.mp (linkWalk_not_nil a b _ hch.rel)
      change ((p1.append p2).darts[0]'(by
        rw [darts_append, List.length_append]; omega)).toProd = a
      simp only [darts_append, List.getElem_append_left h1len]
      exact linkWalk_head_dart a b (harc.adj_of_mem (hlF a (by simp))) hch.rel

private lemma depWalk_isChainTwistPath [DecidableEq V] {G : SimpleGraph V} {F : Set (V × V)}
    (harc : IsArcSet G F) :
    ∀ (l : List (V × V)) (hne : l ≠ []) (hlF : ∀ p ∈ l, p ∈ F) (hch : l.IsChain (DepStep G))
      (e : V × V) (hlast : DepStep G (l.getLast hne) e),
      Walk.IsChainTwistPath F (depWalk harc l hne hlF hch e hlast)
  | [a], _, hlF, _, e, hlast => linkWalk_isChainTwistPath a e _ hlast (hlF a (by simp))
  | a :: b :: t, _, hlF, hch, e, hlast => by
      let p1 := linkWalk a b (harc.adj_of_mem (hlF a (by simp))) hch.rel
      let p2 : G.Walk b.1 e.1 := depWalk harc (b :: t) (List.cons_ne_nil b t)
        (fun p hp ↦ hlF p (by simp [hp])) hch.of_cons e
        (List.getLast_cons (List.cons_ne_nil b t) ▸ hlast)
      have ih := depWalk_isChainTwistPath harc (b :: t) (List.cons_ne_nil b t)
        (fun p hp ↦ hlF p (by simp [hp])) hch.of_cons e
        (List.getLast_cons (List.cons_ne_nil b t) ▸ hlast)
      have hp := linkWalk_isChainTwistPath a b (harc.adj_of_mem (hlF a (by simp))) hch.rel
        (hlF a (by simp))
      have hhead := depWalk_head_dart harc (b :: t) (List.cons_ne_nil b t)
        (fun p hp ↦ hlF p (by simp [hp])) hch.of_cons e
        (List.getLast_cons (List.cons_ne_nil b t) ▸ hlast)
      have hqpos : 0 < p2.darts.length := by
        rw [length_darts]
        exact not_nil_iff_lt_length.mp (depWalk_not_nil harc _ _ _ _ _ _)
      have hq0F : (p2.darts[0]'hqpos).toProd ∈ F := hhead ▸ hlF b (by simp)
      rw [Walk.isChainTwistPath_iff]
      intro i hi hnot
      change i + 1 < (p1.append p2).darts.length at hi
      change ((p1.append p2).darts[i]).toProd ∉ F at hnot
      change ((p1.append p2).darts[i + 1]).toProd ∈ F
      by_cases hi1 : i + 1 < p1.darts.length
      · have hlt : i < p1.darts.length := Nat.lt_of_succ_lt hi1
        simp only [darts_append, List.getElem_append_left hlt] at hnot
        simp only [darts_append, List.getElem_append_left hi1]
        exact ((Walk.isChainTwistPath_iff F p1).mp hp) i hi1 hnot
      · by_cases hieq : i + 1 = p1.darts.length
        · simp only [darts_append]; rw [List.getElem_append_right (by omega)]
          have h0 : i + 1 - p1.darts.length = 0 := by omega
          simp only [h0]; exact hq0F
        · have hge : p1.darts.length ≤ i := by omega
          simp only [darts_append] at hnot ⊢
          rw [List.getElem_append_right hge] at hnot; rw [List.getElem_append_right (by omega)]
          have hsub : i + 1 - p1.darts.length = (i - p1.darts.length) + 1 := by omega
          have hi' : (i - p1.darts.length) + 1 < p2.darts.length := by
            rw [darts_append, List.length_append] at hi; omega
          simp only [hsub]
          exact ((Walk.isChainTwistPath_iff F p2).mp ih) (i - p1.darts.length) hi' hnot

private lemma depWalk_map_fst [DecidableEq V] {G : SimpleGraph V} {F : Set (V × V)}
    (harc : IsArcSet G F) :
    ∀ (l : List (V × V)) (hne : l ≠ []) (hlF : ∀ p ∈ l, p ∈ F) (hch : l.IsChain (DepStep G))
      (e : V × V) (hlast : DepStep G (l.getLast hne) e),
      (depWalk harc l hne hlF hch e hlast).darts.map (fun d : G.Dart ↦ d.fst) =
        (depTagList l e).map (fun x : (V × V) × Bool ↦ if x.2 then x.1.2 else x.1.1)
  | [a], _, hlF, _, e, hlast => linkWalk_map_fst a e _ hlast
  | a :: b :: t, _, hlF, hch, e, hlast => by
      let p1 := linkWalk a b (harc.adj_of_mem (hlF a (by simp))) hch.rel
      let p2 : G.Walk b.1 e.1 := depWalk harc (b :: t) (List.cons_ne_nil b t)
        (fun p hp ↦ hlF p (by simp [hp])) hch.of_cons e
        (List.getLast_cons (List.cons_ne_nil b t) ▸ hlast)
      change (p1.append p2).darts.map (fun d : G.Dart ↦ d.fst) = _
      rw [darts_append, List.map_append, depTagList, List.map_append, linkWalk_map_fst]
      congr 1; dsimp only [p2]; exact depWalk_map_fst harc (b :: t) _ _ hch.of_cons e _

private lemma depTagList_nodup [DecidableEq V] :
    ∀ (l : List (V × V)) (e : V × V), l.Nodup → (depTagList l e).Nodup
  | [], _, _ => by simp [depTagList]
  | [a], e, _ => by dsimp [depTagList, depTagSeg]; split_ifs <;> simp
  | a :: b :: t, e, hnd => by
      have ih := depTagList_nodup (b :: t) e (List.nodup_cons.mp hnd).2
      have ha_not : a ∉ b :: t := (List.nodup_cons.mp hnd).1
      have hmem_fst : ∀ (l : List (V × V)) (e : V × V) (x : (V × V) × Bool),
          x ∈ depTagList l e → x.1 ∈ l := by
        intro l e x hx
        induction l generalizing x with
        | nil => simp [depTagList] at hx
        | cons u rest ih' =>
          cases rest with
          | nil =>
            dsimp [depTagList, depTagSeg] at hx
            split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
              rcases hx with rfl | rfl <;> simp
          | cons v rest₂ =>
            simp only [depTagList, List.mem_append] at hx
            rcases hx with hx | hx
            · dsimp [depTagSeg] at hx
              split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
                rcases hx with rfl | rfl <;> simp
            · exact List.mem_cons_of_mem u (ih' x hx)
      have hseg_nd : (depTagSeg a b).Nodup := by dsimp [depTagSeg]; split_ifs <;> simp
      refine List.nodup_append.mpr ⟨hseg_nd, ih, fun x hx y hy hxy ↦ ?_⟩
      subst hxy
      have ha_eq : x.1 = a := by
        dsimp [depTagSeg] at hx
        split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
          rcases hx with rfl | rfl <;> rfl
      exact ha_not (ha_eq ▸ hmem_fst (b :: t) e x hy)

private lemma depTagList_mem_spec [DecidableEq V] :
    ∀ (l : List (V × V)) (e : V × V) (x : (V × V) × Bool),
      x ∈ depTagList l e → ∃ i : Fin l.length,
        x.1 = l[i] ∧ (x.2 = true → l[i].2 ≠ (if h : i.1 + 1 < l.length then l[i.1 + 1] else e).1)
  | [], _, _, hx => by simp [depTagList] at hx
  | [a], e, x, hx => by
      dsimp [depTagList, depTagSeg] at hx
      split_ifs at hx with h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      · rcases hx with rfl; exact ⟨⟨0, by simp⟩, rfl, fun hf ↦ by simp at hf⟩
      · rcases hx with rfl | rfl
        · exact ⟨⟨0, by simp⟩, rfl, fun hf ↦ by simp at hf⟩
        · exact ⟨⟨0, by simp⟩, rfl, fun _ ↦ h⟩
  | a :: b :: t, e, x, hx => by
      simp only [depTagList, List.mem_append] at hx
      rcases hx with hx | hx
      · dsimp [depTagSeg] at hx
        split_ifs at hx with h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        · rcases hx with rfl; exact ⟨⟨0, by simp⟩, rfl, fun hf ↦ by simp at hf⟩
        · rcases hx with rfl | rfl
          · exact ⟨⟨0, by simp⟩, rfl, fun hf ↦ by simp at hf⟩
          · exact ⟨⟨0, by simp⟩, rfl, fun _ ↦ by simpa using h⟩
      · obtain ⟨i, hi1, hi2⟩ := depTagList_mem_spec (b :: t) e x hx
        refine ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, hi1, fun htrue ↦ ?_⟩
        simpa [Nat.succ_lt_succ_iff] using hi2 htrue

private lemma isChainArcSet_backward [Finite V] {G : SimpleGraph V} {F : Set (V × V)}
    (hF : IsChainArcSet G F) (hno : ¬ ∃ (v : V) (c : G.Walk v v), Walk.IsChainTwist F c) :
    IsForcingArcSet G F := by
  classical
  let B : Set V := arcSources F
  let S : Set ℕ :=
    {k : ℕ | ∃ L : List (V × V), G.IsForcingSeq B L ∧ (∀ p ∈ L, p ∈ F) ∧ L.length = k}
  have hS0 : 0 ∈ S := ⟨[], G.isForcingSeq_nil B, by simp, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Nat.card V, fun k ⟨L, hL, _, hk⟩ ↦ ?_⟩
    let _ := Fintype.ofFinite V
    rw [← hk, Nat.card_eq_fintype_card, ← List.length_map Prod.snd]
    exact hL.nodup_map_snd.length_le_card
  obtain ⟨L, hL, hLF, hLlen⟩ := Nat.sSup_mem ⟨0, hS0⟩ hS_bdd
  have hmax : ∀ L' : List (V × V), G.IsForcingSeq B L' → (∀ p ∈ L', p ∈ F) →
      L'.length ≤ L.length := fun L' hL' hL'F ↦ by
    rw [hLlen]; exact le_csSup hS_bdd ⟨L', hL', hL'F, rfl⟩
  by_cases hcov : ∀ p ∈ F, p ∈ L
  · refine (isForcingArcSet_iff G F).mpr ⟨B, L, hL, ?_, fun p ↦ ⟨hcov p, hLF p⟩⟩
    ext v; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases hvB : v ∈ B
    · exact Or.inl hvB
    · simp only [B, mem_arcSources, not_forall, not_not] at hvB
      obtain ⟨u, huv⟩ := hvB; exact Or.inr (List.mem_map.mpr ⟨(u, v), hcov (u, v) huv, rfl⟩)
  · exfalso; push Not at hcov
    let R : Set (V × V) := {p ∈ F | p ∉ L}
    have hpred : ∀ a ∈ R, ∃ b ∈ R, DepStep G b a := by
      intro a ⟨haF, haL⟩
      let P := forcingPrefix B L L.length
      have ha2_not : a.2 ∉ P := by
        rintro (ha2B | ha2L)
        · exact (mem_arcSources F a.2).mp ha2B a.1 (by simpa using haF)
        · obtain ⟨p, hpL, hpsnd⟩ := List.mem_map.mp ha2L
          have hp1 : p.1 = a.1 :=
            hF.eq_of_snd_eq (v := a.2) (hpsnd ▸ hLF p (List.take_subset _ _ hpL)) haF
          exact haL (Prod.ext hp1 hpsnd ▸ List.take_subset _ _ hpL)
      have ha_adj : G.Adj a.1 a.2 := hF.isArcSet.adj_of_mem haF
      have hnot_zf : ¬ G.ZeroForces P a.1 a.2 := by
        intro hzf
        have hL' : G.IsForcingSeq B (L ++ [a]) := fun i ↦ by
          by_cases hi : i.1 < L.length
          · have hpre : forcingPrefix B (L ++ [a]) i.1 = forcingPrefix B L i.1 := by
              simp [forcingPrefix_def, List.take_append_of_le_length hi.le]
            simpa [List.getElem_append_left hi, hpre] using hL ⟨i.1, hi⟩
          · have hlen : i.1 < L.length + 1 := by simpa using i.2
            have hieq : i.1 = L.length := by omega
            have hpre : forcingPrefix B (L ++ [a]) L.length = P := by simp [P, forcingPrefix_def]
            simpa [hieq, hpre] using hzf
        have hL'F : ∀ p ∈ L ++ [a], p ∈ F := fun p hp ↦ by
          rcases List.mem_append.mp hp with hp | hp
          · exact hLF p hp
          · rw [List.mem_singleton.mp hp]; exact haF
        have hle := hmax (L ++ [a]) hL' hL'F; simp at hle
      have hfail : a.1 ∉ P ∨ ∃ w, G.Adj a.1 w ∧ w ≠ a.2 ∧ w ∉ P := by
        by_contra hcon; push Not at hcon
        exact hnot_zf ⟨hcon.1, ha2_not, ha_adj, fun w haw hwP ↦
          by_contra fun hne ↦ hwP (hcon.2 w haw hne)⟩
      rcases hfail with ha1_not | ⟨w, hadjw, hnew, hw_not⟩
      · have ha1_notB : a.1 ∉ B := fun hB ↦ ha1_not (Or.inl hB)
        simp only [B, mem_arcSources, not_forall, not_not] at ha1_notB
        obtain ⟨u', hu'⟩ := ha1_notB
        exact ⟨(u', a.1), ⟨hu', fun hmem ↦
          ha1_not (Or.inr (List.mem_map.mpr ⟨(u', a.1), by simpa using hmem, rfl⟩))⟩, Or.inl rfl⟩
      · have hw_notB : w ∉ B := fun hB ↦ hw_not (Or.inl hB)
        simp only [B, mem_arcSources, not_forall, not_not] at hw_notB
        obtain ⟨u', hu'⟩ := hw_notB
        exact ⟨(u', w), ⟨hu', fun hmem ↦
          hw_not (Or.inr (List.mem_map.mpr
            ⟨(u', w), by simpa using hmem, rfl⟩))⟩, Or.inr ⟨hadjw, hnew⟩⟩
    obtain ⟨C₀, hC₀⟩ :=
      exists_isDepCycle_of_finite (show R.Nonempty from hcov) (fun _ h ↦ h.1) hpred
    let CS : Set ℕ := {n : ℕ | ∃ C : List (V × V), IsDepCycle G F C ∧ C.length = n}
    obtain ⟨C, hC, hClen⟩ := Nat.find_spec (⟨C₀.length, C₀, hC₀, rfl⟩ : CS.Nonempty)
    have hmin : ∀ C', IsDepCycle G F C' → C.length ≤ C'.length := fun C' hC' ↦ by
      rw [hClen]; exact Nat.find_le ⟨C', hC', rfl⟩
    have hnodup : C.Nodup := min_isDepCycle_nodup hC hmin
    have h2 : 2 ≤ C.length := min_isDepCycle_two_le hF hC
    have hf_inj : ∀ i j : Fin C.length, i ≠ j → C[i].1 ≠ C[j].1 := fun i j hij heq ↦ by
      have hiF : (C[i].1, C[i].2) ∈ F := hC.2.1 _ (List.getElem_mem i.2)
      have hjF : (C[i].1, C[j].2) ∈ F := by rw [heq]; exact hC.2.1 _ (List.getElem_mem j.2)
      exact hij ((List.nodup_iff_injective_getElem.mp hnodup)
        (Prod.ext heq (hF.eq_of_fst_eq hiF hjF)))
    have hs_inj : ∀ i j : Fin C.length, i ≠ j → C[i].2 ≠ C[j].2 := fun i j hij heq ↦ by
      have hiF : (C[i].1, C[i].2) ∈ F := hC.2.1 _ (List.getElem_mem i.2)
      have hjF : (C[j].1, C[i].2) ∈ F := by rw [heq]; exact hC.2.1 _ (List.getElem_mem j.2)
      exact hij ((List.nodup_iff_injective_getElem.mp hnodup)
        (Prod.ext (hF.eq_of_snd_eq hiF hjF) heq))
    have hch : C.IsChain (DepStep G) := by
      rw [List.isChain_iff_getElem]; intro i hi
      simpa only [Fin.getElem_fin, Nat.mod_eq_of_lt hi] using hC.2.2 ⟨i, Nat.lt_of_succ_lt hi⟩
    have hlast : DepStep G (C.getLast hC.1) (C.head hC.1) := by
      have hpos : 0 < C.length := List.length_pos_of_ne_nil hC.1
      have hmod : ((C.length - 1) + 1) % C.length = 0 := by
        rw [Nat.sub_add_cancel hpos, Nat.mod_self]
      have h := hC.2.2 ⟨C.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
      simp only [Fin.getElem_fin, hmod] at h
      simpa [List.getLast_eq_getElem, List.head_eq_getElem_zero] using h
    let w := depWalk hF.isArcSet C hC.1 hC.2.1 hch (C.head hC.1) hlast
    have hwnil : ¬ w.Nil := depWalk_not_nil hF.isArcSet C hC.1 hC.2.1 hch (C.head hC.1) hlast
    have hwhead : (w.darts[0]'(by
        rw [length_darts]; exact not_nil_iff_lt_length.mp hwnil)).toProd ∈ F := by
      rw [depWalk_head_dart]; exact hC.2.1 _ (List.head_mem hC.1)
    have hwct : Walk.IsChainTwistWalk F w :=
      (Walk.isChainTwistWalk_iff_isChainTwistPath_and_wrap w).mpr
        ⟨by rw [length_darts]; exact not_nil_iff_lt_length.mp hwnil,
          depWalk_isChainTwistPath hF.isArcSet C hC.1 hC.2.1 hch (C.head hC.1) hlast,
          fun _ _ ↦ hwhead⟩
    have htags_nodup : (depTagList C (C.head hC.1)).Nodup :=
      depTagList_nodup C (C.head hC.1) hnodup
    have hmap_fst : w.support.dropLast = (depTagList C (C.head hC.1)).map
        (fun x : (V × V) × Bool ↦ if x.2 then x.1.2 else x.1.1) := by
      rw [← map_fst_darts]
      exact depWalk_map_fst hF.isArcSet C hC.1 hC.2.1 hch (C.head hC.1) hlast
    have hinjOn : Set.InjOn (fun x : (V × V) × Bool ↦ if x.2 then x.1.2 else x.1.1)
        {x | x ∈ depTagList C (C.head hC.1)} := by
      intro x hx y hy hxy
      rcases x with ⟨ax, bx⟩; rcases y with ⟨ay, by'⟩
      obtain ⟨i, hxi, hxi_ne⟩ := depTagList_mem_spec C (C.head hC.1) (ax, bx) hx
      obtain ⟨j, hyj, hyj_ne⟩ := depTagList_mem_spec C (C.head hC.1) (ay, by') hy
      have hnext_eq : ∀ k : Fin C.length,
          (if h : k.1 + 1 < C.length then C[k.1 + 1] else C.head hC.1) =
            C[(k.1 + 1) % C.length]'(Nat.mod_lt _ k.pos) := fun k ↦ by
        split_ifs with h
        · simp [Nat.mod_eq_of_lt h]
        · have hk : k.1 + 1 = C.length := by omega
          simp [hk, List.head_eq_getElem_zero]
      cases bx <;> cases by' <;> dsimp at hxi hxi_ne hyj hyj_ne hxy <;> rw [hxi, hyj] at hxy
      · have hij : i = j := by_contra fun hne ↦ hf_inj i j hne hxy
        exact Prod.ext (hxi.trans (congrArg (C[·]) hij |>.trans hyj.symm)) rfl
      · exfalso
        have hne_next : C[j].2 ≠ (C[(j.1 + 1) % C.length]'(Nat.mod_lt _ j.pos)).1 := by
          simpa [hnext_eq j] using hyj_ne rfl
        have hij : i = ⟨(j.1 + 1) % C.length, Nat.mod_lt _ j.pos⟩ :=
          Fin.ext (min_isDepCycle_next_of_snd_eq_fst hF hC hmin hxy.symm)
        rw [hij] at hxy; exact hne_next hxy.symm
      · exfalso
        have hne_next : C[i].2 ≠ (C[(i.1 + 1) % C.length]'(Nat.mod_lt _ i.pos)).1 := by
          simpa [hnext_eq i] using hxi_ne rfl
        have hij : j = ⟨(i.1 + 1) % C.length, Nat.mod_lt _ i.pos⟩ :=
          Fin.ext (min_isDepCycle_next_of_snd_eq_fst hF hC hmin hxy)
        rw [hij] at hxy; exact hne_next hxy
      · have hij : i = j := by_contra fun hne ↦ hs_inj i j hne hxy
        exact Prod.ext (hxi.trans (congrArg (C[·]) hij |>.trans hyj.symm)) rfl
    have hdrop_nodup : w.dropLast.support.Nodup := by
      rw [support_dropLast hwnil, hmap_fst]; exact htags_nodup.map_on hinjOn
    have hwlen_eq : w.length = (depTagList C (C.head hC.1)).length := by
      have h1 : w.length = w.dropLast.support.length := by
        rw [length_support, length_dropLast]
        have hp := not_nil_iff_lt_length.mp hwnil; omega
      rw [h1, support_dropLast hwnil, hmap_fst, List.length_map]
    have hlen_le : C.length ≤ w.length := by
      have hlen_tag : ∀ (l : List (V × V)) (e : V × V), l.length ≤ (depTagList l e).length := by
        intro l e
        induction l with
        | nil => simp [depTagList]
        | cons u rest ih' =>
          cases rest with
          | nil => dsimp [depTagList, depTagSeg]; split_ifs <;> simp
          | cons v rest₂ =>
            simp only [depTagList, List.length_append, List.length_cons]
            have hs : 1 ≤ (depTagSeg u v).length := by dsimp [depTagSeg]; split_ifs <;> simp
            have hrec : rest₂.length + 1 ≤ (depTagList (v :: rest₂) e).length := by simpa using ih'
            omega
      rw [hwlen_eq]; exact hlen_tag C (C.head hC.1)
    have h3 : 3 ≤ w.length := by
      by_contra hlt3
      have hw2 : w.length = 2 := by omega
      have hC2 : C.length = 2 := by omega
      have htags_len : (depTagList C (C.head hC.1)).length = 2 := hwlen_eq ▸ hw2
      rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hC2
      simp only [depTagList, depTagSeg, List.length_append] at htags_len
      split_ifs at htags_len with h1 h2 <;> simp at htags_len
      have hhead_eq : List.head [a, b] hC.1 = a := rfl; rw [hhead_eq] at h2
      have hrev : (a.2, a.1) ∈ F := (Prod.ext h1.symm h2 : b = (a.2, a.1)) ▸ hC.2.1 b (by simp)
      exact hF.isArcSet.symm_notMem (hC.2.1 a (by simp)) hrev
    have hcyc : w.IsCycle :=
      isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨IsPath.mk' hdrop_nodup, h3⟩
    exact hno ⟨(C.head hC.1).1, w, (Walk.isChainTwist_iff F w).mpr ⟨hcyc, hwct⟩⟩

/-- **Cameron–Janssen–Matthew–Zhang characterization** (`\label{thm:fas_forcing_arc_iff}`): a
chain arc set in a finite graph is a forcing arc set if and only if it admits no chain twist. -/
theorem IsChainArcSet.isForcingArcSet_iff_not_exists_isChainTwist [Finite V] {G : SimpleGraph V}
    {F : Set (V × V)} (hF : IsChainArcSet G F) :
    IsForcingArcSet G F ↔ ¬ ∃ (v : V) (c : G.Walk v v), Walk.IsChainTwist F c :=
  ⟨fun h ↦ h.not_exists_isChainTwist, fun h ↦ isChainArcSet_backward hF h⟩

/-- On a finite graph, `F` is a forcing arc set if and only if `F` is a chain arc set and admits
no chain twist. -/
theorem isForcingArcSet_iff_isChainArcSet_and_not_exists_isChainTwist [Finite V]
    {G : SimpleGraph V} {F : Set (V × V)} :
    IsForcingArcSet G F ↔ IsChainArcSet G F ∧ ¬ ∃ (v : V) (c : G.Walk v v), Walk.IsChainTwist F c :=
  ⟨fun h ↦ ⟨h.isChainArcSet, h.not_exists_isChainTwist⟩,
    fun ⟨h1, h2⟩ ↦ (h1.isForcingArcSet_iff_not_exists_isChainTwist).mpr h2⟩

end Characterization

/-! ### 3. General Fiber-Contraction Projection Lemma -/

namespace Walk

open _root_.SimpleGraph.Walk

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma list_getElem_eq_of_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private lemma pairwise_lt_consecutive_mem {N : ℕ} (l : List (Fin N))
    (hsort : l.Pairwise (· < ·)) (hne : l ≠ [])
    (h0 : (l[0]'(List.length_pos_of_ne_nil hne)).1 = 0)
    (P : Fin N → Prop) (hvert : ∀ k : Fin N, k ∉ l → ¬ P k)
    (hchain : ∀ k : Fin N, ¬ P k → P ⟨(k.1 + 1) % N, Nat.mod_lt _ k.pos⟩) :
    ∀ r : Fin l.length,
      let a := l[r]
      let b := l[(r.1 + 1) % l.length]'(Nat.mod_lt _ r.pos)
      (a.1 + 1) % N = b.1 ∨
        ((a.1 + 2) % N = b.1 ∧ ¬ P ⟨(a.1 + 1) % N, Nat.mod_lt _ a.pos⟩) := by
  have hmem_lt : ∀ {t : ℕ} {s : Fin l.length},
      l[s].1 < t → ∀ r : Fin l.length, r ≤ s → l[r].1 < t := fun {t s} hlt r hrs ↦ by
    rcases eq_or_lt_of_le hrs with rfl | hlt_r
    · exact hlt
    · exact lt_trans (List.pairwise_iff_getElem.mp hsort r.1 s.1 r.2 s.2 hlt_r) hlt
  have hmem_gt : ∀ {t : ℕ} {s : Fin l.length},
      t < l[s].1 → ∀ r : Fin l.length, s ≤ r → t < l[r].1 := fun {t s} hlt r hsr ↦ by
    rcases eq_or_lt_of_le hsr with rfl | hlt_s
    · exact hlt
    · exact lt_trans hlt (List.pairwise_iff_getElem.mp hsort s.1 r.1 s.2 r.2 hlt_s)
  intro r; dsimp only; have hNpos : 0 < N := l[r].pos
  rcases (by omega : r.1 + 1 < l.length ∨ r.1 + 1 = l.length) with hlt | heq
  · have hmod : (r.1 + 1) % l.length = r.1 + 1 := Nat.mod_eq_of_lt hlt
    have hab : l[r].1 < (l[r.1 + 1]'hlt).1 :=
      List.pairwise_iff_getElem.mp hsort r.1 (r.1 + 1) r.2 hlt (Nat.lt_succ_self r.1)
    have hnotmem : ∀ t : ℕ, l[r].1 < t → t < (l[r.1 + 1]'hlt).1 → (ht : t < N) → ⟨t, ht⟩ ∉ l := by
      intro t ht1 ht2 ht hmem
      obtain ⟨s, hs, hseq⟩ := List.mem_iff_getElem.mp hmem
      have hval : (l[s]'hs).1 = t := congrArg Fin.val hseq
      rcases (by omega : s ≤ r.1 ∨ r.1 + 1 ≤ s) with hle | hge
      · have hlt_s := hmem_lt ht1 ⟨s, hs⟩ (Fin.mk_le_mk.mpr hle)
        change (l[s]'hs).1 < t at hlt_s; omega
      · have hlt_s := hmem_gt (s := ⟨r.1 + 1, hlt⟩) ht2 ⟨s, hs⟩ (Fin.mk_le_mk.mpr hge)
        change t < (l[s]'hs).1 at hlt_s; omega
    simp only [hmod]
    by_cases h1 : l[r].1 + 1 = (l[r.1 + 1]'hlt).1
    · exact Or.inl (by rw [← h1]; exact Nat.mod_eq_of_lt (by omega))
    · right
      have h1lt : l[r].1 + 1 < (l[r.1 + 1]'hlt).1 := by omega
      have h1notP : ¬ P ⟨l[r].1 + 1, by omega⟩ := hvert _ (hnotmem _ (by omega) h1lt (by omega))
      have h2eq : l[r].1 + 2 = (l[r.1 + 1]'hlt).1 := by
        by_contra hne2
        have h2lt : l[r].1 + 2 < (l[r.1 + 1]'hlt).1 := by omega
        have h2P := hchain ⟨l[r].1 + 1, by omega⟩ h1notP
        have hfin' : (⟨((l[r].1 + 1) + 1) % N, Nat.mod_lt _ hNpos⟩ : Fin N) =
            ⟨l[r].1 + 2, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        exact hvert _ (hnotmem _ (by omega) h2lt (by omega)) (hfin' ▸ h2P)
      refine ⟨(Nat.mod_eq_of_lt (by omega : l[r].1 + 2 < N)).trans h2eq, ?_⟩
      exact (Fin.ext (Nat.mod_eq_of_lt (by omega)) :
        (⟨(l[r].1 + 1) % N, Nat.mod_lt _ hNpos⟩ : Fin N) = ⟨l[r].1 + 1, by omega⟩) ▸ h1notP
  · have hmod : (r.1 + 1) % l.length = 0 := by rw [heq, Nat.mod_self]
    have hnotmem : ∀ t : ℕ, l[r].1 < t → (ht : t < N) → ⟨t, ht⟩ ∉ l := by
      intro t ht1 ht hmem; obtain ⟨s, hs, hseq⟩ := List.mem_iff_getElem.mp hmem
      have hlt_s := hmem_lt ht1 ⟨s, hs⟩ (Fin.mk_le_mk.mpr (by omega))
      change (l[s]'hs).1 < t at hlt_s; have hval : (l[s]'hs).1 = t := congrArg Fin.val hseq; omega
    simp only [hmod, h0]
    by_cases hlast : l[r].1 + 1 = N
    · exact Or.inl (by rw [hlast, Nat.mod_self])
    · right
      have h1lt : l[r].1 + 1 < N := by omega
      have h1notP : ¬ P ⟨l[r].1 + 1, h1lt⟩ := hvert _ (hnotmem _ (by omega) h1lt)
      have h2eq : l[r].1 + 2 = N := by
        by_contra hne2; have h2lt : l[r].1 + 2 < N := by omega
        have h2P := hchain ⟨l[r].1 + 1, h1lt⟩ h1notP
        have hfin' : (⟨((l[r].1 + 1) + 1) % N, Nat.mod_lt _ hNpos⟩ : Fin N) =
            ⟨l[r].1 + 2, h2lt⟩ := Fin.ext (Nat.mod_eq_of_lt h2lt)
        exact hvert _ (hnotmem _ (by omega) h2lt) (hfin' ▸ h2P)
      refine ⟨by rw [h2eq, Nat.mod_self], ?_⟩
      exact (Fin.ext (Nat.mod_eq_of_lt h1lt) :
        (⟨(l[r].1 + 1) % N, Nat.mod_lt _ hNpos⟩ : Fin N) = ⟨l[r].1 + 1, h1lt⟩) ▸ h1notP

private def projDarts {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (π : V → W) {d₀ : V} (c₁ : G.Walk d₀ d₀) (l : List (Fin c₁.darts.length))
    (hadj : ∀ i ∈ l, H.Adj (π c₁.darts[i].fst) (π c₁.darts[i].snd)) : List H.Dart :=
  l.pmap (fun i hi ↦ ⟨(π c₁.darts[i].fst, π c₁.darts[i].snd), hadj i hi⟩) (fun _ h ↦ h)

private lemma exists_isChainTwist_proj_aux {F : Set (W × W)} (hF : IsArcSet H F)
    {FG : Set (V × V)} {v₀ : V} (c₁ : G.Walk v₀ v₀) (hc₁ : IsChainTwist FG c₁) (π : V → W)
    (hstep₁ : ∀ d ∈ c₁.darts,
      (π d.fst = π d.snd ∧ d.toProd ∉ FG) ∨
      (H.Adj (π d.fst) (π d.snd) ∧ (d.toProd ∈ FG ↔ (π d.fst, π d.snd) ∈ F)))
    (huniq₁ : ∀ d₁ ∈ c₁.darts, ∀ d₂ ∈ c₁.darts,
      d₁.snd = d₂.fst → π d₁.fst ≠ π d₁.snd → π d₁.fst = π d₂.snd → d₁.fst = d₂.snd)
    (P : Fin c₁.darts.length → Prop) (horizIdx : List (Fin c₁.darts.length))
    (hne : horizIdx ≠ []) (hmem_P : ∀ i ∈ horizIdx, P i)
    (hP_def : ∀ i : Fin c₁.darts.length, P i ↔ π c₁.darts[i].fst ≠ π c₁.darts[i].snd)
    (hstep_idx : ∀ r : Fin horizIdx.length,
      let a := horizIdx[r]
      let b := horizIdx[(r.1 + 1) % horizIdx.length]'(Nat.mod_lt _ r.pos)
      (a.1 + 1) % c₁.darts.length = b.1 ∨
        ((a.1 + 2) % c₁.darts.length = b.1 ∧
          ¬ P ⟨(a.1 + 1) % c₁.darts.length, Nat.mod_lt _ a.pos⟩)) :
    ∃ (w₀ : W) (c' : H.Walk w₀ w₀), IsChainTwist F c' := by
  have hadj_P : ∀ i ∈ horizIdx, H.Adj (π c₁.darts[i].fst) (π c₁.darts[i].snd) := fun i hi ↦
    (hstep₁ _ (List.getElem_mem _)).resolve_left
      (fun ⟨heq, _⟩ ↦ (hP_def i).mp (hmem_P i hi) heq) |>.1
  let D' : List H.Dart := projDarts π c₁ horizIdx hadj_P
  have hD'len : D'.length = horizIdx.length := List.length_pmap
  have hD'ne : D' ≠ [] := fun he ↦
    hne (List.length_eq_zero_iff.mp (hD'len ▸ List.length_eq_zero_iff.mpr he))
  have hD'toProd : ∀ r : ℕ, (hr : r < horizIdx.length) →
      (D'[r]'(hD'len.symm ▸ hr)).toProd =
        (π c₁.darts[horizIdx[r]'hr].fst, π c₁.darts[horizIdx[r]'hr].snd) := fun r hr ↦ by
    simp only [D', projDarts, List.getElem_pmap]
  have hD'fst : ∀ r : ℕ, (hr : r < horizIdx.length) →
      (D'[r]'(hD'len.symm ▸ hr)).fst = π c₁.darts[horizIdx[r]'hr].fst :=
    fun r hr ↦ congrArg Prod.fst (hD'toProd r hr)
  have hD'snd : ∀ r : ℕ, (hr : r < horizIdx.length) →
      (D'[r]'(hD'len.symm ▸ hr)).snd = π c₁.darts[horizIdx[r]'hr].snd :=
    fun r hr ↦ congrArg Prod.snd (hD'toProd r hr)
  have hc₁_next : ∀ {a b : Fin c₁.darts.length}, (a.1 + 1) % c₁.darts.length = b.1 →
      c₁.darts[a].snd = c₁.darts[b].fst := fun {a b} hmod ↦
    (darts_snd_eq_darts_fst_next c₁ a).trans
      (congrArg (fun d : G.Dart ↦ d.fst) (list_getElem_eq_of_eq (Nat.mod_lt _ a.pos) b.2 hmod))
  have hD'link : ∀ r : Fin horizIdx.length,
      (D'[r.1]'(hD'len.symm ▸ r.2)).snd =
        (D'[(r.1 + 1) % horizIdx.length]'(hD'len.symm ▸ Nat.mod_lt _ r.pos)).fst := by
    intro r
    rw [hD'snd r.1 r.2, hD'fst ((r.1 + 1) % horizIdx.length) (Nat.mod_lt _ r.pos)]
    rcases hstep_idx r with h1 | ⟨h2, hnotP⟩
    · exact congrArg π (hc₁_next h1)
    · let m : Fin c₁.darts.length := ⟨(horizIdx[r].1 + 1) % c₁.darts.length,
        Nat.mod_lt _ horizIdx[r].pos⟩
      have hm1 : c₁.darts[horizIdx[r]].snd = c₁.darts[m].fst := hc₁_next rfl
      have hm2 : c₁.darts[m].snd =
          c₁.darts[horizIdx[(r.1 + 1) % horizIdx.length]'(Nat.mod_lt _ r.pos)].fst :=
        hc₁_next (by dsimp only [m]; rw [Nat.mod_add_mod]; exact h2)
      have hm_eq : π c₁.darts[m].fst = π c₁.darts[m].snd :=
        not_not.mp fun hne_m ↦ hnotP ((hP_def m).mpr hne_m)
      exact (congrArg π hm1).trans (hm_eq.trans (congrArg π hm2))
  have hD'chain : D'.IsChain H.DartAdj := by
    rw [List.isChain_iff_getElem]; intro i hi
    have hi' : i + 1 < horizIdx.length := hD'len ▸ hi
    change (D'[i]'(by omega)).snd = (D'[i + 1]'hi).fst
    simpa only [Nat.mod_eq_of_lt hi'] using hD'link ⟨i, Nat.lt_of_succ_lt hi'⟩
  have hD'wrap : (D'.getLast hD'ne).snd = (D'.head hD'ne).fst := by
    have hpos : 0 < horizIdx.length := List.length_pos_of_ne_nil hne
    have hmod : ((horizIdx.length - 1) + 1) % horizIdx.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    have h := hD'link ⟨horizIdx.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
    simp only [hmod] at h; simpa [hD'len] using h
  have hD'nb : ∀ r : Fin horizIdx.length,
      D'[(r.1 + 1) % horizIdx.length]'(hD'len.symm ▸ Nat.mod_lt _ r.pos) ≠
        (D'[r.1]'(hD'len.symm ▸ r.2)).symm := by
    intro r heq
    let a := horizIdx[r]; let b := horizIdx[(r.1 + 1) % horizIdx.length]'(Nat.mod_lt _ r.pos)
    have hfst : π c₁.darts[b].fst = π c₁.darts[a].snd := by
      have h := congrArg (fun d : H.Dart ↦ d.fst) heq
      rwa [hD'fst ((r.1 + 1) % horizIdx.length) (Nat.mod_lt _ r.pos), Dart.fst_symm,
        hD'snd r.1 r.2] at h
    have hsnd : π c₁.darts[b].snd = π c₁.darts[a].fst := by
      have h := congrArg (fun d : H.Dart ↦ d.snd) heq
      rw [hD'snd ((r.1 + 1) % horizIdx.length) (Nat.mod_lt _ r.pos)] at h
      exact h.trans (hD'fst r.1 r.2)
    rcases hstep_idx r with h1 | ⟨h2, hnotP⟩
    · have hsnd_eq : c₁.darts[a].snd = c₁.darts[b].fst := hc₁_next h1
      have ha_ne : π c₁.darts[a].fst ≠ π c₁.darts[a].snd :=
        (hP_def a).mp (hmem_P a (List.getElem_mem _))
      have heq_fst : c₁.darts[a].fst = c₁.darts[b].snd :=
        huniq₁ _ (List.getElem_mem _) _ (List.getElem_mem _) hsnd_eq ha_ne hsnd.symm
      have hback : c₁.darts[b] = c₁.darts[a].symm := by
        apply Dart.ext; exact Prod.ext hsnd_eq.symm heq_fst.symm
      have hnb := ((isNonBacktracking_iff c₁).mp hc₁.isNonBacktracking).2 a
      rw [list_getElem_eq_of_eq (Nat.mod_lt _ a.pos) b.2 h1] at hnb
      exact hnb hback
    · let m : Fin c₁.darts.length := ⟨(a.1 + 1) % c₁.darts.length, Nat.mod_lt _ a.pos⟩
      have hm_notFG : c₁.darts[m].toProd ∉ FG := by
        rcases hstep₁ _ (List.getElem_mem _) with ⟨_, hnot⟩ | ⟨hadj, _⟩
        · exact hnot
        · exact absurd (H.ne_of_adj hadj) fun hne_m ↦ hnotP ((hP_def m).mpr hne_m)
      have ha_FG : c₁.darts[a].toProd ∈ FG := by
        by_contra hnot
        exact hm_notFG (by simpa [m] using
          ((isChainTwistWalk_iff FG c₁).mp hc₁.isChainTwistWalk).2 a hnot)
      have hb_FG : c₁.darts[b].toProd ∈ FG := by
        have hmod : (m.1 + 1) % c₁.darts.length = b.1 := by
          dsimp only [m]; rw [Nat.mod_add_mod]; exact h2
        have hb_mem := ((isChainTwistWalk_iff FG c₁).mp hc₁.isChainTwistWalk).2 m hm_notFG
        rwa [list_getElem_eq_of_eq (Nat.mod_lt _ m.pos) b.2 hmod] at hb_mem
      have ha_F : (π c₁.darts[a].fst, π c₁.darts[a].snd) ∈ F :=
        ((hstep₁ _ (List.getElem_mem _)).resolve_left
          (fun ⟨heq', _⟩ ↦ (hP_def a).mp (hmem_P a (List.getElem_mem _)) heq')).2.mp ha_FG
      have hb_F : (π c₁.darts[b].fst, π c₁.darts[b].snd) ∈ F :=
        ((hstep₁ _ (List.getElem_mem _)).resolve_left
          (fun ⟨heq', _⟩ ↦ (hP_def b).mp (hmem_P b (List.getElem_mem _)) heq')).2.mp hb_FG
      rw [hfst, hsnd] at hb_F; exact hF.symm_notMem ha_F hb_F
  have hD'3 : 3 ≤ D'.length := by
    by_contra hlt3; have hpos : 0 < horizIdx.length := List.length_pos_of_ne_nil hne
    rcases (by rw [← hD'len]; omega : horizIdx.length = 1 ∨ horizIdx.length = 2) with h1 | h2
    · have hlink0 := hD'link ⟨0, hpos⟩
      have hmod : (0 + 1) % horizIdx.length = 0 := by rw [h1, Nat.mod_self]
      simp only [hmod] at hlink0; exact H.ne_of_adj (D'[0]'(hD'len.symm ▸ hpos)).adj hlink0.symm
    · have hnb0 := hD'nb ⟨0, hpos⟩
      have hlink0 := hD'link ⟨0, hpos⟩; have hlink1 := hD'link ⟨1, by omega⟩
      have hmod0 : (0 + 1) % horizIdx.length = 1 := by rw [h2]
      have hmod1 : (1 + 1) % horizIdx.length = 0 := by rw [h2]
      simp only [hmod0] at hnb0 hlink0; simp only [hmod1] at hlink1
      exact hnb0 (by apply Dart.ext; exact Prod.ext hlink0.symm hlink1)
  let w'0 := ofDarts D' hD'ne hD'chain
  let w' : H.Walk (D'.head hD'ne).fst (D'.head hD'ne).fst := w'0.copy rfl hD'wrap
  have hw'darts : w'.darts = D' := by simp [w', w'0]
  have hw'len : w'.darts.length = horizIdx.length := (congrArg List.length hw'darts).trans hD'len
  have hw'nb : IsNonBacktracking w' := by
    refine (isNonBacktracking_iff w').mpr ⟨by rw [hw'darts]; exact hD'3, fun r heq ↦ ?_⟩
    have hpos_h : 0 < horizIdx.length := List.length_pos_of_ne_nil hne
    have hmod_eq : (r.1 + 1) % D'.length = (r.1 + 1) % horizIdx.length := by rw [hD'len]
    simp only [hw'darts, Fin.getElem_fin] at heq
    rw [list_getElem_eq_of_eq (Nat.mod_lt _ (hD'len.symm ▸ hpos_h))
      (hD'len.symm ▸ Nat.mod_lt _ hpos_h) hmod_eq] at heq
    exact hD'nb ⟨r.1, lt_of_lt_of_eq r.2 hw'len⟩ heq
  have hw'ct : IsChainTwistWalk F w' := by
    refine (isChainTwistWalk_iff F w').mpr
      ⟨by rw [hw'darts]; exact List.length_pos_of_ne_nil hD'ne, fun r hnot ↦ ?_⟩
    have hr' : r.1 < horizIdx.length := lt_of_lt_of_eq r.2 hw'len
    have hpos_h : 0 < horizIdx.length := List.length_pos_of_ne_nil hne
    let r' : Fin horizIdx.length := ⟨r.1, hr'⟩
    let a := horizIdx[r']; let b := horizIdx[(r'.1 + 1) % horizIdx.length]'(Nat.mod_lt _ hpos_h)
    have hnot' : (D'[r.1]'(hD'len.symm ▸ hr')).toProd ∉ F := by simpa [hw'darts] using hnot
    rw [hD'toProd r.1 hr'] at hnot'
    have ha_notFG : c₁.darts[a].toProd ∉ FG := fun ha_FG ↦
      hnot' (((hstep₁ _ (List.getElem_mem _)).resolve_left
        (fun ⟨heq', _⟩ ↦ (hP_def a).mp (hmem_P a (List.getElem_mem _)) heq')).2.mp ha_FG)
    have hnext_1 : (a.1 + 1) % c₁.darts.length = b.1 := by
      rcases hstep_idx r' with h1 | ⟨_, hnotP⟩
      · exact h1
      · exfalso
        let m : Fin c₁.darts.length := ⟨(a.1 + 1) % c₁.darts.length, Nat.mod_lt _ a.pos⟩
        rcases hstep₁ _ (List.getElem_mem _) with ⟨_, hnot_m⟩ | ⟨hadj_m, _⟩
        · exact hnot_m (((isChainTwistWalk_iff FG c₁).mp hc₁.isChainTwistWalk).2 a ha_notFG)
        · exact hnotP ((hP_def m).mpr (H.ne_of_adj hadj_m))
    have hb_FG : c₁.darts[b].toProd ∈ FG := by
      have hct := ((isChainTwistWalk_iff FG c₁).mp hc₁.isChainTwistWalk).2 a ha_notFG
      rwa [list_getElem_eq_of_eq (Nat.mod_lt _ a.pos) b.2 hnext_1] at hct
    have hb_F : (π c₁.darts[b].fst, π c₁.darts[b].snd) ∈ F :=
      ((hstep₁ _ (List.getElem_mem _)).resolve_left
        (fun ⟨heq', _⟩ ↦ (hP_def b).mp (hmem_P b (List.getElem_mem _)) heq')).2.mp hb_FG
    have hmod_eq : (r.1 + 1) % D'.length = (r'.1 + 1) % horizIdx.length := by rw [hD'len]
    simp only [hw'darts]
    rw [list_getElem_eq_of_eq (Nat.mod_lt _ (by rw [hD'len]; exact hpos_h))
      (hD'len.symm ▸ Nat.mod_lt _ hpos_h) hmod_eq,
      hD'toProd ((r'.1 + 1) % horizIdx.length) (Nat.mod_lt _ hpos_h)]
    exact hb_F
  exact hw'nb.exists_isChainTwist_of_isChainTwistWalk hF hw'ct

/-- **General fiber-contraction projection lemma** (`\label{prop:fas_fiber_proj}`): if a chain twist
`c` in `G` maps under `π : V → W` so that every dart is either contracted within a fiber and
outside `FG`, or maps to an edge of `H` preserving `FG` vs `F`, and adjacent horizontal darts with
identical image endpoints coincide in `G`, then `H` admits a chain twist with respect to `F`. -/
theorem IsChainTwist.exists_isChainTwist_proj {F : Set (W × W)} (hF : IsArcSet H F)
    {FG : Set (V × V)} {u : V} {c : G.Walk u u} (hc : IsChainTwist FG c) (π : V → W)
    (hstep : ∀ d ∈ c.darts,
      (π d.fst = π d.snd ∧ d.toProd ∉ FG) ∨
      (H.Adj (π d.fst) (π d.snd) ∧ (d.toProd ∈ FG ↔ (π d.fst, π d.snd) ∈ F)))
    (huniq : ∀ d₁ ∈ c.darts, ∀ d₂ ∈ c.darts,
      d₁.snd = d₂.fst → π d₁.fst ≠ π d₁.snd → π d₁.fst = π d₂.snd → d₁.fst = d₂.snd) :
    ∃ (w₀ : W) (c' : H.Walk w₀ w₀), IsChainTwist F c' := by
  classical
  have hex_horiz : ∃ d₀ ∈ c.darts, π d₀.fst ≠ π d₀.snd := by
    by_contra hcon; push Not at hcon
    have hall : ∀ d ∈ c.darts, d.toProd ∉ FG := fun d hd ↦ by
      rcases hstep d hd with ⟨_, hnot⟩ | ⟨hadj, _⟩
      · exact hnot
      · exact absurd (hcon d hd) (H.ne_of_adj hadj)
    have h3 : 3 ≤ c.darts.length := ((isNonBacktracking_iff c).mp hc.isNonBacktracking).1
    have h0 := ((isChainTwistPath_iff FG c).mp hc.isChainTwistPath) 0 (by omega)
      (hall _ (List.getElem_mem _))
    exact hall _ (List.getElem_mem _) h0
  obtain ⟨d₀, hd₀, hd₀_ne⟩ := hex_horiz
  have hc_mem : d₀.fst ∈ c.support := c.dart_fst_mem_support_of_mem_darts hd₀
  let c₁ : G.Walk d₀.fst d₀.fst := c.rotate d₀.fst hc_mem
  have hc₁ : IsChainTwist FG c₁ := hc.rotate hc_mem
  have hperm := (c.rotate_darts d₀.fst hc_mem).perm
  have hstep₁ : ∀ d ∈ c₁.darts,
      (π d.fst = π d.snd ∧ d.toProd ∉ FG) ∨
      (H.Adj (π d.fst) (π d.snd) ∧ (d.toProd ∈ FG ↔ (π d.fst, π d.snd) ∈ F)) :=
    fun d hd ↦ hstep d (hperm.mem_iff.mp hd)
  have huniq₁ : ∀ d₁ ∈ c₁.darts, ∀ d₂ ∈ c₁.darts,
      d₁.snd = d₂.fst → π d₁.fst ≠ π d₁.snd → π d₁.fst = π d₂.snd → d₁.fst = d₂.snd :=
    fun d₁ h₁ d₂ h₂ ↦ huniq d₁ (hperm.mem_iff.mp h₁) d₂ (hperm.mem_iff.mp h₂)
  have h0N : 0 < c₁.darts.length :=
    lt_of_lt_of_le (by omega) ((isNonBacktracking_iff c₁).mp hc₁.isNonBacktracking).1
  have hdart0_eq : c₁.darts[0]'h0N = d₀ := by
    obtain ⟨m, hm, hmeq⟩ := List.mem_iff_getElem.mp (hperm.mem_iff.mpr hd₀)
    have h0fst : (c₁.darts[0]'h0N).fst = d₀.fst :=
      (congrArg (fun d : G.Dart ↦ d.fst) (darts_getElem_eq_getVert (p := c₁) 0 h0N)).trans
        (getVert_zero c₁)
    have hnodup : (c₁.darts.map (fun d : G.Dart ↦ d.fst)).Nodup := by
      rw [c₁.map_fst_darts]; exact hc₁.isCycle.nodup_dropLast_support
    have hm0 : m = 0 := by
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hm' : m < (c₁.darts.map (fun d : G.Dart ↦ d.fst)).length := by
        rw [List.length_map]; exact hm
      have h0' : 0 < (c₁.darts.map (fun d : G.Dart ↦ d.fst)).length := by
        rw [List.length_map]; exact h0N
      have hfst : (c₁.darts.map (fun d : G.Dart ↦ d.fst))[m]'hm' =
          (c₁.darts.map (fun d : G.Dart ↦ d.fst))[0]'h0' := by
        simp only [List.getElem_map]; rw [hmeq, h0fst]
      exact Fin.val_eq_of_eq (hinj (a₁ := ⟨m, hm'⟩) (a₂ := ⟨0, h0'⟩) hfst)
    exact (list_getElem_eq_of_eq h0N hm hm0.symm).trans hmeq
  let P : Fin c₁.darts.length → Prop := fun i ↦ π c₁.darts[i].fst ≠ π c₁.darts[i].snd
  let horizIdx : List (Fin c₁.darts.length) :=
    (List.finRange c₁.darts.length).filter (fun i ↦ decide (P i))
  have hsort : horizIdx.Pairwise (· < ·) := (List.pairwise_iff_getElem.mpr (by simp)).filter _
  have h0mem : (⟨0, h0N⟩ : Fin c₁.darts.length) ∈ horizIdx := by
    simpa only [horizIdx, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, P,
      Fin.getElem_fin, hdart0_eq] using hd₀_ne
  have hne : horizIdx ≠ [] := List.ne_nil_of_mem h0mem
  have hhead0 : (horizIdx[0]'(List.length_pos_of_ne_nil hne)).1 = 0 := by
    by_contra hne0
    obtain ⟨s, hs, hseq⟩ := List.mem_iff_getElem.mp h0mem
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · exact hne0 (by simp [hseq])
    · have hlt := List.pairwise_iff_getElem.mp hsort 0 s (List.length_pos_of_ne_nil hne) hs hs0
      change (horizIdx[0]'(List.length_pos_of_ne_nil hne)).1 < (horizIdx[s]'hs).1 at hlt
      simp [hseq] at hlt
  have hvert : ∀ k : Fin c₁.darts.length, k ∉ horizIdx → ¬ P k := fun k hk hP ↦
    hk (List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hP⟩)
  have hchain_vert : ∀ k : Fin c₁.darts.length,
      ¬ P k → P ⟨(k.1 + 1) % c₁.darts.length, Nat.mod_lt _ k.pos⟩ := by
    intro k hk
    have hk_notFG : c₁.darts[k].toProd ∉ FG := by
      rcases hstep₁ _ (List.getElem_mem _) with ⟨_, hnot⟩ | ⟨hadj, _⟩
      · exact hnot
      · exact absurd (H.ne_of_adj hadj) hk
    have hk_nextFG : (c₁.darts[(k.1 + 1) % c₁.darts.length]'(Nat.mod_lt _ k.pos)).toProd ∈ FG :=
      ((isChainTwistWalk_iff FG c₁).mp hc₁.isChainTwistWalk).2 k hk_notFG
    intro heq
    rcases hstep₁ _ (List.getElem_mem _) with ⟨_, hnot⟩ | ⟨hadj, _⟩
    · exact hnot hk_nextFG
    · exact H.ne_of_adj hadj heq
  have hstep_idx := pairwise_lt_consecutive_mem horizIdx hsort hne hhead0 P hvert hchain_vert
  have hmem_P : ∀ i ∈ horizIdx, P i := fun i hi ↦ of_decide_eq_true (List.mem_filter.mp hi).2
  exact exists_isChainTwist_proj_aux hF c₁ hc₁ π hstep₁ huniq₁ P horizIdx hne hmem_P
    (fun _ ↦ Iff.rfl) hstep_idx

end Walk

/-! ### 4. Concrete Witnesses on `cycleGraph 4` and `hypercubeGraph 2` -/

section ChainTwistWitnesses

open _root_.SimpleGraph.Walk (cons nil cons_isCycle_iff isPath_def)

/-- The canonical 4-cycle `0 → 1 → 2 → 3 → 0` in `cycleGraph 4`. -/
def cycleGraphFourWalk : (cycleGraph 4).Walk 0 0 :=
  cons (v := 1) (by decide) (cons (v := 2) (by decide)
    (cons (v := 3) (by decide) (cons (v := 0) (by decide) nil)))

@[simp] theorem cycleGraphFourWalk_length : cycleGraphFourWalk.length = 4 := by rfl

/-- The double traversal of `cycleGraphFourWalk` (length `8`): a non-backtracking closed walk. -/
def cycleGraphFourDoubleWalk : (cycleGraph 4).Walk 0 0 :=
  cycleGraphFourWalk.append cycleGraphFourWalk

@[simp] theorem cycleGraphFourDoubleWalk_length : cycleGraphFourDoubleWalk.length = 8 := by rfl

theorem isCycle_cycleGraphFourWalk : cycleGraphFourWalk.IsCycle := by
  rw [cycleGraphFourWalk, cons_isCycle_iff]; exact ⟨by rw [isPath_def]; decide, by simp⟩

theorem isChainTwist_cycleGraphFourWalk :
    Walk.IsChainTwist ({(0, 1), (2, 3)} : Set (Fin 4 × Fin 4)) cycleGraphFourWalk := by
  refine (Walk.isChainTwist_iff _ _).mpr ⟨isCycle_cycleGraphFourWalk,
    (Walk.isChainTwistWalk_iff _ _).mpr ⟨by simp [cycleGraphFourWalk], fun i hmem ↦ ?_⟩⟩
  fin_cases i <;> simp [cycleGraphFourWalk] at hmem ⊢

theorem isChainArcSet_cycleGraph_four_twist :
    IsChainArcSet (cycleGraph 4) ({(0, 1), (2, 3)} : Set (Fin 4 × Fin 4)) := by
  refine (isChainArcSet_iff _ _).mpr
    ⟨fun u v huv ↦ by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide,
      fun u v₁ v₂ h₁ h₂ ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> simp_all
  · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all

/-- Negative witness via `IsChainArcSet.isForcingArcSet_iff_not_exists_isChainTwist`. -/
theorem not_isForcingArcSet_cycleGraph_four_twist :
    ¬ IsForcingArcSet (cycleGraph 4) ({(0, 1), (2, 3)} : Set (Fin 4 × Fin 4)) :=
  (isChainArcSet_cycleGraph_four_twist.isForcingArcSet_iff_not_exists_isChainTwist).not.mpr
    (fun h ↦ h ⟨0, cycleGraphFourWalk, isChainTwist_cycleGraphFourWalk⟩)

/-- Positive witness on `cycleGraph 4`: `{(0, 1), (1, 2)}` is forced from `{0, 3}`. -/
theorem isForcingArcSet_cycleGraph_four :
    IsForcingArcSet (cycleGraph 4) ({(0, 1), (1, 2)} : Set (Fin 4 × Fin 4)) := by
  refine (isForcingArcSet_iff _ _).mpr ⟨{0, 3}, [(0, 1), (1, 2)], fun i ↦ ?_, ?_, fun p ↦ by simp⟩
  · fin_cases i <;> refine ⟨by simp, by simp, by decide, fun w hw _ ↦ ?_⟩ <;>
      fin_cases w <;> (try exact absurd hw (by decide)) <;> simp_all
  · ext v; fin_cases v <;> simp

/-- Negative chain-twist witness on `cycleGraph 4`. -/
theorem not_exists_isChainTwist_cycleGraph_four :
    ¬ ∃ (v : Fin 4) (c : (cycleGraph 4).Walk v v),
      Walk.IsChainTwist ({(0, 1), (1, 2)} : Set (Fin 4 × Fin 4)) c :=
  isForcingArcSet_cycleGraph_four.not_exists_isChainTwist

/-- Positive witness for `Walk.IsNonBacktracking` on a non-cycle closed walk of length `8`. -/
theorem isNonBacktracking_cycleGraphFourDoubleWalk :
    Walk.IsNonBacktracking cycleGraphFourDoubleWalk := by
  refine (Walk.isNonBacktracking_iff _).mpr
    ⟨by simp [cycleGraphFourDoubleWalk, cycleGraphFourWalk], fun i heq ↦ ?_⟩
  fin_cases i <;> simp [cycleGraphFourDoubleWalk, cycleGraphFourWalk, Dart.ext_iff] at heq

theorem not_isCycle_cycleGraphFourDoubleWalk : ¬ cycleGraphFourDoubleWalk.IsCycle := by
  intro hcyc
  have hlen : cycleGraphFourDoubleWalk.support.tail.length = 8 := by
    simp [cycleGraphFourDoubleWalk, cycleGraphFourWalk]
  have hcard := hcyc.support_nodup.length_le_card; rw [hlen] at hcard; norm_num at hcard

/-- Positive witness for `Walk.IsChainTwistWalk` on `cycleGraphFourDoubleWalk`. -/
theorem isChainTwistWalk_cycleGraphFourDoubleWalk :
    Walk.IsChainTwistWalk ({(0, 1), (2, 3)} : Set (Fin 4 × Fin 4)) cycleGraphFourDoubleWalk := by
  refine (Walk.isChainTwistWalk_iff _ _).mpr
    ⟨by simp [cycleGraphFourDoubleWalk, cycleGraphFourWalk], fun i hmem ↦ ?_⟩
  fin_cases i <;> simp [cycleGraphFourDoubleWalk, cycleGraphFourWalk] at hmem ⊢

/-- The canonical 4-cycle in `hypercubeGraph 2`. -/
def hypercubeTwoCycle : (hypercubeGraph 2).Walk ![false, false] ![false, false] :=
  cons (v := ![false, true]) (by decide) (cons (v := ![true, true]) (by decide)
    (cons (v := ![true, false]) (by decide) (cons (v := ![false, false]) (by decide) nil)))

@[simp] theorem hypercubeTwoCycle_length : hypercubeTwoCycle.length = 4 := by rfl

theorem isCycle_hypercubeTwoCycle : hypercubeTwoCycle.IsCycle := by
  rw [hypercubeTwoCycle, cons_isCycle_iff]; exact ⟨by rw [isPath_def]; decide, by simp⟩

theorem isChainTwist_hypercubeTwoCycle :
    Walk.IsChainTwist
      ({(![false, false], ![false, true]), (![true, true], ![true, false])} :
        Set ((Fin 2 → Bool) × (Fin 2 → Bool))) hypercubeTwoCycle := by
  refine (Walk.isChainTwist_iff _ _).mpr ⟨isCycle_hypercubeTwoCycle,
    (Walk.isChainTwistWalk_iff _ _).mpr ⟨by simp [hypercubeTwoCycle], fun i hmem ↦ ?_⟩⟩
  fin_cases i <;> simp [hypercubeTwoCycle] at hmem ⊢

theorem isChainArcSet_hypercubeGraph_two_twist :
    IsChainArcSet (hypercubeGraph 2)
      ({(![false, false], ![false, true]), (![true, true], ![true, false])} :
        Set ((Fin 2 → Bool) × (Fin 2 → Bool))) := by
  refine (isChainArcSet_iff _ _).mpr
    ⟨fun u v huv ↦ by rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide,
      fun u v₁ v₂ h₁ h₂ ↦ ?_, fun u₁ u₂ v h₁ h₂ ↦ ?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
      first | rfl | exact absurd h (by decide)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      first | rfl | exact absurd h (by decide)

/-- Negative witness on `hypercubeGraph 2`: opposite parallel arcs admit `hypercubeTwoCycle`. -/
theorem not_isForcingArcSet_hypercubeGraph_two_twist :
    ¬ IsForcingArcSet (hypercubeGraph 2)
      ({(![false, false], ![false, true]), (![true, true], ![true, false])} :
        Set ((Fin 2 → Bool) × (Fin 2 → Bool))) := fun h ↦
  (isChainArcSet_hypercubeGraph_two_twist.isForcingArcSet_iff_not_exists_isChainTwist).mp h
    ⟨![false, false], hypercubeTwoCycle, isChainTwist_hypercubeTwoCycle⟩

end ChainTwistWitnesses

end PaperLib.SimpleGraph
