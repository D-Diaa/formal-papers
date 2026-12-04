/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.KnotTheory.Virtual.GaussDiagramParityArrow.ArrowTangleDecomp

/-!
# Cyclic Endpoint Lists and Exterior Tangle Involutions

This module develops cyclic indexing, adjacency, and filter-reachability lemmas for `cycNext`
and `cycPrev` on duplicate-free `List ℕ`, and constructs the exterior tangle (`extPosSet`,
`extPosEquiv`, `extBeta`, `extAlpha`, `extWeight`) together with the trivial empty-tangle
(`emptyTangleAlpha`) used for finite-boundary segment decomposition. All results are proved
under standard Lean axioms.

## Main definitions

* `PaperLib.KnotTheory.Virtual.extPosSet`: union of circle positions of `D₀` and segment endpoints.
* `PaperLib.KnotTheory.Virtual.extNodePos`: position map on exterior tangle nodes.
* `PaperLib.KnotTheory.Virtual.extPosEquiv`: bijection between exterior node tags and `extPosSet`.
* `PaperLib.KnotTheory.Virtual.extBeta`: exterior tangle arc involution `β_ext`.
* `PaperLib.KnotTheory.Virtual.extAlpha`: exterior tangle smoothing involution `α_ext`.
* `PaperLib.KnotTheory.Virtual.extWeight`: exterior tangle vertex cusp weight.
* `PaperLib.KnotTheory.Virtual.emptyTangleAlpha`: empty local tangle boundary-pairing involution.

## Main results

* `PaperLib.KnotTheory.Virtual.cycNext_getElem`,
  `PaperLib.KnotTheory.Virtual.cycPrev_getElem`,
  `PaperLib.KnotTheory.Virtual.cycNext_pow_getElem`,
  `PaperLib.KnotTheory.Virtual.cycNext_transitive`,
  `PaperLib.KnotTheory.Virtual.cycNext_eq_of_no_between`,
  `PaperLib.KnotTheory.Virtual.cycPrev_eq_of_no_between`,
  `PaperLib.KnotTheory.Virtual.cycPrev_eq_cycNext_reverse`,
  `PaperLib.KnotTheory.Virtual.cycNext_filter_reach`,
  `PaperLib.KnotTheory.Virtual.cycPrev_filter_reach`: cyclic list indexing, adjacency, and
  filter-reachability properties.
* `PaperLib.KnotTheory.Virtual.extNodePos_injective`,
  `PaperLib.KnotTheory.Virtual.ext_no_between`,
  `PaperLib.KnotTheory.Virtual.extBeta_involutive`,
  `PaperLib.KnotTheory.Virtual.extBeta_inl`,
  `PaperLib.KnotTheory.Virtual.extBeta_inr`,
  `PaperLib.KnotTheory.Virtual.extAlpha_involutive`: injectivity, interval avoidance, and
  branch evaluation formulas for the exterior tangle operators.
* `PaperLib.KnotTheory.Virtual.closedPart_emptyTangle`,
  `PaperLib.KnotTheory.Virtual.retBdry_emptyTangle`,
  `PaperLib.KnotTheory.Virtual.bdryWeight_emptyTangle`: empty-tangle invariants for segment
  decomposition.

## References

* L. H. Kauffman, *Virtual knot theory* (1999), European Journal of Combinatorics 20, 663--690,
  doi:10.1006/eujc.1999.0314.
* W. B. R. Lickorish, *An Introduction to Knot Theory* (1997), Graduate Texts in Mathematics 175,
  Ch. 1, 3, ISBN 978-0-387-98254-0.

## Tags

virtual knot, Gauss diagram, cyclic list, arrow polynomial, tangle decomposition
-/

public section

open KnotTheory KnotTheory.Virtual

namespace PaperLib.KnotTheory.Virtual

/-! ### Part 1: Cyclic List Index, Adjacency, and Filter Reachability -/

section CyclicList

/-- On a duplicate-free list `L`, `cycNext L L[i]` is `L[(i + 1) % L.length]`. -/
lemma cycNext_getElem {L : List ℕ} (hL : L.Nodup) (i : ℕ) (hi : i < L.length) :
    cycNext L L[i] =
      L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)) := by
  have hm : (i + 1) % L.length < L.length :=
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  have hmem_zip : (L[i], L[(i + 1) % L.length]'hm) ∈ L.zip (L.rotate 1) := by
    have hlen : (L.zip (L.rotate 1)).length = L.length := by simp [List.length_rotate]
    refine List.mem_iff_getElem.mpr ⟨i, by omega, ?_⟩
    rw [List.getElem_zip, List.getElem_rotate]
  exact cycNext_eq_of_mem_zip hL hmem_zip

/-- On a duplicate-free list `L`, `cycPrev L L[i]` is `L[(i + (L.length - 1)) % L.length]`. -/
lemma cycPrev_getElem {L : List ℕ} (hL : L.Nodup) (i : ℕ) (hi : i < L.length) :
    cycPrev L L[i] = L[(i + (L.length - 1)) % L.length]'
      (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)) := by
  have hi' : (i + (L.length - 1)) % L.length < L.length :=
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  have hnext : ((i + (L.length - 1)) % L.length + 1) % L.length = i := by
    have h1 : L.length ≥ 1 := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    rw [Nat.mod_add_mod]
    have h2 : i + (L.length - 1) + 1 = i + L.length := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hmem_zip : (L[(i + (L.length - 1)) % L.length]'hi', L[i]) ∈ L.zip (L.rotate 1) := by
    refine List.mem_iff_getElem.mpr
      ⟨(i + (L.length - 1)) % L.length, by simp [List.length_rotate, hi'], ?_⟩
    rw [List.getElem_zip, List.getElem_rotate]
    simp [hnext]
  exact cycPrev_eq_of_mem_zip hL hmem_zip

/-- Iterating `cycNext L` `k` times from `L[i]` reaches `L[(i + k) % L.length]`. -/
lemma cycNext_pow_getElem {L : List ℕ} (hL : L.Nodup) (i k : ℕ) (hi : i < L.length) :
    (cycNext L)^[k] L[i] =
      L[(i + k) % L.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)) := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hm : (i + k) % L.length < L.length :=
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
    rw [cycNext_getElem hL _ hm]
    simp only [Nat.mod_add_mod, add_assoc]

/-- On a duplicate-free list `L`, `cycNext L` acts transitively on elements of `L`. -/
lemma cycNext_transitive {L : List ℕ} (hL : L.Nodup) {x y : ℕ}
    (hx : x ∈ L) (hy : y ∈ L) :
    ∃ k < L.length, (cycNext L)^[k] x = y := by
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hy with ⟨j, hj, rfl⟩
  let k := (j + L.length - i) % L.length
  refine ⟨k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi), ?_⟩
  rw [cycNext_pow_getElem hL i k hi]
  have hsum : (i + k) % L.length = j := by
    have h1 : (i + k) % L.length = (i + (j + L.length - i)) % L.length := Nat.add_mod_mod _ _ _
    have h2 : i + (j + L.length - i) = j + L.length := by omega
    rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  simp [hsum]

/-- In a sorted duplicate-free list `L`, if `a < b` have no element strictly between them in `L`,
then `cycNext L a = b`. -/
lemma cycNext_eq_of_no_between {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) (hL : L.Nodup)
    {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hab : a < b)
    (hno : ∀ x ∈ L, ¬(a < x ∧ x < b)) :
    cycNext L a = b := by
  have hlt : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hsort ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hsort i j hi hj hij) fun heq ↦
      Nat.ne_of_lt hij ((List.nodup_iff_injective_getElem.mp hL)
        (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq |> congrArg Fin.val)
  rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
  rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
  have hij : i < j := by
    rcases lt_trichotomy i j with h | rfl | h
    · exact h
    · omega
    · exact absurd ((List.pairwise_iff_getElem.mp hlt) j i hj hi h) (not_lt.mpr hab.le)
  have hj_eq : j = i + 1 := by
    by_contra hne
    have hlt1 : i + 1 < j := by omega
    have h1 := (List.pairwise_iff_getElem.mp hlt) i (i + 1) hi (by omega) (by omega)
    have h2 := (List.pairwise_iff_getElem.mp hlt) (i + 1) j (by omega) hj hlt1
    exact hno L[i + 1] (List.getElem_mem _) ⟨h1, h2⟩
  have hi1 : i + 1 < L.length := by omega
  rw [cycNext_getElem hL i hi]
  simp only [Nat.mod_eq_of_lt hi1, hj_eq]

/-- In a sorted duplicate-free list `L`, if `a < b` have no element strictly between them in `L`,
then `cycPrev L b = a`. -/
lemma cycPrev_eq_of_no_between {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) (hL : L.Nodup)
    {a b : ℕ} (ha : a ∈ L) (hb : b ∈ L) (hab : a < b)
    (hno : ∀ x ∈ L, ¬(a < x ∧ x < b)) :
    cycPrev L b = a := by
  have hnext := cycNext_eq_of_no_between hsort hL ha hb hab hno
  rw [← hnext, cycPrev_cycNext hL ha]

private lemma cycNext_rotate_k {L : List ℕ} (hL : L.Nodup) (k : ℕ) {p : ℕ} (hp : p ∈ L) :
    cycNext (L.rotate k) p = cycNext L p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← List.rotate_rotate]
    have hp' : p ∈ L.rotate k := List.mem_rotate.mpr hp
    rw [cycNext_rotate (List.nodup_rotate.mpr hL) hp', ih]

/-- On a duplicate-free list `L`, `cycPrev L p` agrees with `cycNext L.reverse p`. -/
lemma cycPrev_eq_cycNext_reverse {L : List ℕ} (hL : L.Nodup) {p : ℕ} (hp : p ∈ L) :
    cycPrev L p = cycNext L.reverse p := by
  rcases List.mem_iff_getElem.mp hp with ⟨i, hi, rfl⟩
  rw [cycPrev_getElem hL i hi]
  have hrev_nd : L.reverse.Nodup := List.nodup_reverse.mpr hL
  have hlen : 0 < L.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hj_lt : L.length - 1 - i < L.reverse.length := by rw [List.length_reverse]; omega
  have hget : L.reverse[L.length - 1 - i]'hj_lt = L[i] := by
    rw [List.getElem_reverse]; congr 1; omega
  rw [← hget, cycNext_getElem hrev_nd _ hj_lt]
  have hidx_rev : ((L.length - 1 - i + 1) % L.reverse.length) < L.reverse.length := by
    rw [List.length_reverse]; exact Nat.mod_lt _ hlen
  have hget_rhs : L.reverse[(L.length - 1 - i + 1) % L.reverse.length]'hidx_rev =
      L[(i + (L.length - 1)) % L.length]'(Nat.mod_lt _ hlen) := by
    rw [List.getElem_reverse]
    congr 1
    rw [List.length_reverse]
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : (L.length - 1 - 0 + 1) % L.length = 0 := by
        rw [Nat.sub_zero, Nat.sub_add_cancel hlen, Nat.mod_self]
      have h2 : (0 + (L.length - 1)) % L.length = L.length - 1 := by
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]; omega
    · have hm : (L.length - 1 - i + 1) % L.length = L.length - i := by
        have hsum : L.length - 1 - i + 1 = L.length - i := by omega
        rw [hsum, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (i + (L.length - 1)) % L.length = i - 1 := by
        have hsum : i + (L.length - 1) = (i - 1) + L.length := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm, hm2]; omega
  exact hget_rhs.symm

private lemma cycNext_filter_reach_aux {x : ℕ} {tl : List ℕ} (hnd : (x :: tl).Nodup)
    (P : ℕ → Bool) :
    ∃ k ≥ 1,
      (∀ j, 1 ≤ j → j < k → P ((cycNext (x :: tl))^[j] x) = false) ∧
      (cycNext (x :: tl))^[k] x = cycNext (x :: tl.filter P) x := by
  have hnd_f : (x :: tl.filter P).Nodup := by
    rw [List.nodup_cons] at hnd ⊢
    exact ⟨fun hmem ↦ hnd.1 (List.mem_filter.mp hmem).1, hnd.2.filter _⟩
  by_cases hfil : tl.filter P = []
  -- Step 1: When no tail element satisfies `P`, a full cycle of length `(x :: tl).length` returns
  -- to `x = cycNext [x] x`.
  · have hall : ∀ z ∈ tl, P z = false := by
      intro z hz
      cases hzP : P z
      · rfl
      · have hmem : z ∈ tl.filter P := List.mem_filter.mpr ⟨hz, hzP⟩
        rw [hfil] at hmem; cases hmem
    have hcyc_f : cycNext (x :: tl.filter P) x = x := by
      have hx0 : x = (x :: tl.filter P)[0] := rfl
      have hc := cycNext_getElem hnd_f 0 (by simp)
      rw [← hx0] at hc
      rw [hc]
      simp [hfil]
    rw [hcyc_f]
    refine ⟨(x :: tl).length, by simp, fun j hj1 hj2 ↦ ?_, ?_⟩
    · change P ((cycNext (x :: tl))^[j] (x :: tl)[0]) = false
      rw [cycNext_pow_getElem hnd 0 j (by simp)]
      simp only [zero_add, Nat.mod_eq_of_lt hj2]
      have hj_tl : (x :: tl)[j] ∈ tl := by
        cases j with | zero => omega | succ _ => simp [List.getElem_cons_succ]
      exact hall _ hj_tl
    · change (cycNext (x :: tl))^[(x :: tl).length] (x :: tl)[0] = x
      rw [cycNext_pow_getElem hnd 0 (x :: tl).length (by simp)]
      simp
  -- Step 2: Otherwise split `tl = bad ++ y :: good` at the first `P`-positive element `y`.
  · obtain ⟨bad, y, good, htl_eq, hbad, hPy⟩ :
        ∃ bad y good, tl = bad ++ y :: good ∧ (∀ z ∈ bad, P z = false) ∧ P y = true := by
      clear hnd hnd_f
      induction tl with
      | nil => simp at hfil
      | cons a t ih =>
        cases ha : P a
        · have ht : t.filter P ≠ [] := by
            intro h; apply hfil; simp [ha, h]
          rcases ih ht with ⟨bad, y, good, rfl, hbad, hPy⟩
          exact ⟨a :: bad, y, good, rfl, fun z hz ↦
            (List.mem_cons.mp hz).elim (fun h ↦ h ▸ ha) (fun hzm ↦ hbad z hzm), hPy⟩
        · exact ⟨[], a, t, rfl, (fun _ h ↦ by cases h), ha⟩
    have hfil_eq : tl.filter P = y :: good.filter P := by
      rw [htl_eq, List.filter_append, List.filter_cons_of_pos hPy]
      have hbf : bad.filter P = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz; simp [hbad z hz]
      rw [hbf, List.nil_append]
    have hcyc_f : cycNext (x :: tl.filter P) x = y := by
      have hx0 : x = (x :: tl.filter P)[0] := rfl
      have hc := cycNext_getElem hnd_f 0 (by simp [hfil_eq])
      rw [← hx0] at hc
      rw [hc]
      simp [hfil_eq]
    rw [hcyc_f]
    have hlen : bad.length + 1 < (x :: tl).length := by rw [htl_eq]; simp
    refine ⟨bad.length + 1, by omega, fun j hj1 hj2 ↦ ?_, ?_⟩
    · change P ((cycNext (x :: tl))^[j] (x :: tl)[0]) = false
      rw [cycNext_pow_getElem hnd 0 j (by simp)]
      simp only [zero_add, Nat.mod_eq_of_lt (lt_trans hj2 hlen)]
      have hget : (x :: tl)[j]'(lt_trans hj2 hlen) = bad[j - 1]'(by omega) := by
        cases j with
        | zero => omega
        | succ _ =>
          simp only [List.getElem_cons_succ, htl_eq]
          exact List.getElem_append_left (by omega)
      rw [hget]
      exact hbad _ (List.getElem_mem _)
    · change (cycNext (x :: tl))^[bad.length + 1] (x :: tl)[0] = y
      rw [cycNext_pow_getElem hnd 0 (bad.length + 1) (by simp)]
      have hmod : (0 + (bad.length + 1)) % (x :: tl).length = bad.length + 1 := by
        rw [zero_add, Nat.mod_eq_of_lt hlen]
      simp_rw [hmod, List.getElem_cons_succ]
      have hget_tl : ∀ (l : List ℕ) (hl : l = bad ++ y :: good),
          l[bad.length]'(by rw [hl]; simp) = y := by
        rintro _ rfl
        simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
      exact hget_tl tl htl_eq

/-- From `x ∈ L` with `P x = true`, the first positive iterate of `cycNext L` satisfying `P`
agrees with `cycNext (L.filter P) x`. -/
lemma cycNext_filter_reach {L : List ℕ} (hL : L.Nodup) (P : ℕ → Bool)
    {x : ℕ} (hx : x ∈ L) (hPx : P x = true) :
    ∃ k ≥ 1,
      (∀ j, 1 ≤ j → j < k → P ((cycNext L)^[j] x) = false) ∧
      (cycNext L)^[k] x = cycNext (L.filter P) x := by
  -- Step 1: Split `L` at `x = L[i]` and rotate `x` to the head of both `L` and `L.filter P`.
  rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
  have hsp := List.take_append_drop i L
  let l₁ := L.take i
  let l₂ := L.drop (i + 1)
  have hL_eq : L = l₁ ++ L[i] :: l₂ := by
    have hdrop : L.drop i = L[i] :: l₂ := List.drop_eq_getElem_cons hi
    have hres : l₁ ++ L[i] :: l₂ = L := by rw [← hdrop, hsp]
    exact hres.symm
  have hrot : L.rotate l₁.length = L[i] :: (l₂ ++ l₁) := by
    conv_lhs => rw [hL_eq]
    rw [List.rotate_append_length_eq, List.cons_append]
  have hnd_rot : (L[i] :: (l₂ ++ l₁)).Nodup := by
    rw [← hrot]; exact List.nodup_rotate.mpr hL
  have hfil_rot : (L.filter P).rotate (l₁.filter P).length =
      L[i] :: (l₂ ++ l₁).filter P := by
    have h1 : L.filter P = l₁.filter P ++ L[i] :: l₂.filter P := by
      conv_lhs => rw [hL_eq]
      rw [List.filter_append, List.filter_cons_of_pos hPx]
    rw [h1, List.rotate_append_length_eq, List.cons_append, List.filter_append]
  -- Step 2: Relate `cycNext L` iterates to the rotated list and apply `cycNext_filter_reach_aux`.
  have hcyc_L : ∀ m, (cycNext L)^[m] L[i] = (cycNext (L[i] :: (l₂ ++ l₁)))^[m] L[i] := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ← hrot,
        cycNext_rotate_k hL l₁.length]
      have hmem_m : (cycNext (L.rotate l₁.length))^[m] L[i] ∈ L := by
        clear ih
        induction m with
        | zero => exact List.getElem_mem _
        | succ _ ihm =>
          rw [Function.iterate_succ_apply', cycNext_rotate_k hL l₁.length ihm]
          exact cycNext_mem ihm
      exact hmem_m
  rcases cycNext_filter_reach_aux hnd_rot P with ⟨k, hk1, hbad, hhit⟩
  refine ⟨k, hk1, fun j hj1 hj2 ↦ ?_, ?_⟩
  · rw [hcyc_L j]; exact hbad j hj1 hj2
  · rw [hcyc_L k, hhit, ← hfil_rot, cycNext_rotate_k (hL.filter P) _ (List.mem_filter.mpr
      ⟨List.getElem_mem _, hPx⟩)]

/-- From `x ∈ L` with `P x = true`, the first positive iterate of `cycPrev L` satisfying `P`
agrees with `cycPrev (L.filter P) x`. -/
lemma cycPrev_filter_reach {L : List ℕ} (hL : L.Nodup) (P : ℕ → Bool)
    {x : ℕ} (hx : x ∈ L) (hPx : P x = true) :
    ∃ k ≥ 1,
      (∀ j, 1 ≤ j → j < k → P ((cycPrev L)^[j] x) = false) ∧
      (cycPrev L)^[k] x = cycPrev (L.filter P) x := by
  have hrev : ∀ m y, y ∈ L →
      (cycPrev L)^[m] y = (cycNext L.reverse)^[m] y ∧ (cycPrev L)^[m] y ∈ L := by
    intro m y hy
    induction m with
    | zero => exact ⟨rfl, hy⟩
    | succ m ih =>
      rcases ih with ⟨ih1, ih2⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih1]
      have hmem_next : (cycNext L.reverse)^[m] y ∈ L := ih1 ▸ ih2
      exact ⟨cycPrev_eq_cycNext_reverse hL hmem_next, cycPrev_mem hmem_next⟩
  rcases cycNext_filter_reach (List.nodup_reverse.mpr hL) P (List.mem_reverse.mpr hx) hPx with
    ⟨k, hk1, hbad, hhit⟩
  refine ⟨k, hk1, fun j hj1 hj2 ↦ ?_, ?_⟩
  · rw [(hrev j x hx).1]; exact hbad j hj1 hj2
  · rw [(hrev k x hx).1, hhit, List.filter_reverse,
      ← cycPrev_eq_cycNext_reverse (hL.filter P) (List.mem_filter.mpr ⟨hx, hPx⟩)]

end CyclicList

/-! ### Part 2: Exterior Tangle Involutions and Empty Local Tangle -/

section ExteriorTangle

/-- Exterior position set of `D₀` augmented with the endpoints of `m` segments `seg`. -/
def extPosSet (D₀ : GaussDiagram 1) (m : ℕ) (seg : Fin m → ℕ × ℕ) : Finset ℕ :=
  componentPositions D₀ 0 ∪ Finset.univ.image (fun i ↦ (seg i).1) ∪
    Finset.univ.image (fun i ↦ (seg i).2)

/-- Definitional expansion of `extPosSet D₀ m seg`. -/
lemma extPosSet_def (D₀ : GaussDiagram 1) (m : ℕ) (seg : Fin m → ℕ × ℕ) :
    extPosSet D₀ m seg =
      componentPositions D₀ 0 ∪ Finset.univ.image (fun i ↦ (seg i).1) ∪
        Finset.univ.image (fun i ↦ (seg i).2) := by rfl

/-- Underlying position `ℕ` of an exterior node `(↥D₀ × Bool) ⊕ (Fin m × Bool)`. -/
def extNodePos {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ) :
    (↥D₀ × Bool) ⊕ (Fin m × Bool) → ℕ
  | Sum.inl p => endptPos (p.1.1, p.2)
  | Sum.inr (i, false) => (seg i).1
  | Sum.inr (i, true) => (seg i).2

/-- Position of an interior crossing half-endpoint node `Sum.inl p`. -/
@[simp]
lemma extNodePos_inl {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ) (p : ↥D₀ × Bool) :
    extNodePos seg (Sum.inl p) = endptPos (p.1.1, p.2) := by rfl

/-- Position of a segment inlet node `Sum.inr (i, false)`. -/
@[simp]
lemma extNodePos_inr_false {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ) (i : Fin m) :
    extNodePos (D₀ := D₀) seg (Sum.inr (i, false)) = (seg i).1 := by rfl

/-- Position of a segment outlet node `Sum.inr (i, true)`. -/
@[simp]
lemma extNodePos_inr_true {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ) (i : Fin m) :
    extNodePos (D₀ := D₀) seg (Sum.inr (i, true)) = (seg i).2 := by rfl

/-- Every exterior node position belongs to `extPosSet D₀ m seg`. -/
lemma extNodePos_mem {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (u : (↥D₀ × Bool) ⊕ (Fin m × Bool)) : extNodePos seg u ∈ extPosSet D₀ m seg := by
  unfold extPosSet
  rcases u with ⟨b, ih⟩ | ⟨i, d⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (endptPos_mem_componentPositions b ih))
  · cases d
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- Under well-formedness, strict segment ordering, disjointness, and avoidance, `extNodePos`
is injective. -/
lemma extNodePos_injective {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2) :
    Function.Injective (extNodePos (D₀ := D₀) seg) := by
  have hav_endpt : ∀ (b : ↥D₀) (ih : Bool) (i : Fin m),
      endptPos (b.1, ih) < (seg i).1 ∨ (seg i).2 < endptPos (b.1, ih) := by
    intro b ih i
    have h := (avoidsSegment_iff b.1 0 (seg i).1 (seg i).2).mp (hav b.1 b.2 i)
    have hlt := (hseg i).le
    rw [min_eq_left hlt, max_eq_right hlt] at h
    cases ih
    · simpa [endptPos_def] using h.1 (Subsingleton.elim _ _)
    · simpa [endptPos_def] using h.2 (Subsingleton.elim _ _)
  have hseg_disj : ∀ {i j : Fin m}, i ≠ j →
      (seg i).2 < (seg j).1 ∨ (seg j).2 < (seg i).1 := by
    intro i j hij
    have h := (disjointSegments_iff (seg i).1 (seg i).2 (seg j).1 (seg j).2).mp (hdisj i j hij)
    rw [min_eq_left (hseg i).le, max_eq_right (hseg i).le,
      min_eq_left (hseg j).le, max_eq_right (hseg j).le] at h
    exact h.2.2
  rintro (p | ⟨i, d₁⟩) (q | ⟨j, d₂⟩) heq
  · have hp : posEquiv hD₀ p = posEquiv hD₀ q := by
      apply Subtype.ext
      rw [posEquiv_coe_apply, posEquiv_coe_apply]
      exact heq
    exact congrArg Sum.inl ((posEquiv hD₀).injective hp)
  · exfalso
    simp only [extNodePos] at heq
    rcases hav_endpt p.1 p.2 j with hlt | hgt <;> cases d₂ <;> simp only at heq <;>
      have hj := hseg j <;> omega
  · exfalso
    simp only [extNodePos] at heq
    rcases hav_endpt q.1 q.2 i with hlt | hgt <;> cases d₁ <;> simp only at heq <;>
      have hi := hseg i <;> omega
  · by_cases hij : i = j
    · subst hij
      cases d₁ <;> cases d₂ <;> simp only [extNodePos] at heq
      · rfl
      · exact absurd heq (hseg i).ne
      · exact absurd heq.symm (hseg i).ne
      · rfl
    · exfalso
      rcases hseg_disj hij with h | h <;> cases d₁ <;> cases d₂ <;>
        simp only [extNodePos] at heq <;> have hi := hseg i <;> have hj := hseg j <;> omega

private lemma card_extPosSet {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2) :
    (extPosSet D₀ m seg).card = 2 * D₀.card + 2 * m := by
  have hinj := extNodePos_injective seg hD₀ hseg hdisj hav
  have himg : extPosSet D₀ m seg =
      (Finset.univ : Finset ((↥D₀ × Bool) ⊕ (Fin m × Bool))).image (extNodePos seg) := by
    ext x
    simp only [extPosSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Sum.exists, Prod.exists]
    constructor
    · rintro ((hx | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · let q := (posEquiv hD₀).symm ⟨x, hx⟩
        exact Or.inl ⟨q.1, q.2, endptPos_posEquiv_symm hD₀ ⟨x, hx⟩⟩
      · exact Or.inr ⟨i, false, rfl⟩
      · exact Or.inr ⟨i, true, rfl⟩
    · rintro (⟨b, ih, rfl⟩ | ⟨i, d, rfl⟩)
      · exact Or.inl (Or.inl (endptPos_mem_componentPositions b ih))
      · cases d
        · exact Or.inl (Or.inr ⟨i, rfl⟩)
        · exact Or.inr ⟨i, rfl⟩
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Fintype.card_fin]
  omega

/-- Bijection between exterior position tags and `extPosSet D₀ m seg`. -/
noncomputable def extPosEquiv {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2) :
    ((↥D₀ × Bool) ⊕ (Fin m × Bool)) ≃ ↥(extPosSet D₀ m seg) :=
  Equiv.ofBijective (fun u ↦ ⟨extNodePos seg u, extNodePos_mem seg u⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h ↦
      extNodePos_injective seg hD₀ hseg hdisj hav (congrArg Subtype.val h), by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_coe, Fintype.card_bool, Fintype.card_fin,
        card_extPosSet seg hD₀ hseg hdisj hav]; omega⟩)

private lemma extPosEquiv_coe {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (u : (↥D₀ × Bool) ⊕ (Fin m × Bool)) :
    ((extPosEquiv seg hD₀ hseg hdisj hav u) : ℕ) = extNodePos seg u := by
  unfold extPosEquiv; rfl

/-- Evaluating `extNodePos` on the inverse image of `q` under `extPosEquiv` recovers `q.1`. -/
lemma extNodePos_symm {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (q : ↥(extPosSet D₀ m seg)) :
    extNodePos seg ((extPosEquiv seg hD₀ hseg hdisj hav).symm q) = q.1 := by
  rw [← extPosEquiv_coe seg hD₀ hseg hdisj hav]
  exact congrArg Subtype.val ((extPosEquiv seg hD₀ hseg hdisj hav).apply_symm_apply q)

/-- Characterization of `(extPosEquiv ...).symm q = u` in terms of `extNodePos`. -/
lemma extPosEquiv_symm_eq_iff {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (q : ↥(extPosSet D₀ m seg)) (u : (↥D₀ × Bool) ⊕ (Fin m × Bool)) :
    (extPosEquiv seg hD₀ hseg hdisj hav).symm q = u ↔ extNodePos seg u = q.1 := by
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, extPosEquiv_coe, eq_comm]

/-- No element of the sorted exterior position list lies strictly between `(seg i).1` and
`(seg i).2`. -/
lemma ext_no_between {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (i : Fin m) :
    ∀ x ∈ (extPosSet D₀ m seg).sort (· ≤ ·), ¬((seg i).1 < x ∧ x < (seg i).2) := by
  intro x hx ⟨hlt, hgt⟩
  rw [Finset.mem_sort, extPosSet, Finset.mem_union, Finset.mem_union] at hx
  rcases hx with (hx | hx) | hx
  · rcases mem_componentPositions.mp hx with ⟨b, hb, _, rfl⟩ | ⟨b, hb, _, rfl⟩
    · have h := ((avoidsSegment_iff b 0 (seg i).1 (seg i).2).mp (hav b hb i)).1
        (Subsingleton.elim _ _)
      rw [min_eq_left (hseg i).le, max_eq_right (hseg i).le] at h; omega
    · have h := ((avoidsSegment_iff b 0 (seg i).1 (seg i).2).mp (hav b hb i)).2
        (Subsingleton.elim _ _)
      rw [min_eq_left (hseg i).le, max_eq_right (hseg i).le] at h; omega
  · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    by_cases hij : i = j
    · subst hij; omega
    · have h := (disjointSegments_iff (seg i).1 (seg i).2 (seg j).1 (seg j).2).mp (hdisj i j hij)
      rw [min_eq_left (hseg i).le, max_eq_right (hseg i).le,
        min_eq_left (hseg j).le, max_eq_right (hseg j).le] at h
      rcases h.2.2 with h_ij | h_ji <;> have hj := hseg j <;> omega
  · rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    by_cases hij : i = j
    · subst hij; omega
    · have h := (disjointSegments_iff (seg i).1 (seg i).2 (seg j).1 (seg j).2).mp (hdisj i j hij)
      rw [min_eq_left (hseg i).le, max_eq_right (hseg i).le,
        min_eq_left (hseg j).le, max_eq_right (hseg j).le] at h
      rcases h.2.2 with h_ij | h_ji <;> have hj := hseg j <;> omega

private noncomputable def extStepFun {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (z : ((↥D₀ × Bool) ⊕ (Fin m × Bool)) × Bool) :
    ((↥D₀ × Bool) ⊕ (Fin m × Bool)) × Bool :=
  let L := (extPosSet D₀ m seg).sort (· ≤ ·)
  let p := extNodePos seg z.1
  if z.2 then
    ((extPosEquiv seg hD₀ hseg hdisj hav).symm ⟨cycNext L p,
      (Finset.mem_sort (· ≤ ·)).mp (cycNext_mem ((Finset.mem_sort (· ≤ ·)).mpr
        (extNodePos_mem seg z.1)))⟩, false)
  else
    ((extPosEquiv seg hD₀ hseg hdisj hav).symm ⟨cycPrev L p,
      (Finset.mem_sort (· ≤ ·)).mp (cycPrev_mem ((Finset.mem_sort (· ≤ ·)).mpr
        (extNodePos_mem seg z.1)))⟩, true)

private lemma extStepFun_involutive {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (z : ((↥D₀ × Bool) ⊕ (Fin m × Bool)) × Bool) :
    extStepFun seg hD₀ hseg hdisj hav (extStepFun seg hD₀ hseg hdisj hav z) = z := by
  rcases z with ⟨u, d⟩
  let L := (extPosSet D₀ m seg).sort (· ≤ ·)
  let e := extPosEquiv seg hD₀ hseg hdisj hav
  have hnd := (extPosSet D₀ m seg).sort_nodup (· ≤ ·)
  have hu : extNodePos seg u ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (extNodePos_mem seg u)
  cases d <;> simp only [extStepFun, Bool.false_eq_true, ↓reduceIte]
  · refine Prod.ext (e.injective (Subtype.ext ?_)) rfl
    dsimp only [e]
    rw [extPosEquiv_coe, extPosEquiv_coe, extNodePos_symm]
    dsimp only
    rw [extNodePos_symm]
    exact cycNext_cycPrev hnd hu
  · refine Prod.ext (e.injective (Subtype.ext ?_)) rfl
    dsimp only [e]
    rw [extPosEquiv_coe, extPosEquiv_coe, extNodePos_symm]
    dsimp only
    rw [extNodePos_symm]
    exact cycPrev_cycNext hnd hu

private noncomputable def extStep {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2) :
    Equiv.Perm (((↥D₀ × Bool) ⊕ (Fin m × Bool)) × Bool) where
  toFun := extStepFun seg hD₀ hseg hdisj hav
  invFun := extStepFun seg hD₀ hseg hdisj hav
  left_inv := extStepFun_involutive seg hD₀ hseg hdisj hav
  right_inv := extStepFun_involutive seg hD₀ hseg hdisj hav

private lemma extStep_involutive {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (z : ((↥D₀ × Bool) ⊕ (Fin m × Bool)) × Bool) :
    extStep seg hD₀ hseg hdisj hav (extStep seg hD₀ hseg hdisj hav z) = z :=
  (extStep seg hD₀ hseg hdisj hav).left_inv z

private def extIn {D₀ : GaussDiagram 1} {m : ℕ} :
    (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool) → ((↥D₀ × Bool) ⊕ (Fin m × Bool)) × Bool
  | Sum.inl (b, ih, d) => (Sum.inl (b, ih), d)
  | Sum.inr (i, d) => (Sum.inr (i, d), d)

private def isExtNode {D₀ : GaussDiagram 1} {m : ℕ} :
    ((↥D₀ × Bool) ⊕ (Fin m × Bool)) × Bool → Bool
  | (Sum.inl _, _) => true
  | (Sum.inr (_, d₁), d₂) => d₁ == d₂

private def extOut {D₀ : GaussDiagram 1} {m : ℕ} :
    ((↥D₀ × Bool) ⊕ (Fin m × Bool)) × Bool → (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)
  | (Sum.inl (b, ih), d) => Sum.inl (b, ih, d)
  | (Sum.inr (i, d), _) => Sum.inr (i, d)

private lemma extStep_isExtNode_false {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (z : ((↥D₀ × Bool) ⊕ (Fin m × Bool)) × Bool) (hz : isExtNode z = false) :
    isExtNode (extStep seg hD₀ hseg hdisj hav z) = false := by
  let L := (extPosSet D₀ m seg).sort (· ≤ ·)
  let e := extPosEquiv seg hD₀ hseg hdisj hav
  have hsort := (extPosSet D₀ m seg).pairwise_sort (· ≤ ·)
  have hnd := (extPosSet D₀ m seg).sort_nodup (· ≤ ·)
  have hno := ext_no_between seg hseg hdisj hav
  rcases z with ⟨p | ⟨i, d₁⟩, d₂⟩
  · simp [isExtNode] at hz
  · have hne : d₁ ≠ d₂ := by simpa [isExtNode] using hz
    cases d₁ <;> cases d₂
    · exact (hne rfl).elim
    · have ha : (seg i).1 ∈ L :=
        (Finset.mem_sort (· ≤ ·)).mpr (extNodePos_mem seg (Sum.inr (i, false)))
      have hb : (seg i).2 ∈ L :=
        (Finset.mem_sort (· ≤ ·)).mpr (extNodePos_mem seg (Sum.inr (i, true)))
      have hc := cycNext_eq_of_no_between hsort hnd ha hb (hseg i) (hno i)
      have hsymm : e.symm ⟨cycNext L (seg i).1, (Finset.mem_sort (· ≤ ·)).mp
          (cycNext_mem ha)⟩ = Sum.inr (i, true) := by
        apply e.injective; apply Subtype.ext
        rw [extPosEquiv_coe, extNodePos_symm]; exact hc
      change isExtNode (e.symm ⟨cycNext L (seg i).1, _⟩, false) = false
      rw [hsymm]; rfl
    · have ha : (seg i).1 ∈ L :=
        (Finset.mem_sort (· ≤ ·)).mpr (extNodePos_mem seg (Sum.inr (i, false)))
      have hb : (seg i).2 ∈ L :=
        (Finset.mem_sort (· ≤ ·)).mpr (extNodePos_mem seg (Sum.inr (i, true)))
      have hc := cycPrev_eq_of_no_between hsort hnd ha hb (hseg i) (hno i)
      have hsymm : e.symm ⟨cycPrev L (seg i).2, (Finset.mem_sort (· ≤ ·)).mp
          (cycPrev_mem hb)⟩ = Sum.inr (i, false) := by
        apply e.injective; apply Subtype.ext
        rw [extPosEquiv_coe, extNodePos_symm]; exact hc
      change isExtNode (e.symm ⟨cycPrev L (seg i).2, _⟩, true) = false
      rw [hsymm]; rfl
    · exact (hne rfl).elim

private lemma extStep_isExtNode_true {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (z : ((↥D₀ × Bool) ⊕ (Fin m × Bool)) × Bool) (hz : isExtNode z = true) :
    isExtNode (extStep seg hD₀ hseg hdisj hav z) = true := by
  by_contra hfalse
  have hf : isExtNode (extStep seg hD₀ hseg hdisj hav z) = false := by
    cases h : isExtNode (extStep seg hD₀ hseg hdisj hav z) <;> simp_all
  have hf2 := extStep_isExtNode_false seg hD₀ hseg hdisj hav _ hf
  rw [extStep_involutive seg hD₀ hseg hdisj hav z, hz] at hf2
  cases hf2

private lemma extIn_extOut {D₀ : GaussDiagram 1} {m : ℕ}
    {z : ((↥D₀ × Bool) ⊕ (Fin m × Bool)) × Bool} (hz : isExtNode z = true) :
    extIn (extOut z) = z := by
  rcases z with ⟨⟨b, ih⟩ | ⟨i, d₁⟩, d₂⟩
  · rfl
  · simp only [isExtNode, beq_iff_eq] at hz
    subst hz; rfl

private lemma extOut_extIn {D₀ : GaussDiagram 1} {m : ℕ}
    (v : (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)) :
    extOut (extIn v) = v := by
  rcases v with ⟨b, ih, d⟩ | ⟨i, d⟩ <;> rfl

private lemma isExtNode_extIn {D₀ : GaussDiagram 1} {m : ℕ}
    (v : (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)) :
    isExtNode (extIn v) = true := by
  rcases v with ⟨_, _, _⟩ | ⟨_, _⟩ <;> simp [extIn, isExtNode]

private noncomputable def extBetaFun {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (v : (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)) : (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool) :=
  extOut (extStep seg hD₀ hseg hdisj hav (extIn v))

private lemma extBetaFun_involutive {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (v : (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)) :
    extBetaFun seg hD₀ hseg hdisj hav (extBetaFun seg hD₀ hseg hdisj hav v) = v := by
  dsimp only [extBetaFun]
  have hz := extStep_isExtNode_true seg hD₀ hseg hdisj hav _ (isExtNode_extIn v)
  rw [extIn_extOut hz, extStep_involutive, extOut_extIn]

/-- Exterior tangle arc involution `β_ext` on `(↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)`. -/
noncomputable def extBeta {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2) :
    Equiv.Perm ((↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)) where
  toFun := extBetaFun seg hD₀ hseg hdisj hav
  invFun := extBetaFun seg hD₀ hseg hdisj hav
  left_inv := extBetaFun_involutive seg hD₀ hseg hdisj hav
  right_inv := extBetaFun_involutive seg hD₀ hseg hdisj hav

/-- `extBeta` is an involution. -/
lemma extBeta_involutive {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (v : (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)) :
    extBeta seg hD₀ hseg hdisj hav (extBeta seg hD₀ hseg hdisj hav v) = v :=
  (extBeta seg hD₀ hseg hdisj hav).left_inv v

private lemma extBeta_eq_of_extStep {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (v : (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)) (d : Bool) (tgt : ℕ)
    (htgt : tgt ∈ extPosSet D₀ m seg)
    (hst : extStep seg hD₀ hseg hdisj hav (extIn v) =
      ((extPosEquiv seg hD₀ hseg hdisj hav).symm ⟨tgt, htgt⟩, !d)) :
    extBeta seg hD₀ hseg hdisj hav v =
      match (extPosEquiv seg hD₀ hseg hdisj hav).symm ⟨tgt, htgt⟩ with
      | Sum.inl p' => Sum.inl (p'.1, p'.2, !d)
      | Sum.inr b => Sum.inr b := by
  have hin : extIn (extBeta seg hD₀ hseg hdisj hav v) =
      extStep seg hD₀ hseg hdisj hav (extIn v) :=
    extIn_extOut (extStep_isExtNode_true seg hD₀ hseg hdisj hav _ (isExtNode_extIn v))
  rw [hst] at hin
  have hout := congrArg extOut hin
  rw [extOut_extIn] at hout
  cases hq : (extPosEquiv seg hD₀ hseg hdisj hav).symm ⟨tgt, htgt⟩ <;>
    rw [hq] at hout <;> exact hout

/-- Branch formula for `extBeta` on an interior crossing half-endpoint node `Sum.inl (a, ih, d)`. -/
lemma extBeta_inl {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (a : ↥D₀) (ih d : Bool) :
    let L := (extPosSet D₀ m seg).sort (· ≤ ·)
    let p := endptPos (a.1, ih)
    let tgt := if d then cycNext L p else cycPrev L p
    let htgt : tgt ∈ L := by
      have hp : p ∈ L := (Finset.mem_sort (· ≤ ·)).mpr (extNodePos_mem seg (Sum.inl (a, ih)))
      cases d <;> [exact cycPrev_mem hp; exact cycNext_mem hp]
    extBeta seg hD₀ hseg hdisj hav (Sum.inl (a, ih, d)) =
      match (extPosEquiv seg hD₀ hseg hdisj hav).symm ⟨tgt, (Finset.mem_sort (· ≤ ·)).mp htgt⟩ with
      | Sum.inl p' => Sum.inl (p'.1, p'.2, !d)
      | Sum.inr b => Sum.inr b := by
  intro L p tgt htgt
  refine extBeta_eq_of_extStep seg hD₀ hseg hdisj hav (Sum.inl (a, ih, d)) d tgt
    ((Finset.mem_sort (· ≤ ·)).mp htgt) ?_
  cases d <;> rfl

/-- Branch formula for `extBeta` on a boundary segment node `Sum.inr (i, d)`. -/
lemma extBeta_inr {D₀ : GaussDiagram 1} {m : ℕ} (seg : Fin m → ℕ × ℕ)
    (hD₀ : D₀.IsWellFormed) (hseg : ∀ i : Fin m, (seg i).1 < (seg i).2)
    (hdisj : ∀ i j : Fin m, i ≠ j → DisjointSegments (seg i).1 (seg i).2 (seg j).1 (seg j).2)
    (hav : ∀ b ∈ D₀, ∀ i : Fin m, AvoidsSegment b 0 (seg i).1 (seg i).2)
    (i : Fin m) (d : Bool) :
    let L := (extPosSet D₀ m seg).sort (· ≤ ·)
    let tgt := if d then cycNext L (seg i).2 else cycPrev L (seg i).1
    let htgt : tgt ∈ L := by
      have hp : extNodePos (D₀ := D₀) seg (Sum.inr (i, d)) ∈ L :=
        (Finset.mem_sort (· ≤ ·)).mpr (extNodePos_mem seg (Sum.inr (i, d)))
      cases d <;> [exact cycPrev_mem hp; exact cycNext_mem hp]
    extBeta seg hD₀ hseg hdisj hav (Sum.inr (i, d)) =
      match (extPosEquiv seg hD₀ hseg hdisj hav).symm ⟨tgt, (Finset.mem_sort (· ≤ ·)).mp htgt⟩ with
      | Sum.inl p' => Sum.inl (p'.1, p'.2, !d)
      | Sum.inr b => Sum.inr b := by
  intro L tgt htgt
  refine extBeta_eq_of_extStep seg hD₀ hseg hdisj hav (Sum.inr (i, d)) d tgt
    ((Finset.mem_sort (· ≤ ·)).mp htgt) ?_
  cases d <;> rfl

/-- Exterior tangle smoothing involution `α_ext` on `((↥D₀ × Bool × Bool) ⊕ B) ⊕ B`. -/
def extAlpha (D₀ : GaussDiagram 1) (m : ℕ) (σ₀ : D₀ → Bool) :
    Equiv.Perm (((↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)) ⊕ (Fin m × Bool)) where
  toFun
    | Sum.inl (Sum.inl v) => Sum.inl (Sum.inl (diagramAlpha D₀ σ₀ v))
    | Sum.inl (Sum.inr b) => Sum.inr b
    | Sum.inr b => Sum.inl (Sum.inr b)
  invFun
    | Sum.inl (Sum.inl v) => Sum.inl (Sum.inl (diagramAlpha D₀ σ₀ v))
    | Sum.inl (Sum.inr b) => Sum.inr b
    | Sum.inr b => Sum.inl (Sum.inr b)
  left_inv := by
    rintro ((v | b) | b)
    · exact congrArg (Sum.inl ∘ Sum.inl) (diagramAlpha_involutive D₀ σ₀ v)
    · rfl
    · rfl
  right_inv := by
    rintro ((v | b) | b)
    · exact congrArg (Sum.inl ∘ Sum.inl) (diagramAlpha_involutive D₀ σ₀ v)
    · rfl
    · rfl

/-- Evaluation of `extAlpha` on an interior crossing node `Sum.inl (Sum.inl v)`. -/
@[simp]
lemma extAlpha_inl_inl (D₀ : GaussDiagram 1) (m : ℕ) (σ₀ : D₀ → Bool) (v : ↥D₀ × Bool × Bool) :
    extAlpha D₀ m σ₀ (Sum.inl (Sum.inl v)) = Sum.inl (Sum.inl (diagramAlpha D₀ σ₀ v)) := by
  unfold extAlpha; rfl

/-- Evaluation of `extAlpha` on an inner boundary node `Sum.inl (Sum.inr b)`. -/
@[simp]
lemma extAlpha_inl_inr (D₀ : GaussDiagram 1) (m : ℕ) (σ₀ : D₀ → Bool) (b : Fin m × Bool) :
    extAlpha D₀ m σ₀ (Sum.inl (Sum.inr b)) = Sum.inr b := by
  unfold extAlpha; rfl

/-- Evaluation of `extAlpha` on an outer boundary node `Sum.inr b`. -/
@[simp]
lemma extAlpha_inr (D₀ : GaussDiagram 1) (m : ℕ) (σ₀ : D₀ → Bool) (b : Fin m × Bool) :
    extAlpha D₀ m σ₀ (Sum.inr b) = Sum.inl (Sum.inr b) := by
  unfold extAlpha; rfl

/-- `extAlpha` is an involution. -/
lemma extAlpha_involutive (D₀ : GaussDiagram 1) (m : ℕ) (σ₀ : D₀ → Bool)
    (z : ((↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)) ⊕ (Fin m × Bool)) :
    extAlpha D₀ m σ₀ (extAlpha D₀ m σ₀ z) = z :=
  (extAlpha D₀ m σ₀).left_inv z

/-- Exterior tangle vertex weight on `(↥D₀ × Bool × Bool) ⊕ (Fin m × Bool)`. -/
def extWeight (D₀ : GaussDiagram 1) (m : ℕ) (σ₀ : D₀ → Bool) :
    (↥D₀ × Bool × Bool) ⊕ (Fin m × Bool) → ℤ
  | Sum.inl v => diagramWeight D₀ σ₀ v
  | Sum.inr _ => 0

/-- Weight of `extWeight` on an interior crossing node `Sum.inl v`. -/
@[simp]
lemma extWeight_inl (D₀ : GaussDiagram 1) (m : ℕ) (σ₀ : D₀ → Bool) (v : ↥D₀ × Bool × Bool) :
    extWeight D₀ m σ₀ (Sum.inl v) = diagramWeight D₀ σ₀ v := by rfl

/-- Weight of `extWeight` on a boundary segment node `Sum.inr b`. -/
@[simp]
lemma extWeight_inr (D₀ : GaussDiagram 1) (m : ℕ) (σ₀ : D₀ → Bool) (b : Fin m × Bool) :
    extWeight D₀ m σ₀ (Sum.inr b) = 0 := by rfl

/-- Trivial empty-tangle involution on `Empty ⊕ (Fin m × Bool)` pairing `(i, false) ↔ (i, true)`. -/
def emptyTangleAlpha (m : ℕ) : Equiv.Perm (Empty ⊕ (Fin m × Bool)) where
  toFun
    | Sum.inl e => e.elim
    | Sum.inr (i, d) => Sum.inr (i, !d)
  invFun
    | Sum.inl e => e.elim
    | Sum.inr (i, d) => Sum.inr (i, !d)
  left_inv := by
    rintro (e | ⟨i, d⟩)
    · exact e.elim
    · cases d <;> rfl
  right_inv := by
    rintro (e | ⟨i, d⟩)
    · exact e.elim
    · cases d <;> rfl

/-- `emptyTangleAlpha m` is an involution. -/
lemma emptyTangleAlpha_involutive (m : ℕ) (z : Empty ⊕ (Fin m × Bool)) :
    emptyTangleAlpha m (emptyTangleAlpha m z) = z :=
  (emptyTangleAlpha m).left_inv z

/-- Evaluation of `emptyTangleAlpha m` on a boundary endpoint `Sum.inr (i, d)`. -/
@[simp]
lemma emptyTangleAlpha_inr (m : ℕ) (i : Fin m) (d : Bool) :
    emptyTangleAlpha m (Sum.inr (i, d)) = Sum.inr (i, !d) := by
  unfold emptyTangleAlpha; rfl

/-- The interior closed-loop factor `closedPart` of the empty local tangle equals `1`. -/
lemma closedPart_emptyTangle (m : ℕ) :
    closedPart (emptyTangleAlpha m) (1 : Equiv.Perm Empty) (0 : Empty → ℤ) = 1 := by
  apply closedPart_eq_one_of_forall_bdry
  rintro ⟨e⟩

private def emptyStepFun (m : ℕ) : Empty ⊕ (Fin m × Bool) → Empty ⊕ (Fin m × Bool)
  | Sum.inl e => e.elim
  | Sum.inr (i, d) => Sum.inr (i, !d)

private lemma emptyTangle_spec (m : ℕ) (i : Fin m) (d : Bool) :
    retBdry (emptyTangleAlpha m) (1 : Equiv.Perm Empty)
        (emptyTangleAlpha_involutive m) (fun e ↦ e.elim) (i, d) = (i, !d) ∧
      bdryWeight (emptyTangleAlpha m) (1 : Equiv.Perm Empty) (0 : Empty → ℤ) (i, d) = 0 := by
  refine retBdry_bdryWeight_of_spec (emptyTangleAlpha_involutive m) (fun e ↦ e.elim)
    (0 : Empty → ℤ) (step := emptyStepFun m) (fun z ↦ ?_) (i, d) (i, !d)
    (k := 1) le_rfl (by simp) rfl
  rw [retStep_def]
  rcases z with e | ⟨_, _⟩
  · exact e.elim
  · rfl

/-- The return boundary map of the empty local tangle flips `(b.1, b.2)` to `(b.1, !b.2)`. -/
lemma retBdry_emptyTangle (m : ℕ) (b : Fin m × Bool) :
    retBdry (emptyTangleAlpha m) (1 : Equiv.Perm Empty)
      (emptyTangleAlpha_involutive m) (fun e ↦ e.elim) b = (b.1, !b.2) :=
  (emptyTangle_spec m b.1 b.2).1

/-- The accumulated boundary weight of the empty local tangle vanishes identically. -/
lemma bdryWeight_emptyTangle (m : ℕ) (b : Fin m × Bool) :
    bdryWeight (emptyTangleAlpha m) (1 : Equiv.Perm Empty) (0 : Empty → ℤ) b = 0 :=
  (emptyTangle_spec m b.1 b.2).2

end ExteriorTangle

end PaperLib.KnotTheory.Virtual
