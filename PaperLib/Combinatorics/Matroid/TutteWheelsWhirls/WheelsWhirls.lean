/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Matroid.Fan

import PaperLib.Combinatorics.Matroid.TutteWheelsWhirls.ClosedRing
import PaperLib.Combinatorics.Matroid.TutteWheelsWhirls.WhirlRepresentation

/-!
# Tutte's Wheels-and-Whirls Theorem

This module proves **Tutte's Wheels-and-Whirls Theorem** (Tutte 1966; Oxley, Theorem 8.8.4) via
maximum-length alternating fan orderings and supplies non-vacuity and sharpness witnesses for
the theorem and its accompanying representability characterization:

1. **Triangle-first fan orderings (`PaperLib.Matroid.IsTriangleFirstFanOrdering`)**:
   refinement of `PaperLib.Matroid.IsFanOrdering` where even-indexed consecutive triples are
   triangles and odd-indexed consecutive triples are triads.
2. **Parity exclusion and right-end closure of maximum-length fan orderings
   (`PaperLib.Matroid.even_length_of_max_fanOrdering`,
   `PaperLib.Matroid.max_even_fanOrdering_wrap_or_wheel_three`)**:
   in a finite `3`-connected matroid `M` on at least `4` elements having no `3`-connected
   single-element deletion or contraction, any maximum-length triangle-first fan ordering
   `L = (f_0, ..., f_{k-1})` (`k ≥ 4`) has even length `k ≥ 6`, and either `{f_{k-2}, f_{k-1}, f_0}`
   is a triangle or `k = 6` and `M ≅ 𝒲_3`.
3. **Tutte's Wheels-and-Whirls Theorem (`PaperLib.Matroid.tutte_wheels_and_whirls_iff`,
   `PaperLib.Matroid.tutte_wheels_and_whirls`)**:
   a finite `3`-connected matroid `M` with `4 ≤ M.E.ncard` has no `3`-connected single-element
   deletion or contraction if and only if `M` is isomorphic to a wheel `𝒲_r` or a whirl `𝒲^r`
   of rank `r ≥ 3`; equivalently, every finite `3`-connected matroid on at least `4` elements that
   is neither a wheel nor a whirl admits an element `e ∈ M.E` such that `M ＼ {e}` or `M ／ {e}`
   is `3`-connected.
4. **Non-vacuity and boundary sharpness**:
   `unif_three_six_threeConnected`, `unif_three_six_not_isWheel`, `unif_three_six_not_isWhirl`,
   `unif_three_six_delete_threeConnected`, and
   `whirlMatroid_two_delete_and_contract_threeConnected`.

## References

- W. T. Tutte, *Connectivity in Matroids*, Canad. J. Math. **18** (1966), 1301–1324,
  `doi:10.4153/cjm-1966-129-2`.
- R. E. Bixby, *A simple theorem on 3-connectivity*, Linear Algebra Appl. **45** (1982), 123–126,
  `doi:10.1016/0024-3795(82)90214-2`.
- J. G. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011, Theorem 8.8.4,
  `doi:10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open Set Function

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Triangle-First Fan Orderings -/

section TriangleFirstFans

variable {α : Type*} {M : Matroid α} {L : List α}

/-- A duplicate-free list `L` in `M.E` of length at least `2` is a *triangle-first fan ordering*
of `M` if every consecutive triple `{L[i], L[i + 1], L[i + 2]}` (`i + 2 < L.length`) is a triangle
of `M` for even `i` and a triad of `M` for odd `i`. -/
@[expose] def IsTriangleFirstFanOrdering (M : Matroid α) (L : List α) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, x ∈ M.E) ∧ 2 ≤ L.length ∧
    ∀ (i : ℕ) (_ : i + 2 < L.length),
      if Even i then isTriangle M {L[i], L[i + 1], L[i + 2]}
      else isTriad M {L[i], L[i + 1], L[i + 2]}

/-- Unfolded characterization of `PaperLib.Matroid.IsTriangleFirstFanOrdering`. -/
theorem isTriangleFirstFanOrdering_def (M : Matroid α) (L : List α) :
    IsTriangleFirstFanOrdering M L ↔
      L.Nodup ∧ (∀ x ∈ L, x ∈ M.E) ∧ 2 ≤ L.length ∧
        ∀ (i : ℕ) (_ : i + 2 < L.length),
          if Even i then isTriangle M {L[i], L[i + 1], L[i + 2]}
          else isTriad M {L[i], L[i + 1], L[i + 2]} :=
  Iff.rfl

/-- Every triangle-first fan ordering is a fan ordering. -/
lemma IsTriangleFirstFanOrdering.isFanOrdering (h : IsTriangleFirstFanOrdering M L) :
    IsFanOrdering M L :=
  ⟨h.1, h.2.1, h.2.2.1, Or.inl h.2.2.2⟩

private lemma IsTriangleFirstFanOrdering.isTriangle_of_even (h : IsTriangleFirstFanOrdering M L)
    (i : ℕ) (hi : i + 2 < L.length) (hev : Even i) :
    isTriangle M {L[i], L[i + 1], L[i + 2]} := by
  have hstep := h.2.2.2 i hi
  simp only [hev, ↓reduceIte] at hstep
  exact hstep

private lemma IsTriangleFirstFanOrdering.isTriad_of_not_even (h : IsTriangleFirstFanOrdering M L)
    (i : ℕ) (hi : i + 2 < L.length) (hodd : ¬ Even i) :
    isTriad M {L[i], L[i + 1], L[i + 2]} := by
  have hstep := h.2.2.2 i hi
  simp only [hodd, ↓reduceIte] at hstep
  exact hstep

private lemma nodup_getElem_ne {L : List α} (hnd : L.Nodup) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hne : i ≠ j) :
    L[i] ≠ L[j] :=
  fun h ↦ hne ((List.Nodup.getElem_inj_iff hnd).mp h)

private lemma ncard_triple_of_ne {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set α).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

private lemma triple_inter_singleton {a b c u v : α}
    (hbu : b ≠ u) (hbv : b ≠ v) (hcu : c ≠ u) (hcv : c ≠ v) :
    ({a, b, c} : Set α) ∩ {a, u, v} = {a} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, h1 | h2 | h3⟩
    · exact h1
    · rfl
    · rfl
    · exact h1
    · exact (hbu h2).elim
    · exact (hbv h3).elim
    · exact h1
    · exact (hcu h2).elim
    · exact (hcv h3).elim
  · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩

private lemma triple_ne_and_inter_ncard_two {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hcd : c ≠ d) :
    ({a, b, c} : Set α) ≠ {a, b, d} ∧ (({a, b, c} : Set α) ∩ {a, b, d}).ncard = 2 := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · have hmem : c ∈ ({a, b, d} : Set α) := by rw [← hEq]; simp
    rcases hmem with rfl | rfl | rfl
    · exact hac rfl
    · exact hbc rfl
    · exact hcd rfl
  · have hinter : ({a, b, c} : Set α) ∩ {a, b, d} = {a, b} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, h1 | h2 | h3⟩
        · exact Or.inl h1
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr h2
        · exact Or.inr rfl
        · exact Or.inl h1
        · exact Or.inr h2
        · exact (hcd h3).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
    rw [hinter, Set.ncard_pair hab]

private lemma tutteConn_add_ncard_eq_local [M.Finite] {X : Set α} (hXE : X ⊆ M.E) :
    M.tutteConn X + X.ncard = M.rk X + M✶.rk X := by
  have h1 := M.tutteConn_add_rank X
  have h2 := dual_rk_add_rank (M := M) hXE
  have h3 := ncard_add_ncard_compl (M := M) hXE
  omega

private lemma mem_closure_pair_of_isCircuit_triple_local {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hC : M.IsCircuit {a, b, c}) :
    a ∈ M.closure {b, c} := by
  have hmem := hC.mem_closure_sdiff_singleton_of_mem (by simp : a ∈ ({a, b, c} : Set α))
  have hsdiff : ({a, b, c} : Set α) \ {a} = {b, c} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), hac.symm⟩
  rwa [hsdiff] at hmem

private lemma isTriangleFirstFanOrdering_concat {x : α}
    (hL : IsTriangleFirstFanOrdering M L) (hxE : x ∈ M.E) (hxL : x ∉ L)
    (hlast : if Even (L.length - 2) then
        isTriangle M {L[L.length - 2]'(by have := hL.2.2.1; omega),
          L[L.length - 1]'(by have := hL.2.2.1; omega), x}
      else
        isTriad M {L[L.length - 2]'(by have := hL.2.2.1; omega),
          L[L.length - 1]'(by have := hL.2.2.1; omega), x}) :
    IsTriangleFirstFanOrdering M (L ++ [x]) := by
  have h2 : 2 ≤ L.length := hL.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨hL.1, List.nodup_singleton x, fun a ha b hb ↦ by
      rw [List.mem_singleton] at hb; subst hb; intro hEq; exact hxL (hEq ▸ ha)⟩
  · intro y hy
    rcases List.mem_append.mp hy with hyL | hyx
    · exact hL.2.1 y hyL
    · rw [List.mem_singleton] at hyx; exact hyx ▸ hxE
  · simp only [List.length_append, List.length_singleton]; omega
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i + 2 < L.length
    · have h0 : (L ++ [x])[i] = L[i] := List.getElem_append_left (by omega)
      have h1 : (L ++ [x])[i + 1] = L[i + 1] := List.getElem_append_left (by omega)
      have h2' : (L ++ [x])[i + 2] = L[i + 2] := List.getElem_append_left (by omega)
      simpa only [h0, h1, h2'] using hL.2.2.2 i hlt
    · have hiEq : i = L.length - 2 := by omega
      subst hiEq
      have h0 : (L ++ [x])[L.length - 2] = L[L.length - 2] :=
        List.getElem_append_left (by omega)
      have h1 : (L ++ [x])[L.length - 2 + 1] = L[L.length - 1] := by
        rw [List.getElem_append_left (by omega)]; congr 1; omega
      have h2' : (L ++ [x])[L.length - 2 + 2] = x := by
        rw [List.getElem_append_right (by omega)]
        have hidx : L.length - 2 + 2 - L.length = 0 := by omega
        simp [hidx]
      simpa only [h0, h1, h2'] using hlast

private lemma set_mem_list_finite_local (L : List α) : ({x | x ∈ L} : Set α).Finite := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have hEq : ({x | x ∈ a :: t} : Set α) = insert a {x | x ∈ t} := by
      ext x; simp [List.mem_cons]
    rw [hEq]; exact ih.insert a

private lemma set_mem_list_ncard_eq_length_local :
    ∀ {L : List α}, L.Nodup → ({x | x ∈ L} : Set α).ncard = L.length
  | [], _ => by simp
  | a :: t, hnd => by
    obtain ⟨hat, ht⟩ := List.nodup_cons.mp hnd
    have hEq : ({x | x ∈ a :: t} : Set α) = insert a {x | x ∈ t} := by
      ext x; simp [List.mem_cons]
    rw [hEq, Set.ncard_insert_of_notMem (by simpa using hat) (set_mem_list_finite_local t),
      set_mem_list_ncard_eq_length_local ht, List.length_cons]

private lemma isFanOrdering_length_le_ncard [M.Finite] (hL : IsFanOrdering M L) :
    L.length ≤ M.E.ncard := by
  rw [← set_mem_list_ncard_eq_length_local hL.nodup]
  exact Set.ncard_le_ncard (fun _ hx ↦ hL.mem_ground hx) M.ground_finite

private lemma isTriangleFirstFanOrdering_reverse_dual_of_even
    (hL : IsTriangleFirstFanOrdering M L) (hev : Even L.length) :
    IsTriangleFirstFanOrdering M✶ L.reverse := by
  refine ⟨List.nodup_reverse.mpr hL.1, fun x hx ↦ hL.2.1 x (List.mem_reverse.mp hx),
    by simpa using hL.2.2.1, ?_⟩
  intro i hi
  rw [List.length_reverse] at hi
  let j : ℕ := L.length - 3 - i
  have hj : j + 2 < L.length := by omega
  have htriple : ({L.reverse[i], L.reverse[i + 1], L.reverse[i + 2]} : Set α) =
      {L[j], L[j + 1], L[j + 2]} := by
    have h0 : L.reverse[i] = L[j + 2] := by rw [List.getElem_reverse]; congr 1; omega
    have h1 : L.reverse[i + 1] = L[j + 1] := by rw [List.getElem_reverse]; congr 1; omega
    have h2 : L.reverse[i + 2] = L[j] := by rw [List.getElem_reverse]; congr 1; omega
    rw [h0, h1, h2]
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [htriple]
  obtain ⟨m, hm⟩ := hev
  by_cases hi_ev : Even i
  · obtain ⟨r, hr⟩ := hi_ev
    have hj_odd : ¬ Even j := fun ⟨s, hs⟩ ↦ by omega
    simp only [show Even i from ⟨r, hr⟩, ↓reduceIte, isTriangle_dual_iff]
    exact hL.isTriad_of_not_even j hj hj_odd
  · have hj_ev : Even j := by
      have hi_mod : i % 2 = 1 := by by_contra h0; exact hi_ev ⟨i / 2, by omega⟩
      exact ⟨(L.length - 3 - i) / 2, by omega⟩
    simp only [hi_ev, ↓reduceIte, isTriad_dual_iff]
    exact hL.isTriangle_of_even j hj hj_ev

private lemma simple_of_threeConnected [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard) : M.Simple :=
  ⟨fun I hIE hI2 ↦ by
    by_contra hnot
    obtain ⟨C, hCI, hC⟩ := (show M.Dep I from ⟨hnot, hIE⟩).exists_isCircuit_subset
    have hC3 : 3 ≤ C.ncard := h3.three_le_ncard_isCircuit h4 hC
    have hIfin : I.Finite := M.ground_finite.subset hIE
    have hCIle : C.ncard ≤ I.ncard := Set.ncard_le_ncard hCI hIfin
    have hIcard2 : I.ncard ≤ 2 := by
      have hEq : (I.ncard : ℕ∞) = I.encard := hIfin.cast_ncard_eq
      have : (I.ncard : ℕ∞) ≤ (2 : ℕ) := by simpa using hEq.le.trans hI2
      exact_mod_cast this
    omega⟩

end TriangleFirstFans

/-! ### 2. Parity Exclusion and Right-End Closure of Maximum-Length Fan Orderings -/

section MaxFanOrderings

variable {α : Type*} {M : Matroid α}

private lemma max_fanOrdering_not_length_five [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard)
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected)
    {L : List α} (hL : IsTriangleFirstFanOrdering M L) (hkEq : L.length = 5)
    (hmax : ∀ L', IsFanOrdering M L' → L'.length ≤ L.length)
    (hD' : isTriad M {L[2]'(by omega), L[4]'(by omega), L[0]'(by omega)}) : False := by
  obtain ⟨hrk3, hcrk3, hE6⟩ := three_le_rank_and_corank_of_no_threeConnected_minor h3 h4 hno
  have h5 : 5 ≤ M.E.ncard := by omega
  have hnd : L.Nodup := hL.1
  have hT0 : isTriangle M {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} :=
    hL.isTriangle_of_even 0 (by omega) ⟨0, rfl⟩
  have hD1' : isTriad M {L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)} :=
    hL.isTriad_of_not_even 1 (by omega) (by decide)
  have hT2 : isTriangle M {L[2]'(by omega), L[3]'(by omega), L[4]'(by omega)} :=
    hL.isTriangle_of_even 2 (by omega) ⟨1, rfl⟩
  let F : Set α := {y | y ∈ L}
  have hFE : F ⊆ M.E := fun _ hy ↦ hL.2.1 _ hy
  have hFcard : F.ncard = 5 := by rw [set_mem_list_ncard_eq_length_local hnd, hkEq]
  have hF_eq_T : F = ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Set α) ∪
      {L[2]'(by omega), L[3]'(by omega), L[4]'(by omega)} := by
    ext z
    simp only [F, Set.mem_ofPred_eq, List.mem_iff_getElem, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hi5 with rfl | rfl | rfl | rfl | rfl <;> tauto
    · rintro ((rfl | rfl | rfl) | (rfl | rfl | rfl))
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
  have hT_inter : ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Set α) ∩
      {L[2]'(by omega), L[3]'(by omega), L[4]'(by omega)} = {L[2]'(by omega)} := by
    have h1 : ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Set α) =
        {L[2]'(by omega), L[0]'(by omega), L[1]'(by omega)} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [h1]
    exact triple_inter_singleton (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
  have hF_eq_D : F = ({L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)} : Set α) ∪
      {L[2]'(by omega), L[4]'(by omega), L[0]'(by omega)} := by
    rw [hF_eq_T]; ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hD_inter : ({L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)} : Set α) ∩
      {L[2]'(by omega), L[4]'(by omega), L[0]'(by omega)} = {L[2]'(by omega)} := by
    have h1 : ({L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)} : Set α) =
        {L[2]'(by omega), L[1]'(by omega), L[3]'(by omega)} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [h1]
    exact triple_inter_singleton (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
  have hf2_rk : M.rk {L[2]'(by omega)} = 1 := by
    have hnl : M.IsNonloop (L[2]'(by omega)) :=
      (not_isLoop_iff (hL.2.1 _ (List.getElem_mem (by omega)))).mp (h3.not_isLoop h4)
    simpa using (indep_singleton.mpr hnl).rk_eq_ncard
  have hf2_drk : M✶.rk {L[2]'(by omega)} = 1 := by
    have hnl : M✶.IsNonloop (L[2]'(by omega)) :=
      (not_isLoop_iff (M := M✶) (show L[2]'(by omega) ∈ M✶.E from
        hL.2.1 _ (List.getElem_mem (by omega)))).mp
        (h3.dual.not_isLoop (by simpa using h4))
    simpa using (indep_singleton.mpr hnl).rk_eq_ncard
  have hrkF : M.rk F ≤ 3 := by
    have hsub := M.rk_submod {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)}
      {L[2]'(by omega), L[3]'(by omega), L[4]'(by omega)}
    have h1 := isCircuit_rk_add_one hT0.1; have h2 := isCircuit_rk_add_one hT2.1
    rw [hT0.2] at h1; rw [hT2.2] at h2; rw [← hF_eq_T, hT_inter, hf2_rk] at hsub; omega
  have hdrkF : M✶.rk F ≤ 3 := by
    have hsub := M✶.rk_submod {L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)}
      {L[2]'(by omega), L[4]'(by omega), L[0]'(by omega)}
    have h1 := isCircuit_rk_add_one (isCocircuit_def.mp hD1'.1)
    have h2 := isCircuit_rk_add_one (isCocircuit_def.mp hD'.1)
    rw [hD1'.2] at h1; rw [hD'.2] at h2; rw [← hF_eq_D, hD_inter, hf2_drk] at hsub; omega
  have hlamF : M.tutteConn F ≤ 1 := by have := tutteConn_add_ncard_eq_local hFE; omega
  have hcompl_le : (M.E \ F).ncard ≤ 1 := by
    by_contra hgt; exact (h3 F).2 ⟨by omega, hFE, by omega, by omega, by omega⟩
  have hsum_card := ncard_add_ncard_compl hFE
  have hcompl1 : (M.E \ F).ncard = 1 := by omega
  have hEcard6 : M.E.ncard = 6 := by omega
  have hMrank3 : M.rank = 3 := by have := M.rank_add_dual_rank; omega
  obtain ⟨f5, hf5_eq⟩ := Set.ncard_eq_one.mp hcompl1
  have hf5_mem : f5 ∈ M.E \ F := by rw [hf5_eq]; exact Set.mem_singleton f5
  have hf5E : f5 ∈ M.E := hf5_mem.1
  have hf5_notL : f5 ∉ L := hf5_mem.2
  have hT0_flat : M.IsFlat {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} := by
    rw [Matroid.isFlat_iff_closure_eq]
    refine Set.Subset.antisymm ?_ (M.subset_closure _ hT0.1.subset_ground)
    intro y hy; by_contra hy_not
    have hyE : y ∈ M.E := M.closure_subset_ground _ hy
    have hcard4 : (insert y ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Set α)).ncard =
        4 := by
      rw [Set.ncard_insert_of_notMem hy_not (M.ground_finite.subset hT0.1.subset_ground), hT0.2]
    have hrk2 : M.rk (insert y ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Set α)) ≤
        2 := by
      have heq := (mem_closure_iff_rk_insert_eq (M.isRkFinite_set _) hyE).mp hy
      have h1 := isCircuit_rk_add_one hT0.1; rw [hT0.2] at h1; omega
    exact not_four_elem_rk_le_two_of_no_threeConnected_minor h3 h5 hno
      (Set.insert_subset hyE hT0.1.subset_ground) hcard4 hrk2
  have hT0_rk : M.rk {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} = 2 := by
    have h1 := isCircuit_rk_add_one hT0.1; rw [hT0.2] at h1; omega
  have hcompl_coc : M.IsCocircuit (M.E \ {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)}) :=
    (isHyperplane_iff_compl_isCocircuit.mp
      (isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hT0_flat, by omega⟩)).1
  have hcompl_eq :
      M.E \ {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} =
        {L[3]'(by omega), L[4]'(by omega), f5} := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzE, hznot⟩
      by_cases hzF : z ∈ F
      · rw [hF_eq_T] at hzF
        rcases hzF with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> tauto
      · have hz_sdiff : z ∈ M.E \ F := ⟨hzE, hzF⟩
        rw [hf5_eq, Set.mem_singleton_iff] at hz_sdiff; exact Or.inr (Or.inr hz_sdiff)
    · rintro (rfl | rfl | rfl)
      · refine ⟨hL.2.1 _ (List.getElem_mem (by omega)), fun h ↦ ?_⟩
        rcases h with h | h | h <;> exact nodup_getElem_ne hnd (by omega) (by omega) (by omega) h
      · refine ⟨hL.2.1 _ (List.getElem_mem (by omega)), fun h ↦ ?_⟩
        rcases h with h | h | h <;> exact nodup_getElem_ne hnd (by omega) (by omega) (by omega) h
      · refine ⟨hf5E, fun h ↦ ?_⟩
        rcases h with rfl | rfl | rfl <;> exact hf5_notL (List.getElem_mem (by omega))
  have hD_new : isTriad M {L[3]'(by omega), L[4]'(by omega), f5} :=
    ⟨hcompl_eq ▸ hcompl_coc, ncard_triple_of_ne
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (fun h ↦ hf5_notL (h ▸ List.getElem_mem (by omega)))
      (fun h ↦ hf5_notL (h ▸ List.getElem_mem (by omega)))⟩
  have hodd_last : ¬ Even (L.length - 2) := fun ⟨r, hr⟩ ↦ by omega
  have hL' : IsTriangleFirstFanOrdering M (L ++ [f5]) :=
    isTriangleFirstFanOrdering_concat hL hf5E hf5_notL (by
      simp only [hodd_last, ↓reduceIte]
      have h1 : L.length - 2 = 3 := by omega
      have h2 : L.length - 1 = 4 := by omega
      simpa only [h1, h2] using hD_new)
  have hle := hmax (L ++ [f5]) hL'.isFanOrdering
  simp only [List.length_append, List.length_singleton] at hle
  omega

/-- **Parity Exclusion for Maximum-Length Fan Orderings**: in a finite `3`-connected matroid `M`
with `4 ≤ M.E.ncard` and no `3`-connected single-element deletion or contraction, any
triangle-first fan ordering `L` of length `4 ≤ L.length` that maximizes length among all fan
orderings of `M` has even length. -/
theorem even_length_of_max_fanOrdering [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard)
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected)
    {L : List α} (hL : IsTriangleFirstFanOrdering M L) (h4L : 4 ≤ L.length)
    (hmax : ∀ L', IsFanOrdering M L' → L'.length ≤ L.length) :
    Even L.length := by
  by_contra hnotEven
  have hk_mod : L.length % 2 = 1 := by
    by_contra h0; exact hnotEven ⟨L.length / 2, by omega⟩
  have hk5 : 5 ≤ L.length := by omega
  obtain ⟨hrk3, hcrk3, hE6⟩ := three_le_rank_and_corank_of_no_threeConnected_minor h3 h4 hno
  have h5 : 5 ≤ M.E.ncard := by omega
  have hnd : L.Nodup := hL.1
  let k := L.length
  have hT_last : isTriangle M {L[k - 3]'(by omega), L[k - 2]'(by omega), L[k - 1]'(by omega)} := by
    have h := hL.isTriangle_of_even (k - 3) (by omega) ⟨(k - 3) / 2, by omega⟩
    have h1 : k - 3 + 1 = k - 2 := by omega
    have h2 : k - 3 + 2 = k - 1 := by omega
    simpa only [h1, h2] using h
  have hD_mid : isTriad M {L[k - 4]'(by omega), L[k - 3]'(by omega), L[k - 2]'(by omega)} := by
    have h := hL.isTriad_of_not_even (k - 4) (by omega) (fun ⟨r, hr⟩ ↦ by omega)
    have h1 : k - 4 + 1 = k - 3 := by omega
    have h2 : k - 4 + 2 = k - 2 := by omega
    simpa only [h1, h2] using h
  have hT_prev : isTriangle M {L[k - 5]'(by omega), L[k - 4]'(by omega), L[k - 3]'(by omega)} := by
    have h := hL.isTriangle_of_even (k - 5) (by omega) ⟨(k - 5) / 2, by omega⟩
    have h1 : k - 5 + 1 = k - 4 := by omega
    have h2 : k - 5 + 2 = k - 3 := by omega
    simpa only [h1, h2] using h
  have hC_last : M.IsCircuit {L[k - 1]'(by omega), L[k - 2]'(by omega), L[k - 3]'(by omega)} := by
    convert hT_last.1 using 1
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  obtain ⟨x, hxE, ⟨hxn1, hxn2, hxn3⟩, hDcases⟩ := h3.exists_triad_of_triangle h4
    (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
    (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
    (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
    hC_last
    (hno _ (hL.2.1 _ (List.getElem_mem (by omega)))).1
    (hno _ (hL.2.1 _ (List.getElem_mem (by omega)))).1
  rcases hDcases with hD1_coc | hD2_coc
  · -- Case 1: D = {L[k-2], L[k-1], x} is a triad
    have hD1 : isTriad M {x, L[k - 2]'(by omega), L[k - 1]'(by omega)} := by
      refine ⟨?_, ncard_triple_of_ne hxn2 hxn1
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))⟩
      convert hD1_coc using 1
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    by_cases hxL : x ∈ L
    · obtain ⟨j, hjlt, hLx⟩ := List.mem_iff_getElem.mp hxL
      have hj_le : j ≤ k - 4 := by
        by_contra hgt
        have hcases : j = k - 3 ∨ j = k - 2 ∨ j = k - 1 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact hxn3 hLx.symm
        · exact hxn2 hLx.symm
        · exact hxn1 hLx.symm
      rw [← hLx] at hD1
      by_cases hj_ev : Even j
      · have hj5 : j ≤ k - 5 := by obtain ⟨r, hr⟩ := hj_ev; omega
        have hTj : isTriangle M {L[j], L[j + 1]'(by omega), L[j + 2]'(by omega)} :=
          hL.isTriangle_of_even j (by omega) hj_ev
        have hinter := triple_inter_singleton
          (a := L[j]) (b := L[j + 1]'(by omega)) (c := L[j + 2]'(by omega))
          (u := L[k - 2]'(by omega)) (v := L[k - 1]'(by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        exact isTriangle_inter_isTriad_ne_singleton hTj hD1 L[j] hinter
      · have hj1 : 1 ≤ j := by by_contra h0; exact hj_ev ⟨0, by omega⟩
        have hTj : isTriangle M {L[j], L[j - 1]'(by omega), L[j + 1]'(by omega)} := by
          have hev' : Even (j - 1) := by
            have hmod : j % 2 = 1 := by by_contra h0; exact hj_ev ⟨j / 2, by omega⟩
            exact ⟨(j - 1) / 2, by omega⟩
          have htri := hL.isTriangle_of_even (j - 1) (by omega) hev'
          have hidx1 : j - 1 + 1 = j := by omega
          have hidx2 : j - 1 + 2 = j + 1 := by omega
          simp only [hidx1, hidx2] at htri
          convert htri using 1
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hinter := triple_inter_singleton
          (a := L[j]) (b := L[j - 1]'(by omega)) (c := L[j + 1]'(by omega))
          (u := L[k - 2]'(by omega)) (v := L[k - 1]'(by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        exact isTriangle_inter_isTriad_ne_singleton hTj hD1 L[j] hinter
    · have hodd_last : ¬ Even (L.length - 2) := fun ⟨r, hr⟩ ↦ by omega
      have hD1' : isTriad M {L[L.length - 2]'(by omega), L[L.length - 1]'(by omega), x} := by
        convert hD1 using 1
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hL' : IsTriangleFirstFanOrdering M (L ++ [x]) :=
        isTriangleFirstFanOrdering_concat hL hxE hxL
          (by simp only [hodd_last, ↓reduceIte]; exact hD1')
      have hle := hmax (L ++ [x]) hL'.isFanOrdering
      simp only [List.length_append, List.length_singleton] at hle
      omega
  · -- Case 2: D' = {L[k-3], L[k-1], x} is a triad
    have hD2 : isTriad M {L[k - 3]'(by omega), L[k - 1]'(by omega), x} := by
      refine ⟨?_, ncard_triple_of_ne (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        hxn3.symm hxn1.symm⟩
      convert hD2_coc using 1
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hx_mem : x = L[k - 5]'(by omega) ∨ x = L[k - 4]'(by omega) := by
      by_contra hnot
      push Not at hnot
      have hT_prev' : isTriangle M
          {L[k - 3]'(by omega), L[k - 5]'(by omega), L[k - 4]'(by omega)} := by
        convert hT_prev using 1
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hinter := triple_inter_singleton
        (a := L[k - 3]'(by omega)) (b := L[k - 5]'(by omega)) (c := L[k - 4]'(by omega))
        (u := L[k - 1]'(by omega)) (v := x)
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega)) hnot.1.symm
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega)) hnot.2.symm
      exact isTriangle_inter_isTriad_ne_singleton hT_prev' hD2 _ hinter
    rcases hx_mem with rfl | rfl
    · -- x = L[k - 5], so D' = {L[k - 5], L[k - 3], L[k - 1]} is a triad
      by_cases hk7 : 7 ≤ k
      · have hT7 : isTriangle M
            {L[k - 5]'(by omega), L[k - 7]'(by omega), L[k - 6]'(by omega)} := by
          have h := hL.isTriangle_of_even (k - 7) (by omega) ⟨(k - 7) / 2, by omega⟩
          have h1 : k - 7 + 1 = k - 6 := by omega
          have h2 : k - 7 + 2 = k - 5 := by omega
          simp only [h1, h2] at h
          convert h using 1
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hD2' : isTriad M
            {L[k - 5]'(by omega), L[k - 3]'(by omega), L[k - 1]'(by omega)} := by
          convert hD2 using 1
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hinter := triple_inter_singleton
          (a := L[k - 5]'(by omega)) (b := L[k - 7]'(by omega)) (c := L[k - 6]'(by omega))
          (u := L[k - 3]'(by omega)) (v := L[k - 1]'(by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        exact isTriangle_inter_isTriad_ne_singleton hT7 hD2' _ hinter
      · -- k = 5
        have hkEq : L.length = 5 := by omega
        have hD2' : isTriad M {L[2]'(by omega), L[4]'(by omega), L[0]'(by omega)} := by
          have h1 : k - 3 = 2 := by omega
          have h2 : k - 1 = 4 := by omega
          have h3' : k - 5 = 0 := by omega
          simpa only [h1, h2, h3'] using hD2
        exact max_fanOrdering_not_length_five h3 h4 hno hL hkEq hmax hD2'
    · -- x = L[k - 4]: D' and D_mid are distinct triads sharing {L[k-4], L[k-3]}
      have hD2' : isTriad M
          {L[k - 4]'(by omega), L[k - 3]'(by omega), L[k - 1]'(by omega)} := by
        convert hD2 using 1
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      obtain ⟨_, hcard2⟩ := triple_ne_and_inter_ncard_two
        (a := L[k - 4]'(by omega)) (b := L[k - 3]'(by omega))
        (c := L[k - 1]'(by omega)) (d := L[k - 2]'(by omega))
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      exact not_two_isTriad_ncard_inter_two h3 h5 hno hD2' hD_mid hcard2

private lemma max_fanOrdering_length_six_isIso_wheel_three [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard)
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected)
    {L : List α} (hL : IsTriangleFirstFanOrdering M L) (hk6_eq : L.length = 6)
    (hT' : isTriangle M {L[1]'(by omega), L[3]'(by omega), L[5]'(by omega)}) :
    M.IsIso (wheelMatroid 3 le_rfl) := by
  obtain ⟨hrk3, _, hE6⟩ := three_le_rank_and_corank_of_no_threeConnected_minor h3 h4 hno
  have h5 : 5 ≤ M.E.ncard := by omega
  have hnd : L.Nodup := hL.1
  have hT0' : isTriangle M {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} :=
    hL.isTriangle_of_even 0 (by omega) ⟨0, rfl⟩
  have hD1' : isTriad M {L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)} :=
    hL.isTriad_of_not_even 1 (by omega) (by decide)
  have hT2' : isTriangle M {L[2]'(by omega), L[3]'(by omega), L[4]'(by omega)} :=
    hL.isTriangle_of_even 2 (by omega) ⟨1, rfl⟩
  have hD3' : isTriad M {L[3]'(by omega), L[4]'(by omega), L[5]'(by omega)} :=
    hL.isTriad_of_not_even 3 (by omega) (by decide)
  let F : Set α := {y | y ∈ L}
  have hFE : F ⊆ M.E := fun _ hy ↦ hL.2.1 _ hy
  have hFcard : F.ncard = 6 := by rw [set_mem_list_ncard_eq_length_local hnd, hk6_eq]
  have hT0_rk : M.rk {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} = 2 := by
    have h1 := isCircuit_rk_add_one hT0'.1; rw [hT0'.2] at h1; omega
  have hF_sub_cl : F ⊆ M.closure (insert (L[3]'(by omega))
      {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)}) := by
    intro z hz
    obtain ⟨i, hilt, rfl⟩ := List.mem_iff_getElem.mp hz
    have hbase : insert (L[3]'(by omega))
        ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Set α) ⊆ M.E := by
      intro w hw
      rcases hw with rfl | rfl | rfl | rfl <;> exact hL.2.1 _ (List.getElem_mem (by omega))
    have hi6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases hi6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact M.subset_closure _ hbase (Or.inr (Or.inl rfl))
    · exact M.subset_closure _ hbase (Or.inr (Or.inr (Or.inl rfl)))
    · exact M.subset_closure _ hbase (Or.inr (Or.inr (Or.inr rfl)))
    · exact M.subset_closure _ hbase (Or.inl rfl)
    · have hC4 : M.IsCircuit {L[4]'(by omega), L[2]'(by omega), L[3]'(by omega)} := by
        convert hT2'.1 using 1; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have h4cl := mem_closure_pair_of_isCircuit_triple_local
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega)) hC4
      exact M.closure_mono (by intro w hw; rcases hw with rfl | rfl <;> simp) h4cl
    · have hC5 : M.IsCircuit {L[5]'(by omega), L[1]'(by omega), L[3]'(by omega)} := by
        convert hT'.1 using 1; ext w; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have h5cl := mem_closure_pair_of_isCircuit_triple_local
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega)) hC5
      exact M.closure_mono (by intro w hw; rcases hw with rfl | rfl <;> simp) h5cl
  have hrkF : M.rk F ≤ 3 := by
    calc M.rk F ≤ M.rk (M.closure (insert (L[3]'(by omega))
          {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)})) := M.rk_mono hF_sub_cl
      _ = M.rk (insert (L[3]'(by omega)) {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)}) :=
          M.rk_closure_eq _
      _ ≤ M.rk {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} + 1 :=
          rk_insert_le (M.isRkFinite_set _) _
      _ = 3 := by omega
  have hD_inter : ({L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)} : Set α) ∩
      {L[3]'(by omega), L[4]'(by omega), L[5]'(by omega)} = {L[3]'(by omega)} := by
    have h1 : ({L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)} : Set α) =
        {L[3]'(by omega), L[1]'(by omega), L[2]'(by omega)} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [h1]
    exact triple_inter_singleton (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
  have hf3_drk : M✶.rk {L[3]'(by omega)} = 1 := by
    have hnl : M✶.IsNonloop (L[3]'(by omega)) :=
      (not_isLoop_iff (M := M✶) (show L[3]'(by omega) ∈ M✶.E from
        hL.2.1 _ (List.getElem_mem (by omega)))).mp
        (h3.dual.not_isLoop (by simpa using h4))
    simpa using (indep_singleton.mpr hnl).rk_eq_ncard
  have hdrk_D13 : M✶.rk (({L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)} : Set α) ∪
      {L[3]'(by omega), L[4]'(by omega), L[5]'(by omega)}) ≤ 3 := by
    have hsub := M✶.rk_submod {L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)}
      {L[3]'(by omega), L[4]'(by omega), L[5]'(by omega)}
    have h1 := isCircuit_rk_add_one (isCocircuit_def.mp hD1'.1)
    have h2 := isCircuit_rk_add_one (isCocircuit_def.mp hD3'.1)
    rw [hD1'.2] at h1; rw [hD3'.2] at h2; rw [hD_inter, hf3_drk] at hsub; omega
  have hF_eq_ins : F = insert (L[0]'(by omega))
      (({L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)} : Set α) ∪
        {L[3]'(by omega), L[4]'(by omega), L[5]'(by omega)}) := by
    ext z
    simp only [F, Set.mem_ofPred_eq, List.mem_iff_getElem, Set.mem_insert_iff,
      Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi6 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
      rcases hi6 with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    · rintro (rfl | (rfl | rfl | rfl) | (rfl | rfl | rfl))
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
      · exact ⟨5, by omega, rfl⟩
  have hdrkF : M✶.rk F ≤ 4 := by
    rw [hF_eq_ins]; exact (rk_insert_le (M✶.isRkFinite_set _) _).trans (by omega)
  have hlamF : M.tutteConn F ≤ 1 := by have := tutteConn_add_ncard_eq_local hFE; omega
  have hcompl_le : (M.E \ F).ncard ≤ 1 := by
    by_contra hgt; exact (h3 F).2 ⟨by omega, hFE, by omega, by omega, by omega⟩
  have hcompl0 : (M.E \ F).ncard = 0 := by
    by_contra hne0
    have hcompl1 : (M.E \ F).ncard = 1 := by omega
    obtain ⟨z, hz_eq⟩ := Set.ncard_eq_one.mp hcompl1
    have hz_mem : z ∈ M.E \ F := by rw [hz_eq]; exact Set.mem_singleton z
    have hFne_empty : F ≠ ∅ := by intro h0; rw [h0, Set.ncard_empty] at hFcard; omega
    have hFne_ground : F ≠ M.E := fun hEq ↦ hz_mem.2 (hEq ▸ hz_mem.1)
    have hlam_pos : 1 ≤ M.tutteConn F := by
      by_contra h0
      have hsep : M.IsSeparator F := isSeparator_iff_tutteConn_eq_zero.mpr ⟨hFE, by omega⟩
      have _ : M.Connected := h3.connected
      rcases hsep.eq_empty_or_eq_ground with h | h
      · exact hFne_empty h
      · exact hFne_ground h
    have hz_rk : M.rk {z} = 1 := by
      have hnl : M.IsNonloop z := (not_isLoop_iff hz_mem.1).mp (h3.not_isLoop h4)
      simpa using (indep_singleton.mpr hnl).rk_eq_ncard
    have hMrank3 : M.rank = 3 := by
      have hconn := M.tutteConn_add_rank F; rw [hz_eq, hz_rk] at hconn; omega
    have hH_rk : M.rk (M.E \ {L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)}) = 2 := by
      have h := (isHyperplane_iff_rk_add_one_eq_rank.mp
        (isCocircuit_iff_compl_isHyperplane.mp hD1'.1).1).2
      omega
    have hH_card : (M.E \ {L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)}).ncard = 4 := by
      have h1 := ncard_add_ncard_compl hFE
      have h2 := ncard_add_ncard_compl hD1'.1.subset_ground
      rw [hD1'.2] at h2; omega
    exact not_four_elem_rk_le_two_of_no_threeConnected_minor h3 h5 hno
      Set.sdiff_subset hH_card (by omega)
  have hEF : M.E = F :=
    (Set.eq_of_subset_of_ncard_le hFE (by have := ncard_add_ncard_compl hFE; omega)
      M.ground_finite).symm
  have hMrank3 : M.rank = 3 := by
    have h1 : M.rank = M.rk F := by rw [← M.rk_ground, hEF]
    omega
  have hT4_eq : M.E \ {L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)} =
      {L[4]'(by omega), L[5]'(by omega), L[0]'(by omega)} := by
    rw [hEF, hF_eq_ins]
    ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | (rfl | rfl | rfl) | (rfl | rfl | rfl), hnot⟩ <;> tauto
    · rintro (rfl | rfl | rfl)
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun h ↦ ?_⟩
        rcases h with h | h | h <;> exact nodup_getElem_ne hnd (by omega) (by omega) (by omega) h
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), fun h ↦ ?_⟩
        rcases h with h | h | h <;> exact nodup_getElem_ne hnd (by omega) (by omega) (by omega) h
      · refine ⟨Or.inl rfl, fun h ↦ ?_⟩
        rcases h with h | h | h <;> exact nodup_getElem_ne hnd (by omega) (by omega) (by omega) h
  have hT4_tri : isTriangle M {L[4]'(by omega), L[5]'(by omega), L[0]'(by omega)} := by
    have hH_rk : M.rk {L[4]'(by omega), L[5]'(by omega), L[0]'(by omega)} = 2 := by
      have h := (isHyperplane_iff_rk_add_one_eq_rank.mp
        (hT4_eq ▸ (isCocircuit_iff_compl_isHyperplane.mp hD1'.1).1)).2
      omega
    have hH_card : ({L[4]'(by omega), L[5]'(by omega), L[0]'(by omega)} : Set α).ncard = 3 :=
      ncard_triple_of_ne (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
    exact ⟨isCircuit_of_rk_le_two_ncard_three h3 h4
      (hT4_eq ▸ Set.sdiff_subset) hH_card (by omega), hH_card⟩
  let fEmb : Fin 6 ↪ α :=
    ⟨fun i ↦ L[i.val]'(by omega), fun i j hEq ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq)⟩
  have hE_range : M.E = Set.range fEmb := by
    rw [hEF]; ext z
    simp only [F, Set.mem_ofPred_eq, List.mem_iff_getElem, Set.mem_range, fEmb]
    exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, by omega⟩, h⟩, fun ⟨i, h⟩ ↦ ⟨i.val, by omega, h⟩⟩
  have _ : M.Simple := simple_of_threeConnected h3 h4
  exact isIso_wheelMatroid_three_of_four_triangles hMrank3 fEmb hE_range
    (fun _ _ hA hB _ ↦ not_two_isTriangle_ncard_inter_two h3 h5 hno hA hB)
    hT0' hT2' hT4_tri hT'

private lemma max_even_fanOrdering_case2b [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard)
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected)
    {L : List α} (hL : IsTriangleFirstFanOrdering M L) (h6L : 6 ≤ L.length)
    (heven : Even L.length) {x : α}
    (hT2 : isTriangle M {L[L.length - 3]'(by omega), L[L.length - 1]'(by omega), x}) :
    L.length = 6 ∧ M.IsIso (wheelMatroid 3 le_rfl) := by
  obtain ⟨_, _, hE6⟩ := three_le_rank_and_corank_of_no_threeConnected_minor h3 h4 hno
  have h5 : 5 ≤ M.E.ncard := by omega
  have hnd : L.Nodup := hL.1
  obtain ⟨m, hm_eq⟩ := heven
  have hD5 : isTriad M {L[L.length - 5]'(by omega), L[L.length - 4]'(by omega),
      L[L.length - 3]'(by omega)} := by
    have h := hL.isTriad_of_not_even (L.length - 5) (by omega) (fun ⟨r, hr⟩ ↦ by omega)
    have h1 : L.length - 5 + 1 = L.length - 4 := by omega
    have h2 : L.length - 5 + 2 = L.length - 3 := by omega
    simpa only [h1, h2] using h
  have hT4 : isTriangle M {L[L.length - 4]'(by omega), L[L.length - 3]'(by omega),
      L[L.length - 2]'(by omega)} := by
    have h := hL.isTriangle_of_even (L.length - 4) (by omega) ⟨(L.length - 4) / 2, by omega⟩
    have h1 : L.length - 4 + 1 = L.length - 3 := by omega
    have h2 : L.length - 4 + 2 = L.length - 2 := by omega
    simpa only [h1, h2] using h
  have hx_mem : x = L[L.length - 5]'(by omega) ∨ x = L[L.length - 4]'(by omega) := by
    by_contra hnot
    push Not at hnot
    have hD5' : isTriad M {L[L.length - 3]'(by omega), L[L.length - 5]'(by omega),
        L[L.length - 4]'(by omega)} := by
      convert hD5 using 1
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hinter := triple_inter_singleton
      (a := L[L.length - 3]'(by omega)) (b := L[L.length - 1]'(by omega)) (c := x)
      (u := L[L.length - 5]'(by omega)) (v := L[L.length - 4]'(by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      hnot.1 hnot.2
    exact isTriangle_inter_isTriad_ne_singleton hT2 hD5' _ hinter
  rcases hx_mem with rfl | rfl
  · by_cases hk8 : 8 ≤ L.length
    · have hD7 : isTriad M {L[L.length - 5]'(by omega), L[L.length - 7]'(by omega),
          L[L.length - 6]'(by omega)} := by
        have h := hL.isTriad_of_not_even (L.length - 7) (by omega) (fun ⟨r, hr⟩ ↦ by omega)
        have h1 : L.length - 7 + 1 = L.length - 6 := by omega
        have h2 : L.length - 7 + 2 = L.length - 5 := by omega
        simp only [h1, h2] at h
        convert h using 1
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hT2' : isTriangle M {L[L.length - 5]'(by omega), L[L.length - 3]'(by omega),
          L[L.length - 1]'(by omega)} := by
        convert hT2 using 1
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hinter := triple_inter_singleton
        (a := L[L.length - 5]'(by omega)) (b := L[L.length - 3]'(by omega))
        (c := L[L.length - 1]'(by omega)) (u := L[L.length - 7]'(by omega))
        (v := L[L.length - 6]'(by omega))
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      exact (isTriangle_inter_isTriad_ne_singleton hT2' hD7 _ hinter).elim
    · have hk6_eq : L.length = 6 := by omega
      have hT' : isTriangle M {L[1]'(by omega), L[3]'(by omega), L[5]'(by omega)} := by
        have h1 : L.length - 5 = 1 := by omega
        have h2 : L.length - 3 = 3 := by omega
        have h3' : L.length - 1 = 5 := by omega
        simp only [h1, h2, h3'] at hT2
        convert hT2 using 1
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      exact ⟨hk6_eq, max_fanOrdering_length_six_isIso_wheel_three h3 h4 hno hL hk6_eq hT'⟩
  · have hT2' : isTriangle M {L[L.length - 4]'(by omega), L[L.length - 3]'(by omega),
        L[L.length - 1]'(by omega)} := by
      convert hT2 using 1
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    obtain ⟨_, hcard2⟩ := triple_ne_and_inter_ncard_two
      (a := L[L.length - 4]'(by omega)) (b := L[L.length - 3]'(by omega))
      (c := L[L.length - 1]'(by omega)) (d := L[L.length - 2]'(by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
      (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
    exact (not_two_isTriangle_ncard_inter_two h3 h5 hno hT2' hT4 hcard2).elim

/-- **Right-End Closure of an Even Maximum-Length Fan Ordering**: in a finite `3`-connected
matroid `M` with `4 ≤ M.E.ncard` and no `3`-connected single-element deletion or contraction, any
triangle-first fan ordering `L` of even length `4 ≤ L.length` that maximizes length among all fan
orderings of `M` has `6 ≤ L.length`, and either `{L[L.length - 2], L[L.length - 1], L[0]}` is a
triangle of `M` or `L.length = 6` and `M` is isomorphic to `wheelMatroid 3 le_rfl`. -/
theorem max_even_fanOrdering_wrap_or_wheel_three [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard)
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected)
    {L : List α} (hL : IsTriangleFirstFanOrdering M L) (h4L : 4 ≤ L.length)
    (heven : Even L.length)
    (hmax : ∀ L', IsFanOrdering M L' → L'.length ≤ L.length) :
    6 ≤ L.length ∧
      (isTriangle M {L[L.length - 2]'(by omega), L[L.length - 1]'(by omega), L[0]'(by omega)} ∨
        (L.length = 6 ∧ M.IsIso (wheelMatroid 3 le_rfl))) := by
  obtain ⟨hrk3, _, hE6⟩ := three_le_rank_and_corank_of_no_threeConnected_minor h3 h4 hno
  have h5 : 5 ≤ M.E.ncard := by omega
  have hnd : L.Nodup := hL.1
  obtain ⟨m, hm_eq⟩ := heven
  let k := L.length
  have hT0 : isTriangle M {L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} :=
    hL.isTriangle_of_even 0 (by omega) ⟨0, rfl⟩
  have hD_last : isTriad M {L[k - 3]'(by omega), L[k - 2]'(by omega), L[k - 1]'(by omega)} := by
    have h := hL.isTriad_of_not_even (k - 3) (by omega) (fun ⟨r, hr⟩ ↦ by omega)
    have h1 : k - 3 + 1 = k - 2 := by omega
    have h2 : k - 3 + 2 = k - 1 := by omega
    simpa only [h1, h2] using h
  have hK_last : M.IsCocircuit {L[k - 1]'(by omega), L[k - 2]'(by omega), L[k - 3]'(by omega)} := by
    convert hD_last.1 using 1
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  obtain ⟨x, hxE, ⟨hxn1, hxn2, hxn3⟩, hTcases⟩ := h3.exists_triangle_of_triad h4
    (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
    (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
    (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
    hK_last
    (hno _ (hL.2.1 _ (List.getElem_mem (by omega)))).2
    (hno _ (hL.2.1 _ (List.getElem_mem (by omega)))).2
  rcases hTcases with hT1_circ | hT2_circ
  · -- Case 1: T = {L[k-2], L[k-1], x} is a triangle
    have hT1 : isTriangle M {x, L[k - 2]'(by omega), L[k - 1]'(by omega)} := by
      refine ⟨?_, ncard_triple_of_ne hxn2 hxn1
        (nodup_getElem_ne hnd (by omega) (by omega) (by omega))⟩
      convert hT1_circ using 1
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    by_cases hxL : x ∈ L
    · obtain ⟨j, hjlt, hLx⟩ := List.mem_iff_getElem.mp hxL
      have hj_le : j ≤ k - 4 := by
        by_contra hgt
        have hcases : j = k - 3 ∨ j = k - 2 ∨ j = k - 1 := by omega
        rcases hcases with rfl | rfl | rfl
        · exact hxn3 hLx.symm
        · exact hxn2 hLx.symm
        · exact hxn1 hLx.symm
      rw [← hLx] at hT1
      have hj0 : j = 0 := by
        by_contra hjne
        by_cases hj_ev : Even j
        · have hDj : isTriad M {L[j], L[j - 1]'(by omega), L[j + 1]'(by omega)} := by
            have hodd' : ¬ Even (j - 1) := by obtain ⟨r, hr⟩ := hj_ev; intro ⟨s, hs⟩; omega
            have htri := hL.isTriad_of_not_even (j - 1) (by omega) hodd'
            have hidx1 : j - 1 + 1 = j := by omega
            have hidx2 : j - 1 + 2 = j + 1 := by omega
            simp only [hidx1, hidx2] at htri
            convert htri using 1
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          have hinter := triple_inter_singleton
            (a := L[j]) (b := L[k - 2]'(by omega)) (c := L[k - 1]'(by omega))
            (u := L[j - 1]'(by omega)) (v := L[j + 1]'(by omega))
            (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
            (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
            (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
            (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          exact isTriangle_inter_isTriad_ne_singleton hT1 hDj L[j] hinter
        · have hj5 : j ≤ k - 5 := by
            by_contra hgt
            exact hj_ev ⟨(k - 4) / 2, by omega⟩
          have hDj : isTriad M {L[j], L[j + 1]'(by omega), L[j + 2]'(by omega)} :=
            hL.isTriad_of_not_even j (by omega) hj_ev
          have hinter := triple_inter_singleton
            (a := L[j]) (b := L[k - 2]'(by omega)) (c := L[k - 1]'(by omega))
            (u := L[j + 1]'(by omega)) (v := L[j + 2]'(by omega))
            (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
            (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
            (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
            (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          exact isTriangle_inter_isTriad_ne_singleton hT1 hDj L[j] hinter
      subst hj0
      have hT1_wrap : isTriangle M
          {L[L.length - 2]'(by omega), L[L.length - 1]'(by omega), L[0]'(by omega)} := by
        convert hT1 using 1
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hk6 : 6 ≤ L.length := by
        by_contra hlt
        have hk4 : L.length = 4 := by omega
        have hTwrap' : isTriangle M {L[0]'(by omega), L[2]'(by omega), L[3]'(by omega)} := by
          have h1 : L.length - 2 = 2 := by omega
          have h2 : L.length - 1 = 3 := by omega
          simp only [h1, h2] at hT1_wrap
          convert hT1_wrap using 1
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have hT0' : isTriangle M {L[0]'(by omega), L[2]'(by omega), L[1]'(by omega)} := by
          convert hT0 using 1
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        obtain ⟨_, hcard2⟩ := triple_ne_and_inter_ncard_two
          (a := L[0]'(by omega)) (b := L[2]'(by omega))
          (c := L[3]'(by omega)) (d := L[1]'(by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        exact not_two_isTriangle_ncard_inter_two h3 h5 hno hTwrap' hT0' hcard2
      exact ⟨hk6, Or.inl hT1_wrap⟩
    · have hev_last : Even (L.length - 2) := ⟨(L.length - 2) / 2, by omega⟩
      have hT1' : isTriangle M {L[L.length - 2]'(by omega), L[L.length - 1]'(by omega), x} := by
        convert hT1 using 1
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have hL' : IsTriangleFirstFanOrdering M (L ++ [x]) :=
        isTriangleFirstFanOrdering_concat hL hxE hxL
          (by simp only [hev_last, ↓reduceIte]; exact hT1')
      have hle := hmax (L ++ [x]) hL'.isFanOrdering
      simp only [List.length_append, List.length_singleton] at hle
      omega
  · -- Case 2: T' = {L[k-3], L[k-1], x} is a triangle
    have hT2 : isTriangle M {L[k - 3]'(by omega), L[k - 1]'(by omega), x} := by
      refine ⟨?_, ncard_triple_of_ne (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        hxn3.symm hxn1.symm⟩
      convert hT2_circ using 1
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    by_cases hk4 : k = 4
    · -- Subcase 2a: k = 4 -> swapped 5-element fan ordering
      have hT2' : isTriangle M {L[1]'(by omega), L[3]'(by omega), x} := by
        have h1 : k - 3 = 1 := by omega
        have h2 : k - 1 = 3 := by omega
        simpa only [h1, h2] using hT2
      have hD1' : isTriad M {L[1]'(by omega), L[2]'(by omega), L[3]'(by omega)} := by
        have h1 : k - 3 = 1 := by omega
        have h2 : k - 2 = 2 := by omega
        have h3' : k - 1 = 3 := by omega
        simpa only [h1, h2, h3'] using hD_last
      have hxn0 : x ≠ L[0]'(by omega) := by
        intro hEq
        rw [hEq] at hT2'
        have hT2'' : isTriangle M {L[0]'(by omega), L[1]'(by omega), L[3]'(by omega)} := by
          convert hT2' using 1
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        obtain ⟨_, hcard2⟩ := triple_ne_and_inter_ncard_two
          (a := L[0]'(by omega)) (b := L[1]'(by omega))
          (c := L[3]'(by omega)) (d := L[2]'(by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
          (nodup_getElem_ne hnd (by omega) (by omega) (by omega))
        exact not_two_isTriangle_ncard_inter_two h3 h5 hno hT2'' hT0 hcard2
      have hxn1' : x ≠ L[1]'(by omega) := by
        have h : k - 3 = 1 := by omega
        simpa only [h] using hxn3
      have hxn2' : x ≠ L[2]'(by omega) := by
        have h : k - 2 = 2 := by omega
        simpa only [h] using hxn2
      have hxn3' : x ≠ L[3]'(by omega) := by
        have h : k - 1 = 3 := by omega
        simpa only [h] using hxn1
      let L' : List α := [L[0]'(by omega), L[2]'(by omega), L[1]'(by omega), L[3]'(by omega), x]
      have hL'_fan : IsFanOrdering M L' := by
        refine ⟨?_, ?_, by simp [L'], Or.inl ?_⟩
        · simp only [L', List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true]
          exact ⟨⟨nodup_getElem_ne hnd (by omega) (by omega) (by omega),
            nodup_getElem_ne hnd (by omega) (by omega) (by omega),
            nodup_getElem_ne hnd (by omega) (by omega) (by omega), hxn0.symm⟩,
            ⟨nodup_getElem_ne hnd (by omega) (by omega) (by omega),
            nodup_getElem_ne hnd (by omega) (by omega) (by omega), hxn2'.symm⟩,
            ⟨nodup_getElem_ne hnd (by omega) (by omega) (by omega), hxn1'.symm⟩,
            hxn3'.symm⟩
        · intro y hy
          simp only [L', List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl
          · exact hL.2.1 _ (List.getElem_mem (by omega))
          · exact hL.2.1 _ (List.getElem_mem (by omega))
          · exact hL.2.1 _ (List.getElem_mem (by omega))
          · exact hL.2.1 _ (List.getElem_mem (by omega))
          · exact hxE
        · intro i hi
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp [L'] at hi; omega
          rcases hi3 with rfl | rfl | rfl
          · simp only [L', show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte, List.getElem_cons_zero,
              List.getElem_cons_succ]
            convert hT0 using 1
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          · simp only [L', show ¬ Even (1 : ℕ) by decide, ↓reduceIte, List.getElem_cons_succ,
              List.getElem_cons_zero]
            convert hD1' using 1
            ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          · simp only [L', show Even (2 : ℕ) from ⟨1, rfl⟩, ↓reduceIte, List.getElem_cons_succ,
              List.getElem_cons_zero]
            exact hT2'
      have hle := hmax L' hL'_fan
      have hL'len : L'.length = 5 := rfl
      omega
    · exact ⟨by omega, Or.inr
        (max_even_fanOrdering_case2b h3 h4 hno hL (by omega) ⟨m, hm_eq⟩ hT2)⟩

end MaxFanOrderings

/-! ### 3. Tutte's Wheels-and-Whirls Theorem -/

section TutteWheelsAndWhirls

variable {α : Type*} {M : Matroid α}

private lemma exists_triple_of_ncard_eq_three_local {T : Set α} (hcard : T.ncard = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} := by
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : T.ncard ≠ 0)
  have h1 : (T \ {a}).ncard = 2 := by
    have := Set.ncard_sdiff_singleton_of_mem ha
    omega
  obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (T \ {a}).ncard ≠ 0)
  have h2 : ((T \ {a}) \ {b}).ncard = 1 := by
    have := Set.ncard_sdiff_singleton_of_mem hb
    omega
  obtain ⟨c, hcEq⟩ := Set.ncard_eq_one.mp h2
  have hc : c ∈ (T \ {a}) \ {b} := by rw [hcEq]; exact Set.mem_singleton c
  refine ⟨a, b, c, fun h ↦ hb.2 (h.symm ▸ Set.mem_singleton a),
    fun h ↦ hc.1.2 (h.symm ▸ Set.mem_singleton a),
    fun h ↦ hc.2 (h.symm ▸ Set.mem_singleton b), ?_⟩
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b
      · exact Or.inr (Or.inl hxb)
      · have hxmem : x ∈ (T \ {a}) \ {b} := ⟨⟨hx, hxa⟩, hxb⟩
        rw [hcEq, Set.mem_singleton_iff] at hxmem
        exact Or.inr (Or.inr hxmem)
  · rintro (rfl | rfl | rfl)
    · exact ha
    · exact hb.1
    · exact hc.1.1

private lemma exists_fanOrdering_length_four [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard)
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected) :
    ∃ L : List α, IsFanOrdering M L ∧ L.length = 4 := by
  obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega : M.E.ncard ≠ 0)
  rcases h3.exists_triangle_or_triad_of_not_threeConnected h4 he (hno e he).1 (hno e he).2 with
    ⟨T, hTC, hT3, _⟩ | ⟨D, hDK, hD3, _⟩
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := exists_triple_of_ncard_eq_three_local hT3
    have haE : a ∈ M.E := hTC.subset_ground (by simp)
    have hbE : b ∈ M.E := hTC.subset_ground (by simp)
    have hcE : c ∈ M.E := hTC.subset_ground (by simp)
    obtain ⟨d, hdE, ⟨hda, hdb, hdc⟩, hD1 | hD2⟩ := h3.exists_triad_of_triangle h4 hab hac hbc hTC
      (hno a haE).1 (hno b hbE).1
    · refine ⟨[c, a, b, d], ⟨?_, ?_, by simp, Or.inl ?_⟩, rfl⟩
      · simp [hab, hac, hbc, hda, hdb, hdc, Ne.symm]
      · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> assumption
      · intro i hi
        have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
        rcases hi2 with rfl | rfl
        · simp only [show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte, List.getElem_cons_zero,
            List.getElem_cons_succ]
          refine ⟨?_, ncard_triple_of_ne hac.symm hbc.symm hab⟩
          convert hTC using 1
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · simp only [show ¬ Even (1 : ℕ) by decide, ↓reduceIte, List.getElem_cons_succ,
            List.getElem_cons_zero]
          exact ⟨hD1, ncard_triple_of_ne hab hda.symm hdb.symm⟩
    · refine ⟨[b, a, c, d], ⟨?_, ?_, by simp, Or.inl ?_⟩, rfl⟩
      · simp [hab, hac, hbc, hda, hdb, hdc, Ne.symm]
      · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> assumption
      · intro i hi
        have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
        rcases hi2 with rfl | rfl
        · simp only [show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte, List.getElem_cons_zero,
            List.getElem_cons_succ]
          refine ⟨?_, ncard_triple_of_ne hab.symm hbc hac⟩
          convert hTC using 1
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · simp only [show ¬ Even (1 : ℕ) by decide, ↓reduceIte, List.getElem_cons_succ,
            List.getElem_cons_zero]
          exact ⟨hD2, ncard_triple_of_ne hac hda.symm hdc.symm⟩
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := exists_triple_of_ncard_eq_three_local hD3
    have haE : a ∈ M.E := hDK.subset_ground (by simp)
    have hbE : b ∈ M.E := hDK.subset_ground (by simp)
    have hcE : c ∈ M.E := hDK.subset_ground (by simp)
    obtain ⟨d, hdE, ⟨hda, hdb, hdc⟩, hT1 | hT2⟩ := h3.exists_triangle_of_triad h4 hab hac hbc hDK
      (hno a haE).2 (hno b hbE).2
    · refine ⟨[c, a, b, d], ⟨?_, ?_, by simp, Or.inr ?_⟩, rfl⟩
      · simp [hab, hac, hbc, hda, hdb, hdc, Ne.symm]
      · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> assumption
      · intro i hi
        have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
        rcases hi2 with rfl | rfl
        · simp only [show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte, List.getElem_cons_zero,
            List.getElem_cons_succ]
          refine ⟨?_, ncard_triple_of_ne hac.symm hbc.symm hab⟩
          convert hDK using 1
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · simp only [show ¬ Even (1 : ℕ) by decide, ↓reduceIte, List.getElem_cons_succ,
            List.getElem_cons_zero]
          exact ⟨hT1, ncard_triple_of_ne hab hda.symm hdb.symm⟩
    · refine ⟨[b, a, c, d], ⟨?_, ?_, by simp, Or.inr ?_⟩, rfl⟩
      · simp [hab, hac, hbc, hda, hdb, hdc, Ne.symm]
      · intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> assumption
      · intro i hi
        have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
        rcases hi2 with rfl | rfl
        · simp only [show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte, List.getElem_cons_zero,
            List.getElem_cons_succ]
          refine ⟨?_, ncard_triple_of_ne hab.symm hbc hac⟩
          convert hDK using 1
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        · simp only [show ¬ Even (1 : ℕ) by decide, ↓reduceIte, List.getElem_cons_succ,
            List.getElem_cons_zero]
          exact ⟨hT2, ncard_triple_of_ne hac hda.symm hdc.symm⟩

private lemma hno_dual [M.Finite]
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected) :
    ∀ e ∈ M✶.E, ¬ (M✶ ＼ {e}).ThreeConnected ∧ ¬ (M✶ ／ {e}).ThreeConnected := by
  intro e he
  rw [dual_ground] at he
  refine ⟨?_, ?_⟩
  · intro h
    have h' : (M✶ ＼ {e})✶.ThreeConnected := h.dual
    rw [dual_delete, dual_dual] at h'
    exact (hno e he).2 h'
  · intro h
    have h' : (M✶ ／ {e})✶.ThreeConnected := h.dual
    rw [dual_contract, dual_dual] at h'
    exact (hno e he).1 h'

private lemma tutte_wheels_and_whirls_of_triangleFirst [M.Finite] (h3 : M.ThreeConnected)
    (h4 : 4 ≤ M.E.ncard)
    (hno : ∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected)
    {L : List α} (hL : IsTriangleFirstFanOrdering M L) (h4L : 4 ≤ L.length)
    (hmax : ∀ L', IsFanOrdering M L' → L'.length ≤ L.length) :
    ∃ r : ℕ, ∃ hr : 3 ≤ r, M.IsIso (wheelMatroid r hr) ∨ M.IsIso (whirlMatroid r (by omega)) := by
  have heven : Even L.length := even_length_of_max_fanOrdering h3 h4 hno hL h4L hmax
  obtain ⟨h6L, hwrap | ⟨_, hisoW3⟩⟩ :=
    max_even_fanOrdering_wrap_or_wheel_three h3 h4 hno hL h4L heven hmax
  · let m : ℕ := L.length / 2
    have hm3 : 3 ≤ m := by omega
    have hlen : L.length = 2 * m := by obtain ⟨r, hr⟩ := heven; omega
    have hLrev : IsTriangleFirstFanOrdering M✶ L.reverse :=
      isTriangleFirstFanOrdering_reverse_dual_of_even hL heven
    have hmax_dual : ∀ L', IsFanOrdering M✶ L' → L'.length ≤ L.reverse.length := by
      intro L' hL'
      rw [List.length_reverse]
      exact hmax L' ((IsFanOrdering.dual_iff M L').mp hL')
    obtain ⟨_, hwrap_dual | ⟨_, hiso_dualW3⟩⟩ :=
      max_even_fanOrdering_wrap_or_wheel_three h3.dual (by simpa using h4) (hno_dual hno) hLrev
        (by simpa using h4L) (by simpa using heven) hmax_dual
    · -- Both ends wrap: closed alternating ring on Fin (2 * m)
      have hD_wrap : isTriad M {L[2 * m - 1]'(by omega), L[0]'(by omega), L[1]'(by omega)} := by
        rw [← isTriangle_dual_iff]
        have h0 : L.reverse[L.reverse.length - 2]'(by rw [List.length_reverse]; omega) =
            L[1]'(by omega) := by
          rw [List.getElem_reverse]; congr 1; rw [List.length_reverse]; omega
        have h1 : L.reverse[L.reverse.length - 1]'(by rw [List.length_reverse]; omega) =
            L[0]'(by omega) := by
          rw [List.getElem_reverse]; congr 1; rw [List.length_reverse]; omega
        have h2 : L.reverse[0]'(by rw [List.length_reverse]; omega) =
            L[2 * m - 1]'(by omega) := by
          rw [List.getElem_reverse]; congr 1; omega
        rw [h0, h1, h2] at hwrap_dual
        convert hwrap_dual using 1
        ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      let f : Fin (2 * m) ↪ α :=
        ⟨fun i ↦ L[i.val]'(by omega), fun i j hEq ↦
          Fin.ext ((List.Nodup.getElem_inj_iff hL.1).mp hEq)⟩
      have hf_apply : ∀ k : Fin (2 * m), f k = L[k.val]'(by omega) := fun _ ↦ rfl
      have hfE : Set.range f ⊆ M.E := by
        rintro _ ⟨i, rfl⟩; exact hL.2.1 _ (List.getElem_mem (by omega))
      have htri : ∀ i : Fin m, isTriangle M
          {f ⟨2 * i.val, by omega⟩, f ⟨2 * i.val + 1, by omega⟩,
           f ⟨2 * ((i.val + 1) % m),
             by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩} := by
        intro i
        rw [hf_apply, hf_apply, hf_apply]
        by_cases hlt : i.val + 1 < m
        · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hlt
          have hT := hL.isTriangle_of_even (2 * i.val) (by omega) ⟨i.val, by omega⟩
          simpa only [hmod, show 2 * (i.val + 1) = 2 * i.val + 2 by omega] using hT
        · have hmod : (i.val + 1) % m = 0 := by rw [show i.val + 1 = m by omega, Nat.mod_self]
          have heq1 : L[2 * i.val]'(by omega) = L[L.length - 2]'(by omega) := by congr 1; omega
          have heq2 : L[2 * i.val + 1]'(by omega) = L[L.length - 1]'(by omega) := by congr 1; omega
          simp only [hmod, mul_zero]; rw [heq1, heq2]; exact hwrap
      have hdia : ∀ i : Fin m, isTriad M
          {f ⟨2 * i.val + 1, by omega⟩,
           f ⟨2 * ((i.val + 1) % m),
             by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩,
           f ⟨2 * ((i.val + 1) % m) + 1,
             by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m); omega⟩} := by
        intro i
        rw [hf_apply, hf_apply, hf_apply]
        by_cases hlt : i.val + 1 < m
        · have hmod : (i.val + 1) % m = i.val + 1 := Nat.mod_eq_of_lt hlt
          have hD := hL.isTriad_of_not_even (2 * i.val + 1) (by omega)
            (fun ⟨r, hr⟩ ↦ by omega)
          simpa only [hmod,
            show 2 * (i.val + 1) = 2 * i.val + 1 + 1 by omega,
            show 2 * (i.val + 1) + 1 = 2 * i.val + 1 + 2 by omega] using hD
        · have hmod : (i.val + 1) % m = 0 := by rw [show i.val + 1 = m by omega, Nat.mod_self]
          have h1 : 2 * m - 1 = 2 * i.val + 1 := by omega
          simpa only [hmod, mul_zero, zero_add, ← h1] using hD_wrap
      have _ : M.Connected := h3.connected
      obtain ⟨_, _, hDepIso, hIndIso⟩ :=
        closed_alternating_ring_isIso_wheel_or_whirl hm3 f hfE htri hdia
      by_cases hI : M.Indep (f '' wheelRimSet m)
      · exact ⟨m, hm3, Or.inr (hIndIso hI)⟩
      · exact ⟨m, hm3, Or.inl (hDepIso ⟨hI, (Set.image_subset_range _ _).trans hfE⟩)⟩
    · -- M✶ ≅ wheelMatroid 3 le_rfl -> M ≅ wheelMatroid 3 le_rfl
      obtain ⟨φ⟩ := hiso_dualW3
      have hM_iso : M.IsIso (wheelMatroid 3 le_rfl) := by
        have hdd : M✶✶.IsIso (wheelMatroid 3 le_rfl)✶ := ⟨φ.dual⟩
        rw [dual_dual] at hdd
        exact hdd.trans (wheelMatroid_dual_isIso 3 le_rfl)
      exact ⟨3, le_rfl, Or.inl hM_iso⟩
  · exact ⟨3, le_rfl, Or.inl hisoW3⟩

private lemma iso_image_singleton_local {β : Type*} {N : Matroid β} (φ : M.Iso N)
    {e : α} (he : e ∈ M.E) :
    φ.image {e} = {(φ.toEquiv ⟨e, he⟩ : β)} := by
  ext y
  simp only [Iso.image, Set.mem_image, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨⟨x, hx⟩, rfl, rfl⟩, rfl⟩; rfl
  · rintro rfl; exact ⟨φ.toEquiv ⟨e, he⟩, ⟨⟨e, he⟩, rfl, rfl⟩, rfl⟩

/-- **Tutte's Wheels-and-Whirls Theorem (Characterization Form)** (Tutte 1966; Oxley,
Theorem 8.8.4): a finite `3`-connected matroid `M` with `4 ≤ M.E.ncard` has no `3`-connected
single-element deletion or contraction if and only if there exists `r ≥ 3` such that `M` is
isomorphic to `wheelMatroid r hr` or `whirlMatroid r _`. -/
theorem tutte_wheels_and_whirls_iff [M.Finite] (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard) :
    (∀ e ∈ M.E, ¬ (M ＼ {e}).ThreeConnected ∧ ¬ (M ／ {e}).ThreeConnected) ↔
      ∃ r : ℕ, ∃ hr : 3 ≤ r,
        M.IsIso (wheelMatroid r hr) ∨ M.IsIso (whirlMatroid r (by omega)) := by
  classical
  constructor
  · intro hno
    obtain ⟨L₀, hL₀, hL₀_len⟩ := exists_fanOrdering_length_four h3 h4 hno
    let S : Finset ℕ :=
      (Finset.range (M.E.ncard + 1)).filter (fun n ↦ ∃ L, IsFanOrdering M L ∧ L.length = n)
    have h4S : 4 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, L₀, hL₀, hL₀_len⟩
    let k := S.max' ⟨4, h4S⟩
    have hkS : k ∈ S := Finset.max'_mem S ⟨4, h4S⟩
    have h4k : 4 ≤ k := Finset.le_max' S 4 h4S
    obtain ⟨_, L, hL, hLlen⟩ := Finset.mem_filter.mp hkS
    have hmax : ∀ L', IsFanOrdering M L' → L'.length ≤ L.length := by
      intro L' hL'
      have hmem : L'.length ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (isFanOrdering_length_le_ncard hL'), L', hL', rfl⟩
      rw [hLlen]
      exact Finset.le_max' S L'.length hmem
    rcases hL.2.2.2 with htri_first | htriad_first
    · exact tutte_wheels_and_whirls_of_triangleFirst h3 h4 hno
        ⟨hL.1, hL.2.1, hL.2.2.1, htri_first⟩ (by omega) hmax
    · have hL_dual : IsTriangleFirstFanOrdering M✶ L := by
        refine ⟨hL.1, hL.2.1, hL.2.2.1, fun i hi ↦ ?_⟩
        have hstep := htriad_first i hi
        by_cases hev : Even i
        · simp only [hev, ↓reduceIte, isTriangle_dual_iff] at hstep ⊢; exact hstep
        · simp only [hev, ↓reduceIte, isTriad_dual_iff] at hstep ⊢; exact hstep
      have hmax_dual : ∀ L', IsFanOrdering M✶ L' → L'.length ≤ L.length :=
        fun L' hL' ↦ hmax L' ((IsFanOrdering.dual_iff M L').mp hL')
      obtain ⟨r, hr, hiso | hiso⟩ := tutte_wheels_and_whirls_of_triangleFirst h3.dual
        (by simpa using h4) (hno_dual hno) hL_dual (by omega) hmax_dual
      · obtain ⟨φ⟩ := hiso
        have hdd : M✶✶.IsIso (wheelMatroid r hr)✶ := ⟨φ.dual⟩
        rw [dual_dual] at hdd
        exact ⟨r, hr, Or.inl (hdd.trans (wheelMatroid_dual_isIso r hr))⟩
      · obtain ⟨φ⟩ := hiso
        have hdd : M✶✶.IsIso (whirlMatroid r (by omega))✶ := ⟨φ.dual⟩
        rw [dual_dual] at hdd
        exact ⟨r, hr, Or.inr (hdd.trans (whirlMatroid_dual_isIso r (by omega)))⟩
  · rintro ⟨r, hr, hiso | hiso⟩ e he
    · obtain ⟨φ⟩ := hiso
      have hdel_iso : (M ＼ {e}).Iso ((wheelMatroid r hr) ＼ {(φ.toEquiv ⟨e, he⟩ : Fin (2 * r))}) :=
        iso_image_singleton_local φ he ▸ φ.delete (Set.singleton_subset_iff.mpr he)
      have hcon_iso : (M ／ {e}).Iso ((wheelMatroid r hr) ／ {(φ.toEquiv ⟨e, he⟩ : Fin (2 * r))}) :=
        iso_image_singleton_local φ he ▸ φ.contract (Set.singleton_subset_iff.mpr he)
      have hW := wheelMatroid_not_threeConnected_delete_and_contract r hr (φ.toEquiv ⟨e, he⟩).1
      exact ⟨fun h ↦ hW.1 (hdel_iso.threeConnected_iff.mp h),
        fun h ↦ hW.2 (hcon_iso.threeConnected_iff.mp h)⟩
    · obtain ⟨φ⟩ := hiso
      have hdel_iso :
          (M ＼ {e}).Iso ((whirlMatroid r (by omega)) ＼ {(φ.toEquiv ⟨e, he⟩ : Fin (2 * r))}) :=
        iso_image_singleton_local φ he ▸ φ.delete (Set.singleton_subset_iff.mpr he)
      have hcon_iso :
          (M ／ {e}).Iso ((whirlMatroid r (by omega)) ／ {(φ.toEquiv ⟨e, he⟩ : Fin (2 * r))}) :=
        iso_image_singleton_local φ he ▸ φ.contract (Set.singleton_subset_iff.mpr he)
      have hWh := whirlMatroid_not_threeConnected_delete_and_contract r hr (φ.toEquiv ⟨e, he⟩).1
      exact ⟨fun h ↦ hWh.1 (hdel_iso.threeConnected_iff.mp h),
        fun h ↦ hWh.2 (hcon_iso.threeConnected_iff.mp h)⟩

/-- **Tutte's Wheels-and-Whirls Theorem (Existence Form)** (Tutte 1966; Oxley, Theorem 8.8.4):
if a finite `3`-connected matroid `M` with `4 ≤ M.E.ncard` is neither a wheel matroid nor a whirl
matroid, then there exists `e ∈ M.E` such that `M ＼ {e}` or `M ／ {e}` is `3`-connected. -/
theorem tutte_wheels_and_whirls [M.Finite] (h3 : M.ThreeConnected) (h4 : 4 ≤ M.E.ncard)
    (hW : ¬ M.isWheel) (hWh : ¬ M.isWhirl) :
    ∃ e ∈ M.E, (M ＼ {e}).ThreeConnected ∨ (M ／ {e}).ThreeConnected := by
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hr, hisoW | hisoWh⟩ := (tutte_wheels_and_whirls_iff h3 h4).mp hnot
  · exact hW ⟨r, hr, hisoW⟩
  · exact hWh ⟨r, by omega, hisoWh⟩

end TutteWheelsAndWhirls

/-! ### 4. Non-Vacuity, Boundary Cases, and Sharpness -/

section BoundaryCases

private lemma unif_threeConnected_of_bounds {k n : ℕ} (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (hle : k ≤ n) : (unif k n).ThreeConnected := by
  intro X
  have hcompl : X.ncard + ((unif k n).E \ X).ncard = n := by
    have h1 := ncard_add_ncard_compl (M := unif k n) (X := X) (by simp)
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using h1
  have hconn := (unif k n).tutteConn_add_rank X
  rw [unif_rk_eq, unif_rk_eq, unif_rank_eq, min_eq_right hle] at hconn
  constructor
  · rintro ⟨_, _, hX1, hC1, hlam0⟩; omega
  · rintro ⟨_, _, hX2, hC2, hlam1⟩; omega

/-- The uniform matroid $U_{3, 6}$ (`unif 3 6`) is Tutte `3`-connected. -/
theorem unif_three_six_threeConnected : (unif 3 6).ThreeConnected :=
  unif_threeConnected_of_bounds (by omega) (by omega) (by omega)

/-- For every `e : Fin 6`, the single-element deletion `(unif 3 6) ＼ {e}` is Tutte `3`-connected. -/
theorem unif_three_six_delete_threeConnected (e : Fin 6) :
    ((unif 3 6) ＼ {e}).ThreeConnected := by
  have h35 : (unif 3 5).ThreeConnected :=
    unif_threeConnected_of_bounds (by omega) (by omega) (by omega)
  exact (unif_deleteElem_isIso 3 5 e).threeConnected_iff.mpr h35

/-- The uniform matroid $U_{3, 6}$ (`unif 3 6`) is not a wheel matroid. -/
theorem unif_three_six_not_isWheel : ¬ (unif 3 6).isWheel := by
  rintro ⟨r, hr, ⟨φ⟩⟩
  have he : (0 : Fin 6) ∈ (unif 3 6).E := by simp
  have hdel_iso :
      ((unif 3 6) ＼ {(0 : Fin 6)}).Iso
        ((wheelMatroid r hr) ＼ {(φ.toEquiv ⟨0, he⟩ : Fin (2 * r))}) :=
    iso_image_singleton_local φ he ▸ φ.delete (Set.singleton_subset_iff.mpr he)
  exact (wheelMatroid_not_threeConnected_delete_and_contract r hr (φ.toEquiv ⟨0, he⟩).1).1
    (hdel_iso.threeConnected_iff.mp (unif_three_six_delete_threeConnected 0))

/-- The uniform matroid $U_{3, 6}$ (`unif 3 6`) is not a whirl matroid. -/
theorem unif_three_six_not_isWhirl : ¬ (unif 3 6).isWhirl := by
  rintro ⟨r, hr, ⟨φ⟩⟩
  by_cases hr3 : 3 ≤ r
  · have he : (0 : Fin 6) ∈ (unif 3 6).E := by simp
    have hdel_iso :
        ((unif 3 6) ＼ {(0 : Fin 6)}).Iso
          ((whirlMatroid r hr) ＼ {(φ.toEquiv ⟨0, he⟩ : Fin (2 * r))}) :=
      iso_image_singleton_local φ he ▸ φ.delete (Set.singleton_subset_iff.mpr he)
    exact (whirlMatroid_not_threeConnected_delete_and_contract r hr3 (φ.toEquiv ⟨0, he⟩).1).1
      (hdel_iso.threeConnected_iff.mp (unif_three_six_delete_threeConnected 0))
  · have hrk := φ.rank_eq
    rw [unif_rank_eq, whirlMatroid_rank] at hrk
    omega

/-- **Boundary Sharpness at Rank `2`**: for every element `e : Fin (2 * 2)` of the rank-`2` whirl
$\mathcal{W}^2 \cong U_{2, 4}$ (`whirlMatroid 2 le_rfl`), both `(whirlMatroid 2 le_rfl) ＼ {e}` and
`(whirlMatroid 2 le_rfl) ／ {e}` are Tutte `3`-connected. -/
theorem whirlMatroid_two_delete_and_contract_threeConnected (e : Fin (2 * 2)) :
    ((whirlMatroid 2 le_rfl) ＼ {e}).ThreeConnected ∧
      ((whirlMatroid 2 le_rfl) ／ {e}).ThreeConnected := by
  have h3 : (whirlMatroid 2 le_rfl).ThreeConnected := whirlMatroid_threeConnected 2 le_rfl
  have hEcard : (whirlMatroid 2 le_rfl).E.ncard = 4 := by
    rw [whirlMatroid_ground, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h4 : 4 ≤ (whirlMatroid 2 le_rfl).E.ncard := by omega
  have he : e ∈ (whirlMatroid 2 le_rfl).E := by simp
  have hdel_card : ((whirlMatroid 2 le_rfl) ＼ {e}).E.ncard = 3 := by
    rw [delete_ground, Set.ncard_sdiff_singleton_of_mem he, hEcard]
  have hcon_card : ((whirlMatroid 2 le_rfl) ／ {e}).E.ncard = 3 := by
    rw [contract_ground, Set.ncard_sdiff_singleton_of_mem he, hEcard]
  refine ⟨?_, ?_⟩
  · have hconn : ((whirlMatroid 2 le_rfl) ＼ {e}).Connected :=
      h3.connected_delete_singleton h4 he
    intro X
    refine ⟨connected_iff_forall_not_isTutteSeparation_one.mp hconn X, ?_⟩
    rintro ⟨_, hXE, hX2, hC2, _⟩
    have hsum := ncard_add_ncard_compl (M := (whirlMatroid 2 le_rfl) ＼ {e}) hXE
    omega
  · have hconn : ((whirlMatroid 2 le_rfl) ／ {e}).Connected :=
      h3.connected_contract_singleton h4 he
    intro X
    refine ⟨connected_iff_forall_not_isTutteSeparation_one.mp hconn X, ?_⟩
    rintro ⟨_, hXE, hX2, hC2, _⟩
    have hsum := ncard_add_ncard_compl (M := (whirlMatroid 2 le_rfl) ／ {e}) hXE
    omega

-- Non-vacuity and sharpness examples matching all four parts of the exposition.
example :
    (unif 3 6).ThreeConnected ∧ 4 ≤ (unif 3 6).E.ncard ∧
      ¬ (unif 3 6).isWheel ∧ ¬ (unif 3 6).isWhirl ∧
      ∀ e : Fin 6, ((unif 3 6) ＼ {e}).ThreeConnected :=
  ⟨unif_three_six_threeConnected,
    by simp [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin],
    unif_three_six_not_isWheel, unif_three_six_not_isWhirl,
    unif_three_six_delete_threeConnected⟩

example :
    (wheelMatroid 3 le_rfl).ThreeConnected ∧ (whirlMatroid 3 (by omega)).ThreeConnected ∧
      (∀ e : Fin (2 * 3),
        ¬ ((wheelMatroid 3 le_rfl) ＼ {e}).ThreeConnected ∧
          ¬ ((wheelMatroid 3 le_rfl) ／ {e}).ThreeConnected) ∧
      (∀ e : Fin (2 * 3),
        ¬ ((whirlMatroid 3 (by omega)) ＼ {e}).ThreeConnected ∧
          ¬ ((whirlMatroid 3 (by omega)) ／ {e}).ThreeConnected) :=
  ⟨wheelMatroid_threeConnected 3 le_rfl, whirlMatroid_threeConnected 3 (by omega),
    wheelMatroid_not_threeConnected_delete_and_contract 3 le_rfl,
    whirlMatroid_not_threeConnected_delete_and_contract 3 le_rfl⟩

example :
    (whirlMatroid 2 le_rfl).ThreeConnected ∧ (whirlMatroid 2 le_rfl).IsTernary ∧
      ∀ e : Fin (2 * 2),
        ((whirlMatroid 2 le_rfl) ＼ {e}).ThreeConnected ∧
          ((whirlMatroid 2 le_rfl) ／ {e}).ThreeConnected :=
  ⟨whirlMatroid_threeConnected 2 le_rfl, whirlMatroid_isTernary 2 le_rfl,
    whirlMatroid_two_delete_and_contract_threeConnected⟩

example (r : ℕ) (hr : 2 ≤ r) :
    (whirlMatroid r hr).IsTernary ∧ ¬ (whirlMatroid r hr).IsBinary :=
  ⟨whirlMatroid_isTernary r hr, whirlMatroid_not_isBinary r hr⟩

end BoundaryCases

end PaperLib.Matroid
