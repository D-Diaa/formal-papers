/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.BipartiteMatchingFdn.NearPerfectMatchingChain
public import PaperLib.Computability.Complexity.BipartiteMatchingFdn.AlternatingDecomposition
public import PaperLib.Computability.Complexity.BipartiteMatchingFdn.AlternatingCongestion.ComplementaryDecoder

import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Complementary-Matching Encoding, Congestion Bounds, and Mixing Time for the Matching Chain

Constructs the full canonical path system `jsvCanonicalPathSystem` on `MatchingState E` for
complete bipartite graphs `E = U × V`, defines the complementary-matching transition encoding
`jsvTransitionEncode` and its explicit decoder `decodePerfectPair`, proves the `O(n)` fiber
multiplicity bound `card_fiber_jsvTransitionEncode_le`, and deduces the `O(n^4)` congestion
bound and polynomial mixing-time bound for `lazyChain (matchingMetropolisKernel E w)`, under
standard Lean axioms.

## Main definitions

* `toPerfect`, `toPerfectState`, `jsvPath`, `jsvCanonicalPathSystem`: perfect completion and full
  canonical path system on `MatchingState E`.
* `jsvTransitionEncode`: complementary-matching transition encoding map on `MatchingState E`.

## Main results

* `card_fiber_jsvTransitionEncode_le`: `5 * |U|` fiber multiplicity bound.
* `jsv_hasCongestionBound`, `jsv_hasCongestionBound_of_weightBounds`: `O(R^2 * |U|^4)` congestion.
* `card_matchingState_le`, `jsv_lazyChain_tvDist_le`, `jsv_lazyChain_mixingTime_le`: polynomial
  mixing-time upper bound for `lazyChain (matchingMetropolisKernel E w)`.

## References

* M. Jerrum, A. Sinclair, and E. Vigoda, *A polynomial-time approximation algorithm for the
  permanent of a matrix with nonnegative entries*, J. ACM **51** (2004), no. 4, 671–697,
  DOI `10.1145/1008731.1008738`, Section 3.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov Chains and Mixing Times*, American
  Mathematical Society, Providence, RI, 2008, DOI `10.1090/mbk/058`, Section 13.5.
-/

public section

namespace PaperLib.Computability.Complexity.BipartiteMatchingFdn.AlternatingCongestion

open scoped BigOperators Finset
open Matrix
open PaperLib.Computability.Complexity.BipartiteMatchingFdn.NearPerfectMatchingChain
open PaperLib.Computability.Complexity.BipartiteMatchingFdn.AlternatingDecomposition

section PerfectCompletionAndPaths

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

private lemma exists_holes_of_not_perfect {E : Finset (U × V)} (x : MatchingState E)
    (hP : ¬ IsPerfectMatching E x.1) : ∃ p : U × V, IsNearPerfectMatching E x.1 p.1 p.2 := by
  rcases x.2 with hP' | ⟨u, v, hN⟩
  · exact False.elim (hP hP')
  · exact ⟨(u, v), hN⟩

/-- Perfect completion `toPerfect` of a matching state `x ∈ Ω(E)` in a complete bipartite
graph `E`: `x` itself when `x` is perfect, and `insert (u, v) x` when `x` is near-perfect with
holes `(u, v)`. -/
noncomputable def toPerfect {E : Finset (U × V)} (_ : ∀ u v, (u, v) ∈ E)
    (x : MatchingState E) : Finset (U × V) :=
  let _ : Decidable (IsPerfectMatching E x.1) := Classical.propDecidable _
  if hP : IsPerfectMatching E x.1 then x.1
  else insert (Classical.choose (exists_holes_of_not_perfect x hP)) x.1

/-- The perfect completion `toPerfect hE x` is always a perfect matching in `E`. -/
theorem isPerfectMatching_toPerfect {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (x : MatchingState E) : IsPerfectMatching E (toPerfect hE x) := by
  classical
  dsimp only [toPerfect]; split_ifs with hP
  · exact hP
  · exact isPerfectMatching_insert_of_isNearPerfectMatching
      (Classical.choose_spec (exists_holes_of_not_perfect x hP)) (hE _ _)

/-- On a perfect matching `x`, `toPerfect hE x` equals `x.1`. -/
@[simp] theorem toPerfect_eq_self {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    {x : MatchingState E} (hP : IsPerfectMatching E x.1) : toPerfect hE x = x.1 := by
  classical
  simp [toPerfect, hP]

/-- On a near-perfect matching `x` with holes `(u, v)`, `toPerfect hE x = insert (u, v) x.1`. -/
theorem toPerfect_of_isNearPerfectMatching {E : Finset (U × V)}
    (hE : ∀ u v, (u, v) ∈ E) {x : MatchingState E} {u : U} {v : V}
    (hN : IsNearPerfectMatching E x.1 u v) : toPerfect hE x = insert (u, v) x.1 := by
  classical
  have hnotP : ¬ IsPerfectMatching E x.1 := fun hP =>
    not_isNearPerfectMatching_of_isPerfectMatching hP u v hN
  dsimp only [toPerfect]; rw [dite_eq_right_of_eq_false (eq_false hnotP)]
  have hspec := Classical.choose_spec (exists_holes_of_not_perfect x hnotP)
  obtain ⟨hu, hv⟩ := isNearPerfectMatching_unique_holes hspec hN
  exact congrArg (fun p => insert p x.1) (Prod.ext hu hv)

/-- Wrapping `toPerfect hE x` as a `MatchingState E`. -/
@[expose] noncomputable def toPerfectState {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (x : MatchingState E) : MatchingState E :=
  ⟨toPerfect hE x, Or.inl (isPerfectMatching_toPerfect hE x)⟩

/-- Coercion of `toPerfectState hE x` to `Finset (U × V)` equals `toPerfect hE x`. -/
@[simp] theorem toPerfectState_coe {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (x : MatchingState E) : (toPerfectState hE x).1 = toPerfect hE x := rfl

/-- Any near-perfect matching `x` is adjacent in `MatchingState E` to its perfect completion. -/
theorem matchingAdj_toPerfect {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    {x : MatchingState E} {u : U} {v : V} (hN : IsNearPerfectMatching E x.1 u v) :
    matchingAdj E x (toPerfectState hE x) := by
  have hval : (toPerfectState hE x).1 = insert (u, v) x.1 :=
    toPerfect_of_isNearPerfectMatching hE hN
  have hnot : (u, v) ∉ x.1 := fun h =>
    (Finset.mem_erase.mp (hN.2.1 ▸ Finset.mem_image.mpr ⟨_, h, rfl⟩)).1 rfl
  have hne : x ≠ toPerfectState hE x := fun h => hnot (h ▸ hval ▸ Finset.mem_insert_self _ _)
  refine ⟨hne, Or.inl ⟨⟨fun _ ha => hval ▸ Finset.mem_insert_of_mem ha,
    fun hs => hnot (hs (hval ▸ Finset.mem_insert_self _ _))⟩, ?_⟩⟩
  rw [hval, Finset.card_eq_one]; refine ⟨(u, v), ?_⟩; ext a
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨ha, hn⟩ => ha.elim id (fun h => absurd h hn),
    fun h => by subst h; exact ⟨Or.inl rfl, hnot⟩⟩

private lemma matchingAdj_toPerfect_symm {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    {x : MatchingState E} {u : U} {v : V} (hN : IsNearPerfectMatching E x.1 u v) :
    matchingAdj E (toPerfectState hE x) x := by
  have hval : (toPerfectState hE x).1 = insert (u, v) x.1 :=
    toPerfect_of_isNearPerfectMatching hE hN
  have hnot : (u, v) ∉ x.1 := fun h =>
    (Finset.mem_erase.mp (hN.2.1 ▸ Finset.mem_image.mpr ⟨_, h, rfl⟩)).1 rfl
  have hne : toPerfectState hE x ≠ x := fun h => hnot (h ▸ hval ▸ Finset.mem_insert_self _ _)
  refine ⟨hne, Or.inr (Or.inl ⟨⟨fun _ ha => hval ▸ Finset.mem_insert_of_mem ha,
    fun hs => hnot (hs (hval ▸ Finset.mem_insert_self _ _))⟩, ?_⟩)⟩
  rw [hval, Finset.card_eq_one]; refine ⟨(u, v), ?_⟩; ext a
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨ha, hn⟩ => ha.elim id (fun h => absurd h hn),
    fun h => by subst h; exact ⟨Or.inl rfl, hnot⟩⟩

/-- Canonical path `γ_{I,F}` between arbitrary matching states `I, F ∈ Ω(E)` via perfect
completion and `perfectCanonicalPath`. -/
noncomputable def jsvPath {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (I F : MatchingState E) : List (MatchingState E) :=
  let _ : Decidable (IsPerfectMatching E I.1) := Classical.propDecidable _
  let _ : Decidable (IsPerfectMatching E F.1) := Classical.propDecidable _
  if I = F then [I]
  else
    (if IsPerfectMatching E I.1 then [] else [I]) ++
      perfectCanonicalPath (isPerfectMatching_toPerfect hE I) (isPerfectMatching_toPerfect hE F) ++
      (if IsPerfectMatching E F.1 then [] else [F])

private lemma pathEdges_nil {S : Type*} : pathEdges ([] : List S) = [] := rfl

private lemma pathEdges_singleton {S : Type*} (a : S) : pathEdges [a] = [] := rfl

private lemma pathEdges_cons_cons {S : Type*} (a b : S) (t : List S) :
    pathEdges (a :: b :: t) = (a, b) :: pathEdges (b :: t) := rfl

private lemma pathEdges_length {S : Type*} (l : List S) :
    (pathEdges l).length = l.length - 1 := by
  change (l.zip l.tail).length = l.length - 1; simp [List.length_zip]

private lemma pathEdges_append_singleton {S : Type*} (l : List S) (hne : l ≠ []) (z : S) :
    pathEdges (l ++ [z]) = pathEdges l ++ [(l.getLast hne, z)] := by
  induction l with
  | nil => contradiction
  | cons a t ih => cases t with
    | nil => rw [List.singleton_append, pathEdges_cons_cons, pathEdges_singleton,
        pathEdges_singleton, List.nil_append, List.getLast_singleton]
    | cons b t₁ =>
      have ih' := ih (List.cons_ne_nil b t₁)
      change (a, b) :: pathEdges ((b :: t₁) ++ [z]) = _
      rw [ih', List.getLast_cons (List.cons_ne_nil b t₁)]; rfl

private lemma pathEdges_singleton_append {S : Type*} (a : S) (l : List S) (hne : l ≠ []) :
    pathEdges (a :: l) = (a, l.head hne) :: pathEdges l := by
  cases l with | nil => contradiction | cons b t => rfl

private lemma perfectCanonicalPath_ne_nil {E I F : Finset (U × V)}
    (hI : IsPerfectMatching E I) (hF : IsPerfectMatching E F) :
    perfectCanonicalPath hI hF ≠ [] := fun h => by
  have hh := perfectCanonicalPath_head? hI hF; rw [h] at hh; simp at hh

private lemma jsvPath_head_perfect {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (I F : MatchingState E) :
    (perfectCanonicalPath (isPerfectMatching_toPerfect hE I)
      (isPerfectMatching_toPerfect hE F)).head (perfectCanonicalPath_ne_nil _ _) =
        toPerfectState hE I := by
  have hh := perfectCanonicalPath_head? (isPerfectMatching_toPerfect hE I)
    (isPerfectMatching_toPerfect hE F)
  rw [List.head?_eq_some_head (perfectCanonicalPath_ne_nil _ _)] at hh
  exact Option.some.inj hh

private lemma jsvPath_last_perfect {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (I F : MatchingState E) :
    (perfectCanonicalPath (isPerfectMatching_toPerfect hE I)
      (isPerfectMatching_toPerfect hE F)).getLast (perfectCanonicalPath_ne_nil _ _) =
        toPerfectState hE F := by
  have hl := perfectCanonicalPath_getLast? (isPerfectMatching_toPerfect hE I)
    (isPerfectMatching_toPerfect hE F)
  rw [List.getLast?_eq_some_getLast (perfectCanonicalPath_ne_nil _ _)] at hl
  exact Option.some.inj hl

/-- `jsvPath hE I F` starts at `I`. -/
@[simp] theorem jsvPath_head? {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (I F : MatchingState E) : (jsvPath hE I F).head? = some I := by
  classical
  by_cases hIF : I = F
  · simp [jsvPath, hIF]
  · by_cases hIP : IsPerfectMatching E I.1
    · simp only [jsvPath, hIF, hIP, ↓reduceIte, List.nil_append]
      rw [List.head?_append_of_ne_nil _ (perfectCanonicalPath_ne_nil _ _),
        perfectCanonicalPath_head?]
      exact congrArg some (Subtype.ext (toPerfect_eq_self hE hIP))
    · simp [jsvPath, hIF, hIP]

/-- `jsvPath hE I F` ends at `F`. -/
@[simp] theorem jsvPath_getLast? {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (I F : MatchingState E) : (jsvPath hE I F).getLast? = some F := by
  classical
  by_cases hIF : I = F
  · simp [jsvPath, hIF]
  · by_cases hFP : IsPerfectMatching E F.1
    · simp only [jsvPath, hIF, hFP, ↓reduceIte, List.append_nil]
      rw [List.getLast?_append_of_ne_nil _ (perfectCanonicalPath_ne_nil _ _),
        perfectCanonicalPath_getLast?]
      exact congrArg some (Subtype.ext (toPerfect_eq_self hE hFP))
    · simp [jsvPath, hIF, hFP]

private lemma mem_pathEdges_indices {S : Type*} {l : List S} {e : S × S}
    (he : e ∈ pathEdges l) : ∃ i : ℕ, ∃ hi : i + 1 < l.length, e = (l[i], l[i + 1]) := by
  induction l with
  | nil => rw [pathEdges_nil] at he; simp at he
  | cons a t ih => cases t with
    | nil => rw [pathEdges_singleton] at he; simp at he
    | cons b t₁ =>
      rw [pathEdges_cons_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact ⟨0, by simp, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := ih he'
        exact ⟨i + 1, by simpa using Nat.succ_lt_succ hi, rfl⟩

private lemma fst_mem_of_mem_pathEdges {S : Type*} {l : List S} {e : S × S}
    (he : e ∈ pathEdges l) : e.1 ∈ l := by
  obtain ⟨i, hi, rfl⟩ := mem_pathEdges_indices he; exact List.getElem_mem (by omega)

private lemma pathEdges_nodup_of_nodup {S : Type*} {l : List S} (hl : l.Nodup) :
    (pathEdges l).Nodup := by
  induction l with
  | nil => rw [pathEdges_nil]; simp
  | cons a t ih => cases t with
    | nil => rw [pathEdges_singleton]; simp
    | cons b t₁ =>
      rw [pathEdges_cons_cons, List.nodup_cons]
      exact ⟨fun h => (List.nodup_cons.mp hl).1 (fst_mem_of_mem_pathEdges h), ih hl.tail⟩

private lemma pathEdges_jsvPath_subset {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    {I F : MatchingState E} (hIF : I ≠ F) {e : MatchingState E × MatchingState E}
    (he : e ∈ pathEdges (jsvPath hE I F)) :
    (¬ IsPerfectMatching E I.1 ∧ e = (I, toPerfectState hE I)) ∨
    e ∈ pathEdges (perfectCanonicalPath (isPerfectMatching_toPerfect hE I)
      (isPerfectMatching_toPerfect hE F)) ∨
    (¬ IsPerfectMatching E F.1 ∧ e = (toPerfectState hE F, F)) := by
  classical
  have hne := perfectCanonicalPath_ne_nil (isPerfectMatching_toPerfect hE I)
    (isPerfectMatching_toPerfect hE F)
  simp only [jsvPath, hIF, ↓reduceIte] at he
  by_cases hIP : IsPerfectMatching E I.1 <;> by_cases hFP : IsPerfectMatching E F.1
  · simp only [hIP, hFP, ↓reduceIte, List.nil_append, List.append_nil] at he
    exact Or.inr (Or.inl he)
  · simp only [hIP, hFP, ↓reduceIte, List.nil_append] at he
    rw [pathEdges_append_singleton _ hne, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨hFP, by rw [jsvPath_last_perfect]⟩)
  · simp only [hIP, hFP, ↓reduceIte, List.append_nil, List.singleton_append] at he
    rw [pathEdges_singleton_append _ _ hne, List.mem_cons] at he
    rcases he with rfl | he
    · exact Or.inl ⟨hIP, by rw [jsvPath_head_perfect]⟩
    · exact Or.inr (Or.inl he)
  · simp only [hIP, hFP, ↓reduceIte, List.singleton_append] at he
    have hne' : (I :: perfectCanonicalPath (isPerfectMatching_toPerfect hE I)
        (isPerfectMatching_toPerfect hE F)) ≠ [] := List.cons_ne_nil _ _
    rw [pathEdges_append_singleton _ hne', List.mem_append, List.mem_singleton,
      pathEdges_singleton_append _ _ hne, List.mem_cons] at he
    rcases he with (rfl | he) | rfl
    · exact Or.inl ⟨hIP, by rw [jsvPath_head_perfect]⟩
    · exact Or.inr (Or.inl he)
    · refine Or.inr (Or.inr ⟨hFP, ?_⟩)
      rw [List.getLast_cons hne, jsvPath_last_perfect]

/-- `jsvPath hE I F` traverses no directed edge more than once. -/
theorem jsvPath_edges_nodup {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (I F : MatchingState E) : (pathEdges (jsvPath hE I F)).Nodup := by
  classical
  by_cases hIF : I = F
  · simp only [jsvPath, hIF, ↓reduceIte, pathEdges_singleton]; simp
  · set γ := perfectCanonicalPath (isPerfectMatching_toPerfect hE I)
      (isPerfectMatching_toPerfect hE F)
    have hne : γ ≠ [] := perfectCanonicalPath_ne_nil _ _
    have hnodup_γ : γ.Nodup := perfectCanonicalPath_nodup (isPerfectMatching_toPerfect hE I)
      (isPerfectMatching_toPerfect hE F)
    have hpe_nodup := pathEdges_nodup_of_nodup hnodup_γ
    have hentry : ¬ IsPerfectMatching E I.1 → (I, toPerfectState hE I) ∉ pathEdges γ := by
      intro _ he; obtain ⟨i, hi, heq⟩ := mem_pathEdges_indices he
      have h0' : γ[0]'(List.length_pos_of_ne_nil hne) = toPerfectState hE I := by
        rw [← List.head_eq_getElem_zero]; exact jsvPath_head_perfect hE I F
      have h0 : (fun j : Fin γ.length => γ[j]) ⟨0, List.length_pos_of_ne_nil hne⟩ =
          toPerfectState hE I := h0'
      have h1 : (fun j : Fin γ.length => γ[j]) ⟨i + 1, hi⟩ = toPerfectState hE I :=
        congrArg Prod.snd heq.symm
      have hidx := List.nodup_iff_injective_getElem.mp hnodup_γ (h0.trans h1.symm)
      simp at hidx
    have hexit : ¬ IsPerfectMatching E F.1 → (toPerfectState hE F, F) ∉ pathEdges γ := by
      intro _ he; obtain ⟨i, hi, heq⟩ := mem_pathEdges_indices he
      have hpos : 0 < γ.length := List.length_pos_of_ne_nil hne
      have hl' : γ[γ.length - 1]'(Nat.sub_lt hpos Nat.one_pos) = toPerfectState hE F := by
        rw [← List.getLast_eq_getElem]; exact jsvPath_last_perfect hE I F
      have hl : (fun j : Fin γ.length => γ[j]) ⟨γ.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ =
          toPerfectState hE F := hl'
      have h1 : (fun j : Fin γ.length => γ[j]) ⟨i, Nat.lt_of_succ_lt hi⟩ = toPerfectState hE F :=
        congrArg Prod.fst heq.symm
      have hidx := List.nodup_iff_injective_getElem.mp hnodup_γ (hl.trans h1.symm)
      simp only [Fin.mk.injEq] at hidx; omega
    have he_ne : ¬ IsPerfectMatching E I.1 →
        (I, toPerfectState hE I) ≠ (toPerfectState hE F, F) := fun hIP h => by
      have hEq : I = toPerfectState hE F := congrArg Prod.fst h
      rw [hEq] at hIP
      exact hIP (isPerfectMatching_toPerfect hE F)
    dsimp only [jsvPath]; simp only [hIF, ↓reduceIte]
    by_cases hIP : IsPerfectMatching E I.1 <;> by_cases hFP : IsPerfectMatching E F.1
    · simp only [hIP, hFP, ↓reduceIte, List.nil_append, List.append_nil]; exact hpe_nodup
    · simp only [hIP, hFP, ↓reduceIte, List.nil_append]
      rw [pathEdges_append_singleton _ hne, List.nodup_append]
      exact ⟨hpe_nodup, List.nodup_singleton _, fun _ ha _ hb => by
        rw [List.mem_singleton.mp hb, jsvPath_last_perfect]; exact fun h => hexit hFP (h ▸ ha)⟩
    · simp only [hIP, hFP, ↓reduceIte, List.append_nil, List.singleton_append]
      rw [pathEdges_singleton_append _ _ hne, List.nodup_cons]
      exact ⟨by rw [jsvPath_head_perfect]; exact hentry hIP, hpe_nodup⟩
    · simp only [hIP, hFP, ↓reduceIte, List.singleton_append]
      have hne' : I :: γ ≠ [] := List.cons_ne_nil _ _
      rw [pathEdges_append_singleton _ hne', List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, fun _ ha _ hb => ?_⟩
      · rw [pathEdges_singleton_append _ _ hne, List.nodup_cons]
        exact ⟨by rw [jsvPath_head_perfect]; exact hentry hIP, hpe_nodup⟩
      · rw [List.mem_singleton.mp hb, List.getLast_cons hne, jsvPath_last_perfect]
        rw [pathEdges_singleton_append _ _ hne, List.mem_cons] at ha
        rcases ha with rfl | ha
        · rw [jsvPath_head_perfect]; exact he_ne hIP
        · exact fun h => hexit hFP (h ▸ ha)

/-- Every consecutive transition along `jsvPath hE I F` is a valid `matchingAdj E` move. -/
theorem jsvPath_adj {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (I F : MatchingState E) : ∀ e ∈ pathEdges (jsvPath hE I F), matchingAdj E e.1 e.2 := by
  classical
  by_cases hIF : I = F
  · simp only [jsvPath, hIF, ↓reduceIte, pathEdges_singleton]; simp
  · intro e he
    rcases pathEdges_jsvPath_subset hE hIF he with ⟨hIP, rfl⟩ | he | ⟨hFP, rfl⟩
    · rcases I.2 with hP | ⟨u, v, hN⟩
      · exact absurd hP hIP
      · exact matchingAdj_toPerfect hE hN
    · exact perfectCanonicalPath_adj _ _ _ he
    · rcases F.2 with hP | ⟨u, v, hN⟩
      · exact absurd hP hFP
      · exact matchingAdj_toPerfect_symm hE hN

/-- Length bound on `jsvPath hE I F`: at most `2 * |U| + 2` edges, hence at most `4 * |U|` when
`U` is nonempty. -/
theorem jsvPath_length_le {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (I F : MatchingState E) :
    (pathEdges (jsvPath hE I F)).length ≤ 2 * Fintype.card U + 2 ∧
    (1 ≤ Fintype.card U → (pathEdges (jsvPath hE I F)).length ≤ 4 * Fintype.card U) := by
  classical
  have h1 : (pathEdges (jsvPath hE I F)).length ≤ 2 * Fintype.card U + 2 := by
    by_cases hIF : I = F
    · simp only [jsvPath, hIF, ↓reduceIte, pathEdges_singleton]; simp
    · rw [pathEdges_length]
      have hperf := perfectCanonicalPath_length_le (isPerfectMatching_toPerfect hE I)
        (isPerfectMatching_toPerfect hE F)
      rw [pathEdges_length] at hperf
      have hne := perfectCanonicalPath_ne_nil (isPerfectMatching_toPerfect hE I)
        (isPerfectMatching_toPerfect hE F)
      have hpos : 1 ≤ (perfectCanonicalPath (isPerfectMatching_toPerfect hE I)
          (isPerfectMatching_toPerfect hE F)).length := List.length_pos_of_ne_nil hne
      dsimp only [jsvPath]; simp only [hIF, ↓reduceIte, List.length_append]
      split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega
  exact ⟨h1, fun hn => by omega⟩

private lemma matchingMetropolisKernel_pos_of_adj {E : Finset (U × V)}
    {w : U → V → ℝ} (hw : ∀ u v, 0 < w u v) {x y : MatchingState E}
    (hadj : matchingAdj E x y) : 0 < matchingMetropolisKernel E w x y := by
  classical
  have hne : x ≠ y := hadj.1
  let _ : DecidableRel (matchingAdj E) := Classical.decRel _
  change (if x = y then 1 - ∑ z ∈ Finset.univ.erase x,
      uniformAdjProposal (matchingAdj E) (max 1 (E.card : ℝ)) x z *
        min 1 (stateWeight E w z / stateWeight E w x)
    else uniformAdjProposal (matchingAdj E) (max 1 (E.card : ℝ)) x y *
      min 1 (stateWeight E w y / stateWeight E w x)) > 0
  simp only [hne, ite_false]
  change (if x = y then _ else if matchingAdj E x y then 1 / max 1 (E.card : ℝ) else 0) * _ > 0
  simp only [hne, ↓reduceIte, hadj]
  have hD : (0 : ℝ) < max 1 (E.card : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hWpos : ∀ z : MatchingState E, 0 < stateWeight E w z := fun z => by
    change (if hP : IsPerfectMatching E z.1 then (1 : ℝ) else
        w (Classical.choose (exists_holes_of_not_perfect z hP)).1
          (Classical.choose (exists_holes_of_not_perfect z hP)).2) > 0
    split_ifs
    · exact zero_lt_one
    · exact hw _ _
  exact mul_pos (div_pos zero_lt_one hD) (lt_min zero_lt_one (div_pos (hWpos y) (hWpos x)))

/-- Full canonical path system `Γ` on `MatchingState E` for `matchingMetropolisKernel E w`. -/
noncomputable def jsvCanonicalPathSystem {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (w : U → V → ℝ) (hw : ∀ u v, 0 < w u v) :
    CanonicalPathSystem (matchingMetropolisKernel E w) where
  path := jsvPath hE
  head_eq := jsvPath_head? hE
  getLast_eq := jsvPath_getLast? hE
  edges_nodup := jsvPath_edges_nodup hE
  edge_pos := fun I F e he => matchingMetropolisKernel_pos_of_adj hw (jsvPath_adj hE I F e he)

/-- Unfolding lemma for the path map of `jsvCanonicalPathSystem`. -/
@[simp] theorem jsvCanonicalPathSystem_path {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (w : U → V → ℝ) (hw : ∀ u v, 0 < w u v) :
    (jsvCanonicalPathSystem hE w hw).path = jsvPath hE := by dsimp only [jsvCanonicalPathSystem]

end PerfectCompletionAndPaths


section ComplementaryEncoding

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

private noncomputable def replaceHole (A : Finset (U × V)) (u_new : U) (e_old : U × V) :
    Finset (U × V) :=
  if h : ∃ v : V, (u_new, v) ∈ A then insert e_old (A.erase (u_new, Classical.choose h)) else A

private lemma replaceHole_spec {E A : Finset (U × V)} {u_old u_new : U} {v_old : V}
    (hN : IsNearPerfectMatching E A u_old v_old) (he : (u_old, v_old) ∈ E) (hu : u_new ≠ u_old) :
    ∃ v_new : V, IsNearPerfectMatching E (replaceHole A u_new (u_old, v_old)) u_new v_new ∧
      replaceHole (replaceHole A u_new (u_old, v_old)) u_old (u_new, v_new) = A := by
  classical
  have hmem_fst : u_new ∈ A.image Prod.fst := hN.2.1 ▸ Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩
  obtain ⟨⟨a, v₀⟩, haA, rfl⟩ := Finset.mem_image.mp hmem_fst
  have hex : ∃ v : V, (a, v) ∈ A := ⟨v₀, haA⟩
  set v_new := Classical.choose hex
  have hv_mem : (a, v_new) ∈ A := Classical.choose_spec hex
  have hB : replaceHole A a (u_old, v_old) = insert (u_old, v_old) (A.erase (a, v_new)) := by
    dsimp only [replaceHole]; rw [dite_eq_left hex]
  have hv_ne : v_new ≠ v_old := fun h =>
    (Finset.mem_erase.mp (hN.2.2 ▸ Finset.mem_image.mpr ⟨_, hv_mem, rfl⟩)).1 h
  have hu_nA : ∀ v, (u_old, v) ∉ A := fun v h =>
    (Finset.mem_erase.mp (hN.2.1 ▸ Finset.mem_image.mpr ⟨_, h, rfl⟩)).1 rfl
  have hv_nA : ∀ u, (u, v_old) ∉ A := fun u h =>
    (Finset.mem_erase.mp (hN.2.2 ▸ Finset.mem_image.mpr ⟨_, h, rfl⟩)).1 rfl
  have hB_near : IsNearPerfectMatching E (replaceHole A a (u_old, v_old)) a v_new := by
    rw [hB]
    refine ⟨⟨Finset.insert_subset he (Finset.Subset.trans (Finset.erase_subset _ _) hN.1.1),
      ?_, ?_⟩, ?_, ?_⟩
    · intro e₁ h₁ e₂ h₂ hf
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · rfl
      · rcases e₂ with ⟨x₂, y₂⟩; dsimp at hf; subst hf
        exact absurd (Finset.erase_subset _ _ h₂') (hu_nA _)
      · rcases e₁ with ⟨x₁, y₁⟩; dsimp at hf; subst hf
        exact absurd (Finset.erase_subset _ _ h₁') (hu_nA _)
      · exact hN.1.2.1 e₁ (Finset.erase_subset _ _ h₁') e₂ (Finset.erase_subset _ _ h₂') hf
    · intro e₁ h₁ e₂ h₂ hs
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · rfl
      · rcases e₂ with ⟨x₂, y₂⟩; dsimp at hs; subst hs
        exact absurd (Finset.erase_subset _ _ h₂') (hv_nA _)
      · rcases e₁ with ⟨x₁, y₁⟩; dsimp at hs; subst hs
        exact absurd (Finset.erase_subset _ _ h₁') (hv_nA _)
      · exact hN.1.2.2 e₁ (Finset.erase_subset _ _ h₁') e₂ (Finset.erase_subset _ _ h₂') hs
    · ext x; simp only [Finset.image_insert, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro (rfl | ⟨e, ⟨hne, heA⟩, rfl⟩)
        · exact hu.symm
        · exact fun hx => hne (hN.1.2.1 e heA (a, v_new) hv_mem hx)
      · intro hxa; by_cases hxu : x = a
        · exact absurd hxu hxa
        · by_cases hxo : x = u_old
          · exact Or.inl hxo
          · obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp
              (hN.2.1 ▸ Finset.mem_erase.mpr ⟨hxo, Finset.mem_univ x⟩)
            exact Or.inr ⟨e, ⟨fun h => hxa (congrArg Prod.fst h), heA⟩, rfl⟩
    · ext y; simp only [Finset.image_insert, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
        Finset.mem_univ, and_true]
      constructor
      · rintro (rfl | ⟨e, ⟨hne, heA⟩, rfl⟩)
        · exact hv_ne.symm
        · exact fun hy => hne (hN.1.2.2 e heA (a, v_new) hv_mem hy)
      · intro hyb; by_cases hyo : y = v_old
        · exact Or.inl hyo
        · obtain ⟨e, heA, rfl⟩ := Finset.mem_image.mp
              (hN.2.2 ▸ Finset.mem_erase.mpr ⟨hyo, Finset.mem_univ y⟩)
          exact Or.inr ⟨e, ⟨fun h => hyb (congrArg Prod.snd h), heA⟩, rfl⟩
  refine ⟨v_new, hB_near, ?_⟩
  have hex' : ∃ v : V, (u_old, v) ∈ replaceHole A a (u_old, v_old) :=
    ⟨v_old, hB ▸ Finset.mem_insert_self _ _⟩
  have hv'_eq : Classical.choose hex' = v_old :=
    congrArg Prod.snd (hB_near.1.2.1 _ (Classical.choose_spec hex') (u_old, v_old)
      (hB ▸ Finset.mem_insert_self _ _) rfl)
  change (if h : ∃ v : V, (u_old, v) ∈ replaceHole A a (u_old, v_old) then
      insert (a, v_new) ((replaceHole A a (u_old, v_old)).erase (u_old, Classical.choose h))
    else replaceHole A a (u_old, v_old)) = A
  rw [dite_eq_left hex', hv'_eq, hB]
  rw [Finset.erase_insert (fun h => hu_nA v_old (Finset.erase_subset _ _ h)),
    Finset.insert_erase hv_mem]

private lemma toPerfect_erase_unique {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    {x : MatchingState E} {I' : Finset (U × V)} (hI' : IsPerfectMatching E I')
    (heq : toPerfect hE x = I') {u : U} {v : V} (hN : IsNearPerfectMatching E x.1 u v) :
    x.1 = I'.erase (u, perfectEquiv hI' u) := by
  have hval : I' = insert (u, v) x.1 := heq.symm.trans (toPerfect_of_isNearPerfectMatching hE hN)
  have hv : perfectEquiv hI' u = v :=
    (mem_iff_perfectEquiv hI' u v).mp (hval ▸ Finset.mem_insert_self _ _)
  have hnot : (u, v) ∉ x.1 := fun h =>
    (Finset.mem_erase.mp (hN.2.1 ▸ Finset.mem_image.mpr ⟨_, h, rfl⟩)).1 rfl
  rw [hv, hval, Finset.erase_insert hnot]

/-- Complementary-matching transition encoding `η_e(I, F) ∈ Ω(E)` for any canonical-path
edge `e = (M, M')` along `jsvPath hE I F`. -/
noncomputable def jsvTransitionEncode {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (e : MatchingState E × MatchingState E) (I F : MatchingState E) : MatchingState E :=
  let _ : Decidable (IsPerfectMatching E I.1) := Classical.propDecidable _
  let _ : Decidable (IsPerfectMatching E F.1) := Classical.propDecidable _
  let _ : Decidable (IsPerfectMatching E e.1.1) := Classical.propDecidable _
  let _ : Decidable (IsPerfectMatching E e.2.1) := Classical.propDecidable _
  if he : e ∈ pathEdges (jsvPath hE I F) then
    if hIF : I = F then e.1
    else if hEntry : ¬ IsPerfectMatching E I.1 ∧ e = (I, toPerfectState hE I) then F
    else if hExit : ¬ IsPerfectMatching E F.1 ∧ e = (toPerfectState hE F, F) then I
    else
      let hI' := isPerfectMatching_toPerfect hE I
      let hF' := isPerfectMatching_toPerfect hE F
      let he' : e ∈ pathEdges (perfectCanonicalPath hI' hF') := by
        rcases pathEdges_jsvPath_subset hE hIF he with h | h | h
        · exact False.elim (hEntry h)
        · exact h
        · exact False.elim (hExit h)
      let barM₀ := complementaryPerfect hI' hF' he'
      if hPe : IsPerfectMatching E e.1.1 ∨ IsPerfectMatching E e.2.1 then
        if hPI : IsPerfectMatching E I.1 then barM₀
        else
          let p := Classical.choose (exists_holes_of_not_perfect I hPI)
          have hPbar : IsPerfectMatching E barM₀.1 := by
            obtain ⟨_, _, _, _, _, _, hstep⟩ := mem_pathEdges_perfectCanonicalPath hI' hF' he'
            obtain ⟨_, _, _, _, hStepPerf, _⟩ :=
              complementaryPerfectFinset_step hI' hF' _ _ _ _ hstep
            exact hStepPerf hPe
          let v := perfectEquiv hPbar p.1
          ⟨barM₀.1.erase (p.1, v), Or.inr ⟨p.1, v, isNearPerfectMatching_erase_of_isPerfectMatching
            hPbar ((mem_iff_perfectEquiv hPbar p.1 v).mpr rfl)⟩⟩
      else
        if hPI : IsPerfectMatching E I.1 then toPerfectState hE barM₀
        else
          let p := Classical.choose (exists_holes_of_not_perfect I hPI)
          have hNPbar : ∃ us : U, ∃ vbar : V,
              (e.1.1 \ e.2.1).image Prod.fst = {us} ∧
              IsNearPerfectMatching E barM₀.1 us vbar := by
            obtain ⟨_, _, _, _, _, _, hstep⟩ := mem_pathEdges_perfectCanonicalPath hI' hF' he'
            obtain ⟨_, _, _, _, _, hStepShift⟩ :=
              complementaryPerfectFinset_step hI' hF' _ _ _ _ hstep
            exact hStepShift (fun h => hPe (Or.inl h)) (fun h => hPe (Or.inr h))
          let us := Classical.choose hNPbar
          let vbar := Classical.choose (Classical.choose_spec hNPbar)
          if hEq : p.1 = us then barM₀
          else
            let hNbar := (Classical.choose_spec (Classical.choose_spec hNPbar)).2
            let B := replaceHole barM₀.1 p.1 (us, vbar)
            ⟨B, Or.inr ⟨p.1, Classical.choose (replaceHole_spec hNbar (hE _ _) hEq),
              (Classical.choose_spec (replaceHole_spec hNbar (hE _ _) hEq)).1⟩⟩
  else e.1

/-- Linear `5 * |U|` fiber multiplicity bound for `jsvTransitionEncode`: every pair `(e, η)`
encodes at most `5 * |U|` canonical-path source/target pairs `(I, F)`. -/
theorem card_fiber_jsvTransitionEncode_le {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    (e : MatchingState E × MatchingState E) (η : MatchingState E) :
    (Finset.univ.filter (fun p : MatchingState E × MatchingState E =>
      e ∈ pathEdges (jsvPath hE p.1 p.2) ∧ jsvTransitionEncode hE e p.1 p.2 = η)).card ≤
      5 * Fintype.card U := by
  classical
  set S := Finset.univ.filter (fun p : MatchingState E × MatchingState E =>
    e ∈ pathEdges (jsvPath hE p.1 p.2) ∧ jsvTransitionEncode hE e p.1 p.2 = η)
  rcases Nat.eq_zero_or_pos (Fintype.card U) with hn0 | hn_pos
  · have hEmpty : IsEmpty U := Fintype.card_eq_zero_iff.mp hn0
    suffices S = ∅ by rw [this, Finset.card_empty]; omega
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ⟨I, F⟩ hp
    have he := (Finset.mem_filter.mp hp).2.1
    have hadj := jsvPath_adj hE I F e he
    have h12 : e.1.1 = ∅ ∧ e.2.1 = ∅ := ⟨Finset.eq_empty_of_isEmpty _, Finset.eq_empty_of_isEmpty _⟩
    exact hadj.1 (Subtype.ext (h12.1.trans h12.2.symm))
  · let PEntry := fun p : MatchingState E × MatchingState E =>
      ¬ IsPerfectMatching E p.1.1 ∧ e = (p.1, toPerfectState hE p.1)
    let PExit := fun p : MatchingState E × MatchingState E =>
      ¬ IsPerfectMatching E p.2.1 ∧ e = (toPerfectState hE p.2, p.2)
    let S_entry := S.filter PEntry
    let S_exit := S.filter (fun p => ¬ PEntry p ∧ PExit p)
    let S_int := S.filter (fun p => ¬ PEntry p ∧ ¬ PExit p)
    have hS_sub : S ⊆ S_entry ∪ S_exit ∪ S_int := fun p hp => by
      simp only [Finset.mem_union, Finset.mem_filter, S_entry, S_exit, S_int]
      by_cases h1 : PEntry p <;> by_cases h2 : PExit p <;> simp [hp, h1, h2]
    have hS_entry_le : S_entry.card ≤ 1 := by
      refine (Finset.card_le_card (show S_entry ⊆ {(e.1, η)} from fun ⟨I, F⟩ hp => ?_)).trans
        (by simp)
      obtain ⟨hpS, hIP, heEq⟩ := Finset.mem_filter.mp hp
      obtain ⟨he, hEnc⟩ := (Finset.mem_filter.mp hpS).2
      have hIF : I ≠ F := fun h => by subst h; simp [jsvPath, pathEdges_singleton] at he
      have hη : F = η := by
        rw [← hEnc]; dsimp only [jsvTransitionEncode]
        rw [dite_eq_left_of_eq_true (eq_true he), dite_eq_right_of_eq_false (eq_false hIF),
          dite_eq_left_of_eq_true (eq_true ⟨hIP, heEq⟩)]
      rw [Finset.mem_singleton]; exact Prod.ext (congrArg Prod.fst heEq).symm hη
    have hS_exit_le : S_exit.card ≤ 1 := by
      refine (Finset.card_le_card (show S_exit ⊆ {(η, e.2)} from fun ⟨I, F⟩ hp => ?_)).trans
        (by simp)
      obtain ⟨hpS, hnEntry, hFP, heEq⟩ := Finset.mem_filter.mp hp
      obtain ⟨he, hEnc⟩ := (Finset.mem_filter.mp hpS).2
      have hIF : I ≠ F := fun h => by subst h; simp [jsvPath, pathEdges_singleton] at he
      have hη : I = η := by
        rw [← hEnc]; dsimp only [jsvTransitionEncode]
        rw [dite_eq_left_of_eq_true (eq_true he), dite_eq_right_of_eq_false (eq_false hIF),
          dite_eq_right_of_eq_false (eq_false hnEntry),
          dite_eq_left_of_eq_true (eq_true ⟨hFP, heEq⟩)]
      rw [Finset.mem_singleton]; exact Prod.ext hη (congrArg Prod.snd heEq).symm
    let us_cand := Classical.choose
      (show ∃ u : U, True from ⟨(Fintype.card_pos_iff.mp hn_pos).some, trivial⟩)
    let us_e : U := if h : ((e.1.1 \ e.2.1).image Prod.fst).Nonempty then Classical.choose h
      else us_cand
    let barM_rec : Finset (U × V) :=
      if IsPerfectMatching E e.1.1 ∨ IsPerfectMatching E e.2.1 then
        if IsPerfectMatching E η.1 then η.1 else toPerfect hE η
      else if hη : IsPerfectMatching E η.1 then
        η.1.erase (us_e, perfectEquiv hη us_e)
      else
        let pη := Classical.choose (exists_holes_of_not_perfect η hη)
        if pη.1 = us_e then η.1 else replaceHole η.1 us_e pη
    let pair_rec : Finset (U × V) × Finset (U × V) :=
      if hbar : IsMatchingState E barM_rec then decodePerfectPair e.1 e.2 ⟨barM_rec, hbar⟩
      else (∅, ∅)
    let I_rec : Finset (U × V) :=
      if hη : IsPerfectMatching E η.1 then pair_rec.1
      else if hI' : IsPerfectMatching E pair_rec.1 then
        pair_rec.1.erase ((Classical.choose (exists_holes_of_not_perfect η hη)).1,
          perfectEquiv hI' (Classical.choose (exists_holes_of_not_perfect η hη)).1)
      else ∅
    have hInt_rec : ∀ p ∈ S_int, p.1.1 = I_rec ∧ toPerfect hE p.2 = pair_rec.2 := by
      intro ⟨I, F⟩ hp
      obtain ⟨hpS, hnEntry, hnExit⟩ := Finset.mem_filter.mp hp
      obtain ⟨he, hEnc⟩ := (Finset.mem_filter.mp hpS).2
      have hIF : I ≠ F := fun h => by subst h; simp [jsvPath, pathEdges_singleton] at he
      have hI' := isPerfectMatching_toPerfect hE I
      have hF' := isPerfectMatching_toPerfect hE F
      have he' : e ∈ pathEdges (perfectCanonicalPath hI' hF') := by
        rcases pathEdges_jsvPath_subset hE hIF he with h | h | h
        · exact False.elim (hnEntry h)
        · exact h
        · exact False.elim (hnExit h)
      obtain ⟨done, hdone, c, hc, hdisj, _, hstep⟩ :=
        mem_pathEdges_perfectCanonicalPath hI' hF' he'
      let u₀ := canonicalFinsetMin (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      let hu₀ :=
        canonicalFinsetMin_mem (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
      obtain ⟨_, _, _, _, hStepPerf, hStepShift⟩ :=
        complementaryPerfectFinset_step hI' hF' hdone hc hdisj hu₀ hstep
      set barM₀ := complementaryPerfect hI' hF' he'
      have hDec := decodePerfectPair_complementaryPerfect hI' hF' he'
      have hEnc_eq : jsvTransitionEncode hE e I F = η := hEnc
      dsimp only [jsvTransitionEncode] at hEnc_eq
      rw [dite_eq_left_of_eq_true (eq_true he), dite_eq_right_of_eq_false (eq_false hIF),
        dite_eq_right_of_eq_false (eq_false hnEntry),
        dite_eq_right_of_eq_false (eq_false hnExit)] at hEnc_eq
      have hbar_eq : barM_rec = barM₀.1 ∧
          (∀ hPI : ¬ IsPerfectMatching E I.1,
            ∃ hη : ¬ IsPerfectMatching E η.1,
              (Classical.choose (exists_holes_of_not_perfect η hη)).1 =
                (Classical.choose (exists_holes_of_not_perfect I hPI)).1) ∧
          (IsPerfectMatching E I.1 ↔ IsPerfectMatching E η.1) := by
        by_cases hPe : IsPerfectMatching E e.1.1 ∨ IsPerfectMatching E e.2.1
        · have hPbar : IsPerfectMatching E barM₀.1 := hStepPerf hPe
          rw [dite_eq_left_of_eq_true (eq_true hPe)] at hEnc_eq
          by_cases hPI : IsPerfectMatching E I.1
          · rw [dite_eq_left_of_eq_true (eq_true hPI)] at hEnc_eq; subst hEnc_eq
            refine ⟨?_, fun h => absurd hPI h, ⟨fun _ => hPbar, fun _ => hPI⟩⟩
            dsimp only [barM_rec]
            rw [ite_eq_left hPe, ite_eq_left hPbar]
          · rw [dite_eq_right_of_eq_false (eq_false hPI)] at hEnc_eq; subst hEnc_eq
            set p := Classical.choose (exists_holes_of_not_perfect I hPI)
            set v := perfectEquiv hPbar p.1
            have hNη : IsNearPerfectMatching E (barM₀.1.erase (p.1, v)) p.1 v :=
              isNearPerfectMatching_erase_of_isPerfectMatching hPbar
                ((mem_iff_perfectEquiv hPbar p.1 v).mpr rfl)
            have hnotPη : ¬ IsPerfectMatching E (barM₀.1.erase (p.1, v)) := fun h =>
              not_isNearPerfectMatching_of_isPerfectMatching h p.1 v hNη
            let ηSt : MatchingState E := ⟨barM₀.1.erase (p.1, v), Or.inr ⟨p.1, v, hNη⟩⟩
            have htoP : toPerfect hE ηSt = barM₀.1 := by
              rw [toPerfect_of_isNearPerfectMatching hE hNη]
              exact Finset.insert_erase ((mem_iff_perfectEquiv hPbar p.1 v).mpr rfl)
            refine ⟨?_, fun _ => ⟨hnotPη, ?_⟩, ⟨fun h => absurd h hPI, fun h => absurd h hnotPη⟩⟩
            · dsimp only [barM_rec]
              rw [ite_eq_left hPe, ite_eq_right hnotPη]
              exact htoP
            · exact (isNearPerfectMatching_unique_holes
                (Classical.choose_spec (exists_holes_of_not_perfect ηSt hnotPη)) hNη).1
        · have hNPbar := hStepShift (fun h => hPe (Or.inl h)) (fun h => hPe (Or.inr h))
          obtain ⟨us₀, vbar₀, hus₀, hNbar₀⟩ := hNPbar
          have hus_eq : us_e = us₀ := by
            have hne : ((e.1.1 \ e.2.1).image Prod.fst).Nonempty := by
              rw [hus₀]; exact ⟨us₀, by simp⟩
            dsimp only [us_e]; rw [dite_eq_left_of_eq_true (eq_true hne)]
            have hm : Classical.choose hne ∈ ({us₀} : Finset U) :=
              hus₀ ▸ Classical.choose_spec hne
            exact Finset.mem_singleton.mp hm
          rw [dite_eq_right_of_eq_false (eq_false hPe)] at hEnc_eq
          by_cases hPI : IsPerfectMatching E I.1
          · rw [dite_eq_left_of_eq_true (eq_true hPI)] at hEnc_eq; subst hEnc_eq
            have hPη : IsPerfectMatching E (toPerfectState hE barM₀).1 :=
              isPerfectMatching_toPerfect hE barM₀
            have hbar_back : (toPerfect hE barM₀).erase (us_e, perfectEquiv hPη us_e) = barM₀.1 :=
              (toPerfect_erase_unique hE hPη rfl (hus_eq ▸ hNbar₀)).symm
            refine ⟨?_, fun h => absurd hPI h, ⟨fun _ => hPη, fun _ => hPI⟩⟩
            dsimp only [barM_rec]
            rw [ite_eq_right hPe, dite_eq_left hPη]
            exact hbar_back
          · rw [dite_eq_right_of_eq_false (eq_false hPI)] at hEnc_eq
            set p := Classical.choose (exists_holes_of_not_perfect I hPI)
            have hNP_enc : ∃ us vbar, (e.1.1 \ e.2.1).image Prod.fst = {us} ∧
                IsNearPerfectMatching E barM₀.1 us vbar := ⟨us₀, vbar₀, hus₀, hNbar₀⟩
            set us' := Classical.choose hNP_enc
            set vbar' := Classical.choose (Classical.choose_spec hNP_enc)
            have hNbar' := (Classical.choose_spec (Classical.choose_spec hNP_enc)).2
            have hus'_eq : us' = us₀ :=
              Finset.singleton_injective
                ((Classical.choose_spec (Classical.choose_spec hNP_enc)).1.symm.trans hus₀)
            have hvbar'_eq : vbar' = vbar₀ :=
              (isNearPerfectMatching_unique_holes hNbar' (hus'_eq ▸ hNbar₀)).2
            by_cases hp_eq : p.1 = us'
            · rw [dite_eq_left_of_eq_true (eq_true hp_eq)] at hEnc_eq; subst hEnc_eq
              have hnotPη : ¬ IsPerfectMatching E barM₀.1 := fun h =>
                not_isNearPerfectMatching_of_isPerfectMatching h _ _ hNbar₀
              have hchoose_eq : Classical.choose (exists_holes_of_not_perfect barM₀ hnotPη) =
                  (us₀, vbar₀) :=
                Prod.ext (isNearPerfectMatching_unique_holes
                  (Classical.choose_spec (exists_holes_of_not_perfect barM₀ hnotPη)) hNbar₀).1
                  (isNearPerfectMatching_unique_holes
                    (Classical.choose_spec (exists_holes_of_not_perfect barM₀ hnotPη)) hNbar₀).2
              refine ⟨?_, fun _ => ⟨hnotPη, ?_⟩, ⟨fun h => absurd h hPI, fun h => absurd h hnotPη⟩⟩
              · dsimp only [barM_rec]
                rw [ite_eq_right hPe, dite_eq_right hnotPη]
                rw [hchoose_eq, hus_eq]
                exact ite_eq_left (rfl : (us₀, vbar₀).1 = us₀)
              · rw [hchoose_eq, hp_eq, hus'_eq]
            · rw [dite_eq_right_of_eq_false (eq_false hp_eq)] at hEnc_eq; subst hEnc_eq
              have hspec := Classical.choose_spec (replaceHole_spec hNbar' (hE _ _) hp_eq)
              have hNη := hspec.1
              have hnotPη : ¬ IsPerfectMatching E (replaceHole barM₀.1 p.1 (us', vbar')) := fun h =>
                not_isNearPerfectMatching_of_isPerfectMatching h _ _ hNη
              let ηSt : MatchingState E := ⟨replaceHole barM₀.1 p.1 (us', vbar'),
                Or.inr ⟨p.1, Classical.choose (replaceHole_spec hNbar' (hE _ _) hp_eq), hNη⟩⟩
              have hchoose_eq : Classical.choose (exists_holes_of_not_perfect ηSt hnotPη) =
                  (p.1, Classical.choose (replaceHole_spec hNbar' (hE _ _) hp_eq)) :=
                Prod.ext (isNearPerfectMatching_unique_holes
                  (Classical.choose_spec (exists_holes_of_not_perfect ηSt hnotPη)) hNη).1
                  (isNearPerfectMatching_unique_holes
                    (Classical.choose_spec (exists_holes_of_not_perfect ηSt hnotPη)) hNη).2
              refine ⟨?_, fun _ => ⟨hnotPη, ?_⟩, ⟨fun h => absurd h hPI, fun h => absurd h hnotPη⟩⟩
              · dsimp only [barM_rec]
                rw [ite_eq_right hPe, dite_eq_right hnotPη]
                rw [hchoose_eq, hus_eq, ite_eq_right (show p.1 ≠ us₀ from hus'_eq ▸ hp_eq)]
                exact (congrArg (fun u => replaceHole (replaceHole barM₀.1 p.1 (us', vbar')) u
                  (p.1, Classical.choose (replaceHole_spec hNbar' (hE _ _) hp_eq)))
                  hus'_eq).symm.trans hspec.2
              · rw [hchoose_eq]
      have hpair_eq : pair_rec = (toPerfect hE I, toPerfect hE F) := by
        dsimp only [pair_rec]
        have hbar_st : IsMatchingState E barM_rec := hbar_eq.1 ▸ barM₀.2
        rw [dite_eq_left_of_eq_true (eq_true hbar_st)]
        have hsub_bar : (⟨barM_rec, hbar_st⟩ : MatchingState E) = barM₀ := Subtype.ext hbar_eq.1
        rw [hsub_bar]; exact hDec
      refine ⟨?_, by rw [hpair_eq]⟩
      dsimp only [I_rec]; rw [hpair_eq]
      by_cases hPI : IsPerfectMatching E I.1
      · have hPη := hbar_eq.2.2.mp hPI; rw [dite_eq_left_of_eq_true (eq_true hPη)]
        exact (toPerfect_eq_self hE hPI).symm
      · obtain ⟨hnotPη, hp_eq⟩ := hbar_eq.2.1 hPI
        rw [dite_eq_right_of_eq_false (eq_false hnotPη), dite_eq_left_of_eq_true (eq_true hI'),
          hp_eq]
        exact toPerfect_erase_unique hE hI' rfl
          (Classical.choose_spec (exists_holes_of_not_perfect I hPI))
    have hS_int_le : S_int.card ≤ Fintype.card U + 1 := by
      by_cases hne : S_int.Nonempty
      · obtain ⟨⟨I₀, F₀⟩, hp₀⟩ := hne
        have hF'_rec : IsPerfectMatching E pair_rec.2 :=
          (hInt_rec _ hp₀).2 ▸ isPerfectMatching_toPerfect hE F₀
        let encodeF : MatchingState E × MatchingState E → Option U := fun p =>
          if hPF : IsPerfectMatching E p.2.1 then none
          else some (Classical.choose (exists_holes_of_not_perfect p.2 hPF)).1
        have hinj : Set.InjOn encodeF (S_int : Set (MatchingState E × MatchingState E)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          have h1 := hInt_rec p₁ hp₁
          have h2 := hInt_rec p₂ hp₂
          have hIeq : p₁.1 = p₂.1 := Subtype.ext (h1.1.trans h2.1.symm)
          have hFeq : p₁.2 = p₂.2 := by
            dsimp only [encodeF] at heq
            by_cases hP1 : IsPerfectMatching E p₁.2.1 <;>
              by_cases hP2 : IsPerfectMatching E p₂.2.1
            · simp only [hP1, hP2, ↓reduceDIte] at heq
              exact Subtype.ext ((toPerfect_eq_self hE hP1).symm.trans
                (h1.2.trans (h2.2.symm.trans (toPerfect_eq_self hE hP2))))
            · simp only [hP1, hP2, ↓reduceDIte] at heq; cases heq
            · simp only [hP1, hP2, ↓reduceDIte] at heq; cases heq
            · simp only [hP1, hP2, ↓reduceDIte, Option.some.injEq] at heq
              have hN1 := Classical.choose_spec (exists_holes_of_not_perfect p₁.2 hP1)
              have hN2 := Classical.choose_spec (exists_holes_of_not_perfect p₂.2 hP2)
              have he1 := toPerfect_erase_unique hE hF'_rec h1.2 hN1
              have he2 := toPerfect_erase_unique hE hF'_rec h2.2 hN2
              exact Subtype.ext (he1.trans (heq ▸ he2.symm))
          exact Prod.ext hIeq hFeq
        calc S_int.card = (S_int.image encodeF).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (Option U) := Finset.card_le_univ _
          _ = Fintype.card U + 1 := Fintype.card_option
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    calc S.card ≤ (S_entry ∪ S_exit ∪ S_int).card := Finset.card_le_card hS_sub
      _ ≤ (S_entry ∪ S_exit).card + S_int.card := Finset.card_union_le _ _
      _ ≤ S_entry.card + S_exit.card + S_int.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 1 + 1 + (Fintype.card U + 1) := by omega
      _ ≤ 5 * Fintype.card U := by omega

end ComplementaryEncoding

section CongestionAndMixingTime

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

private lemma stateWeight_pos' (E : Finset (U × V)) {w : U → V → ℝ}
    (hw : ∀ u v, 0 < w u v) (x : MatchingState E) : 0 < stateWeight E w x := by
  classical
  change (if hP : IsPerfectMatching E x.1 then (1 : ℝ) else
    w (Classical.choose (exists_holes_of_not_perfect x hP)).1
      (Classical.choose (exists_holes_of_not_perfect x hP)).2) > 0
  split_ifs <;> [exact zero_lt_one; exact hw _ _]

/-- Congestion bound `ρ = 20 * R^2 * |U|^4` for `jsvCanonicalPathSystem` under a uniform
state-weight ratio bound `stateWeight E w x ≤ R * stateWeight E w y`. -/
theorem jsv_hasCongestionBound [Nonempty U] {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E)
    {w : U → V → ℝ} (hw : ∀ u v, 0 < w u v) {R : ℝ} (hR : 0 < R)
    (hRatio : ∀ x y : MatchingState E, stateWeight E w x ≤ R * stateWeight E w y) :
    HasCongestionBound (jsvCanonicalPathSystem hE w hw) (normalizedWeight (stateWeight E w))
      (20 * R ^ 2 * (Fintype.card U : ℝ) ^ 4) := by
  set n : ℕ := Fintype.card U
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hρ_pos : 0 < 20 * R ^ 2 * (n : ℝ) ^ 4 := by positivity
  refine ⟨hρ_pos, fun u v huv => ?_⟩
  set S := Finset.univ.filter (fun p : MatchingState E × MatchingState E =>
    (u, v) ∈ pathEdges (jsvPath hE p.1 p.2))
  suffices h : ∑ p ∈ S,
      normalizedWeight (stateWeight E w) p.1 * normalizedWeight (stateWeight E w) p.2 *
        ((pathEdges (jsvPath hE p.1 p.2)).length : ℝ) ≤
      20 * R ^ 2 * (n : ℝ) ^ 4 * (normalizedWeight (stateWeight E w) u *
        matchingMetropolisKernel E w u v) by
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr ?_ (fun p _ => rfl)
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  classical
  by_cases hSne : S.Nonempty
  · obtain ⟨⟨I₀, F₀⟩, hp₀⟩ := hSne
    have he₀ : (u, v) ∈ pathEdges (jsvPath hE I₀ F₀) := (Finset.mem_filter.mp hp₀).2
    have hadj : matchingAdj E u v := jsvPath_adj hE I₀ F₀ (u, v) he₀
    have hcard_UV : Fintype.card U = Fintype.card V :=
      Fintype.card_congr (perfectEquiv (isPerfectMatching_toPerfect hE I₀))
    have hE_eq : E = Finset.univ := Finset.eq_univ_iff_forall.mpr fun p => hE p.1 p.2
    have hE_card : E.card = n ^ 2 := by
      rw [hE_eq, Finset.card_univ, Fintype.card_prod, ← hcard_UV]; ring
    have hD_pos : (0 : ℝ) < max 1 (E.card : ℝ) := by positivity
    have hE_ge1 : (1 : ℝ) ≤ E.card := by
      rw [hE_card]; exact_mod_cast Nat.one_le_pow 2 n Fintype.card_pos
    have hmax_eq : max 1 (E.card : ℝ) = (n : ℝ) ^ 2 := by
      rw [max_eq_right hE_ge1, hE_card]; push_cast; rfl
    set W := stateWeight E w
    set Z : ℝ := ∑ y : MatchingState E, W y
    have hWpos : ∀ x : MatchingState E, 0 < W x := stateWeight_pos' E hw
    have hZ_pos : 0 < Z :=
      Finset.sum_pos (fun x _ => hWpos x) ⟨I₀, Finset.mem_univ _⟩
    have huv_val : matchingMetropolisKernel E w u v =
        (1 / (n : ℝ) ^ 2) * min 1 (W v / W u) := by
      let _ : DecidableRel (matchingAdj E) := Classical.decRel _
      change (if u = v then _ else uniformAdjProposal (matchingAdj E) (max 1 (E.card : ℝ)) u v *
        min 1 (W v / W u)) = _
      simp only [hadj.1, ↓reduceIte]
      change (if u = v then _ else if matchingAdj E u v then 1 / max 1 (E.card : ℝ) else 0) * _ = _
      simp only [hadj.1, ↓reduceIte, hadj, hmax_eq]
    have hnorm : ∀ x : MatchingState E, normalizedWeight W x = W x / Z := fun _ => rfl
    have hcap : normalizedWeight W u * matchingMetropolisKernel E w u v =
        min (W u) (W v) / (Z * (n : ℝ) ^ 2) := by
      rw [hnorm, huv_val]
      have hmin : W u * min 1 (W v / W u) = min (W u) (W v) := by
        rw [mul_min_of_nonneg _ _ (hWpos u).le, mul_one, mul_div_cancel₀ _ (hWpos u).ne']
      calc (W u / Z) * ((1 / (n : ℝ) ^ 2) * min 1 (W v / W u))
          = (W u * min 1 (W v / W u)) / (Z * (n : ℝ) ^ 2) := by ring
        _ = min (W u) (W v) / (Z * (n : ℝ) ^ 2) := by rw [hmin]
    have hterm : ∀ p ∈ S,
        normalizedWeight W p.1 * normalizedWeight W p.2 *
          ((pathEdges (jsvPath hE p.1 p.2)).length : ℝ) ≤
        4 * (n : ℝ) * R ^ 2 * min (W u) (W v) * W (jsvTransitionEncode hE (u, v) p.1 p.2) /
          Z ^ 2 := by
      intro p _
      have hlen : ((pathEdges (jsvPath hE p.1 p.2)).length : ℝ) ≤ 4 * (n : ℝ) := by
        exact_mod_cast (jsvPath_length_le hE p.1 p.2).2 Fintype.card_pos
      have hW1 : W p.1 ≤ R * min (W u) (W v) := le_min (hRatio p.1 u) (hRatio p.1 v) |>.trans
        (by rw [mul_min_of_nonneg _ _ hR.le])
      have hW2 : W p.2 ≤ R * W (jsvTransitionEncode hE (u, v) p.1 p.2) := hRatio _ _
      have hmin_nn : 0 ≤ min (W u) (W v) := le_min (hWpos u).le (hWpos v).le
      have hprod : W p.1 * W p.2 ≤
          R ^ 2 * min (W u) (W v) * W (jsvTransitionEncode hE (u, v) p.1 p.2) := by
        calc W p.1 * W p.2 ≤ (R * min (W u) (W v)) * (R * W _) :=
            mul_le_mul hW1 hW2 (hWpos _).le (by positivity)
          _ = R ^ 2 * min (W u) (W v) * W _ := by ring
      rw [hnorm, hnorm]
      calc (W p.1 / Z) * (W p.2 / Z) * ((pathEdges (jsvPath hE p.1 p.2)).length : ℝ)
          = (W p.1 * W p.2) * ((pathEdges (jsvPath hE p.1 p.2)).length : ℝ) / Z ^ 2 := by ring
        _ ≤ (R ^ 2 * min (W u) (W v) * W _) * (4 * (n : ℝ)) / Z ^ 2 := by
            gcongr; exact mul_nonneg (mul_nonneg (sq_nonneg R) hmin_nn) (hWpos _).le
        _ = 4 * (n : ℝ) * R ^ 2 * min (W u) (W v) * W _ / Z ^ 2 := by ring
    have hfiber : ∀ η : MatchingState E,
        ∑ p ∈ S.filter (fun p => jsvTransitionEncode hE (u, v) p.1 p.2 = η),
          (4 * (n : ℝ) * R ^ 2 * min (W u) (W v) * W η / Z ^ 2) ≤
        20 * R ^ 2 * (n : ℝ) ^ 2 * min (W u) (W v) * W η / Z ^ 2 := by
      intro η
      rw [Finset.sum_const, nsmul_eq_mul]
      have hfc : ((S.filter (fun p => jsvTransitionEncode hE (u, v) p.1 p.2 = η)).card : ℝ) ≤
          5 * (n : ℝ) := by
        have hsub : S.filter (fun p => jsvTransitionEncode hE (u, v) p.1 p.2 = η) ⊆
            Finset.univ.filter (fun p =>
              (u, v) ∈ pathEdges (jsvPath hE p.1 p.2) ∧
              jsvTransitionEncode hE (u, v) p.1 p.2 = η) := by
          intro p hp; obtain ⟨hpS, hpη⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpS).2, hpη⟩
        exact_mod_cast (Finset.card_le_card hsub).trans
          (card_fiber_jsvTransitionEncode_le hE (u, v) η)
      have hmin_nn : 0 ≤ min (W u) (W v) := le_min (hWpos u).le (hWpos v).le
      calc _ ≤ (5 * (n : ℝ)) * (4 * (n : ℝ) * R ^ 2 * min (W u) (W v) * W η / Z ^ 2) := by
            gcongr
            exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg R))
              hmin_nn) (hWpos η).le) (sq_nonneg Z)
        _ = 20 * R ^ 2 * (n : ℝ) ^ 2 * min (W u) (W v) * W η / Z ^ 2 := by ring
    calc ∑ p ∈ S, normalizedWeight W p.1 * normalizedWeight W p.2 *
          ((pathEdges (jsvPath hE p.1 p.2)).length : ℝ)
        ≤ ∑ p ∈ S, 4 * (n : ℝ) * R ^ 2 * min (W u) (W v) *
            W (jsvTransitionEncode hE (u, v) p.1 p.2) / Z ^ 2 :=
          Finset.sum_le_sum fun p hp => hterm p hp
      _ = ∑ η : MatchingState E,
            ∑ p ∈ S.filter (fun p => jsvTransitionEncode hE (u, v) p.1 p.2 = η),
              4 * (n : ℝ) * R ^ 2 * min (W u) (W v) * W η / Z ^ 2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
            (g := fun p => jsvTransitionEncode hE (u, v) p.1 p.2) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun η _ => Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
      _ ≤ ∑ η : MatchingState E,
            20 * R ^ 2 * (n : ℝ) ^ 2 * min (W u) (W v) * W η / Z ^ 2 :=
          Finset.sum_le_sum fun η _ => hfiber η
      _ = (20 * R ^ 2 * (n : ℝ) ^ 2 * min (W u) (W v) / Z ^ 2) * Z := by
          symm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun η _ => by ring
      _ = (20 * R ^ 2 * (n : ℝ) ^ 4) * (min (W u) (W v) / (Z * (n : ℝ) ^ 2)) := by
          field_simp [hZ_pos.ne', hn_pos.ne']
      _ = (20 * R ^ 2 * (n : ℝ) ^ 4) * (normalizedWeight W u * matchingMetropolisKernel E w u v) :=
          by rw [hcap]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
    have hπu : 0 ≤ normalizedWeight (stateWeight E w) u :=
      div_nonneg (stateWeight_pos' E hw u).le
        (Finset.sum_nonneg fun x _ => (stateWeight_pos' E hw x).le)
    exact mul_nonneg hρ_pos.le (mul_nonneg hπu huv.le)

/-- Congestion bound from uniform edge-weight bounds `c₁ ≤ w u v ≤ c₂` (`0 < c₁`), taking
`R = max 1 c₂ / min 1 c₁`. -/
theorem jsv_hasCongestionBound_of_weightBounds [Nonempty U] {E : Finset (U × V)}
    (hE : ∀ u v, (u, v) ∈ E) {w : U → V → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hw_bounds : ∀ u v, c₁ ≤ w u v ∧ w u v ≤ c₂) :
    let hw : ∀ u v, 0 < w u v := fun u v => lt_of_lt_of_le hc₁ (hw_bounds u v).1
    let R := max 1 c₂ / min 1 c₁
    HasCongestionBound (jsvCanonicalPathSystem hE w hw) (normalizedWeight (stateWeight E w))
      (20 * R ^ 2 * (Fintype.card U : ℝ) ^ 4) := by
  classical
  have hm_pos : 0 < min 1 c₁ := lt_min zero_lt_one hc₁
  have hM_ge : min 1 c₁ ≤ max 1 c₂ := (min_le_left 1 c₁).trans (le_max_left 1 c₂)
  have hR_pos : 0 < max 1 c₂ / min 1 c₁ := div_pos (lt_of_lt_of_le hm_pos hM_ge) hm_pos
  have hW_bounds : ∀ x : MatchingState E, min 1 c₁ ≤ stateWeight E w x ∧
      stateWeight E w x ≤ max 1 c₂ := fun x => by
    change min 1 c₁ ≤ (if hP : IsPerfectMatching E x.1 then (1 : ℝ) else
        w (Classical.choose (exists_holes_of_not_perfect x hP)).1
          (Classical.choose (exists_holes_of_not_perfect x hP)).2) ∧
      (if hP : IsPerfectMatching E x.1 then (1 : ℝ) else
        w (Classical.choose (exists_holes_of_not_perfect x hP)).1
          (Classical.choose (exists_holes_of_not_perfect x hP)).2) ≤ max 1 c₂
    split_ifs
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_right _ _).trans (hw_bounds _ _).1,
        (hw_bounds _ _).2.trans (le_max_right _ _)⟩
  refine jsv_hasCongestionBound hE _ hR_pos fun x y => ?_
  calc stateWeight E w x ≤ max 1 c₂ := (hW_bounds x).2
    _ = (max 1 c₂ / min 1 c₁) * min 1 c₁ := (div_mul_cancel₀ _ hm_pos.ne').symm
    _ ≤ (max 1 c₂ / min 1 c₁) * stateWeight E w y :=
        mul_le_mul_of_nonneg_left (hW_bounds y).1 hR_pos.le

/-- Upper bound `|Ω(E)| ≤ (|V| + 1) ^ |U|` on the matching state space. -/
theorem card_matchingState_le (E : Finset (U × V)) :
    Fintype.card (MatchingState E) ≤ (Fintype.card V + 1) ^ Fintype.card U := by
  classical
  let f : MatchingState E → (U → Option V) := fun M u =>
    if h : ∃ v : V, (u, v) ∈ M.1 then some (Classical.choose h) else none
  have hinj : Function.Injective f := fun M₁ M₂ h => Subtype.ext <| by
    have hmem : ∀ (M : MatchingState E) (u : U) (v : V), (u, v) ∈ M.1 ↔ f M u = some v := by
      intro M u v
      have hM : IsMatching E M.1 := M.2.elim (fun hP => hP.1) (fun ⟨_, _, hN⟩ => hN.1)
      dsimp only [f]; split_ifs with hex
      · constructor
        · intro huv
          have heq := hM.2.1 _ (Classical.choose_spec hex) _ huv rfl
          simp only [Prod.mk.injEq, true_and] at heq; rw [heq]
        · intro hsome; cases hsome; exact Classical.choose_spec hex
      · constructor
        · intro huv; exact False.elim (hex ⟨v, huv⟩)
        · intro hnone; cases hnone
    ext ⟨u, v⟩; rw [hmem M₁ u v, hmem M₂ u v, h]
  calc Fintype.card (MatchingState E) ≤ Fintype.card (U → Option V) :=
      Fintype.card_le_of_injective f hinj
    _ = (Fintype.card V + 1) ^ Fintype.card U := by simp

private lemma nonempty_nontrivial_matchingState [Nonempty U]
    (hcard : Fintype.card U = Fintype.card V) {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E) :
    Nontrivial (MatchingState E) := by
  let σ : U ≃ V := Fintype.equivOfCardEq hcard
  let I := Finset.univ.image (fun u : U => (u, σ u))
  have hI : IsPerfectMatching E I := by
    refine ⟨⟨fun e he => by rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩; exact hE u (σ u),
      fun e₁ h₁ e₂ h₂ hf => by
        rcases Finset.mem_image.mp h₁ with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨u₂, _, rfl⟩
        have : u₁ = u₂ := hf; subst this; rfl,
      fun e₁ h₁ e₂ h₂ hs => by
        rcases Finset.mem_image.mp h₁ with ⟨u₁, _, rfl⟩
        rcases Finset.mem_image.mp h₂ with ⟨u₂, _, rfl⟩
        rw [σ.injective hs]⟩, ?_, ?_⟩
    · ext u; simp [I]
    · ext v; simp only [I, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨(σ.symm v, v), ⟨σ.symm v, by simp⟩, rfl⟩
  let u₀ : U := Classical.arbitrary U
  have hN : IsNearPerfectMatching E (I.erase (u₀, σ u₀)) u₀ (σ u₀) :=
    isNearPerfectMatching_erase_of_isPerfectMatching hI
      (Finset.mem_image.mpr ⟨u₀, Finset.mem_univ _, rfl⟩)
  refine ⟨⟨⟨I, Or.inl hI⟩, ⟨I.erase (u₀, σ u₀), Or.inr ⟨u₀, σ u₀, hN⟩⟩, fun h => ?_⟩⟩
  have hEq : I = I.erase (u₀, σ u₀) := Subtype.ext_iff.mp h
  rw [← hEq] at hN; exact not_isNearPerfectMatching_of_isPerfectMatching hI u₀ (σ u₀) hN

/-- Total-variation convergence bound for `lazyChain (matchingMetropolisKernel E w)` on
complete bipartite graphs `E = U × V` with `|U| = |V| = n ≥ 1`. -/
theorem jsv_lazyChain_tvDist_le [Nonempty U] (hcard : Fintype.card U = Fintype.card V)
    {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E) {w : U → V → ℝ} (hw : ∀ u v, 0 < w u v)
    {R : ℝ} (hR : 0 < R)
    (hRatio : ∀ x y : MatchingState E, stateWeight E w x ≤ R * stateWeight E w y)
    (t : ℕ) (x : MatchingState E) :
    tvDist (fun y => (lazyChain (matchingMetropolisKernel E w) ^ t) x y)
      (normalizedWeight (stateWeight E w)) ≤
      (1 / 2 : ℝ) *
        Real.sqrt ((1 - normalizedWeight (stateWeight E w) x) /
          normalizedWeight (stateWeight E w) x) *
        Real.exp (-(t : ℝ) / (4 * (20 * R ^ 2 * (Fintype.card U : ℝ) ^ 4))) := by
  let _ : Nontrivial (MatchingState E) := nonempty_nontrivial_matchingState hcard hE
  obtain ⟨hP, hrev, _⟩ := matchingMetropolisKernel_isReversible E hw
  obtain ⟨hπ_prob, hπ_pos⟩ := normalizedWeight_isProbDist (stateWeight_pos' E hw)
  exact canonicalPaths_lazyChain_tvDist_le hP hrev hπ_prob hπ_pos
    (jsvCanonicalPathSystem hE w hw) (jsv_hasCongestionBound hE hw hR hRatio) t x

/-- Polynomial mixing-time upper bound `O(R^2 * n^4 * (log R + n log n + log(1/ε)))` for
`lazyChain (matchingMetropolisKernel E w)` on `K_{n,n}`. -/
theorem jsv_lazyChain_mixingTime_le [Nonempty U] (hcard : Fintype.card U = Fintype.card V)
    {E : Finset (U × V)} (hE : ∀ u v, (u, v) ∈ E) {w : U → V → ℝ} (hw : ∀ u v, 0 < w u v)
    {R : ℝ} (hR : 0 < R)
    (hRatio : ∀ x y : MatchingState E, stateWeight E w x ≤ R * stateWeight E w y)
    {ε : ℝ} (hε : 0 < ε) :
    mixingTime (lazyChain (matchingMetropolisKernel E w)) (normalizedWeight (stateWeight E w)) ε ≤
      ⌈(80 * R ^ 2 * (Fintype.card U : ℝ) ^ 4) *
        Real.log (Real.sqrt (R * ((Fintype.card U : ℝ) + 1) ^ Fintype.card U) / (2 * ε))⌉₊ := by
  let _ : Nontrivial (MatchingState E) := nonempty_nontrivial_matchingState hcard hE
  obtain ⟨hP, hrev, _⟩ := matchingMetropolisKernel_isReversible E hw
  obtain ⟨hπ_prob, hπ_pos⟩ := normalizedWeight_isProbDist (stateWeight_pos' E hw)
  have hcong := jsv_hasCongestionBound hE hw hR hRatio
  have hmix := canonicalPaths_lazyChain_mixingTime_le hP hrev hπ_prob hπ_pos
    (jsvCanonicalPathSystem hE w hw) hcong hε
  set m₀ := Finset.univ.inf' Finset.univ_nonempty (normalizedWeight (stateWeight E w))
  set K : ℝ := R * ((Fintype.card U : ℝ) + 1) ^ Fintype.card U
  have hm₀_pos : 0 < m₀ := by
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (normalizedWeight (stateWeight E w))
    change 0 < Finset.univ.inf' Finset.univ_nonempty (normalizedWeight (stateWeight E w))
    rw [hx₀]; exact hπ_pos x₀
  have hK_pos : 0 < K := by positivity
  have hm₀_ge : K⁻¹ ≤ m₀ := by
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (normalizedWeight (stateWeight E w))
    change K⁻¹ ≤ Finset.univ.inf' Finset.univ_nonempty (normalizedWeight (stateWeight E w))
    rw [hx₀]
    have hnorm : normalizedWeight (stateWeight E w) x₀ =
        stateWeight E w x₀ / ∑ y : MatchingState E, stateWeight E w y := rfl
    rw [hnorm]
    have hZ_le : ∑ y : MatchingState E, stateWeight E w y ≤ K * stateWeight E w x₀ := by
      calc ∑ y : MatchingState E, stateWeight E w y
          ≤ ∑ _y : MatchingState E, R * stateWeight E w x₀ :=
            Finset.sum_le_sum fun y _ => hRatio y x₀
        _ = (Fintype.card (MatchingState E) : ℝ) * (R * stateWeight E w x₀) := by simp
        _ ≤ (((Fintype.card V : ℝ) + 1) ^ Fintype.card U) * (R * stateWeight E w x₀) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast card_matchingState_le E)
              (mul_nonneg hR.le (stateWeight_pos' E hw x₀).le)
        _ = K * stateWeight E w x₀ := by simp only [K, hcard]; ring
    rw [le_div_iff₀ (Finset.sum_pos (fun y _ => stateWeight_pos' E hw y) ⟨x₀, Finset.mem_univ _⟩)]
    rw [inv_mul_le_iff₀ hK_pos]; exact hZ_le
  have harg_le : 1 / (2 * ε * Real.sqrt m₀) ≤ Real.sqrt K / (2 * ε) := by
    have hsqrt_le : Real.sqrt K⁻¹ ≤ Real.sqrt m₀ := Real.sqrt_le_sqrt hm₀_ge
    have hden_pos : 0 < 2 * ε * Real.sqrt K⁻¹ := by positivity
    calc 1 / (2 * ε * Real.sqrt m₀) ≤ 1 / (2 * ε * Real.sqrt K⁻¹) :=
          one_div_le_one_div_of_le hden_pos (by gcongr)
      _ = Real.sqrt K / (2 * ε) := by
          rw [Real.sqrt_inv]; field_simp
  have hlog_le : Real.log (1 / (2 * ε * Real.sqrt m₀)) ≤ Real.log (Real.sqrt K / (2 * ε)) :=
    Real.log_le_log (by positivity) harg_le
  refine hmix.trans (Nat.ceil_mono ?_)
  have hcoef_nn : 0 ≤ 4 * (20 * R ^ 2 * (Fintype.card U : ℝ) ^ 4) := by positivity
  calc 4 * (20 * R ^ 2 * (Fintype.card U : ℝ) ^ 4) * Real.log (1 / (2 * ε * Real.sqrt m₀))
      ≤ 4 * (20 * R ^ 2 * (Fintype.card U : ℝ) ^ 4) * Real.log (Real.sqrt K / (2 * ε)) :=
        mul_le_mul_of_nonneg_left hlog_le hcoef_nn
    _ = 80 * R ^ 2 * (Fintype.card U : ℝ) ^ 4 * Real.log (Real.sqrt K / (2 * ε)) := by ring

-- Non-degenerate witness on `K_{2,2}` with non-uniform weights `1/2 ≤ w ≤ 2` (`R = 4`)
example (t : ℕ) (x : MatchingState (Finset.univ : Finset (Fin 2 × Fin 2))) :
    let E : Finset (Fin 2 × Fin 2) := Finset.univ
    let w : Fin 2 → Fin 2 → ℝ := fun u v => if u = v then 2 else 1 / 2
    let hw : ∀ u v, 0 < w u v := fun u v => by dsimp [w]; split_ifs <;> norm_num
    let R := max 1 (2 : ℝ) / min 1 (1 / 2 : ℝ)
    HasCongestionBound (jsvCanonicalPathSystem (fun _ _ => Finset.mem_univ _) w hw)
      (normalizedWeight (stateWeight E w)) (20 * R ^ 2 * (Fintype.card (Fin 2) : ℝ) ^ 4) ∧
    tvDist (fun y => (lazyChain (matchingMetropolisKernel E w) ^ t) x y)
      (normalizedWeight (stateWeight E w)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((1 - normalizedWeight (stateWeight E w) x) /
          normalizedWeight (stateWeight E w) x) *
        Real.exp (-(t : ℝ) / (4 * (20 * R ^ 2 * (Fintype.card (Fin 2) : ℝ) ^ 4))) ∧
    mixingTime (lazyChain (matchingMetropolisKernel E w))
      (normalizedWeight (stateWeight E w)) (1 / 4 : ℝ) ≤
      ⌈(80 * R ^ 2 * (Fintype.card (Fin 2) : ℝ) ^ 4) *
        Real.log (Real.sqrt (R * ((Fintype.card (Fin 2) : ℝ) + 1) ^ Fintype.card (Fin 2)) /
          (2 * (1 / 4 : ℝ)))⌉₊ := by
  intro E w hw R
  have hwb : ∀ u v, (1 / 2 : ℝ) ≤ w u v ∧ w u v ≤ 2 := fun u v => by
    dsimp [w]; split_ifs <;> constructor <;> norm_num
  have hR_pos : 0 < R := by dsimp [R]; norm_num
  have hW_bounds : ∀ z : MatchingState E, min 1 (1 / 2 : ℝ) ≤ stateWeight E w z ∧
      stateWeight E w z ≤ max 1 (2 : ℝ) := fun z => by
    classical
    change min 1 (1 / 2 : ℝ) ≤ (if hP : IsPerfectMatching E z.1 then (1 : ℝ) else
        w (Classical.choose (exists_holes_of_not_perfect z hP)).1
          (Classical.choose (exists_holes_of_not_perfect z hP)).2) ∧
      (if hP : IsPerfectMatching E z.1 then (1 : ℝ) else
        w (Classical.choose (exists_holes_of_not_perfect z hP)).1
          (Classical.choose (exists_holes_of_not_perfect z hP)).2) ≤ max 1 (2 : ℝ)
    split_ifs
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨(min_le_right _ _).trans (hwb _ _).1, (hwb _ _).2.trans (le_max_right _ _)⟩
  have hRatio : ∀ z y : MatchingState E, stateWeight E w z ≤ R * stateWeight E w y := fun z y => by
    calc stateWeight E w z ≤ max 1 (2 : ℝ) := (hW_bounds z).2
      _ = R * min 1 (1 / 2 : ℝ) := by dsimp [R]; norm_num
      _ ≤ R * stateWeight E w y := mul_le_mul_of_nonneg_left (hW_bounds y).1 hR_pos.le
  exact ⟨jsv_hasCongestionBound_of_weightBounds (fun _ _ => Finset.mem_univ _) (by norm_num) hwb,
    jsv_lazyChain_tvDist_le rfl (fun _ _ => Finset.mem_univ _) hw hR_pos hRatio t x,
    jsv_lazyChain_mixingTime_le rfl (fun _ _ => Finset.mem_univ _) hw hR_pos hRatio
      (by norm_num)⟩

end CongestionAndMixingTime

end PaperLib.Computability.Complexity.BipartiteMatchingFdn.AlternatingCongestion
