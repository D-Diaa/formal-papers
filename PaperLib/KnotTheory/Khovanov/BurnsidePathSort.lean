module

public import PaperLib.KnotTheory.Khovanov.BurnsideCube
public import Mathlib.Data.Finset.Sort

/-!
# Burnside Cube-Path Sorting and `3`-Cube Coherence Extension

This module develops path-ordered composite spans in the Burnside `(2, 1)`-category
`PaperLib.KhovanovHomotopy.BurnsideTwoCat` along descending edge paths in the Boolean cube
`CubePoset n`, adjacent-swap `2`-isomorphisms built from `BurnsideCubeFunctor.faceIso`, and
Newman's-lemma bubble-sort coherence proving uniqueness of swap-generated `2`-isomorphisms under
`BurnsideCubeFunctor.IsThreeCubeCoherent`, working under standard Lean axioms.

## Main definitions

- `PaperLib.KhovanovHomotopy.invCount`, `PaperLib.KhovanovHomotopy.swapAdj`: inversion count and
  adjacent entry swap on lists of cube coordinates.
- `PaperLib.KhovanovHomotopy.transportSpan`, `PaperLib.KhovanovHomotopy.transportSpanIso`:
  vertex-equality transport of `1`-morphisms and `2`-isomorphisms in `BurnsideTwoCat`.
- `PaperLib.KhovanovHomotopy.pathSpan`, `PaperLib.KhovanovHomotopy.CubePathCond`,
  `PaperLib.KhovanovHomotopy.pathSpanAt`: path-ordered composite spans and path validity predicates.
- `PaperLib.KhovanovHomotopy.twoStepFaceIso`, `PaperLib.KhovanovHomotopy.swapAdjSpanIso`,
  `PaperLib.KhovanovHomotopy.swapAdjIso`: adjacent-swap `2`-isomorphisms on path spans.
- `PaperLib.KhovanovHomotopy.pathSpanAtSortIso`, `PaperLib.KhovanovHomotopy.pathSpanSortIso`,
  `PaperLib.KhovanovHomotopy.pathSpanIso`: canonical bubble-sort and path-comparison
  `2`-isomorphisms.
- `PaperLib.KhovanovHomotopy.SwapReachable`: inductive predicate characterizing swap-generated
  `2`-morphisms between `pathSpanAt` spans.

## Main results

- `PaperLib.KhovanovHomotopy.invCount_eq_zero_iff`,
  `PaperLib.KhovanovHomotopy.eq_sort_of_invCount_zero`: zero-inversion characterization of sorted
  coordinate lists.
- `PaperLib.KhovanovHomotopy.SwapReachable.eq_of_isThreeCubeCoherent`: uniqueness of
  swap-generated `2`-isomorphisms under `3`-cube hexagon coherence.
- `PaperLib.KhovanovHomotopy.pathSpanSortIso_swapAdj`,
  `PaperLib.KhovanovHomotopy.pathSpanIso_self`, `PaperLib.KhovanovHomotopy.pathSpanIso_symm`,
  `PaperLib.KhovanovHomotopy.pathSpanIso_trans`,
  `PaperLib.KhovanovHomotopy.pathSpanIso_swapAdj`: adjacent-swap invariance and groupoid laws under
  `3`-cube coherence.

## References

* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. 24 (2020), doi:10.2140/gt.2020.24.623.
* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. 27 (2014),
  983–1042.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Finset

namespace PaperLib.KhovanovHomotopy

/-! ### 1. Coordinate List Inversions and Adjacent Swaps -/

/-- Erasing `a` before taking set difference with `L.toFinset` equals taking set difference with
`(a :: L).toFinset`. -/
lemma sdiff_erase_eq {ι : Type*} [DecidableEq ι] (S : Finset ι) (a : ι) (L : List ι) :
    S.erase a \ L.toFinset = S \ (a :: L).toFinset := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert,
    not_or]; tauto

private abbrev BCF (n : ℕ) := BurnsideCubeFunctor n

private abbrev FS (n : ℕ) := Finset (Fin n)

private abbrev LFin (n : ℕ) := List (Fin n)

private abbrev Obj {n : ℕ} (F : BCF n) (S : FS n) : BurnsideTwoCat := F.obj (OrderDual.toDual S)

private lemma ec {n : ℕ} {S : FS n} {a : Fin n} (h : a ∈ S) : S.erase a ⋖ S :=
  erase_covBy_of_mem h

private lemma ec2 {n : ℕ} {S : FS n} {a b : Fin n} (hab : a ≠ b) (hb : b ∈ S) :
    (S.erase a).erase b ⋖ S.erase a := ec (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)

private lemma ec3 {n : ℕ} {S : FS n} {a b c : Fin n} (hac : a ≠ c) (hbc : b ≠ c) (hc : c ∈ S) :
    ((S.erase a).erase b).erase c ⋖ (S.erase a).erase b :=
  ec2 hbc (Finset.mem_erase.mpr ⟨hac.symm, hc⟩)

/-- Number of inversions in a list `L : List (Fin n)`. -/
@[expose] def invCount {n : ℕ} : List (Fin n) → ℕ
  | [] => 0
  | a :: xs => xs.countP (fun b ↦ decide (b < a)) + invCount xs

@[simp] theorem invCount_nil {n : ℕ} : invCount ([] : List (Fin n)) = 0 := rfl

@[simp] theorem invCount_cons {n : ℕ} (a : Fin n) (xs : List (Fin n)) :
    invCount (a :: xs) = xs.countP (fun b ↦ decide (b < a)) + invCount xs := rfl

/-- Characterization of zero inversions as sortedness `(· ≤ ·)`. -/
theorem invCount_eq_zero_iff {n : ℕ} (L : List (Fin n)) :
    invCount L = 0 ↔ L.Pairwise (· ≤ ·) := by
  induction L with
  | nil => simp
  | cons a xs ih => simp only [invCount_cons, Nat.add_eq_zero_iff, List.countP_eq_zero,
      decide_eq_true_eq, not_lt, List.pairwise_cons, ih]

/-- A duplicate-free list with zero inversions equals `(L.toFinset).sort (· ≤ ·)`. -/
theorem eq_sort_of_invCount_zero {n : ℕ} {L : List (Fin n)} (hnd : L.Nodup)
    (h0 : invCount L = 0) : L = L.toFinset.sort (· ≤ ·) :=
  ((List.toFinset_sort (· ≤ ·) hnd).mpr ((invCount_eq_zero_iff L).mp h0)).symm

/-- Swap the adjacent entries at positions `i` and `i + 1` (no-op if `i + 1 ≥ L.length`). -/
@[expose] def swapAdj {α : Type*} (L : List α) (i : ℕ) : List α := match i, L with
  | 0, a :: b :: xs => b :: a :: xs | i + 1, x :: xs => x :: swapAdj xs i | _, xs => xs

@[simp] theorem swapAdj_zero_cons {α : Type*} (a b : α) (xs : List α) :
    swapAdj (a :: b :: xs) 0 = b :: a :: xs := rfl

@[simp] theorem swapAdj_succ_cons {α : Type*} (x : α) (xs : List α) (i : ℕ) :
    swapAdj (x :: xs) (i + 1) = x :: swapAdj xs i := rfl

@[simp] theorem swapAdj_nil {α : Type*} (i : ℕ) :
    swapAdj ([] : List α) i = [] := by cases i <;> rfl

@[simp] theorem swapAdj_singleton {α : Type*} (a : α) (i : ℕ) :
    swapAdj [a] i = [a] := by cases i <;> simp [swapAdj]

@[simp] theorem swapAdj_length {α : Type*} :
    ∀ (L : List α) (i : ℕ), (swapAdj L i).length = L.length
  | [], _ | [_], _ => by simp | _ :: _ :: _, 0 => rfl
  | _ :: xs, i + 1 => by simp [swapAdj_length xs i]

lemma swapAdj_perm {α : Type*} : ∀ (L : List α) (i : ℕ), (swapAdj L i).Perm L
  | [], _ | [_], _ => by simp | a :: b :: xs, 0 => List.Perm.swap a b xs
  | x :: xs, i + 1 => (swapAdj_perm xs i).cons x

lemma swapAdj_nodup {α : Type*} {L : List α} (i : ℕ) (hnd : L.Nodup) : (swapAdj L i).Nodup :=
  (swapAdj_perm L i).nodup_iff.mpr hnd

lemma swapAdj_toFinset {α : Type*} [DecidableEq α] (L : List α) (i : ℕ) :
    (swapAdj L i).toFinset = L.toFinset := by
  ext x; simp only [List.mem_toFinset]; exact (swapAdj_perm L i).mem_iff

lemma swapAdj_sdiff_eq {α : Type*} [DecidableEq α] (T : Finset α) (L : List α) (i : ℕ) :
    T \ (swapAdj L i).toFinset = T \ L.toFinset := by rw [swapAdj_toFinset]

lemma swapAdj_sub {α : Type*} {L : List α} {T : Finset α} (i : ℕ) (hsub : ∀ c ∈ L, c ∈ T) :
    ∀ c ∈ swapAdj L i, c ∈ T := fun c hc ↦ hsub c ((swapAdj_perm L i).subset hc)

private lemma swapAdj_1_cons {α : Type*} (a b c : α) (xs : List α) :
    swapAdj (a :: b :: c :: xs) 1 = a :: c :: b :: xs := rfl

private lemma swapAdj_add2_cons {α : Type*} (a b : α) (xs : List α) (k : ℕ) :
    swapAdj (a :: b :: xs) (k + 2) = a :: b :: swapAdj xs k := rfl

private lemma swapAdj_invol {α : Type*} : ∀ (L : List α) (i : ℕ), swapAdj (swapAdj L i) i = L
  | [], _ | [_], _ => by simp | _ :: _ :: _, 0 => rfl
  | x :: xs, i + 1 => by simp [swapAdj_invol xs i]

private lemma swapAdj_comm {α : Type*} : ∀ (L : List α) {i j : ℕ}, i + 2 ≤ j →
    swapAdj (swapAdj L i) j = swapAdj (swapAdj L j) i
  | [], _, _, _ | [_], _, _, _ => by simp
  | _ :: _ :: _, 0, j, _ => by obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩; rfl
  | x :: xs, i + 1, j, _ => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact congrArg (x :: ·) (swapAdj_comm xs (by omega))

private def firstInv? {n : ℕ} : LFin n → Option ℕ
  | [] | [_] => none
  | a :: b :: xs => if b < a then some 0 else (firstInv? (b :: xs)).map (· + 1)

private lemma firstInv?_eq_none {n : ℕ} : ∀ {L : LFin n}, firstInv? L = none → invCount L = 0
  | [], _ | [_], _ => by simp
  | a :: b :: ys, h => by
    by_cases hlt : b < a
    · simp [firstInv?, hlt] at h
    · simp only [firstInv?, hlt, ↓reduceIte, Option.map_eq_none_iff] at h
      have hpw := (invCount_eq_zero_iff (b :: ys)).mp (firstInv?_eq_none h)
      exact (invCount_eq_zero_iff _).mpr (List.pairwise_cons.mpr ⟨fun y hy ↦ (List.mem_cons.mp
        hy).elim (· ▸ not_lt.mp hlt) fun hy' ↦ (not_lt.mp hlt).trans
        ((List.pairwise_cons.mp hpw).1 y hy'), hpw⟩)

private lemma firstInv?_eq_some {n : ℕ} : ∀ {L : LFin n} {i : ℕ}, firstInv? L = some i →
    ∃ (hLen : i + 1 < L.length), L[i + 1] < L[i]
  | [], _, h | [_], _, h => by simp [firstInv?] at h
  | a :: b :: ys, i, h => by
    by_cases hlt : b < a
    · simp only [firstInv?, hlt, ↓reduceIte, Option.some.injEq] at h; subst h; exact ⟨by simp, hlt⟩
    · simp only [firstInv?, hlt, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h; obtain ⟨hL, hlt'⟩ := firstInv?_eq_some hj
      exact ⟨Nat.succ_lt_succ hL, hlt'⟩

private lemma invCount_swapAdj_lt {n : ℕ} : ∀ {L : LFin n} {i : ℕ} (hLen : i + 1 < L.length),
    L[i + 1] < L[i] → invCount (swapAdj L i) + 1 = invCount L
  | [], _, hLen, _ | [_], 0, hLen, _ => by simp at hLen
  | a :: b :: ys, 0, _, hlt => by
    have hlt' : b < a := hlt
    have hgt : ¬ a < b := asymm hlt'
    simp [swapAdj_zero_cons, invCount_cons, hlt', hgt]; omega
  | a :: xs, i + 1, hLen, hlt => by
    have := (swapAdj_perm xs i).countP_eq (fun c ↦ decide (c < a))
    have := invCount_swapAdj_lt (Nat.lt_of_succ_lt_succ hLen) hlt
    simp only [swapAdj_succ_cons, invCount_cons]; omega

/-! ### 2. Span Transport, Path Spans, and Adjacent-Swap `2`-Isomorphisms -/

/-- Transport a `1`-morphism in `BurnsideTwoCat` along equalities of cube vertices. -/
@[expose] def transportSpan {n : ℕ} (F : BurnsideCubeFunctor n) {U₁ U₂ V₁ V₂ : Finset (Fin n)}
    (hU : U₁ = U₂) (hV : V₁ = V₂)
    (P : F.obj (OrderDual.toDual U₁) ⟶ F.obj (OrderDual.toDual V₁)) :
    F.obj (OrderDual.toDual U₂) ⟶ F.obj (OrderDual.toDual V₂) := hU ▸ hV ▸ P

/-- Transport a `2`-isomorphism in `BurnsideTwoCat` along equalities of cube vertices. -/
@[expose] def transportSpanIso {n : ℕ} (F : BurnsideCubeFunctor n) {U₁ U₂ V₁ V₂ : Finset (Fin n)}
    (hU : U₁ = U₂) (hV : V₁ = V₂)
    {P Q : F.obj (OrderDual.toDual U₁) ⟶ F.obj (OrderDual.toDual V₁)} (α : P ≅ Q) :
    transportSpan F hU hV P ≅ transportSpan F hU hV Q := by cases hU; cases hV; exact α

@[simp] theorem transportSpan_rfl {n : ℕ} (F : BurnsideCubeFunctor n) {U V : Finset (Fin n)}
    (P : F.obj (OrderDual.toDual U) ⟶ F.obj (OrderDual.toDual V)) :
    transportSpan F rfl rfl P = P := rfl

@[simp] theorem transportSpan_trans {n : ℕ} (F : BurnsideCubeFunctor n)
    {U₁ U₂ U₃ V₁ V₂ V₃ : Finset (Fin n)} (hU₁ : U₁ = U₂) (hU₂ : U₂ = U₃) (hV₁ : V₁ = V₂)
    (hV₂ : V₂ = V₃) (P : F.obj (OrderDual.toDual U₁) ⟶ F.obj (OrderDual.toDual V₁)) :
    transportSpan F hU₂ hV₂ (transportSpan F hU₁ hV₁ P) =
      transportSpan F (hU₁.trans hU₂) (hV₁.trans hV₂) P := by subst hU₁ hU₂ hV₁ hV₂; rfl

@[simp] theorem transportSpan_comp {n : ℕ} (F : BurnsideCubeFunctor n)
    {U₁ U₂ M₁ M₂ V₁ V₂ : Finset (Fin n)} (hU : U₁ = U₂) (hM : M₁ = M₂) (hV : V₁ = V₂)
    (P : F.obj (OrderDual.toDual U₁) ⟶ F.obj (OrderDual.toDual M₁))
    (Q : F.obj (OrderDual.toDual M₂) ⟶ F.obj (OrderDual.toDual V₂)) :
    transportSpan F hU hM P ≫ Q =
      transportSpan F hU hV (P ≫ transportSpan F hM.symm hV.symm Q) := by subst hU hM hV; rfl

@[simp] theorem comp_transportSpan_right {n : ℕ} (F : BurnsideCubeFunctor n)
    {U M V₁ V₂ : Finset (Fin n)} (hV : V₁ = V₂)
    (P : F.obj (OrderDual.toDual U) ⟶ F.obj (OrderDual.toDual M))
    (Q : F.obj (OrderDual.toDual M) ⟶ F.obj (OrderDual.toDual V₁)) :
    P ≫ transportSpan F rfl hV Q = transportSpan F rfl hV (P ≫ Q) := by subst hV; rfl

@[simp] theorem transportSpan_id {n : ℕ} (F : BurnsideCubeFunctor n) {U₁ U₂ : Finset (Fin n)}
    (hU : U₁ = U₂) : transportSpan F hU hU (𝟙 (F.obj (OrderDual.toDual U₁))) =
      𝟙 (F.obj (OrderDual.toDual U₂)) := by subst hU; rfl

@[simp] theorem transportSpanIso_rfl {n : ℕ} (F : BurnsideCubeFunctor n) {U V : Finset (Fin n)}
    {P Q : F.obj (OrderDual.toDual U) ⟶ F.obj (OrderDual.toDual V)} (α : P ≅ Q) :
    transportSpanIso F rfl rfl α = α := rfl

@[simp] theorem transportSpanIso_refl {n : ℕ} (F : BurnsideCubeFunctor n)
    {U₁ U₂ V₁ V₂ : Finset (Fin n)} (hU : U₁ = U₂) (hV : V₁ = V₂)
    (P : F.obj (OrderDual.toDual U₁) ⟶ F.obj (OrderDual.toDual V₁)) :
    transportSpanIso F hU hV (Iso.refl P) =
      Iso.refl (transportSpan F hU hV P) := by subst hU hV; rfl

@[simp] theorem transportSpanIso_symm {n : ℕ} (F : BurnsideCubeFunctor n)
    {U₁ U₂ V₁ V₂ : Finset (Fin n)} (hU : U₁ = U₂) (hV : V₁ = V₂)
    {P Q : F.obj (OrderDual.toDual U₁) ⟶ F.obj (OrderDual.toDual V₁)} (α : P ≅ Q) :
    (transportSpanIso F hU hV α).symm = transportSpanIso F hU hV α.symm := by subst hU hV; rfl

@[simp] theorem transportSpanIso_trans {n : ℕ} (F : BurnsideCubeFunctor n)
    {U₁ U₂ V₁ V₂ : Finset (Fin n)} (hU : U₁ = U₂) (hV : V₁ = V₂)
    {P Q R : F.obj (OrderDual.toDual U₁) ⟶ F.obj (OrderDual.toDual V₁)} (α : P ≅ Q)
    (β : Q ≅ R) : transportSpanIso F hU hV α ≪≫ transportSpanIso F hU hV β =
      transportSpanIso F hU hV (α ≪≫ β) := by subst hU hV; rfl

/-- Composite correspondence span `F(T) ⟶ F(T \ L.toFinset)` obtained by removing the elements
of `L` from `T` in sequence. -/
def pathSpan {n : ℕ} (F : BurnsideCubeFunctor n) (T : Finset (Fin n)) :
    ∀ (L : List (Fin n)), L.Nodup → (∀ c ∈ L, c ∈ T) →
      (F.obj (OrderDual.toDual T) ⟶ F.obj (OrderDual.toDual (T \ L.toFinset)))
  | [], _, _ =>
    transportSpan F rfl (by simp : T = T \ ([] : List (Fin n)).toFinset)
      (𝟙 (F.obj (OrderDual.toDual T)))
  | a :: L', hnd, hsub =>
    transportSpan F rfl (sdiff_erase_eq T a L')
      (F.edgeSpan (erase_covBy_of_mem (hsub a List.mem_cons_self)) ≫ pathSpan F (T.erase a) L'
        (List.nodup_cons.mp hnd).2 fun c hc ↦ Finset.mem_erase.mpr
          ⟨fun hca ↦ (List.nodup_cons.mp hnd).1 (hca ▸ hc), hsub c (List.mem_cons_of_mem a hc)⟩)

/-- Evaluation of `pathSpan` on the empty list. -/
@[simp] theorem pathSpan_nil {n : ℕ} (F : BurnsideCubeFunctor n) (T : Finset (Fin n))
    (hnd : ([] : List (Fin n)).Nodup) (hsub : ∀ c ∈ ([] : List (Fin n)), c ∈ T) :
    pathSpan F T [] hnd hsub =
      transportSpan F rfl (by simp : T = T \ ([] : List (Fin n)).toFinset)
        (𝟙 (F.obj (OrderDual.toDual T))) := by rw [pathSpan]

/-- Evaluation of `pathSpan` on a cons list `a :: L'`. -/
theorem pathSpan_cons {n : ℕ} (F : BurnsideCubeFunctor n) (T : Finset (Fin n)) (a : Fin n)
    (L' : List (Fin n)) (hnd : (a :: L').Nodup) (hsub : ∀ c ∈ a :: L', c ∈ T) :
    pathSpan F T (a :: L') hnd hsub =
      transportSpan F rfl (sdiff_erase_eq T a L')
        (F.edgeSpan (erase_covBy_of_mem (hsub a List.mem_cons_self)) ≫ pathSpan F (T.erase a) L'
          (List.nodup_cons.mp hnd).2 fun c hc ↦ Finset.mem_erase.mpr
            ⟨fun hca ↦ (List.nodup_cons.mp hnd).1 (hca ▸ hc),
              hsub c (List.mem_cons_of_mem a hc)⟩) := by rw [pathSpan]

/-- Path validity condition: `L` is duplicate-free, contained in `T`, and removes `T \ S`. -/
abbrev CubePathCond {n : ℕ} (T S : Finset (Fin n)) (L : List (Fin n)) : Prop :=
  L.Nodup ∧ (∀ c ∈ L, c ∈ T) ∧ T \ L.toFinset = S

private abbrev PCond {n : ℕ} (T S : FS n) (L : LFin n) : Prop := CubePathCond T S L

/-- Tail validity condition `CubePathCond (T.erase a) S L'` from `CubePathCond T S (a :: L')`. -/
lemma CubePathCond.tail {n : ℕ} {T S : Finset (Fin n)} {a : Fin n} {L' : List (Fin n)}
    (h : CubePathCond T S (a :: L')) : CubePathCond (T.erase a) S L' :=
  ⟨(List.nodup_cons.mp h.1).2, fun c hc ↦ Finset.mem_erase.mpr
    ⟨fun e ↦ (List.nodup_cons.mp h.1).1 (e ▸ hc), h.2.1 c (List.mem_cons_of_mem a hc)⟩,
    (sdiff_erase_eq T a L').trans h.2.2⟩

private lemma pcTail {n : ℕ} {T S : FS n} {a : Fin n} {L' : LFin n} (h : PCond T S (a :: L')) :
    PCond (T.erase a) S L' := h.tail

/-- Stability of `CubePathCond` under adjacent swaps `swapAdj`. -/
lemma CubePathCond.swap {n : ℕ} {T S : Finset (Fin n)} {L : List (Fin n)}
    (h : CubePathCond T S L) (i : ℕ) : CubePathCond T S (swapAdj L i) :=
  ⟨swapAdj_nodup i h.1, swapAdj_sub i h.2.1, (swapAdj_sdiff_eq T L i).trans h.2.2⟩

/-- Sorted-list validity condition induced by `CubePathCond T S L`. -/
lemma CubePathCond.sort {n : ℕ} {T S : Finset (Fin n)} {L : List (Fin n)}
    (h : CubePathCond T S L) : CubePathCond T S (L.toFinset.sort (· ≤ ·)) :=
  ⟨L.toFinset.sort_nodup _, fun _ hc ↦ h.2.1 _
    (List.mem_toFinset.mp ((Finset.mem_sort _).mp hc)),
    by rw [show (L.toFinset.sort (· ≤ ·)).toFinset = L.toFinset by ext x; simp, h.2.2]⟩

private lemma pcSwap {n : ℕ} {T S : FS n} {L : LFin n} (h : PCond T S L) (i : ℕ) :
    PCond T S (swapAdj L i) := h.swap i

private lemma pcSwap0 {n : ℕ} {T S : FS n} {a b : Fin n} {L' : LFin n}
    (h : PCond T S (a :: b :: L')) : PCond T S (b :: a :: L') := pcSwap h 0

private lemma pcSwap1 {n : ℕ} {T S : FS n} {a b c : Fin n} {L' : LFin n}
    (h : PCond T S (a :: b :: c :: L')) : PCond T S (a :: c :: b :: L') := pcSwap h 1

private lemma pcSwap2 {n : ℕ} {T S : FS n} {a b : Fin n} {L' : LFin n}
    (h : PCond T S (a :: b :: L')) (k : ℕ) : PCond T S (a :: b :: swapAdj L' k) := pcSwap h (k + 2)

private lemma pcSwapS {n : ℕ} {T S : FS n} {x : Fin n} {xs : LFin n}
    (h : PCond T S (x :: xs)) (i : ℕ) : PCond T S (x :: swapAdj xs i) := pcSwap h (i + 1)

private lemma pcSort {n : ℕ} {T S : FS n} {L : LFin n} (h : PCond T S L) :
    PCond T S (L.toFinset.sort (· ≤ ·)) := h.sort

/-- Transported `pathSpan F T L` with explicit target vertex `S`. -/
abbrev pathSpanAt {n : ℕ} (F : BurnsideCubeFunctor n) {T S : Finset (Fin n)} (L : List (Fin n))
    (h : CubePathCond T S L) :
    F.obj (OrderDual.toDual T) ⟶ F.obj (OrderDual.toDual S) :=
  transportSpan F rfl h.2.2 (pathSpan F T L h.1 h.2.1)

private abbrev pSpan {n : ℕ} (F : BCF n) {T S : FS n} (L : LFin n) (h : PCond T S L) :
    Obj F T ⟶ Obj F S := pathSpanAt F L h

/-- Empty-list unfolding `pathSpanAt F [] h = 𝟙 _`. -/
lemma pathSpanAt_nil {n : ℕ} {F : BurnsideCubeFunctor n} {T : Finset (Fin n)}
    (h : CubePathCond T T []) : pathSpanAt F [] h = 𝟙 (F.obj (OrderDual.toDual T)) := by
  dsimp only [pathSpanAt]; rw [pathSpan_nil, transportSpan_trans, transportSpan_id]

/-- Cons unfolding `pathSpanAt F (a :: L') h = F.edgeSpan _ ≫ pathSpanAt F L' h.tail`. -/
lemma pathSpanAt_cons {n : ℕ} {F : BurnsideCubeFunctor n} {T S : Finset (Fin n)} {a : Fin n}
    {L' : List (Fin n)} (h : CubePathCond T S (a :: L')) :
    pathSpanAt F (a :: L') h =
      F.edgeSpan (erase_covBy_of_mem (h.2.1 a List.mem_cons_self)) ≫ pathSpanAt F L' h.tail := by
  dsimp only [pathSpanAt]; rw [pathSpan_cons, transportSpan_trans, comp_transportSpan_right]

private lemma pCons {n : ℕ} {F : BCF n} {T S : FS n} {a : Fin n} {L' : LFin n}
    (h : PCond T S (a :: L')) :
    pSpan F (a :: L') h = F.edgeSpan (ec (h.2.1 a List.mem_cons_self)) ≫ pSpan F L' (pcTail h) :=
  pathSpanAt_cons h

private lemma edgeCompEq {n : ℕ} (F : BCF n) {M₁ M₂ T₂ S : FS n} (hM : M₁ = M₂) (h₁ : M₁ ⋖ T₂)
    (h₂ : M₂ ⋖ T₂) (L : LFin n) (h₁' : PCond M₁ S L) (h₂' : PCond M₂ S L) :
    F.edgeSpan h₁ ≫ pSpan F L h₁' = F.edgeSpan h₂ ≫ pSpan F L h₂' := by subst hM; rfl

/-- Equality of `pathSpanAt` spans induced by equality of their coordinate lists. -/
lemma pathSpanAt_congr {n : ℕ} {F : BurnsideCubeFunctor n} {T S : Finset (Fin n)}
    {L₁ L₂ : List (Fin n)} (hL : L₁ = L₂) (h₁ : CubePathCond T S L₁) (h₂ : CubePathCond T S L₂) :
    pathSpanAt F L₁ h₁ = pathSpanAt F L₂ h₂ := by subst hL; rfl

private lemma pCongr {n : ℕ} {F : BCF n} {T S : FS n} {L₁ L₂ : LFin n} (hL : L₁ = L₂)
    (h₁ : PCond T S L₁) (h₂ : PCond T S L₂) : pSpan F L₁ h₁ = pSpan F L₂ h₂ :=
  pathSpanAt_congr hL h₁ h₂

/-- Right-whiskered `2`-face isomorphism on a `2`-step prefix followed by a span `R`. -/
def twoStepFaceIso {n : ℕ} (F : BurnsideCubeFunctor n) {M T₁ T₂ U S : Finset (Fin n)}
    (h₁ : M ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : M ⋖ T₂) (h₂' : T₂ ⋖ U)
    (R : F.obj (OrderDual.toDual M) ⟶ F.obj (OrderDual.toDual S)) :
    F.edgeSpan h₁' ≫ (F.edgeSpan h₁ ≫ R) ≅ F.edgeSpan h₂' ≫ (F.edgeSpan h₂ ≫ R) :=
  (α_ (F.edgeSpan h₁') (F.edgeSpan h₁) R).symm ≪≫ whiskerRightIso (F.faceIso h₁ h₁' h₂ h₂') R ≪≫
    α_ (F.edgeSpan h₂') (F.edgeSpan h₂) R

private abbrev twoIso {n : ℕ} (F : BCF n) {M T₁ T₂ U S : FS n} (h₁ : M ⋖ T₁) (h₁' : T₁ ⋖ U)
    (h₂ : M ⋖ T₂) (h₂' : T₂ ⋖ U) (R : Obj F M ⟶ Obj F S) :
    F.edgeSpan h₁' ≫ (F.edgeSpan h₁ ≫ R) ≅ F.edgeSpan h₂' ≫ (F.edgeSpan h₂ ≫ R) :=
  twoStepFaceIso F h₁ h₁' h₂ h₂' R

/-- Explicit formula for `(twoStepFaceIso F h₁ h₁' h₂ h₂' R).hom`. -/
lemma twoStepFaceIso_hom {n : ℕ} (F : BurnsideCubeFunctor n) {M T₁ T₂ U S : Finset (Fin n)}
    (h₁ : M ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : M ⋖ T₂) (h₂' : T₂ ⋖ U)
    (R : F.obj (OrderDual.toDual M) ⟶ F.obj (OrderDual.toDual S)) :
    (twoStepFaceIso F h₁ h₁' h₂ h₂' R).hom =
      (α_ (F.edgeSpan h₁') (F.edgeSpan h₁) R).inv ≫
        (F.faceIso h₁ h₁' h₂ h₂').hom ▷ R ≫
        (α_ (F.edgeSpan h₂') (F.edgeSpan h₂) R).hom := by
  rfl

/-- Naturality of `twoStepFaceIso` in the trailing span `R`. -/
lemma twoStepFaceIso_nat {n : ℕ} (F : BurnsideCubeFunctor n) {M T₁ T₂ U S : Finset (Fin n)}
    (h₁ : M ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : M ⋖ T₂) (h₂' : T₂ ⋖ U)
    {R₁ R₂ : F.obj (OrderDual.toDual M) ⟶ F.obj (OrderDual.toDual S)} (β : R₁ ⟶ R₂) :
    (twoStepFaceIso F h₁ h₁' h₂ h₂' R₁).hom ≫ F.edgeSpan h₂' ◁ (F.edgeSpan h₂ ◁ β) =
      F.edgeSpan h₁' ◁ (F.edgeSpan h₁ ◁ β) ≫ (twoStepFaceIso F h₁ h₁' h₂ h₂' R₂).hom := by
  simp only [twoStepFaceIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [← associator_naturality_right, ← Category.assoc ((F.faceIso h₁ h₁' h₂ h₂').hom ▷ R₁),
    ← whisker_exchange]; simp only [Category.assoc, associator_inv_naturality_right_assoc]

/-- Congruence of `twoStepFaceIso` along an equality `R₁ = R₂`. -/
lemma twoStepFaceIso_congr_right {n : ℕ} (F : BurnsideCubeFunctor n) {M T₁ T₂ U S : Finset (Fin n)}
    (h₁ : M ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : M ⋖ T₂) (h₂' : T₂ ⋖ U)
    {R₁ R₂ : F.obj (OrderDual.toDual M) ⟶ F.obj (OrderDual.toDual S)} (hR : R₁ = R₂) :
    (twoStepFaceIso F h₁ h₁' h₂ h₂' R₁).hom =
      eqToHom (congrArg (F.edgeSpan h₁' ≫ F.edgeSpan h₁ ≫ ·) hR) ≫
        (twoStepFaceIso F h₁ h₁' h₂ h₂' R₂).hom ≫
        eqToHom (congrArg (F.edgeSpan h₂' ≫ F.edgeSpan h₂ ≫ ·) hR.symm) := by
  subst hR; simp

/-- Adjacent-swap `2`-isomorphism on `pathSpanAt`. -/
def swapAdjSpanIso {n : ℕ} (F : BurnsideCubeFunctor n) {T S : Finset (Fin n)} :
    ∀ (L : List (Fin n)) (i : ℕ) (h : CubePathCond T S L),
      pathSpanAt F L h ≅ pathSpanAt F (swapAdj L i) (h.swap i)
  | [], i, h => eqToIso (pathSpanAt_congr (swapAdj_nil i).symm h (h.swap i))
  | [a], 0, h => eqToIso (pathSpanAt_congr (swapAdj_singleton a 0).symm h (h.swap 0))
  | a :: b :: L', 0, h => by
    have ha := h.2.1 a List.mem_cons_self; have hb := h.2.1 b (by simp)
    have hab : a ≠ b := fun e ↦ (List.nodup_cons.mp h.1).1 (e ▸ List.mem_cons_self)
    have h2 := pcTail (pcTail h); have hM : (T.erase a).erase b = (T.erase b).erase a :=
      Finset.erase_right_comm
    have h₂ : (T.erase a).erase b ⋖ T.erase b := hM ▸ ec2 hab.symm ha
    refine eqToIso ((pCons h).trans (congrArg (F.edgeSpan (ec ha) ≫ ·) (pCons (pcTail h)))) ≪≫
      twoIso F (ec2 hab hb) (ec ha) h₂ (ec hb) (pSpan F L' h2) ≪≫ eqToIso ?_
    refine Eq.trans ?_ (pathSpanAt_congr (swapAdj_zero_cons a b L').symm (pcSwap0 h) (h.swap 0))
    refine Eq.trans ?_ ((pCons (pcSwap0 h)).trans
      (congrArg (F.edgeSpan (ec hb) ≫ ·) (pCons (pcTail (pcSwap0 h))))).symm
    exact congrArg (F.edgeSpan (ec hb) ≫ ·) (edgeCompEq F hM h₂ (ec2 hab.symm ha) L' h2 _)
  | x :: xs, i + 1, h =>
    eqToIso (pCons h) ≪≫ whiskerLeftIso (F.edgeSpan (ec (h.2.1 x List.mem_cons_self)))
      (swapAdjSpanIso F xs i (pcTail h)) ≪≫
      eqToIso ((pCons (pcSwapS h i)).symm.trans
        (pathSpanAt_congr (swapAdj_succ_cons x xs i).symm (pcSwapS h i) (h.swap (i + 1))))

private abbrev swIso {n : ℕ} (F : BCF n) {T S : FS n} (L : LFin n) (i : ℕ) (h : PCond T S L) :
    pSpan F L h ≅ pSpan F (swapAdj L i) (pcSwap h i) :=
  swapAdjSpanIso F L i h

/-- Adjacent-swap `2`-isomorphism `pathSpan F T L ≅ transport ... (pathSpan F T (swapAdj L i))`
constructed from `F.faceIso`. -/
def swapAdjIso {n : ℕ} (F : BurnsideCubeFunctor n) (T : Finset (Fin n)) (L : List (Fin n))
    (i : ℕ) (hnd : L.Nodup) (hsub : ∀ c ∈ L, c ∈ T) :
    pathSpan F T L hnd hsub ≅ transportSpan F rfl (swapAdj_sdiff_eq T L i)
      (pathSpan F T (swapAdj L i) (swapAdj_nodup i hnd) (swapAdj_sub i hsub)) :=
  eqToIso (transportSpan_rfl F (pathSpan F T L hnd hsub)).symm ≪≫ swIso F L i ⟨hnd, hsub, rfl⟩

private lemma wlEq {C : Type*} [Bicategory C] {a b c : C} {f : a ⟶ b} {g₁ g₂ : b ⟶ c}
    (h : g₁ = g₂) : f ◁ eqToHom h = eqToHom (congrArg (f ≫ ·) h) := by cases h; simp

private lemma twoIso_symm {n : ℕ} (F : BCF n) {M T₁ T₂ U S : FS n} (h₁ : M ⋖ T₁) (h₁' : T₁ ⋖ U)
    (h₂ : M ⋖ T₂) (h₂' : T₂ ⋖ U) (R : Obj F M ⟶ Obj F S) :
    (twoIso F h₁ h₁' h₂ h₂' R).symm = twoIso F h₂ h₂' h₁ h₁' R := by
  apply Iso.ext; have hfs := congrArg Iso.hom (F.faceIso_symm h₁ h₁' h₂ h₂')
  simp only [twoIso, twoStepFaceIso, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerRightIso_inv, whiskerRightIso_hom, Iso.trans_hom, Category.assoc] at hfs ⊢; rw [hfs]

private def c3 {C : Type*} [Bicategory C] {a b c d e : C} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (k : d ⟶ e) : ((f ≫ g) ≫ h) ≫ k ≅ f ≫ (g ≫ (h ≫ k)) := α_ (f ≫ g) h k ≪≫ α_ f g (h ≫ k)

private lemma c3_upper {n : ℕ} (F : BCF n) {M T₁ T₂ U S V : FS n} (h₁ : M ⋖ T₁) (h₁' : T₁ ⋖ U)
    (h₂ : M ⋖ T₂) (h₂' : T₂ ⋖ U) (h : Obj F M ⟶ Obj F S) (R : Obj F S ⟶ Obj F V) :
    (c3 (F.edgeSpan h₁') (F.edgeSpan h₁) h R).hom ≫ (twoIso F h₁ h₁' h₂ h₂' (h ≫ R)).hom ≫
      (c3 (F.edgeSpan h₂') (F.edgeSpan h₂) h R).inv = ((F.faceIso h₁ h₁' h₂ h₂').hom ▷ h) ▷ R := by
  simp only [twoIso, twoStepFaceIso, c3, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    whiskerRightIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((α_ _ h R).hom), ← associator_naturality_left, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

private lemma c3_lower {n : ℕ} (F : BCF n) {M T₁ T₂ U V : FS n} {W : BurnsideTwoCat}
    (f : W ⟶ Obj F U) (h₁ : M ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : M ⋖ T₂) (h₂' : T₂ ⋖ U)
    (R : Obj F M ⟶ Obj F V) : (c3 f (F.edgeSpan h₁') (F.edgeSpan h₁) R).hom ≫
      f ◁ (twoIso F h₁ h₁' h₂ h₂' R).hom ≫ (c3 f (F.edgeSpan h₂') (F.edgeSpan h₂) R).inv =
      ((α_ f (F.edgeSpan h₁') (F.edgeSpan h₁)).hom ≫ f ◁ (F.faceIso h₁ h₁' h₂ h₂').hom ≫
        (α_ f (F.edgeSpan h₂') (F.edgeSpan h₂)).inv) ▷ R := by
  simp only [twoIso, twoStepFaceIso, c3, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeft_comp, Category.assoc]
  rw [pentagon_hom_hom_inv_hom_hom_assoc, ← associator_naturality_middle_assoc,
    pentagon_hom_hom_inv_inv_hom_assoc]; simp [comp_whiskerRight]

private lemma eq_comp_inv {C : Type*} [Category C] {a b c d : C} {f : a ⟶ b} {g : b ⟶ c}
    (i : d ≅ c) {rhs : a ⟶ d} (h : f ≫ g ≫ i.inv = rhs) : f ≫ g = rhs ≫ i.hom := by
  rw [← h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma threeStep_hex {n : ℕ} (F : BCF n) (hF : F.IsThreeCubeCoherent)
    {S T₁ T₂ T₃ U₁₂ U₁₃ U₂₃ W V : FS n} (h₁ : S ⋖ T₁) (h₂ : S ⋖ T₂) (h₃ : S ⋖ T₃) (h₁₂ : T₁ ⋖ U₁₂)
    (h₂₁ : T₂ ⋖ U₁₂) (h₁₃ : T₁ ⋖ U₁₃) (h₃₁ : T₃ ⋖ U₁₃) (h₂₃ : T₂ ⋖ U₂₃) (h₃₂ : T₃ ⋖ U₂₃)
    (h₁₂₃ : U₁₂ ⋖ W) (h₁₃₂ : U₁₃ ⋖ W) (h₂₃₁ : U₂₃ ⋖ W) (R : Obj F S ⟶ Obj F V) :
    (twoIso F h₁₂ h₁₂₃ h₁₃ h₁₃₂ (F.edgeSpan h₁ ≫ R) ≪≫ whiskerLeftIso (F.edgeSpan h₁₃₂)
      (twoIso F h₁ h₁₃ h₃ h₃₁ R) ≪≫ twoIso F h₃₁ h₁₃₂ h₃₂ h₂₃₁ (F.edgeSpan h₃ ≫ R)).hom =
    (whiskerLeftIso (F.edgeSpan h₁₂₃) (twoIso F h₁ h₁₂ h₂ h₂₁ R) ≪≫
      twoIso F h₂₁ h₁₂₃ h₂₃ h₂₃₁ (F.edgeSpan h₂ ≫ R) ≪≫
      whiskerLeftIso (F.edgeSpan h₂₃₁) (twoIso F h₂ h₂₃ h₃ h₃₂ R)).hom := by
  rw [← cancel_epi (c3 (F.edgeSpan h₁₂₃) (F.edgeSpan h₁₂) (F.edgeSpan h₁) R).hom,
    ← cancel_mono (c3 (F.edgeSpan h₂₃₁) (F.edgeSpan h₃₂) (F.edgeSpan h₃) R).inv]
  refine Eq.trans ?_ ((congrArg (·.hom ▷ R)
    (hF h₁ h₂ h₃ h₁₂ h₂₁ h₁₃ h₃₁ h₂₃ h₃₂ h₁₂₃ h₁₃₂ h₂₃₁)).trans ?_)
  · simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [reassoc_of% eq_comp_inv _ (c3_upper F h₁₂ h₁₂₃ h₁₃ h₁₃₂ (F.edgeSpan h₁) R),
      reassoc_of% eq_comp_inv _ (c3_lower F (F.edgeSpan h₁₃₂) h₁ h₁₃ h₃ h₃₁ R),
      c3_upper F h₃₁ h₁₃₂ h₃₂ h₂₃₁ (F.edgeSpan h₃) R]; simp [comp_whiskerRight, Category.assoc]
  · symm; simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [reassoc_of% eq_comp_inv _ (c3_lower F (F.edgeSpan h₁₂₃) h₁ h₁₂ h₂ h₂₁ R),
      reassoc_of% eq_comp_inv _ (c3_upper F h₂₁ h₁₂₃ h₂₃ h₂₃₁ (F.edgeSpan h₂) R),
      c3_lower F (F.edgeSpan h₂₃₁) h₂ h₂₃ h₃ h₃₂ R]; simp [comp_whiskerRight, Category.assoc]

/-- Empty-list unfolding of `(swapAdjSpanIso F [] i h).hom`. -/
lemma swapAdjSpanIso_nil_hom {n : ℕ} (F : BurnsideCubeFunctor n) {T S : Finset (Fin n)} (i : ℕ)
    (h : CubePathCond T S []) :
    (swapAdjSpanIso F [] i h).hom =
      eqToHom (pathSpanAt_congr (swapAdj_nil i).symm h (h.swap i)) := by
  rw [swapAdjSpanIso]; rfl

/-- Unfolding of `(swapAdjSpanIso F (a :: b :: L') 0 h).hom` via `twoStepFaceIso`. -/
lemma swapAdjSpanIso_zero_hom {n : ℕ} (F : BurnsideCubeFunctor n) {T S M : Finset (Fin n)}
    {a b : Fin n} {L' : List (Fin n)} (h : CubePathCond T S (a :: b :: L'))
    (hM : M = (T.erase a).erase b) (h₁ : M ⋖ T.erase a) (h₁' : T.erase a ⋖ T)
    (h₂ : M ⋖ T.erase b) (h₂' : T.erase b ⋖ T) (h' : CubePathCond M S L') :
    (swapAdjSpanIso F (a :: b :: L') 0 h).hom =
      eqToHom (by subst hM; rw [pathSpanAt_cons, pathSpanAt_cons]) ≫
        (twoStepFaceIso F h₁ h₁' h₂ h₂' (pathSpanAt F L' h')).hom ≫
        eqToHom (by
          refine Eq.trans ?_ (pathSpanAt_congr (swapAdj_zero_cons a b L').symm (pcSwap0 h)
            (h.swap 0))
          rw [pathSpanAt_cons, pathSpanAt_cons]; congr 1
          exact edgeCompEq F (hM.trans Finset.erase_right_comm) h₂ _ L' h' _) := by
  subst hM; rw [swapAdjSpanIso]; simp only [Iso.trans_hom, eqToIso.hom]

/-- Successor unfolding of `(swapAdjSpanIso F (x :: xs) (i + 1) h).hom`. -/
lemma swapAdjSpanIso_succ_hom {n : ℕ} (F : BurnsideCubeFunctor n) {T S : Finset (Fin n)}
    {x : Fin n} {xs : List (Fin n)} (i : ℕ) (h : CubePathCond T S (x :: xs))
    (hcov : T.erase x ⋖ T) (h' : CubePathCond (T.erase x) S xs) :
    (swapAdjSpanIso F (x :: xs) (i + 1) h).hom =
      eqToHom (pathSpanAt_cons h) ≫ F.edgeSpan hcov ◁ (swapAdjSpanIso F xs i h').hom ≫
        eqToHom (Eq.trans
          (pathSpanAt_cons (h := (h.swap (i + 1) : CubePathCond T S (x :: swapAdj xs i)))).symm
          (pathSpanAt_congr (swapAdj_succ_cons x xs i).symm
            (h.swap (i + 1)) (h.swap (i + 1)))) := by
  rw [swapAdjSpanIso]; simp only [Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom]

/-- Singleton unfolding of `(swapAdjSpanIso F [a] i h).hom`. -/
lemma swapAdjSpanIso_singleton_hom {n : ℕ} (F : BurnsideCubeFunctor n) {T S : Finset (Fin n)}
    (a : Fin n) (i : ℕ) (h : CubePathCond T S [a]) :
    (swapAdjSpanIso F [a] i h).hom =
      eqToHom (pathSpanAt_congr (swapAdj_singleton a i).symm h (h.swap i)) := by
  cases i with
  | zero => simp only [swapAdjSpanIso, eqToIso.hom]
  | succ i' =>
    rw [swapAdjSpanIso_succ_hom F i' h (ec (h.2.1 a List.mem_cons_self)) h.tail,
      swapAdjSpanIso_nil_hom, wlEq, eqToHom_trans, eqToHom_trans]

private lemma swZero {n : ℕ} (F : BCF n) {T S M : FS n} {a b : Fin n} {L' : LFin n}
    (h : PCond T S (a :: b :: L')) (hM : M = (T.erase a).erase b) (h₁ : M ⋖ T.erase a)
    (h₁' : T.erase a ⋖ T) (h₂ : M ⋖ T.erase b) (h₂' : T.erase b ⋖ T) (h' : PCond M S L') :
    (swIso F (a :: b :: L') 0 h).hom = eqToHom (by subst hM; rw [pCons, pCons]) ≫
      (twoIso F h₁ h₁' h₂ h₂' (pSpan F L' h')).hom ≫ eqToHom (by
        refine Eq.trans ?_ (pCongr (swapAdj_zero_cons a b L').symm (pcSwap0 h) (pcSwap h 0))
        rw [pCons, pCons]; congr 1
        exact edgeCompEq F (hM.trans Finset.erase_right_comm) h₂ _ L' h' _) :=
  swapAdjSpanIso_zero_hom F h hM h₁ h₁' h₂ h₂' h'

private lemma swSucc {n : ℕ} (F : BCF n) {T S : FS n} {x : Fin n} {xs : LFin n} (i : ℕ)
    (h : PCond T S (x :: xs)) (hcov : T.erase x ⋖ T) (h' : PCond (T.erase x) S xs) :
    (swIso F (x :: xs) (i + 1) h).hom = eqToHom (pCons h) ≫ F.edgeSpan hcov ◁
      (swIso F xs i h').hom ≫ eqToHom (Eq.trans (by rw [pCons])
        (pCongr (swapAdj_succ_cons x xs i).symm (pcSwapS h i) (pcSwap h (i + 1)))) :=
  swapAdjSpanIso_succ_hom F i h hcov h'

private lemma swAdd2 {n : ℕ} (F : BCF n) {T S M : FS n} {a b : Fin n} {L' : LFin n} {k : ℕ}
    (h : PCond T S (a :: b :: L')) (hM : M = (T.erase a).erase b) (h₁ : M ⋖ T.erase a)
    (h₁' : T.erase a ⋖ T) (h' : PCond M S L') :
    (swIso F (a :: b :: L') (k + 2) h).hom = eqToHom (by subst hM; rw [pCons, pCons]) ≫
      F.edgeSpan h₁' ◁ (F.edgeSpan h₁ ◁ (swIso F L' k h').hom) ≫ eqToHom (by
        subst hM; exact Eq.trans (by rw [pCons, pCons])
          (pCongr (swapAdj_add2_cons a b L' k).symm (pcSwap2 h k) (pcSwap h (k + 2)))) := by
  subst hM; rw [swIso, swapAdjSpanIso, swapAdjSpanIso]
  simp only [Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom,
    whiskerLeft_comp, wlEq, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma swOneZero {n : ℕ} (F : BCF n) {T S T₁₂ T₁₃ M : FS n} {a b c : Fin n} {L' : LFin n}
    (h : PCond T S (a :: b :: c :: L')) (hT₁₂ : T₁₂ = (T.erase a).erase b)
    (hT₁₃ : T₁₃ = (T.erase a).erase c) (hM : M = T₁₂.erase c) (h₁' : T.erase a ⋖ T)
    (h₁₂ : T₁₂ ⋖ T.erase a) (h₁₃ : T₁₃ ⋖ T.erase a) (h₁₂₃ : M ⋖ T₁₂) (h₁₃₂ : M ⋖ T₁₃)
    (h' : PCond M S L') : (swIso F (a :: b :: c :: L') 1 h).hom =
      eqToHom (by subst hT₁₂ hM; rw [pCons, pCons, pCons]) ≫ F.edgeSpan h₁' ◁
      (twoIso F h₁₂₃ h₁₂ h₁₃₂ h₁₃ (pSpan F L' h')).hom ≫ eqToHom (by
        have hM2 : M = ((T.erase a).erase c).erase b :=
          hM.trans (congrArg (·.erase c) hT₁₂ |>.trans Finset.erase_right_comm)
        refine Eq.trans ?_ (pCongr (swapAdj_1_cons a b c L').symm (pcSwap1 h) (pcSwap h 1))
        subst hT₁₃; rw [pCons, pCons, pCons]
        congr 1; congr 1; exact edgeCompEq F hM2 h₁₃₂ _ L' h' _) := by
  subst hT₁₂ hT₁₃ hM; rw [swIso, swapAdjSpanIso, swapAdjSpanIso]
  simp only [Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom, whiskerLeft_comp, wlEq,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private lemma swCongr {n : ℕ} (F : BCF n) {T S : FS n} {L₁ L₂ : LFin n} (hL : L₁ = L₂) (i : ℕ)
    (h₁ : PCond T S L₁) (h₂ : PCond T S L₂) : (swIso F L₁ i h₁).hom = eqToHom (pCongr hL h₁ h₂) ≫
      (swIso F L₂ i h₂).hom ≫ eqToHom (pCongr (congrArg (swapAdj · i) hL.symm)
        (pcSwap h₂ i) (pcSwap h₁ i)) := by subst hL; simp

private lemma swSymm {n : ℕ} (F : BCF n) {T S : FS n} : ∀ (L : LFin n) (i : ℕ) (h : PCond T S L),
    (swIso F L i h).hom ≫ (swIso F (swapAdj L i) i (pcSwap h i)).hom =
      eqToHom (pCongr (swapAdj_invol L i).symm h _)
  | [], i, h => by rw [swCongr F (swapAdj_nil i) i _ h]; simp [swIso, swapAdjSpanIso, eqToIso]
  | [a], i, h => by
    rw [swCongr F (swapAdj_singleton a i) i _ h]; simp [swIso, swapAdjSpanIso_singleton_hom]
  | a :: b :: L', 0, h => by
    have ha := h.2.1 a List.mem_cons_self; have hb := h.2.1 b (by simp)
    have hab : a ≠ b := fun e ↦ (List.nodup_cons.mp h.1).1 (e ▸ List.mem_cons_self)
    have h2 := pcTail (pcTail h); have hM : (T.erase a).erase b = (T.erase b).erase a :=
      Finset.erase_right_comm
    have h₂ : (T.erase a).erase b ⋖ T.erase b := hM ▸ ec2 hab.symm ha
    rw [swZero F h rfl (ec2 hab hb) (ec ha) h₂ (ec hb) h2,
      swCongr F (swapAdj_zero_cons a b L') 0 _ (pcSwap0 h),
      swZero F (pcSwap0 h) hM h₂ (ec hb) (ec2 hab hb) (ec ha) h2]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hsym : (twoIso F (ec2 hab hb) (ec ha) h₂ (ec hb) (pSpan F L' h2)).hom ≫
        (twoIso F h₂ (ec hb) (ec2 hab hb) (ec ha) _).hom = 𝟙 _ := by
      rw [← twoIso_symm]; exact Iso.hom_inv_id _
    rw [reassoc_of% hsym]; simp only [eqToHom_trans]
  | x :: xs, i + 1, h => by
    have hcov := ec (h.2.1 x List.mem_cons_self)
    rw [swSucc F i h hcov (pcTail h), swCongr F (swapAdj_succ_cons x xs i) (i + 1) _ (pcSwapS h i),
      swSucc F i (pcSwapS h i) hcov (pcSwap (pcTail h) i)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (F.edgeSpan hcov ◁ _), ← whiskerLeft_comp, swSymm F xs i (pcTail h),
      wlEq]; simp only [eqToHom_trans]

private lemma swBraid {α : Type*} : ∀ {L : List α} {i : ℕ}, i + 2 < L.length →
    swapAdj (swapAdj (swapAdj L i) (i + 1)) i = swapAdj (swapAdj (swapAdj L (i + 1)) i) (i + 1)
  | _ :: _ :: _ :: _, 0, _ => rfl
  | x :: xs, i + 1, h => congrArg (x :: ·) (swBraid (L := xs) (i := i) (Nat.lt_of_succ_lt_succ h))

private lemma swDisj {n : ℕ} (F : BCF n) {T S : FS n} : ∀ (L : LFin n) (i j : ℕ) (_ : i + 2 ≤ j)
    (h : PCond T S L), (swIso F L i h).hom ≫ (swIso F (swapAdj L i) j (pcSwap h i)).hom =
      (swIso F L j h).hom ≫ (swIso F (swapAdj L j) i (pcSwap h j)).hom ≫
        eqToHom (pCongr (swapAdj_comm L ‹_›).symm _ _)
  | [], i, j, _, h => by
    rw [swCongr F (swapAdj_nil i) j _ h, swCongr F (swapAdj_nil j) i _ h]
    simp [swIso, swapAdjSpanIso, eqToIso]
  | [a], i, j, _, h => by
    rw [swCongr F (swapAdj_singleton a i) j _ h, swCongr F (swapAdj_singleton a j) i _ h]
    simp [swIso, swapAdjSpanIso_singleton_hom]
  | a :: b :: L', 0, j, hij, h => by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have ha := h.2.1 a List.mem_cons_self; have hb := h.2.1 b (by simp)
    have hab : a ≠ b := fun e ↦ (List.nodup_cons.mp h.1).1 (e ▸ List.mem_cons_self)
    have h2 := pcTail (pcTail h); have hM : (T.erase a).erase b = (T.erase b).erase a :=
      Finset.erase_right_comm
    have h₂ : (T.erase a).erase b ⋖ T.erase b := hM ▸ ec2 hab.symm ha
    rw [swZero F h rfl (ec2 hab hb) (ec ha) h₂ (ec hb) h2,
      swCongr F (swapAdj_zero_cons a b L') (k + 2) _ (pcSwap0 h),
      swAdd2 F (pcSwap0 h) hM h₂ (ec hb) h2, swAdd2 F h rfl (ec2 hab hb) (ec ha) h2,
      swCongr F (swapAdj_add2_cons a b L' k) 0 _ (pcSwap2 h k),
      swZero F (pcSwap2 h k) rfl (ec2 hab hb) (ec ha) h₂ (ec hb) (pcSwap h2 k)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% (twoStepFaceIso_nat F (ec2 hab hb) (ec ha) h₂ (ec hb) (swIso F L' k h2).hom)]
    simp only [eqToHom_trans]
  | x :: xs, i + 1, j, hij, h => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hcov := ec (h.2.1 x List.mem_cons_self)
    rw [swSucc F i h hcov (pcTail h), swCongr F (swapAdj_succ_cons x xs i) (j' + 1) _ (pcSwapS h i),
      swSucc F j' (pcSwapS h i) hcov (pcSwap (pcTail h) i), swSucc F j' h hcov (pcTail h),
      swCongr F (swapAdj_succ_cons x xs j') (i + 1) _ (pcSwapS h j'),
      swSucc F i (pcSwapS h j') hcov (pcSwap (pcTail h) j')]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (F.edgeSpan hcov ◁ _), ← whiskerLeft_comp,
      swDisj F xs i j' (by omega) (pcTail h)]
    simp only [whiskerLeft_comp, wlEq, Category.assoc, eqToHom_trans]

private lemma swHex {n : ℕ} (F : BCF n) (hF : F.IsThreeCubeCoherent) {T S : FS n} :
    ∀ (L : LFin n) (i : ℕ) (hi : i + 2 < L.length) (h : PCond T S L), (swIso F L i h).hom ≫
      (swIso F (swapAdj L i) (i + 1) (pcSwap h i)).hom ≫
      (swIso F (swapAdj (swapAdj L i) (i + 1)) i (pcSwap (pcSwap h i) (i + 1))).hom =
      (swIso F L (i + 1) h).hom ≫ (swIso F (swapAdj L (i + 1)) i (pcSwap h (i + 1))).hom ≫
        (swIso F (swapAdj (swapAdj L (i + 1)) i) (i + 1) (pcSwap (pcSwap h (i + 1)) i)).hom ≫
        eqToHom (pCongr (swBraid hi).symm _ _)
  | [], _, hi, _ | [_], _, hi, _ | [_, _], _, hi, _ => by simp at hi
  | a :: b :: c :: L', 0, _, h => by
    have ha := h.2.1 a List.mem_cons_self; have hb := h.2.1 b (by simp)
    have hc := h.2.1 c (by simp)
    have hab : a ≠ b := fun e ↦ (List.nodup_cons.mp h.1).1 (e ▸ List.mem_cons_self)
    have hac : a ≠ c := fun e ↦ (List.nodup_cons.mp h.1).1 (e ▸ by simp)
    have hbc : b ≠ c := fun e ↦ (List.nodup_cons.mp (List.nodup_cons.mp h.1).2).1 (e ▸ by simp)
    let T₁ := (T.erase a).erase b; let T₂ := (T.erase a).erase c; let T₃ := (T.erase b).erase c
    let M := T₁.erase c
    have hT1 : T₁ = (T.erase b).erase a := Finset.erase_right_comm
    have hT2 : T₂ = (T.erase c).erase a := Finset.erase_right_comm
    have hT3 : T₃ = (T.erase c).erase b := Finset.erase_right_comm
    have hM2 : M = T₂.erase b := Finset.erase_right_comm
    have hM3 : M = T₃.erase a := hM2.trans (congrArg (·.erase b) hT2 |>.trans
      (Finset.erase_right_comm.trans (congrArg (·.erase a) hT3.symm)))
    have h₁ := ec3 hac hbc hc; have h₂ : M ⋖ T₂ := hM2 ▸ ec3 hab hbc.symm hb
    have h₃ : M ⋖ T₃ := hM3 ▸ ec3 hab.symm hac.symm ha
    have h₁₃ : T₁ ⋖ T.erase b := hT1 ▸ ec2 hab.symm ha
    have h₂₃ : T₂ ⋖ T.erase c := hT2 ▸ ec2 hac.symm ha
    have h₃₂ : T₃ ⋖ T.erase c := hT3 ▸ ec2 hbc.symm hb
    have h2 := pcTail (pcTail h); have hM := pcTail h2
    have h_bac := pcSwap0 h; have h_bca := pcSwap1 h_bac
    have h_acb := pcSwap1 h; have h_cab := pcSwap0 h_acb; let R := pSpan F L' hM
    rw [swZero F h rfl (ec2 hab hb) (ec ha) h₁₃ (ec hb) h2,
      twoStepFaceIso_congr_right F (ec2 hab hb) (ec ha) h₁₃ (ec hb) (pCons h2),
      swCongr F (swapAdj_zero_cons a b (c :: L')) 1 _ h_bac,
      swOneZero F h_bac hT1 rfl rfl (ec hb) h₁₃ (ec2 hbc hc) h₁ h₃ hM,
      swCongr F (by rw [swapAdj_zero_cons, swapAdj_1_cons] :
        swapAdj (swapAdj (a :: b :: c :: L') 0) 1 = b :: c :: a :: L') 0 _ h_bca,
      swZero F h_bca rfl (ec2 hbc hc) (ec hb) h₃₂ (ec hc) (pcTail (pcTail h_bca)),
      twoStepFaceIso_congr_right F (ec2 hbc hc) (ec hb) h₃₂ (ec hc) (R₂ := F.edgeSpan h₃ ≫ R)
        (by rw [pCons]; exact edgeCompEq F hM3.symm _ h₃ L' _ hM),
      swOneZero F h rfl rfl rfl (ec ha) (ec2 hab hb) (ec2 hac hc) h₁ h₂ hM,
      swCongr F (swapAdj_1_cons a b c L') 0 _ h_acb,
      swZero F h_acb rfl (ec2 hac hc) (ec ha) h₂₃ (ec hc) (pcTail (pcTail h_acb)),
      twoStepFaceIso_congr_right F (ec2 hac hc) (ec ha) h₂₃ (ec hc) (R₂ := F.edgeSpan h₂ ≫ R)
        (by rw [pCons]; exact edgeCompEq F hM2.symm _ h₂ L' _ hM),
      swCongr F (by rw [swapAdj_1_cons, swapAdj_zero_cons] :
        swapAdj (swapAdj (a :: b :: c :: L') 1) 0 = c :: a :: b :: L') 1 _ h_cab,
      swOneZero F h_cab hT2 hT3 hM2 (ec hc) h₂₃ h₃₂ h₂ h₃ hM]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hHex := threeStep_hex F hF h₁ h₂ h₃ (ec2 hab hb) (ec2 hac hc) h₁₃ (ec2 hbc hc) h₂₃ h₃₂
      (ec ha) (ec hb) (ec hc) R
    dsimp only [R, M, T₁] at hHex ⊢; simp only [Iso.trans_hom, whiskerLeftIso_hom] at hHex
    rw [reassoc_of% hHex]; simp only [eqToHom_trans]
  | x :: xs, i + 1, hi, h => by
    have hcov := ec (h.2.1 x List.mem_cons_self)
    have h1 := pcSwapS h i; have h2 := pcSwapS h (i + 1)
    have h12 := pcSwapS h1 (i + 1); have h21 := pcSwapS h2 i
    have ht1 := pcSwap (pcTail h) i; have ht2 := pcSwap (pcTail h) (i + 1)
    rw [swSucc F i h hcov (pcTail h), swCongr F (swapAdj_succ_cons x xs i) (i + 2) _ h1,
      swSucc F (i + 1) h1 hcov ht1,
      swCongr F (by rw [swapAdj_succ_cons, swapAdj_succ_cons] :
        swapAdj (swapAdj (x :: xs) (i + 1)) (i + 2) = x :: swapAdj (swapAdj xs i) (i + 1))
        (i + 1) _ h12,
      swSucc F i h12 hcov (pcSwap ht1 (i + 1)), swSucc F (i + 1) h hcov (pcTail h),
      swCongr F (swapAdj_succ_cons x xs (i + 1)) (i + 1) _ h2, swSucc F i h2 hcov ht2,
      swCongr F (by rw [swapAdj_succ_cons, swapAdj_succ_cons] :
        swapAdj (swapAdj (x :: xs) (i + 2)) (i + 1) = x :: swapAdj (swapAdj xs (i + 1)) i)
        (i + 2) _ h21,
      swSucc F (i + 1) h21 hcov (pcSwap ht2 i)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have ih' := congrArg (F.edgeSpan hcov ◁ ·)
      (swHex F hF xs i (Nat.lt_of_succ_lt_succ hi) (pcTail h))
    simp only [whiskerLeft_comp, wlEq] at ih'; rw [reassoc_of% ih']; simp only [eqToHom_trans]

/-! ### 3. Bubble-Sort Coherence, `SwapReachable`, and Groupoid Laws -/

private lemma geLeft {α : Type*} : ∀ {L : List α} {k : ℕ} (_ : k + 1 < L.length),
    (swapAdj L k)[k]'(by rw [swapAdj_length]; omega) = L[k + 1]
  | _ :: _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => geLeft (L := xs) (k := k) (Nat.lt_of_succ_lt_succ hk)

private lemma geRight {α : Type*} : ∀ {L : List α} {k : ℕ} (_ : k + 1 < L.length),
    (swapAdj L k)[k + 1]'(by rw [swapAdj_length]; omega) = L[k]'(by omega)
  | _ :: _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => geRight (L := xs) (k := k) (Nat.lt_of_succ_lt_succ hk)

private lemma geLt {α : Type*} : ∀ {L : List α} {k m : ℕ} (_ : m < k) (hL : m < L.length),
    (swapAdj L k)[m]'(by rw [swapAdj_length]; exact hL) = L[m]
  | [], _, _, _, hL | [_], _, _ + 1, _, hL => by simp at hL
  | [_], _, 0, _, _ => by simp | _ :: _ :: _, 0, _, _, _ => by omega
  | _ :: _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, k + 1, m + 1, _, hL => geLt (L := xs) (by omega) (Nat.lt_of_succ_lt_succ hL)

private lemma geGe {α : Type*} : ∀ {L : List α} {k m : ℕ} (_ : k + 2 ≤ m) (hL : m < L.length),
    (swapAdj L k)[m]'(by rw [swapAdj_length]; exact hL) = L[m]
  | [], _, _, _, hL => by simp at hL | [_], _, _, _, hL => by simp at hL; omega
  | _ :: _ :: _, 0, 0, _, _ | _ :: _ :: _, 0, 1, _, _ | _ :: xs, _ + 1, 0, _, _ => by omega
  | _ :: _ :: _, 0, _ + 2, _, _ => rfl
  | _ :: xs, k + 1, m + 1, _, hL => geGe (L := xs) (by omega) (Nat.lt_of_succ_lt_succ hL)

private lemma firstInv?_le {n : ℕ} : ∀ {L : LFin n} {j i : ℕ}, firstInv? L = some j →
    (hLen : i + 1 < L.length) → L[i + 1] < L[i] → j ≤ i
  | [], _, _, h, _, _ | [_], _, _, h, _, _ => by simp [firstInv?] at h
  | a :: b :: _, _, 0, h, _, hlt => by
    have h0 : b < a := hlt; simp only [firstInv?, h0, ↓reduceIte, Option.some.injEq] at h; omega
  | a :: b :: xs, _, i + 1, h, hLen, hlt => by
    by_cases h0 : b < a
    · simp only [firstInv?, h0, ↓reduceIte, Option.some.injEq] at h; omega
    · simp only [firstInv?, h0, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j', hj', rfl⟩ := h
      exact Nat.succ_le_succ (firstInv?_le hj' (Nat.lt_of_succ_lt_succ hLen) hlt)

private lemma pSwSort {n : ℕ} {F : BCF n} {T S : FS n} (L : LFin n) (i : ℕ)
    (h₁ : PCond T S (L.toFinset.sort (· ≤ ·)))
    (h₂ : PCond T S ((swapAdj L i).toFinset.sort (· ≤ ·))) :
    pSpan F (L.toFinset.sort (· ≤ ·)) h₁ = pSpan F ((swapAdj L i).toFinset.sort (· ≤ ·)) h₂ :=
  pCongr (congrArg (·.sort (· ≤ ·)) (swapAdj_toFinset L i).symm) h₁ h₂

private lemma icLt {n : ℕ} {L : LFin n} {i : ℕ} (hLen : i + 1 < L.length)
    (hlt : L[i + 1] < L[i]) : invCount (swapAdj L i) < invCount L := by
  have := invCount_swapAdj_lt hLen hlt; omega

/-- Canonical bubble-sort `2`-isomorphism sorting `pathSpanAt F L h` into the ascending
`Finset.sort` path `pathSpanAt F (L.toFinset.sort (· ≤ ·)) h.sort`. -/
def pathSpanAtSortIso {n : ℕ} (F : BurnsideCubeFunctor n) {T S : Finset (Fin n)}
    (L : List (Fin n)) (h : CubePathCond T S L) :
    pathSpanAt F L h ≅ pathSpanAt F (L.toFinset.sort (· ≤ ·)) h.sort :=
  match hfi : firstInv? L with
  | none => eqToIso (pCongr (eq_sort_of_invCount_zero h.1 (firstInv?_eq_none hfi)) h _)
  | some j =>
    have := let ⟨hL, hlt⟩ := firstInv?_eq_some hfi; icLt hL hlt
    swIso F L j h ≪≫ pathSpanAtSortIso F (swapAdj L j) (pcSwap h j) ≪≫
      eqToIso (pCongr (congrArg (·.sort (· ≤ ·)) (swapAdj_toFinset L j)) _ _)
termination_by invCount L

private lemma sortIso_congr {n : ℕ} (F : BCF n) {T S : FS n} {L₁ L₂ : LFin n} (hL : L₁ = L₂)
    (h₁ : PCond T S L₁) (h₂ : PCond T S L₂) :
    (pathSpanAtSortIso F L₁ h₁).hom = eqToHom (pCongr hL h₁ h₂) ≫
      (pathSpanAtSortIso F L₂ h₂).hom ≫ eqToHom (pCongr (congrArg (·.sort (· ≤ ·))
        (congrArg List.toFinset hL.symm)) (pcSort h₂) (pcSort h₁)) := by subst hL; simp

private lemma sortIso_eqToHom {n : ℕ} (F : BCF n) {T S : FS n} {L₁ L₂ : LFin n} (hL : L₁ = L₂)
    (h₁ : PCond T S L₁) (h₂ : PCond T S L₂) :
    eqToHom (pCongr hL h₁ h₂) ≫ (pathSpanAtSortIso F L₂ h₂).hom =
      (pathSpanAtSortIso F L₁ h₁).hom ≫ eqToHom (pCongr (congrArg (·.sort (· ≤ ·))
        (congrArg List.toFinset hL)) (pcSort h₁) (pcSort h₂)) := by subst hL; simp

private lemma sortIso_some {n : ℕ} (F : BCF n) {T S : FS n} (L : LFin n) (h : PCond T S L)
    {j : ℕ} (hfi : firstInv? L = some j) :
    (pathSpanAtSortIso F L h).hom = (swIso F L j h).hom ≫
      (pathSpanAtSortIso F (swapAdj L j) (pcSwap h j)).hom ≫
      eqToHom (pCongr (congrArg (·.sort (· ≤ ·)) (swapAdj_toFinset L j)) _ _) := by
  rw [pathSpanAtSortIso]
  split
  · next h' => simp [hfi] at h'
  · next j' h' => obtain rfl : j' = j := Option.some.inj (h'.symm.trans hfi); rfl

private lemma swapAdj_len_le {α : Type*} : ∀ {L : List α} {i : ℕ}, L.length ≤ i + 1 →
    swapAdj L i = L
  | [], _, _ => swapAdj_nil _ | [a], i, _ => swapAdj_singleton a i
  | _ :: _ :: _, 0, h => by simp at h
  | x :: xs, i + 1, h => congrArg (x :: ·) (swapAdj_len_le (Nat.le_of_succ_le_succ h))

private lemma swEqLenLe {n : ℕ} (F : BCF n) {T S : FS n} : ∀ (L : LFin n) (i : ℕ)
    (_ : L.length ≤ i + 1) (h : PCond T S L), (swIso F L i h).hom =
      eqToHom (pCongr (swapAdj_len_le ‹_›).symm h _)
  | [], _, _, h => by rw [swIso]; rfl
  | [a], i, _, h => swapAdjSpanIso_singleton_hom F a i h
  | _ :: _ :: _, 0, hi, _ => by simp at hi
  | x :: xs, i + 1, hi, h => by
    rw [swSucc F i h (ec (h.2.1 x List.mem_cons_self)) (pcTail h),
      swEqLenLe F xs i (Nat.le_of_succ_le_succ hi) (pcTail h), wlEq, eqToHom_trans, eqToHom_trans]

private lemma swCompSortLt {n : ℕ} (F : BCF n) (hF : F.IsThreeCubeCoherent) {T S : FS n} :
    ∀ (L : LFin n) (i : ℕ) (hLen : i + 1 < L.length), L[i + 1] < L[i] → ∀ (h : PCond T S L),
      (swIso F L i h).hom ≫ (pathSpanAtSortIso F (swapAdj L i) (pcSwap h i)).hom =
        (pathSpanAtSortIso F L h).hom ≫ eqToHom (pSwSort L i (pcSort h) (pcSort (pcSwap h i)))
  | L, i, hLen, hlt, h => by
    cases hfi : firstInv? L with
    | none => have := firstInv?_eq_none hfi; have := invCount_swapAdj_lt hLen hlt; omega
    | some j =>
      obtain ⟨hLenJ, hltJ⟩ := firstInv?_eq_some hfi
      rcases Nat.lt_or_eq_of_le (firstInv?_le hfi hLen hlt) with hlt_ji | rfl
      · have hici := icLt hLen hlt; have hicj := icLt hLenJ hltJ
        by_cases hij1 : i = j + 1
        · subst hij1
          have h1 : j + 1 < (swapAdj L (j + 1)).length := by rw [swapAdj_length]; omega
          have h2 : j + 2 < (swapAdj L j).length := by rw [swapAdj_length]; omega
          have h12 : j + 2 < (swapAdj (swapAdj L (j + 1)) j).length := by
            simp [swapAdj_length]; omega
          have h21 : j + 1 < (swapAdj (swapAdj L j) (j + 1)).length := by
            simp [swapAdj_length]; omega
          have hL1 : (swapAdj L (j + 1))[j + 1]'h1 < (swapAdj L (j + 1))[j]'(by omega) := by
            rw [geLeft hLen, geLt (by omega) (by omega)]; exact hlt.trans hltJ
          have _ := Nat.lt_trans (icLt h1 hL1) hici
          have hL12 : (swapAdj (swapAdj L (j + 1)) j)[j + 2]'h12 <
              (swapAdj (swapAdj L (j + 1)) j)[j + 1]'(by omega) := by
            rw [geGe (by omega) (by rw [swapAdj_length]; omega), geRight h1, geRight hLen,
              geLt (by omega) (by omega)]; exact hltJ
          have hL2 : (swapAdj L j)[j + 2]'h2 < (swapAdj L j)[j + 1]'(by omega) := by
            rw [geGe (by omega) hLen, geRight hLenJ]; exact hlt.trans hltJ
          have _ := Nat.lt_trans (icLt h2 hL2) hicj
          have hL21 : (swapAdj (swapAdj L j) (j + 1))[j + 1]'h21 <
              (swapAdj (swapAdj L j) (j + 1))[j]'(by omega) := by
            rw [geLeft h2, geLt (Nat.lt_succ_self j) (by rw [swapAdj_length]; omega),
              geGe (le_refl (j + 2)) hLen, geLeft hLenJ]
            exact hlt
          rw [← cancel_mono (eqToHom (pSwSort (swapAdj L (j + 1)) j
                (pcSort (pcSwap h (j + 1))) (pcSort (pcSwap (pcSwap h (j + 1)) j))) ≫
              eqToHom (pSwSort (swapAdj (swapAdj L (j + 1)) j) (j + 1)
                (pcSort (pcSwap (pcSwap h (j + 1)) j))
                (pcSort (pcSwap (pcSwap (pcSwap h (j + 1)) j) (j + 1))))),
            Category.assoc, ← Category.assoc (pathSpanAtSortIso F (swapAdj L (j + 1)) _).hom,
            ← swCompSortLt F hF _ j h1 hL1 (pcSwap h (j + 1)), Category.assoc,
            ← swCompSortLt F hF _ (j + 1) h12 hL12 _,
            sortIso_congr F (swBraid hLen).symm _ (pcSwap (pcSwap (pcSwap h j) (j + 1)) j),
            reassoc_of% (swHex F hF L j hLen h).symm,
            reassoc_of% (swCompSortLt F hF _ j h21 hL21 _),
            reassoc_of% (swCompSortLt F hF _ (j + 1) h2 hL2 (pcSwap h j)),
            sortIso_some F L h hfi]; simp only [Category.assoc, eqToHom_trans]
        · have hij2 : j + 2 ≤ i := by omega
          have hiL : j + 1 < (swapAdj L i).length := by rw [swapAdj_length]; omega
          have hjL : i + 1 < (swapAdj L j).length := by rw [swapAdj_length]; exact hLen
          have hLi : (swapAdj L i)[j + 1]'hiL < (swapAdj L i)[j]'(by omega) := by
            rw [geLt (by omega) (by omega), geLt (by omega) (by omega)]; exact hltJ
          have hLj : (swapAdj L j)[i + 1]'hjL < (swapAdj L j)[i]'(by omega) := by
            rw [geGe (by omega) (by omega), geGe (by omega) (by omega)]; exact hlt
          rw [← cancel_mono (eqToHom (pSwSort (swapAdj L i) j
              (pcSort (pcSwap h i)) (pcSort (pcSwap (pcSwap h i) j)))), Category.assoc,
            ← swCompSortLt F hF (swapAdj L i) j hiL hLi (pcSwap h i),
            sortIso_congr F (swapAdj_comm L hij2).symm _ (pcSwap (pcSwap h j) i)]
          simp only [Category.assoc]
          rw [reassoc_of% (swDisj F L j i hij2 h).symm,
            reassoc_of% (swCompSortLt F hF (swapAdj L j) i hjL hLj (pcSwap h j)),
            sortIso_some F L h hfi]; simp only [Category.assoc, eqToHom_trans]
      · rw [sortIso_some F L h hfi]; simp [Category.assoc, eqToHom_trans]
termination_by L => invCount L

private lemma swCompSort {n : ℕ} (F : BCF n) (hF : F.IsThreeCubeCoherent) {T S : FS n}
    (L : LFin n) (i : ℕ) (h : PCond T S L) : (swIso F L i h).hom ≫
      (pathSpanAtSortIso F (swapAdj L i) (pcSwap h i)).hom = (pathSpanAtSortIso F L h).hom ≫
      eqToHom (pSwSort L i (pcSort h) (pcSort (pcSwap h i))) := by
  by_cases hLen : i + 1 < L.length
  · have hne : L[i + 1] ≠ L[i] := fun heq ↦ by have := h.1.getElem_inj_iff.mp heq; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact swCompSortLt F hF L i hLen hlt h
    · have hsw_lt : (swapAdj L i)[i + 1]'(by rw [swapAdj_length]; exact hLen) <
          (swapAdj L i)[i]'(by rw [swapAdj_length]; omega) := by
        rw [geLeft hLen, geRight hLen]; exact hgt
      have hcomp := congrArg ((swIso F L i h).hom ≫ ·) (swCompSortLt F hF (swapAdj L i) i
        (by rw [swapAdj_length]; exact hLen) hsw_lt (pcSwap h i))
      simp only [← Category.assoc, swSymm] at hcomp; rw [sortIso_eqToHom F (swapAdj_invol L i).symm]
        at hcomp; simp only [Category.assoc] at hcomp
      rw [← cancel_mono (eqToHom (pSwSort (swapAdj L i) i
        (pcSort (pcSwap h i)) (pcSort (pcSwap (pcSwap h i) i))))]
      simp only [Category.assoc, hcomp.symm, eqToHom_trans]
  · have hle : L.length ≤ i + 1 := Nat.le_of_not_lt hLen
    rw [swEqLenLe F L i hle h, sortIso_eqToHom F (swapAdj_len_le hle).symm]

/-- Predicate characterizing `2`-morphisms between `pathSpanAt` spans generated by list equalities
and adjacent-swap `2`-isomorphisms `swapAdjSpanIso`. -/
inductive SwapReachable {n : ℕ} (F : BurnsideCubeFunctor n) {T S : Finset (Fin n)} :
    ∀ {L₁ L₂ : List (Fin n)} (h₁ : CubePathCond T S L₁) (h₂ : CubePathCond T S L₂),
      (pathSpanAt F L₁ h₁ ⟶ pathSpanAt F L₂ h₂) → Prop
  | congr {L₁ L₂ : List (Fin n)} (hL : L₁ = L₂) (h₁ : CubePathCond T S L₁)
      (h₂ : CubePathCond T S L₂) :
      SwapReachable F h₁ h₂ (eqToHom (pathSpanAt_congr hL h₁ h₂))
  | step {L : List (Fin n)} (i : ℕ) (h : CubePathCond T S L) :
      SwapReachable F h (h.swap i) (swapAdjSpanIso F L i h).hom
  | trans {L₁ L₂ L₃ : List (Fin n)} {h₁ : CubePathCond T S L₁} {h₂ : CubePathCond T S L₂}
      {h₃ : CubePathCond T S L₃}
      {α : pathSpanAt F L₁ h₁ ⟶ pathSpanAt F L₂ h₂}
      {β : pathSpanAt F L₂ h₂ ⟶ pathSpanAt F L₃ h₃} :
      SwapReachable F h₁ h₂ α → SwapReachable F h₂ h₃ β → SwapReachable F h₁ h₃ (α ≫ β)

private lemma swIso_toFinset {n : ℕ} {F : BCF n} {T S : FS n} {L₁ L₂ : LFin n}
    {h₁ : PCond T S L₁} {h₂ : PCond T S L₂} {α : pSpan F L₁ h₁ ⟶ pSpan F L₂ h₂}
    (hα : SwapReachable F h₁ h₂ α) : L₁.toFinset = L₂.toFinset := by
  induction hα with
  | congr hL => subst hL; rfl
  | step i => exact (swapAdj_toFinset _ i).symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma swIso_eq_sort {n : ℕ} {F : BCF n} (hF : F.IsThreeCubeCoherent) {T S : FS n}
    {L₁ L₂ : LFin n} {h₁ : PCond T S L₁} {h₂ : PCond T S L₂} {α : pSpan F L₁ h₁ ⟶ pSpan F L₂ h₂}
    (hα : SwapReachable F h₁ h₂ α) :
    α ≫ (pathSpanAtSortIso F L₂ h₂).hom = (pathSpanAtSortIso F L₁ h₁).hom ≫
      eqToHom (pCongr (congrArg (·.sort (· ≤ ·)) (swIso_toFinset hα)) (pcSort h₁) (pcSort h₂)) := by
  induction hα with
  | congr hL => subst hL; simp
  | step i h => exact swCompSort F hF _ i h
  | trans _ _ ih₁ ih₂ => rw [Category.assoc, ih₂, reassoc_of% ih₁, eqToHom_trans]

/-- Uniqueness of `SwapReachable` `2`-morphisms under `3`-cube coherence. -/
theorem SwapReachable.eq_of_isThreeCubeCoherent {n : ℕ} {F : BurnsideCubeFunctor n}
    (hF : F.IsThreeCubeCoherent) {T S : Finset (Fin n)} {L₁ L₂ : List (Fin n)}
    {h₁ : CubePathCond T S L₁} {h₂ : CubePathCond T S L₂}
    {α β : pathSpanAt F L₁ h₁ ⟶ pathSpanAt F L₂ h₂}
    (hα : SwapReachable F h₁ h₂ α) (hβ : SwapReachable F h₁ h₂ β) : α = β := by
  rw [← cancel_mono (pathSpanAtSortIso F L₂ h₂).hom, swIso_eq_sort hF hα, swIso_eq_sort hF hβ]

/-- Every canonical bubble-sort `2`-isomorphism `(pathSpanAtSortIso F L h).hom` is
`SwapReachable`. -/
lemma SwapReachable.pathSpanAtSortIso {n : ℕ} (F : BurnsideCubeFunctor n)
    {T S : Finset (Fin n)} (L : List (Fin n)) (h : CubePathCond T S L) :
    SwapReachable F h h.sort (pathSpanAtSortIso F L h).hom := by
  cases hfi : firstInv? L with
  | none =>
    rw [_root_.PaperLib.KhovanovHomotopy.pathSpanAtSortIso]; split
    · exact SwapReachable.congr (eq_sort_of_invCount_zero h.1 (firstInv?_eq_none hfi)) h _
    · next h' => simp [hfi] at h'
  | some j =>
    have := let ⟨hL, hlt⟩ := firstInv?_eq_some hfi; icLt hL hlt
    rw [sortIso_some F L h hfi]
    exact SwapReachable.trans (SwapReachable.step j h)
      (SwapReachable.trans (SwapReachable.pathSpanAtSortIso F _ (pcSwap h j))
        (SwapReachable.congr (congrArg (·.sort (· ≤ ·)) (swapAdj_toFinset L j)) _ _))
termination_by invCount L

/-- Left-whiskering a `SwapReachable` `2`-morphism by a single covering edge preserves
`SwapReachable`. -/
lemma SwapReachable.whiskerLeft_edge {n : ℕ} (F : BurnsideCubeFunctor n) {T S : Finset (Fin n)}
    (a : Fin n) (hcov : T.erase a ⋖ T) {L₁ L₂ : List (Fin n)}
    {h₁ : CubePathCond (T.erase a) S L₁} {h₂ : CubePathCond (T.erase a) S L₂}
    (hc₁ : CubePathCond T S (a :: L₁)) (hc₂ : CubePathCond T S (a :: L₂))
    {α : pathSpanAt F L₁ h₁ ⟶ pathSpanAt F L₂ h₂} (hα : SwapReachable F h₁ h₂ α) :
    SwapReachable F hc₁ hc₂
      (eqToHom (pathSpanAt_cons hc₁) ≫ F.edgeSpan hcov ◁ α ≫
        eqToHom (pathSpanAt_cons hc₂).symm) := by
  induction hα with
  | congr hL => subst hL; simpa using SwapReachable.congr rfl hc₁ hc₂
  | @step L i h =>
    have hs : SwapReachable F hc₁ hc₂ _ :=
      SwapReachable.trans (SwapReachable.step (i + 1) hc₁)
        (SwapReachable.congr (swapAdj_succ_cons a L i) _ hc₂)
    rw [swSucc F i hc₁ hcov h] at hs
    simpa only [Category.assoc, eqToHom_trans] using hs
  | @trans _ L₂' _ _ h₂' _ _ _ _ _ ih₁ ih₂ =>
    have hc₂' : PCond T S (a :: L₂') := ⟨List.nodup_cons.mpr ⟨fun ha ↦ (Finset.mem_erase.mp
      (h₂'.2.1 a ha)).1 rfl, h₂'.1⟩, fun c hc ↦ (List.mem_cons.mp hc).elim (fun e ↦ e ▸ hc₁.2.1 a
      List.mem_cons_self) (fun hc' ↦ (Finset.mem_erase.mp (h₂'.2.1 c hc')).2),
      (sdiff_erase_eq T a L₂').symm.trans h₂'.2.2⟩
    simpa only [whiskerLeft_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp] using SwapReachable.trans (ih₁ hc₁ hc₂') (ih₂ hc₂' hc₂)

private lemma sdiff_toFinset_eq {α : Type*} [DecidableEq α] {T S₁ S₂ : Finset α} (h₁ : S₁ ⊆ T)
    (h₂ : S₂ ⊆ T) (h : T \ S₁ = T \ S₂) : S₁ = S₂ := by
  simpa [Finset.sdiff_sdiff_eq_self h₁, Finset.sdiff_sdiff_eq_self h₂] using congrArg (T \ ·) h

private lemma tr_list_congr {n : ℕ} (F : BCF n) (T : FS n) {L₁ L₂ : LFin n} (hL : L₁ = L₂)
    {S : FS n} (hnd₁ : L₁.Nodup) (hsub₁ : ∀ c ∈ L₁, c ∈ T) (h₁ : T \ L₁.toFinset = S)
    (hnd₂ : L₂.Nodup) (hsub₂ : ∀ c ∈ L₂, c ∈ T) (h₂ : T \ L₂.toFinset = S) :
    transportSpan F rfl h₁ (pathSpan F T L₁ hnd₁ hsub₁) =
      transportSpan F rfl h₂ (pathSpan F T L₂ hnd₂ hsub₂) := by subst hL; rfl

/-- Canonical `2`-isomorphism sorting `pathSpan F T L` into the ascending `Finset.sort` path. -/
def pathSpanSortIso {n : ℕ} (F : BurnsideCubeFunctor n) (T : Finset (Fin n))
    (L : List (Fin n)) (hnd : L.Nodup) (hsub : ∀ c ∈ L, c ∈ T) : pathSpan F T L hnd hsub ≅
      transportSpan F rfl (by
        have hs : (L.toFinset.sort (· ≤ ·)).toFinset = L.toFinset := by ext x; simp
        rw [hs] : T \ (L.toFinset.sort (· ≤ ·)).toFinset = T \ L.toFinset)
        (pathSpan F T (L.toFinset.sort (· ≤ ·)) (L.toFinset.sort_nodup _)
          (fun c hc ↦ hsub c (List.mem_toFinset.mp ((Finset.mem_sort _).mp hc)))) :=
  eqToIso (transportSpan_rfl F (pathSpan F T L hnd hsub)).symm ≪≫
    pathSpanAtSortIso F L ⟨hnd, hsub, rfl⟩

private lemma trSortHom {n : ℕ} (F : BCF n) {T S : FS n} (L : LFin n) (hnd : L.Nodup)
    (hsub : ∀ c ∈ L, c ∈ T) (hV : T \ L.toFinset = S) (h : PCond T S L) :
    (transportSpanIso F rfl hV (pathSpanSortIso F T L hnd hsub)).hom = eqToHom (rfl :
      transportSpan F rfl hV (pathSpan F T L hnd hsub) = pSpan F L h) ≫
      (pathSpanAtSortIso F L h).hom ≫
      eqToHom (by rw [transportSpan_trans] : pSpan F (L.toFinset.sort (· ≤ ·)) (pcSort h) = _) := by
  subst hV; simp only [transportSpanIso_rfl, pathSpanSortIso, Iso.trans_hom, eqToIso.hom,
    eqToHom_refl, Category.id_comp]; rfl

/-- `pathSpanSortIso` is invariant under adjacent swaps `swapAdjIso` under `3`-cube coherence. -/
theorem pathSpanSortIso_swapAdj {n : ℕ} (F : BurnsideCubeFunctor n)
    (hF : F.IsThreeCubeCoherent) (T : Finset (Fin n)) (L : List (Fin n)) (i : ℕ)
    (hnd : L.Nodup) (hsub : ∀ c ∈ L, c ∈ T) :
    (swapAdjIso F T L i hnd hsub).hom ≫ (transportSpanIso F rfl (swapAdj_sdiff_eq T L i)
      (pathSpanSortIso F T (swapAdj L i) (swapAdj_nodup i hnd) (swapAdj_sub i hsub))).hom ≫
      eqToHom (by
        rw [transportSpan_trans]; exact tr_list_congr F T
          (congrArg (·.sort (· ≤ ·)) (swapAdj_toFinset L i)) _ _ _ _ _ _) =
      (pathSpanSortIso F T L hnd hsub).hom := by
  have hc := swCompSort F hF L i ⟨hnd, hsub, rfl⟩
  rw [trSortHom F (swapAdj L i) _ _ (swapAdj_sdiff_eq T L i) (pcSwap ⟨hnd, hsub, rfl⟩ i)]
  dsimp only [swapAdjIso, pathSpanSortIso]; simp only [Iso.trans_hom, eqToIso.hom, eqToHom_refl,
    Category.id_comp, Category.assoc]; rw [reassoc_of% hc]; simp only [eqToHom_trans, eqToHom_refl,
    Category.comp_id]

private lemma swIso_inv {n : ℕ} {F : BCF n} {T S : FS n} {L₁ L₂ : LFin n} {h₁ : PCond T S L₁}
    {h₂ : PCond T S L₂} {α : pSpan F L₁ h₁ ≅ pSpan F L₂ h₂}
    (hα : SwapReachable F h₁ h₂ α.hom) : SwapReachable F h₂ h₁ α.inv := by
  suffices ∀ {A B} {hA : PCond T S A} {hB : PCond T S B} {f : pSpan F A hA ⟶ pSpan F B hB},
      SwapReachable F hA hB f → ∃ g, SwapReachable F hB hA g ∧ f ≫ g = 𝟙 _ by
    obtain ⟨β, hβ, hc⟩ := this hα
    rwa [← Category.comp_id α.inv, ← hc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  intro A B hA hB f hf
  induction hf with
  | congr hL hA => subst hL; exact ⟨𝟙 _, SwapReachable.congr rfl hA hA, by simp⟩
  | @step L i h =>
    exact ⟨(swIso F (swapAdj L i) i (pcSwap h i)).hom ≫ eqToHom (pCongr (swapAdj_invol L i) _ h),
      SwapReachable.trans (SwapReachable.step i (pcSwap h i))
        (SwapReachable.congr (swapAdj_invol L i) _ h),
      by rw [← Category.assoc, swSymm]; simp⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨β₁, hβ₁, he₁⟩ := ih₁; obtain ⟨β₂, hβ₂, he₂⟩ := ih₂
    exact ⟨β₂ ≫ β₁, SwapReachable.trans hβ₂ hβ₁, by simp [reassoc_of% he₂, he₁]⟩

private def pIsoTo {n : ℕ} (F : BCF n) {T S : FS n} (L₁ L₂ : LFin n) (h₁ : PCond T S L₁)
    (h₂ : PCond T S L₂) (hs : L₁.toFinset.sort (· ≤ ·) = L₂.toFinset.sort (· ≤ ·)) :
    pSpan F L₁ h₁ ≅ pSpan F L₂ h₂ :=
  pathSpanAtSortIso F L₁ h₁ ≪≫ eqToIso (pCongr hs (pcSort h₁) (pcSort h₂)) ≪≫
    (pathSpanAtSortIso F L₂ h₂).symm

/-- Canonical `2`-isomorphism `pathSpan F T L₁ ≅ transport ... (pathSpan F T L₂)` between any
two paths removing the same elements (`T \ L₁.toFinset = T \ L₂.toFinset`). -/
def pathSpanIso {n : ℕ} (F : BurnsideCubeFunctor n) (T : Finset (Fin n))
    (L₁ L₂ : List (Fin n)) (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (hsub₁ : ∀ c ∈ L₁, c ∈ T) (hsub₂ : ∀ c ∈ L₂, c ∈ T)
    (hEq : T \ L₁.toFinset = T \ L₂.toFinset) :
    pathSpan F T L₁ hnd₁ hsub₁ ≅ transportSpan F rfl hEq.symm (pathSpan F T L₂ hnd₂ hsub₂) :=
  eqToIso (transportSpan_rfl F (pathSpan F T L₁ hnd₁ hsub₁)).symm ≪≫
    pIsoTo F L₁ L₂ ⟨hnd₁, hsub₁, rfl⟩ ⟨hnd₂, hsub₂, hEq.symm⟩ (congrArg (·.sort (· ≤ ·))
      (sdiff_toFinset_eq (fun c hc ↦ hsub₁ c (List.mem_toFinset.mp hc))
        (fun c hc ↦ hsub₂ c (List.mem_toFinset.mp hc)) hEq))

private lemma pIsoTo_swIso {n : ℕ} (F : BCF n) {T S : FS n} (L₁ L₂ : LFin n) (h₁ : PCond T S L₁)
    (h₂ : PCond T S L₂) (hs : L₁.toFinset.sort (· ≤ ·) = L₂.toFinset.sort (· ≤ ·)) :
    SwapReachable F h₁ h₂ (pIsoTo F L₁ L₂ h₁ h₂ hs).hom := by
  dsimp only [pIsoTo]; simp only [Iso.trans_hom, eqToIso.hom, Iso.symm_hom]
  exact SwapReachable.trans (SwapReachable.pathSpanAtSortIso F L₁ h₁)
    (SwapReachable.trans (SwapReachable.congr hs _ _)
      (swIso_inv (SwapReachable.pathSpanAtSortIso F L₂ h₂)))

/-- `pathSpanIso` on identical paths reduces to the identity `2`-isomorphism. -/
@[simp] theorem pathSpanIso_self {n : ℕ} (F : BurnsideCubeFunctor n) (T : Finset (Fin n))
    (L : List (Fin n)) (hnd : L.Nodup) (hsub : ∀ c ∈ L, c ∈ T) :
    (pathSpanIso F T L L hnd hnd hsub hsub rfl).hom = 𝟙 _ := by
  simp only [pathSpanIso, pIsoTo, Iso.trans_hom, eqToIso.hom, Iso.symm_hom, eqToHom_refl,
    Category.id_comp, Iso.hom_inv_id]; rfl

private lemma trPathHom {n : ℕ} (F : BCF n) {T S : FS n} (L₁ L₂ : LFin n) (hnd₁ : L₁.Nodup)
    (hnd₂ : L₂.Nodup) (hsub₁ : ∀ c ∈ L₁, c ∈ T) (hsub₂ : ∀ c ∈ L₂, c ∈ T)
    (hEq : T \ L₁.toFinset = T \ L₂.toFinset) (hV : T \ L₁.toFinset = S) (h₁ : PCond T S L₁)
    (h₂ : PCond T S L₂) (hs : L₁.toFinset.sort (· ≤ ·) = L₂.toFinset.sort (· ≤ ·)) :
    (transportSpanIso F rfl hV (pathSpanIso F T L₁ L₂ hnd₁ hnd₂ hsub₁ hsub₂ hEq)).hom = eqToHom
      (rfl : transportSpan F rfl hV (pathSpan F T L₁ hnd₁ hsub₁) = pSpan F L₁ h₁) ≫
      (pIsoTo F L₁ L₂ h₁ h₂ hs).hom ≫
      eqToHom (by rw [transportSpan_trans] : pSpan F L₂ h₂ = _) := by
  subst hV; simp only [transportSpanIso_rfl, pathSpanIso, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
    Category.id_comp]; rfl

/-- Symmetry of `pathSpanIso`. -/
theorem pathSpanIso_symm {n : ℕ} (F : BurnsideCubeFunctor n) (T : Finset (Fin n))
    (L₁ L₂ : List (Fin n)) (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup)
    (hsub₁ : ∀ c ∈ L₁, c ∈ T) (hsub₂ : ∀ c ∈ L₂, c ∈ T)
    (hEq : T \ L₁.toFinset = T \ L₂.toFinset) :
    (pathSpanIso F T L₁ L₂ hnd₁ hnd₂ hsub₁ hsub₂ hEq).inv = eqToHom rfl ≫
      (transportSpanIso F rfl hEq.symm
        (pathSpanIso F T L₂ L₁ hnd₂ hnd₁ hsub₂ hsub₁ hEq.symm)).hom ≫
      eqToHom (by rw [transportSpan_trans]; rfl) := by
  have hs := congrArg (·.sort (· ≤ ·)) (sdiff_toFinset_eq (fun c hc ↦
    hsub₂ c (List.mem_toFinset.mp hc)) (fun c hc ↦ hsub₁ c (List.mem_toFinset.mp hc)) hEq.symm)
  rw [trPathHom F L₂ L₁ hnd₂ hnd₁ hsub₂ hsub₁ hEq.symm hEq.symm ⟨hnd₂, hsub₂, hEq.symm⟩
    ⟨hnd₁, hsub₁, rfl⟩ hs]
  dsimp only [pathSpanIso, pIsoTo]; simp only [Iso.trans_inv, eqToIso.inv, Iso.symm_inv,
    Iso.trans_hom, eqToIso.hom, Iso.symm_hom, eqToHom_refl, Category.id_comp, Category.assoc,
    eqToHom_trans]

/-- Transitivity of `pathSpanIso`: composing `pathSpanIso L₁ L₂` and `pathSpanIso L₂ L₃`
yields `pathSpanIso L₁ L₃`. -/
theorem pathSpanIso_trans {n : ℕ} (F : BurnsideCubeFunctor n) (T : Finset (Fin n))
    (L₁ L₂ L₃ : List (Fin n)) (hnd₁ : L₁.Nodup) (hnd₂ : L₂.Nodup) (hnd₃ : L₃.Nodup)
    (hsub₁ : ∀ c ∈ L₁, c ∈ T) (hsub₂ : ∀ c ∈ L₂, c ∈ T) (hsub₃ : ∀ c ∈ L₃, c ∈ T)
    (h₁₂ : T \ L₁.toFinset = T \ L₂.toFinset) (h₂₃ : T \ L₂.toFinset = T \ L₃.toFinset) :
    (pathSpanIso F T L₁ L₂ hnd₁ hnd₂ hsub₁ hsub₂ h₁₂).hom ≫
        (transportSpanIso F rfl h₁₂.symm
          (pathSpanIso F T L₂ L₃ hnd₂ hnd₃ hsub₂ hsub₃ h₂₃)).hom ≫
        eqToHom (by rw [transportSpan_trans]) =
      (pathSpanIso F T L₁ L₃ hnd₁ hnd₃ hsub₁ hsub₃ (h₁₂.trans h₂₃)).hom := by
  have hs := congrArg (·.sort (· ≤ ·)) (sdiff_toFinset_eq (fun c hc ↦
    hsub₂ c (List.mem_toFinset.mp hc)) (fun c hc ↦ hsub₃ c (List.mem_toFinset.mp hc)) h₂₃)
  rw [trPathHom F L₂ L₃ hnd₂ hnd₃ hsub₂ hsub₃ h₂₃ h₁₂.symm ⟨hnd₂, hsub₂, h₁₂.symm⟩
    ⟨hnd₃, hsub₃, (h₁₂.trans h₂₃).symm⟩ hs]
  dsimp only [pathSpanIso, pIsoTo]; simp only [Iso.trans_hom, eqToIso.hom, Iso.symm_hom,
    Category.assoc]
  rw [show eqToHom (rfl : transportSpan F rfl h₁₂.symm (pathSpan F T L₂ hnd₂ hsub₂) =
    pSpan F L₂ ⟨hnd₂, hsub₂, h₁₂.symm⟩) = 𝟙 _ from rfl, Category.id_comp, Iso.inv_hom_id_assoc]
  simp only [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- When `F.IsThreeCubeCoherent`, `pathSpanIso` restricts on adjacent swaps to `swapAdjIso`. -/
theorem pathSpanIso_swapAdj {n : ℕ} (F : BurnsideCubeFunctor n) (hF : F.IsThreeCubeCoherent)
    (T : Finset (Fin n)) (L : List (Fin n)) (i : ℕ)
    (hnd : L.Nodup) (hsub : ∀ c ∈ L, c ∈ T) :
    (pathSpanIso F T L (swapAdj L i) hnd (swapAdj_nodup i hnd) hsub (swapAdj_sub i hsub)
        (swapAdj_sdiff_eq T L i).symm).hom =
      (swapAdjIso F T L i hnd hsub).hom := by
  have hs := congrArg (·.sort (· ≤ ·)) (swapAdj_toFinset L i).symm
  have heq := SwapReachable.eq_of_isThreeCubeCoherent hF
    (pIsoTo_swIso F L (swapAdj L i) ⟨hnd, hsub, rfl⟩
      ⟨swapAdj_nodup i hnd, swapAdj_sub i hsub, swapAdj_sdiff_eq T L i⟩ hs)
    (SwapReachable.step i ⟨hnd, hsub, rfl⟩)
  dsimp only [pathSpanIso, swapAdjIso]; simp only [Iso.trans_hom, eqToIso.hom]
  exact congrArg (eqToHom (transportSpan_rfl F (pathSpan F T L hnd hsub)).symm ≫ ·) heq

end PaperLib.KhovanovHomotopy

end
