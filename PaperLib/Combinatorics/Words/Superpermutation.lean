/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.WordRepresentable.Basic
public import PaperLib.Combinatorics.Words.SubwordComplexity
public import Mathlib.Data.Fintype.Perm

/-!
# Superpermutations, Overlap Merging, and Sliding-Window Factor Bounds

Foundational word-combinatorial theory of permutation listings, superpermutations, boundary-overlap
merging (`PaperLib.List.overlapMerge`), and sliding-window factor bounds over an arbitrary finite
alphabet `α`, built on canonical `List.IsPermWord`
(`PaperLib.Combinatorics.WordRepresentable.Basic`) and `List.subwordSet`
(`PaperLib.Combinatorics.Words.SubwordComplexity`). All results are proved unconditionally under
standard Lean axioms.

## Main definitions

- `PaperLib.List.permListings`, `PaperLib.List.permWordEquivPerm`: computable finite set of
  permutation words over `α` and canonical bijection with `Equiv.Perm α`.
- `PaperLib.List.IsSuperpermutation`: predicate asserting that every permutation word over `α`
  occurs as a contiguous factor of `w`.
- `PaperLib.List.HasOverlap`, `PaperLib.List.overlapMerge`: boundary-overlap predicate and
  overlap-merge operation.

## Main results

- `PaperLib.List.isPermWord_iff_length_and_nodup`, `PaperLib.List.isPermWord_iff_count`,
  `PaperLib.List.isPermWord_reverse`, `PaperLib.List.isPermWord_rotate`,
  `PaperLib.List.isPermWord_map_equiv`, `PaperLib.List.mem_permListings_iff`,
  `PaperLib.List.card_permListings`, `PaperLib.List.card_isPermWord`,
  `PaperLib.List.eq_of_isPermWord_window_pair`.
- `PaperLib.List.isSuperpermutation_iff`, `PaperLib.List.isSuperpermutation_reverse`,
  `PaperLib.List.isSuperpermutation_of_infix`, `PaperLib.List.isSuperpermutation_map`,
  `PaperLib.List.isSuperpermutation_fin_three`,
  `PaperLib.List.not_isSuperpermutation_short_fin_two`.
- `PaperLib.List.hasOverlap_iff`, `PaperLib.List.HasOverlap.le_left`,
  `PaperLib.List.HasOverlap.le_right`, `PaperLib.List.HasOverlap.drop_eq_take`,
  `PaperLib.List.hasOverlap_zero`, `PaperLib.List.overlapMerge_def`,
  `PaperLib.List.overlapMerge_zero`, `PaperLib.List.length_overlapMerge`,
  `PaperLib.List.left_infix_overlapMerge`, `PaperLib.List.overlapMerge_eq_take_append`,
  `PaperLib.List.right_infix_overlapMerge`, `PaperLib.List.take_overlapMerge`,
  `PaperLib.List.drop_overlapMerge`, `PaperLib.List.hasOverlap_reverse`,
  `PaperLib.List.hasOverlap_reverse_iff`, `PaperLib.List.reverse_overlapMerge`.
- `PaperLib.List.card_subwordSet_le`, `PaperLib.List.card_permSubwords_le`,
  `PaperLib.List.length_ge_of_card_permSubwords`, `PaperLib.List.length_ge_of_isSuperpermutation`.

## References

- P. J. Koutas and T. C. Hu, *Shortest string containing all permutations*, Discrete Math. 11
  (1975), no. 2, 125–132, `doi:10.1016/0012-365x(75)90004-7`.
- D. J. Kleitman and D. J. Kwiatkowski, *A lower bound on the length of a sequence containing all
  permutations as subsequences*, J. Combin. Theory Ser. A 21 (1976), no. 2, 129–136,
  `doi:10.1016/0097-3165(76)90057-1`.
- N. Johnston, *Non-uniqueness of minimal superpermutations*, Discrete Math. 313 (2013), no. 14,
  1553–1557, `doi:10.1016/j.disc.2013.03.024`.
- M. Engen and V. Vatter, *Containing All Permutations*, Amer. Math. Monthly 128 (2021), no. 1,
  4–24, `doi:10.1080/00029890.2021.1835384`.
-/

public section

namespace PaperLib.List

section PermWords

variable {α : Type*}

/-- Decidable predicate instance for `List.IsPermWord` over `[Fintype α] [DecidableEq α]`. -/
scoped instance instDecidablePredIsPermWord [Fintype α] [DecidableEq α] :
    DecidablePred (_root_.List.IsPermWord (V := α)) :=
  fun w ↦ decidable_of_iff (w.Nodup ∧ ∀ a : α, a ∈ w) _root_.List.isPermWord_iff.symm

/-- A word `w : List α` is a permutation word over `α` if and only if
`w.length = Fintype.card α` and `w.Nodup`. -/
lemma isPermWord_iff_length_and_nodup [Fintype α] {w : List α} :
    w.IsPermWord ↔ w.length = Fintype.card α ∧ w.Nodup := by
  classical
  refine ⟨fun hw ↦ ⟨hw.length_eq_card, hw.1⟩, fun ⟨hlen, hnd⟩ ↦ ⟨hnd, ?_⟩⟩
  have hcard : w.toFinset.card = (Finset.univ : Finset α).card := by
    rw [_root_.List.toFinset_card_of_nodup hnd, hlen, Finset.card_univ]
  have hsub : w.toFinset = Finset.univ :=
    Finset.eq_univ_of_card w.toFinset hcard
  intro a
  rw [← _root_.List.mem_toFinset, hsub]
  exact Finset.mem_univ a

/-- A word `w : List α` is a permutation word over `α` if and only if each element of `α`
occurs in `w` with count `1`. -/
lemma isPermWord_iff_count [DecidableEq α] {w : List α} :
    w.IsPermWord ↔ ∀ a : α, w.count a = 1 :=
  _root_.List.isKUniform_one_iff_isPermWord.symm.trans _root_.List.isKUniform_iff_count

/-- Reversing a word preserves `List.IsPermWord`. -/
@[scoped simp]
lemma isPermWord_reverse {w : List α} :
    w.reverse.IsPermWord ↔ w.IsPermWord := by
  simp only [_root_.List.isPermWord_iff, _root_.List.nodup_reverse, _root_.List.mem_reverse]

/-- Rotating a word preserves `List.IsPermWord`. -/
@[scoped simp]
lemma isPermWord_rotate {w : List α} (k : ℕ) :
    (w.rotate k).IsPermWord ↔ w.IsPermWord := by
  simp only [_root_.List.isPermWord_iff, _root_.List.nodup_rotate, _root_.List.mem_rotate]

/-- Transporting `List.IsPermWord` along an alphabet equivalence `e : α ≃ β`. -/
lemma isPermWord_map_equiv {β : Type*} (e : α ≃ β) {w : List α} :
    (w.map e).IsPermWord ↔ w.IsPermWord := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_equiv e⟩
  simpa [_root_.List.map_map, Function.comp_def] using h.map_equiv e.symm

/-- Computable finite set of all permutation words over `α`. -/
@[expose] def permListings (α : Type*) [Fintype α] [DecidableEq α] : Finset (List α) :=
  ((Finset.univ : Finset (Fin (Fintype.card α) → α)).image _root_.List.ofFn).filter
    (_root_.List.IsPermWord (V := α))

/-- Membership in `PaperLib.List.permListings α` characterizes `List.IsPermWord`. -/
@[simp, grind =]
lemma mem_permListings_iff [Fintype α] [DecidableEq α] {w : List α} :
    w ∈ permListings α ↔ w.IsPermWord := by
  simp only [permListings, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hw
  have hlen : w.length = Fintype.card α := hw.length_eq_card
  refine ⟨fun i ↦ w[i.1]'(by omega), ?_⟩
  refine _root_.List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  simp

/-- Canonical equivalence between permutation words `{w : List α // w.IsPermWord}` and
`Equiv.Perm α`. -/
@[expose] noncomputable def permWordEquivPerm (α : Type*) [Fintype α] :
    {w : List α // w.IsPermWord} ≃ Equiv.Perm α where
  toFun w :=
    let eFin := Fintype.equivFin α
    let f : Fin (Fintype.card α) → α :=
      fun i ↦ w.1[i.1]'(by rw [w.2.length_eq_card]; exact i.2)
    have hf : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j hij ↦ Fin.ext (w.2.1.getElem_inj_iff.mp hij), by simp⟩
    eFin.trans (Equiv.ofBijective f hf)
  invFun σ :=
    let eFin := Fintype.equivFin α
    let w : List α := _root_.List.ofFn fun i : Fin (Fintype.card α) ↦ σ (eFin.symm i)
    have hw : w.IsPermWord := by
      rw [isPermWord_iff_length_and_nodup]
      refine ⟨_root_.List.length_ofFn, _root_.List.nodup_ofFn.mpr fun i j hij ↦ ?_⟩
      exact eFin.symm.injective (σ.injective hij)
    ⟨w, hw⟩
  left_inv w := by
    ext1
    refine _root_.List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
    · simp [w.2.length_eq_card]
    · simp
  right_inv σ := by
    ext a
    simp

/-- Computable `Fintype` instance on `{w : List α // w.IsPermWord}`. -/
scoped instance instFintypeSubtypeIsPermWord (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype {w : List α // w.IsPermWord} :=
  Fintype.subtype (permListings α) fun _ ↦ mem_permListings_iff

/-- The number of permutation words over `α` equals `(Fintype.card α).factorial`. -/
@[scoped simp]
lemma card_isPermWord (α : Type*) [Fintype α] [DecidableEq α] :
    Fintype.card {w : List α // w.IsPermWord} = (Fintype.card α).factorial := by
  rw [Fintype.card_congr (permWordEquivPerm α), Fintype.card_perm]

/-- The cardinality of `PaperLib.List.permListings α` equals `(Fintype.card α).factorial`. -/
@[simp]
lemma card_permListings (α : Type*) [Fintype α] [DecidableEq α] :
    (permListings α).card = (Fintype.card α).factorial :=
  (Fintype.subtype_card (permListings α) fun _ ↦ mem_permListings_iff).symm.trans
    (card_isPermWord α)

/-- If two permutation words `u` and `v` over an `n`-element alphabet `α` (`n ≥ 1`) satisfy
`u.drop 1 = v.take (n - 1)`, then the last letter of `v` equals the first letter of `u`. -/
lemma eq_of_isPermWord_window_pair [Fintype α] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card α = n) {u v : List α} (hu : u.IsPermWord) (hv : v.IsPermWord) :
    u.drop 1 = v.take (n - 1) →
      v[n - 1]'(by rw [hv.length_eq_card, hcard]; omega) =
        u[0]'(by rw [hu.length_eq_card, hcard]; omega) := by
  intro heq
  have hu_len : u.length = n := hu.length_eq_card.trans hcard
  have hv_len : v.length = n := hv.length_eq_card.trans hcard
  have hmem_u : v[n - 1]'(by omega) ∈ u := hu.2 _
  obtain ⟨j, hj, hj_eq⟩ := _root_.List.getElem_of_mem hmem_u
  rcases eq_or_ne j 0 with rfl | hj0
  · exact hj_eq.symm
  · exfalso
    have hj_sub : j - 1 < n - 1 := by omega
    have h1 : (u.drop 1)[j - 1]'(by rw [_root_.List.length_drop, hu_len]; omega) =
        (v.take (n - 1))[j - 1]'(by rw [_root_.List.length_take, hv_len]; omega) := by
      congr 1
    rw [_root_.List.getElem_drop, _root_.List.getElem_take] at h1
    have h1' : u[j] = v[j - 1] := by
      calc
        u[j] = u[1 + (j - 1)] := by congr 1; omega
        _ = v[j - 1] := h1
    rw [hj_eq] at h1'
    have hinj := hv.1.getElem_inj_iff.mp h1'
    omega

end PermWords

section Superpermutations

variable {α : Type*}

/-- A word `w : List α` is a superpermutation over an alphabet `α` if every permutation word `p`
over `α` occurs as a contiguous factor (`p <:+: w`) of `w`. -/
@[expose] def IsSuperpermutation (α : Type*) (w : List α) : Prop :=
  ∀ p : List α, p.IsPermWord → p <:+: w

/-- Definitional characterization of `PaperLib.List.IsSuperpermutation`. -/
lemma isSuperpermutation_iff {w : List α} :
    IsSuperpermutation α w ↔ ∀ p : List α, p.IsPermWord → p <:+: w :=
  Iff.rfl

/-- Decidable predicate instance for `PaperLib.List.IsSuperpermutation`. -/
instance instDecidablePredIsSuperpermutation [Fintype α] [DecidableEq α] :
    DecidablePred (IsSuperpermutation α) :=
  fun w ↦ decidable_of_iff (∀ p ∈ permListings α, p <:+: w) <| by
    simp only [mem_permListings_iff, isSuperpermutation_iff]

/-- Reversing a word preserves `PaperLib.List.IsSuperpermutation`. -/
@[simp, grind =]
lemma isSuperpermutation_reverse {w : List α} :
    IsSuperpermutation α w.reverse ↔ IsSuperpermutation α w := by
  simp only [isSuperpermutation_iff]
  constructor
  · intro h p hp
    have hrev := h p.reverse (isPermWord_reverse.mpr hp)
    rwa [← _root_.List.reverse_infix]
  · intro h p hp
    have hrev := _root_.List.reverse_infix.mpr (h p.reverse (isPermWord_reverse.mpr hp))
    rwa [_root_.List.reverse_reverse] at hrev

/-- Any word containing a superpermutation as a contiguous factor is itself a superpermutation. -/
lemma isSuperpermutation_of_infix {u w : List α} (huw : u <:+: w)
    (hu : IsSuperpermutation α u) : IsSuperpermutation α w :=
  fun p hp ↦ (hu p hp).trans huw

/-- Transporting `PaperLib.List.IsSuperpermutation` along an alphabet equivalence `e : α ≃ β`. -/
lemma isSuperpermutation_map {β : Type*} (e : α ≃ β) {w : List α} :
    IsSuperpermutation β (w.map e) ↔ IsSuperpermutation α w := by
  simp only [isSuperpermutation_iff]
  constructor
  · intro h p hp
    obtain ⟨l, hl, heq⟩ :=
      _root_.List.infix_map_iff.mp (h (p.map e) ((isPermWord_map_equiv e).mpr hp))
    have heq' := congrArg (_root_.List.map e.symm) heq
    simp only [_root_.List.map_map, Function.comp_def, e.symm_apply_apply,
      _root_.List.map_id'] at heq'
    rwa [heq']
  · intro h q hq
    have hq' : (q.map e.symm).IsPermWord := (isPermWord_map_equiv e.symm).mpr hq
    have hinf := (h (q.map e.symm) hq').map e
    have hmap : (q.map e.symm).map e = q := by
      simp [_root_.List.map_map, Function.comp_def]
    rwa [hmap] at hinf

/-- `[0, 1, 2, 0, 1, 0, 2, 1, 0]` is a superpermutation over `Fin 3` of minimal length `9`. -/
lemma isSuperpermutation_fin_three :
    IsSuperpermutation (Fin 3) [0, 1, 2, 0, 1, 0, 2, 1, 0] := by
  decide

/-- `[0, 1]` is not a superpermutation over `Fin 2`. -/
lemma not_isSuperpermutation_short_fin_two :
    ¬ IsSuperpermutation (Fin 2) [0, 1] := by
  decide

end Superpermutations

section OverlapMerge

variable {α : Type*}

/-- Predicate asserting that `u` and `v` share a boundary overlap of length `ℓ`: `ℓ ≤ u.length`,
`ℓ ≤ v.length`, and the length-`ℓ` suffix of `u` equals the length-`ℓ` prefix of `v`. -/
@[expose] def HasOverlap (u v : List α) (ℓ : ℕ) : Prop :=
  ℓ ≤ u.length ∧ ℓ ≤ v.length ∧ u.drop (u.length - ℓ) = v.take ℓ

/-- Definitional unfolding of `PaperLib.List.HasOverlap`. -/
@[grind =]
lemma hasOverlap_iff {u v : List α} {ℓ : ℕ} :
    HasOverlap u v ℓ ↔ ℓ ≤ u.length ∧ ℓ ≤ v.length ∧ u.drop (u.length - ℓ) = v.take ℓ :=
  Iff.rfl

/-- Left length bound from `PaperLib.List.HasOverlap u v ℓ`. -/
lemma HasOverlap.le_left {u v : List α} {ℓ : ℕ} (h : HasOverlap u v ℓ) : ℓ ≤ u.length :=
  h.1

/-- Right length bound from `PaperLib.List.HasOverlap u v ℓ`. -/
lemma HasOverlap.le_right {u v : List α} {ℓ : ℕ} (h : HasOverlap u v ℓ) : ℓ ≤ v.length :=
  h.2.1

/-- Boundary suffix-prefix identity from `PaperLib.List.HasOverlap u v ℓ`. -/
lemma HasOverlap.drop_eq_take {u v : List α} {ℓ : ℕ} (h : HasOverlap u v ℓ) :
    u.drop (u.length - ℓ) = v.take ℓ :=
  h.2.2

/-- Every pair of words shares a trivial boundary overlap of length `0`. -/
@[simp]
lemma hasOverlap_zero (u v : List α) : HasOverlap u v 0 := by
  simp [hasOverlap_iff]

/-- Merging `u` and `v` along a boundary overlap of length `ℓ` by appending `v.drop ℓ` to `u`. -/
@[expose] def overlapMerge (u v : List α) (ℓ : ℕ) : List α :=
  u ++ v.drop ℓ

/-- Definitional unfolding of `PaperLib.List.overlapMerge`. -/
lemma overlapMerge_def (u v : List α) (ℓ : ℕ) :
    overlapMerge u v ℓ = u ++ v.drop ℓ :=
  rfl

/-- Merging along overlap `0` reduces to list concatenation `u ++ v`. -/
@[simp, grind =]
lemma overlapMerge_zero (u v : List α) :
    overlapMerge u v 0 = u ++ v := by
  simp [overlapMerge]

/-- Length of `overlapMerge u v ℓ` when `ℓ ≤ v.length`. -/
@[simp, grind =]
lemma length_overlapMerge {u v : List α} {ℓ : ℕ} (h : ℓ ≤ v.length) :
    (overlapMerge u v ℓ).length = u.length + v.length - ℓ := by
  rw [overlapMerge_def, _root_.List.length_append, _root_.List.length_drop]
  omega

/-- The left word `u` is always a prefix (and hence contiguous factor) of `overlapMerge u v ℓ`. -/
lemma left_infix_overlapMerge (u v : List α) (ℓ : ℕ) :
    u <:+: overlapMerge u v ℓ :=
  ⟨[], v.drop ℓ, by simp [overlapMerge]⟩

/-- When `HasOverlap u v ℓ` holds, `overlapMerge u v ℓ` equals `u.take (u.length - ℓ) ++ v`. -/
lemma overlapMerge_eq_take_append {u v : List α} {ℓ : ℕ} (h : HasOverlap u v ℓ) :
    overlapMerge u v ℓ = u.take (u.length - ℓ) ++ v := by
  rw [overlapMerge_def]
  conv_lhs => rw [← _root_.List.take_append_drop (u.length - ℓ) u]
  rw [_root_.List.append_assoc, h.drop_eq_take, _root_.List.take_append_drop]

/-- When `HasOverlap u v ℓ` holds, the right word `v` is a suffix (and hence contiguous factor) of
`overlapMerge u v ℓ`. -/
lemma right_infix_overlapMerge {u v : List α} {ℓ : ℕ} (h : HasOverlap u v ℓ) :
    v <:+: overlapMerge u v ℓ :=
  ⟨u.take (u.length - ℓ), [], by simp [overlapMerge_eq_take_append h]⟩

/-- Taking the first `u.length` elements of `overlapMerge u v ℓ` recovers `u`. -/
lemma take_overlapMerge (u v : List α) (ℓ : ℕ) :
    (overlapMerge u v ℓ).take u.length = u := by
  rw [overlapMerge_def, _root_.List.take_append_of_le_length le_rfl, _root_.List.take_length]

/-- Dropping the first `u.length - ℓ` elements of `overlapMerge u v ℓ` recovers `v` when
`HasOverlap u v ℓ` holds. -/
lemma drop_overlapMerge {u v : List α} {ℓ : ℕ} (h : HasOverlap u v ℓ) :
    (overlapMerge u v ℓ).drop (u.length - ℓ) = v := by
  have hlen : (u.take (u.length - ℓ)).length = u.length - ℓ := by
    rw [_root_.List.length_take]
    exact Nat.min_eq_left (Nat.sub_le u.length ℓ)
  rw [overlapMerge_eq_take_append h, _root_.List.drop_append_of_le_length hlen.ge]
  simp

/-- Reversing preserves `HasOverlap` with `u` and `v` swapped. -/
lemma hasOverlap_reverse {u v : List α} {ℓ : ℕ} (h : HasOverlap u v ℓ) :
    HasOverlap v.reverse u.reverse ℓ := by
  have h1 : ℓ ≤ u.length := h.le_left
  have h2 : ℓ ≤ v.length := h.le_right
  refine ⟨by simpa using h2, by simpa using h1, ?_⟩
  rw [_root_.List.drop_reverse, _root_.List.take_reverse, _root_.List.length_reverse]
  have hsub : v.length - (v.length - ℓ) = ℓ := by omega
  rw [hsub]
  exact congrArg _root_.List.reverse h.drop_eq_take.symm

/-- Reversing both words swaps the order of `PaperLib.List.HasOverlap`. -/
@[simp, grind =]
lemma hasOverlap_reverse_iff {u v : List α} {ℓ : ℕ} :
    HasOverlap v.reverse u.reverse ℓ ↔ HasOverlap u v ℓ :=
  ⟨fun h ↦ by simpa using hasOverlap_reverse h, hasOverlap_reverse⟩

/-- Reversing `overlapMerge u v ℓ` commutes with overlap merging when `HasOverlap u v ℓ` holds. -/
lemma reverse_overlapMerge {u v : List α} {ℓ : ℕ} (h : HasOverlap u v ℓ) :
    (overlapMerge u v ℓ).reverse = overlapMerge v.reverse u.reverse ℓ := by
  rw [overlapMerge_eq_take_append h, _root_.List.reverse_append, overlapMerge_def,
    ← _root_.List.drop_reverse]

end OverlapMerge

section SlidingWindowBounds

variable {α : Type*}

/-- A word `w : List α` has at most `w.length + 1 - n` distinct contiguous factors of length `n`
(`List.subwordSet n w`). -/
lemma card_subwordSet_le [DecidableEq α] (n : ℕ) (w : List α) :
    (w.subwordSet n).card ≤ w.length + 1 - n := by
  rw [← _root_.List.subwordComplexity_def, Tuple.listSubwordComplexity_eq_subwordComplexity_get]
  exact Tuple.subwordComplexity_le_sub n w.get

/-- Any word `w : List α` over a finite alphabet `α` (`n = Fintype.card α`) contains at most
`w.length + 1 - n` distinct permutation words over `α`. -/
lemma card_permSubwords_le [Fintype α] [DecidableEq α] (w : List α) :
    ((w.subwordSet (Fintype.card α)).filter (_root_.List.IsPermWord (V := α))).card ≤
      w.length + 1 - Fintype.card α :=
  (Finset.card_filter_le _ _).trans (card_subwordSet_le (Fintype.card α) w)

/-- Any word `w : List α` containing `m ≥ 1` distinct permutation words over `α`
(`n = Fintype.card α ≥ 1`) has length at least `m + n - 1`. -/
lemma length_ge_of_card_permSubwords [Fintype α] [DecidableEq α] (hn : 1 ≤ Fintype.card α)
    {m : ℕ} (hm : 1 ≤ m) {w : List α}
    (hcard : m ≤ ((w.subwordSet (Fintype.card α)).filter
      (_root_.List.IsPermWord (V := α))).card) :
    m + Fintype.card α - 1 ≤ w.length := by
  have hnonempty :
      ((w.subwordSet (Fintype.card α)).filter (_root_.List.IsPermWord (V := α))).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le hm hcard)
  obtain ⟨u, hu⟩ := hnonempty
  rw [Finset.mem_filter, _root_.List.mem_subwordSet] at hu
  obtain ⟨⟨p, q, hpq⟩, hlen_u⟩ := hu.1
  have hw : Fintype.card α ≤ w.length := by
    have : w.length = p.length + Fintype.card α + q.length := by
      rw [← hpq, _root_.List.length_append, _root_.List.length_append, hlen_u]
    omega
  have hle := card_permSubwords_le w
  omega

/-- Any superpermutation `w` over a nonempty finite alphabet `α` of size `n` has length at least
`n.factorial + n - 1`. -/
lemma length_ge_of_isSuperpermutation [Fintype α] (hn : 1 ≤ Fintype.card α)
    {w : List α} (hw : IsSuperpermutation α w) :
    (Fintype.card α).factorial + Fintype.card α - 1 ≤ w.length := by
  classical
  let perms : Finset (List α) :=
    (Finset.univ : Finset {p : List α // p.IsPermWord}).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hsub :
      perms ⊆ (w.subwordSet (Fintype.card α)).filter (_root_.List.IsPermWord (V := α)) := by
    intro p hp
    simp only [perms, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Subtype.exists] at hp
    obtain ⟨p, hp_perm, rfl⟩ := hp
    rw [Finset.mem_filter, _root_.List.mem_subwordSet]
    exact ⟨⟨hw p hp_perm, hp_perm.length_eq_card⟩, hp_perm⟩
  have hcard :
      (Fintype.card α).factorial ≤
        ((w.subwordSet (Fintype.card α)).filter (_root_.List.IsPermWord (V := α))).card := by
    calc
      (Fintype.card α).factorial = Fintype.card {p : List α // p.IsPermWord} :=
        (card_isPermWord α).symm
      _ = perms.card := by simp [perms]
      _ ≤ ((w.subwordSet (Fintype.card α)).filter (_root_.List.IsPermWord (V := α))).card :=
        Finset.card_le_card hsub
  exact length_ge_of_card_permSubwords hn (Nat.factorial_pos _) hcard

end SlidingWindowBounds

end PaperLib.List
