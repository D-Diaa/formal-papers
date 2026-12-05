module

public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.ExtremalGraphTheory.GirthBounds
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sharpness of Girth Bounds at Sizes `n + 1` and `n + 2`

This file proves that the extremal girth upper bounds from
`PaperLib.Combinatorics.ExtremalGraphTheory.GirthBounds` for graphs of order `n` and size `n + 1`
or `n + 2` are best possible for every `n ≥ 4`.

Given a base multigraph on `B` branch vertices with `M` edges `(s k, t k)` and prescribed positive
subdivision lengths `ℓ k`, we construct the edge-subdivision simple graph `subdivGraph B M s t ℓ`
on `B + ∑ k, (ℓ k - 1)` vertices with `∑ k, ℓ k` edges. Every nonempty even-degree edge subset of
`subdivGraph` corresponds to a nonempty even-degree subset of base edges whose lengths sum to the
cardinality of the edge subset. Specializing to:
1. a theta graph (`B = 2`, `M = 3`, balanced path lengths `⌊(n+1)/3⌋, ⌊(n+2)/3⌋, ⌊(n+3)/3⌋`)
   achieves girth `⌊2(n + 1) / 3⌋` at order `n` and size `n + 1`;
2. a balanced subdivision of `K₄` (`B = 4`, `M = 6`, path lengths `⌊(n+2)/6⌋` through
   `⌊(n+7)/6⌋` paired across opposite matchings) achieves girth `⌊(n + 2) / 2⌋` at order `n` and
   size `n + 2`.

## Main declarations

- `SimpleGraph.exists_card_edgeFinset_eq_add_one_girth_eq`: for every `n ≥ 4`, there exists a graph
  on `Fin n` with `n + 1` edges and girth `2 * (n + 1) / 3`.
- `SimpleGraph.exists_card_edgeFinset_eq_add_two_girth_eq`: for every `n ≥ 4`, there exists a graph
  on `Fin n` with `n + 2` edges and girth `(n + 2) / 2`.
- `SimpleGraph.isGreatest_girth_card_edgeFinset_eq_add_one`: exact maximum girth at order `n ≥ 4`
  and size `n + 1`.
- `SimpleGraph.isGreatest_girth_card_edgeFinset_eq_add_two`: exact maximum girth at order `n ≥ 4`
  and size `n + 2`.
-/

namespace SimpleGraph

open Finset

/-! ### Edge-subdivision graph construction -/

private abbrev SubdivVert (B M : ℕ) (ℓ : Fin M → ℕ) : Type :=
  Fin B ⊕ Σ k : Fin M, Fin (ℓ k - 1)

private def pathVert (B M : ℕ) (s t : Fin M → Fin B) (ℓ : Fin M → ℕ) (k : Fin M)
    (m : Fin (ℓ k + 1)) : SubdivVert B M ℓ :=
  if h0 : m.1 = 0 then
    Sum.inl (s k)
  else if hlast : m.1 = ℓ k then
    Sum.inl (t k)
  else
    Sum.inr ⟨k, ⟨m.1 - 1, by have := m.2; omega⟩⟩

private lemma pathVert_injective {B M : ℕ} {s t : Fin M → Fin B} {ℓ : Fin M → ℕ}
    (hst : ∀ k, s k ≠ t k) (k : Fin M) :
    Function.Injective (pathVert B M s t ℓ k) := by
  intro m1 m2 h
  simp only [pathVert] at h
  split_ifs at h with h1a h1b h2a h2b
  · exact Fin.ext (by omega)
  · exact absurd (Sum.inl.inj h) (hst k)
  · exact absurd (Sum.inl.inj h).symm (hst k)
  · exact Fin.ext (by omega)
  · have hval := congrArg (fun x ↦ x.2.1) (Sum.inr.inj h)
    dsimp at hval
    exact Fin.ext (by omega)

private def pathEdge (B M : ℕ) (s t : Fin M → Fin B) (ℓ : Fin M → ℕ)
    (p : Σ k : Fin M, Fin (ℓ k)) : Sym2 (SubdivVert B M ℓ) :=
  s(pathVert B M s t ℓ p.1 ⟨p.2.1, by have := p.2.2; omega⟩,
    pathVert B M s t ℓ p.1 ⟨p.2.1 + 1, by have := p.2.2; omega⟩)

private lemma pathEdge_ne_endpoints {B M : ℕ} {s t : Fin M → Fin B} {ℓ : Fin M → ℕ}
    (hst : ∀ k, s k ≠ t k) (p : Σ k : Fin M, Fin (ℓ k)) :
    pathVert B M s t ℓ p.1 ⟨p.2.1, by have := p.2.2; omega⟩ ≠
      pathVert B M s t ℓ p.1 ⟨p.2.1 + 1, by have := p.2.2; omega⟩ := by
  intro heq
  have hfin := pathVert_injective hst p.1 heq
  simp only [Fin.mk.injEq] at hfin
  omega

private lemma pathVert_eq_inr_iff {B M : ℕ} {s t : Fin M → Fin B} {ℓ : Fin M → ℕ}
    (k' k : Fin M) (m : Fin (ℓ k' + 1)) (j : Fin (ℓ k - 1)) :
    pathVert B M s t ℓ k' m = Sum.inr ⟨k, j⟩ ↔ k' = k ∧ m.1 = j.1 + 1 := by
  constructor
  · intro h
    simp only [pathVert] at h
    split_ifs at h with h0 hlast
    have hinj := Sum.inr.inj h
    have hk : k' = k := congrArg Sigma.fst hinj
    have hj : m.1 - 1 = j.1 := congrArg (fun x ↦ x.2.1) hinj
    exact ⟨hk, by omega⟩
  · rintro ⟨rfl, hm⟩
    have hj := j.2
    have h0 : m.1 ≠ 0 := by omega
    have hlast : m.1 ≠ ℓ k' := by omega
    simp only [pathVert, h0, hlast, ↓reduceDIte]
    congr 2
    apply Fin.ext
    dsimp
    omega

private lemma pathVert_eq_inl_iff {B M : ℕ} {s t : Fin M → Fin B} {ℓ : Fin M → ℕ}
    (hℓ : ∀ k, 1 ≤ ℓ k) (k' : Fin M) (m : Fin (ℓ k' + 1)) (b : Fin B) :
    pathVert B M s t ℓ k' m = Sum.inl b ↔
      (m.1 = 0 ∧ s k' = b) ∨ (m.1 = ℓ k' ∧ t k' = b) := by
  have hk' := hℓ k'
  simp only [pathVert]
  split_ifs with h0 hlast
  · simp only [Sum.inl.injEq, h0, true_and]
    constructor
    · exact Or.inl
    · rintro (hs | ⟨h1, _⟩)
      · exact hs
      · omega
  · simp only [Sum.inl.injEq, hlast, true_and]
    constructor
    · exact Or.inr
    · rintro (⟨h1, _⟩ | ht)
      · omega
      · exact ht
  · simp only [h0, hlast, false_and, or_self]

private lemma inr_mem_pathEdge_iff {B M : ℕ} {s t : Fin M → Fin B} {ℓ : Fin M → ℕ}
    (p : Σ k : Fin M, Fin (ℓ k)) (k : Fin M) (j : Fin (ℓ k - 1)) :
    Sum.inr ⟨k, j⟩ ∈ pathEdge B M s t ℓ p ↔
      p.1 = k ∧ (p.2.1 = j.1 ∨ p.2.1 = j.1 + 1) := by
  obtain ⟨k', i⟩ := p
  rw [pathEdge, Sym2.mem_iff]
  dsimp
  rw [eq_comm (a := Sum.inr _), pathVert_eq_inr_iff, eq_comm (a := Sum.inr _),
    pathVert_eq_inr_iff]
  dsimp
  omega

private lemma inl_mem_pathEdge_iff {B M : ℕ} {s t : Fin M → Fin B} {ℓ : Fin M → ℕ}
    (hℓ : ∀ k, 1 ≤ ℓ k) (p : Σ k : Fin M, Fin (ℓ k)) (b : Fin B) :
    Sum.inl b ∈ pathEdge B M s t ℓ p ↔
      (p.2.1 = 0 ∧ s p.1 = b) ∨ (p.2.1 + 1 = ℓ p.1 ∧ t p.1 = b) := by
  obtain ⟨k', i⟩ := p
  have hi := i.2
  rw [pathEdge, Sym2.mem_iff]
  dsimp
  rw [eq_comm (a := Sum.inl _), pathVert_eq_inl_iff hℓ, eq_comm (a := Sum.inl _),
    pathVert_eq_inl_iff hℓ]
  dsimp
  constructor
  · rintro ((⟨h1, hs⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, ht⟩))
    · exact Or.inl ⟨h1, hs⟩
    · omega
    · omega
    · exact Or.inr ⟨h1, ht⟩
  · rintro (⟨h1, hs⟩ | ⟨h1, ht⟩)
    · exact Or.inl (Or.inl ⟨h1, hs⟩)
    · exact Or.inr (Or.inr ⟨h1, ht⟩)

private lemma exists_inr_mem_pathEdge {B M : ℕ} {s t : Fin M → Fin B} {ℓ : Fin M → ℕ}
    {k : Fin M} (hk1 : 1 ≤ ℓ k) (hne1 : ℓ k ≠ 1) (i : Fin (ℓ k)) :
    ∃ j : Fin (ℓ k - 1), Sum.inr ⟨k, j⟩ ∈ pathEdge B M s t ℓ ⟨k, i⟩ := by
  by_cases hi : i.1 = 0
  · exact ⟨⟨0, by omega⟩, (inr_mem_pathEdge_iff _ _ _).mpr ⟨rfl, Or.inl hi⟩⟩
  · exact ⟨⟨i.1 - 1, by have := i.2; omega⟩,
      (inr_mem_pathEdge_iff _ _ _).mpr ⟨rfl, Or.inr (by dsimp; omega)⟩⟩

private lemma pathEdge_injective {B M : ℕ} {s t : Fin M → Fin B} {ℓ : Fin M → ℕ}
    (hst : ∀ k, s k ≠ t k) (hℓ : ∀ k, 1 ≤ ℓ k)
    (hsimple : ∀ k1 k2 : Fin M, k1 ≠ k2 → ℓ k1 = 1 → ℓ k2 = 1 →
      s(s k1, t k1) ≠ s(s k2, t k2)) :
    Function.Injective (pathEdge B M s t ℓ) := by
  intro ⟨k1, i1⟩ ⟨k2, i2⟩ h
  have hk_eq : k1 = k2 := by
    by_contra hne
    by_cases hc1 : ℓ k1 = 1
    · by_cases hc2 : ℓ k2 = 1
      · have hi1 : i1.1 = 0 := by have := i1.2; omega
        have hi2 : i2.1 = 0 := by have := i2.2; omega
        apply hsimple k1 k2 hne hc1 hc2
        simp only [pathEdge, pathVert, hi1, hi2, zero_add, hc1, hc2, dite_true, one_ne_zero,
          dite_false, Sym2.eq_iff, Sum.inl.injEq] at h ⊢
        exact h
      · obtain ⟨j2, hj2⟩ := exists_inr_mem_pathEdge (hℓ k2) hc2 i2
        rw [← h, inr_mem_pathEdge_iff] at hj2
        exact hne hj2.1
    · obtain ⟨j1, hj1⟩ := exists_inr_mem_pathEdge (hℓ k1) hc1 i1
      rw [h, inr_mem_pathEdge_iff] at hj1
      exact hne hj1.1.symm
  cases hk_eq
  suffices hi_eq : i1 = i2 by exact congrArg (Sigma.mk k1) hi_eq
  by_cases hc1 : ℓ k1 = 1
  · exact Fin.ext (by have := i1.2; have := i2.2; omega)
  · simp only [pathEdge, Sym2.eq_iff] at h
    rcases h with ⟨ha, _⟩ | ⟨ha, hb⟩
    · have hfin := pathVert_injective hst k1 ha
      simp only [Fin.mk.injEq] at hfin
      exact Fin.ext hfin
    · have ha' := pathVert_injective hst k1 ha
      have hb' := pathVert_injective hst k1 hb
      simp only [Fin.mk.injEq] at ha' hb'
      omega

private def subdivEdgeSet (B M : ℕ) (s t : Fin M → Fin B) (ℓ : Fin M → ℕ) :
    Finset (Sym2 (SubdivVert B M ℓ)) :=
  univ.image (pathEdge B M s t ℓ)

private def subdivGraph (B M : ℕ) (s t : Fin M → Fin B) (ℓ : Fin M → ℕ) :
    SimpleGraph (SubdivVert B M ℓ) :=
  SimpleGraph.fromEdgeSet (subdivEdgeSet B M s t ℓ : Set (Sym2 (SubdivVert B M ℓ)))

private instance decidableRel_subdivGraph (B M : ℕ) (s t : Fin M → Fin B) (ℓ : Fin M → ℕ) :
    DecidableRel (subdivGraph B M s t ℓ).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ subdivEdgeSet B M s t ℓ ∧ u ≠ v))

private lemma subdivGraph_edgeFinset {B M : ℕ} {s t : Fin M → Fin B} {ℓ : Fin M → ℕ}
    (hst : ∀ k, s k ≠ t k) :
    (subdivGraph B M s t ℓ).edgeFinset = subdivEdgeSet B M s t ℓ := by
  ext e
  rw [mem_edgeFinset]
  simp only [subdivGraph, edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe]
  constructor
  · exact fun h ↦ h.1
  · intro he
    refine ⟨he, ?_⟩
    have he' := he
    simp only [subdivEdgeSet, mem_image, mem_univ, true_and] at he'
    obtain ⟨p, rfl⟩ := he'
    rw [Sym2.mem_diagSet, pathEdge, Sym2.mk_isDiag_iff]
    exact pathEdge_ne_endpoints hst p

private lemma subdivGraph_card_vert (B M : ℕ) (ℓ : Fin M → ℕ) :
    Fintype.card (SubdivVert B M ℓ) = B + ∑ k : Fin M, (ℓ k - 1) := by
  simp only [SubdivVert, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]

private lemma subdivGraph_card_edge {B M : ℕ} {s t : Fin M → Fin B} {ℓ : Fin M → ℕ}
    (hst : ∀ k, s k ≠ t k) (hℓ : ∀ k, 1 ≤ ℓ k)
    (hsimple : ∀ k1 k2 : Fin M, k1 ≠ k2 → ℓ k1 = 1 → ℓ k2 = 1 →
      s(s k1, t k1) ≠ s(s k2, t k2)) :
    (subdivGraph B M s t ℓ).edgeFinset.card = ∑ k : Fin M, ℓ k := by
  rw [subdivGraph_edgeFinset hst, subdivEdgeSet,
    card_image_of_injective _ (pathEdge_injective hst hℓ hsimple),
    card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fin]

private lemma not_even_filter_pair_mem {α : Type*} {P : Finset α}
    {q : α → Prop} [DecidablePred q] {a b : α} (hq : ∀ x, q x ↔ x = a ∨ x = b)
    (ha : a ∈ P) (hb : b ∉ P) (hev : Even (P.filter q).card) : False := by
  have hf : P.filter q = {a} := by
    ext x
    simp only [mem_filter, hq, mem_singleton]
    constructor
    · rintro ⟨hx, rfl | rfl⟩
      · rfl
      · exact absurd hx hb
    · rintro rfl
      exact ⟨ha, Or.inl rfl⟩
  rw [hf, card_singleton] at hev
  rcases hev with ⟨m, hm⟩
  omega

private lemma subdivGraph_even_degree_to_subset {B M : ℕ} {s t : Fin M → Fin B} {ℓ : Fin M → ℕ}
    (hst : ∀ k, s k ≠ t k) (hℓ : ∀ k, 1 ≤ ℓ k)
    (hsimple : ∀ k1 k2 : Fin M, k1 ≠ k2 → ℓ k1 = 1 → ℓ k2 = 1 →
      s(s k1, t k1) ≠ s(s k2, t k2))
    (C : Finset (Sym2 (SubdivVert B M ℓ)))
    (hC_sub : C ⊆ (subdivGraph B M s t ℓ).edgeFinset)
    (hC_ne : C.Nonempty)
    (hC_even : ∀ v : SubdivVert B M ℓ, Even (C.filter fun e ↦ v ∈ e).card) :
    ∃ S : Finset (Fin M),
      S.Nonempty ∧
      (∀ b : Fin B, Even (S.filter fun k ↦ s k = b ∨ t k = b).card) ∧
      C.card = ∑ k ∈ S, ℓ k := by
  have hinj := pathEdge_injective hst hℓ hsimple
  rw [subdivGraph_edgeFinset hst] at hC_sub
  set P : Finset (Σ k : Fin M, Fin (ℓ k)) :=
    univ.filter fun p ↦ pathEdge B M s t ℓ p ∈ C
  have hC_eq : C = P.image (pathEdge B M s t ℓ) := by
    ext e
    simp only [P, mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro he
      have he' := hC_sub he
      simp only [subdivEdgeSet, mem_image, mem_univ, true_and] at he'
      obtain ⟨p, rfl⟩ := he'
      exact ⟨p, he, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact hp
  have hP_even : ∀ v : SubdivVert B M ℓ,
      Even (P.filter fun p ↦ v ∈ pathEdge B M s t ℓ p).card := by
    intro v
    have hfilt : C.filter (fun e ↦ v ∈ e) =
        (P.filter fun p ↦ v ∈ pathEdge B M s t ℓ p).image (pathEdge B M s t ℓ) := by
      rw [hC_eq, filter_image]
    have hc : (C.filter fun e ↦ v ∈ e).card =
        (P.filter fun p ↦ v ∈ pathEdge B M s t ℓ p).card := by
      rw [hfilt, card_image_of_injective _ hinj]
    rw [← hc]
    exact hC_even v
  have hstep : ∀ (k : Fin M) (j : Fin (ℓ k - 1)),
      (⟨k, ⟨j.1, by have := j.2; omega⟩⟩ : Σ k' : Fin M, Fin (ℓ k')) ∈ P ↔
      (⟨k, ⟨j.1 + 1, by have := j.2; omega⟩⟩ : Σ k' : Fin M, Fin (ℓ k')) ∈ P := by
    intro k j
    set p1 : Σ k' : Fin M, Fin (ℓ k') := ⟨k, ⟨j.1, by have := j.2; omega⟩⟩
    set p2 : Σ k' : Fin M, Fin (ℓ k') := ⟨k, ⟨j.1 + 1, by have := j.2; omega⟩⟩
    have hmem_pair : ∀ p : Σ k' : Fin M, Fin (ℓ k'),
        Sum.inr ⟨k, j⟩ ∈ pathEdge B M s t ℓ p ↔ p = p1 ∨ p = p2 := by
      intro ⟨k', i⟩
      rw [inr_mem_pathEdge_iff]
      dsimp [p1, p2]
      constructor
      · rintro ⟨rfl, h | h⟩
        · exact Or.inl (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
        · exact Or.inr (Sigma.ext rfl (heq_of_eq (Fin.ext h)))
      · rintro (h | h)
        · have hk : k' = k := congrArg Sigma.fst h
          subst hk
          exact ⟨rfl, Or.inl (congrArg (fun x ↦ x.2.1) h)⟩
        · have hk : k' = k := congrArg Sigma.fst h
          subst hk
          exact ⟨rfl, Or.inr (congrArg (fun x ↦ x.2.1) h)⟩
    have hev := hP_even (Sum.inr ⟨k, j⟩)
    by_cases h1 : p1 ∈ P <;> by_cases h2 : p2 ∈ P
    · simp only [h1, h2]
    · exact absurd (not_even_filter_pair_mem hmem_pair h1 h2 hev) id
    · exact absurd
        (not_even_filter_pair_mem (fun p ↦ (hmem_pair p).trans or_comm) h2 h1 hev) id
    · simp only [h1, h2]
  have hconst : ∀ (k : Fin M) (i : ℕ) (hi : i < ℓ k),
      (⟨k, ⟨i, hi⟩⟩ : Σ k' : Fin M, Fin (ℓ k')) ∈ P ↔
      (⟨k, ⟨0, hℓ k⟩⟩ : Σ k' : Fin M, Fin (ℓ k')) ∈ P := by
    intro k i
    induction i with
    | zero => intro _; exact Iff.rfl
    | succ i ih =>
      intro hi
      have hs := hstep k ⟨i, by omega⟩
      dsimp at hs
      rw [← hs]
      exact ih (by omega)
  set S : Finset (Fin M) :=
    univ.filter fun k ↦ (⟨k, ⟨0, hℓ k⟩⟩ : Σ k' : Fin M, Fin (ℓ k')) ∈ P
  have hP_sigma : P = S.sigma fun k ↦ (univ : Finset (Fin (ℓ k))) := by
    ext ⟨k, i⟩
    simp only [mem_sigma, mem_univ, and_true, S, mem_filter, true_and]
    exact hconst k i.1 i.2
  refine ⟨S, ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hC_ne
    rw [hC_eq, mem_image] at he
    obtain ⟨⟨k, i⟩, hp, _⟩ := he
    rw [hP_sigma, mem_sigma] at hp
    exact ⟨k, hp.1⟩
  · intro b
    have hev := hP_even (Sum.inl b)
    suffices hcard : (P.filter fun p ↦ Sum.inl b ∈ pathEdge B M s t ℓ p).card =
        (S.filter fun k ↦ s k = b ∨ t k = b).card by
      rw [← hcard]; exact hev
    rw [card_filter, hP_sigma, sum_sigma, card_filter]
    refine sum_congr rfl fun k _ ↦ ?_
    have hinner : ∀ i : Fin (ℓ k),
        (if Sum.inl b ∈ pathEdge B M s t ℓ ⟨k, i⟩ then 1 else 0) =
        (if (i.1 = 0 ∧ s k = b) ∨ (i.1 + 1 = ℓ k ∧ t k = b) then 1 else 0) := by
      intro i
      by_cases hcond : Sum.inl b ∈ pathEdge B M s t ℓ ⟨k, i⟩
      · have hcond' := (inl_mem_pathEdge_iff hℓ ⟨k, i⟩ b).mp hcond
        dsimp at hcond'
        simp only [hcond, ↓reduceIte, hcond']
      · have hcond' : ¬ ((i.1 = 0 ∧ s k = b) ∨ (i.1 + 1 = ℓ k ∧ t k = b)) :=
          fun hc ↦ hcond ((inl_mem_pathEdge_iff hℓ ⟨k, i⟩ b).mpr hc)
        simp only [hcond, ↓reduceIte, hcond']
    rw [sum_congr rfl fun i _ ↦ hinner i]
    by_cases hs : s k = b
    · have ht : t k ≠ b := fun h ↦ hst k (hs.trans h.symm)
      have hsum : ∑ i : Fin (ℓ k),
          (if (i.1 = 0 ∧ s k = b) ∨ (i.1 + 1 = ℓ k ∧ t k = b) then 1 else 0) =
          ∑ i : Fin (ℓ k), (if i = ⟨0, hℓ k⟩ then 1 else 0) := by
        refine sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i = ⟨0, hℓ k⟩
        · subst hi; simp only [hs, and_self, zero_add, true_or, ↓reduceIte]
        · have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
          simp only [hi0, false_and, ht, and_false, or_self, ↓reduceIte, hi]
      rw [hsum]
      simp only [sum_ite_eq', mem_univ, ↓reduceIte, hs, true_or]
    · by_cases ht : t k = b
      · have hsum : ∑ i : Fin (ℓ k),
            (if (i.1 = 0 ∧ s k = b) ∨ (i.1 + 1 = ℓ k ∧ t k = b) then 1 else 0) =
            ∑ i : Fin (ℓ k), (if i = ⟨ℓ k - 1, by have := hℓ k; omega⟩ then 1 else 0) := by
          refine sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i = ⟨ℓ k - 1, by have := hℓ k; omega⟩
          · subst hi
            have h1 : (ℓ k - 1) + 1 = ℓ k := by have := hℓ k; omega
            simp only [h1, ht, and_self, or_true, ↓reduceIte]
          · have hi1 : i.1 + 1 ≠ ℓ k := fun h ↦ hi (Fin.ext (by dsimp; omega))
            simp only [hs, and_false, hi1, false_and, or_self, ↓reduceIte, hi]
        rw [hsum]
        simp only [sum_ite_eq', mem_univ, ↓reduceIte, ht, or_true]
      · simp only [hs, and_false, ht, or_self, ↓reduceIte, sum_const_zero]
  · rw [hC_eq, card_image_of_injective _ hinj, hP_sigma, card_sigma]
    simp only [card_univ, Fintype.card_fin]

private lemma cycle_exists_even_degree_finset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {w : G.Walk u u} (hw : w.IsCycle) :
    ∃ C : Finset (Sym2 V),
      C ⊆ G.edgeFinset ∧
      C.card = w.length ∧
      C.Nonempty ∧
      (∀ v : V, Even (C.filter fun e ↦ v ∈ e).card) := by
  refine ⟨w.edges.toFinset, ?_, ?_, ?_, hw.even_card_incident_edges⟩
  · intro e he
    rw [mem_edgeFinset]
    exact w.edges_subset_edgeSet (List.mem_toFinset.mp he)
  · rw [List.toFinset_card_of_nodup hw.edges_nodup, Walk.length_edges]
  · rw [List.toFinset_nonempty_iff]
    intro hnil
    have hlen := hw.three_le_length
    rw [← Walk.length_edges, hnil] at hlen
    simp at hlen

private noncomputable def finGraphOfSubdiv {W : Type} [Fintype W] (H : SimpleGraph W) (n : ℕ)
    (hW : Fintype.card W = n) : SimpleGraph (Fin n) :=
  H.comap (Fintype.equivFinOfCardEq hW).symm

private noncomputable instance decidableRel_finGraphOfSubdiv {W : Type} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (n : ℕ) (hW : Fintype.card W = n) :
    DecidableRel (finGraphOfSubdiv H n hW).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (H.Adj ((Fintype.equivFinOfCardEq hW).symm u)
    ((Fintype.equivFinOfCardEq hW).symm v)))

private lemma exists_fin_graph_of_subdiv
    {W : Type} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (n m B : ℕ)
    (hn : 4 ≤ n) (hW : Fintype.card W = n) (hE : H.edgeFinset.card = m) (hm : n + 1 ≤ m)
    (hupper : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card = m → G.girth ≤ B)
    (hlower : ∀ (x : W) (w : H.Walk x x), w.IsCycle → B ≤ w.length) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = m ∧ G.girth = B := by
  let e : W ≃ Fin n := Fintype.equivFinOfCardEq hW
  let G : SimpleGraph (Fin n) := finGraphOfSubdiv H n hW
  let f : H ≃g G :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        change H.Adj (e.symm (e a)) (e.symm (e b)) ↔ H.Adj a b
        simp only [Equiv.symm_apply_apply] }
  have hGE : G.edgeFinset.card = m := by
    rw [← f.card_edgeFinset_eq, hE]
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnot_acyc : ¬ G.IsAcyclic := by
    intro hacyc
    have hle := hacyc.card_edgeFinset_add_one_le
    rw [Fintype.card_fin, hGE] at hle
    omega
  obtain ⟨u, w, hw, hwg⟩ := exists_girth_eq_length.mpr hnot_acyc
  let φ : G →g H := f.symm.toHom
  have hwH : (w.map φ).IsCycle := hw.map f.symm.injective
  have hlen : (w.map φ).length = w.length := Walk.length_map φ w
  have hle_B : G.girth ≤ B := hupper G hGE
  have hge_B : B ≤ G.girth := by
    have hlow := hlower (φ u) (w.map φ) hwH
    omega
  exact ⟨G, inferInstance, hGE, le_antisymm hle_B hge_B⟩

/-! ### Theta-graph sharpness at size `n + 1` -/

private def s2 (_ : Fin 3) : Fin 2 := 0

private def t2 (_ : Fin 3) : Fin 2 := 1

private def ℓ2 (n : ℕ) (k : Fin 3) : ℕ :=
  match k.1 with
  | 0 => (n + 1) / 3
  | 1 => (n + 2) / 3
  | _ => (n + 3) / 3

private lemma hst2 : ∀ k : Fin 3, s2 k ≠ t2 k := by decide

private lemma hℓ2 (n : ℕ) (hn : 4 ≤ n) : ∀ k : Fin 3, 1 ≤ ℓ2 n k := by
  intro k
  fin_cases k <;> simp only [ℓ2] <;> omega

private lemma hsimple2 (n : ℕ) (hn : 4 ≤ n) :
    ∀ k1 k2 : Fin 3, k1 ≠ k2 → ℓ2 n k1 = 1 → ℓ2 n k2 = 1 →
      s(s2 k1, t2 k1) ≠ s(s2 k2, t2 k2) := by
  intro k1 k2 hne h1 h2
  exfalso
  fin_cases k1 <;> fin_cases k2 <;> simp only [ℓ2] at h1 h2 hne <;> omega

private lemma valid_theta_cycles (S : Finset (Fin 3)) (hne : S.Nonempty)
    (hev : ∀ b : Fin 2, Even (S.filter fun k ↦ s2 k = b ∨ t2 k = b).card) :
    ({0, 1} : Finset (Fin 3)) ⊆ S ∨
    ({0, 2} : Finset (Fin 3)) ⊆ S ∨
    ({1, 2} : Finset (Fin 3)) ⊆ S := by
  revert S hne hev
  decide

private lemma theta_card_vert (n : ℕ) (hn : 4 ≤ n) :
    Fintype.card (SubdivVert 2 3 (ℓ2 n)) = n := by
  rw [subdivGraph_card_vert, Fin.sum_univ_three]
  change 2 + ((n + 1) / 3 - 1 + ((n + 2) / 3 - 1) + ((n + 3) / 3 - 1)) = n
  omega

private lemma theta_card_edge (n : ℕ) (hn : 4 ≤ n) :
    (subdivGraph 2 3 s2 t2 (ℓ2 n)).edgeFinset.card = n + 1 := by
  rw [subdivGraph_card_edge hst2 (hℓ2 n hn) (hsimple2 n hn), Fin.sum_univ_three]
  change (n + 1) / 3 + (n + 2) / 3 + (n + 3) / 3 = n + 1
  omega

private lemma theta_cycle_ge (n : ℕ) (hn : 4 ≤ n) {u : SubdivVert 2 3 (ℓ2 n)}
    (w : (subdivGraph 2 3 s2 t2 (ℓ2 n)).Walk u u) (hw : w.IsCycle) :
    2 * (n + 1) / 3 ≤ w.length := by
  obtain ⟨C, hsub, hlen, hne, hev⟩ := cycle_exists_even_degree_finset hw
  obtain ⟨S, hSne, hSev, hcard⟩ :=
    subdivGraph_even_degree_to_subset hst2 (hℓ2 n hn) (hsimple2 n hn) C hsub hne hev
  rw [← hlen, hcard]
  rcases valid_theta_cycles S hSne hSev with h | h | h
  · have hle := sum_le_sum_of_subset (f := ℓ2 n) h
    have hval : ∑ k ∈ ({0, 1} : Finset (Fin 3)), ℓ2 n k = (n + 1) / 3 + (n + 2) / 3 := rfl
    omega
  · have hle := sum_le_sum_of_subset (f := ℓ2 n) h
    have hval : ∑ k ∈ ({0, 2} : Finset (Fin 3)), ℓ2 n k = (n + 1) / 3 + (n + 3) / 3 := rfl
    omega
  · have hle := sum_le_sum_of_subset (f := ℓ2 n) h
    have hval : ∑ k ∈ ({1, 2} : Finset (Fin 3)), ℓ2 n k = (n + 2) / 3 + (n + 3) / 3 := rfl
    omega

/-- For every `n ≥ 4`, there exists a graph on `Fin n` with `n + 1` edges and girth
`⌊2(n + 1) / 3⌋`, realized by a balanced theta graph. -/
public theorem exists_card_edgeFinset_eq_add_one_girth_eq {n : ℕ} (hn : 4 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = n + 1 ∧ G.girth = 2 * (n + 1) / 3 :=
  exists_fin_graph_of_subdiv (subdivGraph 2 3 s2 t2 (ℓ2 n)) n (n + 1) (2 * (n + 1) / 3)
    hn (theta_card_vert n hn) (theta_card_edge n hn) (le_refl _)
    (fun _ _ hG ↦ (girth_le_of_card_edgeFinset_eq_add_one (Fintype.card_fin n) hG).2)
    (fun _ w hw ↦ theta_cycle_ge n hn w hw)

/-- The exact maximum girth of a graph on `n ≥ 4` vertices with `n + 1` edges is
`⌊2(n + 1) / 3⌋`. -/
public theorem isGreatest_girth_card_edgeFinset_eq_add_one {n : ℕ} (hn : 4 ≤ n) :
    IsGreatest {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = n + 1 ∧ G.girth = k} (2 * (n + 1) / 3) := by
  refine ⟨exists_card_edgeFinset_eq_add_one_girth_eq hn, ?_⟩
  rintro k ⟨G, _, hE, rfl⟩
  exact (girth_le_of_card_edgeFinset_eq_add_one (Fintype.card_fin n) hE).2

/-! ### Balanced `K₄`-subdivision sharpness at size `n + 2` -/

private def s4 (k : Fin 6) : Fin 4 :=
  match k.1 with
  | 0 => 0 | 1 => 2 | 2 => 0 | 3 => 1 | 4 => 0 | _ => 1

private def t4 (k : Fin 6) : Fin 4 :=
  match k.1 with
  | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 3 | 4 => 3 | _ => 2

private def ℓ4 (n : ℕ) (k : Fin 6) : ℕ :=
  match k.1 with
  | 0 => (n + 6) / 6
  | 1 => (n + 7) / 6
  | 2 => (n + 4) / 6
  | 3 => (n + 5) / 6
  | 4 => (n + 2) / 6
  | _ => (n + 3) / 6

private lemma hst4 : ∀ k : Fin 6, s4 k ≠ t4 k := by decide

private lemma hℓ4 (n : ℕ) (hn : 4 ≤ n) : ∀ k : Fin 6, 1 ≤ ℓ4 n k := by
  intro k
  fin_cases k <;> simp only [ℓ4] <;> omega

private lemma hsimple4_base : ∀ k1 k2 : Fin 6, k1 ≠ k2 → s(s4 k1, t4 k1) ≠ s(s4 k2, t4 k2) := by
  decide

private lemma hsimple4 (n : ℕ) :
    ∀ k1 k2 : Fin 6, k1 ≠ k2 → ℓ4 n k1 = 1 → ℓ4 n k2 = 1 →
      s(s4 k1, t4 k1) ≠ s(s4 k2, t4 k2) :=
  fun k1 k2 hne _ _ ↦ hsimple4_base k1 k2 hne

private lemma valid_k4_cycles (S : Finset (Fin 6)) (hne : S.Nonempty)
    (hev : ∀ b : Fin 4, Even (S.filter fun k ↦ s4 k = b ∨ t4 k = b).card) :
    ({0, 2, 5} : Finset (Fin 6)) ⊆ S ∨
    ({0, 3, 4} : Finset (Fin 6)) ⊆ S ∨
    ({1, 2, 4} : Finset (Fin 6)) ⊆ S ∨
    ({1, 3, 5} : Finset (Fin 6)) ⊆ S ∨
    ({0, 1, 2, 3} : Finset (Fin 6)) ⊆ S ∨
    ({0, 1, 4, 5} : Finset (Fin 6)) ⊆ S ∨
    ({2, 3, 4, 5} : Finset (Fin 6)) ⊆ S := by
  revert S hne hev
  decide

private lemma sum_sub_one_add {M : ℕ} (f : Fin M → ℕ) (hf : ∀ k, 1 ≤ f k) :
    (∑ k : Fin M, (f k - 1)) + M = ∑ k : Fin M, f k := by
  have h1 : ∑ k : Fin M, (f k - 1 + 1) = ∑ k : Fin M, f k :=
    sum_congr rfl fun k _ ↦ by have := hf k; omega
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  exact h1

private lemma k4_card_edge (n : ℕ) (hn : 4 ≤ n) :
    (subdivGraph 4 6 s4 t4 (ℓ4 n)).edgeFinset.card = n + 2 := by
  rw [subdivGraph_card_edge hst4 (hℓ4 n hn) (hsimple4 n), Fin.sum_univ_six]
  change (n + 6) / 6 + (n + 7) / 6 + (n + 4) / 6 + (n + 5) / 6 + (n + 2) / 6 + (n + 3) / 6 = n + 2
  have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h <;> omega

private lemma k4_card_vert (n : ℕ) (hn : 4 ≤ n) :
    Fintype.card (SubdivVert 4 6 (ℓ4 n)) = n := by
  have h1 : (∑ k : Fin 6, (ℓ4 n k - 1)) + 6 = ∑ k : Fin 6, ℓ4 n k :=
    sum_sub_one_add (ℓ4 n) (hℓ4 n hn)
  have h2 : ∑ k : Fin 6, ℓ4 n k = n + 2 := by
    rw [← subdivGraph_card_edge hst4 (hℓ4 n hn) (hsimple4 n)]
    exact k4_card_edge n hn
  rw [subdivGraph_card_vert]
  omega

private lemma k4_cycle_ge (n : ℕ) (hn : 4 ≤ n) {u : SubdivVert 4 6 (ℓ4 n)}
    (w : (subdivGraph 4 6 s4 t4 (ℓ4 n)).Walk u u) (hw : w.IsCycle) :
    (n + 2) / 2 ≤ w.length := by
  obtain ⟨C, hsub, hlen, hne, hev⟩ := cycle_exists_even_degree_finset hw
  obtain ⟨S, hSne, hSev, hcard⟩ :=
    subdivGraph_even_degree_to_subset hst4 (hℓ4 n hn) (hsimple4 n) C hsub hne hev
  rw [← hlen, hcard]
  rcases valid_k4_cycles S hSne hSev with h | h | h | h | h | h | h
  · exact le_trans (by change (n + 2) / 2 ≤ (n + 6) / 6 + ((n + 4) / 6 + ((n + 3) / 6 + 0)); omega)
      (sum_le_sum_of_subset (f := ℓ4 n) h)
  · exact le_trans (by change (n + 2) / 2 ≤ (n + 6) / 6 + ((n + 5) / 6 + ((n + 2) / 6 + 0)); omega)
      (sum_le_sum_of_subset (f := ℓ4 n) h)
  · exact le_trans (by change (n + 2) / 2 ≤ (n + 7) / 6 + ((n + 4) / 6 + ((n + 2) / 6 + 0)); omega)
      (sum_le_sum_of_subset (f := ℓ4 n) h)
  · exact le_trans (by change (n + 2) / 2 ≤ (n + 7) / 6 + ((n + 5) / 6 + ((n + 3) / 6 + 0)); omega)
      (sum_le_sum_of_subset (f := ℓ4 n) h)
  · exact le_trans
      (by change (n + 2) / 2 ≤
          (n + 6) / 6 + ((n + 7) / 6 + ((n + 4) / 6 + ((n + 5) / 6 + 0))); omega)
      (sum_le_sum_of_subset (f := ℓ4 n) h)
  · exact le_trans
      (by change (n + 2) / 2 ≤
          (n + 6) / 6 + ((n + 7) / 6 + ((n + 2) / 6 + ((n + 3) / 6 + 0))); omega)
      (sum_le_sum_of_subset (f := ℓ4 n) h)
  · exact le_trans
      (by change (n + 2) / 2 ≤
          (n + 4) / 6 + ((n + 5) / 6 + ((n + 2) / 6 + ((n + 3) / 6 + 0))); omega)
      (sum_le_sum_of_subset (f := ℓ4 n) h)

/-- For every `n ≥ 4`, there exists a graph on `Fin n` with `n + 2` edges and girth
`⌊(n + 2) / 2⌋`, realized by a balanced subdivision of `K₄`. -/
public theorem exists_card_edgeFinset_eq_add_two_girth_eq {n : ℕ} (hn : 4 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = n + 2 ∧ G.girth = (n + 2) / 2 :=
  exists_fin_graph_of_subdiv (subdivGraph 4 6 s4 t4 (ℓ4 n)) n (n + 2) ((n + 2) / 2)
    hn (k4_card_vert n hn) (k4_card_edge n hn) (by omega)
    (fun _ _ hG ↦ (girth_le_of_card_edgeFinset_eq_add_two (Fintype.card_fin n) hG).2)
    (fun _ w hw ↦ k4_cycle_ge n hn w hw)

/-- The exact maximum girth of a graph on `n ≥ 4` vertices with `n + 2` edges is
`⌊(n + 2) / 2⌋`. -/
public theorem isGreatest_girth_card_edgeFinset_eq_add_two {n : ℕ} (hn : 4 ≤ n) :
    IsGreatest {k : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = n + 2 ∧ G.girth = k} ((n + 2) / 2) := by
  refine ⟨exists_card_edgeFinset_eq_add_two_girth_eq hn, ?_⟩
  rintro k ⟨G, _, hE, rfl⟩
  exact (girth_le_of_card_edgeFinset_eq_add_two (Fintype.card_fin n) hE).2

end SimpleGraph
