/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Preorder.Chain

import Mathlib.Order.Zorn

/-!
# Abstract Polytopes: Flags, Rank Functions, and Strong Flag-Connectedness

This module formalizes the foundational axioms of abstract polytopes following McMullen and
Schulte (*Abstract Regular Polytopes*, Ch. 2). An abstract $n$-polytope is a bounded poset
$(P, \le)$ equipped with a strictly monotone rank function taking values in $\{-1, 0, \dots, n\}$
such that every maximal chain (flag) realizes all ranks, the diamond condition holds on every
rank-$2$ interval, and the flag graph is strongly flag-connected.

## Main definitions

- `PaperLib.AbstractPolytope.Flag`: maximal chains (flags) of a poset `P`.
- `PaperLib.AbstractPolytope.Adjacent`: adjacency of flags differing in a single face.
- `PaperLib.AbstractPolytope.IsAbstractPolytope`: typeclass capturing the McMullen–Schulte axioms
  for an abstract $n$-polytope on a bounded poset `P`.
- `PaperLib.AbstractPolytope.rank`: the unique rank function `P → ℤ` of an abstract $n$-polytope.
- `PaperLib.AbstractPolytope.Flag.faceOfRank`, `PaperLib.AbstractPolytope.Flag.face`: unique face
  of a given rank in a flag.
- `PaperLib.AbstractPolytope.Flag.adj`, `PaperLib.AbstractPolytope.Flag.adjWord`: unique
  $i$-adjacent flag $\Phi^i$ and iterated adjacency along words in `Fin n`.
- `PaperLib.AbstractPolytope.Flag.subchain`: the subchain of faces of a flag indexed by a subset
  of `Fin n`.

## Main results

- `PaperLib.AbstractPolytope.rank_unique`: uniqueness of the rank function.
- `PaperLib.AbstractPolytope.covBy_iff_le_and_rank_eq`: covering relations characterized by rank
  difference `1`.
- `PaperLib.AbstractPolytope.diamond_of_rank`: rank-based diamond condition.
- `PaperLib.AbstractPolytope.exists_unique_adj`, `PaperLib.AbstractPolytope.Flag.adj_adj`,
  `PaperLib.AbstractPolytope.Flag.adj_comm`: existence, uniqueness, involution, and commutation
  of $i$-adjacent flags.
- `PaperLib.AbstractPolytope.Flag.adjacent_iff_exists_adj`: characterization of flag adjacency
  via `Flag.adj`.
- `PaperLib.AbstractPolytope.exists_adjWord_of_stronglyFlagConnected`: strong flag-connectedness
  expressed in terms of adjacency words fixing the common faces of two flags.

## References

* P. McMullen and E. Schulte, *Abstract Regular Polytopes*, Encyclopedia of Mathematics and
  its Applications **92**, Cambridge University Press (2002), Ch. 2A.
-/

public section

namespace PaperLib.AbstractPolytope

/-- A flag of a poset `P` is a maximal chain in `(P, ≤)`. -/
@[expose]
def Flag (P : Type*) [PartialOrder P] : Type _ :=
  {C : Set P // IsMaxChain (· ≤ ·) C}

section Flag

variable {P : Type*} [PartialOrder P]

/-- Two flags are equal if and only if they have the same underlying set of faces. -/
@[ext]
theorem Flag.ext {Φ Ψ : Flag P} (h : Φ.1 = Ψ.1) : Φ = Ψ :=
  Subtype.ext h

/-- The underlying set of a flag is a chain. -/
theorem Flag.isChain (Φ : Flag P) : IsChain (· ≤ ·) Φ.1 :=
  Φ.2.isChain

/-- Two faces of the same flag are comparable. -/
theorem Flag.le_or_le (Φ : Flag P) {x y : P} (hx : x ∈ Φ.1) (hy : y ∈ Φ.1) :
    x ≤ y ∨ y ≤ x :=
  Φ.isChain.total hx hy

/-- Two flags `Φ` and `Ψ` are adjacent if they differ in exactly one face. -/
@[expose]
def Adjacent (Φ Ψ : Flag P) : Prop :=
  ∃ x ∈ Φ.1, ∃ y ∈ Ψ.1, x ≠ y ∧ Φ.1 \ {x} = Ψ.1 \ {y}

/-- Flag adjacency is symmetric. -/
theorem Adjacent.symm {Φ Ψ : Flag P} (h : Adjacent Φ Ψ) : Adjacent Ψ Φ := by
  rcases h with ⟨x, hx, y, hy, hxy, heq⟩
  exact ⟨y, hy, x, hx, hxy.symm, heq.symm⟩

/-- Adjacent flags are distinct. -/
theorem Adjacent.ne {Φ Ψ : Flag P} (h : Adjacent Φ Ψ) : Φ ≠ Ψ := by
  rcases h with ⟨x, hx, y, hy, hxy, heq⟩
  intro hΦΨ
  subst hΦΨ
  have hy' : y ∈ Φ.1 \ {x} := ⟨hy, hxy.symm⟩
  rw [heq] at hy'
  exact hy'.2 rfl

/-- Every chain in a poset is contained in a maximal chain (flag). -/
theorem exists_flag_superset_chain {C : Set P} (hC : IsChain (· ≤ ·) C) :
    ∃ Φ : Flag P, C ⊆ Φ.1 := by
  obtain ⟨M, hCM, hM⟩ := zorn_subset_nonempty {S : Set P | IsChain (· ≤ ·) S}
    (fun c hsub hc _ ↦ ⟨⋃₀ c, by
      intro x ⟨s, hs, hxs⟩ y ⟨t, ht, hyt⟩ hne
      rcases hc.total hs ht with hst | hts
      · exact hsub ht (hst hxs) hyt hne
      · exact hsub hs hxs (hts hyt) hne,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩) C hC
  exact ⟨⟨M, ⟨hM.1, fun t ht hMt ↦ Set.Subset.antisymm hMt (hM.2 ht hMt)⟩⟩, hCM⟩

/-- Every poset possesses at least one flag. -/
theorem nonempty_flag : Nonempty (Flag P) := by
  obtain ⟨Φ, _⟩ := exists_flag_superset_chain (P := P) IsChain.empty
  exact ⟨Φ⟩

/-- Every element of a poset belongs to some flag. -/
theorem exists_flag_mem (F : P) : ∃ Φ : Flag P, F ∈ Φ.1 := by
  obtain ⟨Φ, hΦ⟩ := exists_flag_superset_chain (P := P) (IsChain.singleton (a := F))
  exact ⟨Φ, hΦ rfl⟩

/-- Any two comparable elements of a poset belong to a common flag. -/
theorem exists_flag_mem_pair {F G : P} (hFG : F ≤ G) : ∃ Φ : Flag P, F ∈ Φ.1 ∧ G ∈ Φ.1 := by
  obtain ⟨Φ, hΦ⟩ := exists_flag_superset_chain (P := P) (IsChain.pair hFG)
  exact ⟨Φ, hΦ (by simp), hΦ (by simp)⟩

end Flag

/-- An abstract $n$-polytope on a bounded poset `P`, axiomatized by the existence of a full-range
rank function on maximal chains, the diamond condition on rank-$2$ intervals, and strong
flag-connectedness. -/
class IsAbstractPolytope (P : Type*) [PartialOrder P] [BoundedOrder P] (n : outParam ℕ) : Prop where
  /-- There exists a strictly monotone rank function `r : P → ℤ` bounded in `[-1, n]` such that
  every maximal chain attains every integer rank in `[-1, n]`. -/
  exists_rank :
    ∃ r : P → ℤ,
      StrictMono r ∧
      (∀ x : P, -1 ≤ r x ∧ r x ≤ n) ∧
      (∀ C : Set P, IsMaxChain (· ≤ ·) C → ∀ k : ℤ, -1 ≤ k → k ≤ n → ∃ x ∈ C, r x = k)
  /-- Diamond condition: whenever `F < G` have a common covering intermediate element, there are
  exactly two elements strictly between `F` and `G`. -/
  diamond :
    ∀ {F G : P}, F < G → (∃ H : P, F ⋖ H ∧ H ⋖ G) →
      ∃ H₁ H₂ : P, H₁ ≠ H₂ ∧ ∀ H : P, (F < H ∧ H < G) ↔ (H = H₁ ∨ H = H₂)
  /-- Strong flag-connectedness: any two flags are connected by a finite sequence of adjacent
  flags each containing all faces common to the endpoints. -/
  stronglyFlagConnected :
    ∀ Φ Ψ : Flag P,
      Relation.ReflTransGen
        (fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧ (Φ.1 ∩ Ψ.1) ⊆ Λ₁.1 ∧ (Φ.1 ∩ Ψ.1) ⊆ Λ₂.1) Φ Ψ

/-- The canonical rank function `P → ℤ` of an abstract $n$-polytope. -/
noncomputable def rank (P : Type*) [PartialOrder P] [BoundedOrder P] {n : ℕ}
    [IsAbstractPolytope P n] : P → ℤ :=
  (IsAbstractPolytope.exists_rank (P := P) (n := n)).choose

section PolytopeCore

variable {P : Type*} [PartialOrder P] [BoundedOrder P] {n : ℕ} [IsAbstractPolytope P n]

private lemma rank_spec :
    StrictMono (rank P) ∧
    (∀ x : P, -1 ≤ rank P x ∧ rank P x ≤ n) ∧
    (∀ C : Set P, IsMaxChain (· ≤ ·) C → ∀ k : ℤ, -1 ≤ k → k ≤ n → ∃ x ∈ C, rank P x = k) :=
  (IsAbstractPolytope.exists_rank (P := P) (n := n)).choose_spec

/-- The rank function of an abstract polytope is strictly monotone. -/
theorem rank_strictMono : StrictMono (rank P) :=
  rank_spec.1

/-- Every face of an abstract polytope has rank at least `-1`. -/
theorem neg_one_le_rank (x : P) : -1 ≤ rank P x :=
  (rank_spec.2.1 x).1

/-- Every face of an abstract $n$-polytope has rank at most `n`. -/
theorem rank_le (x : P) : rank P x ≤ n :=
  (rank_spec.2.1 x).2

/-- Every maximal chain of an abstract $n$-polytope contains a face of each rank in `[-1, n]`. -/
theorem exists_mem_rank_eq_of_isMaxChain {C : Set P} (hC : IsMaxChain (· ≤ ·) C) {k : ℤ}
    (hk1 : -1 ≤ k) (hk2 : k ≤ n) : ∃ x ∈ C, rank P x = k :=
  rank_spec.2.2 C hC k hk1 hk2

/-- The least face `⊥` belongs to every flag. -/
theorem Flag.bot_mem (Φ : Flag P) : (⊥ : P) ∈ Φ.1 :=
  Φ.2.bot_mem

/-- The greatest face `⊤` belongs to every flag. -/
theorem Flag.top_mem (Φ : Flag P) : (⊤ : P) ∈ Φ.1 :=
  Φ.2.top_mem

/-- The least face `⊥` has rank `-1`. -/
@[simp]
theorem rank_bot : rank P (⊥ : P) = -1 := by
  obtain ⟨Φ⟩ := nonempty_flag (P := P)
  obtain ⟨x, _, hrx⟩ := exists_mem_rank_eq_of_isMaxChain Φ.2 le_rfl (by omega)
  have h1 : rank P (⊥ : P) ≤ rank P x := rank_strictMono.monotone bot_le
  have h2 : -1 ≤ rank P (⊥ : P) := neg_one_le_rank ⊥
  omega

/-- The greatest face `⊤` has rank `n`. -/
@[simp]
theorem rank_top : rank P (⊤ : P) = n := by
  obtain ⟨Φ⟩ := nonempty_flag (P := P)
  obtain ⟨x, _, hrx⟩ := exists_mem_rank_eq_of_isMaxChain Φ.2 (by omega) le_rfl
  have h1 : rank P x ≤ rank P (⊤ : P) := rank_strictMono.monotone le_top
  have h2 : rank P (⊤ : P) ≤ n := rank_le ⊤
  omega

/-- A face of rank `-1` must equal `⊥`. -/
theorem eq_bot_of_rank_eq_neg_one {x : P} (hx : rank P x = -1) : x = ⊥ := by
  by_contra hne
  have hlt : (⊥ : P) < x := bot_lt_iff_ne_bot.mpr hne
  have hlt' : rank P (⊥ : P) < rank P x := rank_strictMono hlt
  rw [rank_bot, hx] at hlt'
  omega

/-- A face of rank `n` must equal `⊤`. -/
theorem eq_top_of_rank_eq {x : P} (hx : rank P x = n) : x = ⊤ := by
  by_contra hne
  have hlt : x < (⊤ : P) := lt_top_iff_ne_top.mpr hne
  have hlt' : rank P x < rank P (⊤ : P) := rank_strictMono hlt
  rw [rank_top, hx] at hlt'
  omega

/-- The rank function is uniquely determined by strict monotonicity, the bounds `[-1, n]`, and
surjectivity onto `[-1, n]` along maximal chains. -/
theorem rank_unique {r : P → ℤ} (hmono : StrictMono r)
    (hbound : ∀ x : P, -1 ≤ r x ∧ r x ≤ n)
    (hsurj : ∀ C : Set P, IsMaxChain (· ≤ ·) C → ∀ k : ℤ, -1 ≤ k → k ≤ n → ∃ x ∈ C, r x = k) :
    r = rank P := by
  funext x
  obtain ⟨Φ, hxΦ⟩ := exists_flag_mem x
  have key : ∀ m : ℕ, ∀ y ∈ Φ.1, rank P y = (m : ℤ) - 1 → r y = (m : ℤ) - 1 := by
    intro m
    induction m with
    | zero =>
      intro y hy hry
      have hbot : y = ⊥ := eq_bot_of_rank_eq_neg_one (by omega)
      subst hbot
      obtain ⟨z, _, hrz⟩ := hsurj Φ.1 Φ.2 (-1) le_rfl (by omega)
      have h1 : r ⊥ ≤ r z := hmono.monotone bot_le
      have h2 : -1 ≤ r ⊥ := (hbound ⊥).1
      omega
    | succ m ih =>
      intro y hy hry
      have hm_le : (m : ℤ) - 1 ≤ n := by have := rank_le y; omega
      obtain ⟨y₀, hy₀, hry₀⟩ := exists_mem_rank_eq_of_isMaxChain Φ.2 (by omega) hm_le
      have hprev : r y₀ = (m : ℤ) - 1 := ih y₀ hy₀ hry₀
      have hlt : y₀ < y := by
        rcases Φ.le_or_le hy₀ hy with hle | hle
        · exact hle.lt_of_ne fun heq ↦ by rw [heq, hry] at hry₀; omega
        · have := rank_strictMono.monotone hle; omega
      have hgt : r y₀ < r y := hmono hlt
      by_contra hne
      have hm_le' : (m : ℤ) ≤ n := by have := (hbound y).2; omega
      obtain ⟨z, hz, hrz⟩ := hsurj Φ.1 Φ.2 (m : ℤ) (by omega) hm_le'
      have hz_gt : y₀ < z := by
        rcases Φ.le_or_le hy₀ hz with hle | hle
        · exact hle.lt_of_ne fun heq ↦ by rw [heq, hrz] at hprev; omega
        · have := hmono.monotone hle; omega
      have hz_lt : z < y := by
        rcases Φ.le_or_le hz hy with hle | hle
        · exact hle.lt_of_ne fun heq ↦ by rw [heq] at hrz; omega
        · have := hmono.monotone hle; omega
      have h1 : rank P y₀ < rank P z := rank_strictMono hz_gt
      have h2 : rank P z < rank P y := rank_strictMono hz_lt
      omega
  have hnn : 0 ≤ rank P x + 1 := by have := neg_one_le_rank x; omega
  have hcast : (((rank P x + 1).toNat : ℤ) - 1) = rank P x := by omega
  rw [← hcast]
  exact key (rank P x + 1).toNat x hxΦ hcast.symm

/-- Covering in an abstract polytope is characterized by `a ≤ b` and `rank b = rank a + 1`. -/
theorem covBy_iff_le_and_rank_eq {a b : P} :
    a ⋖ b ↔ a ≤ b ∧ rank P b = rank P a + 1 := by
  constructor
  · rintro ⟨hab, hcov⟩
    refine ⟨hab.le, ?_⟩
    obtain ⟨Φ, haΦ, hbΦ⟩ := exists_flag_mem_pair hab.le
    have hlt : rank P a < rank P b := rank_strictMono hab
    by_contra hne
    have hmid1 : -1 ≤ rank P a + 1 := by have := neg_one_le_rank a; omega
    have hmid2 : rank P a + 1 ≤ n := by have := rank_le b; omega
    obtain ⟨c, hcΦ, hrc⟩ := exists_mem_rank_eq_of_isMaxChain Φ.2 hmid1 hmid2
    have hac : a < c := by
      rcases Φ.le_or_le haΦ hcΦ with hle | hle
      · exact hle.lt_of_ne fun heq ↦ by rw [heq] at hrc; omega
      · have := rank_strictMono.monotone hle; omega
    have hcb : c < b := by
      rcases Φ.le_or_le hcΦ hbΦ with hle | hle
      · exact hle.lt_of_ne fun heq ↦ by rw [heq] at hrc; omega
      · have := rank_strictMono.monotone hle; omega
    exact hcov hac hcb
  · rintro ⟨hle, hreq⟩
    refine ⟨hle.lt_of_ne fun heq ↦ by rw [heq] at hreq; omega, ?_⟩
    intro c hac hcb
    have h1 : rank P a < rank P c := rank_strictMono hac
    have h2 : rank P c < rank P b := rank_strictMono hcb
    omega

/-- Rank-based diamond condition: if `F ≤ G` and `rank G = rank F + 2`, there are exactly two
faces strictly between `F` and `G`. -/
theorem diamond_of_rank {F G : P} (hFG : F ≤ G) (hr : rank P G = rank P F + 2) :
    ∃ H₁ H₂ : P, H₁ ≠ H₂ ∧ ∀ H : P, (F < H ∧ H < G) ↔ (H = H₁ ∨ H = H₂) := by
  have hlt : F < G := hFG.lt_of_ne fun heq ↦ by rw [heq] at hr; omega
  obtain ⟨Φ, hFΦ, hGΦ⟩ := exists_flag_mem_pair hFG
  have hm1 : -1 ≤ rank P F + 1 := by have := neg_one_le_rank F; omega
  have hm2 : rank P F + 1 ≤ n := by have := rank_le G; omega
  obtain ⟨H, hHΦ, hrH⟩ := exists_mem_rank_eq_of_isMaxChain Φ.2 hm1 hm2
  have hFH : F ≤ H := by
    rcases Φ.le_or_le hFΦ hHΦ with hle | hle
    · exact hle
    · have := rank_strictMono.monotone hle; omega
  have hHG : H ≤ G := by
    rcases Φ.le_or_le hHΦ hGΦ with hle | hle
    · exact hle
    · have := rank_strictMono.monotone hle; omega
  exact IsAbstractPolytope.diamond hlt
    ⟨H, covBy_iff_le_and_rank_eq.mpr ⟨hFH, hrH⟩,
      covBy_iff_le_and_rank_eq.mpr ⟨hHG, by omega⟩⟩

end PolytopeCore

section FacesAndAdjacency

variable {P : Type*} [PartialOrder P] [BoundedOrder P] {n : ℕ} [IsAbstractPolytope P n]

/-- The unique face of rank `k` in a flag `Φ` (for `-1 ≤ k ≤ n`). -/
noncomputable def Flag.faceOfRank (Φ : Flag P) (k : ℤ) (hk1 : -1 ≤ k) (hk2 : k ≤ n) : P :=
  (exists_mem_rank_eq_of_isMaxChain Φ.2 hk1 hk2).choose

/-- `Φ.faceOfRank k hk1 hk2` belongs to `Φ`. -/
theorem Flag.faceOfRank_mem (Φ : Flag P) (k : ℤ) (hk1 : -1 ≤ k) (hk2 : k ≤ n) :
    Φ.faceOfRank k hk1 hk2 ∈ Φ.1 :=
  (exists_mem_rank_eq_of_isMaxChain Φ.2 hk1 hk2).choose_spec.1

/-- `Φ.faceOfRank k hk1 hk2` has rank `k`. -/
@[simp]
theorem Flag.rank_faceOfRank (Φ : Flag P) (k : ℤ) (hk1 : -1 ≤ k) (hk2 : k ≤ n) :
    rank P (Φ.faceOfRank k hk1 hk2) = k :=
  (exists_mem_rank_eq_of_isMaxChain Φ.2 hk1 hk2).choose_spec.2

/-- Two faces of the same flag with equal rank are equal. -/
theorem Flag.eq_of_mem_of_rank_eq (Φ : Flag P) {x y : P} (hx : x ∈ Φ.1) (hy : y ∈ Φ.1)
    (hr : rank P x = rank P y) : x = y := by
  rcases Φ.le_or_le hx hy with hle | hle
  · exact hle.eq_of_not_lt fun hlt ↦ (rank_strictMono hlt).ne hr
  · exact (hle.eq_of_not_lt fun hlt ↦ (rank_strictMono hlt).ne hr.symm).symm

/-- If `x ∈ Φ` has rank `k`, then `Φ.faceOfRank k _ _ = x`. -/
theorem Flag.faceOfRank_eq_of_mem (Φ : Flag P) {x : P} (hx : x ∈ Φ.1) {k : ℤ}
    (hk1 : -1 ≤ k) (hk2 : k ≤ n) (hr : rank P x = k) :
    Φ.faceOfRank k hk1 hk2 = x :=
  Φ.eq_of_mem_of_rank_eq (Φ.faceOfRank_mem k hk1 hk2) hx (by rw [Φ.rank_faceOfRank, hr])

/-- The face of rank `-1` in any flag is `⊥`. -/
@[simp]
theorem Flag.faceOfRank_neg_one (Φ : Flag P) (hk1 : -1 ≤ (-1 : ℤ)) (hk2 : (-1 : ℤ) ≤ n) :
    Φ.faceOfRank (-1) hk1 hk2 = ⊥ :=
  eq_bot_of_rank_eq_neg_one (Φ.rank_faceOfRank (-1) hk1 hk2)

/-- The face of rank `n` in any flag is `⊤`. -/
@[simp]
theorem Flag.faceOfRank_top (Φ : Flag P) (hk1 : -1 ≤ (n : ℤ)) (hk2 : (n : ℤ) ≤ n) :
    Φ.faceOfRank n hk1 hk2 = ⊤ :=
  eq_top_of_rank_eq (Φ.rank_faceOfRank n hk1 hk2)

/-- `faceOfRank` is strictly monotone in the rank parameter. -/
theorem Flag.faceOfRank_strictMono (Φ : Flag P) {k₁ k₂ : ℤ} (h1 : -1 ≤ k₁) (h2 : k₁ ≤ n)
    (h3 : -1 ≤ k₂) (h4 : k₂ ≤ n) (hlt : k₁ < k₂) :
    Φ.faceOfRank k₁ h1 h2 < Φ.faceOfRank k₂ h3 h4 := by
  rcases Φ.le_or_le (Φ.faceOfRank_mem k₁ h1 h2) (Φ.faceOfRank_mem k₂ h3 h4) with hle | hle
  · exact hle.lt_of_ne fun heq ↦ by
      have := congrArg (rank P) heq
      simp only [Flag.rank_faceOfRank] at this
      omega
  · have := rank_strictMono.monotone hle
    simp only [Flag.rank_faceOfRank] at this
    omega

/-- `faceOfRank` is monotone in the rank parameter. -/
theorem Flag.faceOfRank_mono (Φ : Flag P) {k₁ k₂ : ℤ} (h1 : -1 ≤ k₁) (h2 : k₁ ≤ n)
    (h3 : -1 ≤ k₂) (h4 : k₂ ≤ n) (hle : k₁ ≤ k₂) :
    Φ.faceOfRank k₁ h1 h2 ≤ Φ.faceOfRank k₂ h3 h4 := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (Φ.faceOfRank_strictMono h1 h2 h3 h4 hlt).le

/-- Membership in a flag is equivalent to being `Φ.faceOfRank k` for some `k ∈ [-1, n]`. -/
theorem Flag.mem_iff_exists_faceOfRank (Φ : Flag P) {x : P} :
    x ∈ Φ.1 ↔ ∃ (k : ℤ) (hk1 : -1 ≤ k) (hk2 : k ≤ n), x = Φ.faceOfRank k hk1 hk2 := by
  constructor
  · intro hx
    exact ⟨rank P x, neg_one_le_rank x, rank_le x,
      (Φ.faceOfRank_eq_of_mem hx _ _ rfl).symm⟩
  · rintro ⟨k, hk1, hk2, rfl⟩
    exact Φ.faceOfRank_mem k hk1 hk2

/-- The unique proper face of rank `i : Fin n` in a flag `Φ`. -/
noncomputable def Flag.face (Φ : Flag P) (i : Fin n) : P :=
  Φ.faceOfRank (i : ℤ) (by omega) (by omega)

/-- `Φ.face i` belongs to `Φ`. -/
theorem Flag.face_mem (Φ : Flag P) (i : Fin n) : Φ.face i ∈ Φ.1 :=
  Φ.faceOfRank_mem (i : ℤ) (by omega) (by omega)

/-- `Φ.face i` has rank `i`. -/
@[simp]
theorem Flag.rank_face (Φ : Flag P) (i : Fin n) : rank P (Φ.face i) = (i : ℤ) :=
  Φ.rank_faceOfRank (i : ℤ) (by omega) (by omega)

/-- If `x ∈ Φ` has rank `i : Fin n`, then `Φ.face i = x`. -/
theorem Flag.face_eq_of_mem (Φ : Flag P) {x : P} (hx : x ∈ Φ.1) {i : Fin n}
    (hr : rank P x = (i : ℤ)) : Φ.face i = x :=
  Φ.faceOfRank_eq_of_mem hx (by omega) (by omega) hr

/-- `Φ.face` is strictly monotone on `Fin n`. -/
theorem Flag.face_strictMono (Φ : Flag P) : StrictMono Φ.face := fun _ _ hlt ↦
  Φ.faceOfRank_strictMono _ _ _ _ (Int.ofNat_lt.mpr hlt)

/-- `Φ.face` is monotone on `Fin n`. -/
theorem Flag.face_mono (Φ : Flag P) : Monotone Φ.face :=
  Φ.face_strictMono.monotone

/-- Two flags are equal if and only if all their proper faces of rank `i : Fin n` coincide. -/
theorem Flag.ext_iff_face {Φ Ψ : Flag P} : Φ = Ψ ↔ ∀ i : Fin n, Φ.face i = Ψ.face i := by
  constructor
  · rintro rfl _; rfl
  · intro h
    apply Flag.ext
    ext x
    constructor
    · intro hx
      have h1 := neg_one_le_rank x
      have h2 := rank_le x
      by_cases hb : rank P x = -1
      · rw [eq_bot_of_rank_eq_neg_one hb]; exact Ψ.bot_mem
      · by_cases ht : rank P x = n
        · rw [eq_top_of_rank_eq ht]; exact Ψ.top_mem
        · let i : Fin n := ⟨(rank P x).toNat, by omega⟩
          have hi : rank P x = (i : ℤ) := by simp [i]; omega
          have hx' : x = Φ.face i := (Φ.face_eq_of_mem hx hi).symm
          rw [hx', h i]
          exact Ψ.face_mem i
    · intro hx
      have h1 := neg_one_le_rank x
      have h2 := rank_le x
      by_cases hb : rank P x = -1
      · rw [eq_bot_of_rank_eq_neg_one hb]; exact Φ.bot_mem
      · by_cases ht : rank P x = n
        · rw [eq_top_of_rank_eq ht]; exact Φ.top_mem
        · let i : Fin n := ⟨(rank P x).toNat, by omega⟩
          have hi : rank P x = (i : ℤ) := by simp [i]; omega
          have hx' : x = Ψ.face i := (Ψ.face_eq_of_mem hx hi).symm
          rw [hx', ← h i]
          exact Φ.face_mem i

/-- Existence and uniqueness of the `i`-adjacent flag. -/
theorem exists_unique_adj (Φ : Flag P) (i : Fin n) :
    ∃! Ψ : Flag P, (∀ j : Fin n, j ≠ i → Ψ.face j = Φ.face j) ∧ Ψ.face i ≠ Φ.face i := by
  classical
  let lo : P := Φ.faceOfRank ((i : ℤ) - 1) (by omega) (by omega)
  let hi : P := Φ.faceOfRank ((i : ℤ) + 1) (by omega) (by omega)
  have hlo_hi : lo ≤ hi := Φ.faceOfRank_mono _ _ _ _ (by omega)
  have hr : rank P hi = rank P lo + 2 := by
    simp only [lo, hi, Flag.rank_faceOfRank]; omega
  obtain ⟨H₁, H₂, hne12, hbetween⟩ := diamond_of_rank hlo_hi hr
  have hcur : lo < Φ.face i ∧ Φ.face i < hi :=
    ⟨Φ.faceOfRank_strictMono _ _ _ _ (by omega), Φ.faceOfRank_strictMono _ _ _ _ (by omega)⟩
  have hcur_eq : Φ.face i = H₁ ∨ Φ.face i = H₂ := (hbetween (Φ.face i)).mp hcur
  let H' : P := if Φ.face i = H₁ then H₂ else H₁
  have hH'_ne : H' ≠ Φ.face i := by
    dsimp only [H']
    split_ifs with h
    · rw [h]; exact hne12.symm
    · exact fun heq ↦ h heq.symm
  have hH'_bet : lo < H' ∧ H' < hi := by
    apply (hbetween H').mpr
    dsimp only [H']
    split_ifs <;> simp
  have hrH' : rank P H' = (i : ℤ) := by
    have h1 : rank P lo < rank P H' := rank_strictMono hH'_bet.1
    have h2 : rank P H' < rank P hi := rank_strictMono hH'_bet.2
    simp only [lo, hi, Flag.rank_faceOfRank] at h1 h2
    omega
  let S : Set P := insert H' (Φ.1 \ {Φ.face i})
  have hS_chain : IsChain (· ≤ ·) S := by
    refine (Φ.isChain.diff).insert ?_
    intro b ⟨hbΦ, hbne⟩ _
    have hrb_ne : rank P b ≠ (i : ℤ) := fun hr' ↦
      hbne (Φ.face_eq_of_mem hbΦ hr').symm
    by_cases hlt : rank P b < (i : ℤ)
    · have hle_lo : b ≤ lo := by
        have hleq : rank P b ≤ rank P lo := by
          simp only [lo, Flag.rank_faceOfRank]; omega
        rcases Φ.le_or_le hbΦ (Φ.faceOfRank_mem _ _ _) with h | h
        · exact h
        · have := rank_strictMono.monotone h
          have heq : rank P b = rank P lo := le_antisymm hleq this
          exact (Φ.eq_of_mem_of_rank_eq hbΦ (Φ.faceOfRank_mem _ _ _) heq).le
      exact Or.inr (hle_lo.trans hH'_bet.1.le)
    · have hge_hi : hi ≤ b := by
        have hgeq : rank P hi ≤ rank P b := by
          simp only [hi, Flag.rank_faceOfRank]; omega
        rcases Φ.le_or_le (Φ.faceOfRank_mem _ _ _) hbΦ with h | h
        · exact h
        · have := rank_strictMono.monotone h
          have heq : rank P b = rank P hi := le_antisymm this hgeq
          exact (Φ.eq_of_mem_of_rank_eq (Φ.faceOfRank_mem _ _ _) hbΦ heq.symm).le
      exact Or.inl (hH'_bet.2.le.trans hge_hi)
  have hS_max : IsMaxChain (· ≤ ·) S := by
    refine ⟨hS_chain, fun T hT hST ↦ Set.Subset.antisymm hST fun x hxT ↦ ?_⟩
    by_cases hrx : rank P x = (i : ℤ)
    · have hH'T : H' ∈ T := hST (Set.mem_insert _ _)
      rcases hT.total hxT hH'T with hle | hle
      · have heq : x = H' := hle.eq_of_not_lt fun hlt ↦ (rank_strictMono hlt).ne (by omega)
        rw [heq]; exact Set.mem_insert _ _
      · have heq : H' = x := hle.eq_of_not_lt fun hlt ↦ (rank_strictMono hlt).ne (by omega)
        rw [← heq]; exact Set.mem_insert _ _
    · let y : P := Φ.faceOfRank (rank P x) (neg_one_le_rank x) (rank_le x)
      have hy_ne : y ≠ Φ.face i := fun heq ↦ by
        have := congrArg (rank P) heq
        simp only [y, Flag.rank_faceOfRank, Flag.rank_face] at this
        exact hrx this
      have hyS : y ∈ S := Set.mem_insert_of_mem _ ⟨Φ.faceOfRank_mem _ _ _, hy_ne⟩
      have hyT : y ∈ T := hST hyS
      rcases hT.total hxT hyT with hle | hle
      · have heq : x = y := hle.eq_of_not_lt fun hlt ↦
          (rank_strictMono hlt).ne (by simp [y])
        rwa [heq]
      · have heq : y = x := hle.eq_of_not_lt fun hlt ↦
          (rank_strictMono hlt).ne (by simp [y])
        rwa [← heq]
  let Ψ₀ : Flag P := ⟨S, hS_max⟩
  have hΨ₀_face : ∀ j : Fin n, j ≠ i → Ψ₀.face j = Φ.face j := by
    intro j hji
    have hmem : Φ.face j ∈ Ψ₀.1 :=
      Set.mem_insert_of_mem _ ⟨Φ.face_mem j, fun heq ↦ hji (Fin.ext (by
        have := congrArg (rank P) heq; simp only [Flag.rank_face] at this; omega))⟩
    exact Ψ₀.face_eq_of_mem hmem (Φ.rank_face j)
  have hΨ₀_i : Ψ₀.face i = H' :=
    Ψ₀.face_eq_of_mem (Set.mem_insert _ _) hrH'
  refine ⟨Ψ₀, ⟨hΨ₀_face, hΨ₀_i.symm ▸ hH'_ne⟩, ?_⟩
  intro Ψ ⟨hΨ_other, hΨ_ne⟩
  rw [Flag.ext_iff_face]
  intro j
  by_cases hji : j = i
  · subst hji
    have hlo_eq : Ψ.faceOfRank ((j : ℤ) - 1) (by omega) (by omega) = lo := by
      by_cases hj0 : j.val = 0
      · have hcast : ((j : ℤ) - 1) = -1 := by omega
        have h1 : Ψ.faceOfRank ((j : ℤ) - 1) (by omega) (by omega) = ⊥ :=
          eq_bot_of_rank_eq_neg_one (by rw [Ψ.rank_faceOfRank]; exact hcast)
        have h2 : lo = ⊥ :=
          eq_bot_of_rank_eq_neg_one (by simp only [lo, Flag.rank_faceOfRank]; exact hcast)
        rw [h1, h2]
      · let jm : Fin n := ⟨j.val - 1, by omega⟩
        have hjm_ne : jm ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [jm] at this; omega
        have h1 : Ψ.face jm = Ψ.faceOfRank ((j : ℤ) - 1) (by omega) (by omega) :=
          (Ψ.faceOfRank_eq_of_mem (Ψ.face_mem jm) _ _ (by simp [jm]; omega)).symm
        have h2 : Φ.face jm = lo :=
          (Φ.faceOfRank_eq_of_mem (Φ.face_mem jm) _ _ (by simp [jm]; omega)).symm
        rw [← h1, ← h2, hΨ_other jm hjm_ne]
    have hhi_eq : Ψ.faceOfRank ((j : ℤ) + 1) (by omega) (by omega) = hi := by
      by_cases hjn : j.val + 1 = n
      · have hcast : ((j : ℤ) + 1) = (n : ℤ) := by omega
        have h1 : Ψ.faceOfRank ((j : ℤ) + 1) (by omega) (by omega) = ⊤ :=
          eq_top_of_rank_eq (by rw [Ψ.rank_faceOfRank]; exact hcast)
        have h2 : hi = ⊤ := eq_top_of_rank_eq (by simp only [hi, Flag.rank_faceOfRank]; exact hcast)
        rw [h1, h2]
      · let jp : Fin n := ⟨j.val + 1, by omega⟩
        have hjp_ne : jp ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [jp] at this
        have h1 : Ψ.face jp = Ψ.faceOfRank ((j : ℤ) + 1) (by omega) (by omega) :=
          (Ψ.faceOfRank_eq_of_mem (Ψ.face_mem jp) _ _ (by simp [jp])).symm
        have h2 : Φ.face jp = hi :=
          (Φ.faceOfRank_eq_of_mem (Φ.face_mem jp) _ _ (by simp [jp])).symm
        rw [← h1, ← h2, hΨ_other jp hjp_ne]
    have hΨ_bet : lo < Ψ.face j ∧ Ψ.face j < hi := by
      rw [← hlo_eq, ← hhi_eq]
      exact ⟨Ψ.faceOfRank_strictMono _ _ _ _ (by omega),
        Ψ.faceOfRank_strictMono _ _ _ _ (by omega)⟩
    have hΨ_eq : Ψ.face j = H₁ ∨ Ψ.face j = H₂ := (hbetween (Ψ.face j)).mp hΨ_bet
    rw [hΨ₀_i]
    dsimp only [H']
    split_ifs with h1
    · rcases hΨ_eq with h | h
      · exact absurd (h.trans h1.symm) hΨ_ne
      · exact h
    · rcases hcur_eq with hc | hc
      · exact absurd hc h1
      · rcases hΨ_eq with h | h
        · exact h
        · exact absurd (h.trans hc.symm) hΨ_ne
  · rw [hΨ_other j hji, hΨ₀_face j hji]

/-- The unique `i`-adjacent flag `Φ^i` differing from `Φ` only at rank `i`. -/
noncomputable def Flag.adj (Φ : Flag P) (i : Fin n) : Flag P :=
  (exists_unique_adj Φ i).choose

private lemma Flag.adj_spec (Φ : Flag P) (i : Fin n) :
    (∀ j : Fin n, j ≠ i → (Φ.adj i).face j = Φ.face j) ∧ (Φ.adj i).face i ≠ Φ.face i :=
  (exists_unique_adj Φ i).choose_spec.1

/-- For `j ≠ i`, the `j`-face of `Φ.adj i` equals the `j`-face of `Φ`. -/
theorem Flag.face_adj_of_ne (Φ : Flag P) {i j : Fin n} (h : j ≠ i) :
    (Φ.adj i).face j = Φ.face j :=
  (Φ.adj_spec i).1 j h

/-- The `i`-face of `Φ.adj i` differs from the `i`-face of `Φ`. -/
theorem Flag.face_adj_self_ne (Φ : Flag P) (i : Fin n) :
    (Φ.adj i).face i ≠ Φ.face i :=
  (Φ.adj_spec i).2

/-- `Φ.adj i` is distinct from `Φ`. -/
theorem Flag.adj_ne_self (Φ : Flag P) (i : Fin n) : Φ.adj i ≠ Φ := fun heq ↦
  Φ.face_adj_self_ne i (congrArg (fun Λ ↦ Λ.face i) heq)

/-- For any rank `k ≠ i` in `[-1, n]`, `Φ.adj i` and `Φ` share the same face of rank `k`. -/
theorem Flag.faceOfRank_adj_of_ne (Φ : Flag P) (i : Fin n) {k : ℤ}
    (hk1 : -1 ≤ k) (hk2 : k ≤ n) (hne : k ≠ (i : ℤ)) :
    (Φ.adj i).faceOfRank k hk1 hk2 = Φ.faceOfRank k hk1 hk2 := by
  by_cases hb : k = -1
  · subst hb; simp
  · by_cases ht : k = n
    · subst ht; simp
    · let j : Fin n := ⟨k.toNat, by omega⟩
      have hji : j ≠ i := fun h ↦ hne (by have := congrArg Fin.val h; simp [j] at this; omega)
      have hj1 : (Φ.adj i).faceOfRank k hk1 hk2 = (Φ.adj i).face j :=
        (Φ.adj i).faceOfRank_eq_of_mem ((Φ.adj i).face_mem j) hk1 hk2
          (by rw [Flag.rank_face]; simp [j]; omega)
      have hj2 : Φ.faceOfRank k hk1 hk2 = Φ.face j :=
        Φ.faceOfRank_eq_of_mem (Φ.face_mem j) hk1 hk2
          (by rw [Flag.rank_face]; simp [j]; omega)
      rw [hj1, hj2, Φ.face_adj_of_ne hji]

/-- Uniqueness of the `i`-adjacent flag. -/
theorem Flag.adj_unique {Φ Ψ : Flag P} {i : Fin n}
    (hother : ∀ j : Fin n, j ≠ i → Ψ.face j = Φ.face j)
    (hne : Ψ.face i ≠ Φ.face i) : Ψ = Φ.adj i :=
  (exists_unique_adj Φ i).choose_spec.2 Ψ ⟨hother, hne⟩

/-- `Φ.adj i` is adjacent to `Φ`. -/
theorem Flag.adjacent_adj (Φ : Flag P) (i : Fin n) : Adjacent Φ (Φ.adj i) := by
  refine ⟨Φ.face i, Φ.face_mem i, (Φ.adj i).face i, (Φ.adj i).face_mem i,
    (Φ.face_adj_self_ne i).symm, ?_⟩
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hxne⟩
    have hrx : rank P x ≠ (i : ℤ) := fun hr ↦ hxne (Φ.face_eq_of_mem hx hr).symm
    have h1 := neg_one_le_rank x
    have h2 := rank_le x
    have hxeq : x = Φ.faceOfRank (rank P x) h1 h2 := (Φ.faceOfRank_eq_of_mem hx h1 h2 rfl).symm
    rw [hxeq, ← Φ.faceOfRank_adj_of_ne i h1 h2 hrx]
    refine ⟨(Φ.adj i).faceOfRank_mem _ h1 h2, fun heq ↦ hrx ?_⟩
    have := congrArg (rank P) heq
    simpa using this
  · rintro ⟨hx, hxne⟩
    have hrx : rank P x ≠ (i : ℤ) := fun hr ↦ hxne ((Φ.adj i).face_eq_of_mem hx hr).symm
    have h1 := neg_one_le_rank x
    have h2 := rank_le x
    have hxeq : x = (Φ.adj i).faceOfRank (rank P x) h1 h2 :=
      ((Φ.adj i).faceOfRank_eq_of_mem hx h1 h2 rfl).symm
    rw [hxeq, Φ.faceOfRank_adj_of_ne i h1 h2 hrx]
    refine ⟨Φ.faceOfRank_mem _ h1 h2, fun heq ↦ hrx ?_⟩
    have := congrArg (rank P) heq
    simpa using this

/-- The `i`-adjacency operation is an involution: `(Φ.adj i).adj i = Φ`. -/
@[simp]
theorem Flag.adj_adj (Φ : Flag P) (i : Fin n) : (Φ.adj i).adj i = Φ := by
  symm
  apply Flag.adj_unique
  · intro j hji
    exact (Φ.face_adj_of_ne hji).symm
  · exact (Φ.face_adj_self_ne i).symm

/-- Non-consecutive adjacency operations commute: if `|(i : ℤ) - j| ≥ 2`, then
`(Φ.adj i).adj j = (Φ.adj j).adj i`. -/
theorem Flag.adj_comm (Φ : Flag P) {i j : Fin n} (h : 2 ≤ |(i : ℤ) - (j : ℤ)|) :
    (Φ.adj i).adj j = (Φ.adj j).adj i := by
  have hij : i ≠ j := fun heq ↦ by subst heq; simp at h
  have hji : j ≠ i := hij.symm
  let lo : P := Φ.faceOfRank ((j : ℤ) - 1) (by omega) (by omega)
  let hi : P := Φ.faceOfRank ((j : ℤ) + 1) (by omega) (by omega)
  have hlo_hi : lo ≤ hi := Φ.faceOfRank_mono _ _ _ _ (by omega)
  have hr : rank P hi = rank P lo + 2 := by
    simp only [lo, hi, Flag.rank_faceOfRank]; omega
  obtain ⟨H₁, H₂, _, hbetween⟩ := diamond_of_rank hlo_hi hr
  have habs : 2 ≤ (i : ℤ) - (j : ℤ) ∨ 2 ≤ (j : ℤ) - (i : ℤ) := by
    rcases le_abs.mp h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by omega)
  have hlo_eq : (Φ.adj i).faceOfRank ((j : ℤ) - 1) (by omega) (by omega) = lo :=
    Φ.faceOfRank_adj_of_ne i (by omega) (by omega) (by rcases habs with h1 | h2 <;> omega)
  have hhi_eq : (Φ.adj i).faceOfRank ((j : ℤ) + 1) (by omega) (by omega) = hi :=
    Φ.faceOfRank_adj_of_ne i (by omega) (by omega) (by rcases habs with h1 | h2 <;> omega)
  have hlo_eq2 : ((Φ.adj i).adj j).faceOfRank ((j : ℤ) - 1) (by omega) (by omega) = lo := by
    rw [(Φ.adj i).faceOfRank_adj_of_ne j (by omega) (by omega) (by omega), hlo_eq]
  have hhi_eq2 : ((Φ.adj i).adj j).faceOfRank ((j : ℤ) + 1) (by omega) (by omega) = hi := by
    rw [(Φ.adj i).faceOfRank_adj_of_ne j (by omega) (by omega) (by omega), hhi_eq]
  have hlo_eq3 : (Φ.adj j).faceOfRank ((j : ℤ) - 1) (by omega) (by omega) = lo :=
    Φ.faceOfRank_adj_of_ne j (by omega) (by omega) (by omega)
  have hhi_eq3 : (Φ.adj j).faceOfRank ((j : ℤ) + 1) (by omega) (by omega) = hi :=
    Φ.faceOfRank_adj_of_ne j (by omega) (by omega) (by omega)
  have hΦj : Φ.face j = H₁ ∨ Φ.face j = H₂ := (hbetween (Φ.face j)).mp
    ⟨Φ.faceOfRank_strictMono _ _ _ _ (by omega), Φ.faceOfRank_strictMono _ _ _ _ (by omega)⟩
  have hAj : (Φ.adj j).face j = H₁ ∨ (Φ.adj j).face j = H₂ := (hbetween _).mp
    ⟨by rw [← hlo_eq3]; exact (Φ.adj j).faceOfRank_strictMono _ _ _ _ (by omega),
     by rw [← hhi_eq3]; exact (Φ.adj j).faceOfRank_strictMono _ _ _ _ (by omega)⟩
  have hAij : ((Φ.adj i).adj j).face j = H₁ ∨ ((Φ.adj i).adj j).face j = H₂ := (hbetween _).mp
    ⟨by rw [← hlo_eq2]; exact ((Φ.adj i).adj j).faceOfRank_strictMono _ _ _ _ (by omega),
     by rw [← hhi_eq2]; exact ((Φ.adj i).adj j).faceOfRank_strictMono _ _ _ _ (by omega)⟩
  have hAij_ne : ((Φ.adj i).adj j).face j ≠ Φ.face j := by
    rw [← Φ.face_adj_of_ne hji]
    exact (Φ.adj i).face_adj_self_ne j
  have hAj_ne : (Φ.adj j).face j ≠ Φ.face j := Φ.face_adj_self_ne j
  have hface_j : ((Φ.adj i).adj j).face j = (Φ.adj j).face j := by
    rcases hΦj with h0 | h0
    · rcases hAij with h1 | h1
      · exact absurd (h1.trans h0.symm) hAij_ne
      · rcases hAj with h2 | h2
        · exact absurd (h2.trans h0.symm) hAj_ne
        · exact h1.trans h2.symm
    · rcases hAij with h1 | h1
      · rcases hAj with h2 | h2
        · exact h1.trans h2.symm
        · exact absurd (h2.trans h0.symm) hAj_ne
      · exact absurd (h1.trans h0.symm) hAij_ne
  apply Flag.adj_unique
  · intro k hki
    by_cases hkj : k = j
    · subst hkj; exact hface_j
    · rw [(Φ.adj i).face_adj_of_ne hkj, Φ.face_adj_of_ne hki, Φ.face_adj_of_ne hkj]
  · rw [(Φ.adj i).face_adj_of_ne hij, Φ.face_adj_of_ne hij]
    exact Φ.face_adj_self_ne i

/-- Two flags are adjacent if and only if one is `Φ.adj i` for some `i : Fin n`. -/
theorem Flag.adjacent_iff_exists_adj {Φ Ψ : Flag P} :
    Adjacent Φ Ψ ↔ ∃ i : Fin n, Ψ = Φ.adj i := by
  constructor
  · rintro ⟨x, hxΦ, y, hyΨ, hxy, heq⟩
    have hrx1 := neg_one_le_rank x
    have hrx2 := rank_le x
    have hrx_ne_bot : rank P x ≠ -1 := by
      intro hbot
      have hxbot : x = ⊥ := eq_bot_of_rank_eq_neg_one hbot
      have hy_not : x ∉ Φ.1 \ {x} := fun h ↦ h.2 rfl
      rw [heq] at hy_not
      have hbotΨ : x ∈ Ψ.1 := hxbot ▸ Ψ.bot_mem
      exact hy_not ⟨hbotΨ, hxy⟩
    have hrx_ne_top : rank P x ≠ n := by
      intro htop
      have hxtop : x = ⊤ := eq_top_of_rank_eq htop
      have hy_not : x ∉ Φ.1 \ {x} := fun h ↦ h.2 rfl
      rw [heq] at hy_not
      have htopΨ : x ∈ Ψ.1 := hxtop ▸ Ψ.top_mem
      exact hy_not ⟨htopΨ, hxy⟩
    let i : Fin n := ⟨(rank P x).toNat, by omega⟩
    have hi : rank P x = (i : ℤ) := by simp [i]; omega
    have hx_eq : Φ.face i = x := Φ.face_eq_of_mem hxΦ hi
    refine ⟨i, Flag.adj_unique ?_ ?_⟩
    · intro j hji
      have hne_x : Φ.face j ≠ x := fun h ↦ hji (Fin.ext (by
        have := congrArg (rank P) h; rw [Flag.rank_face, hi] at this; omega))
      have hmem : Φ.face j ∈ Φ.1 \ {x} := ⟨Φ.face_mem j, hne_x⟩
      rw [heq] at hmem
      exact Ψ.face_eq_of_mem hmem.1 (Φ.rank_face j)
    · intro heq_i
      rw [hx_eq] at heq_i
      have hx_in : x ∈ Ψ.1 := heq_i ▸ Ψ.face_mem i
      have hx_diff : x ∈ Ψ.1 \ {y} := ⟨hx_in, hxy⟩
      rw [← heq] at hx_diff
      exact hx_diff.2 rfl
  · rintro ⟨i, rfl⟩
    exact Φ.adjacent_adj i

/-- Iterated flag adjacency along a list of rank indices `w : List (Fin n)`. -/
@[expose]
noncomputable def Flag.adjWord (Φ : Flag P) (w : List (Fin n)) : Flag P :=
  w.foldl Flag.adj Φ

@[simp]
theorem Flag.adjWord_nil (Φ : Flag P) : Φ.adjWord ([] : List (Fin n)) = Φ :=
  rfl

@[simp]
theorem Flag.adjWord_cons (Φ : Flag P) (i : Fin n) (w : List (Fin n)) :
    Φ.adjWord (i :: w) = (Φ.adj i).adjWord w :=
  rfl

@[simp]
theorem Flag.adjWord_append (Φ : Flag P) (w₁ w₂ : List (Fin n)) :
    Φ.adjWord (w₁ ++ w₂) = (Φ.adjWord w₁).adjWord w₂ :=
  List.foldl_append

@[simp]
theorem Flag.adjWord_singleton (Φ : Flag P) (i : Fin n) :
    Φ.adjWord [i] = Φ.adj i :=
  rfl

/-- Strong flag-connectedness expressed as a word of rank adjacencies whose prefixes all contain
`Φ.1 ∩ Ψ.1`, and hence whose letters all correspond to ranks where `Φ` and `Ψ` disagree. -/
theorem exists_adjWord_of_stronglyFlagConnected (Φ Ψ : Flag P) :
    ∃ w : List (Fin n),
      Φ.adjWord w = Ψ ∧
      (∀ m : ℕ, (Φ.1 ∩ Ψ.1) ⊆ (Φ.adjWord (w.take m)).1) ∧
      (∀ i ∈ w, Φ.face i ∉ Ψ.1) := by
  let R : Flag P → Flag P → Prop :=
    fun Λ₁ Λ₂ ↦ Adjacent Λ₁ Λ₂ ∧ (Φ.1 ∩ Ψ.1) ⊆ Λ₁.1 ∧ (Φ.1 ∩ Ψ.1) ⊆ Λ₂.1
  have hrel : Relation.ReflTransGen R Φ Ψ := IsAbstractPolytope.stronglyFlagConnected Φ Ψ
  have key : ∀ {Λ : Flag P}, Relation.ReflTransGen R Φ Λ →
      ∃ w : List (Fin n),
        Φ.adjWord w = Λ ∧
        (∀ m : ℕ, (Φ.1 ∩ Ψ.1) ⊆ (Φ.adjWord (w.take m)).1) ∧
        (∀ i ∈ w, Φ.face i ∉ Ψ.1) := by
    intro Λ h
    induction h with
    | refl =>
      refine ⟨[], rfl, fun _ ↦ by simp, by simp⟩
    | @tail Λ₁ Λ₂ _ hstep ih =>
      rcases ih with ⟨w, hw_eq, hw_pre, hw_mem⟩
      rcases hstep with ⟨hadj, hsub1, hsub2⟩
      obtain ⟨i, rfl⟩ := Flag.adjacent_iff_exists_adj.mp hadj
      have hi_not : Φ.face i ∉ Ψ.1 := by
        intro hmemΨ
        have hcommon : Φ.face i ∈ Φ.1 ∩ Ψ.1 := ⟨Φ.face_mem i, hmemΨ⟩
        have h1 : Φ.face i ∈ Λ₁.1 := hsub1 hcommon
        have h2 : Φ.face i ∈ (Λ₁.adj i).1 := hsub2 hcommon
        have heq1 : Λ₁.face i = Φ.face i := Λ₁.face_eq_of_mem h1 (Φ.rank_face i)
        have heq2 : (Λ₁.adj i).face i = Φ.face i := (Λ₁.adj i).face_eq_of_mem h2 (Φ.rank_face i)
        exact Λ₁.face_adj_self_ne i (heq2.trans heq1.symm)
      refine ⟨w ++ [i], ?_, ?_, ?_⟩
      · rw [Flag.adjWord_append, hw_eq, Flag.adjWord_singleton]
      · intro m
        by_cases hm : m ≤ w.length
        · rw [List.take_append_of_le_length hm]
          exact hw_pre m
        · have hle : (w ++ [i]).length ≤ m := by simp; omega
          rw [List.take_of_length_le hle, Flag.adjWord_append, hw_eq, Flag.adjWord_singleton]
          exact hsub2
      · intro j hj
        rw [List.mem_append, List.mem_singleton] at hj
        rcases hj with hj | rfl
        · exact hw_mem j hj
        · exact hi_not
  exact key hrel

/-- The subchain of a flag `Φ` consisting of its faces of ranks in `K ⊆ Fin n`. -/
@[expose]
def Flag.subchain (Φ : Flag P) (K : Set (Fin n)) : Set P :=
  {x | ∃ i ∈ K, x = Φ.face i}

/-- Membership in a flag subchain `Φ.subchain K`. -/
theorem Flag.mem_subchain_iff (Φ : Flag P) (K : Set (Fin n)) {x : P} :
    x ∈ Φ.subchain K ↔ ∃ i ∈ K, x = Φ.face i :=
  Iff.rfl

/-- Every subchain of `Φ` is a subset of `Φ.1`. -/
theorem Flag.subchain_subset (Φ : Flag P) (K : Set (Fin n)) : Φ.subchain K ⊆ Φ.1 := by
  rintro x ⟨i, _, rfl⟩
  exact Φ.face_mem i

/-- Subchains commute with set union. -/
theorem Flag.subchain_union (Φ : Flag P) (K₁ K₂ : Set (Fin n)) :
    Φ.subchain (K₁ ∪ K₂) = Φ.subchain K₁ ∪ Φ.subchain K₂ := by
  ext x
  simp only [Flag.mem_subchain_iff, Set.mem_union]
  constructor
  · rintro ⟨i, hi | hi, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact ⟨i, Or.inl hi, rfl⟩
    · exact ⟨i, Or.inr hi, rfl⟩

/-- The subchain indexed by the empty set is empty. -/
@[simp]
theorem Flag.subchain_empty (Φ : Flag P) : Φ.subchain (∅ : Set (Fin n)) = ∅ := by
  ext x; simp [Flag.mem_subchain_iff]

/-- The subchain indexed by a singleton `{i}` is `{Φ.face i}`. -/
@[simp]
theorem Flag.subchain_singleton (Φ : Flag P) (i : Fin n) :
    Φ.subchain {i} = {Φ.face i} := by
  ext x; simp [Flag.mem_subchain_iff]

end FacesAndAdjacency

end PaperLib.AbstractPolytope
