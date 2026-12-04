/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.FreeGroup.CentralTree

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Grounded Subsets, Cayley Enlargements, and Dévissage in Free Groups

This module develops the geometry of grounded finite subsets in the left Cayley tree of a free
group `FreeGroup α`: signed generators and left-Cayley adjacency, word-suffix order and subtree
cutsets, the characterization of grounded subsets via word-suffix closure, unique enlargement
directions along the exterior boundary, dévissage induction from `{1}` by single-vertex
enlargements, length-first and grounded enumerations, shift-intersection formulas and the tree
edge-counting identity under enlargements, and the Toeplitz difference containment lemma.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.FreeGroup.IsSignedGen`, `PaperLib.FreeGroup.LeftCayleyAdj`,
  `PaperLib.FreeGroup.IsWordSuffix`, `PaperLib.FreeGroup.LeftCayleyConnected`,
  `PaperLib.FreeGroup.extBoundary`, `PaperLib.FreeGroup.intBoundary`,
  `PaperLib.FreeGroup.leftMulFinset`: signed generators, left-Cayley adjacency and connectedness,
  word suffixes, exterior/interior boundaries, and finite left-translation sets.
- `PaperLib.FreeGroup.IsGrounded`, `PaperLib.FreeGroup.IsEnlargement`,
  `PaperLib.FreeGroup.enumPrefixFinset`, `PaperLib.FreeGroup.IsGroundedEnumeration`,
  `PaperLib.FreeGroup.IsLengthFirstEnumeration`: grounded finite subsets, exterior-boundary
  enlargements in a signed-generator direction, and grounded/length-first enumerations.

## Main results

- `PaperLib.FreeGroup.isGrounded_iff_suffix_closed`, `PaperLib.FreeGroup.isGrounded_singleton_one`,
  `PaperLib.FreeGroup.isGrounded_wordBallFinset`, `PaperLib.FreeGroup.IsGrounded.union`:
  suffix-closure characterization of grounded subsets, balls, and unions.
- `PaperLib.FreeGroup.IsGrounded.existsUnique_enlargement_dir`,
  `PaperLib.FreeGroup.IsGrounded.insert_of_isEnlargement`,
  `PaperLib.FreeGroup.IsGrounded.induction_on`,
  `PaperLib.FreeGroup.IsLengthFirstEnumeration.isGroundedEnumeration`: unique enlargement direction,
  dévissage induction from `{1}`, and groundedness of length-first enumerations.
- `PaperLib.FreeGroup.IsEnlargement.inter_leftMul_self`,
  `PaperLib.FreeGroup.IsEnlargement.inter_leftMul_inv`,
  `PaperLib.FreeGroup.IsEnlargement.inter_leftMul_other`,
  `PaperLib.FreeGroup.IsGrounded.sum_card_inter_leftMul_of`,
  `PaperLib.FreeGroup.IsGrounded.mem_inter_leftMul_of_inv_mul_eq`: shift-intersection formulas,
  tree edge-counting identity `∑ a, #(F ∩ a • F) = #F - 1`, and Toeplitz difference containment.

## References

* [R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*][lyndon_schupp_1977] (1977),
  Springer-Verlag, Ch. I, ISBN 3-540-07642-5, Zbl 0368.20023.

## Tags

free group, Cayley tree, grounded subset, enlargement, dévissage, Toeplitz
-/

public section

namespace PaperLib

namespace FreeGroup

section LeftCayley

open _root_.FreeGroup

variable {α : Type*} [DecidableEq α]

/-! ### Signed generators, left-Cayley adjacency, and word suffixes -/

/-- An element `s : FreeGroup α` is a signed generator if its reduced word has length `1`
(equivalently, `s = of a` or `s = (of a)⁻¹` for some `a : α`). -/
def IsSignedGen (s : FreeGroup α) : Prop :=
  s.toWord.length = 1

/-- Definitional unfolding of `PaperLib.FreeGroup.IsSignedGen`. -/
theorem isSignedGen_def (s : FreeGroup α) : IsSignedGen s = (s.toWord.length = 1) := by
  rw [IsSignedGen]

/-- `s : FreeGroup α` is a signed generator if and only if `s.norm = 1`. -/
@[simp, grind =]
theorem isSignedGen_iff_norm_eq_one {s : FreeGroup α} : IsSignedGen s ↔ s.norm = 1 := by
  rw [IsSignedGen, norm]

/-- Every generator `of a` is a signed generator. -/
theorem isSignedGen_of (a : α) : IsSignedGen (of a) := by
  simp [IsSignedGen]

/-- Every inverse generator `(of a)⁻¹` is a signed generator. -/
theorem isSignedGen_inv_of (a : α) : IsSignedGen (of a)⁻¹ := by
  simp [IsSignedGen, toWord_inv]

/-- The inverse of a signed generator is a signed generator. -/
theorem IsSignedGen.inv {s : FreeGroup α} (hs : IsSignedGen s) : IsSignedGen s⁻¹ := by
  simpa [IsSignedGen, toWord_inv] using hs

/-- `s⁻¹` is a signed generator if and only if `s` is a signed generator. -/
theorem isSignedGen_inv_iff {s : FreeGroup α} : IsSignedGen s⁻¹ ↔ IsSignedGen s :=
  ⟨fun h ↦ by simpa using h.inv, IsSignedGen.inv⟩

/-- A signed generator is not equal to `1`. -/
theorem IsSignedGen.ne_one {s : FreeGroup α} (hs : IsSignedGen s) : s ≠ 1 := by
  intro rfl
  simp [IsSignedGen] at hs

/-- The identity `1 : FreeGroup α` is not a signed generator. -/
theorem not_isSignedGen_one : ¬ IsSignedGen (1 : FreeGroup α) :=
  fun h ↦ h.ne_one rfl

/-- `s` is a signed generator if and only if `s = mk [c]` for some signed letter `c : α × Bool`. -/
theorem isSignedGen_iff_exists_mk_singleton {s : FreeGroup α} :
    IsSignedGen s ↔ ∃ c : α × Bool, s = mk [c] := by
  constructor
  · intro hs
    rcases hx : s.toWord with _ | ⟨c, _ | _⟩
    · simp [IsSignedGen, hx] at hs
    · refine ⟨c, ?_⟩
      have hm := mk_toWord (x := s)
      rwa [hx, eq_comm] at hm
    · simp [IsSignedGen, hx] at hs
  · rintro ⟨c, rfl⟩
    have hred : IsReduced [c] := List.isChain_singleton c
    simp [IsSignedGen, toWord_mk, hred.reduce_eq]

/-- `s` is a signed generator if and only if `s = of a` or `s = (of a)⁻¹` for some `a : α`. -/
theorem isSignedGen_iff_exists_of {s : FreeGroup α} :
    IsSignedGen s ↔ ∃ a : α, s = of a ∨ s = (of a)⁻¹ := by
  rw [isSignedGen_iff_exists_mk_singleton]
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨a, ?_⟩
    cases b
    · right
      simp [of, inv_mk, invRev]
    · left
      rfl
  · rintro ⟨a, rfl | rfl⟩
    · exact ⟨(a, true), rfl⟩
    · exact ⟨(a, false), by simp [of, inv_mk, invRev]⟩

/-- A signed generator is never equal to its own inverse. -/
theorem IsSignedGen.inv_ne_self {s : FreeGroup α} (hs : IsSignedGen s) : s⁻¹ ≠ s := by
  rcases isSignedGen_iff_exists_mk_singleton.mp hs with ⟨⟨a, b⟩, rfl⟩
  intro h
  have h1 : IsReduced [(a, !b)] := List.isChain_singleton _
  have h2 : IsReduced [(a, b)] := List.isChain_singleton _
  rw [inv_mk_singleton] at h
  have heq := IsReduced.eq_of_mk_eq h1 h2 h
  cases b <;> simp at heq

omit [DecidableEq α] in
private lemma of_ne_inv_of (a b : α) : of a ≠ (of b)⁻¹ := by
  intro h
  have hr1 : IsReduced [(a, true)] := List.isChain_singleton _
  have hr2 : IsReduced [(b, false)] := List.isChain_singleton _
  have heq := IsReduced.eq_of_mk_eq hr1 hr2 (by simpa [of, inv_mk, invRev] using h)
  simp at heq

/-- Two elements `g, h : FreeGroup α` are adjacent in the left Cayley graph if `g * h⁻¹` is a
signed generator (equivalently, `g = s * h` for some signed generator `s`). -/
def LeftCayleyAdj (g h : FreeGroup α) : Prop :=
  IsSignedGen (g * h⁻¹)

/-- Definitional unfolding of `PaperLib.FreeGroup.LeftCayleyAdj`. -/
theorem leftCayleyAdj_def (g h : FreeGroup α) : LeftCayleyAdj g h = IsSignedGen (g * h⁻¹) := by
  rw [LeftCayleyAdj]

/-- `LeftCayleyAdj g h` holds if and only if `g = s * h` for some signed generator `s`. -/
theorem leftCayleyAdj_iff_exists {g h : FreeGroup α} :
    LeftCayleyAdj g h ↔ ∃ s : FreeGroup α, IsSignedGen s ∧ g = s * h := by
  constructor
  · intro hadj
    exact ⟨g * h⁻¹, hadj, by group⟩
  · rintro ⟨s, hs, rfl⟩
    simpa [LeftCayleyAdj] using hs

/-- Left-Cayley adjacency is symmetric. -/
theorem LeftCayleyAdj.symm {g h : FreeGroup α} (hadj : LeftCayleyAdj g h) :
    LeftCayleyAdj h g := by
  have hinv : (g * h⁻¹)⁻¹ = h * g⁻¹ := by group
  simpa [LeftCayleyAdj, hinv] using hadj.inv

/-- Symmetry equivalence for `PaperLib.FreeGroup.LeftCayleyAdj`. -/
theorem leftCayleyAdj_comm {g h : FreeGroup α} : LeftCayleyAdj g h ↔ LeftCayleyAdj h g :=
  ⟨LeftCayleyAdj.symm, LeftCayleyAdj.symm⟩

/-- Adjacent vertices in the left Cayley graph are distinct. -/
theorem LeftCayleyAdj.ne {g h : FreeGroup α} (hadj : LeftCayleyAdj g h) : g ≠ h := by
  intro rfl
  exact hadj.ne_one (mul_inv_cancel g)

/-- No vertex is adjacent to itself in the left Cayley graph. -/
@[simp]
theorem not_leftCayleyAdj_self (g : FreeGroup α) : ¬ LeftCayleyAdj g g :=
  fun h ↦ h.ne rfl

/-- Left-Cayley adjacency is invariant under right multiplication. -/
@[simp]
theorem leftCayleyAdj_mul_right {g h k : FreeGroup α} :
    LeftCayleyAdj (g * k) (h * k) ↔ LeftCayleyAdj g h := by
  have heq : (g * k) * (h * k)⁻¹ = g * h⁻¹ := by group
  rw [LeftCayleyAdj, LeftCayleyAdj, heq]

/-- `h` is a word suffix of `g` if `h.toWord` is a list suffix of `g.toWord`. -/
def IsWordSuffix (h g : FreeGroup α) : Prop :=
  h.toWord <:+ g.toWord

/-- Definitional unfolding of `PaperLib.FreeGroup.IsWordSuffix`. -/
theorem isWordSuffix_def (h g : FreeGroup α) : IsWordSuffix h g = (h.toWord <:+ g.toWord) := by
  rw [IsWordSuffix]

/-- `h` is a word suffix of `g` if and only if `h.toWord <:+ g.toWord`. -/
@[simp, grind =]
theorem isWordSuffix_iff {h g : FreeGroup α} : IsWordSuffix h g ↔ h.toWord <:+ g.toWord := by
  rw [IsWordSuffix]

/-- Every element is a word suffix of itself. -/
theorem isWordSuffix_refl (g : FreeGroup α) : IsWordSuffix g g :=
  List.suffix_refl _

/-- The identity `1` is a word suffix of every element. -/
theorem one_isWordSuffix (g : FreeGroup α) : IsWordSuffix 1 g := by
  simp [IsWordSuffix]

/-- Only `1` is a word suffix of `1`. -/
theorem isWordSuffix_one_iff {h : FreeGroup α} : IsWordSuffix h 1 ↔ h = 1 := by
  simp [IsWordSuffix, toWord_eq_nil_iff]

/-- The word-suffix relation is transitive. -/
theorem IsWordSuffix.trans {f h g : FreeGroup α} (h1 : IsWordSuffix f h) (h2 : IsWordSuffix h g) :
    IsWordSuffix f g :=
  List.IsSuffix.trans h1 h2

/-- The word-suffix relation is antisymmetric. -/
theorem IsWordSuffix.antisymm {h g : FreeGroup α} (h1 : IsWordSuffix h g) (h2 : IsWordSuffix g h) :
    h = g := by
  apply toWord_injective
  exact List.IsSuffix.eq_of_length h1 (Nat.le_antisymm h1.length_le h2.length_le)

/-- If `h` is a word suffix of `g`, then `h.norm ≤ g.norm`. -/
theorem IsWordSuffix.norm_le {h g : FreeGroup α} (hsuf : IsWordSuffix h g) : h.norm ≤ g.norm :=
  hsuf.length_le

omit [DecidableEq α] in
private lemma isReduced_tail_of_cons {c : α × Bool} {l : List (α × Bool)}
    (h : IsReduced (c :: l)) : IsReduced l :=
  h.infix (List.suffix_cons c l).isInfix

private lemma isReduced_of_toWord_eq_cons {g : FreeGroup α} {c : α × Bool}
    {rest : List (α × Bool)} (hw : g.toWord = c :: rest) : IsReduced rest :=
  isReduced_tail_of_cons (hw ▸ isReduced_toWord)

private lemma eq_mk_singleton_mul_of_toWord_eq_cons {g : FreeGroup α} {c : α × Bool}
    {rest : List (α × Bool)} (hw : g.toWord = c :: rest) : g = mk [c] * mk rest := by
  calc
    g = mk g.toWord := (mk_toWord (x := g)).symm
    _ = mk (c :: rest) := by rw [hw]
    _ = mk [c] * mk rest := by rw [mul_mk]; rfl

/-- Prepending a single letter `(a, b)` on the left of `h.toWord` either prepends `c` or cancels
the head `(c.1, !c.2)` of `h.toWord`. -/
private lemma toWord_mk_singleton_mul {c : α × Bool} {h : FreeGroup α} :
    (mk [c] * h).toWord = c :: h.toWord ∨ h.toWord = (c.1, !c.2) :: (mk [c] * h).toWord := by
  rcases hword : h.toWord with _ | ⟨d, rest⟩
  · left
    have h1 : h = 1 := toWord_eq_nil_iff.mp hword
    subst h1
    have hred : IsReduced [c] := List.isChain_singleton c
    simp [toWord_mk, hred.reduce_eq]
  · by_cases hcancel : d = (c.1, !c.2)
    · right
      subst hcancel
      have hrest := isReduced_of_toWord_eq_cons hword
      have hmh := eq_mk_singleton_mul_of_toWord_eq_cons hword
      have hprod : mk [c] * h = mk rest := by
        rw [hmh, ← inv_mk_singleton, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [hprod, toWord_mk, hrest.reduce_eq]
    · left
      have hr : IsReduced (d :: rest) := hword ▸ isReduced_toWord
      have hred : IsReduced (c :: d :: rest) := by
        refine List.isChain_cons_cons.mpr ⟨?_, hr⟩
        intro heq1
        by_contra hne2
        apply hcancel
        rcases c with ⟨ca, cb⟩
        rcases d with ⟨da, db⟩
        simp only at heq1 hne2 ⊢
        subst heq1
        cases cb <;> cases db <;> simp_all
      have hmh : mk [c] * h = mk (c :: d :: rest) := by
        calc
          mk [c] * h = mk [c] * mk h.toWord := by rw [mk_toWord]
          _ = mk (c :: d :: rest) := by rw [hword, mul_mk]; rfl
      rw [hmh, toWord_mk, hred.reduce_eq]

/-- Every left-Cayley edge connects a word to a one-letter left extension of it. -/
theorem leftCayleyAdj_toWord_cons_or {g h : FreeGroup α} (hadj : LeftCayleyAdj g h) :
    (∃ c : α × Bool, g.toWord = c :: h.toWord) ∨ (∃ c : α × Bool, h.toWord = c :: g.toWord) := by
  obtain ⟨s, hs, rfl⟩ := leftCayleyAdj_iff_exists.mp hadj
  obtain ⟨c, rfl⟩ := isSignedGen_iff_exists_mk_singleton.mp hs
  rcases toWord_mk_singleton_mul (c := c) (h := h) with h1 | h2
  · exact Or.inl ⟨c, h1⟩
  · exact Or.inr ⟨(c.1, !c.2), h2⟩

/-- Of two left-Cayley adjacent vertices, one is a word suffix of the other. -/
theorem LeftCayleyAdj.isWordSuffix_or {g h : FreeGroup α} (hadj : LeftCayleyAdj g h) :
    IsWordSuffix h g ∨ IsWordSuffix g h := by
  rcases leftCayleyAdj_toWord_cons_or hadj with ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    rw [IsWordSuffix, hc]
    exact List.suffix_cons c h.toWord
  · right
    rw [IsWordSuffix, hc]
    exact List.suffix_cons c g.toWord

/-- Adjacent vertices in the left Cayley graph differ in reduced-word length by `1`. -/
theorem LeftCayleyAdj.norm_eq_succ_or {g h : FreeGroup α} (hadj : LeftCayleyAdj g h) :
    g.norm = h.norm + 1 ∨ h.norm = g.norm + 1 := by
  rcases leftCayleyAdj_toWord_cons_or hadj with ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    simpa [norm] using congrArg List.length hc
  · right
    simpa [norm] using congrArg List.length hc

/-- Every non-identity element `g ≠ 1` decomposes uniquely as `g = mk [c] * h` where `c` is its
first letter and `h` is its immediate word suffix of length `g.norm - 1`. -/
theorem exists_head_step_of_ne_one {g : FreeGroup α} (hg : g ≠ 1) :
    ∃ (c : α × Bool) (h : FreeGroup α),
      g = mk [c] * h ∧ g.toWord = c :: h.toWord ∧ LeftCayleyAdj g h ∧ IsWordSuffix h g := by
  rcases hw : g.toWord with _ | ⟨c, rest⟩
  · exact absurd (toWord_eq_nil_iff.mp hw) hg
  · have hrest := isReduced_of_toWord_eq_cons hw
    have hgm := eq_mk_singleton_mul_of_toWord_eq_cons hw
    refine ⟨c, mk rest, hgm, ?_, ?_, ?_⟩
    · rw [toWord_mk, hrest.reduce_eq]
    · rw [leftCayleyAdj_iff_exists]
      exact ⟨mk [c], isSignedGen_iff_exists_mk_singleton.mpr ⟨c, rfl⟩, hgm⟩
    · rw [IsWordSuffix, hw, toWord_mk, hrest.reduce_eq]
      exact List.suffix_cons c rest

/-- Cutset lemma in the left Cayley tree: if `g.toWord = c :: h.toWord`, `u` does not have `g` as
a word suffix, `v` has `g` as a word suffix, and `u, v` are adjacent in the left Cayley graph,
then necessarily `u = h` and `v = g`. -/
private lemma subtree_cutset_edge {g h u v : FreeGroup α} {c : α × Bool}
    (hg : g.toWord = c :: h.toWord) (hu : ¬ IsWordSuffix g u) (hv : IsWordSuffix g v)
    (hadj : LeftCayleyAdj u v) : u = h ∧ v = g := by
  rcases leftCayleyAdj_toWord_cons_or hadj with ⟨d, hd⟩ | ⟨d, hd⟩
  · exfalso
    have hv_suf : IsWordSuffix v u := by
      rw [IsWordSuffix, hd]
      exact List.suffix_cons d v.toWord
    exact hu (hv.trans hv_suf)
  · have hlen_not : ¬ g.toWord.length ≤ u.toWord.length := by
      intro hle
      rw [IsWordSuffix, hd] at hv
      rcases hv with ⟨pref, hpref⟩
      cases pref with
      | nil =>
        simp only [List.nil_append] at hpref
        have : g.toWord.length = u.toWord.length + 1 := by
          simpa using congrArg List.length hpref
        omega
      | cons x xs =>
        simp only [List.cons_append, List.cons.injEq] at hpref
        exact hu ⟨xs, hpref.2⟩
    have hv_len : g.toWord.length ≤ v.toWord.length := hv.length_le
    have hv_eq_len : g.toWord.length = v.toWord.length := by
      have : v.toWord.length = u.toWord.length + 1 := by simpa using congrArg List.length hd
      omega
    have hvg : g = v := by
      apply toWord_injective
      exact List.IsSuffix.eq_of_length hv hv_eq_len
    subst hvg
    refine ⟨?_, rfl⟩
    apply toWord_injective
    rw [hg] at hd
    exact (List.cons.inj hd).2.symm

/-! ### Connectedness, boundaries, and left-translation finsets -/

/-- Connectedness of a subset `E : Set (FreeGroup α)` in the left Cayley graph: between any two
elements of `E` there is a `Relation.ReflTransGen`-walk of `LeftCayleyAdj` steps staying in `E`. -/
def LeftCayleyConnected (E : Set (FreeGroup α)) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, Relation.ReflTransGen (fun u v ↦ u ∈ E ∧ v ∈ E ∧ LeftCayleyAdj u v) x y

/-- Definitional unfolding of `PaperLib.FreeGroup.LeftCayleyConnected`. -/
theorem leftCayleyConnected_def (E : Set (FreeGroup α)) :
    LeftCayleyConnected E =
      ∀ x ∈ E, ∀ y ∈ E,
        Relation.ReflTransGen (fun u v ↦ u ∈ E ∧ v ∈ E ∧ LeftCayleyAdj u v) x y := by
  rw [LeftCayleyConnected]

/-- Exterior boundary of `E` in the left Cayley graph. -/
def extBoundary (E : Set (FreeGroup α)) : Set (FreeGroup α) :=
  {g | g ∉ E ∧ ∃ h ∈ E, LeftCayleyAdj g h}

/-- Definitional unfolding of `PaperLib.FreeGroup.extBoundary`. -/
theorem extBoundary_def (E : Set (FreeGroup α)) :
    extBoundary E = {g | g ∉ E ∧ ∃ h ∈ E, LeftCayleyAdj g h} := by
  rw [extBoundary]

/-- Membership characterization for `PaperLib.FreeGroup.extBoundary`. -/
@[grind =]
theorem mem_extBoundary_iff {E : Set (FreeGroup α)} {g : FreeGroup α} :
    g ∈ extBoundary E ↔ g ∉ E ∧ ∃ h ∈ E, LeftCayleyAdj g h := by
  rw [extBoundary]
  rfl

/-- An element of the exterior boundary of `E` does not lie in `E`. -/
theorem notMem_of_mem_extBoundary {E : Set (FreeGroup α)} {g : FreeGroup α}
    (hg : g ∈ extBoundary E) : g ∉ E :=
  (mem_extBoundary_iff.mp hg).1

/-- Every element of `extBoundary E` has a left-Cayley neighbor in `E`. -/
theorem exists_adj_of_mem_extBoundary {E : Set (FreeGroup α)} {g : FreeGroup α}
    (hg : g ∈ extBoundary E) : ∃ h ∈ E, LeftCayleyAdj g h :=
  (mem_extBoundary_iff.mp hg).2

/-- Introduction rule for `PaperLib.FreeGroup.extBoundary`. -/
theorem mem_extBoundary_of_notMem {E : Set (FreeGroup α)} {g h : FreeGroup α}
    (hg : g ∉ E) (hh : h ∈ E) (hadj : LeftCayleyAdj g h) : g ∈ extBoundary E :=
  mem_extBoundary_iff.mpr ⟨hg, h, hh, hadj⟩

/-- The exterior boundary of the empty set is empty. -/
@[simp]
theorem extBoundary_empty : extBoundary (∅ : Set (FreeGroup α)) = ∅ := by
  ext g
  simp [mem_extBoundary_iff]

/-- Interior boundary of `E` in the left Cayley graph (`extBoundary Eᶜ`). -/
def intBoundary (E : Set (FreeGroup α)) : Set (FreeGroup α) :=
  extBoundary Eᶜ

/-- Definitional unfolding of `PaperLib.FreeGroup.intBoundary`. -/
theorem intBoundary_def (E : Set (FreeGroup α)) : intBoundary E = extBoundary Eᶜ := by
  rw [intBoundary]

/-- Membership characterization for `PaperLib.FreeGroup.intBoundary`. -/
@[grind =]
theorem mem_intBoundary_iff {E : Set (FreeGroup α)} {g : FreeGroup α} :
    g ∈ intBoundary E ↔ g ∈ E ∧ ∃ h ∉ E, LeftCayleyAdj g h := by
  simp [intBoundary, extBoundary]

/-- An element of the interior boundary of `E` lies in `E`. -/
theorem mem_of_mem_intBoundary {E : Set (FreeGroup α)} {g : FreeGroup α}
    (hg : g ∈ intBoundary E) : g ∈ E :=
  (mem_intBoundary_iff.mp hg).1

/-- Every element of `intBoundary E` has a left-Cayley neighbor outside `E`. -/
theorem exists_adj_notMem_of_mem_intBoundary {E : Set (FreeGroup α)} {g : FreeGroup α}
    (hg : g ∈ intBoundary E) : ∃ h ∉ E, LeftCayleyAdj g h :=
  (mem_intBoundary_iff.mp hg).2

/-- The interior boundary of the empty set is empty. -/
@[simp]
theorem intBoundary_empty : intBoundary (∅ : Set (FreeGroup α)) = ∅ := by
  ext g
  simp [mem_intBoundary_iff]

/-- The interior boundary of `Set.univ` is empty. -/
@[simp]
theorem intBoundary_univ : intBoundary (Set.univ : Set (FreeGroup α)) = ∅ := by
  ext g
  simp [mem_intBoundary_iff]

/-- Left-translated finite subset `x • F = {x * h | h ∈ F}`. -/
def leftMulFinset (x : FreeGroup α) (F : Finset (FreeGroup α)) : Finset (FreeGroup α) :=
  F.image (x * ·)

/-- Definitional unfolding of `PaperLib.FreeGroup.leftMulFinset`. -/
theorem leftMulFinset_def (x : FreeGroup α) (F : Finset (FreeGroup α)) :
    leftMulFinset x F = F.image (x * ·) := by
  rw [leftMulFinset]

/-- `y ∈ leftMulFinset x F` if and only if `x⁻¹ * y ∈ F`. -/
@[simp, grind =]
theorem mem_leftMulFinset_iff {x y : FreeGroup α} {F : Finset (FreeGroup α)} :
    y ∈ leftMulFinset x F ↔ x⁻¹ * y ∈ F := by
  rw [leftMulFinset, Finset.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro hy
    exact ⟨x⁻¹ * y, hy, by group⟩

/-- Left multiplication preserves finset cardinality. -/
@[simp]
theorem card_leftMulFinset (x : FreeGroup α) (F : Finset (FreeGroup α)) :
    (leftMulFinset x F).card = F.card :=
  Finset.card_image_of_injective F (mul_right_injective x)

/-! ### Grounded finite subsets and word-suffix characterization -/

/-- A finite subset `F : Finset (FreeGroup α)` is *grounded* if `(1 : FreeGroup α) ∈ F` and
`(F : Set _)` is connected in the left Cayley graph. -/
def IsGrounded (F : Finset (FreeGroup α)) : Prop :=
  (1 : FreeGroup α) ∈ F ∧ LeftCayleyConnected (F : Set (FreeGroup α))

/-- Definitional unfolding of `PaperLib.FreeGroup.IsGrounded`. -/
theorem isGrounded_def (F : Finset (FreeGroup α)) :
    IsGrounded F = ((1 : FreeGroup α) ∈ F ∧ LeftCayleyConnected (F : Set (FreeGroup α))) := by
  rw [IsGrounded]

/-- Every grounded finite subset contains the identity `1`. -/
theorem IsGrounded.one_mem {F : Finset (FreeGroup α)} (hF : IsGrounded F) :
    (1 : FreeGroup α) ∈ F :=
  hF.1

/-- Every grounded finite subset is nonempty. -/
theorem IsGrounded.nonempty {F : Finset (FreeGroup α)} (hF : IsGrounded F) : F.Nonempty :=
  ⟨1, hF.1⟩

/-- Every grounded finite subset is connected in the left Cayley graph. -/
theorem IsGrounded.leftCayleyConnected {F : Finset (FreeGroup α)} (hF : IsGrounded F) :
    LeftCayleyConnected (F : Set (FreeGroup α)) :=
  hF.2

private lemma walk_from_one_of_suffix_closed {F : Finset (FreeGroup α)}
    (hsuf : ∀ g ∈ F, ∀ h, IsWordSuffix h g → h ∈ F) :
    ∀ g ∈ F, Relation.ReflTransGen
      (fun u v : FreeGroup α ↦ u ∈ (F : Set _) ∧ v ∈ (F : Set _) ∧ LeftCayleyAdj u v) 1 g := by
  intro g hg
  suffices ∀ n : ℕ, ∀ x : FreeGroup α, x.norm = n → x ∈ F →
      Relation.ReflTransGen
        (fun u v : FreeGroup α ↦ u ∈ (F : Set _) ∧ v ∈ (F : Set _) ∧ LeftCayleyAdj u v) 1 x from
    this g.norm g rfl hg
  intro n
  induction n with
  | zero =>
    intro x hxn _
    have hx1 : x = 1 := toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hxn)
    subst hx1
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro x hxn hxF
    have hx_ne : x ≠ 1 := by
      intro rfl
      simp [norm] at hxn
    obtain ⟨c, h, _, hcw, hadj, hsuf_hx⟩ := exists_head_step_of_ne_one hx_ne
    have hhF : h ∈ F := hsuf x hxF h hsuf_hx
    have hhn : h.norm = k := by
      have : x.norm = h.norm + 1 := by simpa [norm] using congrArg List.length hcw
      omega
    exact Relation.ReflTransGen.tail (ih h hhn hhF) ⟨hhF, hxF, hadj.symm⟩

private lemma reflTransGen_symm_in_set {E : Set (FreeGroup α)} {x y : FreeGroup α}
    (hw : Relation.ReflTransGen (fun u v ↦ u ∈ E ∧ v ∈ E ∧ LeftCayleyAdj u v) x y) :
    Relation.ReflTransGen (fun u v ↦ u ∈ E ∧ v ∈ E ∧ LeftCayleyAdj u v) y x := by
  induction hw with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, hstep.2.2.symm⟩ ih

/-- A finite subset `F` of `FreeGroup α` is grounded if and only if `1 ∈ F` and `F` is closed
under word suffixes. -/
theorem isGrounded_iff_suffix_closed {F : Finset (FreeGroup α)} :
    IsGrounded F ↔ (1 : FreeGroup α) ∈ F ∧ ∀ g ∈ F, ∀ h, IsWordSuffix h g → h ∈ F := by
  constructor
  · rintro ⟨h1, hconn⟩
    refine ⟨h1, ?_⟩
    -- Step 1: Immediate word suffixes of elements in `F` remain in `F` by the subtree cutset.
    have himm : ∀ g ∈ F, ∀ h : FreeGroup α, ∀ c : α × Bool, g.toWord = c :: h.toWord → h ∈ F := by
      intro g hg h c hcw
      have hg_ne : g ≠ 1 := by
        intro rfl
        simp at hcw
      have h1_not : ¬ IsWordSuffix g 1 := by
        rw [isWordSuffix_one_iff]
        exact hg_ne
      have hwalk := hconn 1 h1 g hg
      have hcross : ∀ {z : FreeGroup α},
          Relation.ReflTransGen
            (fun u v : FreeGroup α ↦ u ∈ (F : Set _) ∧ v ∈ (F : Set _) ∧ LeftCayleyAdj u v) 1 z →
          IsWordSuffix g z → h ∈ F := by
        intro z hw hgz
        induction hw with
        | refl => exact absurd hgz h1_not
        | @tail b d _ hbd ih =>
          by_cases hgb : IsWordSuffix g b
          · exact ih hgb
          · obtain ⟨rfl, _⟩ := subtree_cutset_edge hcw hgb hgz hbd.2.2
            exact hbd.1
      exact hcross hwalk (isWordSuffix_refl g)
    -- Step 2: Iterate down the prefix separating `h.toWord` from `g.toWord`.
    intro g hg h hsuf
    rw [IsWordSuffix] at hsuf
    rcases hsuf with ⟨pref, hpref⟩
    induction pref generalizing g with
    | nil =>
      simp only [List.nil_append] at hpref
      rwa [toWord_injective hpref]
    | cons c cs ih =>
      simp only [List.cons_append] at hpref
      have hcs_red : IsReduced (cs ++ h.toWord) :=
        isReduced_tail_of_cons (hpref ▸ isReduced_toWord)
      let g' : FreeGroup α := mk (cs ++ h.toWord)
      have hg'_word : g'.toWord = cs ++ h.toWord := by
        change (mk (cs ++ h.toWord)).toWord = cs ++ h.toWord
        rw [toWord_mk, hcs_red.reduce_eq]
      have hg'_mem : g' ∈ F := himm g hg g' c (by rw [hg'_word, hpref])
      exact @ih g' hg'_mem hg'_word.symm
  · -- Step 3: Conversely, suffix closure builds walks from `1` to every element of `F`.
    rintro ⟨h1, hsuf⟩
    refine ⟨h1, fun x hx y hy ↦ ?_⟩
    have h1x := walk_from_one_of_suffix_closed hsuf x hx
    have h1y := walk_from_one_of_suffix_closed hsuf y hy
    exact (reflTransGen_symm_in_set h1x).trans h1y

/-- If `F` is grounded, `g ∈ F`, and `h` is a word suffix of `g`, then `h ∈ F`. -/
theorem IsGrounded.mem_of_isWordSuffix {F : Finset (FreeGroup α)} (hF : IsGrounded F)
    {g h : FreeGroup α} (hg : g ∈ F) (hsuf : IsWordSuffix h g) : h ∈ F :=
  (isGrounded_iff_suffix_closed.mp hF).2 g hg h hsuf

/-- The singleton `{1}` is grounded. -/
@[simp]
theorem isGrounded_singleton_one : IsGrounded ({1} : Finset (FreeGroup α)) := by
  rw [isGrounded_iff_suffix_closed]
  refine ⟨Finset.mem_singleton_self 1, fun g hg h hsuf ↦ ?_⟩
  rw [Finset.mem_singleton] at hg ⊢
  subst hg
  exact isWordSuffix_one_iff.mp hsuf

/-- The union of two grounded finite subsets is grounded. -/
theorem IsGrounded.union {F₁ F₂ : Finset (FreeGroup α)} (h₁ : IsGrounded F₁)
    (h₂ : IsGrounded F₂) : IsGrounded (F₁ ∪ F₂) := by
  rw [isGrounded_iff_suffix_closed] at h₁ h₂ ⊢
  refine ⟨Finset.mem_union_left _ h₁.1, fun g hg h hsuf ↦ ?_⟩
  rcases Finset.mem_union.mp hg with hg₁ | hg₂
  · exact Finset.mem_union_left _ (h₁.2 g hg₁ h hsuf)
  · exact Finset.mem_union_right _ (h₂.2 g hg₂ h hsuf)

/-- Every closed word-metric ball `wordBallFinset α r` is grounded when `α` is finite. -/
theorem isGrounded_wordBallFinset [Fintype α] (r : ℕ) : IsGrounded (wordBallFinset α r) := by
  rw [isGrounded_iff_suffix_closed]
  refine ⟨?_, fun g hg h hsuf ↦ ?_⟩
  · simp [mem_wordBallFinset_iff]
  · rw [mem_wordBallFinset_iff] at hg ⊢
    exact hsuf.length_le.trans hg

/-! ### Enlargements, unique enlargement direction, and dévissage induction -/

/-- `insert g F` is an enlargement of `F` in direction `s` if `s` is a signed generator, `g ∉ F`,
and `s⁻¹ * g ∈ F`. -/
def IsEnlargement (F : Finset (FreeGroup α)) (g s : FreeGroup α) : Prop :=
  IsSignedGen s ∧ g ∉ F ∧ s⁻¹ * g ∈ F

/-- Definitional unfolding of `PaperLib.FreeGroup.IsEnlargement`. -/
theorem isEnlargement_def (F : Finset (FreeGroup α)) (g s : FreeGroup α) :
    IsEnlargement F g s = (IsSignedGen s ∧ g ∉ F ∧ s⁻¹ * g ∈ F) := by
  rw [IsEnlargement]

/-- Characterization of `PaperLib.FreeGroup.IsEnlargement`. -/
@[grind =]
theorem isEnlargement_iff {F : Finset (FreeGroup α)} {g s : FreeGroup α} :
    IsEnlargement F g s ↔ IsSignedGen s ∧ g ∉ F ∧ s⁻¹ * g ∈ F := by
  rw [IsEnlargement]

/-- The enlargement direction `s` is a signed generator. -/
theorem IsEnlargement.isSignedGen {F : Finset (FreeGroup α)} {g s : FreeGroup α}
    (henl : IsEnlargement F g s) : IsSignedGen s :=
  (isEnlargement_iff.mp henl).1

/-- The adjoined vertex `g` does not belong to `F`. -/
theorem IsEnlargement.notMem {F : Finset (FreeGroup α)} {g s : FreeGroup α}
    (henl : IsEnlargement F g s) : g ∉ F :=
  (isEnlargement_iff.mp henl).2.1

/-- The shifted predecessor `s⁻¹ * g` belongs to `F`. -/
theorem IsEnlargement.inv_mul_mem {F : Finset (FreeGroup α)} {g s : FreeGroup α}
    (henl : IsEnlargement F g s) : s⁻¹ * g ∈ F :=
  (isEnlargement_iff.mp henl).2.2

/-- An enlargement vertex lies in the exterior boundary of `F`. -/
theorem IsEnlargement.mem_extBoundary {F : Finset (FreeGroup α)} {g s : FreeGroup α}
    (henl : IsEnlargement F g s) : g ∈ extBoundary (F : Set (FreeGroup α)) := by
  refine ⟨henl.notMem, s⁻¹ * g, henl.inv_mul_mem, ?_⟩
  rw [leftCayleyAdj_iff_exists]
  exact ⟨s, henl.isSignedGen, by group⟩

/-- If `F` is grounded and `g` lies in the exterior boundary of `F`, there is a unique signed
generator `s` such that `s⁻¹ * g ∈ F`, and `s⁻¹ * g` is the immediate word suffix of `g`. -/
theorem IsGrounded.existsUnique_enlargement_dir {F : Finset (FreeGroup α)} (hF : IsGrounded F)
    {g : FreeGroup α} (hg : g ∈ extBoundary (F : Set (FreeGroup α))) :
    ∃! s : FreeGroup α, IsSignedGen s ∧ s⁻¹ * g ∈ F := by
  obtain ⟨hg_not, h₀, hh₀F, hadj₀⟩ := hg
  have hg_ne : g ≠ 1 := fun h1 ↦ hg_not (h1 ▸ hF.one_mem)
  obtain ⟨c, w, hgw, hcw, _, _⟩ := exists_head_step_of_ne_one hg_ne
  have hs_gen : IsSignedGen (mk [c]) := isSignedGen_iff_exists_mk_singleton.mpr ⟨c, rfl⟩
  have huniq : ∀ t : FreeGroup α, IsSignedGen t → t⁻¹ * g ∈ F → t = mk [c] := by
    intro t ht htF
    have hadj_gt : LeftCayleyAdj g (t⁻¹ * g) := by
      rw [leftCayleyAdj_iff_exists]
      exact ⟨t, ht, by group⟩
    rcases leftCayleyAdj_toWord_cons_or hadj_gt with ⟨d, hd⟩ | ⟨d, hd⟩
    · have hcd : c = d ∧ w.toWord = (t⁻¹ * g).toWord := by
        rw [hcw] at hd
        exact List.cons.inj hd
      have htw : t⁻¹ * g = w := toWord_injective hcd.2.symm
      calc
        t = g * (t⁻¹ * g)⁻¹ := by group
        _ = g * w⁻¹ := by rw [htw]
        _ = (mk [c] * w) * w⁻¹ := by rw [hgw]
        _ = mk [c] := by group
    · exfalso
      have hsuf_gt : IsWordSuffix g (t⁻¹ * g) := by
        rw [IsWordSuffix, hd]
        exact List.suffix_cons d g.toWord
      exact hg_not (hF.mem_of_isWordSuffix htF hsuf_gt)
  have hw_eq : (mk [c])⁻¹ * g = h₀ := by
    have ht₀ : IsSignedGen (g * h₀⁻¹) := hadj₀
    have ht₀_mem : (g * h₀⁻¹)⁻¹ * g ∈ F := by
      have : (g * h₀⁻¹)⁻¹ * g = h₀ := by group
      rwa [this]
    have h1 := huniq (g * h₀⁻¹) ht₀ ht₀_mem
    calc
      (mk [c])⁻¹ * g = (g * h₀⁻¹)⁻¹ * g := by rw [← h1]
      _ = h₀ := by group
  refine ⟨mk [c], ⟨hs_gen, hw_eq.symm ▸ hh₀F⟩, ?_⟩
  rintro t ⟨ht_gen, ht_mem⟩
  exact huniq t ht_gen ht_mem

/-- In an enlargement `insert g F` of a grounded set `F` in direction `s`, `s` is a single letter
`mk [c]` and `g.toWord = c :: (s⁻¹ * g).toWord`. -/
theorem IsGrounded.toWord_eq_cons_of_isEnlargement {F : Finset (FreeGroup α)} (hF : IsGrounded F)
    {g s : FreeGroup α} (henl : IsEnlargement F g s) :
    ∃ c : α × Bool, s = mk [c] ∧ g.toWord = c :: (s⁻¹ * g).toWord := by
  have hadj : LeftCayleyAdj g (s⁻¹ * g) := by
    rw [leftCayleyAdj_iff_exists]
    exact ⟨s, henl.isSignedGen, by group⟩
  rcases leftCayleyAdj_toWord_cons_or hadj with ⟨c, hcw⟩ | ⟨c, hcw⟩
  · refine ⟨c, ?_, hcw⟩
    set w := s⁻¹ * g
    have hgm : g = mk [c] * w := by
      calc
        g = mk g.toWord := (mk_toWord (x := g)).symm
        _ = mk (c :: w.toWord) := by rw [hcw]
        _ = mk [c] * mk w.toWord := by rw [mul_mk]; rfl
        _ = mk [c] * w := by rw [mk_toWord]
    calc
      s = g * w⁻¹ := by dsimp [w]; group
      _ = (mk [c] * w) * w⁻¹ := by rw [hgm]
      _ = mk [c] := by group
  · exfalso
    have hsuf : IsWordSuffix g (s⁻¹ * g) := by
      rw [IsWordSuffix, hcw]
      exact List.suffix_cons c g.toWord
    exact henl.notMem (hF.mem_of_isWordSuffix henl.inv_mul_mem hsuf)

/-- Enlarging a grounded finite subset along its exterior boundary preserves groundedness. -/
theorem IsGrounded.insert_of_isEnlargement {F : Finset (FreeGroup α)} (hF : IsGrounded F)
    {g s : FreeGroup α} (henl : IsEnlargement F g s) : IsGrounded (insert g F) := by
  obtain ⟨c, _, hgw⟩ := hF.toWord_eq_cons_of_isEnlargement henl
  rw [isGrounded_iff_suffix_closed]
  refine ⟨Finset.mem_insert_of_mem hF.one_mem, fun x hx y hsuf ↦ ?_⟩
  rcases Finset.mem_insert.mp hx with hxg | hxF
  · rw [hxg, IsWordSuffix, hgw] at hsuf
    rcases hsuf with ⟨pref, hpref⟩
    cases pref with
    | nil =>
      simp only [List.nil_append] at hpref
      have hyg : y = g := toWord_injective (hpref.trans hgw.symm)
      exact hyg ▸ Finset.mem_insert_self g F
    | cons d ds =>
      simp only [List.cons_append, List.cons.injEq] at hpref
      exact Finset.mem_insert_of_mem (hF.mem_of_isWordSuffix henl.inv_mul_mem ⟨ds, hpref.2⟩)
  · exact Finset.mem_insert_of_mem (hF.mem_of_isWordSuffix hxF hsuf)

/-- Dévissage induction on grounded finite subsets: every grounded subset is obtained from `{1}`
by finitely many enlargements. -/
@[elab_as_elim]
theorem IsGrounded.induction_on {motive : Finset (FreeGroup α) → Prop} {F : Finset (FreeGroup α)}
    (hF : IsGrounded F) (singleton_one : motive {1})
    (enlarge : ∀ (E : Finset (FreeGroup α)) (g s : FreeGroup α),
      IsGrounded E → IsEnlargement E g s → motive E → motive (insert g E)) :
    motive F := by
  suffices ∀ n : ℕ, ∀ E : Finset (FreeGroup α), E.card = n → IsGrounded E → motive E from
    this F.card F rfl hF
  intro n
  induction n with
  | zero =>
    intro E hcard hE
    exact absurd hE.nonempty (Finset.card_eq_zero.mp hcard ▸ Finset.not_nonempty_empty)
  | succ m ih =>
    intro E hcard hE
    by_cases hm0 : m = 0
    · -- Base case: `#E = 1` forces `E = {1}`.
      subst hm0
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      have h1 : (1 : FreeGroup α) ∈ ({x} : Finset (FreeGroup α)) := hx ▸ hE.one_mem
      rw [Finset.mem_singleton] at h1
      subst h1
      rwa [hx]
    · -- Inductive step: peel an element `g ∈ E` of maximal reduced-word length.
      obtain ⟨g, hgE, hgmax⟩ := E.exists_max_image (fun x ↦ x.norm) hE.nonempty
      have hg_ne_one : g ≠ 1 := by
        intro rfl
        have hsub : E ⊆ {1} := by
          intro y hy
          have hyn : y.norm ≤ (1 : FreeGroup α).norm := hgmax y hy
          simp only [norm_one, Nat.le_zero] at hyn
          rw [Finset.mem_singleton]
          exact toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hyn)
        have hle := Finset.card_le_card hsub
        rw [hcard, Finset.card_singleton] at hle
        omega
      obtain ⟨c, h, hgh, hcw, _, hsuf_hg⟩ := exists_head_step_of_ne_one hg_ne_one
      let E' : Finset (FreeGroup α) := E.erase g
      have hhE : h ∈ E := hE.mem_of_isWordSuffix hgE hsuf_hg
      have hhn : h.norm < g.norm := by
        have : g.norm = h.norm + 1 := by simpa [norm] using congrArg List.length hcw
        omega
      have hhg : h ≠ g := fun heq ↦ Nat.ne_of_lt hhn (congrArg norm heq)
      have hhE' : h ∈ E' := Finset.mem_erase.mpr ⟨hhg, hhE⟩
      have hE'_grounded : IsGrounded E' := by
        rw [isGrounded_iff_suffix_closed]
        refine ⟨Finset.mem_erase.mpr ⟨hg_ne_one.symm, hE.one_mem⟩, fun x hx y hsuf ↦ ?_⟩
        obtain ⟨hxg, hxE⟩ := Finset.mem_erase.mp hx
        refine Finset.mem_erase.mpr ⟨?_, hE.mem_of_isWordSuffix hxE hsuf⟩
        intro hyg
        rw [hyg] at hsuf
        have hglen : g.norm ≤ x.norm := hsuf.norm_le
        have hgx_len : g.norm = x.norm := Nat.le_antisymm hglen (hgmax x hxE)
        exact hxg (toWord_injective (List.IsSuffix.eq_of_length hsuf hgx_len)).symm
      let s : FreeGroup α := mk [c]
      have hs_gen : IsSignedGen s := isSignedGen_iff_exists_mk_singleton.mpr ⟨c, rfl⟩
      have hsinv : s⁻¹ * g = h := by
        change (mk [c])⁻¹ * g = h
        rw [hgh]
        group
      have henl : IsEnlargement E' g s :=
        ⟨hs_gen, Finset.notMem_erase g E, hsinv ▸ hhE'⟩
      have hcard' : E'.card = m := by
        change (E.erase g).card = m
        rw [Finset.card_erase_of_mem hgE, hcard]
        rfl
      have hins : insert g E' = E := Finset.insert_erase hgE
      rw [← hins]
      exact enlarge E' g s hE'_grounded henl (ih E' hcard' hE'_grounded)

/-! ### Shift-intersection formulas, tree edge identity, and Toeplitz containment -/

/-- First shift-intersection formula under enlargement:
`(F ∪ {g}) ∩ s(F ∪ {g}) = (F ∩ sF) ∪ {g}`. -/
theorem IsEnlargement.inter_leftMul_self {F : Finset (FreeGroup α)} (hF : IsGrounded F)
    {g s : FreeGroup α} (henl : IsEnlargement F g s) :
    insert g F ∩ leftMulFinset s (insert g F) = insert g (F ∩ leftMulFinset s F) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert, mem_leftMulFinset_iff]
  constructor
  · rintro ⟨hxg | hxF, hsinv | hx_sinv⟩
    · exact Or.inl hxg
    · exact Or.inl hxg
    · exfalso
      have hsinv_gen : IsSignedGen s⁻¹ := henl.isSignedGen.inv
      have hmem : (s⁻¹)⁻¹ * g ∈ F := by
        have hsg : (s⁻¹)⁻¹ * g = x := by
          calc
            (s⁻¹)⁻¹ * g = s * (s⁻¹ * x) := by rw [inv_inv, hsinv]
            _ = x := by group
        rwa [hsg]
      obtain ⟨_, _, huniq⟩ := hF.existsUnique_enlargement_dir henl.mem_extBoundary
      have h1 := huniq s ⟨henl.isSignedGen, henl.inv_mul_mem⟩
      have h2 := huniq s⁻¹ ⟨hsinv_gen, hmem⟩
      exact henl.isSignedGen.inv_ne_self (h2.trans h1.symm)
    · exact Or.inr ⟨hxF, hx_sinv⟩
  · rintro (hxg | ⟨hxF, hx_sinv⟩)
    · subst hxg
      exact ⟨Or.inl rfl, Or.inr henl.inv_mul_mem⟩
    · exact ⟨Or.inr hxF, Or.inr hx_sinv⟩

/-- Second shift-intersection formula under enlargement:
`(F ∪ {g}) ∩ s⁻¹(F ∪ {g}) = (F ∩ s⁻¹F) ∪ {s⁻¹g}`. -/
theorem IsEnlargement.inter_leftMul_inv {F : Finset (FreeGroup α)} (hF : IsGrounded F)
    {g s : FreeGroup α} (henl : IsEnlargement F g s) :
    insert g F ∩ leftMulFinset s⁻¹ (insert g F) =
      insert (s⁻¹ * g) (F ∩ leftMulFinset s⁻¹ F) := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert, mem_leftMulFinset_iff, inv_inv]
  constructor
  · rintro ⟨hxg | hxF, hsx | hsxF⟩
    · exfalso
      subst hxg
      have hs1 : s = 1 := by
        calc
          s = (s * x) * x⁻¹ := by group
          _ = x * x⁻¹ := by rw [hsx]
          _ = 1 := by group
      exact henl.isSignedGen.ne_one hs1
    · exfalso
      subst hxg
      have hsinv_gen : IsSignedGen s⁻¹ := henl.isSignedGen.inv
      have hmem : (s⁻¹)⁻¹ * x ∈ F := by simpa using hsxF
      obtain ⟨_, _, huniq⟩ := hF.existsUnique_enlargement_dir henl.mem_extBoundary
      have h1 := huniq s ⟨henl.isSignedGen, henl.inv_mul_mem⟩
      have h2 := huniq s⁻¹ ⟨hsinv_gen, hmem⟩
      exact henl.isSignedGen.inv_ne_self (h2.trans h1.symm)
    · refine Or.inl ?_
      rw [← hsx]
      group
    · exact Or.inr ⟨hxF, hsxF⟩
  · rintro (rfl | ⟨hxF, hsxF⟩)
    · exact ⟨Or.inr henl.inv_mul_mem, Or.inl (by group)⟩
    · exact ⟨Or.inr hxF, Or.inr hsxF⟩

/-- Third shift-intersection formula under enlargement: for any signed generator `t ∉ {s, s⁻¹}`,
`(F ∪ {g}) ∩ t(F ∪ {g}) = F ∩ tF`. -/
theorem IsEnlargement.inter_leftMul_other {F : Finset (FreeGroup α)} (hF : IsGrounded F)
    {g s t : FreeGroup α} (henl : IsEnlargement F g s) (ht : IsSignedGen t)
    (hts : t ≠ s) (htsinv : t ≠ s⁻¹) :
    insert g F ∩ leftMulFinset t (insert g F) = F ∩ leftMulFinset t F := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_insert, mem_leftMulFinset_iff]
  constructor
  · rintro ⟨hxg | hxF, htx | htxF⟩
    · exfalso
      subst hxg
      have ht1 : t = 1 := by
        calc
          t = x * (t⁻¹ * x)⁻¹ := by group
          _ = x * x⁻¹ := by rw [htx]
          _ = 1 := by group
      exact ht.ne_one ht1
    · exfalso
      subst hxg
      obtain ⟨_, _, huniq⟩ := hF.existsUnique_enlargement_dir henl.mem_extBoundary
      have h1 := huniq s ⟨henl.isSignedGen, henl.inv_mul_mem⟩
      have h2 := huniq t ⟨ht, htxF⟩
      exact hts (h2.trans h1.symm)
    · exfalso
      have htg_eq : t * g = x := by
        calc
          t * g = t * (t⁻¹ * x) := by rw [← htx]
          _ = x := by group
      have htgF : t * g ∈ F := htg_eq ▸ hxF
      obtain ⟨_, _, huniq⟩ := hF.existsUnique_enlargement_dir henl.mem_extBoundary
      have h1 := huniq s ⟨henl.isSignedGen, henl.inv_mul_mem⟩
      have h2 := huniq t⁻¹ ⟨ht.inv, by simpa using htgF⟩
      exact htsinv (inv_injective (by simpa using h2.trans h1.symm))
    · exact ⟨hxF, htxF⟩
  · rintro ⟨hxF, htxF⟩
    exact ⟨Or.inr hxF, Or.inr htxF⟩

private lemma card_sum_insert_step [Fintype α] {E : Finset (FreeGroup α)} {g : FreeGroup α}
    (hE : IsGrounded E) (hg : g ∉ E) (a₀ : α)
    (hself : (insert g E ∩ leftMulFinset (of a₀) (insert g E)).card =
      (E ∩ leftMulFinset (of a₀) E).card + 1)
    (hother : ∀ a : α, a ≠ a₀ →
      (insert g E ∩ leftMulFinset (of a) (insert g E)).card =
        (E ∩ leftMulFinset (of a) E).card)
    (ih : (∑ a : α, (E ∩ leftMulFinset (of a) E).card) = E.card - 1) :
    (∑ a : α, (insert g E ∩ leftMulFinset (of a) (insert g E)).card) = (insert g E).card - 1 := by
  have hsum :
      (∑ a : α, (insert g E ∩ leftMulFinset (of a) (insert g E)).card) =
        (∑ a : α, (E ∩ leftMulFinset (of a) E).card) + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), hself]
    have hcongr :
        (∑ x ∈ Finset.univ.erase a₀,
            (insert g E ∩ leftMulFinset (of x) (insert g E)).card) =
          ∑ x ∈ Finset.univ.erase a₀, (E ∩ leftMulFinset (of x) E).card :=
      Finset.sum_congr rfl fun x hx ↦ hother x (Finset.ne_of_mem_erase hx)
    omega
  have hEpos : 1 ≤ E.card := Finset.card_pos.mpr hE.nonempty
  rw [hsum, ih, Finset.card_insert_of_notMem hg]
  omega

/-- Tree edge-counting identity on grounded finite subsets:
`∑ a : α, #(F ∩ (of a) • F) = #F - 1`. -/
theorem IsGrounded.sum_card_inter_leftMul_of [Fintype α] {F : Finset (FreeGroup α)}
    (hF : IsGrounded F) :
    (∑ a : α, (F ∩ leftMulFinset (of a) F).card) = F.card - 1 := by
  refine hF.induction_on ?_ fun E g s hE henl ih ↦ ?_
  · -- Step 1: Base case `F = {1}` has empty shift intersections.
    have hempty : ∀ a : α, ({1} ∩ leftMulFinset (of a) ({1} : Finset (FreeGroup α))).card = 0 := by
      intro a
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Finset.mem_inter, Finset.mem_singleton, mem_leftMulFinset_iff] at hx
      rcases hx with ⟨rfl, ha1⟩
      rw [mul_one] at ha1
      exact (isSignedGen_of a).inv.ne_one ha1
    simp_rw [hempty]
    simp
  · -- Step 2: Enlargement in direction `s = of a₀` or `s = (of a₀)⁻¹` increases the sum by `1`.
    obtain ⟨a₀, ha₀ | ha₀⟩ := isSignedGen_iff_exists_of.mp henl.isSignedGen
    · subst ha₀
      refine card_sum_insert_step hE henl.notMem a₀ ?_ (fun a hne ↦ ?_) ih
      · rw [henl.inter_leftMul_self hE, Finset.card_insert_of_notMem]
        simp [henl.notMem]
      · exact congrArg Finset.card <| henl.inter_leftMul_other hE (isSignedGen_of a)
          (fun h ↦ hne (of_injective h)) (of_ne_inv_of a a₀)
    · subst ha₀
      refine card_sum_insert_step hE henl.notMem a₀ ?_ (fun a hne ↦ ?_) ih
      · have heq_inv : of a₀ = ((of a₀)⁻¹)⁻¹ := (inv_inv _).symm
        rw [heq_inv, henl.inter_leftMul_inv hE, Finset.card_insert_of_notMem]
        simp only [Finset.mem_inter, mem_leftMulFinset_iff, inv_inv]
        rintro ⟨_, hgf⟩
        have hgf' : g ∈ E := by
          have : (of a₀)⁻¹ * (of a₀ * g) = g := by group
          rwa [this] at hgf
        exact henl.notMem hgf'
      · have htsinv : of a ≠ ((of a₀)⁻¹)⁻¹ := by
          rw [inv_inv]
          exact fun h ↦ hne (of_injective h)
        exact congrArg Finset.card <|
          henl.inter_leftMul_other hE (isSignedGen_of a) (of_ne_inv_of a a₀) htsinv

omit [DecidableEq α] in
private lemma isSuffix_invRev_of_isPrefix {u v : List (α × Bool)} (hp : u <+: v) :
    invRev u <:+ invRev v := by
  rcases hp with ⟨t, rfl⟩
  rw [invRev_append]
  exact List.suffix_append _ _

private lemma toWord_inv_mul_of_head_ne {x y : FreeGroup α}
    (hne : ∀ p, p ∈ x.toWord.head? → p ∉ y.toWord.head?) :
    (x⁻¹ * y).toWord = invRev x.toWord ++ y.toWord := by
  have hx := isReduced_toWord (x := x)
  have hy := isReduced_toWord (x := y)
  have hred : IsReduced (invRev x.toWord ++ y.toWord) := by
    refine List.isChain_append.mpr ⟨hx.invRev, hy, fun p hp q hq hpq ↦ ?_⟩
    have hprev : p ∈ (x.toWord.map fun z ↦ (z.1, !z.2)).reverse.getLast? := hp
    rw [List.getLast?_reverse, List.head?_map] at hprev
    rcases hxh : x.toWord with _ | ⟨z, _⟩
    · simp [hxh] at hprev
    · simp only [hxh, List.head?_cons, Option.map_some, Option.mem_def, Option.some.injEq] at hprev
      subst hprev
      have hz_ne := hne z (by simp [hxh])
      rcases z with ⟨za, zb⟩
      rcases q with ⟨qa, qb⟩
      by_contra hne_b
      have hqp : (qa, qb) = (za, zb) := by
        have h1 := hpq
        simp only at h1
        cases zb <;> cases qb <;> simp_all
      exact hz_ne (hqp ▸ hq)
  calc
    (x⁻¹ * y).toWord = ((mk x.toWord)⁻¹ * mk y.toWord).toWord := by rw [mk_toWord, mk_toWord]
    _ = (mk (invRev x.toWord ++ y.toWord)).toWord := by rw [inv_mk, mul_mk]
    _ = invRev x.toWord ++ y.toWord := by rw [toWord_mk, hred.reduce_eq]

/-- Toeplitz difference containment lemma: if `F` is grounded, `insert g F` is an enlargement of
`F` in direction `s`, and `h, a, b ∈ F` satisfy `a⁻¹ * b = h⁻¹ * g`, then `h ∈ F ∩ s • F`
(equivalently, `s⁻¹ * h ∈ F`). -/
theorem IsGrounded.mem_inter_leftMul_of_inv_mul_eq {F : Finset (FreeGroup α)} (hF : IsGrounded F)
    {g s h a b : FreeGroup α} (henl : IsEnlargement F g s) (hh : h ∈ F) (ha : a ∈ F) (hb : b ∈ F)
    (heq : a⁻¹ * b = h⁻¹ * g) : h ∈ F ∩ leftMulFinset s F := by
  rw [Finset.mem_inter, mem_leftMulFinset_iff]
  refine ⟨hh, ?_⟩
  obtain ⟨c, rfl, hgw⟩ := hF.toWord_eq_cons_of_isEnlargement henl
  suffices ∀ n : ℕ, ∀ a' b' : FreeGroup α, a'.norm = n → a' ∈ F → b' ∈ F →
      a'⁻¹ * b' = h⁻¹ * g → (mk [c])⁻¹ * h ∈ F from
    this a.norm a b rfl ha hb heq
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a' b' han ha' hb' heq'
    by_cases hshare : ∃ p, p ∈ a'.toWord.head? ∧ p ∈ b'.toWord.head?
    · -- Step 1: Strip any common leading letter from `a'` and `b'` while remaining in `F`.
      obtain ⟨p, hpa, hpb⟩ := hshare
      rcases hwa : a'.toWord with _ | ⟨pa, ra⟩
      · simp [hwa] at hpa
      · rcases hwb : b'.toWord with _ | ⟨pb, rb⟩
        · simp [hwb] at hpb
        · simp only [hwa, List.head?_cons, Option.mem_def, Option.some.injEq] at hpa
          simp only [hwb, List.head?_cons, Option.mem_def, Option.some.injEq] at hpb
          have hpab : pa = pb := hpa.trans hpb.symm
          subst hpab
          have hra := isReduced_of_toWord_eq_cons hwa
          have hrb := isReduced_of_toWord_eq_cons hwb
          let a'' : FreeGroup α := mk ra
          let b'' : FreeGroup α := mk rb
          have ha''_word : a''.toWord = ra := by
            change (mk ra).toWord = ra
            rw [toWord_mk, hra.reduce_eq]
          have hb''_word : b''.toWord = rb := by
            change (mk rb).toWord = rb
            rw [toWord_mk, hrb.reduce_eq]
          have ha''F : a'' ∈ F := by
            refine hF.mem_of_isWordSuffix ha' ?_
            rw [IsWordSuffix, ha''_word, hwa]
            exact List.suffix_cons _ _
          have hb''F : b'' ∈ F := by
            refine hF.mem_of_isWordSuffix hb' ?_
            rw [IsWordSuffix, hb''_word, hwb]
            exact List.suffix_cons _ _
          have ha'_eq : a' = mk [pa] * a'' := eq_mk_singleton_mul_of_toWord_eq_cons hwa
          have hb'_eq : b' = mk [pa] * b'' := eq_mk_singleton_mul_of_toWord_eq_cons hwb
          have heq'' : a''⁻¹ * b'' = h⁻¹ * g := by
            rw [← heq', ha'_eq, hb'_eq]
            group
          have hlt : a''.norm < n := by
            have : n = ra.length + 1 := by
              rw [← han, norm, hwa, List.length_cons]
            rw [norm, ha''_word]
            omega
          exact ih a''.norm hlt a'' b'' rfl ha''F hb''F heq''
    · -- Step 2: `a'` and `b'` have disjoint first letters; split on whether `h` starts with `c`.
      have hdisj_ab : ∀ p, p ∈ a'.toWord.head? → p ∉ b'.toWord.head? :=
        fun p hp₁ hp₂ ↦ hshare ⟨p, hp₁, hp₂⟩
      by_cases hch : c ∈ h.toWord.head?
      · rcases hwh : h.toWord with _ | ⟨ph, rh⟩
        · simp [hwh] at hch
        · simp only [hwh, List.head?_cons, Option.mem_def, Option.some.injEq] at hch
          subst hch
          have hrh := isReduced_of_toWord_eq_cons hwh
          have hh_eq : (mk [ph])⁻¹ * h = mk rh := by
            calc
              (mk [ph])⁻¹ * h = (mk [ph])⁻¹ * (mk [ph] * mk rh) := by
                rw [← eq_mk_singleton_mul_of_toWord_eq_cons hwh]
              _ = mk rh := by group
          rw [hh_eq]
          refine hF.mem_of_isWordSuffix hh ?_
          rw [IsWordSuffix, toWord_mk, hrh.reduce_eq, hwh]
          exact List.suffix_cons _ _
      · -- Step 3: Without cancellation in `h⁻¹ * g`, compare reduced words to get `s⁻¹ * h <:+ a'`.
        have hdisj_hg : ∀ p, p ∈ h.toWord.head? → p ∉ g.toWord.head? := by
          intro p hp₁ hp₂
          rw [hgw, List.head?_cons, Option.mem_def, Option.some.injEq] at hp₂
          exact hch (hp₂ ▸ hp₁)
        have hw_ab := toWord_inv_mul_of_head_ne hdisj_ab
        have hw_hg := toWord_inv_mul_of_head_ne hdisj_hg
        have hw_eq : invRev a'.toWord ++ b'.toWord = invRev h.toWord ++ g.toWord := by
          rw [← hw_ab, ← hw_hg, heq']
        have hpref : invRev h.toWord ++ [c] <+: invRev a'.toWord := by
          rcases List.append_eq_append_iff.mp hw_eq with ⟨as', _, hg_as⟩ | ⟨bs', hbs', hb_bs⟩
          · exfalso
            have hg_suf : IsWordSuffix g b' := ⟨as', hg_as.symm⟩
            exact henl.notMem (hF.mem_of_isWordSuffix hb' hg_suf)
          · cases bs' with
            | nil =>
              simp only [List.nil_append] at hb_bs
              exact absurd (toWord_injective hb_bs ▸ hb') henl.notMem
            | cons x xs =>
              rw [hgw, List.cons_append, List.cons.injEq] at hb_bs
              obtain ⟨rfl, _⟩ := hb_bs
              exact ⟨xs, by simpa [List.append_assoc] using hbs'.symm⟩
        have hsuf_sh : (c.1, !c.2) :: h.toWord <:+ a'.toWord := by
          have := isSuffix_invRev_of_isPrefix hpref
          rwa [invRev_append, invRev_invRev, invRev_invRev,
            show invRev [c] = [(c.1, !c.2)] from rfl, List.singleton_append] at this
        have hred_sh : IsReduced ((c.1, !c.2) :: h.toWord) :=
          isReduced_toWord.infix hsuf_sh.isInfix
        have hsh_word : ((mk [c])⁻¹ * h).toWord = (c.1, !c.2) :: h.toWord := by
          calc
            ((mk [c])⁻¹ * h).toWord = (mk [(c.1, !c.2)] * mk h.toWord).toWord := by
              rw [inv_mk_singleton, mk_toWord]
            _ = (mk ((c.1, !c.2) :: h.toWord)).toWord := by rw [mul_mk]; rfl
            _ = (c.1, !c.2) :: h.toWord := by rw [toWord_mk, hred_sh.reduce_eq]
        refine hF.mem_of_isWordSuffix ha' ?_
        rw [IsWordSuffix, hsh_word]
        exact hsuf_sh

/-! ### Grounded and length-first enumerations -/

/-- Prefix finite set `{enum 0, ..., enum n}` of an enumeration `enum : ℕ → FreeGroup α`. -/
def enumPrefixFinset (enum : ℕ → FreeGroup α) (n : ℕ) : Finset (FreeGroup α) :=
  (Finset.range (n + 1)).image enum

/-- Definitional unfolding of `PaperLib.FreeGroup.enumPrefixFinset`. -/
theorem enumPrefixFinset_def (enum : ℕ → FreeGroup α) (n : ℕ) :
    enumPrefixFinset enum n = (Finset.range (n + 1)).image enum := by
  rw [enumPrefixFinset]

/-- Membership characterization for `PaperLib.FreeGroup.enumPrefixFinset`. -/
@[grind =]
theorem mem_enumPrefixFinset_iff {enum : ℕ → FreeGroup α} {n : ℕ} {x : FreeGroup α} :
    x ∈ enumPrefixFinset enum n ↔ ∃ i ≤ n, enum i = x := by
  simp [enumPrefixFinset]

/-- If `i ≤ n`, then `enum i` belongs to `enumPrefixFinset enum n`. -/
theorem mem_enumPrefixFinset_of_le {enum : ℕ → FreeGroup α} {i n : ℕ} (hi : i ≤ n) :
    enum i ∈ enumPrefixFinset enum n :=
  mem_enumPrefixFinset_iff.mpr ⟨i, hi, rfl⟩

/-- `enum n` always belongs to `enumPrefixFinset enum n`. -/
theorem enum_mem_enumPrefixFinset (enum : ℕ → FreeGroup α) (n : ℕ) :
    enum n ∈ enumPrefixFinset enum n :=
  mem_enumPrefixFinset_of_le le_rfl

/-- The `0`-th prefix finset of an enumeration is `{enum 0}`. -/
@[simp]
theorem enumPrefixFinset_zero (enum : ℕ → FreeGroup α) :
    enumPrefixFinset enum 0 = {enum 0} := by
  ext x
  simp [enumPrefixFinset]

/-- A grounded enumeration of `FreeGroup α`: a bijection `ℕ → FreeGroup α` starting at `1` such
that each `enum (n + 1)` lies in the exterior boundary of `{enum 0, ..., enum n}`. -/
def IsGroundedEnumeration (enum : ℕ → FreeGroup α) : Prop :=
  Function.Bijective enum ∧ enum 0 = 1 ∧
    ∀ n : ℕ, enum (n + 1) ∈ extBoundary (enumPrefixFinset enum n : Set (FreeGroup α))

/-- Definitional unfolding of `PaperLib.FreeGroup.IsGroundedEnumeration`. -/
theorem isGroundedEnumeration_def (enum : ℕ → FreeGroup α) :
    IsGroundedEnumeration enum =
      (Function.Bijective enum ∧ enum 0 = 1 ∧
        ∀ n : ℕ, enum (n + 1) ∈ extBoundary (enumPrefixFinset enum n : Set (FreeGroup α))) := by
  rw [IsGroundedEnumeration]

/-- A length-first enumeration of `FreeGroup α`: a bijection `ℕ → FreeGroup α` with non-decreasing
reduced-word length. -/
def IsLengthFirstEnumeration (enum : ℕ → FreeGroup α) : Prop :=
  Function.Bijective enum ∧ Monotone (fun n ↦ (enum n).norm)

/-- Definitional unfolding of `PaperLib.FreeGroup.IsLengthFirstEnumeration`. -/
theorem isLengthFirstEnumeration_def (enum : ℕ → FreeGroup α) :
    IsLengthFirstEnumeration enum =
      (Function.Bijective enum ∧ Monotone (fun n ↦ (enum n).norm)) := by
  rw [IsLengthFirstEnumeration]

/-- Every prefix `{enum 0, ..., enum n}` of a grounded enumeration is a grounded finite subset. -/
theorem IsGroundedEnumeration.isGrounded_prefix {enum : ℕ → FreeGroup α}
    (henum : IsGroundedEnumeration enum) (n : ℕ) :
    IsGrounded (enumPrefixFinset enum n) := by
  induction n with
  | zero =>
    rw [enumPrefixFinset_zero, henum.2.1]
    exact isGrounded_singleton_one
  | succ m ih =>
    have hstep :
        enumPrefixFinset enum (m + 1) = insert (enum (m + 1)) (enumPrefixFinset enum m) := by
      ext x
      simp only [mem_enumPrefixFinset_iff, Finset.mem_insert]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.of_le_succ hi with him | rfl
        · exact Or.inr ⟨i, him, rfl⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨m + 1, le_rfl, rfl⟩
        · exact ⟨i, Nat.le_succ_of_le hi, rfl⟩
    rw [hstep]
    have hbnd := henum.2.2 m
    obtain ⟨s, ⟨hs_gen, hs_mem⟩, _⟩ := ih.existsUnique_enlargement_dir hbnd
    exact ih.insert_of_isEnlargement ⟨hs_gen, hbnd.1, hs_mem⟩

/-- Every length-first enumeration of `FreeGroup α` is a grounded enumeration. -/
theorem IsLengthFirstEnumeration.isGroundedEnumeration {enum : ℕ → FreeGroup α}
    (hlen : IsLengthFirstEnumeration enum) : IsGroundedEnumeration enum := by
  obtain ⟨hbij, hmono⟩ := hlen
  have h0 : enum 0 = 1 := by
    obtain ⟨k, hk⟩ := hbij.2 1
    have hle : (enum 0).norm ≤ (enum k).norm := hmono (Nat.zero_le k)
    simp only [hk, norm_one, Nat.le_zero] at hle
    exact toWord_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero hle)
  refine ⟨hbij, h0, fun n ↦ ?_⟩
  have hnot_mem : enum (n + 1) ∉ (enumPrefixFinset enum n : Set (FreeGroup α)) := by
    simp only [Finset.mem_coe, mem_enumPrefixFinset_iff]
    rintro ⟨i, hi, heq⟩
    have := hbij.1 heq
    omega
  have hne1 : enum (n + 1) ≠ 1 := by
    intro h1
    have := hbij.1 (h1.trans h0.symm)
    omega
  obtain ⟨_, w, _, hcw, hadj, _⟩ := exists_head_step_of_ne_one hne1
  obtain ⟨j, hj⟩ := hbij.2 w
  have hj_le : j ≤ n := by
    by_contra hgt
    replace hgt := Nat.lt_of_not_le hgt
    have hge : (enum (n + 1)).norm ≤ (enum j).norm := hmono hgt
    rw [hj] at hge
    have hsucc : (enum (n + 1)).norm = w.norm + 1 := by
      simpa [norm] using congrArg List.length hcw
    omega
  refine ⟨hnot_mem, w, ?_, hadj⟩
  simp only [Finset.mem_coe, mem_enumPrefixFinset_iff]
  exact ⟨j, hj_le, hj⟩

end LeftCayley

end FreeGroup

end PaperLib
