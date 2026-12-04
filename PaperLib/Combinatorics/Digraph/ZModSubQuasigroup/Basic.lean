/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet

/-!
# Modular Subtraction Quasigroups, Friendly Labellings, and Nonisolated Subdigraphs

General algebraic and combinatorial infrastructure covering three foundations under standard Lean
axioms:

1. **Finite quasigroups and modular subtraction quasigroups**:
   every binary operation on a two-element finite type with surjective left and right translations
   is commutative (`PaperLib.Quasigroup.comm_of_card_eq_two_of_surj`,
   `PaperLib.Quasigroup.comm_of_card_eq_two`); the modular subtraction quasigroup
   `PaperLib.Quasigroup.ZModSubQuasigroup k` (`a * b = b - a` on `ZMod k`) is noncommutative if
   and only if `3 ≤ k` and satisfies `a * b = b * a ↔ a = b` if and only if `Odd k` (witnessed
   at `k = 3` and separated at `(0, 2)` for `k = 4`).
2. **Friendly labellings and binary complementation**:
   label multiplicity `PaperLib.Function.labelCount`, balanced/friendly labellings
   `PaperLib.Function.IsFriendly`, binary complementation `PaperLib.Function.complFin2`,
   equivalence invariance, integer-difference characterizations, and `Fin 2` cardinality bounds.
3. **Nonisolated subdigraphs, support-graph transport, and orientation lifting**:
   bridges to canonical `Digraph.nonIsolatedSet` / `Digraph.IsIsolatedVertex`, induced
   `PaperLib.Digraph.nonIsolatedSubdigraph`, `PaperLib.Digraph.HasNoIsolatedVertices`,
   canonical support-graph isomorphisms and finite-edge invariance on Mathlib's
   `G.induce G.support`, `PaperLib.Digraph.liftFromNonIsolated`, isomorphism and reversal
   transport, orientation preservation, and arc/edge count invariance.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Quasigroup.ZModSubQuasigroup`, `PaperLib.Quasigroup.ZModSubQuasigroup.equivZMod`,
  `PaperLib.Quasigroup.ZModSubQuasigroup.instQuasigroup`: modular subtraction quasigroup on
  `ZMod k` with `a * b = b - a`.
- `PaperLib.Function.labelCount`, `PaperLib.Function.IsFriendly`, `PaperLib.Function.complFin2`:
  fiber label counts, friendly (balanced) labellings, and binary complementation.
- `PaperLib.Digraph.nonIsolatedSubdigraph`, `PaperLib.Digraph.HasNoIsolatedVertices`,
  `PaperLib.Digraph.liftFromNonIsolated`: induced nonisolated subdigraph, nonisolation predicate,
  and orientation lifting from `G.support`.

## Main results

- `PaperLib.Quasigroup.comm_of_card_eq_two_of_surj`, `PaperLib.Quasigroup.comm_of_card_eq_two`:
  commutativity of every two-element finite quasigroup.
- `PaperLib.Quasigroup.ZModSubQuasigroup.mul_comm_iff`,
  `PaperLib.Quasigroup.ZModSubQuasigroup.not_comm_iff`,
  `PaperLib.Quasigroup.ZModSubQuasigroup.mul_comm_iff_eq_iff`,
  `PaperLib.Quasigroup.ZModSubQuasigroup.mul_comm_iff_eq_three`,
  `PaperLib.Quasigroup.ZModSubQuasigroup.zero_ne_two_four`,
  `PaperLib.Quasigroup.ZModSubQuasigroup.mul_comm_zero_two_four`,
  `PaperLib.Quasigroup.ZModSubQuasigroup.exists_ne_mul_comm_four`: exact commutativity and
  diagonal-commutativity criteria for `ZModSubQuasigroup k`.
- `PaperLib.Function.sum_labelCount_eq_card`, `PaperLib.Function.isFriendly_iff_int`,
  `PaperLib.Function.isFriendly_fin2_iff`,
  `PaperLib.Function.isFriendly_fin2_iff_card_div_two_le_and_le`,
  `PaperLib.Function.isFriendly_complFin2_iff`: fiber sum identity, integer-difference and binary
  characterizations, and invariance under binary complementation.
- `PaperLib.Digraph.mem_nonIsolatedSet_iff_exists_adj`,
  `PaperLib.Digraph.HasNoIsolatedVertices.isoNonIsolatedSubdigraph`,
  `PaperLib.Digraph.Iso.nonIsolatedSubdigraph`, `PaperLib.Digraph.arcCount_nonIsolatedSubdigraph`,
  `PaperLib.Digraph.isOrientationOf_liftFromNonIsolated`: nonisolated vertex characterization,
  isomorphism transport, arc-count invariance, and orientation lifting.
- `PaperLib.SimpleGraph.hasNoIsolatedVertices_iff_support_eq_univ`,
  `PaperLib.SimpleGraph.HasNoIsolatedVertices.isoInduceSupport`,
  `PaperLib.SimpleGraph.Iso.induceSupport`,
  `PaperLib.SimpleGraph.card_edgeFinset_induce_support_of_fintype_edgeSet`:
  support characterization, support-graph isomorphism transport, and edge-count invariance on
  `G.induce G.support`.

## References

* [B. Bollobás, *Combinatorics: Set Systems, Hypergraphs, Families of Vectors, and Combinatorial
  Probability*][bollobas1986] (1986), Cambridge University Press, Ch. 1–2, ISBN 0521330599.
* [P. M. Cohn, *Basic algebra. Groups, rings and fields*][cohn_2003] (2003), London: Springer, Ch.
  2–3, ISBN 1-85233-587-4, Zbl 1003.00001.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Ch. 1 & Ch.
  10, doi:10.1007/978-3-662-70107-2.

## Tags

quasigroup, modular arithmetic, friendly labelling, digraph, simple graph, isolated vertices
-/

public section

open Finset Function Relation Digraph SimpleGraph

namespace PaperLib

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by omega

/-! ### Section 1: Quasigroups and Modular Subtraction Quasigroups -/

namespace Quasigroup

/-- Every binary operation on a two-element finite type with surjective left and right
translations is commutative. -/
theorem comm_of_card_eq_two_of_surj {Q : Type*} [Fintype Q] (hcard : Fintype.card Q = 2)
    (op : Q → Q → Q) (hsurj : ∀ a b : Q, (∃ x : Q, op a x = b) ∧ (∃ y : Q, op y a = b))
    (a b : Q) : op a b = op b a := by
  classical
  by_cases hab : a = b
  · rw [hab]
  · have huniv : ({a, b} : Finset Q) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hab, hcard])
    have hmem : ∀ z : Q, z = a ∨ z = b := fun z ↦ by
      have hz : z ∈ ({a, b} : Finset Q) := by rw [huniv]; exact Finset.mem_univ z
      simpa [Finset.mem_insert, Finset.mem_singleton] using hz
    by_cases haa : op a a = a
    · obtain ⟨⟨d, had⟩, ⟨c, hca⟩⟩ := hsurj a b
      have hd : d = b :=
        (hmem d).resolve_left fun hd0 ↦ hab (by subst hd0; exact haa.symm.trans had)
      have hc : c = b :=
        (hmem c).resolve_left fun hc0 ↦ hab (by subst hc0; exact haa.symm.trans hca)
      calc op a b = op a d := by rw [hd]
        _ = b := had
        _ = op c a := hca.symm
        _ = op b a := by rw [hc]
    · obtain ⟨⟨x, hax⟩, ⟨y, hya⟩⟩ := hsurj a a
      have hx : x = b := (hmem x).resolve_left fun hx0 ↦ haa (by subst hx0; exact hax)
      have hy : y = b := (hmem y).resolve_left fun hy0 ↦ haa (by subst hy0; exact hya)
      calc op a b = op a x := by rw [hx]
        _ = a := hax
        _ = op y a := hya.symm
        _ = op b a := by rw [hy]

/-- Every two-element finite quasigroup is commutative. -/
theorem comm_of_card_eq_two {Q : Type*} [Fintype Q] [_root_.Quasigroup Q]
    (hcard : Fintype.card Q = 2) (a b : Q) : a * b = b * a :=
  comm_of_card_eq_two_of_surj hcard (· * ·)
    (fun x y ↦ ⟨⟨_root_.Quasigroup.ldiv x y, _root_.Quasigroup.mul_ldiv_cancel x y⟩,
      ⟨_root_.Quasigroup.rdiv y x, _root_.Quasigroup.rdiv_mul_cancel y x⟩⟩) a b

/-- The modular subtraction quasigroup on `ZMod k`, with multiplication `a * b = b - a`. -/
@[ext] structure ZModSubQuasigroup (k : ℕ) where
  /-- Underlying residue class in `ZMod k`. -/
  val : ZMod k

namespace ZModSubQuasigroup

/-- Canonical inhabited instance on `ZModSubQuasigroup k`, witnessed by `⟨0⟩`. -/
instance instInhabited (k : ℕ) : Inhabited (ZModSubQuasigroup k) := ⟨⟨0⟩⟩

/-- Decidable equality for `ZModSubQuasigroup k`. -/
instance instDecidableEq (k : ℕ) : DecidableEq (ZModSubQuasigroup k) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ZModSubQuasigroup.ext_iff.symm

/-- Equivalence between `ZModSubQuasigroup k` and `ZMod k`. -/
@[expose] def equivZMod (k : ℕ) : ZModSubQuasigroup k ≃ ZMod k :=
  ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Evaluation of `PaperLib.Quasigroup.ZModSubQuasigroup.equivZMod` returns the underlying
residue class. -/
@[simp, grind =] theorem equivZMod_apply {k : ℕ} (a : ZModSubQuasigroup k) :
    equivZMod k a = a.val := rfl

/-- Inverse of `PaperLib.Quasigroup.ZModSubQuasigroup.equivZMod` wraps a residue class in
`ZMod k`. -/
@[simp, grind =] theorem equivZMod_symm_apply {k : ℕ} (x : ZMod k) :
    (equivZMod k).symm x = ⟨x⟩ := rfl

/-- Finite type structure on `ZModSubQuasigroup k` when `k ≠ 0`. -/
instance instFintype (k : ℕ) [NeZero k] : Fintype (ZModSubQuasigroup k) :=
  Fintype.ofEquiv (ZMod k) (equivZMod k).symm

/-- The cardinality of `ZModSubQuasigroup k` is `k` when `k ≠ 0`. -/
@[simp] theorem card (k : ℕ) [NeZero k] : Fintype.card (ZModSubQuasigroup k) = k := by
  rw [Fintype.card_congr (equivZMod k), ZMod.card]

/-- Quasigroup structure on `ZModSubQuasigroup k` with `a * b = b - a`. -/
instance instQuasigroup (k : ℕ) : _root_.Quasigroup (ZModSubQuasigroup k) where
  mul a b := ⟨b.val - a.val⟩
  ldiv a b := ⟨b.val + a.val⟩
  rdiv a b := ⟨b.val - a.val⟩
  mul_ldiv_cancel a b := ZModSubQuasigroup.ext (add_sub_cancel_right b.val a.val)
  ldiv_mul_cancel a b := ZModSubQuasigroup.ext (sub_add_cancel b.val a.val)
  rdiv_mul_cancel a b := ZModSubQuasigroup.ext (sub_sub_cancel b.val a.val)
  mul_rdiv_cancel a b := ZModSubQuasigroup.ext (sub_sub_cancel b.val a.val)

/-- Underlying residue class of a product in `ZModSubQuasigroup k`. -/
@[simp, grind =] theorem mul_val {k : ℕ} (a b : ZModSubQuasigroup k) :
    (a * b).val = b.val - a.val := rfl

/-- Underlying residue class of a left division in `ZModSubQuasigroup k`. -/
@[simp, grind =] theorem ldiv_val {k : ℕ} (a b : ZModSubQuasigroup k) :
    (_root_.Quasigroup.ldiv a b).val = b.val + a.val := rfl

/-- Underlying residue class of a right division in `ZModSubQuasigroup k`. -/
@[simp, grind =] theorem rdiv_val {k : ℕ} (a b : ZModSubQuasigroup k) :
    (_root_.Quasigroup.rdiv a b).val = b.val - a.val := rfl

/-- Two elements of `ZModSubQuasigroup k` commute iff `2 * (b.val - a.val) = 0`. -/
theorem mul_comm_iff {k : ℕ} (a b : ZModSubQuasigroup k) :
    a * b = b * a ↔ (2 : ZMod k) * (b.val - a.val) = 0 := by
  rw [ZModSubQuasigroup.ext_iff, mul_val, mul_val, two_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa [neg_sub] using eq_neg_of_add_eq_zero_left h⟩
  calc b.val - a.val + (b.val - a.val) = a.val - b.val + (b.val - a.val) := by rw [h]
    _ = 0 := by abel

/-- `ZModSubQuasigroup k` (for `k ≠ 0`) is noncommutative if and only if `3 ≤ k`. -/
theorem not_comm_iff {k : ℕ} [NeZero k] :
    (∃ a b : ZModSubQuasigroup k, a * b ≠ b * a) ↔ 3 ≤ k := by
  refine ⟨fun ⟨a, b, hne⟩ ↦ ?_, fun hk ↦ ⟨⟨0⟩, ⟨1⟩, fun heq ↦ ?_⟩⟩
  · by_contra hk
    have hk0 : k ≠ 0 := NeZero.ne k
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · exact hne (ZModSubQuasigroup.ext (Subsingleton.elim _ _))
    · exact hne (comm_of_card_eq_two (card 2) a b)
  · rw [mul_comm_iff] at heq
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 k).mp (by simpa using heq))
    omega

/-- In `ZModSubQuasigroup k` (`k ≠ 0`), elements commute exclusively on the diagonal iff
`Odd k`. -/
theorem mul_comm_iff_eq_iff {k : ℕ} [NeZero k] :
    (∀ a b : ZModSubQuasigroup k, a * b = b * a ↔ a = b) ↔ Odd k := by
  refine ⟨fun h ↦ ?_, fun hodd a b ↦ ⟨fun hcomm ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
  · by_contra hnotodd
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnotodd
    have hk0 : k ≠ 0 := NeZero.ne k
    have hmpos : 0 < m := by omega
    have hcomm : (⟨0⟩ : ZModSubQuasigroup k) * ⟨(m : ZMod k)⟩ = ⟨(m : ZMod k)⟩ * ⟨0⟩ := by
      rw [mul_comm_iff]
      simp only [sub_zero]
      have h2m : ((2 * m : ℕ) : ZMod k) = 0 := by
        rw [← two_mul m] at hm
        rw [← hm, ZMod.natCast_self]
      simpa [Nat.cast_mul] using h2m
    have hm0 : (m : ZMod k) = 0 := (ZModSubQuasigroup.ext_iff.mp ((h _ _).mp hcomm)).symm
    have hle := Nat.le_of_dvd hmpos ((ZMod.natCast_eq_zero_iff m k).mp hm0)
    omega
  · rw [mul_comm_iff] at hcomm
    have hu : IsUnit (2 : ZMod k) := by
      simpa using (ZMod.isUnit_iff_coprime 2 k).mpr (Nat.coprime_two_left.mpr hodd)
    exact ZModSubQuasigroup.ext (sub_eq_zero.mp (hu.mul_right_eq_zero.mp hcomm)).symm

/-- In `ZModSubQuasigroup 3`, two elements commute if and only if they are equal. -/
theorem mul_comm_iff_eq_three (a b : ZModSubQuasigroup 3) : a * b = b * a ↔ a = b :=
  mul_comm_iff_eq_iff.mpr (by decide) a b

/-- The elements `⟨0⟩` and `⟨2⟩` in `ZModSubQuasigroup 4` are distinct. -/
theorem zero_ne_two_four : (⟨0⟩ : ZModSubQuasigroup 4) ≠ ⟨2⟩ := by decide

/-- In `ZModSubQuasigroup 4`, `⟨0⟩ * ⟨2⟩ = ⟨2⟩ * ⟨0⟩`. -/
theorem mul_comm_zero_two_four :
    (⟨0⟩ : ZModSubQuasigroup 4) * ⟨2⟩ = ⟨2⟩ * ⟨0⟩ := by decide

/-- In `ZModSubQuasigroup 4`, distinct elements can commute (witnessed by `⟨0⟩` and `⟨2⟩`). -/
theorem exists_ne_mul_comm_four : ∃ a b : ZModSubQuasigroup 4, a ≠ b ∧ a * b = b * a :=
  ⟨⟨0⟩, ⟨2⟩, zero_ne_two_four, mul_comm_zero_two_four⟩

end ZModSubQuasigroup
end Quasigroup

/-! ### Section 2: Friendly Labellings and Binary Complementation -/

namespace Function
section
variable {X Y L M : Type*} [Fintype X] [Fintype Y] [DecidableEq L] [DecidableEq M]

/-- The number of elements of `X` mapped to label `c : L` by `f : X → L`. -/
@[expose] def labelCount (f : X → L) (c : L) : ℕ := (Finset.univ.filter fun x ↦ f x = c).card

/-- The label count of any label `c : L` is bounded above by `Fintype.card X`. -/
theorem labelCount_le_card (f : X → L) (c : L) : labelCount f c ≤ Fintype.card X :=
  Finset.card_filter_le _ _

/-- `labelCount f c = 0` if and only if no element of `X` is mapped to `c`. -/
theorem labelCount_eq_zero_iff {f : X → L} {c : L} :
    labelCount f c = 0 ↔ ∀ x : X, f x ≠ c := by
  simp [labelCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- `0 < labelCount f c` if and only if some element of `X` is mapped to `c`. -/
theorem labelCount_pos_iff {f : X → L} {c : L} :
    0 < labelCount f c ↔ ∃ x : X, f x = c := by
  simp [labelCount, Finset.card_pos, Finset.Nonempty]

/-- Summing `labelCount f c` over all labels `c : L` recovers `Fintype.card X`. -/
theorem sum_labelCount_eq_card [Fintype L] (f : X → L) :
    ∑ c : L, labelCount f c = Fintype.card X := by
  simp only [labelCount]
  simpa using (Finset.card_eq_sum_card_fiberwise (f := f) (s := (Finset.univ : Finset X))
    (t := (Finset.univ : Finset L)) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- For `f : X → Fin 2`, the counts of `0` and `1` sum to `Fintype.card X`. -/
theorem labelCount_fin2_add (f : X → Fin 2) : labelCount f 0 + labelCount f 1 = Fintype.card X := by
  simpa [Fin.sum_univ_two] using sum_labelCount_eq_card f

/-- Precomposing a labelling with a domain equivalence preserves label counts. -/
@[simp] theorem labelCount_comp_equiv (e : X ≃ Y) (f : Y → L) (c : L) :
    labelCount (f ∘ e) c = labelCount f c := by
  simp only [labelCount]
  exact Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ by simpa using hx)
    (fun _ _ _ _ h ↦ e.injective h) (fun y hy ↦ ⟨e.symm y, by simpa using hy, by simp⟩)

/-- Postcomposing a labelling with a codomain equivalence preserves label counts. -/
@[simp] theorem labelCount_equiv_comp (f : X → L) (e : L ≃ M) (c : L) :
    labelCount (e ∘ f) (e c) = labelCount f c := by
  simp only [labelCount, _root_.Function.comp_apply, e.injective.eq_iff]

/-- A labelling `f : X → L` is friendly if every pair of label counts differs by at most `1`. -/
def IsFriendly (f : X → L) : Prop := ∀ i j : L, labelCount f i ≤ labelCount f j + 1

/-- Characterization of `PaperLib.Function.IsFriendly` via pairwise label-count inequalities. -/
@[grind =] theorem isFriendly_iff {f : X → L} :
    IsFriendly f ↔ ∀ i j : L, labelCount f i ≤ labelCount f j + 1 := .rfl

/-- Characterization of `PaperLib.Function.IsFriendly` by integer differences in `[-1, 1]`. -/
theorem isFriendly_iff_int {f : X → L} :
    IsFriendly f ↔
      ∀ i j : L, (-1 : ℤ) ≤ (labelCount f i : ℤ) - (labelCount f j : ℤ) ∧
        (labelCount f i : ℤ) - (labelCount f j : ℤ) ≤ 1 := by
  rw [isFriendly_iff]
  exact ⟨fun h i j ↦ by have := h i j; have := h j i; omega,
    fun h i j ↦ by have := (h i j).2; omega⟩

/-- Precomposing with a domain equivalence preserves and reflects friendliness. -/
@[simp] theorem isFriendly_comp_equiv_iff (e : X ≃ Y) (f : Y → L) :
    IsFriendly (f ∘ e) ↔ IsFriendly f := by simp only [isFriendly_iff, labelCount_comp_equiv]

/-- Postcomposing with a codomain equivalence preserves and reflects friendliness. -/
@[simp] theorem isFriendly_equiv_comp_iff (f : X → L) (e : L ≃ M) :
    IsFriendly (e ∘ f) ↔ IsFriendly f := by
  simp only [isFriendly_iff]
  refine ⟨fun h i j ↦ by simpa [labelCount_equiv_comp] using h (e i) (e j), fun h i j ↦ ?_⟩
  rw [← e.apply_symm_apply i, ← e.apply_symm_apply j, labelCount_equiv_comp, labelCount_equiv_comp]
  exact h (e.symm i) (e.symm j)

/-- A `{0, 1}`-labelling is friendly iff its `0`- and `1`-counts differ by at most `1`. -/
theorem isFriendly_fin2_iff {f : X → Fin 2} :
    IsFriendly f ↔ labelCount f 0 ≤ labelCount f 1 + 1 ∧ labelCount f 1 ≤ labelCount f 0 + 1 := by
  rw [isFriendly_iff]
  refine ⟨fun h ↦ ⟨h 0 1, h 1 0⟩, fun ⟨h01, h10⟩ i j ↦ ?_⟩
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one j with rfl | rfl <;> omega

/-- On an even-cardinality domain, a friendly `{0, 1}`-labelling assigns each label half the
elements. -/
theorem IsFriendly.labelCount_fin2_eq_div_two_of_even {f : X → Fin 2} (hf : IsFriendly f)
    (heven : Even (Fintype.card X)) (c : Fin 2) : labelCount f c = Fintype.card X / 2 := by
  obtain ⟨h01, h10⟩ := isFriendly_fin2_iff.mp hf
  have := labelCount_fin2_add f
  obtain ⟨k, hk⟩ := heven
  rcases fin2_eq_zero_or_one c with rfl | rfl <;> omega

/-- Every friendly `{0, 1}`-labelling assigns each label at most `(Fintype.card X + 1) / 2` times.
-/
theorem IsFriendly.labelCount_fin2_le {f : X → Fin 2} (hf : IsFriendly f) (c : Fin 2) :
    labelCount f c ≤ (Fintype.card X + 1) / 2 := by
  obtain ⟨h01, h10⟩ := isFriendly_fin2_iff.mp hf
  have := labelCount_fin2_add f
  rcases fin2_eq_zero_or_one c with rfl | rfl <;> omega

/-- Every friendly `{0, 1}`-labelling assigns each label at least `Fintype.card X / 2` times. -/
theorem IsFriendly.card_div_two_le_labelCount_fin2 {f : X → Fin 2} (hf : IsFriendly f) (c : Fin 2) :
    Fintype.card X / 2 ≤ labelCount f c := by
  obtain ⟨h01, h10⟩ := isFriendly_fin2_iff.mp hf
  have := labelCount_fin2_add f
  rcases fin2_eq_zero_or_one c with rfl | rfl <;> omega

/-- A `{0, 1}`-labelling is friendly iff `labelCount f 0` lies in
`[Fintype.card X / 2, (Fintype.card X + 1) / 2]`. -/
theorem isFriendly_fin2_iff_card_div_two_le_and_le {f : X → Fin 2} :
    IsFriendly f ↔
      Fintype.card X / 2 ≤ labelCount f 0 ∧ labelCount f 0 ≤ (Fintype.card X + 1) / 2 := by
  rw [isFriendly_fin2_iff]
  have := labelCount_fin2_add f
  omega

-- Non-vacuity and separating witnesses for `PaperLib.Function.IsFriendly` on `Fin 2` / `Fin 3`.
private theorem exists_isFriendly_fin2_witness : ∃ f : Fin 2 → Fin 2, IsFriendly f :=
  ⟨id, by rw [isFriendly_fin2_iff, labelCount, labelCount]; decide⟩

private theorem exists_not_isFriendly_fin2_witness : ∃ f : Fin 3 → Fin 2, ¬ IsFriendly f :=
  ⟨fun _ ↦ 0, by rw [isFriendly_fin2_iff, labelCount, labelCount]; decide⟩

example : (∃ f : Fin 2 → Fin 2, IsFriendly f) ∧ (∃ f : Fin 3 → Fin 2, ¬ IsFriendly f) :=
  ⟨exists_isFriendly_fin2_witness, exists_not_isFriendly_fin2_witness⟩

end

section
variable {X : Type*}

/-- The complementary `{0, 1}`-labelling `x ↦ 1 - f x`, swapping `0` and `1` in `Fin 2`. -/
@[expose] def complFin2 (f : X → Fin 2) : X → Fin 2 := fun x ↦ 1 - f x

/-- Pointwise evaluation of `PaperLib.Function.complFin2`. -/
@[grind =] theorem complFin2_apply (f : X → Fin 2) (x : X) : complFin2 f x = 1 - f x := rfl

/-- Binary complementation `PaperLib.Function.complFin2` is involutive. -/
@[simp, grind =] theorem complFin2_complFin2 (f : X → Fin 2) : complFin2 (complFin2 f) = f := by
  funext x
  simp only [complFin2_apply]
  rcases fin2_eq_zero_or_one (f x) with h | h <;> rw [h] <;> decide

/-- `PaperLib.Function.complFin2` is an involution on `X → Fin 2`. -/
theorem complFin2_involutive : _root_.Function.Involutive (complFin2 (X := X)) :=
  complFin2_complFin2

/-- `PaperLib.Function.complFin2` is injective on `X → Fin 2`. -/
theorem complFin2_injective : _root_.Function.Injective (complFin2 (X := X)) :=
  complFin2_involutive.injective

/-- `complFin2 f x = 0` holds iff `f x = 1`. -/
@[simp] theorem complFin2_eq_zero_iff (f : X → Fin 2) (x : X) : complFin2 f x = 0 ↔ f x = 1 := by
  rw [complFin2_apply]
  rcases fin2_eq_zero_or_one (f x) with h | h <;> rw [h] <;> decide

/-- `complFin2 f x = 1` holds iff `f x = 0`. -/
@[simp] theorem complFin2_eq_one_iff (f : X → Fin 2) (x : X) : complFin2 f x = 1 ↔ f x = 0 := by
  rw [complFin2_apply]
  rcases fin2_eq_zero_or_one (f x) with h | h <;> rw [h] <;> decide

/-- The `0`-count of `complFin2 f` equals the `1`-count of `f`. -/
@[simp] theorem labelCount_complFin2_zero [Fintype X] (f : X → Fin 2) :
    labelCount (complFin2 f) 0 = labelCount f 1 := by
  simp only [labelCount, complFin2_eq_zero_iff]

/-- The `1`-count of `complFin2 f` equals the `0`-count of `f`. -/
@[simp] theorem labelCount_complFin2_one [Fintype X] (f : X → Fin 2) :
    labelCount (complFin2 f) 1 = labelCount f 0 := by
  simp only [labelCount, complFin2_eq_one_iff]

/-- Complementation of `{0, 1}`-labellings preserves and reflects friendliness. -/
@[simp] theorem isFriendly_complFin2_iff [Fintype X] (f : X → Fin 2) :
    IsFriendly (complFin2 f) ↔ IsFriendly f := by
  simp only [isFriendly_fin2_iff, labelCount_complFin2_zero, labelCount_complFin2_one, and_comm]

end
end Function

/-! ### Section 3: Nonisolated Subdigraphs, Support Graphs, and Orientation Lifting -/

namespace Digraph
section
variable {V W : Type*}

/-- Membership in `D.nonIsolatedSet` holds iff `v` is incident with at least one arc. -/
theorem mem_nonIsolatedSet_iff_exists_adj {D : _root_.Digraph V} {v : V} :
    v ∈ D.nonIsolatedSet ↔ ∃ u : V, D.Adj v u ∨ D.Adj u v := by
  simp only [mem_nonIsolatedSet_iff, isIsolatedVertex_iff, not_forall, not_and_or, not_not]

/-- Arc reversal preserves the canonical set of nonisolated vertices `D.nonIsolatedSet`. -/
@[simp] theorem nonIsolatedSet_reverse (D : _root_.Digraph V) :
    D.reverse.nonIsolatedSet = D.nonIsolatedSet := by
  ext v
  rw [mem_nonIsolatedSet_iff_exists_adj, mem_nonIsolatedSet_iff_exists_adj]
  simp [or_comm]

/-- The subdigraph of `D` induced by its canonical nonisolated vertex set `D.nonIsolatedSet`. -/
@[expose] def nonIsolatedSubdigraph (D : _root_.Digraph V) : _root_.Digraph D.nonIsolatedSet :=
  D.induce D.nonIsolatedSet

/-- Adjacency in `nonIsolatedSubdigraph D` agrees with adjacency in `D`. -/
@[simp, grind =] theorem nonIsolatedSubdigraph_adj (D : _root_.Digraph V)
    (u v : D.nonIsolatedSet) :
    (nonIsolatedSubdigraph D).Adj u v ↔ D.Adj u.1 v.1 := _root_.Digraph.induce_adj

/-- Decidability of adjacency on `nonIsolatedSubdigraph D` inherited from `D`. -/
instance instDecidableRelNonIsolatedSubdigraphAdj (D : _root_.Digraph V)
    [DecidableRel D.Adj] : DecidableRel (nonIsolatedSubdigraph D).Adj :=
  fun u v ↦ decidable_of_iff (D.Adj u.1 v.1) (nonIsolatedSubdigraph_adj D u v).symm

/-- A digraph has no isolated vertices if none of its vertices is isolated. -/
def HasNoIsolatedVertices (D : _root_.Digraph V) : Prop :=
  ∀ v : V, ¬ D.IsIsolatedVertex v

/-- Characterization of `PaperLib.Digraph.HasNoIsolatedVertices` via incident arcs. -/
@[grind =] theorem hasNoIsolatedVertices_iff {D : _root_.Digraph V} :
    HasNoIsolatedVertices D ↔ ∀ v : V, ∃ u : V, D.Adj v u ∨ D.Adj u v := by
  simp only [HasNoIsolatedVertices, isIsolatedVertex_iff, not_forall, not_and_or, not_not]

/-- A digraph with no isolated vertices has no isolated vertex at any `v : V`. -/
theorem HasNoIsolatedVertices.not_isIsolatedVertex {D : _root_.Digraph V}
    (h : HasNoIsolatedVertices D) (v : V) : ¬ D.IsIsolatedVertex v := h v

/-- `D` has no isolated vertices iff `D.nonIsolatedSet = Set.univ`. -/
theorem hasNoIsolatedVertices_iff_nonIsolatedSet_eq_univ {D : _root_.Digraph V} :
    HasNoIsolatedVertices D ↔ D.nonIsolatedSet = Set.univ := by
  simp [HasNoIsolatedVertices, Set.eq_univ_iff_forall]

/-- If `D` has no isolated vertices, then `D.nonIsolatedSet = Set.univ`. -/
theorem HasNoIsolatedVertices.nonIsolatedSet_eq_univ {D : _root_.Digraph V}
    (h : HasNoIsolatedVertices D) : D.nonIsolatedSet = Set.univ :=
  hasNoIsolatedVertices_iff_nonIsolatedSet_eq_univ.mp h

/-- The nonisolated subdigraph `nonIsolatedSubdigraph D` never has isolated vertices. -/
theorem nonIsolatedSubdigraph_hasNoIsolatedVertices (D : _root_.Digraph V) :
    HasNoIsolatedVertices (nonIsolatedSubdigraph D) := by
  rw [hasNoIsolatedVertices_iff]
  rintro ⟨v, hv⟩
  obtain ⟨u, huv⟩ := mem_nonIsolatedSet_iff_exists_adj.mp hv
  exact ⟨⟨u, mem_nonIsolatedSet_iff_exists_adj.mpr ⟨v, huv.symm⟩⟩,
    by simpa [nonIsolatedSubdigraph_adj] using huv⟩

/-- Canonical isomorphism `D ≃ nonIsolatedSubdigraph D` when `D` has no isolated vertices. -/
def HasNoIsolatedVertices.isoNonIsolatedSubdigraph {D : _root_.Digraph V}
    (h : HasNoIsolatedVertices D) : D.Iso (nonIsolatedSubdigraph D) :=
  ⟨⟨fun v ↦ ⟨v, h v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, nonIsolatedSubdigraph_adj D _ _⟩

/-- Underlying vertex of `HasNoIsolatedVertices.isoNonIsolatedSubdigraph h v`. -/
@[simp] theorem HasNoIsolatedVertices.isoNonIsolatedSubdigraph_apply {D : _root_.Digraph V}
    (h : HasNoIsolatedVertices D) (v : V) :
    (HasNoIsolatedVertices.isoNonIsolatedSubdigraph h v).1 = v := by
  unfold HasNoIsolatedVertices.isoNonIsolatedSubdigraph
  rfl

/-- Inverse of `HasNoIsolatedVertices.isoNonIsolatedSubdigraph` forgets the nonisolation proof. -/
@[simp] theorem HasNoIsolatedVertices.isoNonIsolatedSubdigraph_symm_apply {D : _root_.Digraph V}
    (h : HasNoIsolatedVertices D) (v : D.nonIsolatedSet) :
    (HasNoIsolatedVertices.isoNonIsolatedSubdigraph h).symm v = v.1 := by
  unfold HasNoIsolatedVertices.isoNonIsolatedSubdigraph
  rfl

/-- Any digraph isomorphism restricts to an isomorphism between nonisolated subdigraphs. -/
def Iso.nonIsolatedSubdigraph {D : _root_.Digraph V} {E : _root_.Digraph W} (φ : D.Iso E) :
    (nonIsolatedSubdigraph D).Iso (nonIsolatedSubdigraph E) where
  toFun v := ⟨φ v.1, mem_nonIsolatedSet_iff_exists_adj.mpr (by
    obtain ⟨u, h⟩ := mem_nonIsolatedSet_iff_exists_adj.mp v.2
    exact ⟨φ u, h.imp φ.map_rel_iff.mpr φ.map_rel_iff.mpr⟩)⟩
  invFun w := ⟨φ.symm w.1, mem_nonIsolatedSet_iff_exists_adj.mpr (by
    obtain ⟨u, h⟩ := mem_nonIsolatedSet_iff_exists_adj.mp w.2
    exact ⟨φ.symm u, h.imp φ.symm.map_rel_iff.mpr φ.symm.map_rel_iff.mpr⟩)⟩
  left_inv v := Subtype.ext (φ.symm_apply_apply v.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)
  map_rel_iff' := by simp [nonIsolatedSubdigraph_adj, φ.map_rel_iff]

/-- Underlying vertex of `Iso.nonIsolatedSubdigraph φ v`. -/
@[simp] theorem Iso.nonIsolatedSubdigraph_apply {D : _root_.Digraph V} {E : _root_.Digraph W}
    (φ : D.Iso E) (v : D.nonIsolatedSet) : (Iso.nonIsolatedSubdigraph φ v).1 = φ v.1 := by
  unfold Iso.nonIsolatedSubdigraph
  rfl

/-- Underlying vertex of `(Iso.nonIsolatedSubdigraph φ).symm w`. -/
@[simp] theorem Iso.nonIsolatedSubdigraph_symm_apply {D : _root_.Digraph V} {E : _root_.Digraph W}
    (φ : D.Iso E) (w : E.nonIsolatedSet) :
    ((Iso.nonIsolatedSubdigraph φ).symm w).1 = φ.symm w.1 := by
  unfold Iso.nonIsolatedSubdigraph
  rfl

/-- Reversing `nonIsolatedSubdigraph D` agrees with inducing `D.reverse` on
`D.nonIsolatedSet`. -/
theorem nonIsolatedSubdigraph_reverse (D : _root_.Digraph V) :
    (nonIsolatedSubdigraph D).reverse = D.reverse.induce D.nonIsolatedSet := by
  rw [nonIsolatedSubdigraph, reverse_induce]

/-- Canonical isomorphism `nonIsolatedSubdigraph D.reverse ≃ (nonIsolatedSubdigraph D).reverse`. -/
def nonIsolatedSubdigraphReverseIso (D : _root_.Digraph V) :
    (nonIsolatedSubdigraph D.reverse).Iso (nonIsolatedSubdigraph D).reverse :=
  ⟨⟨fun v ↦ ⟨v.1, (nonIsolatedSet_reverse D).subset v.2⟩,
    fun v ↦ ⟨v.1, (nonIsolatedSet_reverse D).symm.subset v.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, by simp [nonIsolatedSubdigraph_adj]⟩

/-- Underlying vertex of `nonIsolatedSubdigraphReverseIso D v`. -/
@[simp] theorem nonIsolatedSubdigraphReverseIso_apply (D : _root_.Digraph V)
    (v : D.reverse.nonIsolatedSet) :
    (nonIsolatedSubdigraphReverseIso D v).1 = v.1 := by
  unfold nonIsolatedSubdigraphReverseIso
  rfl

/-- Underlying vertex of `(nonIsolatedSubdigraphReverseIso D).symm v`. -/
@[simp] theorem nonIsolatedSubdigraphReverseIso_symm_apply (D : _root_.Digraph V)
    (v : D.nonIsolatedSet) : ((nonIsolatedSubdigraphReverseIso D).symm v).1 = v.1 := by
  unfold nonIsolatedSubdigraphReverseIso
  rfl

/-- Passing to `nonIsolatedSubdigraph D` preserves the total arc count. -/
@[simp] theorem arcCount_nonIsolatedSubdigraph [Fintype V] (D : _root_.Digraph V)
    [Fintype D.nonIsolatedSet] : (nonIsolatedSubdigraph D).arcCount = D.arcCount := by
  rw [arcCount_def, arcCount_def]
  let f : D.nonIsolatedSet × D.nonIsolatedSet → V × V := fun p ↦ (p.1.1, p.2.1)
  have hinj : _root_.Function.Injective f := fun _ _ h ↦
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  rw [← Set.ncard_image_of_injective _ hinj]
  congr 1
  ext ⟨u, v⟩
  refine ⟨fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hadj, hEq⟩ ↦ ?_, fun huv ↦ ?_⟩
  · simp only [f, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact (nonIsolatedSubdigraph_adj D _ _).mp hadj
  · exact ⟨(⟨u, mem_nonIsolatedSet_iff_exists_adj.mpr ⟨v, .inl huv⟩⟩,
        ⟨v, mem_nonIsolatedSet_iff_exists_adj.mpr ⟨u, .inr huv⟩⟩),
      (nonIsolatedSubdigraph_adj D _ _).mpr huv, rfl⟩

-- Non-vacuity and separating witnesses for `PaperLib.Digraph.HasNoIsolatedVertices`.
private theorem exists_hasNoIsolatedVertices_fin2_witness :
    ∃ D : _root_.Digraph (Fin 2), D.IsOriented ∧ HasNoIsolatedVertices D := by
  refine ⟨⟨fun u v ↦ u = 0 ∧ v = 1⟩, ?_, fun v hiso ↦ ?_⟩
  · intro u v ⟨_, hv1⟩ ⟨hv0, _⟩
    exact absurd (hv0.symm.trans hv1) (by decide)
  · rcases fin2_eq_zero_or_one v with rfl | rfl
    · exact (hiso 1).1 ⟨rfl, rfl⟩
    · exact (hiso 0).2 ⟨rfl, rfl⟩

private theorem exists_not_hasNoIsolatedVertices_fin3_witness :
    ∃ D : _root_.Digraph (Fin 3), D.IsOriented ∧ ¬ HasNoIsolatedVertices D := by
  refine ⟨⟨fun u v ↦ u = 0 ∧ v = 1⟩, ?_, fun h ↦ ?_⟩
  · intro u v ⟨_, hv1⟩ ⟨hv0, _⟩
    exact absurd (hv0.symm.trans hv1) (by decide)
  · exact h 2 fun u ↦ ⟨fun ⟨h2, _⟩ ↦ absurd h2 (by decide), fun ⟨_, h2⟩ ↦ absurd h2 (by decide)⟩

example :
    (∃ D : _root_.Digraph (Fin 2), D.IsOriented ∧ HasNoIsolatedVertices D) ∧
    (∃ D : _root_.Digraph (Fin 3), D.IsOriented ∧ ¬ HasNoIsolatedVertices D) :=
  ⟨exists_hasNoIsolatedVertices_fin2_witness, exists_not_hasNoIsolatedVertices_fin3_witness⟩

end
end Digraph

namespace SimpleGraph
section
variable {V W : Type*}

/-- `G` has no isolated vertices iff its support equals `Set.univ`. -/
theorem hasNoIsolatedVertices_iff_support_eq_univ {G : _root_.SimpleGraph V} :
    G.HasNoIsolatedVertices ↔ G.support = Set.univ := by
  simp [hasNoIsolatedVertices_iff, Set.eq_univ_iff_forall, _root_.SimpleGraph.mem_support]

/-- Canonical isomorphism `G ≃g G.induce G.support` when `G` has no isolated vertices. -/
def HasNoIsolatedVertices.isoInduceSupport {G : _root_.SimpleGraph V}
    (h : G.HasNoIsolatedVertices) : G ≃g G.induce G.support :=
  ⟨⟨fun v ↦ ⟨v, h v⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, .rfl⟩

/-- Underlying vertex of `HasNoIsolatedVertices.isoInduceSupport h v`. -/
@[simp] theorem HasNoIsolatedVertices.isoInduceSupport_apply {G : _root_.SimpleGraph V}
    (h : G.HasNoIsolatedVertices) (v : V) :
    (HasNoIsolatedVertices.isoInduceSupport h v).1 = v := by
  unfold HasNoIsolatedVertices.isoInduceSupport
  rfl

/-- Inverse of `HasNoIsolatedVertices.isoInduceSupport` forgets the nonisolation proof. -/
@[simp] theorem HasNoIsolatedVertices.isoInduceSupport_symm_apply {G : _root_.SimpleGraph V}
    (h : G.HasNoIsolatedVertices) (v : G.support) :
    (HasNoIsolatedVertices.isoInduceSupport h).symm v = v.1 := by
  unfold HasNoIsolatedVertices.isoInduceSupport
  rfl

/-- Any simple-graph isomorphism `φ : G ≃g H` maps `G.support` bijectively onto `H.support`. -/
theorem Iso.bijOn_support {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (φ : G ≃g H) :
    Set.BijOn φ G.support H.support :=
  ⟨fun _ ⟨u, hu⟩ ↦ ⟨φ u, φ.map_rel_iff.mpr hu⟩, φ.injective.injOn,
    fun w ⟨u, hu⟩ ↦ ⟨φ.symm w, ⟨φ.symm u, φ.symm.map_rel_iff.mpr hu⟩, φ.apply_symm_apply w⟩⟩

/-- Any simple-graph isomorphism restricts to an isomorphism between induced support graphs. -/
def Iso.induceSupport {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (φ : G ≃g H) :
    G.induce G.support ≃g H.induce H.support :=
  φ.induce (Iso.bijOn_support φ)

/-- Underlying vertex of `Iso.induceSupport φ v`. -/
@[simp] theorem Iso.induceSupport_apply {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (φ : G ≃g H) (v : G.support) :
    (Iso.induceSupport φ v).1 = φ v.1 := by
  unfold Iso.induceSupport
  rfl

/-- Underlying vertex of `(Iso.induceSupport φ).symm w`. -/
@[simp] theorem Iso.induceSupport_symm_apply {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (φ : G ≃g H) (w : H.support) :
    ((Iso.induceSupport φ).symm w).1 = φ.symm w.1 := by
  unfold Iso.induceSupport
  rfl

/-- Passing to `G.induce G.support` preserves the number of undirected edges whenever both edge
sets are finite (without requiring `Fintype V` or `DecidableRel G.Adj`). -/
theorem card_edgeFinset_induce_support_of_fintype_edgeSet (G : _root_.SimpleGraph V)
    [Fintype (G.induce G.support).edgeSet] [Fintype G.edgeSet] :
    #(G.induce G.support).edgeFinset = #G.edgeFinset := by
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    rw [_root_.SimpleGraph.mem_edgeFinset] at he ⊢
    induction e with | h u v =>
      simpa using (_root_.SimpleGraph.induce_adj (G := G) (s := G.support)).mp he
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    rw [_root_.SimpleGraph.mem_edgeFinset] at he
    induction e with | h u v =>
      have huv : G.Adj u v := he
      refine ⟨s(⟨u, ⟨v, huv⟩⟩, ⟨v, ⟨u, huv.symm⟩⟩), ?_, by simp⟩
      rw [_root_.SimpleGraph.mem_edgeFinset, _root_.SimpleGraph.mem_edgeSet]
      exact (_root_.SimpleGraph.induce_adj (G := G) (s := G.support)).mpr huv

scoped[PaperLib] attribute [simp]
  PaperLib.SimpleGraph.card_edgeFinset_induce_support_of_fintype_edgeSet

end
end SimpleGraph

namespace Digraph
section
variable {V : Type*}

/-- An orientation of a simple graph `G` has the same nonisolated vertices as `G.support`. -/
theorem IsOrientationOf.nonIsolatedSet_eq {D : _root_.Digraph V} {G : _root_.SimpleGraph V}
    (h : D.IsOrientationOf G) : D.nonIsolatedSet = G.support := by
  ext v
  simp only [mem_nonIsolatedSet_iff_exists_adj, _root_.SimpleGraph.mem_support]
  exact ⟨fun ⟨u, hor⟩ ↦ ⟨u, hor.elim h.adj_of_adj fun hvu ↦ (h.adj_of_adj hvu).symm⟩,
    fun ⟨u, huv⟩ ↦ ⟨u, h.adj_or_adj_of_adj huv⟩⟩

/-- An orientation of `G` has no isolated vertices iff `G` has no isolated vertices. -/
theorem IsOrientationOf.hasNoIsolatedVertices_iff {D : _root_.Digraph V}
    {G : _root_.SimpleGraph V} (h : D.IsOrientationOf G) :
    HasNoIsolatedVertices D ↔ G.HasNoIsolatedVertices := by
  rw [hasNoIsolatedVertices_iff_nonIsolatedSet_eq_univ,
    SimpleGraph.hasNoIsolatedVertices_iff_support_eq_univ,
    IsOrientationOf.nonIsolatedSet_eq h]

/-- Inducing an orientation `D` of `G` on `G.support` orients `G.induce G.support`. -/
theorem IsOrientationOf.induce_support {D : _root_.Digraph V} {G : _root_.SimpleGraph V}
    (h : D.IsOrientationOf G) :
    (D.induce G.support).IsOrientationOf (G.induce G.support) :=
  h.induce G.support

/-- Canonical isomorphism `PaperLib.Digraph.nonIsolatedSubdigraph D ≃ D.induce G.support`. -/
def IsOrientationOf.nonIsolatedIso {D : _root_.Digraph V} {G : _root_.SimpleGraph V}
    (h : D.IsOrientationOf G) :
    (Digraph.nonIsolatedSubdigraph D).Iso (D.induce G.support) :=
  ⟨⟨fun v ↦ ⟨v.1, (IsOrientationOf.nonIsolatedSet_eq h).subset v.2⟩,
    fun v ↦ ⟨v.1, (IsOrientationOf.nonIsolatedSet_eq h).symm.subset v.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩,
    by simp [nonIsolatedSubdigraph_adj, _root_.Digraph.induce_adj]⟩

/-- Underlying vertex of `IsOrientationOf.nonIsolatedIso h v`. -/
@[simp] theorem IsOrientationOf.nonIsolatedIso_apply {D : _root_.Digraph V}
    {G : _root_.SimpleGraph V} (h : D.IsOrientationOf G) (v : D.nonIsolatedSet) :
    (IsOrientationOf.nonIsolatedIso h v).1 = v.1 := by
  unfold IsOrientationOf.nonIsolatedIso
  rfl

/-- Underlying vertex of `(IsOrientationOf.nonIsolatedIso h).symm v`. -/
@[simp] theorem IsOrientationOf.nonIsolatedIso_symm_apply {D : _root_.Digraph V}
    {G : _root_.SimpleGraph V} (h : D.IsOrientationOf G) (v : G.support) :
    ((IsOrientationOf.nonIsolatedIso h).symm v).1 = v.1 := by
  unfold IsOrientationOf.nonIsolatedIso
  rfl

/-- Lift a digraph on `G.support` back to `V`, keeping isolated vertices isolated. -/
@[expose] def liftFromNonIsolated (G : _root_.SimpleGraph V)
    (D₀ : _root_.Digraph G.support) : _root_.Digraph V where
  Adj u v := ∃ (hu : u ∈ G.support) (hv : v ∈ G.support), D₀.Adj ⟨u, hu⟩ ⟨v, hv⟩

/-- Adjacency characterization for `PaperLib.Digraph.liftFromNonIsolated`. -/
@[simp, grind =] theorem liftFromNonIsolated_adj (G : _root_.SimpleGraph V)
    (D₀ : _root_.Digraph G.support) (u v : V) :
    (liftFromNonIsolated G D₀).Adj u v ↔
      ∃ (hu : u ∈ G.support) (hv : v ∈ G.support), D₀.Adj ⟨u, hu⟩ ⟨v, hv⟩ := .rfl

/-- Lifting an orientation of `G.induce G.support` yields an orientation of `G`. -/
theorem isOrientationOf_liftFromNonIsolated {G : _root_.SimpleGraph V}
    {D₀ : _root_.Digraph G.support}
    (hD₀ : D₀.IsOrientationOf (G.induce G.support)) :
    (liftFromNonIsolated G D₀).IsOrientationOf G := by
  refine ⟨fun u v ⟨_, _, huv⟩ ⟨_, _, hvu⟩ ↦ hD₀.isOriented huv hvu, ?_⟩
  ext u v
  simp only [toSimpleGraphInclusive, _root_.SimpleGraph.fromRel_adj, liftFromNonIsolated_adj]
  refine ⟨fun ⟨_, hor⟩ ↦ hor.elim (fun ⟨_, _, huv⟩ ↦ hD₀.adj_of_adj huv)
      fun ⟨_, _, hvu⟩ ↦ (hD₀.adj_of_adj hvu).symm, fun huv ↦ ?_⟩
  have hu : u ∈ G.support := ⟨v, huv⟩
  have hv : v ∈ G.support := ⟨u, huv.symm⟩
  exact ⟨huv.ne, (hD₀.adj_or_adj_of_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv).imp
    (fun h ↦ ⟨hu, hv, h⟩) fun h ↦ ⟨hv, hu, h⟩⟩

/-- Inducing `liftFromNonIsolated G D₀` on `G.support` recovers `D₀`. -/
@[simp] theorem induce_liftFromNonIsolated (G : _root_.SimpleGraph V)
    (D₀ : _root_.Digraph G.support) :
    (liftFromNonIsolated G D₀).induce G.support = D₀ := by
  ext u v
  simp only [_root_.Digraph.induce_adj, liftFromNonIsolated_adj]
  exact ⟨fun ⟨_, _, huv⟩ ↦ huv, fun huv ↦ ⟨u.2, v.2, huv⟩⟩

/-- Canonical isomorphism `nonIsolatedSubdigraph (liftFromNonIsolated G D₀) ≃ D₀`. -/
def nonIsolatedSubdigraphLiftIso {G : _root_.SimpleGraph V} {D₀ : _root_.Digraph G.support}
    (hD₀ : D₀.IsOrientationOf (G.induce G.support)) :
    (Digraph.nonIsolatedSubdigraph (liftFromNonIsolated G D₀)).Iso D₀ :=
  ⟨⟨fun v ↦ ⟨v.1, (IsOrientationOf.nonIsolatedSet_eq
        (isOrientationOf_liftFromNonIsolated hD₀)).subset v.2⟩,
    fun v ↦ ⟨v.1, (IsOrientationOf.nonIsolatedSet_eq
        (isOrientationOf_liftFromNonIsolated hD₀)).symm.subset v.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩,
    by
      intro a b
      simp only [nonIsolatedSubdigraph_adj, liftFromNonIsolated_adj]
      exact ⟨fun huv ↦ ⟨_, _, huv⟩, fun ⟨_, _, huv⟩ ↦ huv⟩⟩

/-- Underlying vertex of `nonIsolatedSubdigraphLiftIso hD₀ v`. -/
@[simp] theorem nonIsolatedSubdigraphLiftIso_apply {G : _root_.SimpleGraph V}
    {D₀ : _root_.Digraph G.support}
    (hD₀ : D₀.IsOrientationOf (G.induce G.support))
    (v : (liftFromNonIsolated G D₀).nonIsolatedSet) :
    (nonIsolatedSubdigraphLiftIso hD₀ v).1 = v.1 := by
  unfold nonIsolatedSubdigraphLiftIso
  rfl

/-- Underlying vertex of `(nonIsolatedSubdigraphLiftIso hD₀).symm v`. -/
@[simp] theorem nonIsolatedSubdigraphLiftIso_symm_apply {G : _root_.SimpleGraph V}
    {D₀ : _root_.Digraph G.support}
    (hD₀ : D₀.IsOrientationOf (G.induce G.support)) (v : G.support) :
    ((nonIsolatedSubdigraphLiftIso hD₀).symm v).1 = v.1 := by
  unfold nonIsolatedSubdigraphLiftIso
  rfl

end
end Digraph

end PaperLib
