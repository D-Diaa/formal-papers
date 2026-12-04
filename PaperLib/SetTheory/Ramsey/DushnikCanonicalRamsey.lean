module

public import PaperLib.SetTheory.Ordinal.PartitionCalculus
public import Mathlib.Data.Finset.Sort
public import Mathlib.SetTheory.Cardinal.Aleph

import PaperLib.SetTheory.Ramsey.CanonicalNashWilliams
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Countable
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.RelClasses
import Mathlib.Order.SuccPred.Limit
import Mathlib.Order.WellFounded
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.FundamentalSequence

/-!
# Dushnik–Miller, Sierpiński, Specker, and Erdős–Rado Canonical Partition Calculus

This module develops four pillars of infinitary partition calculus under standard Lean axioms.

## Main definitions

* `PaperLib.SetTheory.Ramsey.UnbalancedPartitionArrow`: unbalanced binary cardinal partition arrow
  `κ → (lam₀, lam₁)^2`.
* `PaperLib.SetTheory.Ramsey.BinarySeqLexLt`: strict lexicographic order on infinite binary
  sequences `ℕ → Bool`.
* `PaperLib.SetTheory.Ramsey.IsCanonicalFinsetColoring`: canonical colorings of `r`-element finite
  subsets of `ℕ` with an essential coordinate mask `I : Finset (Fin r)`.

## Main results

* `PaperLib.SetTheory.Ramsey.dushnikMiller_of_isRegular`, `dushnikMiller_of_isSingular`,
  `dushnikMiller_infiniteCardinal_selfOmega`, and `dushnikMiller_ord_selfOmega`: Dushnik–Miller
  theorem `κ → (κ, ℵ₀)^2` (and initial-ordinal form `κ → (κ, ω)^2`) for all infinite cardinals `κ`,
  together with sharpness `not_unbalancedPartitionArrow_card_succ_aleph0`.
* `PaperLib.SetTheory.Ramsey.sierpinski_not_uncountable_wellOrder_lex`,
  `sierpinski_continuum_notArrow_omega1Two`, `sierpinski_continuum_notUnbalancedArrow`, and
  `sierpinski_bethOne_notArrow_omega1Two`: Sierpiński's continuum coloring `2^{ℵ₀} ↛ (ℵ₁)^2_2`.
* `PaperLib.SetTheory.Ramsey.specker_omegaSq_arrow_omegaSq_nat`,
  `specker_omegaSq_arrow_omegaSq_three`, and `not_partitionArrow₂_omegaSq_add_one_three`:
  Specker's ordinal partition theorem `ω² → (ω², m)^2` and sharpness `ω² + 1 ↛ (ω² + 1, 3)^2`.
* `PaperLib.SetTheory.Ramsey.erdosRado_canonicalRamsey_twoPowerSubset`,
  `card_canonicalMask_eq_two_pow`, `exists_coloring_for_every_canonicalMask`, and
  `isMonochromatic_of_isCanonicalFinsetColoring_of_finite`: Erdős–Rado canonical Ramsey theorem on
  `[ℕ]^r` with `2^r` coordinate masks and finite-color monochromatic recovery.

## References

* W. Sierpiński, *Sur un problème de la théorie des relations*, Fund. Math. 28 (1937), 71–74.
  DOI: `10.4064/fm-28-1-71-74`.
* B. Dushnik and E. W. Miller, *Partially Ordered Sets*, Amer. J. Math. 63 (1941), 600–610.
  DOI: `10.2307/2371374`.
* P. Erdős and R. Rado, *A Combinatorial Theorem*, J. London Math. Soc. s1-25 (1950), 249–255.
  DOI: `10.1112/jlms/s1-25.4.249`.
* E. Specker, *Teilmengen von Mengen mit Relationen*, Comment. Math. Helv. 31 (1957), 302–314.
  DOI: `10.1007/bf02564361`.
* R. L. Graham, *Rudiments of Ramsey Theory*, CBMS Regional Conference Series in Mathematics 45,
  AMS (1981). DOI: `10.1090/cbms/045`.
* P. Erdős, A. Hajnal, A. Máté, and R. Rado, *Combinatorial Set Theory: Partition Relations for
  Cardinals*, North-Holland (1984). DOI: `10.1016/s0049-237x(08)x7083-1`.
* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag (2003).
  DOI: `10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
-/

namespace PaperLib.SetTheory.Ramsey

public section

open Function Set
open scoped Cardinal Ordinal

universe u

/-! ## Section 1: Unbalanced Partition Arrows and the Dushnik–Miller Theorem -/

/-- The unbalanced binary cardinal partition arrow `κ → (lam₀, lam₁)^2`: every `2`-coloring of
the `2`-element subsets of a type `X` of cardinality `κ` admits either a `0`-monochromatic subset
of cardinality `lam₀` or a `1`-monochromatic subset of cardinality `lam₁`. -/
def UnbalancedPartitionArrow (κ lam₀ lam₁ : Cardinal.{u}) : Prop :=
  ∀ (X : Type u), #X = κ → ∀ c : {s : Finset X // s.card = 2} → Fin 2,
    (∃ H : Set X, #H = lam₀ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0) ∨
    (∃ H : Set X, #H = lam₁ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1)

/-- Unapplied definition identity for `UnbalancedPartitionArrow`. -/
theorem unbalancedPartitionArrow_def (κ lam₀ lam₁ : Cardinal.{u}) :
    UnbalancedPartitionArrow κ lam₀ lam₁ =
      (∀ (X : Type u), #X = κ → ∀ c : {s : Finset X // s.card = 2} → Fin 2,
        (∃ H : Set X, #H = lam₀ ∧
          ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0) ∨
        (∃ H : Set X, #H = lam₁ ∧
          ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1)) := by
  rfl

/-- Logical characterization of `UnbalancedPartitionArrow`. -/
theorem unbalancedPartitionArrow_iff {κ lam₀ lam₁ : Cardinal.{u}} :
    UnbalancedPartitionArrow κ lam₀ lam₁ ↔
      ∀ (X : Type u), #X = κ → ∀ c : {s : Finset X // s.card = 2} → Fin 2,
        (∃ H : Set X, #H = lam₀ ∧
          ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0) ∨
        (∃ H : Set X, #H = lam₁ ∧
          ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1) := by
  rfl

/-- Characterization of `UnbalancedPartitionArrow` using `≤`-cardinality bounds. -/
theorem unbalancedPartitionArrow_iff_le {κ lam₀ lam₁ : Cardinal.{u}} :
    UnbalancedPartitionArrow κ lam₀ lam₁ ↔
      ∀ (X : Type u), #X = κ → ∀ c : {s : Finset X // s.card = 2} → Fin 2,
        (∃ H : Set X, lam₀ ≤ #H ∧
          ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0) ∨
        (∃ H : Set X, lam₁ ≤ #H ∧
          ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1) := by
  refine ⟨fun h X hX c ↦ (h X hX c).elim (fun ⟨H, hH, hc⟩ ↦ Or.inl ⟨H, hH.ge, hc⟩)
    (fun ⟨H, hH, hc⟩ ↦ Or.inr ⟨H, hH.ge, hc⟩), fun h X hX c ↦ ?_⟩
  rcases h X hX c with ⟨H, hH, hc⟩ | ⟨H, hH, hc⟩
  · obtain ⟨H', hH'H, hH'⟩ := Cardinal.le_mk_iff_exists_subset.mp hH
    exact Or.inl ⟨H', hH', fun s hs ↦ hc s (hs.trans hH'H)⟩
  · obtain ⟨H', hH'H, hH'⟩ := Cardinal.le_mk_iff_exists_subset.mp hH
    exact Or.inr ⟨H', hH', fun s hs ↦ hc s (hs.trans hH'H)⟩

private lemma pull_finset_map {X Y : Type*} {e : Y ↪ X} {H : Set Y} {s : Finset X}
    (hs : (s : Set X) ⊆ e '' H) :
    ∃ t : Finset Y, t.card = s.card ∧ (t : Set Y) ⊆ H ∧ t.map e = s := by
  classical
  choose g hgH hge using fun x : s ↦ hs x.2
  have hg_inj : Injective g := fun a b hab ↦ Subtype.ext (by rw [← hge a, ← hge b, hab])
  refine ⟨s.attach.map ⟨g, hg_inj⟩, by simp, fun y hy ↦ ?_, Finset.ext fun x ↦ ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy); exact hgH a
  · refine ⟨fun hx ↦ ?_, fun hx ↦ Finset.mem_map.mpr
      ⟨g ⟨x, hx⟩, Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, hge ⟨x, hx⟩⟩⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hy
    change e (g a) ∈ s; rw [hge a]; exact a.2

private lemma mono_image_embedding {X Y : Type*} {e : Y ↪ X}
    {c : {s : Finset X // s.card = 2} → Fin 2} {i : Fin 2} {H : Set Y}
    (hH : ∀ s : {s : Finset Y // s.card = 2}, (s.1 : Set Y) ⊆ H →
      c ⟨s.1.map e, by rw [Finset.card_map, s.2]⟩ = i) :
    ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ e '' H → c s = i := by
  intro s hs
  obtain ⟨t, ht_card, ht_sub, ht_map⟩ := pull_finset_map hs
  exact (Subtype.ext ht_map :
    (⟨t.map e, by rw [Finset.card_map, ht_card, s.2]⟩ : {r : Finset X // r.card = 2}) = s) ▸
    hH ⟨t, ht_card.trans s.2⟩ ht_sub

private lemma unbalanced_of_emb {X Y : Type u} {lam₀ lam₁ : Cardinal.{u}} (e : Y ↪ X)
    {c : {s : Finset X // s.card = 2} → Fin 2}
    (h : (∃ H : Set Y, #H = lam₀ ∧
        ∀ s : {s : Finset Y // s.card = 2}, (s.1 : Set Y) ⊆ H →
          c ⟨s.1.map e, by rw [Finset.card_map, s.2]⟩ = 0) ∨
      (∃ H : Set Y, #H = lam₁ ∧
        ∀ s : {s : Finset Y // s.card = 2}, (s.1 : Set Y) ⊆ H →
          c ⟨s.1.map e, by rw [Finset.card_map, s.2]⟩ = 1)) :
    (∃ H : Set X, #H = lam₀ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0) ∨
    (∃ H : Set X, #H = lam₁ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1) :=
  h.elim
    (fun ⟨H, hH, hc⟩ ↦ Or.inl ⟨e '' H,
      by rw [Cardinal.mk_image_eq_of_injOn _ _ e.injective.injOn, hH], mono_image_embedding hc⟩)
    (fun ⟨H, hH, hc⟩ ↦ Or.inr ⟨e '' H,
      by rw [Cardinal.mk_image_eq_of_injOn _ _ e.injective.injOn, hH], mono_image_embedding hc⟩)

/-- Transporting `UnbalancedPartitionArrow` to any single carrier type `X` of cardinality `κ`. -/
theorem unbalancedPartitionArrow_iff_exists_type {κ lam₀ lam₁ : Cardinal.{u}}
    (X : Type u) (hX : #X = κ) :
    UnbalancedPartitionArrow κ lam₀ lam₁ ↔
      ∀ c : {s : Finset X // s.card = 2} → Fin 2,
        (∃ H : Set X, #H = lam₀ ∧
          ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0) ∨
        (∃ H : Set X, #H = lam₁ ∧
          ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1) := by
  refine ⟨fun h c ↦ h X hX c, fun h Y hY c ↦ ?_⟩
  obtain ⟨e⟩ := Cardinal.eq.mp (hY.trans hX.symm)
  exact unbalanced_of_emb e.symm.toEmbedding (h _)

/-- Source monotonicity for `UnbalancedPartitionArrow`. -/
theorem UnbalancedPartitionArrow.mono_left {κ κ' lam₀ lam₁ : Cardinal.{u}}
    (h : UnbalancedPartitionArrow κ lam₀ lam₁) (hκ : κ ≤ κ') :
    UnbalancedPartitionArrow κ' lam₀ lam₁ := by
  intro X hX c
  obtain ⟨Y, hY⟩ := Cardinal.le_mk_iff_exists_set.mp (hκ.trans_eq hX.symm)
  exact unbalanced_of_emb (Embedding.subtype _) (h Y hY _)

/-- Left-target monotonicity for `UnbalancedPartitionArrow`. -/
theorem UnbalancedPartitionArrow.mono_right_left {κ lam₀ lam₀' lam₁ : Cardinal.{u}}
    (h : UnbalancedPartitionArrow κ lam₀ lam₁) (h₀ : lam₀' ≤ lam₀) :
    UnbalancedPartitionArrow κ lam₀' lam₁ := by
  rw [unbalancedPartitionArrow_iff_le]; intro X hX c
  exact (h X hX c).elim (fun ⟨H, hH, hc⟩ ↦ Or.inl ⟨H, h₀.trans_eq hH.symm, hc⟩)
    (fun ⟨H, hH, hc⟩ ↦ Or.inr ⟨H, hH.ge, hc⟩)

/-- Right-target monotonicity for `UnbalancedPartitionArrow`. -/
theorem UnbalancedPartitionArrow.mono_right_right {κ lam₀ lam₁ lam₁' : Cardinal.{u}}
    (h : UnbalancedPartitionArrow κ lam₀ lam₁) (h₁ : lam₁' ≤ lam₁) :
    UnbalancedPartitionArrow κ lam₀ lam₁' := by
  rw [unbalancedPartitionArrow_iff_le]; intro X hX c
  exact (h X hX c).elim (fun ⟨H, hH, hc⟩ ↦ Or.inl ⟨H, hH.ge, hc⟩)
    (fun ⟨H, hH, hc⟩ ↦ Or.inr ⟨H, h₁.trans_eq hH.symm, hc⟩)

/-- Joint target monotonicity for `UnbalancedPartitionArrow`. -/
theorem UnbalancedPartitionArrow.mono_right {κ lam₀ lam₀' lam₁ lam₁' : Cardinal.{u}}
    (h : UnbalancedPartitionArrow κ lam₀ lam₁) (h₀ : lam₀' ≤ lam₀) (h₁ : lam₁' ≤ lam₁) :
    UnbalancedPartitionArrow κ lam₀' lam₁' :=
  (h.mono_right_left h₀).mono_right_right h₁

/-- Color symmetry for `UnbalancedPartitionArrow`. -/
theorem UnbalancedPartitionArrow.symm {κ lam₀ lam₁ : Cardinal.{u}}
    (h : UnbalancedPartitionArrow κ lam₀ lam₁) : UnbalancedPartitionArrow κ lam₁ lam₀ := by
  intro X hX c
  exact (h X hX fun s ↦ 1 - c s).elim
    (fun ⟨H, hH, hc⟩ ↦ Or.inr ⟨H, hH, fun s hs ↦ by have := hc s hs; omega⟩)
    (fun ⟨H, hH, hc⟩ ↦ Or.inl ⟨H, hH, fun s hs ↦ by have := hc s hs; omega⟩)

/-- Symmetry equivalence `κ → (lam₀, lam₁)^2 ↔ κ → (lam₁, lam₀)^2`. -/
theorem unbalancedPartitionArrow_comm {κ lam₀ lam₁ : Cardinal.{u}} :
    UnbalancedPartitionArrow κ lam₀ lam₁ ↔ UnbalancedPartitionArrow κ lam₁ lam₀ :=
  ⟨UnbalancedPartitionArrow.symm, UnbalancedPartitionArrow.symm⟩

/-- Balanced specialization: `κ → (lam, lam)^2` coincides with
`Cardinal.PartitionArrow κ lam 2 2`. -/
theorem unbalancedPartitionArrow_self_iff_partitionArrow {κ lam : Cardinal.{u}} :
    UnbalancedPartitionArrow κ lam lam ↔ Cardinal.PartitionArrow κ lam 2 2 := by
  rw [Cardinal.partitionArrow_iff]
  refine ⟨fun h X hX c ↦ (h X hX c).elim
      (fun ⟨H, hH, hc⟩ ↦ ⟨H, hH, Set.isMonochromatic_iff.mpr ⟨0, hc⟩⟩)
      (fun ⟨H, hH, hc⟩ ↦ ⟨H, hH, Set.isMonochromatic_iff.mpr ⟨1, hc⟩⟩),
    fun h X hX c ↦ ?_⟩
  obtain ⟨H, hH, hmono⟩ := h X hX c
  obtain ⟨i, hi⟩ := Set.isMonochromatic_iff.mp hmono
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  exacts [Or.inl ⟨H, hH, hi⟩, Or.inr ⟨H, hH, hi⟩]

/-- Deriving an unbalanced partition relation from a balanced `2`-color partition relation. -/
theorem unbalancedPartitionArrow_of_partitionArrow {κ lam lam₀ lam₁ : Cardinal.{u}}
    (h : Cardinal.PartitionArrow κ lam 2 2) (h₀ : lam₀ ≤ lam) (h₁ : lam₁ ≤ lam) :
    UnbalancedPartitionArrow κ lam₀ lam₁ :=
  (unbalancedPartitionArrow_self_iff_partitionArrow.mpr h).mono_right h₀ h₁

/-- Infinite Ramsey theorem in unbalanced notation: `ℵ₀ → (ℵ₀, ℵ₀)^2`. -/
theorem unbalancedPartitionArrow_aleph0_self :
    UnbalancedPartitionArrow.{u} ℵ₀ ℵ₀ ℵ₀ :=
  unbalancedPartitionArrow_self_iff_partitionArrow.mpr (Cardinal.partitionArrow_aleph0 2 2)

/-- Trivial boundary law `κ → (0, lam₁)^2`. -/
theorem unbalancedPartitionArrow_zero_left (κ lam₁ : Cardinal.{u}) :
    UnbalancedPartitionArrow κ 0 lam₁ := by
  intro X _ _
  refine Or.inl ⟨∅, by simp, fun s hs ↦ False.elim ?_⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [s.2]; decide)
  exact hs hx

/-- Trivial binary boundary law `κ → (κ, 2)^2`. -/
theorem unbalancedPartitionArrow_self_two (κ : Cardinal.{u}) :
    UnbalancedPartitionArrow κ κ 2 := by
  intro X hX c
  by_cases h : ∃ s : {s : Finset X // s.card = 2}, c s = 1
  · obtain ⟨s, hs⟩ := h
    refine Or.inr ⟨(s.1 : Set X), by simp [s.2], fun t ht ↦ ?_⟩
    exact (Subtype.ext (Finset.eq_of_subset_of_card_le (fun _ hx ↦ ht hx) (by rw [t.2, s.2])) :
      t = s) ▸ hs
  · push Not at h
    exact Or.inl ⟨Set.univ, by simp [hX], fun s _ ↦ by have := (c s).isLt; have := h s; omega⟩

/-- Sharpness of the Dushnik–Miller theorem: `κ ↛ (succ κ, ℵ₀)^2` for every cardinal `κ`. -/
theorem not_unbalancedPartitionArrow_card_succ_aleph0 (κ : Cardinal.{u}) :
    ¬ UnbalancedPartitionArrow κ (Order.succ κ) ℵ₀ := by
  classical
  intro h
  rcases h κ.ord.ToType (by simp) (fun _ ↦ 0) with ⟨H, hH, _⟩ | ⟨H, hH, hc⟩
  · have hle : #H ≤ #(κ.ord.ToType) := Cardinal.mk_set_le H
    rw [hH, Cardinal.mk_toType, Cardinal.card_ord] at hle
    exact (Order.lt_succ κ).not_ge hle
  · obtain ⟨S, hSH, hScard⟩ := Cardinal.le_mk_iff_exists_subset.mp
      (hH ▸ (Cardinal.natCast_lt_aleph0 (n := 2)).le)
    have hfin : S.Finite := by
      rw [← Set.finite_coe_iff, ← Cardinal.lt_aleph0_iff_finite, hScard]
      exact Cardinal.natCast_lt_aleph0
    have hscard : hfin.toFinset.card = 2 := by
      have hmk : (#(hfin.toFinset : Set κ.ord.ToType) : Cardinal.{u}) = hfin.toFinset.card :=
        Cardinal.mk_coe_finset
      rw [hfin.coe_toFinset, hScard] at hmk; exact_mod_cast hmk.symm
    exact Fin.zero_ne_one (hc ⟨hfin.toFinset, hscard⟩ (hfin.coe_toFinset.symm ▸ hSH))

/-- Sharpness at `ℵ₀`: `ℵ₀ ↛ (succ ℵ₀, ℵ₀)^2`. -/
theorem not_unbalancedPartitionArrow_aleph0_succ_aleph0 :
    ¬ UnbalancedPartitionArrow.{u} ℵ₀ (Order.succ ℵ₀) ℵ₀ :=
  not_unbalancedPartitionArrow_card_succ_aleph0 ℵ₀

private def pairColor {X : Type*} [DecidableEq X] (c : {s : Finset X // s.card = 2} → Fin 2)
    {x y : X} (hxy : x ≠ y) : Fin 2 :=
  c ⟨{x, y}, Finset.card_pair hxy⟩

private lemma pairColor_comm {X : Type*} [DecidableEq X]
    (c : {s : Finset X // s.card = 2} → Fin 2)
    {x y : X} (hxy : x ≠ y) : pairColor c hxy = pairColor c hxy.symm := by
  dsimp only [pairColor]; congr 1; exact Subtype.ext (Finset.pair_comm x y)

private lemma eq_zero_of_pair_ne_one {X : Type*} [DecidableEq X]
    {c : {s : Finset X // s.card = 2} → Fin 2} {H : Set X}
    (hno : ∀ x ∈ H, ∀ y ∈ H, ∀ hxy : x ≠ y, pairColor c hxy ≠ 1) :
    ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0 := by
  intro s hs
  obtain ⟨x, y, hxy, hsxy⟩ := Finset.card_eq_two.mp s.2
  have hneq : pairColor c hxy ≠ 1 := hno x (hs (by simp [hsxy])) y (hs (by simp [hsxy])) hxy
  have hcs : c s = pairColor c hxy := by dsimp only [pairColor]; congr 1; exact Subtype.ext hsxy
  have hlt := (c s).isLt; omega

private def nbrOne {X : Type*} [DecidableEq X] (c : {s : Finset X // s.card = 2} → Fin 2)
    (S : Set X) (x : X) : Set X :=
  {y ∈ S | ∃ h : x ≠ y, pairColor c h = 1}

private lemma mem_nbrOne_iff {X : Type*} [DecidableEq X]
    {c : {s : Finset X // s.card = 2} → Fin 2} {S : Set X} {x y : X} :
    y ∈ nbrOne c S x ↔ y ∈ S ∧ ∃ h : x ≠ y, pairColor c h = 1 :=
  Iff.rfl

private lemma mk_Iio_lt_card {κ : Cardinal.{u}} (ξ : κ.ord.ToType) : #(Iio ξ) < κ := by
  have hord : Ordinal.type (α := Iio ξ) (· < ·) < κ.ord := by
    rw [Ordinal.type_Iio_lt]
    have hlt := Ordinal.typein_lt_type (α := κ.ord.ToType) (· < ·) ξ
    rwa [show Ordinal.type ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) = κ.ord from
      Ordinal.type_toType κ.ord] at hlt
  rw [← Ordinal.card_type (α := Iio ξ) (· < ·)]; exact Cardinal.lt_ord.mp hord

private lemma exists_subset_card_nbrOne_lt {X : Type u} [DecidableEq X] {κ : Cardinal.{u}}
    (hX : #X = κ) (c : {s : Finset X // s.card = 2} → Fin 2)
    (hno : ¬ ∃ H : Set X, #H = ℵ₀ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1) :
    ∃ S : Set X, #S = κ ∧ ∀ x ∈ S, #(nbrOne c S x) < κ := by
  by_contra! hall
  have hex : ∀ S : {S : Set X // #S = κ}, ∃ x ∈ S.1, #(nbrOne c S.1 x) = κ := by
    rintro ⟨S, hS⟩; obtain ⟨x, hxS, hge⟩ := hall S hS
    exact ⟨x, hxS, le_antisymm
      ((Cardinal.mk_le_mk_of_subset fun _ hy ↦ (mem_nbrOne_iff.mp hy).1).trans_eq hS) hge⟩
  let step : {S : Set X // #S = κ} → X × {S : Set X // #S = κ} :=
    fun S ↦ ⟨(hex S).choose, ⟨nbrOne c S.1 (hex S).choose, (hex S).choose_spec.2⟩⟩
  let seq : ℕ → {S : Set X // #S = κ} := Nat.rec ⟨Set.univ, by simp [hX]⟩ (fun _ s ↦ (step s).2)
  let x : ℕ → X := fun n ↦ (step (seq n)).1
  have hseq_sub : ∀ {m n : ℕ}, m ≤ n → (seq n).1 ⊆ (seq m).1 := by
    intro m n hmn; induction hmn with
    | refl => exact Subset.rfl
    | step _ ih => exact fun z hz ↦ ih (mem_nbrOne_iff.mp hz).1
  have hx_nbr : ∀ {m n : ℕ}, m < n → x n ∈ nbrOne c (seq m).1 (x m) :=
    fun hmn ↦ hseq_sub hmn (hex (seq _)).choose_spec.1
  have hx_inj : Injective x := fun m n hmn ↦ (lt_trichotomy m n).elim
    (fun h ↦ False.elim ((hx_nbr h).2.choose hmn))
    (fun h ↦ h.elim id fun h' ↦ False.elim ((hx_nbr h').2.choose hmn.symm))
  let f : ULift.{u} ℕ → X := fun n ↦ x n.down
  refine hno ⟨Set.range f, by rw [Cardinal.mk_range_eq f (fun _ _ h ↦ ULift.ext (hx_inj h)),
      Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0], fun s hs ↦ ?_⟩
  obtain ⟨a, b, hab, hsab⟩ := Finset.card_eq_two.mp s.2
  obtain ⟨⟨m⟩, hm⟩ := (hs (by simp [hsab]) : a ∈ Set.range f)
  obtain ⟨⟨n⟩, hn⟩ := (hs (by simp [hsab]) : b ∈ Set.range f)
  change x m = a at hm; change x n = b at hn; subst hm hn
  rcases lt_or_gt_of_ne (fun h ↦ hab (congrArg x h)) with hlt | hgt
  · obtain ⟨-, hne, hc1⟩ := hx_nbr hlt
    exact (Subtype.ext hsab : s = ⟨{x m, x n}, Finset.card_pair hne⟩) ▸ hc1
  · obtain ⟨-, hne, hc1⟩ := hx_nbr hgt
    exact (Subtype.ext hsab : s = ⟨{x m, x n}, Finset.card_pair hne.symm⟩) ▸
      ((pairColor_comm c hne).symm.trans hc1)

private lemma dushnikMiller_regular_aux {X : Type u} [DecidableEq X] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) {S : Set X} (hS : #S = κ) (c : {s : Finset X // s.card = 2} → Fin 2)
    (hsmall : ∀ x ∈ S, #(nbrOne c S x) < κ) :
    ∃ H ⊆ S, #H = κ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0 := by
  have hex_step : ∀ (ξ : κ.ord.ToType) (recVal : ∀ ζ : κ.ord.ToType, ζ < ξ → S),
      ∃ y : S, y.1 ∉ ⋃ ζ : Iio ξ, {(recVal ζ.1 ζ.2).1} ∪ nbrOne c S (recVal ζ.1 ζ.2).1 := by
    intro ξ recVal
    have hbad_lt : #(⋃ ζ : Iio ξ, {(recVal ζ.1 ζ.2).1} ∪ nbrOne c S (recVal ζ.1 ζ.2).1) < κ := by
      rw [Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ (mk_Iio_lt_card ξ)]
      intro ζ
      refine (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le ?_
        (hsmall _ (recVal ζ.1 ζ.2).2))
      rw [Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans_le hκ.aleph0_le
    by_contra! hall
    exact hbad_lt.not_ge (hS.symm.trans_le (Cardinal.mk_le_mk_of_subset fun x hx ↦ hall ⟨x, hx⟩))
  let stepSeq : ∀ ξ : κ.ord.ToType, (∀ ζ : κ.ord.ToType, ζ < ξ → S) → S :=
    fun ξ recVal ↦ (hex_step ξ recVal).choose
  let seq : κ.ord.ToType → S := WellFoundedLT.fix stepSeq
  have hseq_notMem : ∀ {ξ ζ : κ.ord.ToType}, ζ < ξ →
      (seq ξ).1 ∉ ({(seq ζ).1} ∪ nbrOne c S (seq ζ).1 : Set X) := fun {ξ ζ} hζξ hmem ↦ by
    have hspec := (hex_step ξ fun η _ ↦ seq η).choose_spec
    have hfix : (hex_step ξ fun η _ ↦ seq η).choose = seq ξ :=
      (WellFoundedLT.fix_eq stepSeq ξ).symm
    rw [hfix] at hspec
    exact hspec (Set.mem_iUnion.mpr ⟨⟨ζ, hζξ⟩, hmem⟩)
  have hseq_inj : Injective (fun ξ : κ.ord.ToType ↦ (seq ξ).1) := fun ζ ξ hEq ↦
    (lt_trichotomy ζ ξ).elim (fun h ↦ False.elim (hseq_notMem h (Or.inl hEq.symm)))
      (fun h ↦ h.elim id fun h' ↦ False.elim (hseq_notMem h' (Or.inl hEq)))
  refine ⟨Set.range (fun ξ : κ.ord.ToType ↦ (seq ξ).1), fun _ ⟨ξ, h⟩ ↦ h ▸ (seq ξ).2,
    by rw [Cardinal.mk_range_eq _ hseq_inj, Cardinal.mk_toType, Cardinal.card_ord],
    eq_zero_of_pair_ne_one ?_⟩
  rintro _ ⟨ζ, rfl⟩ _ ⟨ξ, rfl⟩ hne hc1
  rcases lt_trichotomy ζ ξ with hlt | rfl | hgt
  · exact hseq_notMem hlt (Or.inr ⟨(seq ξ).2, hne, hc1⟩)
  · exact hne rfl
  · exact hseq_notMem hgt (Or.inr ⟨(seq ζ).2, hne.symm, (pairColor_comm c hne).symm.trans hc1⟩)

/-- **Dushnik–Miller Theorem (Regular Case)**: for every regular cardinal `κ`, `κ → (κ, ℵ₀)^2`.
-/
theorem dushnikMiller_of_isRegular {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    UnbalancedPartitionArrow κ κ ℵ₀ := by
  classical
  intro X hX c
  by_cases hno : ∃ H : Set X, #H = ℵ₀ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1
  · exact Or.inr hno
  · obtain ⟨S, hS, hsmall⟩ := exists_subset_card_nbrOne_lt hX c hno
    obtain ⟨H, -, hHcard, hHmono⟩ := dushnikMiller_regular_aux hκ hS c hsmall
    exact Or.inl ⟨H, hHcard, hHmono⟩

/-- **Dushnik–Miller Theorem (Singular Case)**: for every singular cardinal `κ`, `κ → (κ, ℵ₀)^2`.
-/
theorem dushnikMiller_of_isSingular {κ : Cardinal.{u}} (hκ : κ.IsSingular) :
    UnbalancedPartitionArrow κ κ ℵ₀ := by
  classical
  intro X hX c
  by_cases hno : ∃ H : Set X, #H = ℵ₀ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1
  · exact Or.inr hno
  · obtain ⟨S, hS, hsmall⟩ := exists_subset_card_nbrOne_lt hX c hno
    let lam := κ.ord.cof
    have hκ_gt_aleph0 : ℵ₀ < κ :=
      lt_of_le_of_ne hκ.aleph0_le (fun h ↦ Cardinal.not_isSingular_aleph0 (h ▸ hκ))
    obtain ⟨f, hf⟩ := Ordinal.exists_isFundamentalSeq (o := κ.ord) (a := lam.ord) rfl
    let toIio : lam.ord.ToType → Iio lam.ord := fun η ↦
      ⟨Ordinal.typein ((· < ·) : lam.ord.ToType → lam.ord.ToType → Prop) η,
        lt_of_lt_of_eq
          (Ordinal.typein_lt_type ((· < ·) : lam.ord.ToType → lam.ord.ToType → Prop) η)
          (Ordinal.type_toType lam.ord)⟩
    have htoIio_surj : ∀ i : Iio lam.ord, ∃ η : lam.ord.ToType, toIio η = i := fun i ↦ by
      have hi : i.1 < Ordinal.type ((· < ·) : lam.ord.ToType → lam.ord.ToType → Prop) := by
        rw [Ordinal.type_toType]; exact i.2
      obtain ⟨η, hη⟩ := Ordinal.typein_surj ((· < ·) : lam.ord.ToType → lam.ord.ToType → Prop) hi
      exact ⟨η, Subtype.ext hη⟩
    let μ : lam.ord.ToType → Cardinal.{u} := fun η ↦ Order.succ (max ℵ₀ (f (toIio η)).1.card)
    have hμ_lt : ∀ η : lam.ord.ToType, μ η < κ := fun η ↦
      hκ.isSuccLimit.succ_lt (max_lt hκ_gt_aleph0 (Cardinal.lt_ord.mp (f (toIio η)).2))
    have hμ_cof : ∀ θ : Cardinal.{u}, θ < κ → ∃ η : lam.ord.ToType, θ < μ η := fun θ hθ ↦ by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hf.isCofinal_range ⟨θ.ord, Cardinal.ord_lt_ord.mpr hθ⟩
      obtain ⟨η, hη⟩ := htoIio_surj i
      exact ⟨η, (Cardinal.ord_le.mp (hη.symm ▸ hi)).trans_lt
        (lt_of_le_of_lt (le_max_right _ _) (Order.lt_succ _))⟩
    let B : lam.ord.ToType → Set X := fun ξ ↦ {x ∈ S | #(nbrOne c S x) < μ ξ}
    have hS_cov : S = ⋃ ξ : lam.ord.ToType, B ξ := Set.ext fun x ↦
      ⟨fun hx ↦ let ⟨ξ, hξ⟩ := hμ_cof _ (hsmall x hx); Set.mem_iUnion.mpr ⟨ξ, hx, hξ⟩,
       fun hx ↦ (Set.mem_iUnion.mp hx).choose_spec.1⟩
    let Stage (η : lam.ord.ToType) := {H : Set X // H ⊆ S ∧ #H = μ η ∧
      (∃ ξ : lam.ord.ToType, H ⊆ B ξ) ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 0}
    have hex_stage : ∀ (η : lam.ord.ToType) (recVal : ∀ ζ : lam.ord.ToType, ζ < η → Stage ζ),
        ∃ H : Stage η, Disjoint H.1 (⋃ ζ : Iio η, (recVal ζ.1 ζ.2).1 ∪
          ⋃ x ∈ (recVal ζ.1 ζ.2).1, nbrOne c S x) := by
      intro η recVal
      let bad : Set X := ⋃ ζ : Iio η,
        (recVal ζ.1 ζ.2).1 ∪ ⋃ x ∈ (recVal ζ.1 ζ.2).1, nbrOne c S x
      have hpiece_lt : ∀ ζ : Iio η,
          #(((recVal ζ.1 ζ.2).1 ∪ ⋃ x ∈ (recVal ζ.1 ζ.2).1, nbrOne c S x : Set X)) < κ :=
        fun ζ ↦ by
        obtain ⟨ξ₀, hHζ_B⟩ := (recVal ζ.1 ζ.2).2.2.2.1
        have hnbr_lt : #(⋃ x ∈ (recVal ζ.1 ζ.2).1, nbrOne c S x) < κ := by
          rw [show (⋃ x ∈ (recVal ζ.1 ζ.2).1, nbrOne c S x) =
              ⋃ x : (recVal ζ.1 ζ.2).1, nbrOne c S x.1 from by ext y; simp]
          exact ((Cardinal.mk_iUnion_le_sum_mk.trans (Cardinal.sum_le_mk_mul_iSup _)).trans
            (mul_le_mul' (recVal ζ.1 ζ.2).2.2.1.le (ciSup_le' fun x ↦ (hHζ_B x.2).2.le))).trans_lt
            (Cardinal.mul_lt_of_lt hκ.aleph0_le (hμ_lt ζ.1) (hμ_lt ξ₀))
        exact (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt hκ.aleph0_le
          ((recVal ζ.1 ζ.2).2.2.1.symm ▸ hμ_lt ζ.1) hnbr_lt)
      have hIio_lt : #(Iio η) < κ.ord.cof := mk_Iio_lt_card η
      have hbad_lt : #bad < κ :=
        (Cardinal.mk_iUnion_le_sum_mk.trans (Cardinal.sum_le_mk_mul_iSup _)).trans_lt
          (Cardinal.mul_lt_of_lt hκ.aleph0_le (hIio_lt.trans_le (Ordinal.cof_ord_le κ))
            (Cardinal.iSup_lt_of_lt_cof_ord hIio_lt hpiece_lt))
      have hSdiff : #(S \ bad : Set X) = κ := le_antisymm
        ((Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_eq hS) (by
          by_contra! hlt; exact (hS ▸ Cardinal.le_mk_sdiff_add_mk S bad).not_gt
            (Cardinal.add_lt_of_lt hκ.aleph0_le hlt hbad_lt))
      have hex_ξ : ∃ ξ : lam.ord.ToType, μ η ≤ #(B ξ ∩ (S \ bad) : Set X) := by
        by_contra! hlt_all
        have hcov : S \ bad ⊆ ⋃ ξ : lam.ord.ToType, B ξ ∩ (S \ bad) := fun x hx ↦
          let ⟨ξ, hξ⟩ := Set.mem_iUnion.mp (hS_cov ▸ hx.1); Set.mem_iUnion.mpr ⟨ξ, hξ, hx⟩
        have hle : #(S \ bad : Set X) ≤ lam * μ η :=
          (Cardinal.mk_le_mk_of_subset hcov).trans (Cardinal.mk_iUnion_le_sum_mk.trans
            ((Cardinal.sum_le_mk_mul_iSup _).trans (by
              rw [show #lam.ord.ToType = lam by simp]
              exact mul_le_mul' le_rfl (ciSup_le' fun ξ ↦ (hlt_all ξ).le))))
        exact (hSdiff ▸ hle).not_gt (Cardinal.mul_lt_of_lt hκ.aleph0_le hκ.cof_ord_lt (hμ_lt η))
      obtain ⟨ξ₀, hξ₀⟩ := hex_ξ
      obtain ⟨E, hEsub, hEcard⟩ := Cardinal.le_mk_iff_exists_subset.mp hξ₀
      let emb : E ↪ X := Embedding.subtype _
      rcases dushnikMiller_of_isRegular (Cardinal.isRegular_succ (le_max_left _ _)) E hEcard
          (fun s ↦ c ⟨s.1.map emb, by rw [Finset.card_map, s.2]⟩) with
        ⟨K, hKcard, hKc⟩ | ⟨K, hKcard, hKc⟩
      · refine ⟨⟨emb '' K, fun _ ⟨x, _, h⟩ ↦ h ▸ (hEsub x.2).2.1,
          by rw [Cardinal.mk_image_eq_of_injOn _ _ emb.injective.injOn, hKcard],
          ⟨ξ₀, fun _ ⟨x, _, h⟩ ↦ h ▸ (hEsub x.2).1⟩, mono_image_embedding hKc⟩,
          Set.disjoint_left.mpr fun x hx hbad ↦ ?_⟩
        rcases hx with ⟨y, _, hy⟩
        exact (hEsub y.2).2.2 ((show x = y.1 from hy.symm) ▸ hbad)
      · exact False.elim (hno ⟨emb '' K,
          by rw [Cardinal.mk_image_eq_of_injOn _ _ emb.injective.injOn, hKcard],
          mono_image_embedding hKc⟩)
    let stageStep :
        ∀ η : lam.ord.ToType, (∀ ζ : lam.ord.ToType, ζ < η → Stage ζ) → Stage η :=
      fun η recVal ↦ (hex_stage η recVal).choose
    let stages : ∀ η : lam.ord.ToType, Stage η := WellFoundedLT.fix stageStep
    have hstages_disj : ∀ {ζ η : lam.ord.ToType}, ζ < η →
        Disjoint (stages η).1 ((stages ζ).1 ∪ ⋃ x ∈ (stages ζ).1, nbrOne c S x) := by
      intro ζ η hζη
      have hspec := (hex_stage η fun τ _ ↦ stages τ).choose_spec
      have hfix : (hex_stage η fun τ _ ↦ stages τ).choose = stages η :=
        (WellFoundedLT.fix_eq stageStep η).symm
      rw [hfix] at hspec
      exact hspec.mono_right (Set.subset_iUnion (fun τ : Iio η ↦
        (stages τ.1).1 ∪ ⋃ x ∈ (stages τ.1).1, nbrOne c S x) ⟨ζ, hζη⟩)
    let H : Set X := ⋃ η : lam.ord.ToType, (stages η).1
    refine Or.inl ⟨H, le_antisymm ((Cardinal.mk_le_mk_of_subset
        (Set.iUnion_subset fun η ↦ (stages η).2.1)).trans_eq hS) ?_, ?_⟩
    · by_contra! hlt; obtain ⟨η, hη⟩ := hμ_cof #H hlt
      exact hη.not_ge ((stages η).2.2.1 ▸
        Cardinal.mk_le_mk_of_subset (Set.subset_iUnion (fun τ : lam.ord.ToType ↦ (stages τ).1) η))
    · refine eq_zero_of_pair_ne_one fun x hx y hy hxy hc1 ↦ ?_
      obtain ⟨ζ, hxζ⟩ := Set.mem_iUnion.mp hx; obtain ⟨η, hyη⟩ := Set.mem_iUnion.mp hy
      rcases lt_trichotomy ζ η with hlt | rfl | hgt
      · exact Set.disjoint_left.mp (hstages_disj hlt) hyη
          (Or.inr (Set.mem_biUnion hxζ ⟨(stages η).2.1 hyη, hxy, hc1⟩))
      · have h0 := (stages ζ).2.2.2.2 ⟨{x, y}, Finset.card_pair hxy⟩ fun z hz ↦ by
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact Fin.zero_ne_one (h0.symm.trans hc1)
      · exact Set.disjoint_left.mp (hstages_disj hgt) hxζ (Or.inr (Set.mem_biUnion hyη
          ⟨(stages ζ).2.1 hxζ, hxy.symm, (pairColor_comm c hxy).symm.trans hc1⟩))

/-- **Dushnik–Miller Theorem (`κ → (κ, ℵ₀)^2`)**: every infinite cardinal `κ` satisfies the
unbalanced binary partition relation `UnbalancedPartitionArrow κ κ ℵ₀`. -/
theorem dushnikMiller_infiniteCardinal_selfOmega {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    UnbalancedPartitionArrow κ κ ℵ₀ :=
  (Cardinal.isRegular_or_isSingular hκ).elim
    dushnikMiller_of_isRegular dushnikMiller_of_isSingular

/-- **Dushnik–Miller Theorem (Initial-Ordinal Form)**: every infinite cardinal `κ` satisfies
`Ordinal.PartitionArrow₂ κ.ord κ.ord ω`. -/
theorem dushnikMiller_ord_selfOmega {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Ordinal.PartitionArrow₂ κ.ord κ.ord (ω : Ordinal.{u}) := by
  rw [Ordinal.partitionArrow₂_iff]; intro c
  have hle_ord : ∀ S : Set κ.ord.ToType, (#S).ord ≤ Ordinal.type (α := S) (· < ·) := fun S ↦ by
    rw [← Ordinal.card_type (α := S) (· < ·)]; exact Cardinal.ord_card_le _
  rcases dushnikMiller_infiniteCardinal_selfOmega hκ κ.ord.ToType (by simp) c with
    ⟨H, hHcard, hc⟩ | ⟨H, hHcard, hc⟩
  · have hle := hle_ord H; rw [hHcard] at hle
    exact Or.inl ⟨H, le_antisymm (Ordinal.typeLT_le_of_subset_toType H) hle, hc⟩
  · obtain ⟨H', hH'H, hH'tp⟩ := Ordinal.exists_subset_typeLT_eq_of_le
      (by simpa [hHcard, Cardinal.ord_aleph0] using hle_ord H)
    exact Or.inr ⟨H', hH'tp, fun s hs ↦ hc s (hs.trans hH'H)⟩

/-- Specialization of the Dushnik–Miller theorem at `ℵ₁`: `ℵ₁ → (ℵ₁, ℵ₀)^2`. -/
theorem dushnikMiller_aleph_one_selfOmega :
    UnbalancedPartitionArrow (Cardinal.aleph.{u} 1) (Cardinal.aleph.{u} 1) ℵ₀ :=
  dushnikMiller_infiniteCardinal_selfOmega (Cardinal.aleph0_le_aleph 1)

/-! ## Section 2: Sierpiński's Continuum Coloring `(2^{ℵ₀}) ↛ (ℵ₁)^2_2` -/

/-- Strict lexicographic order on infinite binary sequences `ℕ → Bool`. -/
def BinarySeqLexLt (f g : ℕ → Bool) : Prop :=
  ∃ n : ℕ, (∀ i < n, f i = g i) ∧ f n = false ∧ g n = true

/-- Unapplied definition identity for `BinarySeqLexLt`. -/
theorem binarySeqLexLt_def :
    BinarySeqLexLt =
      fun f g : ℕ → Bool ↦ ∃ n : ℕ, (∀ i < n, f i = g i) ∧ f n = false ∧ g n = true := by
  rfl

/-- Characterization of `BinarySeqLexLt`. -/
theorem binarySeqLexLt_iff {f g : ℕ → Bool} :
    BinarySeqLexLt f g ↔
      ∃ n : ℕ, (∀ i < n, f i = g i) ∧ f n = false ∧ g n = true := by
  rfl

/-- Irreflexivity of `BinarySeqLexLt`. -/
theorem binarySeqLexLt_irrefl (f : ℕ → Bool) : ¬ BinarySeqLexLt f f := by
  rintro ⟨n, -, hf, ht⟩; exact Bool.false_ne_true (hf.symm.trans ht)

/-- Asymmetry of `BinarySeqLexLt`. -/
theorem binarySeqLexLt_asymm {f g : ℕ → Bool} (hfg : BinarySeqLexLt f g) :
    ¬ BinarySeqLexLt g f := by
  rintro ⟨m, hmg, hmf, hmt⟩; obtain ⟨n, hnf, hnf0, hnt1⟩ := hfg
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · have h := hmg n hnm; rw [hnf0, hnt1] at h; exact absurd h (by decide)
  · exact Bool.false_ne_true (hnf0.symm.trans hmt)
  · have h := hnf m hmn; rw [hmf, hmt] at h; exact absurd h (by decide)

/-- Trichotomy of `BinarySeqLexLt` on `ℕ → Bool`. -/
theorem binarySeqLexLt_trichotomous (f g : ℕ → Bool) :
    BinarySeqLexLt f g ∨ f = g ∨ BinarySeqLexLt g f := by
  by_cases h : f = g
  · exact Or.inr (Or.inl h)
  · have hex : ∃ n : ℕ, f n ≠ g n := by by_contra! hall; exact h (funext hall)
    classical
    let n := Nat.find hex
    have hmin : ∀ i < n, f i = g i := fun i hi ↦ not_not.mp (Nat.find_min hex hi)
    cases hf : f n <;> cases hg : g n
    · exact absurd (hf.trans hg.symm) (Nat.find_spec hex)
    · exact Or.inl ⟨n, hmin, hf, hg⟩
    · exact Or.inr (Or.inr ⟨n, fun i hi ↦ (hmin i hi).symm, hg, hf⟩)
    · exact absurd (hf.trans hg.symm) (Nat.find_spec hex)

private lemma binarySeqLexLt_flip_iff {f g : ℕ → Bool} :
    BinarySeqLexLt (fun n ↦ !(g n)) (fun n ↦ !(f n)) ↔ BinarySeqLexLt f g := by
  refine ⟨fun ⟨n, hpre, hfn, hgn⟩ ↦ ⟨n, fun i hi ↦ ?_, ?_, ?_⟩,
      fun ⟨n, hpre, hfn, hgn⟩ ↦ ⟨n, fun i hi ↦ by simp [hpre i hi], by simp [hgn], by simp [hfn]⟩⟩
  · have := hpre i hi; cases hfi : f i <;> cases hgi : g i <;> simp_all
  · cases hfn' : f n <;> simp_all
  · cases hgn' : g n <;> simp_all

private lemma lex_prefix_contra {H : Set (ℕ → Bool)}
    (hwf : WellFounded (fun a b : H ↦ BinarySeqLexLt a.1 b.1))
    {x₁ x₂ : H} (hlt : BinarySeqLexLt x₁.1 x₂.1)
    (h1 : {y : H | BinarySeqLexLt x₁.1 y.1}.Nonempty)
    (h2 : {y : H | BinarySeqLexLt x₂.1 y.1}.Nonempty)
    (heq : List.ofFn (fun i : Fin (hwf.min_mem _ h1).choose ↦ x₁.1 i.1) =
      List.ofFn (fun i : Fin (hwf.min_mem _ h2).choose ↦ x₂.1 i.1)) : False := by
  have hy₁ := hwf.min_mem _ h1; have hy₂ := hwf.min_mem _ h2
  set n₁ := hy₁.choose; set n₂ := hy₂.choose
  have hn_eq : n₁ = n₂ := by simpa [List.length_ofFn] using congrArg List.length heq
  have hx_agree : ∀ i < n₁, x₂.1 i = x₁.1 i := fun i hi ↦ by
    have hget : (List.ofFn fun j : Fin n₁ ↦ x₁.1 j.1)[i]'(by simp [hi]) =
        (List.ofFn fun j : Fin n₂ ↦ x₂.1 j.1)[i]'(by simp [← hn_eq, hi]) := by congr 1
    simpa using hget.symm
  exact hwf.not_lt_min {y : H | BinarySeqLexLt x₁.1 y.1} (x := x₂) hlt
    ⟨n₁, fun i hi ↦ (hx_agree i hi).trans (hy₁.choose_spec.1 i hi),
      hn_eq ▸ hy₂.choose_spec.2.1, hy₁.choose_spec.2.2⟩

/-- Any subset of `ℕ → Bool` well-ordered by `BinarySeqLexLt` is countable. -/
theorem sierpinski_countable_of_wellFounded_lexLt {H : Set (ℕ → Bool)}
    (hwf : WellFounded (fun a b : H ↦ BinarySeqLexLt a.1 b.1)) : H.Countable := by
  classical
  let U : H → Set H := fun x ↦ {y : H | BinarySeqLexLt x.1 y.1}
  let enc : H → Option (List Bool) := fun x ↦
    if hne : (U x).Nonempty then
      some (List.ofFn fun i : Fin (hwf.min_mem (U x) hne).choose ↦ x.1 i.1)
    else none
  have henc_inj : Injective enc := fun x₁ x₂ heq ↦ by
    by_contra hne
    have step : ∀ {a b : H}, BinarySeqLexLt a.1 b.1 → enc a = enc b → False :=
      fun {a b} hlt heq' ↦ by
      have ha : (U a).Nonempty := ⟨b, hlt⟩
      by_cases hb : (U b).Nonempty
      · simp only [enc, ha, hb, ↓reduceDIte, Option.some.injEq] at heq'
        exact lex_prefix_contra hwf hlt ha hb heq'
      · simp [enc, ha, hb] at heq'
    rcases binarySeqLexLt_trichotomous x₁.1 x₂.1 with hlt | heqv | hgt
    · exact step hlt heq
    · exact hne (Subtype.ext heqv)
    · exact step hgt heq.symm
  exact Set.countable_coe_iff.mp (Function.Injective.countable henc_inj)

/-- Any subset of `ℕ → Bool` well-ordered by the reverse lexicographic order is countable. -/
theorem sierpinski_countable_of_wellFounded_lexGt {H : Set (ℕ → Bool)}
    (hwf : WellFounded (fun a b : H ↦ BinarySeqLexLt b.1 a.1)) : H.Countable := by
  let flip : (ℕ → Bool) → (ℕ → Bool) := fun f n ↦ !(f n)
  have hflip_inj : Injective flip := fun f g h ↦ funext fun n ↦ by
    have hn := congrFun h n; cases hfn : f n <;> cases hgn : g n <;> simp_all [flip]
  let invFlip : (flip '' H) → H := fun z ↦ ⟨z.2.choose, z.2.choose_spec.1⟩
  have hwf' : WellFounded (fun a b : (flip '' H) ↦ BinarySeqLexLt a.1 b.1) :=
    Subrelation.wf (r := InvImage (fun a b : H ↦ BinarySeqLexLt b.1 a.1) invFlip)
      (fun {w z} hlt ↦ by
        change BinarySeqLexLt (invFlip z).1 (invFlip w).1; rw [← binarySeqLexLt_flip_iff]
        change BinarySeqLexLt (flip (invFlip w).1) (flip (invFlip z).1)
        rwa [w.2.choose_spec.2, z.2.choose_spec.2]) (InvImage.wf invFlip hwf)
  exact ((sierpinski_countable_of_wellFounded_lexLt hwf').preimage hflip_inj).mono
    (Set.subset_preimage_image flip H)

/-- **Sierpiński's Lexicographic Well-Ordering Obstruction**: no uncountable subset of `ℕ → Bool`
can be well-ordered by either `BinarySeqLexLt` or its reverse. -/
theorem sierpinski_not_uncountable_wellOrder_lex {H : Set (ℕ → Bool)} (hH : ¬ H.Countable) :
    ¬ WellFounded (fun a b : H ↦ BinarySeqLexLt a.1 b.1) ∧
    ¬ WellFounded (fun a b : H ↦ BinarySeqLexLt b.1 a.1) :=
  ⟨fun hwf ↦ hH (sierpinski_countable_of_wellFounded_lexLt hwf),
   fun hwf ↦ hH (sierpinski_countable_of_wellFounded_lexGt hwf)⟩

/-- **Sierpiński's Continuum Coloring (`2^{ℵ₀} ↛ (ℵ₁)^2_2`)**: in every universe `u`, there is
a `2`-coloring of the pairs of a set of cardinality `2 ^ ℵ₀` with no monochromatic subset of
cardinality `ℵ₁`. -/
theorem sierpinski_continuum_notArrow_omega1Two :
    ¬ Cardinal.PartitionArrow ((2 : Cardinal.{u}) ^ ℵ₀) (Cardinal.aleph.{u} 1) 2 2 := by
  rw [Cardinal.partitionArrow_iff]; intro h
  let X := ULift.{u} (ℕ → Bool)
  have hX : #X = (2 : Cardinal.{u}) ^ ℵ₀ := by
    rw [Cardinal.mk_uLift, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]; simp
  classical
  let c : {s : Finset X // s.card = 2} → Fin 2 := fun s ↦
    if ∃ a ∈ s.1, ∃ b ∈ s.1, WellOrderingRel a b ∧ BinarySeqLexLt a.down b.down then 0 else 1
  obtain ⟨H, hHcard, hHmono⟩ := h X hX c
  obtain ⟨col, hcol⟩ := Set.isMonochromatic_iff.mp hHmono
  have hc_pair : ∀ {a b : X}, (hab : WellOrderingRel a b) → a ∈ H → b ∈ H →
      c ⟨{a, b}, Finset.card_pair (fun heq ↦ irrefl_of WellOrderingRel b (heq ▸ hab))⟩ = col :=
    fun _ ha hb ↦ hcol _ fun _ hz ↦ (Finset.mem_insert.mp (Finset.mem_coe.mp hz)).elim
      (fun h ↦ h ▸ ha) (fun h ↦ (Finset.mem_singleton.mp h) ▸ hb)
  have hdown_not_cnt : ¬ (ULift.down '' H : Set (ℕ → Bool)).Countable := fun hcnt ↦ by
    have himg : Injective (fun x : H ↦ (⟨x.1.down, x.1, x.2, rfl⟩ : ULift.down '' H)) :=
      fun a b hab ↦ Subtype.ext (ULift.ext (congrArg Subtype.val hab))
    have hH_le : #H ≤ Cardinal.lift.{u} #(ULift.down '' H : Set (ℕ → Bool)) := by
      simpa only [Cardinal.lift_id'] using Cardinal.lift_mk_le.{0, u, 0}.mpr ⟨⟨_, himg⟩⟩
    exact Cardinal.aleph0_lt_aleph_one.{u}.not_ge (hHcard ▸ hH_le.trans
      (Cardinal.lift_aleph0.{u, 0} ▸
        Cardinal.lift_le.mpr (Cardinal.le_aleph0_iff_set_countable.mpr hcnt)))
  have hobs := sierpinski_not_uncountable_wellOrder_lex hdown_not_cnt
  have hwo_sub : ∀ {r : ULift.down '' H → ULift.down '' H → Prop},
      (∀ x y : ULift.down '' H, WellOrderingRel (ULift.up.{u} x.1) (ULift.up.{u} y.1) → r x y) →
      (∀ x y, r x y → ¬ r y x) → (∀ x, ¬ r x x) →
      WellFounded (fun a b : ULift.down '' H ↦ r a b) := fun hr hsym hirr ↦
    Subrelation.wf (r := fun a b : ULift.down '' H ↦
        WellOrderingRel (ULift.up.{u} a.1) (ULift.up.{u} b.1)) (fun {y x} hyx ↦ by
      rcases trichotomous_of WellOrderingRel (ULift.up.{u} y.1) (ULift.up.{u} x.1) with h | h | h
      · exact h
      · exact False.elim (hirr x ((Subtype.ext (congrArg ULift.down h)) ▸ hyx))
      · exact False.elim (hsym y x hyx (hr x y h)))
      (InvImage.wf (fun a : ULift.down '' H ↦ ULift.up.{u} a.1)
        (inferInstance : IsWellOrder X WellOrderingRel).wf)
  obtain rfl | rfl : col = 0 ∨ col = 1 := by omega
  · refine hobs.1 (hwo_sub (fun ⟨_, xa, hxa, rfl⟩ ⟨_, xb, hxb, rfl⟩ hab ↦ ?_)
        (fun _ _ ↦ binarySeqLexLt_asymm) (fun x ↦ binarySeqLexLt_irrefl x.1))
    by_contra hnot
    refine Fin.zero_ne_one ((hc_pair hab hxa hxb).symm.trans (ite_eq_right_iff.mpr fun h ↦
      False.elim ?_))
    obtain ⟨u, hu, v, hv, huv, hlex⟩ := h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact irrefl_of WellOrderingRel _ huv
    · exact hnot hlex
    · exact asymm_of WellOrderingRel hab huv
    · exact irrefl_of WellOrderingRel _ huv
  · refine hobs.2 (hwo_sub (fun ⟨_, xa, hxa, rfl⟩ ⟨_, xb, hxb, rfl⟩ hab ↦ ?_)
        (fun _ _ h1 h2 ↦ binarySeqLexLt_asymm h2 h1) (fun x ↦ binarySeqLexLt_irrefl x.1))
    have hnot : ¬ BinarySeqLexLt xa.down xb.down := fun hlex ↦ Fin.zero_ne_one
      ((ite_eq_left_iff.mpr fun hnot_hex ↦ False.elim (hnot_hex ⟨xa, by simp, xb, by simp, hab,
        hlex⟩)).symm.trans (hc_pair hab hxa hxb))
    have hne : xa.down ≠ xb.down := fun heq ↦ irrefl_of WellOrderingRel xb (ULift.ext heq ▸ hab)
    exact (binarySeqLexLt_trichotomous xa.down xb.down).elim (fun h ↦ False.elim (hnot h))
      fun h ↦ h.elim (fun h' ↦ False.elim (hne h')) id

/-- Sierpiński's negative relation in unbalanced notation: `(2^{ℵ₀}) ↛ (ℵ₁, ℵ₁)^2`, contrasting
with Dushnik–Miller's `(2^{ℵ₀}) → (2^{ℵ₀}, ℵ₀)^2`. -/
theorem sierpinski_continuum_notUnbalancedArrow :
    ¬ UnbalancedPartitionArrow ((2 : Cardinal.{u}) ^ ℵ₀) (Cardinal.aleph.{u} 1)
      (Cardinal.aleph.{u} 1) :=
  fun h ↦ sierpinski_continuum_notArrow_omega1Two
    (unbalancedPartitionArrow_self_iff_partitionArrow.mp h)

/-- Continuum specialization using `ℶ_ 1 = 2 ^ ℵ₀` in any universe `u`: `ℶ_ 1 ↛ (ℵ₁)^2_2`. -/
theorem sierpinski_bethOne_notArrow_omega1Two :
    ¬ Cardinal.PartitionArrow (ℶ_ (1 : Ordinal.{u})) (Cardinal.aleph.{u} 1) 2 2 := by
  have hb : (ℶ_ (1 : Ordinal.{u})) = (2 : Cardinal.{u}) ^ ℵ₀ := by
    rw [← _root_.zero_add (1 : Ordinal.{u}), Cardinal.beth_add_one, Cardinal.beth_zero]
  rw [hb]
  exact sierpinski_continuum_notArrow_omega1Two.{u}

/-! ## Section 3: Specker's Ordinal Partition Theorem `ω² → (ω², m)^2` -/

private noncomputable def freeNatUF : Ultrafilter ℕ :=
  Ultrafilter.of Filter.cofinite

private lemma mem_freeNatUF_Ioi (n : ℕ) : Set.Ioi n ∈ (freeNatUF : Filter ℕ) := by
  refine Ultrafilter.of_le Filter.cofinite ?_
  rw [Filter.mem_cofinite, show (Set.Ioi n)ᶜ = Set.Iic n from Set.ext fun _ ↦ by simp]
  exact Set.finite_Iic n

private noncomputable def ufMaj (p : ℕ → Fin 2) : Fin 2 := by
  classical
  exact if {x : ℕ | p x = 0} ∈ (freeNatUF : Filter ℕ) then 0 else 1

private lemma ufMaj_spec (p : ℕ → Fin 2) : ∀ᶠ x in (freeNatUF : Filter ℕ), p x = ufMaj p := by
  classical
  dsimp only [ufMaj]
  by_cases h : {x : ℕ | p x = 0} ∈ (freeNatUF : Filter ℕ)
  · rwa [ite_eq_left_iff.mpr (fun h' ↦ False.elim (h' h))]
  · rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h'))]
    filter_upwards [(Ultrafilter.mem_or_compl_mem freeNatUF _).resolve_left h] with x hx
    have := (p x).isLt; have : p x ≠ 0 := hx; omega

private lemma ufMaj_eq_iff {p : ℕ → Fin 2} {v : Fin 2} :
    ufMaj p = v ↔ ∀ᶠ x in (freeNatUF : Filter ℕ), p x = v := by
  refine ⟨fun h ↦ h ▸ ufMaj_spec p, fun h ↦ ?_⟩
  obtain ⟨_, hx1, hx2⟩ := Filter.nonempty_of_mem ((ufMaj_spec p).and h)
  exact hx1.symm.trans hx2

private lemma uf_eventually_eq_one_of_ne_zero {p : ℕ → Fin 2}
    (h : ¬ ∀ᶠ x in (freeNatUF : Filter ℕ), p x = 0) :
    ∀ᶠ x in (freeNatUF : Filter ℕ), p x = 1 := by
  filter_upwards [Ultrafilter.eventually_not.mpr h] with x hx; have := (p x).isLt; omega

private lemma filter_ite_mem {α : Type*} {F : Filter α} {p : Prop} [Decidable p]
    {S : Set α} (h : p → S ∈ F) : (if p then S else Set.univ) ∈ F := by
  split_ifs with hp
  · exact h hp
  · exact Filter.univ_mem

private lemma fin_snoc_pairs {k : ℕ} {P : Fin (k + 1) → Fin (k + 1) → Prop}
    (hprev : ∀ i j : Fin k, i < j → P i.castSucc j.castSucc)
    (hlast : ∀ i : Fin k, P i.castSucc (Fin.last k)) :
    ∀ i j : Fin (k + 1), i < j → P i j := by
  intro i j hij; revert hij
  refine Fin.lastCases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
  · revert hij; exact Fin.lastCases (fun h ↦ absurd h (lt_irrefl _)) (fun i' _ ↦ hlast i') i
  · revert hij; exact Fin.lastCases (fun h ↦ absurd h (not_lt.mpr (Fin.le_last _)))
      (fun i' hij ↦ hprev i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)) i

private lemma exists_one_clique_of_fwd {d : ℕ → ℕ → ℕ → ℕ → Fin 2} {σ : ℕ → ℕ} {m : ℕ}
    (hfwd : ∀ r s : ℕ, r < s → s < m →
      ∀ᶠ x in (freeNatUF : Filter ℕ), ∀ᶠ y in (freeNatUF : Filter ℕ), d (σ r) x (σ s) y = 1) :
    ∃ x : Fin m → ℕ, ∀ i j : Fin m, i < j → d (σ i.1) (x i) (σ j.1) (x j) = 1 := by
  classical
  have hstep : ∀ k ≤ m, ∃ x : Fin k → ℕ,
      (∀ i j : Fin k, i < j → d (σ i.1) (x i) (σ j.1) (x j) = 1) ∧
      (∀ i : Fin k, ∀ s : ℕ, k ≤ s → s < m →
        ∀ᶠ y in (freeNatUF : Filter ℕ), d (σ i.1) (x i) (σ s) y = 1) := by
    intro k hk; induction k with
    | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨x, hx_cl, hx_fut⟩ := ih (Nat.le_of_succ_le hk)
      have hS₁ := Filter.iInter_mem.mpr fun i : Fin k ↦ hx_fut i k le_rfl hk
      have hS₂ := Filter.iInter_mem.mpr fun s : Fin m ↦
        filter_ite_mem (F := (freeNatUF : Filter ℕ)) fun hks ↦ hfwd k s.1 hks s.2
      obtain ⟨xk, hxk₁, hxk₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem hS₁ hS₂)
      refine ⟨Fin.snoc x xk, fin_snoc_pairs
          (fun i' j' hij ↦ by
            simp only [Fin.snoc_castSucc, Fin.val_castSucc]; exact hx_cl i' j' hij)
          (fun i' ↦ by
            simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
            exact Set.mem_iInter.mp hxk₁ i'),
          Fin.lastCases (fun s hks hsm ↦ by
            have hmem := Set.mem_iInter.mp hxk₂ ⟨s, hsm⟩; dsimp only at hmem
            simp only [Fin.snoc_last, Fin.val_last]
            rwa [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_of_succ_le hks) h] at hmem)
          (fun i' s hks hsm ↦ by
            simp only [Fin.snoc_castSucc, Fin.val_castSucc]
            exact hx_fut i' s (Nat.le_of_succ_le hks) hsm)⟩
  obtain ⟨x, hx, -⟩ := hstep m le_rfl; exact ⟨x, hx⟩

private lemma exists_one_clique_of_bwd {d : ℕ → ℕ → ℕ → ℕ → Fin 2} {σ : ℕ → ℕ} {m : ℕ}
    (hd_symm : ∀ a x b y, d a x b y = d b y a x)
    (hbwd : ∀ r s : ℕ, r < s → s < m →
      ∀ᶠ y in (freeNatUF : Filter ℕ), ∀ᶠ x in (freeNatUF : Filter ℕ), d (σ r) x (σ s) y = 1) :
    ∃ x : Fin m → ℕ, ∀ i j : Fin m, i < j → d (σ i.1) (x i) (σ j.1) (x j) = 1 := by
  let d' : ℕ → ℕ → ℕ → ℕ → Fin 2 := fun r x s y ↦ d (σ (m - 1 - r)) x (σ (m - 1 - s)) y
  obtain ⟨x', hx'⟩ := exists_one_clique_of_fwd (d := d') (σ := id) (m := m) fun r s hrs hsm ↦ by
    filter_upwards [hbwd (m - 1 - s) (m - 1 - r) (by omega) (by omega)] with x hx
    filter_upwards [hx] with y hy; simpa [d'] using (hd_symm _ _ _ _).symm.trans hy
  refine ⟨fun i ↦ x' i.rev, fun i j hij ↦ ?_⟩
  have h := hx' j.rev i.rev (Fin.rev_lt_rev.mpr hij); dsimp only [d', id_eq] at h
  rw [show m - 1 - i.rev.1 = i.1 by rw [Fin.val_rev]; omega,
    show m - 1 - j.rev.1 = j.1 by rw [Fin.val_rev]; omega, hd_symm] at h; exact h

private lemma exists_one_clique_of_not_good {d : ℕ → ℕ → ℕ → ℕ → Fin 2} {σ : ℕ → ℕ} {m : ℕ}
    (J₀ : Set ℕ) (hJ₀c : J₀ᶜ ∈ (freeNatUF : Filter ℕ))
    (hbad : ∀ i ∈ J₀ᶜ, ∀ᶠ x in (freeNatUF : Filter ℕ), ∀ᶠ j in (freeNatUF : Filter ℕ),
      ∀ᶠ y in (freeNatUF : Filter ℕ), d (σ i) x (σ j) y = 1) :
    ∃ (idx x : Fin m → ℕ), StrictMono idx ∧
      ∀ i j : Fin m, i < j → d (σ (idx i)) (x i) (σ (idx j)) (x j) = 1 := by
  have hstep : ∀ k ≤ m, ∃ (idx x : Fin k → ℕ), StrictMono idx ∧ (∀ i, idx i ∈ J₀ᶜ) ∧
      (∀ i j : Fin k, i < j → d (σ (idx i)) (x i) (σ (idx j)) (x j) = 1) ∧
      (∀ i : Fin k, ∀ᶠ j in (freeNatUF : Filter ℕ), ∀ᶠ y in (freeNatUF : Filter ℕ),
        d (σ (idx i)) (x i) (σ j) y = 1) := by
    intro k hk; induction k with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨idx, x, hidx_m, hidx_c, hx_cl, hx_fut⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨jk, ⟨hjk_c, hjk_gt⟩, hjk_fut⟩ := Filter.nonempty_of_mem (Filter.inter_mem
        (Filter.inter_mem hJ₀c (Filter.iInter_mem.mpr fun i ↦ mem_freeNatUF_Ioi (idx i)))
        (Filter.iInter_mem.mpr hx_fut))
      obtain ⟨xk, hxk_cl, hxk_fut⟩ := Filter.nonempty_of_mem (Filter.inter_mem
        (Filter.iInter_mem.mpr fun i ↦ Set.mem_iInter.mp hjk_fut i) (hbad jk hjk_c))
      refine ⟨Fin.snoc idx jk, Fin.snoc x xk,
        fin_snoc_pairs (fun i' j' h ↦ by simp only [Fin.snoc_castSucc]; exact hidx_m h)
          (fun i' ↦ by
            simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact Set.mem_iInter.mp hjk_gt i'),
        Fin.lastCases (by simp only [Fin.snoc_last]; exact hjk_c)
          (fun i' ↦ by simp only [Fin.snoc_castSucc]; exact hidx_c i'),
        fin_snoc_pairs (fun i' j' h ↦ by simp only [Fin.snoc_castSucc]; exact hx_cl i' j' h)
          (fun i' ↦ by
            simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact Set.mem_iInter.mp hxk_cl i'),
        Fin.lastCases (by simp only [Fin.snoc_last]; exact hxk_fut)
          (fun i' ↦ by simp only [Fin.snoc_castSucc]; exact hx_fut i')⟩
  obtain ⟨idx, x, hidx, -, hx, -⟩ := hstep m le_rfl; exact ⟨idx, x, hidx, hx⟩

private structure SpeckerState (d : ℕ → ℕ → ℕ → ℕ → Fin 2) (σ : ℕ → ℕ)
    (J₀ : Set ℕ) (n : ℕ) where
  k : ℕ → ℕ
  x : ℕ → ℕ → ℕ
  hk_mono : ∀ r s, r < s → s < n → k r < k s
  hk_mem : ∀ r < n, k r ∈ J₀
  hx_mono : ∀ r t₁ t₂, t₁ < t₂ → r + t₂ < n → x r t₁ < x r t₂
  hx_good : ∀ r t, r + t < n →
    ∀ᶠ j in (freeNatUF : Filter ℕ), ∀ᶠ y in (freeNatUF : Filter ℕ), d (σ (k r)) (x r t) (σ j) y = 0
  hx_zero : ∀ r s t u, r < s → r + t < n → s + u < n → d (σ (k r)) (x r t) (σ (k s)) (x s u) = 0
  hx_fwd : ∀ r s t, r < s → r + t < n → s < n →
    ∀ᶠ y in (freeNatUF : Filter ℕ), d (σ (k r)) (x r t) (σ (k s)) y = 0
  hx_bwd : ∀ r s u, r < s → s + u < n →
    ∀ᶠ z in (freeNatUF : Filter ℕ), d (σ (k r)) z (σ (k s)) (x s u) = 0

private def SpeckerAct (n m' r t : ℕ) : Prop :=
  r + t < n ∨ (r < m' ∧ r + t = n)

private lemma specker_step_exists {d : ℕ → ℕ → ℕ → ℕ → Fin 2} {σ : ℕ → ℕ} {J₀ : Set ℕ}
    (hJ₀ : J₀ ∈ (freeNatUF : Filter ℕ))
    (hJ₀_spec : ∀ i ∈ J₀, ∀ᶠ x in (freeNatUF : Filter ℕ), ∀ᶠ j in (freeNatUF : Filter ℕ),
      ∀ᶠ y in (freeNatUF : Filter ℕ), d (σ i) x (σ j) y = 0)
    (hfwd : ∀ a b, a < b →
      ∀ᶠ x in (freeNatUF : Filter ℕ), ∀ᶠ y in (freeNatUF : Filter ℕ), d (σ a) x (σ b) y = 0)
    (hbwd : ∀ a b, a < b →
      ∀ᶠ y in (freeNatUF : Filter ℕ), ∀ᶠ x in (freeNatUF : Filter ℕ), d (σ a) x (σ b) y = 0)
    {n : ℕ} (st : SpeckerState d σ J₀ n) :
    ∃ st' : SpeckerState d σ J₀ (n + 1),
      (∀ r < n, st'.k r = st.k r) ∧ (∀ r t, r + t < n → st'.x r t = st.x r t) := by
  classical
  obtain ⟨kn, ⟨hkn_J, hkn_gt⟩, hkn_fut⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Filter.inter_mem hJ₀ (Filter.iInter_mem.mpr fun r : Fin n ↦ mem_freeNatUF_Ioi (st.k r.1)))
    (Filter.iInter_mem.mpr fun r : Fin n ↦
      Filter.iInter_mem.mpr fun t : Fin (n - r.1) ↦ st.hx_good r.1 t.1 (by omega)))
  let k' : ℕ → ℕ := fun r ↦ if r < n then st.k r else kn
  have hk'_eq : ∀ r < n, k' r = st.k r := fun r hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd hr h
  have hk'_n : k' n = kn := ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl n)
  have hk'_mono : ∀ r s, r < s → s ≤ n → k' r < k' s := by
    intro r s hrs hsn
    rcases lt_or_eq_of_le hsn with h | h
    · rw [hk'_eq r (hrs.trans h), hk'_eq s h]
      exact st.hk_mono r s hrs h
    · subst h
      rw [hk'_eq r hrs, hk'_n]
      exact Set.mem_iInter.mp hkn_gt ⟨r, hrs⟩
  have hk'_mem : ∀ r ≤ n, k' r ∈ J₀ := fun r hr ↦
    (lt_or_eq_of_le hr).elim (fun h ↦ by rw [hk'_eq r h]; exact st.hk_mem r h)
      (fun h ↦ by subst h; rw [hk'_n]; exact hkn_J)
  have hact0 : ∀ {r t}, SpeckerAct n 0 r t → r + t < n :=
    fun h ↦ h.elim id fun h0 ↦ absurd h0.1 (Nat.not_lt_zero _)
  have hloop : ∀ m' ≤ n + 1, ∃ x' : ℕ → ℕ → ℕ,
      (∀ r t, r + t < n → x' r t = st.x r t) ∧
      (∀ r t₁ t₂, t₁ < t₂ → SpeckerAct n m' r t₂ → x' r t₁ < x' r t₂) ∧
      (∀ r t, SpeckerAct n m' r t → ∀ᶠ j in (freeNatUF : Filter ℕ),
        ∀ᶠ y in (freeNatUF : Filter ℕ), d (σ (k' r)) (x' r t) (σ j) y = 0) ∧
      (∀ r s t, r < s → SpeckerAct n m' r t → s ≤ n →
        ∀ᶠ y in (freeNatUF : Filter ℕ), d (σ (k' r)) (x' r t) (σ (k' s)) y = 0) ∧
      (∀ r s u, r < s → SpeckerAct n m' s u →
        ∀ᶠ z in (freeNatUF : Filter ℕ), d (σ (k' r)) z (σ (k' s)) (x' s u) = 0) ∧
      (∀ r s t u, r < s → SpeckerAct n m' r t → SpeckerAct n m' s u →
        d (σ (k' r)) (x' r t) (σ (k' s)) (x' s u) = 0) := by
    intro m' hm'; induction m' with
    | zero =>
      refine ⟨st.x, fun _ _ _ ↦ rfl, fun r t₁ t₂ h₁₂ h ↦ st.hx_mono r t₁ t₂ h₁₂ (hact0 h),
        fun r t h ↦ by have := hact0 h; rw [hk'_eq r (by omega)]; exact st.hx_good r t this,
        fun r s t hrs h hsn ↦ by
          have hrt := hact0 h; rw [hk'_eq r (by omega)]
          exact (lt_or_eq_of_le hsn).elim
            (fun hlt ↦ by rw [hk'_eq s hlt]; exact st.hx_fwd r s t hrs hrt hlt)
            (fun heq ↦ by subst heq; rw [hk'_n]
                          exact Set.mem_iInter.mp (Set.mem_iInter.mp hkn_fut ⟨r, by omega⟩) ⟨t,
                            by dsimp; omega⟩),
        fun r s u hrs h ↦ by have := hact0 h; rw [hk'_eq r (by omega), hk'_eq s (by omega)]
                             exact st.hx_bwd r s u hrs this,
        fun r s t u hrs hr hs ↦ by
          have := hact0 hr; have := hact0 hs; rw [hk'_eq r (by omega), hk'_eq s (by omega)]
          exact st.hx_zero r s t u hrs (hact0 hr) (hact0 hs)⟩
    | succ m' ih =>
      obtain ⟨xc, hxc_eq, hxc_m, hxc_g, hxc_f, hxc_b, hxc_z⟩ := ih (Nat.le_of_succ_le hm')
      have hm'_le : m' ≤ n := Nat.le_of_lt_succ hm'
      have hS₁ := Filter.iInter_mem.mpr fun t : Fin (n - m') ↦ mem_freeNatUF_Ioi (xc m' t.1)
      have hS₂ := hJ₀_spec (k' m') (hk'_mem m' hm'_le)
      have hS₃ := Filter.iInter_mem.mpr fun q : Fin m' ↦ Filter.iInter_mem.mpr
        fun t : Fin (n - q.1 + 1) ↦ hxc_f q.1 m' t.1 q.2
          ((Nat.lt_or_eq_of_le (show q.1 + t.1 ≤
            n by omega)).elim Or.inl fun h ↦ Or.inr ⟨q.2, h⟩) hm'_le
      have hS₄ := Filter.iInter_mem.mpr fun s : Fin (n + 1) ↦ Filter.iInter_mem.mpr
        fun u : Fin (n - s.1) ↦ filter_ite_mem (F := (freeNatUF : Filter ℕ)) fun hms ↦
          hxc_b m' s.1 u.1 hms (Or.inl (by have := u.2; omega))
      have hS₅ := Filter.iInter_mem.mpr fun s : Fin (n + 1) ↦
        filter_ite_mem (F := (freeNatUF : Filter ℕ))
          fun hms ↦ hfwd (k' m') (k' s.1) (hk'_mono m' s.1 hms (Nat.le_of_lt_succ s.2))
      have hS₆ := Filter.iInter_mem.mpr fun q : Fin m' ↦
        hbwd (k' q.1) (k' m') (hk'_mono q.1 m' q.2 hm'_le)
      obtain ⟨ym, ⟨⟨⟨⟨⟨hy₁, hy₂⟩, hy₃⟩, hy₄⟩, hy₅⟩, hy₆⟩⟩ := Filter.nonempty_of_mem
        (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
          (Filter.inter_mem hS₁ hS₂) hS₃) hS₄) hS₅) hS₆)
      let x' : ℕ → ℕ → ℕ := fun r t ↦ if r = m' ∧ t = n - m' then ym else xc r t
      have hx'_old : ∀ r t, SpeckerAct n m' r t → x' r t = xc r t := fun r t h ↦
        ite_eq_right_iff.mpr fun ⟨hr, ht⟩ ↦ by rcases h with h | ⟨h, _⟩ <;> omega
      have hx'_new : x' m' (n - m') = ym := ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h
      have hsplit : ∀ {r t}, SpeckerAct n (m' + 1) r t →
          SpeckerAct n m' r t ∨ (r = m' ∧ t = n - m') := fun h ↦
        h.elim (fun h' ↦ Or.inl (Or.inl h')) fun ⟨hr, heq⟩ ↦
          (lt_or_eq_of_le (Nat.le_of_lt_succ hr)).elim (fun h' ↦ Or.inl (Or.inr ⟨h', heq⟩))
            fun h' ↦ Or.inr ⟨h', by omega⟩
      refine ⟨x', fun r t h ↦ (hx'_old r t (Or.inl h)).trans (hxc_eq r t h),
        fun r t₁ t₂ h₁₂ h ↦ by
          rcases hsplit h with ho | ⟨hr, ht⟩
          · rw [hx'_old r t₁ (ho.elim (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inl (by omega))),
              hx'_old r t₂ ho]; exact hxc_m r t₁ t₂ h₁₂ ho
          · subst hr; rw [ht, hx'_new, hx'_old _ t₁ (Or.inl (by omega))]
            exact Set.mem_iInter.mp hy₁ ⟨t₁, by omega⟩,
        fun r t h ↦ (hsplit h).elim (fun ho ↦ by rw [hx'_old r t ho]; exact hxc_g r t ho)
          (fun ⟨hr, ht⟩ ↦ by subst hr; rw [ht, hx'_new]; exact hy₂),
        fun r s t hrs h hsn ↦ (hsplit h).elim
          (fun ho ↦ by rw [hx'_old r t ho]; exact hxc_f r s t hrs ho hsn)
          (fun ⟨hr, ht⟩ ↦ by
            subst hr; rw [ht, hx'_new]
            have hm := Set.mem_iInter.mp hy₅ ⟨s, Nat.lt_succ_of_le hsn⟩
            dsimp only at hm; rwa [ite_eq_left_iff.mpr fun h' ↦ absurd hrs h'] at hm),
        fun r s u hrs h ↦ (hsplit h).elim
          (fun ho ↦ by rw [hx'_old s u ho]; exact hxc_b r s u hrs ho)
          (fun ⟨hs, hu⟩ ↦ by subst hs; rw [hu, hx'_new]; exact Set.mem_iInter.mp hy₆ ⟨r, hrs⟩),
        fun r s t u hrs hr hs ↦ ?_⟩
      rcases hsplit hs with hso | ⟨rfl, hu⟩
      · rcases hsplit hr with hro | ⟨rfl, ht⟩
        · rw [hx'_old r t hro, hx'_old s u hso]; exact hxc_z r s t u hrs hro hso
        · have hsu : s + u < n := hso.elim id fun ⟨_, _⟩ ↦ by omega
          rw [ht, hx'_new, hx'_old s u hso]
          have hm := Set.mem_iInter.mp (Set.mem_iInter.mp hy₄ ⟨s, by omega⟩) ⟨u, by dsimp; omega⟩
          dsimp only at hm; rwa [ite_eq_left_iff.mpr fun h' ↦ absurd hrs h'] at hm
      · have hro : SpeckerAct n s r t :=
          (hsplit hr).elim id fun ⟨heq, _⟩ ↦ absurd (heq ▸ hrs) (lt_irrefl _)
        have hrt : r + t ≤ n := hro.elim le_of_lt (fun h ↦ h.2.le)
        rw [hu, hx'_new, hx'_old r t hro]
        exact Set.mem_iInter.mp (Set.mem_iInter.mp hy₃ ⟨r, hrs⟩) ⟨t, by dsimp; omega⟩
  obtain ⟨x', hx'_eq, hx'_m, hx'_g, hx'_f, hx'_b, hx'_z⟩ := hloop (n + 1) le_rfl
  have hact : ∀ {r t}, r + t < n + 1 → SpeckerAct n (n + 1) r t := fun h ↦
    (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim Or.inl fun heq ↦ Or.inr ⟨by omega, heq⟩
  exact ⟨⟨k', x', fun r s hrs hsn ↦ hk'_mono r s hrs (Nat.le_of_lt_succ hsn),
    fun r hr ↦ hk'_mem r (Nat.le_of_lt_succ hr), fun r t₁ t₂ h₁₂ h ↦ hx'_m r t₁ t₂ h₁₂ (hact h),
    fun r t h ↦ hx'_g r t (hact h),
      fun r s t u hrs hrt hsu ↦ hx'_z r s t u hrs (hact hrt) (hact hsu),
    fun r s t hrs hrt hsn ↦ hx'_f r s t hrs (hact hrt) (Nat.le_of_lt_succ hsn),
    fun r s u hrs hsu ↦ hx'_b r s u hrs (hact hsu)⟩, hk'_eq, hx'_eq⟩

private lemma specker_natLex_aux (m : ℕ) (c : {s : Finset (ℕ ×ₗ ℕ) // s.card = 2} → Fin 2) :
    (∃ H : Set (ℕ ×ₗ ℕ), Ordinal.type (α := H) (· < ·) = (ω : Ordinal.{0}) ^ 2 ∧
      ∀ s : {s : Finset (ℕ ×ₗ ℕ) // s.card = 2}, (s.1 : Set (ℕ ×ₗ ℕ)) ⊆ H → c s = 0) ∨
    (∃ H : Set (ℕ ×ₗ ℕ), Ordinal.type (α := H) (· < ·) = (m : Ordinal.{0}) ∧
      ∀ s : {s : Finset (ℕ ×ₗ ℕ) // s.card = 2}, (s.1 : Set (ℕ ×ₗ ℕ)) ⊆ H → c s = 1) := by
  classical
  let col : (ℕ ×ₗ ℕ) → (ℕ ×ₗ ℕ) → Fin 2 := fun p q ↦
    if h : p ≠ q then c ⟨{p, q}, Finset.card_pair h⟩ else 0
  have hcol_symm : ∀ p q, col p q = col q p := fun p q ↦ by
    dsimp only [col]; split_ifs with h1 h2 h2
    · exact congrArg c (Subtype.ext (Finset.pair_comm p q))
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  by_cases hcliq : ∃ S : Finset (ℕ ×ₗ ℕ), S.card = m ∧ ∀ p ∈ S, ∀ q ∈ S, p ≠ q → col p q = 1
  · obtain ⟨S, hScard, hS1⟩ := hcliq
    refine Or.inr ⟨(S : Set (ℕ ×ₗ ℕ)), by simp [Ordinal.type_fintype, hScard], fun s hs ↦ ?_⟩
    obtain ⟨p, q, hpq, hspq⟩ := Finset.card_eq_two.mp s.2
    have h1 := hS1 p (hs (by simp [hspq])) q (hs (by simp [hspq])) hpq
    dsimp only [col] at h1; split_ifs at h1
    exact (Subtype.ext hspq : s = ⟨{p, q}, Finset.card_pair hpq⟩) ▸ h1
  · have hno : ∀ (g : Fin m → ℕ ×ₗ ℕ), Injective g →
        ¬ ∀ i j : Fin m, i < j → col (g i) (g j) = 1 := fun g hg h1 ↦ by
      refine hcliq ⟨Finset.univ.image g, by rw [Finset.card_image_of_injective _ hg,
          Finset.card_univ, Fintype.card_fin], fun p hp q hq hpq ↦ ?_⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
      exact (lt_trichotomy i j).elim (h1 i j) fun h ↦
        h.elim (fun he ↦ False.elim (hpq (congrArg g he)))
          fun hgt ↦ (hcol_symm _ _).trans (h1 j i hgt)
    have hcol_thin : ∀ a : ℕ, ∃ f : ℕ → ℕ, StrictMono f ∧
        ∀ x y : ℕ, x ≠ y → col (toLex (a, f x)) (toLex (a, f y)) = 0 := fun a ↦ by
      let emb : ℕ ↪ ℕ ×ₗ ℕ :=
        ⟨fun x ↦ toLex (a, x), fun _ _ h ↦ (Prod.ext_iff.mp ((Equiv.injective toLex) h)).2⟩
      obtain ⟨f, hf_mono, hmono⟩ := Set.exists_strictMono_isMonochromatic_range
        (fun s : {s : Finset ℕ // s.card = 2} ↦ c ⟨s.1.map emb, by rw [Finset.card_map, s.2]⟩)
      obtain ⟨i0, hi0⟩ := Set.isMonochromatic_iff.mp hmono
      have hcol_val : ∀ x y : ℕ, x ≠ y → col (toLex (a, f x)) (toLex (a, f y)) = i0 :=
        fun x y hxy ↦ by
        have hfx : f x ≠ f y := fun h ↦ hxy (hf_mono.injective h)
        have hca := hi0 ⟨{f x, f y}, Finset.card_pair hfx⟩ fun z hz ↦
          (Finset.mem_insert.mp (Finset.mem_coe.mp hz)).elim (fun h ↦ h ▸ ⟨_, rfl⟩)
            fun h ↦ (Finset.mem_singleton.mp h) ▸ ⟨_, rfl⟩
        have hne : toLex (a, f x) ≠ toLex (a, f y) := fun h ↦ hfx (emb.injective h)
        dsimp only [col]; split_ifs
        convert hca using 2; simp only [Finset.map_insert, Finset.map_singleton]; rfl
      obtain rfl | rfl : i0 = 0 ∨ i0 = 1 := by omega
      · exact ⟨f, hf_mono, hcol_val⟩
      · exact False.elim (hno (fun i : Fin m ↦ toLex (a, f i.1))
          (fun _ _ h ↦ Fin.ext (hf_mono.injective (emb.injective h)))
          (fun i j hij ↦ hcol_val i.1 j.1 (Nat.ne_of_lt hij)))
    let f : ℕ → ℕ → ℕ := fun a ↦ (hcol_thin a).choose
    have hf_mono : ∀ a, StrictMono (f a) := fun a ↦ (hcol_thin a).choose_spec.1
    have hf_zero : ∀ a x y, x ≠ y → col (toLex (a, f a x)) (toLex (a, f a y)) = 0 :=
      fun a ↦ (hcol_thin a).choose_spec.2
    let d : ℕ → ℕ → ℕ → ℕ → Fin 2 := fun a x b y ↦ col (toLex (a, f a x)) (toLex (b, f b y))
    have hd_symm : ∀ a x b y, d a x b y = d b y a x := fun a x b y ↦ hcol_symm _ _
    let colFwd : ℕ → ℕ → Fin 2 := fun a b ↦ ufMaj (fun x ↦ ufMaj (fun y ↦ d a x b y))
    let colBwd : ℕ → ℕ → Fin 2 := fun a b ↦ ufMaj (fun y ↦ ufMaj (fun x ↦ d a x b y))
    obtain ⟨⟨γ₁, γ₂⟩, σ, hσ_mono, hσ_const⟩ := Set.exists_strictMono_tuple_color
      (fun v : Fin 2 → ℕ ↦ (colFwd (v 0) (v 1), colBwd (v 0) (v 1)))
    have hγ : ∀ r s : ℕ, r < s → colFwd (σ r) (σ s) = γ₁ ∧ colBwd (σ r) (σ s) = γ₂ :=
      fun r s hrs ↦ by
      let v : Fin 2 → ℕ := fun i ↦ if i = 0 then r else s
      have hv : StrictMono v := fun i j hij ↦ by
        obtain rfl : i = 0 := Fin.ext (by omega); obtain rfl : j = 1 :=
          Fin.ext (by omega); simpa [v] using hrs
      simpa [v] using Prod.ext_iff.mp (hσ_const v hv)
    have hno_seq : ∀ (idx : Fin m → ℕ), Injective idx → ∀ x : Fin m → ℕ,
        (∀ i j : Fin m, i < j → d (σ (idx i)) (x i) (σ (idx j)) (x j) = 1) → False :=
      fun idx hidx x hx ↦ hno (fun i ↦ toLex (σ (idx i), f (σ (idx i)) (x i)))
        (fun _ _ h ↦ hidx (hσ_mono.injective (Prod.ext_iff.mp ((Equiv.injective toLex) h)).1)) hx
    have hγ₁ : γ₁ = 0 := by
      by_contra hne; have h1 : γ₁ = 1 := by have := γ₁.isLt; omega
      obtain ⟨x, hx⟩ := exists_one_clique_of_fwd (d := d) (σ := σ) (m := m) fun r s hrs _ ↦ by
        filter_upwards [ufMaj_eq_iff.mp ((hγ r s hrs).1.trans h1)] with x hx
        exact ufMaj_eq_iff.mp hx
      exact hno_seq Fin.val (fun _ _ h ↦ Fin.ext h) x hx
    have hγ₂ : γ₂ = 0 := by
      by_contra hne; have h1 : γ₂ = 1 := by have := γ₂.isLt; omega
      obtain ⟨x, hx⟩ := exists_one_clique_of_bwd hd_symm (σ := σ) (m := m) fun r s hrs _ ↦ by
        filter_upwards [ufMaj_eq_iff.mp ((hγ r s hrs).2.trans h1)] with y hy
        exact ufMaj_eq_iff.mp hy
      exact hno_seq Fin.val (fun _ _ h ↦ Fin.ext h) x hx
    have hfwd₀ : ∀ r s : ℕ, r < s → ∀ᶠ x in (freeNatUF : Filter ℕ),
        ∀ᶠ y in (freeNatUF : Filter ℕ), d (σ r) x (σ s) y = 0 := fun r s hrs ↦ by
      filter_upwards [ufMaj_eq_iff.mp ((hγ r s hrs).1.trans hγ₁)] with x hx
      exact ufMaj_eq_iff.mp hx
    have hbwd₀ : ∀ r s : ℕ, r < s → ∀ᶠ y in (freeNatUF : Filter ℕ),
        ∀ᶠ x in (freeNatUF : Filter ℕ), d (σ r) x (σ s) y = 0 := fun r s hrs ↦ by
      filter_upwards [ufMaj_eq_iff.mp ((hγ r s hrs).2.trans hγ₂)] with y hy
      exact ufMaj_eq_iff.mp hy
    let J₀ : Set ℕ := {i : ℕ | ∀ᶠ x in (freeNatUF : Filter ℕ),
      ∀ᶠ j in (freeNatUF : Filter ℕ), ∀ᶠ y in (freeNatUF : Filter ℕ), d (σ i) x (σ j) y = 0}
    have hJ₀ : J₀ ∈ (freeNatUF : Filter ℕ) := by
      by_contra hnot
      obtain ⟨idx, x, hidx_m, hx_cl⟩ := exists_one_clique_of_not_good J₀
        ((Ultrafilter.mem_or_compl_mem freeNatUF J₀).resolve_left hnot) fun i hi ↦ by
          filter_upwards [Ultrafilter.eventually_not.mpr hi] with x hx
          filter_upwards [Ultrafilter.eventually_not.mpr hx] with j hj
          exact uf_eventually_eq_one_of_ne_zero hj
      exact hno_seq idx hidx_m.injective x hx_cl
    let st₀ : SpeckerState d σ J₀ 0 := ⟨fun _ ↦ 0, fun _ _ ↦ 0,
      fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    let states : ∀ n : ℕ, SpeckerState d σ J₀ n :=
      Nat.rec st₀ (fun _ st ↦ (specker_step_exists hJ₀ (fun _ hi ↦ hi) hfwd₀ hbwd₀ st).choose)
    have hst_k : ∀ {a b r : ℕ}, a ≤ b → r < a → (states b).k r = (states a).k r := by
      intro a b r hab hr; induction hab with
      | refl => rfl
      | step hle ih => exact ((specker_step_exists hJ₀ (fun _ hi ↦ hi) hfwd₀ hbwd₀
          (states _)).choose_spec.1 r (hr.trans_le hle)).trans ih
    have hst_x : ∀ {a b r t : ℕ}, a ≤ b → r + t < a → (states b).x r t = (states a).x r t := by
      intro a b r t hab hrt; induction hab with
      | refl => rfl
      | step hle ih => exact ((specker_step_exists hJ₀ (fun _ hi ↦ hi) hfwd₀ hbwd₀
          (states _)).choose_spec.2 r t (hrt.trans_le hle)).trans ih
    let kSeq : ℕ → ℕ := fun r ↦ (states (r + 1)).k r
    let xSeq : ℕ → ℕ → ℕ := fun r t ↦ (states (r + t + 1)).x r t
    have hkSeq_mono : StrictMono kSeq := fun r s hrs ↦ by
      rw [show kSeq r = (states (s + 1)).k r from (hst_k (by omega) (Nat.lt_succ_self r)).symm]
      exact (states (s + 1)).hk_mono r s hrs (Nat.lt_succ_self s)
    have hxSeq_mono : ∀ r, StrictMono (xSeq r) := fun r t₁ t₂ h₁₂ ↦ by
      rw [show xSeq r t₁ = (states (r + t₂ + 1)).x r t₁ from (hst_x (by omega) (by omega)).symm]
      exact (states (r + t₂ + 1)).hx_mono r t₁ t₂ h₁₂ (by omega)
    let emb : (ℕ ×ₗ ℕ) ↪o (ℕ ×ₗ ℕ) := OrderEmbedding.ofStrictMono
      (fun p ↦ toLex (σ (kSeq (ofLex p).1),
        f (σ (kSeq (ofLex p).1)) (xSeq (ofLex p).1 (ofLex p).2)))
      (fun p q hpq ↦ (Prod.Lex.lt_iff.mp hpq).elim
        (fun h1 ↦ Prod.Lex.lt_iff.mpr (Or.inl (hσ_mono (hkSeq_mono h1))))
        fun ⟨h1, h2⟩ ↦ by dsimp only; rw [h1]; exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,
          hf_mono _ (hxSeq_mono _ h2)⟩))
    refine Or.inl ⟨Set.range emb, ?_, fun s hs ↦ ?_⟩
    · let hiso : (ℕ ×ₗ ℕ) ≃o Set.range emb :=
        { toFun := fun p ↦ ⟨emb p, p, rfl⟩, invFun := fun y ↦ y.2.choose,
          left_inv := fun p ↦ emb.injective (Set.mem_range.mp ⟨p, rfl⟩).choose_spec,
          right_inv := fun y ↦ Subtype.ext y.2.choose_spec, map_rel_iff' :=
            fun {_ _} ↦ emb.le_iff_le }
      rw [← Ordinal.type_eq.mpr ⟨hiso.toRelIsoLT⟩, Ordinal.type_lt_prod_lex, Ordinal.type_nat_lt,
        ← sq]
    · obtain ⟨a, b, hab, hsab⟩ := Finset.card_eq_two.mp s.2
      obtain ⟨p, hp⟩ := (hs (by simp [hsab]) : a ∈ Set.range emb)
      obtain ⟨q, hq⟩ := (hs (by simp [hsab]) : b ∈ Set.range emb)
      subst hp hq; have hpq : p ≠ q := fun h ↦ hab (congrArg emb h)
      have hpair_zero : ∀ r t s' u, r < s' →
          d (σ (kSeq r)) (xSeq r t) (σ (kSeq s')) (xSeq s' u) = 0 := fun r t s' u hrs ↦ by
        let N := max (r + t) (s' + u) + 1; dsimp only [kSeq, xSeq]
        rw [← hst_k (a := r + 1) (b := N) (by omega) (Nat.lt_succ_self r),
          ← hst_k (a := s' + 1) (b := N) (by omega) (Nat.lt_succ_self s'),
          ← hst_x (a := r + t + 1) (b := N) (by omega) (by omega),
          ← hst_x (a := s' + u + 1) (b := N) (by omega) (by omega)]
        exact (states N).hx_zero r s' t u hrs (by omega) (by omega)
      have h0 : col (emb p) (emb q) = 0 := (lt_trichotomy (ofLex p).1 (ofLex q).1).elim
        (fun hlt ↦ hpair_zero _ _ _ _ hlt) fun h ↦ h.elim
          (fun heq ↦ by
            have hne2 : (ofLex p).2 ≠ (ofLex q).2 :=
              fun h2 ↦ hpq ((Equiv.injective ofLex) (Prod.ext heq h2))
            have hemb : ∀ x, emb x = toLex (σ (kSeq (ofLex x).1),
                f (σ (kSeq (ofLex x).1)) (xSeq (ofLex x).1 (ofLex x).2)) := fun _ ↦ rfl
            rw [hemb p, hemb q, heq]; exact hf_zero _ _ _ ((hxSeq_mono _).injective.ne hne2))
          fun hgt ↦ (hcol_symm _ _).trans (hpair_zero _ _ _ _ hgt)
      dsimp only [col] at h0; split_ifs at h0
      exact (Subtype.ext hsab : s = ⟨{emb p, emb q}, Finset.card_pair hab⟩) ▸ h0

/-- **Specker's Ordinal Partition Theorem (`ω² → (ω², m)^2`)**: for every natural number `m`,
every `2`-coloring of pairs of `ω²` admits either a `0`-monochromatic subset of order type `ω²`
or a `1`-monochromatic subset of order type `m`. -/
theorem specker_omegaSq_arrow_omegaSq_nat (m : ℕ) :
    Ordinal.PartitionArrow₂ ((ω : Ordinal.{u}) ^ 2) ((ω : Ordinal.{u}) ^ 2) (m : Ordinal.{u}) := by
  rcases le_or_gt m 2 with hm2 | hm2
  · exact (Ordinal.partitionArrow₂_self_two ((ω : Ordinal.{u}) ^ 2)).mono_right_target
      (by exact_mod_cast hm2)
  · have hX : Ordinal.type (α := ULift.{u} (ℕ ×ₗ ℕ)) (· < ·) = (ω : Ordinal.{u}) ^ 2 := by
      rw [Ordinal.type_lt_ulift, Ordinal.type_lt_prod_lex, Ordinal.type_nat_lt, sq,
        Ordinal.lift_mul, Ordinal.lift_omega0]
    rw [Ordinal.partitionArrow₂_iff_wellOrder hX]; intro c
    let emb : (ℕ ×ₗ ℕ) ↪ ULift.{u} (ℕ ×ₗ ℕ) := ⟨ULift.up, ULift.up_injective⟩
    have himg_type : ∀ H : Set (ℕ ×ₗ ℕ),
        Ordinal.type (α := (ULift.up '' H : Set (ULift.{u} (ℕ ×ₗ ℕ)))) (· < ·) =
          Ordinal.lift.{u} (Ordinal.type (α := H) (· < ·)) := fun H ↦ by
      let iso : ULift.{u} H ≃o (ULift.up.{u} '' H : Set (ULift.{u} (ℕ ×ₗ ℕ))) :=
        { toFun := fun x ↦ ⟨ULift.up x.down.1, x.down.1, x.down.2, rfl⟩,
          invFun := fun y ↦ ULift.up ⟨y.1.down, by obtain ⟨x, hx, hxy⟩ := y.2; rwa [← hxy]⟩,
          left_inv := fun _ ↦ ULift.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl,
          map_rel_iff' := Iff.rfl }
      rw [← Ordinal.type_eq.mpr ⟨iso.toRelIsoLT⟩, Ordinal.type_lt_ulift]
    rcases specker_natLex_aux m (fun s ↦ c ⟨s.1.map emb, by rw [Finset.card_map, s.2]⟩) with
      ⟨H, hH, hc⟩ | ⟨H, hH, hc⟩
    · refine Or.inl ⟨ULift.up '' H, ?_, mono_image_embedding hc⟩
      rw [himg_type H, hH, sq, Ordinal.lift_mul, Ordinal.lift_omega0, ← sq]
    · refine Or.inr ⟨ULift.up '' H, ?_, mono_image_embedding hc⟩
      rw [himg_type H, hH, Ordinal.lift_natCast]

/-- **Specker's Theorem at `m = 3`**: `ω² → (ω², 3)^2`. -/
theorem specker_omegaSq_arrow_omegaSq_three :
    Ordinal.PartitionArrow₂ ((ω : Ordinal.{u}) ^ 2) ((ω : Ordinal.{u}) ^ 2) 3 := by
  simpa using specker_omegaSq_arrow_omegaSq_nat.{u} 3

/-- Sharpness witness for Specker's theorem: `ω² + 1` is not additively principal, so
`ω² + 1 ↛ (ω² + 1, 3)^2`. -/
theorem not_partitionArrow₂_omegaSq_add_one_three :
    ¬ Ordinal.PartitionArrow₂ ((ω : Ordinal.{u}) ^ 2 + 1) ((ω : Ordinal.{u}) ^ 2 + 1) 3 := by
  refine Ordinal.not_partitionArrow₂_self_three_of_not_isPrincipal_add fun h ↦ ?_
  have h1 : (ω : Ordinal.{u}) ^ 2 < (ω : Ordinal.{u}) ^ 2 + 1 := lt_add_of_pos_right _ zero_lt_one
  have hω_le : (ω : Ordinal.{u}) ≤ (ω : Ordinal.{u}) ^ 2 := by
    rw [sq]; exact Ordinal.le_mul_left _ Ordinal.omega0_pos
  have h2 : (1 : Ordinal.{u}) < (ω : Ordinal.{u}) ^ 2 + 1 :=
    (Ordinal.one_lt_omega0.trans_le hω_le).trans h1
  exact lt_irrefl _ (h h1 h2)

/-! ## Section 4: Erdős–Rado Canonical Ramsey Theorem (`2^r` Patterns) -/

/-- A coloring `c : {s : Finset ℕ // s.card = r} → α` of `r`-element subsets of `ℕ` is
canonical on `H : Set ℕ` with essential coordinate mask `I : Finset (Fin r)` if two `r`-element
subsets of `H` receive the same color if and only if their strictly increasing enumerations agree
on all indices in `I`. -/
def IsCanonicalFinsetColoring {α : Type*} (r : ℕ)
    (c : {s : Finset ℕ // s.card = r} → α) (H : Set ℕ) (I : Finset (Fin r)) : Prop :=
  ∀ s t : {s : Finset ℕ // s.card = r},
    (s.1 : Set ℕ) ⊆ H → (t.1 : Set ℕ) ⊆ H →
      (c s = c t ↔ ∀ i ∈ I, s.1.orderEmbOfFin s.2 i = t.1.orderEmbOfFin t.2 i)

/-- Unapplied definition identity for `IsCanonicalFinsetColoring`. -/
theorem isCanonicalFinsetColoring_def {α : Type*} (r : ℕ)
    (c : {s : Finset ℕ // s.card = r} → α) (H : Set ℕ) (I : Finset (Fin r)) :
    IsCanonicalFinsetColoring r c H I =
      (∀ s t : {s : Finset ℕ // s.card = r},
        (s.1 : Set ℕ) ⊆ H → (t.1 : Set ℕ) ⊆ H →
          (c s = c t ↔ ∀ i ∈ I, s.1.orderEmbOfFin s.2 i = t.1.orderEmbOfFin t.2 i)) := by
  rfl

/-- Logical characterization of `IsCanonicalFinsetColoring`. -/
@[grind =]
theorem isCanonicalFinsetColoring_iff {α : Type*} {r : ℕ}
    {c : {s : Finset ℕ // s.card = r} → α} {H : Set ℕ} {I : Finset (Fin r)} :
    IsCanonicalFinsetColoring r c H I ↔
      ∀ s t : {s : Finset ℕ // s.card = r},
        (s.1 : Set ℕ) ⊆ H → (t.1 : Set ℕ) ⊆ H →
          (c s = c t ↔ ∀ i ∈ I, s.1.orderEmbOfFin s.2 i = t.1.orderEmbOfFin t.2 i) := by
  rfl

/-- Subset monotonicity for `IsCanonicalFinsetColoring`. -/
theorem IsCanonicalFinsetColoring.mono {α : Type*} {r : ℕ}
    {c : {s : Finset ℕ // s.card = r} → α} {H H' : Set ℕ} {I : Finset (Fin r)}
    (h : IsCanonicalFinsetColoring r c H I) (hH' : H' ⊆ H) :
    IsCanonicalFinsetColoring r c H' I :=
  fun s t hs ht ↦ h s t (hs.trans hH') (ht.trans hH')

private def tupleColorOfFinset {α : Type*} (r : ℕ) (c : {s : Finset ℕ // s.card = r} → α) :
    (Fin r ↪o ℕ) → α := fun f ↦
  c ⟨Finset.univ.map f.toEmbedding, by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

private lemma isCanonicalFinsetColoring_iff_isCanonicalColoringOn {α : Type*} {r : ℕ}
    {c : {s : Finset ℕ // s.card = r} → α} {H : Set ℕ} {I : Finset (Fin r)} :
    IsCanonicalFinsetColoring r c H I ↔
      IsCanonicalColoringOn r (tupleColorOfFinset r c) H I := by
  rw [isCanonicalFinsetColoring_iff, isCanonicalColoringOn_iff]
  refine ⟨fun h f g hf hg ↦ ?_, fun h s t hs ht ↦ ?_⟩
  · let mk : (Fin r ↪o ℕ) → {s : Finset ℕ // s.card = r} := fun k ↦
      ⟨Finset.univ.map k.toEmbedding, by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
    have hsub : ∀ {k}, (∀ i, k i ∈ H) → ((mk k).1 : Set ℕ) ⊆ H := fun hk _ hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx); exact hk i
    have hemb : ∀ k, (mk k).1.orderEmbOfFin (mk k).2 = k := fun k ↦ symm <|
      Finset.orderEmbOfFin_unique' (mk k).2 fun i ↦ Finset.mem_map_of_mem _ (Finset.mem_univ i)
    simpa [tupleColorOfFinset, hemb f, hemb g] using h (mk f) (mk g) (hsub hf) (hsub hg)
  · have hmem : ∀ (u : {s : Finset ℕ // s.card = r}), (u.1 : Set ℕ) ⊆ H →
        ∀ i, u.1.orderEmbOfFin u.2 i ∈ H :=
      fun u hu i ↦ hu (Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem u.1 u.2 i))
    have hval : ∀ u : {s : Finset ℕ // s.card = r},
        tupleColorOfFinset r c (u.1.orderEmbOfFin u.2) = c u :=
      fun u ↦ congrArg c (Subtype.ext (Finset.map_orderEmbOfFin_univ u.1 u.2))
    rw [← hval s, ← hval t]; exact h _ _ (hmem s hs) (hmem t ht)

/-- Uniqueness of the canonical mask `I : Finset (Fin r)` on any infinite set `H ⊆ ℕ`. -/
theorem IsCanonicalFinsetColoring.pattern_unique {α : Type*} {r : ℕ}
    {c : {s : Finset ℕ // s.card = r} → α} {H : Set ℕ} {I₁ I₂ : Finset (Fin r)}
    (hH : H.Infinite) (h₁ : IsCanonicalFinsetColoring r c H I₁)
    (h₂ : IsCanonicalFinsetColoring r c H I₂) : I₁ = I₂ :=
  (isCanonicalFinsetColoring_iff_isCanonicalColoringOn.mp h₁).pattern_unique hH
    (isCanonicalFinsetColoring_iff_isCanonicalColoringOn.mp h₂)

/-- Empty-mask canonicality (`I = ∅`) coincides with monochromaticity when `α` is nonempty. -/
theorem isCanonicalFinsetColoring_empty_iff_isMonochromatic {α : Type*} [Nonempty α] {r : ℕ}
    {c : {s : Finset ℕ // s.card = r} → α} {H : Set ℕ} :
    IsCanonicalFinsetColoring r c H ∅ ↔ Set.IsMonochromatic r c H := by
  rw [isCanonicalFinsetColoring_iff, Set.isMonochromatic_iff]
  refine ⟨fun h ↦ ?_, fun ⟨col, hcol⟩ s t hs ht ↦ by simp [hcol s hs, hcol t ht]⟩
  by_cases hex : ∃ s₀ : {s : Finset ℕ // s.card = r}, (s₀.1 : Set ℕ) ⊆ H
  · obtain ⟨s₀, hs₀⟩ := hex
    exact ⟨c s₀, fun t ht ↦ (h t s₀ ht hs₀).mpr fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  · exact ⟨Classical.arbitrary α, fun s hs ↦ False.elim (hex ⟨s, hs⟩)⟩

/-- On an infinite set `H`, empty-mask canonicality (`I = ∅`) coincides with monochromaticity
without requiring `[Nonempty α]`. -/
theorem isCanonicalFinsetColoring_empty_iff_isMonochromatic_of_infinite {α : Type*} {r : ℕ}
    {c : {s : Finset ℕ // s.card = r} → α} {H : Set ℕ} (hH : H.Infinite) :
    IsCanonicalFinsetColoring r c H ∅ ↔ Set.IsMonochromatic r c H := by
  have : Nonempty α := ⟨c ⟨Finset.univ.map ⟨fun i : Fin r ↦ Nat.nth (· ∈ H) i.1,
    fun _ _ h ↦ Fin.ext ((Nat.nth_strictMono hH).injective h)⟩,
    by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩⟩
  exact isCanonicalFinsetColoring_empty_iff_isMonochromatic

/-- Full-mask canonicality (`I = Finset.univ`) coincides with injectivity on `r`-subsets of `H`.
-/
theorem isCanonicalFinsetColoring_univ_iff_injOn {α : Type*} {r : ℕ}
    {c : {s : Finset ℕ // s.card = r} → α} {H : Set ℕ} :
    IsCanonicalFinsetColoring r c H Finset.univ ↔
      Set.InjOn c {s : {s : Finset ℕ // s.card = r} | (s.1 : Set ℕ) ⊆ H} := by
  rw [isCanonicalFinsetColoring_iff]
  have hemb_eq : ∀ {s t : {s : Finset ℕ // s.card = r}},
      (∀ i, s.1.orderEmbOfFin s.2 i = t.1.orderEmbOfFin t.2 i) → s = t := fun h ↦ by
    have hmap := congrArg (fun f : Fin r ↪o ℕ ↦ Finset.univ.map f.toEmbedding)
      (DFunLike.ext _ _ h)
    rwa [Finset.map_orderEmbOfFin_univ, Finset.map_orderEmbOfFin_univ, ← Subtype.ext_iff] at hmap
  exact ⟨fun h s hs t ht hst ↦ hemb_eq fun i ↦ (h s t hs ht).mp hst i (Finset.mem_univ i),
    fun h s t hs ht ↦ ⟨fun hst i _ ↦ by rw [h hs ht hst],
      fun hall ↦ congrArg c (hemb_eq fun i ↦ hall i (Finset.mem_univ i))⟩⟩

/-- **Erdős–Rado Canonical Ramsey Theorem (`2^r` Coordinate Masks)**: for any type `α`,
uniformity `r : ℕ`, infinite set `A ⊆ ℕ`, and coloring `c : {s : Finset ℕ // s.card = r} → α`,
there exist an infinite subset `H ⊆ A` and a coordinate mask `I : Finset (Fin r)` on which `c`
is canonical with mask `I`. -/
theorem erdosRado_canonicalRamsey_twoPowerSubset {α : Type*} (r : ℕ) {A : Set ℕ}
    (hA : A.Infinite) (c : {s : Finset ℕ // s.card = r} → α) :
    ∃ (H : Set ℕ) (I : Finset (Fin r)),
      H ⊆ A ∧ H.Infinite ∧ IsCanonicalFinsetColoring r c H I := by
  obtain ⟨H, I, hHA, hHinf, hcan⟩ :=
    erdosRado_canonicalRamsey_general r hA (tupleColorOfFinset r c)
  exact ⟨H, I, hHA, hHinf, isCanonicalFinsetColoring_iff_isCanonicalColoringOn.mpr hcan⟩

/-- There are exactly `2 ^ r` canonical coordinate masks `I : Finset (Fin r)`. -/
theorem card_canonicalMask_eq_two_pow (r : ℕ) : Fintype.card (Finset (Fin r)) = 2 ^ r := by
  rw [Fintype.card_finset, Fintype.card_fin]

/-- Every one of the `2 ^ r` canonical coordinate masks `I : Finset (Fin r)` actually occurs on
`Set.univ` and is uniquely determined on every infinite subset `H ⊆ ℕ`. -/
theorem exists_coloring_for_every_canonicalMask (r : ℕ) (I : Finset (Fin r)) :
    ∃ c : {s : Finset ℕ // s.card = r} → (Fin r → ℕ),
      IsCanonicalFinsetColoring r c Set.univ I ∧
      ∀ H : Set ℕ, H.Infinite → ∀ J : Finset (Fin r),
        IsCanonicalFinsetColoring r c H J → J = I := by
  classical
  let c : {s : Finset ℕ // s.card = r} → (Fin r → ℕ) :=
    fun s i ↦ if i ∈ I then s.1.orderEmbOfFin s.2 i else 0
  have hcan : ∀ H : Set ℕ, IsCanonicalFinsetColoring r c H I := fun _ s t _ _ ↦
    ⟨fun heq i hi ↦ by simpa [c, hi] using congrFun heq i,
     fun hall ↦ funext fun i ↦ by by_cases hi : i ∈ I <;> simp [c, hi, hall]⟩
  exact ⟨c, hcan Set.univ, fun H hH J hJ ↦ hJ.pattern_unique hH (hcan H)⟩

/-- **Finite-Color Monochromatic Recovery**: if a coloring into a finite type `α` is canonical on
an infinite set `H ⊆ ℕ` with mask `I`, then `I = ∅` and `H` is `c`-monochromatic. -/
theorem isMonochromatic_of_isCanonicalFinsetColoring_of_finite {α : Type*} [Finite α] {r : ℕ}
    {c : {s : Finset ℕ // s.card = r} → α} {H : Set ℕ} {I : Finset (Fin r)}
    (hH : H.Infinite) (hcan : IsCanonicalFinsetColoring r c H I) :
    I = ∅ ∧ Set.IsMonochromatic r c H := by
  have hI : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i₀ hi₀ ↦ by
    have he_strict := Nat.nth_strictMono hH
    let f : ℕ → Fin r ↪o ℕ := fun n ↦ OrderEmbedding.ofStrictMono
      (fun j : Fin r ↦ Nat.nth (· ∈ H) (if j < i₀ then j.1 else n + j.1))
      (fun a b hab ↦ he_strict (by split_ifs <;> omega))
    let s : ℕ → {s : Finset ℕ // s.card = r} := fun n ↦ ⟨Finset.univ.map (f n).toEmbedding,
      by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩
    have hs_sub : ∀ n, ((s n).1 : Set ℕ) ⊆ H := fun n x hx ↦ by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      exact Nat.nth_mem_of_infinite hH _
    have hc_inj : Injective (fun n ↦ c (s n)) := fun m n hmn ↦ by
      have hagree := (hcan (s m) (s n) (hs_sub m) (hs_sub n)).mp hmn i₀ hi₀
      have hfm : ∀ k, (s k).1.orderEmbOfFin (s k).2 = f k := fun k ↦ symm <|
        Finset.orderEmbOfFin_unique' (s k).2 fun j ↦ Finset.mem_map_of_mem _ (Finset.mem_univ j)
      rw [hfm m, hfm n] at hagree
      have heq := he_strict.injective hagree
      change (if i₀ < i₀ then i₀.1 else m + i₀.1) = (if i₀ < i₀ then i₀.1 else n + i₀.1) at heq
      simp only [lt_self_iff_false, ↓reduceIte] at heq; omega
    exact not_finite_iff_infinite.mpr (Infinite.of_injective _ hc_inj) ‹Finite α›
  subst hI
  exact ⟨rfl, (isCanonicalFinsetColoring_empty_iff_isMonochromatic_of_infinite hH).mp hcan⟩

end

end PaperLib.SetTheory.Ramsey
