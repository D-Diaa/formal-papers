module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Antichain
public import Mathlib.Order.Lattice.Nat

import PaperLib.Combinatorics.Enumerative.CentralBinomial
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Data.Nat.Choose.Central

/-!
# Pair-Separating and Directed-Separating Set Families

This module develops the extremal theory of pair-separating ($T_0$-separating) and
directed-separating ($T_1$ or completely separating) finite set families:

1. **Pair-separating families and exact binary threshold**: `Finset.IsPairSeparating` and
   `Finset.pairSepMin`, proving the fiber-injection bound `Nat.clog 2 s.card ≤ 𝒰.card` and the
   exact binary bit-family identity `pairSepMin n = Nat.clog 2 n` for all `n : ℕ`.
2. **Directed-separating families and Sperner duality**: `Finset.IsDirectedSeparating` and
   `Finset.dirSepMin`, establishing that the membership-trace map `x ↦ 𝒰.filter (x ∈ ·)` embeds
   `s` bijectively onto an antichain in `2 ^ 𝒰`, deducing `s.card ≤ 𝒰.card.choose (𝒰.card / 2)`
   via Sperner's theorem, constructing the converse coordinate-section family from middle-layer
   subsets, and proving `dirSepMin n = sInf {m : ℕ | n ≤ m.choose (m / 2)}`.
3. **Quantitative bounds and the Chung–Graham–Winkler asymptotic**: elementary logarithmic lower
   bounds, explicit iterated-logarithmic upper bounds, non-asymptotic two-sided Wallis–Sperner
   estimates for `n ≥ 4`, and the exact second-order limit
   $$\lim_{n \to \infty} \frac{\mathrm{dirSepMin}(n) - \log_2 n}{\log_2 (\log_2 n)} = \frac{1}{2}.$$

## Main declarations

* `Finset.IsPairSeparating`, `Finset.isPairSeparating_def`, `Finset.isPairSeparating_iff`,
  `Finset.IsPairSeparating.mono_left`, `Finset.IsPairSeparating.mono_right`,
  `Finset.isPairSeparating_empty_right`, `Finset.isPairSeparating_singleton_right`,
  `Finset.isPairSeparating_of_card_le_one`, `Finset.exists_isPairSeparating_nontrivial`,
  `Finset.exists_not_isPairSeparating_nontrivial`.
* `Finset.IsPairSeparating.card_le_two_pow`, `Finset.IsPairSeparating.clog_le_card`,
  `Finset.pairSepMin`, `Finset.pairSepMin_def`,
  `Finset.exists_isPairSeparating_card_eq_pairSepMin`, `Finset.IsPairSeparating.pairSepMin_le`,
  `Finset.pairSepMin_eq_clog`, `Finset.pairSepMin_zero`, `Finset.pairSepMin_one`.
* `Finset.IsDirectedSeparating`, `Finset.isDirectedSeparating_def`,
  `Finset.isDirectedSeparating_iff`, `Finset.IsDirectedSeparating.isPairSeparating`,
  `Finset.IsDirectedSeparating.mono_left`, `Finset.IsDirectedSeparating.mono_right`,
  `Finset.isDirectedSeparating_empty_right`, `Finset.isDirectedSeparating_singleton_right`,
  `Finset.isDirectedSeparating_of_card_le_one`, `Finset.exists_isDirectedSeparating_nontrivial`,
  `Finset.exists_not_isDirectedSeparating_nontrivial`.
* `Finset.IsDirectedSeparating.isAntichain_trace`,
  `Finset.IsDirectedSeparating.card_le_choose_middle`,
  `Finset.exists_isDirectedSeparating_of_le_choose_middle`,
  `Finset.exists_isDirectedSeparating_card_eq_of_le_choose_middle`,
  `Finset.exists_isDirectedSeparating_card_eq_iff`.
* `Finset.dirSepMin`, `Finset.dirSepMin_def`,
  `Finset.exists_isDirectedSeparating_card_eq_dirSepMin`,
  `Finset.IsDirectedSeparating.dirSepMin_le`, `Finset.le_choose_middle_dirSepMin`,
  `Finset.dirSepMin_le_of_le_choose_middle`, `Finset.dirSepMin_le_iff_le_choose_middle`,
  `Finset.dirSepMin_eq_sInf_choose`, `Finset.dirSepMin_mono`, `Finset.dirSepMin_zero`,
  `Finset.dirSepMin_one`, `Finset.dirSepMin_two`, `Finset.dirSepMin_three`,
  `Finset.dirSepMin_four`.
* `Finset.pairSepMin_le_dirSepMin`, `Finset.clog_le_dirSepMin`, `Finset.logb_le_dirSepMin`,
  `Finset.dirSepMin_le_of_mul_le_two_pow`, `Finset.dirSepMin_le_clog_add_one`,
  `Finset.dirSepMin_le_clog_add`, `Finset.logb_add_half_logb_logb_le_dirSepMin`,
  `Finset.dirSepMin_lt_logb_add_half_logb_logb_add`,
  `Finset.tendsto_dirSepMin_sub_logb_div_logb_logb`.
-/

public section

namespace Finset

/-! ### 1. Pair-Separating Set Families and Binary Threshold -/

/-- A finite set family `𝒰` is pair-separating on `s` if every pair of distinct elements
`x, y ∈ s` is separated by some `A ∈ 𝒰` containing one of `x, y` and omitting the other. -/
def IsPairSeparating {α : Type*} (𝒰 : Finset (Finset α)) (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ A ∈ 𝒰, (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)

/-- Definitional expansion of `Finset.IsPairSeparating`. -/
theorem isPairSeparating_def {α : Type*} (𝒰 : Finset (Finset α)) (s : Finset α) :
    𝒰.IsPairSeparating s =
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ A ∈ 𝒰, (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A)) := by
  rfl

/-- Logical characterization of `Finset.IsPairSeparating`. -/
theorem isPairSeparating_iff {α : Type*} {𝒰 : Finset (Finset α)} {s : Finset α} :
    𝒰.IsPairSeparating s ↔
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ A ∈ 𝒰, (x ∈ A ∧ y ∉ A) ∨ (y ∈ A ∧ x ∉ A) := by
  rfl

/-- Enlarging the separating family preserves `IsPairSeparating`. -/
theorem IsPairSeparating.mono_left {α : Type*} {𝒰 𝒱 : Finset (Finset α)} {s : Finset α}
    (h𝒰𝒱 : 𝒰 ⊆ 𝒱) (h : 𝒰.IsPairSeparating s) : 𝒱.IsPairSeparating s := by
  intro x hx y hy hxy
  obtain ⟨A, hA, hsep⟩ := h x hx y hy hxy
  exact ⟨A, h𝒰𝒱 hA, hsep⟩

/-- Restricting the ground subset preserves `IsPairSeparating`. -/
theorem IsPairSeparating.mono_right {α : Type*} {𝒰 : Finset (Finset α)} {s t : Finset α}
    (hts : t ⊆ s) (h : 𝒰.IsPairSeparating s) : 𝒰.IsPairSeparating t := by
  intro x hx y hy hxy
  exact h x (hts hx) y (hts hy) hxy

/-- Every set family pair-separates the empty set. -/
@[simp]
theorem isPairSeparating_empty_right {α : Type*} (𝒰 : Finset (Finset α)) :
    𝒰.IsPairSeparating ∅ := by
  intro x hx
  simp at hx

/-- Every set family pair-separates a singleton. -/
@[simp]
theorem isPairSeparating_singleton_right {α : Type*} (𝒰 : Finset (Finset α)) (x : α) :
    𝒰.IsPairSeparating {x} := by
  intro a ha b hb hab
  rw [mem_singleton] at ha hb
  exact False.elim (hab (ha.trans hb.symm))

/-- Every set family pair-separates a subset of cardinality at most `1`. -/
theorem isPairSeparating_of_card_le_one {α : Type*} {𝒰 : Finset (Finset α)} {s : Finset α}
    (hs : s.card ≤ 1) : 𝒰.IsPairSeparating s := by
  intro x hx y hy hxy
  exact False.elim (hxy (card_le_one.mp hs x hx y hy))

/-- On any nontrivial type, there exist a set `s` with `2 ≤ s.card` and a family pair-separating
`s`. -/
theorem exists_isPairSeparating_nontrivial {α : Type*} [Nontrivial α] :
    ∃ (𝒰 : Finset (Finset α)) (s : Finset α), 2 ≤ s.card ∧ 𝒰.IsPairSeparating s := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  refine ⟨{{x}}, {x, y}, ?_, ?_⟩
  · simp [hxy]
  · intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    refine ⟨{x}, mem_singleton_self _, ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact Or.inl ⟨mem_singleton_self a, fun h ↦ hab (mem_singleton.mp h).symm⟩
    · exact Or.inr ⟨mem_singleton_self b, fun h ↦ hab (mem_singleton.mp h)⟩
    · exact False.elim (hab rfl)

/-- On any nontrivial type, there exist a nonempty set family `𝒰` and a set `s` with `2 ≤ s.card`
such that `𝒰` fails to pair-separate `s`. -/
theorem exists_not_isPairSeparating_nontrivial {α : Type*} [Nontrivial α] :
    ∃ (𝒰 : Finset (Finset α)) (s : Finset α),
      𝒰.Nonempty ∧ 2 ≤ s.card ∧ ¬ 𝒰.IsPairSeparating s := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  refine ⟨{{x, y}}, {x, y}, singleton_nonempty _, by simp [hxy], ?_⟩
  intro h
  obtain ⟨A, hA, hsep⟩ := h x (by simp) y (by simp) hxy
  rw [mem_singleton] at hA
  subst hA
  rcases hsep with ⟨_, hy⟩ | ⟨_, hx⟩ <;> simp at *

private theorem injOn_filter_mem_of_isPairSeparating {α : Type*} [DecidableEq α]
    {𝒰 : Finset (Finset α)} {s : Finset α} (h : 𝒰.IsPairSeparating s) :
    Set.InjOn (fun x ↦ 𝒰.filter (x ∈ ·)) s := by
  intro x hx y hy hfeq
  dsimp only at hfeq
  by_contra hxy
  obtain ⟨A, hA, ⟨hxA, hyA⟩ | ⟨hyA, hxA⟩⟩ := h x hx y hy hxy
  · have hmem : A ∈ 𝒰.filter (x ∈ ·) := mem_filter.mpr ⟨hA, hxA⟩
    rw [hfeq] at hmem
    exact hyA (mem_filter.mp hmem).2
  · have hmem : A ∈ 𝒰.filter (y ∈ ·) := mem_filter.mpr ⟨hA, hyA⟩
    rw [← hfeq] at hmem
    exact hxA (mem_filter.mp hmem).2

/-- If `𝒰` pair-separates `s`, then `s.card ≤ 2 ^ 𝒰.card`. -/
theorem IsPairSeparating.card_le_two_pow {α : Type*} {𝒰 : Finset (Finset α)} {s : Finset α}
    (h : 𝒰.IsPairSeparating s) : s.card ≤ 2 ^ 𝒰.card := by
  classical
  have hsub : Set.MapsTo (fun x ↦ 𝒰.filter (x ∈ ·)) s 𝒰.powerset :=
    fun _ _ ↦ mem_powerset.mpr (filter_subset _ _)
  simpa [card_powerset] using
    card_le_card_of_injOn (fun x ↦ 𝒰.filter (x ∈ ·)) hsub
      (injOn_filter_mem_of_isPairSeparating h)

/-- Information-theoretic lower bound for pair separation: if `𝒰` pair-separates `s`, then
`Nat.clog 2 s.card ≤ 𝒰.card`. -/
theorem IsPairSeparating.clog_le_card {α : Type*} {𝒰 : Finset (Finset α)} {s : Finset α}
    (h : 𝒰.IsPairSeparating s) : Nat.clog 2 s.card ≤ 𝒰.card := by
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr h.card_le_two_pow

/-- The minimum cardinality of a set family on `Fin n` that pair-separates all of `Fin n`. -/
noncomputable def pairSepMin (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ 𝒰 : Finset (Finset (Fin n)), 𝒰.card = m ∧ 𝒰.IsPairSeparating univ}

/-- Definitional expansion of `Finset.pairSepMin`. -/
theorem pairSepMin_def (n : ℕ) :
    pairSepMin n =
      sInf {m : ℕ | ∃ 𝒰 : Finset (Finset (Fin n)), 𝒰.card = m ∧ 𝒰.IsPairSeparating univ} := by
  rfl

private def binaryBitSet (n i : ℕ) : Finset (Fin n) :=
  univ.filter fun x : Fin n ↦ x.val.testBit i

private def binarySepFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  (range (Nat.clog 2 n)).image (binaryBitSet n)

private theorem card_binarySepFamily (n : ℕ) :
    (binarySepFamily n).card = Nat.clog 2 n := by
  rw [binarySepFamily, card_image_of_injOn]
  · exact card_range _
  · intro i hi j hj hij
    rw [mem_coe, mem_range] at hi hj
    have hi_pow : 2 ^ i < n := by
      by_contra hle
      exact hi.not_ge ((Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.not_lt.mp hle))
    have hmem : (⟨2 ^ i, hi_pow⟩ : Fin n) ∈ binaryBitSet n i := by
      simp [binaryBitSet]
    rw [hij] at hmem
    simp only [binaryBitSet, mem_filter, mem_univ, true_and, Nat.testBit_two_pow,
      decide_eq_true_eq] at hmem
    exact hmem

private theorem isPairSeparating_binarySepFamily (n : ℕ) :
    (binarySepFamily n).IsPairSeparating univ := by
  intro x _ y _ hxy
  have hval : x.val ≠ y.val := Fin.val_ne_of_ne hxy
  have hex : ∃ i : ℕ, x.val.testBit i ≠ y.val.testBit i := by
    by_contra! hall
    exact hval (Nat.eq_of_testBit_eq hall)
  obtain ⟨i, hi⟩ := hex
  have hik : i < Nat.clog 2 n := by
    by_contra hge
    have hpow : n ≤ 2 ^ (Nat.clog 2 n) := Nat.le_pow_clog (by decide) n
    have hxlt : x.val < 2 ^ i :=
      lt_of_lt_of_le (lt_of_lt_of_le x.isLt hpow)
        (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hge))
    have hylt : y.val < 2 ^ i :=
      lt_of_lt_of_le (lt_of_lt_of_le y.isLt hpow)
        (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hge))
    rw [Nat.testBit_lt_two_pow hxlt, Nat.testBit_lt_two_pow hylt] at hi
    exact hi rfl
  refine ⟨binaryBitSet n i, mem_image.mpr ⟨i, mem_range.mpr hik, rfl⟩, ?_⟩
  cases hbx : x.val.testBit i <;> cases hby : y.val.testBit i
  · exact False.elim (hi (hbx.trans hby.symm))
  · exact Or.inr ⟨by simp [binaryBitSet, hby], by simp [binaryBitSet, hbx]⟩
  · exact Or.inl ⟨by simp [binaryBitSet, hbx], by simp [binaryBitSet, hby]⟩
  · exact False.elim (hi (hbx.trans hby.symm))

/-- For every `n : ℕ`, there exists a pair-separating set family on `Fin n` of exact cardinality
`pairSepMin n`. -/
theorem exists_isPairSeparating_card_eq_pairSepMin (n : ℕ) :
    ∃ 𝒰 : Finset (Finset (Fin n)), 𝒰.card = pairSepMin n ∧ 𝒰.IsPairSeparating univ := by
  have hne : ({m : ℕ | ∃ 𝒰 : Finset (Finset (Fin n)),
      𝒰.card = m ∧ 𝒰.IsPairSeparating univ} : Set ℕ).Nonempty :=
    ⟨(binarySepFamily n).card, binarySepFamily n, rfl, isPairSeparating_binarySepFamily n⟩
  rw [pairSepMin_def]
  exact Nat.sInf_mem hne

private def mapFamilyEmbedding {α β : Type*} (e : α ↪ β) : Finset α ↪ Finset β where
  toFun A := A.map e
  inj' A B h := by
    ext x
    simpa using congr_arg (e x ∈ ·) h

/-- Any family `𝒰` pair-separating a finite type `α` has cardinality at least
`pairSepMin (Fintype.card α)`. -/
theorem IsPairSeparating.pairSepMin_le {α : Type*} [Fintype α] {𝒰 : Finset (Finset α)}
    (h : 𝒰.IsPairSeparating univ) : pairSepMin (Fintype.card α) ≤ 𝒰.card := by
  let e := Fintype.equivFin α
  let 𝒱 : Finset (Finset (Fin (Fintype.card α))) := 𝒰.map (mapFamilyEmbedding e.toEmbedding)
  have hcard : 𝒱.card = 𝒰.card := card_map _
  have hsep : 𝒱.IsPairSeparating univ := by
    intro x _ y _ hxy
    have hne : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
    obtain ⟨A, hA, hAsep⟩ := h (e.symm x) (mem_univ _) (e.symm y) (mem_univ _) hne
    refine ⟨A.map e.toEmbedding, mem_map.mpr ⟨A, hA, rfl⟩, ?_⟩
    rcases hAsep with ⟨hxA, hyA⟩ | ⟨hyA, hxA⟩
    · refine Or.inl ⟨?_, ?_⟩
      · simpa [mem_map_equiv] using hxA
      · simpa [mem_map_equiv] using hyA
    · refine Or.inr ⟨?_, ?_⟩
      · simpa [mem_map_equiv] using hyA
      · simpa [mem_map_equiv] using hxA
  rw [pairSepMin_def]
  exact hcard ▸ Nat.sInf_le ⟨𝒱, rfl, hsep⟩

/-- Exact formula for minimum pair separation: `pairSepMin n = Nat.clog 2 n` for all `n : ℕ`. -/
theorem pairSepMin_eq_clog (n : ℕ) : pairSepMin n = Nat.clog 2 n := by
  apply le_antisymm
  · rw [pairSepMin_def]
    exact Nat.sInf_le ⟨binarySepFamily n, card_binarySepFamily n,
      isPairSeparating_binarySepFamily n⟩
  · obtain ⟨𝒰, hcard, hsep⟩ := exists_isPairSeparating_card_eq_pairSepMin n
    have hle := hsep.clog_le_card
    simpa [hcard] using hle

/-- Exact evaluation `pairSepMin 0 = 0`. -/
@[simp]
theorem pairSepMin_zero : pairSepMin 0 = 0 := by
  simp [pairSepMin_eq_clog]

/-- Exact evaluation `pairSepMin 1 = 0`. -/
@[simp]
theorem pairSepMin_one : pairSepMin 1 = 0 := by
  simp [pairSepMin_eq_clog]

/-! ### 2. Directed-Separating Families and Sperner Duality -/

/-- A finite set family `𝒰` is directed-separating (or completely separating) on `s` if for every
ordered pair of distinct elements `x, y ∈ s`, some `A ∈ 𝒰` contains `x` and omits `y`. -/
def IsDirectedSeparating {α : Type*} (𝒰 : Finset (Finset α)) (s : Finset α) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ A ∈ 𝒰, x ∈ A ∧ y ∉ A

/-- Definitional expansion of `Finset.IsDirectedSeparating`. -/
theorem isDirectedSeparating_def {α : Type*} (𝒰 : Finset (Finset α)) (s : Finset α) :
    𝒰.IsDirectedSeparating s = (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ A ∈ 𝒰, x ∈ A ∧ y ∉ A) := by
  rfl

/-- Logical characterization of `Finset.IsDirectedSeparating`. -/
theorem isDirectedSeparating_iff {α : Type*} {𝒰 : Finset (Finset α)} {s : Finset α} :
    𝒰.IsDirectedSeparating s ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ A ∈ 𝒰, x ∈ A ∧ y ∉ A := by
  rfl

/-- Every directed-separating family is pair-separating. -/
theorem IsDirectedSeparating.isPairSeparating {α : Type*} {𝒰 : Finset (Finset α)} {s : Finset α}
    (h : 𝒰.IsDirectedSeparating s) : 𝒰.IsPairSeparating s := by
  intro x hx y hy hxy
  obtain ⟨A, hA, hxA, hyA⟩ := h x hx y hy hxy
  exact ⟨A, hA, Or.inl ⟨hxA, hyA⟩⟩

/-- Enlarging the separating family preserves `IsDirectedSeparating`. -/
theorem IsDirectedSeparating.mono_left {α : Type*} {𝒰 𝒱 : Finset (Finset α)} {s : Finset α}
    (h𝒰𝒱 : 𝒰 ⊆ 𝒱) (h : 𝒰.IsDirectedSeparating s) : 𝒱.IsDirectedSeparating s := by
  intro x hx y hy hxy
  obtain ⟨A, hA, hsep⟩ := h x hx y hy hxy
  exact ⟨A, h𝒰𝒱 hA, hsep⟩

/-- Restricting the ground subset preserves `IsDirectedSeparating`. -/
theorem IsDirectedSeparating.mono_right {α : Type*} {𝒰 : Finset (Finset α)} {s t : Finset α}
    (hts : t ⊆ s) (h : 𝒰.IsDirectedSeparating s) : 𝒰.IsDirectedSeparating t := by
  intro x hx y hy hxy
  exact h x (hts hx) y (hts hy) hxy

/-- Every set family directed-separates the empty set. -/
@[simp]
theorem isDirectedSeparating_empty_right {α : Type*} (𝒰 : Finset (Finset α)) :
    𝒰.IsDirectedSeparating ∅ := by
  intro x hx
  simp at hx

/-- Every set family directed-separates a singleton. -/
@[simp]
theorem isDirectedSeparating_singleton_right {α : Type*} (𝒰 : Finset (Finset α)) (x : α) :
    𝒰.IsDirectedSeparating {x} := by
  intro a ha b hb hab
  rw [mem_singleton] at ha hb
  exact False.elim (hab (ha.trans hb.symm))

/-- Every set family directed-separates a subset of cardinality at most `1`. -/
theorem isDirectedSeparating_of_card_le_one {α : Type*} {𝒰 : Finset (Finset α)} {s : Finset α}
    (hs : s.card ≤ 1) : 𝒰.IsDirectedSeparating s := by
  intro x hx y hy hxy
  exact False.elim (hxy (card_le_one.mp hs x hx y hy))

/-- On any nontrivial type, there exist a set `s` with `2 ≤ s.card` and a family
directed-separating `s`. -/
theorem exists_isDirectedSeparating_nontrivial {α : Type*} [Nontrivial α] :
    ∃ (𝒰 : Finset (Finset α)) (s : Finset α), 2 ≤ s.card ∧ 𝒰.IsDirectedSeparating s := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  refine ⟨{{x}, {y}}, {x, y}, by simp [hxy], ?_⟩
  intro a ha b hb hab
  simp only [mem_insert, mem_singleton] at ha hb
  refine ⟨{a}, ?_, mem_singleton_self a, fun h ↦ hab (mem_singleton.mp h).symm⟩
  rcases ha with rfl | rfl <;> simp

/-- On any nontrivial type, there exist a nonempty pair-separating family `𝒰` and a set `s` with
`2 ≤ s.card` such that `𝒰` is not directed-separating on `s`. -/
theorem exists_not_isDirectedSeparating_nontrivial {α : Type*} [Nontrivial α] :
    ∃ (𝒰 : Finset (Finset α)) (s : Finset α),
      𝒰.Nonempty ∧ 2 ≤ s.card ∧ 𝒰.IsPairSeparating s ∧ ¬ 𝒰.IsDirectedSeparating s := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  refine ⟨{{x}}, {x, y}, singleton_nonempty _, by simp [hxy], ?_, ?_⟩
  · intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    refine ⟨{x}, mem_singleton_self _, ?_⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact Or.inl ⟨mem_singleton_self a, fun h ↦ hab (mem_singleton.mp h).symm⟩
    · exact Or.inr ⟨mem_singleton_self b, fun h ↦ hab (mem_singleton.mp h)⟩
    · exact False.elim (hab rfl)
  · intro hdir
    obtain ⟨A, hA, hyA, hxA⟩ := hdir y (by simp) x (by simp) hxy.symm
    rw [mem_singleton] at hA
    subst hA
    exact hxA (mem_singleton_self x)

/-- If `𝒰` directed-separates `s`, then the membership-fiber image
`s.image (fun x ↦ 𝒰.filter (x ∈ ·))` is an antichain under `⊆` of cardinality `s.card`. -/
theorem IsDirectedSeparating.isAntichain_trace {α : Type*} [DecidableEq α]
    {𝒰 : Finset (Finset α)} {s : Finset α} (h : 𝒰.IsDirectedSeparating s) :
    IsAntichain (· ⊆ ·)
        ((s.image fun x ↦ 𝒰.filter (x ∈ ·) : Finset (Finset (Finset α))) :
          Set (Finset (Finset α))) ∧
      (s.image fun x ↦ 𝒰.filter (x ∈ ·)).card = s.card := by
  refine ⟨?_, card_image_of_injOn (injOn_filter_mem_of_isPairSeparating h.isPairSeparating)⟩
  intro ℬ₁ h₁ ℬ₂ h₂ hne hsub
  rw [mem_coe, mem_image] at h₁ h₂
  obtain ⟨x, hx, rfl⟩ := h₁
  obtain ⟨y, hy, rfl⟩ := h₂
  have hxy : x ≠ y := fun heq ↦ hne (by subst heq; rfl)
  obtain ⟨A, hA, hxA, hyA⟩ := h x hx y hy hxy
  have hmem : A ∈ 𝒰.filter (y ∈ ·) := hsub (mem_filter.mpr ⟨hA, hxA⟩)
  exact hyA (mem_filter.mp hmem).2

/-- Sperner upper bound for directed separation: if `𝒰` directed-separates `s`, then
`s.card ≤ 𝒰.card.choose (𝒰.card / 2)`. -/
theorem IsDirectedSeparating.card_le_choose_middle {α : Type*} {𝒰 : Finset (Finset α)}
    {s : Finset α} (h : 𝒰.IsDirectedSeparating s) :
    s.card ≤ 𝒰.card.choose (𝒰.card / 2) := by
  classical
  let φ : α → Finset ↥𝒰 := fun x ↦ univ.filter fun A : ↥𝒰 ↦ x ∈ A.1
  let 𝒜 : Finset (Finset ↥𝒰) := s.image φ
  have hinj : Set.InjOn φ s := by
    intro x hx y hy hfeq
    by_contra hxy
    obtain ⟨A, hA, hxA, hyA⟩ := h x hx y hy hxy
    have hmem : (⟨A, hA⟩ : ↥𝒰) ∈ φ x := mem_filter.mpr ⟨mem_univ _, hxA⟩
    rw [hfeq] at hmem
    exact hyA (mem_filter.mp hmem).2
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset ↥𝒰)) := by
    intro B₁ h₁ B₂ h₂ hne hsub
    rw [mem_coe, mem_image] at h₁ h₂
    obtain ⟨x, hx, rfl⟩ := h₁
    obtain ⟨y, hy, rfl⟩ := h₂
    have hxy : x ≠ y := fun heq ↦ hne (congr_arg φ heq)
    obtain ⟨A, hA, hxA, hyA⟩ := h x hx y hy hxy
    have hmem : (⟨A, hA⟩ : ↥𝒰) ∈ φ y := hsub (mem_filter.mpr ⟨mem_univ _, hxA⟩)
    exact hyA (mem_filter.mp hmem).2
  have hsperner := hanti.sperner
  simpa [𝒜, card_image_of_injOn hinj, Fintype.card_coe] using hsperner

/-- Converse Sperner coordinate-section construction: if `n ≤ m.choose (m / 2)`, there exists a
family `𝒰` on `Fin n` with `𝒰.card ≤ m` that directed-separates all of `Fin n`. -/
theorem exists_isDirectedSeparating_of_le_choose_middle {n m : ℕ}
    (h : n ≤ m.choose (m / 2)) :
    ∃ 𝒰 : Finset (Finset (Fin n)), 𝒰.card ≤ m ∧ 𝒰.IsDirectedSeparating univ := by
  let 𝒜 : Finset (Finset (Fin m)) := powersetCard (m / 2) univ
  have hcard : Fintype.card (Fin n) ≤ Fintype.card ↥𝒜 := by
    simpa [𝒜, Fintype.card_coe, card_powersetCard] using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  let A : Fin m → Finset (Fin n) := fun i ↦ univ.filter fun x : Fin n ↦ i ∈ (f x).1
  refine ⟨univ.image A, ?_, ?_⟩
  · exact card_image_le.trans (by simp)
  · intro x _ y _ hxy
    have hfx : ((f x).1).card = m / 2 := (mem_powersetCard.mp (f x).2).2
    have hfy : ((f y).1).card = m / 2 := (mem_powersetCard.mp (f y).2).2
    have hnsub : ¬ (f x).1 ⊆ (f y).1 := by
      intro hsub
      have heq : (f x).1 = (f y).1 := eq_of_subset_of_card_le hsub (by omega)
      exact hxy (f.injective (Subtype.ext heq))
    obtain ⟨i, hix, hiy⟩ := not_subset.mp hnsub
    refine ⟨A i, mem_image.mpr ⟨i, mem_univ i, rfl⟩, ?_, ?_⟩
    · simp [A, hix]
    · simp [A, hiy]

/-- Exact-cardinality converse Sperner construction: if `n ≤ m.choose (m / 2)` and `m ≤ 2 ^ n`,
there exists a family `𝒰` on `Fin n` with `𝒰.card = m` that directed-separates all of `Fin n`. -/
theorem exists_isDirectedSeparating_card_eq_of_le_choose_middle {n m : ℕ}
    (h : n ≤ m.choose (m / 2)) (hm : m ≤ 2 ^ n) :
    ∃ 𝒰 : Finset (Finset (Fin n)), 𝒰.card = m ∧ 𝒰.IsDirectedSeparating univ := by
  obtain ⟨𝒰₀, hcard₀, hsep₀⟩ := exists_isDirectedSeparating_of_le_choose_middle h
  have hm' : m ≤ Fintype.card (Finset (Fin n)) := by simpa using hm
  obtain ⟨𝒰, hsub, hcard⟩ := exists_superset_card_eq hcard₀ hm'
  exact ⟨𝒰, hcard, hsep₀.mono_left hsub⟩

/-- Necessary and sufficient conditions for the existence of a directed-separating family of exact
cardinality `m` on `Fin n`. -/
theorem exists_isDirectedSeparating_card_eq_iff {n m : ℕ} :
    (∃ 𝒰 : Finset (Finset (Fin n)), 𝒰.card = m ∧ 𝒰.IsDirectedSeparating univ) ↔
      n ≤ m.choose (m / 2) ∧ m ≤ 2 ^ n := by
  constructor
  · rintro ⟨𝒰, rfl, hsep⟩
    refine ⟨?_, ?_⟩
    · simpa using hsep.card_le_choose_middle
    · simpa using card_le_univ 𝒰
  · rintro ⟨h, hm⟩
    exact exists_isDirectedSeparating_card_eq_of_le_choose_middle h hm

/-! ### 3. Minimum Directed-Separation Threshold -/

/-- The minimum cardinality of a set family on `Fin n` that directed-separates all of `Fin n`. -/
noncomputable def dirSepMin (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ 𝒰 : Finset (Finset (Fin n)), 𝒰.card = m ∧ 𝒰.IsDirectedSeparating univ}

/-- Definitional expansion of `Finset.dirSepMin`. -/
theorem dirSepMin_def (n : ℕ) :
    dirSepMin n =
      sInf {m : ℕ | ∃ 𝒰 : Finset (Finset (Fin n)), 𝒰.card = m ∧ 𝒰.IsDirectedSeparating univ} := by
  rfl

private theorem isDirectedSeparating_singletons (n : ℕ) :
    (univ.image (fun x : Fin n ↦ ({x} : Finset (Fin n)))).IsDirectedSeparating univ := by
  intro x _ y _ hxy
  refine ⟨{x}, mem_image.mpr ⟨x, mem_univ x, rfl⟩, mem_singleton_self x, ?_⟩
  simp [hxy.symm]

/-- For every `n : ℕ`, there exists a directed-separating family on `Fin n` of exact cardinality
`dirSepMin n`. -/
theorem exists_isDirectedSeparating_card_eq_dirSepMin (n : ℕ) :
    ∃ 𝒰 : Finset (Finset (Fin n)), 𝒰.card = dirSepMin n ∧ 𝒰.IsDirectedSeparating univ := by
  have hne : ({m : ℕ | ∃ 𝒰 : Finset (Finset (Fin n)),
      𝒰.card = m ∧ 𝒰.IsDirectedSeparating univ} : Set ℕ).Nonempty :=
    ⟨_, _, rfl, isDirectedSeparating_singletons n⟩
  rw [dirSepMin_def]
  exact Nat.sInf_mem hne

/-- Any family `𝒰` directed-separating a finite type `α` has cardinality at least
`dirSepMin (Fintype.card α)`. -/
theorem IsDirectedSeparating.dirSepMin_le {α : Type*} [Fintype α] {𝒰 : Finset (Finset α)}
    (h : 𝒰.IsDirectedSeparating univ) : dirSepMin (Fintype.card α) ≤ 𝒰.card := by
  let e := Fintype.equivFin α
  let 𝒱 : Finset (Finset (Fin (Fintype.card α))) := 𝒰.map (mapFamilyEmbedding e.toEmbedding)
  have hcard : 𝒱.card = 𝒰.card := card_map _
  have hsep : 𝒱.IsDirectedSeparating univ := by
    intro x _ y _ hxy
    have hne : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
    obtain ⟨A, hA, hxA, hyA⟩ := h (e.symm x) (mem_univ _) (e.symm y) (mem_univ _) hne
    refine ⟨A.map e.toEmbedding, mem_map.mpr ⟨A, hA, rfl⟩, ?_, ?_⟩
    · simpa [mem_map_equiv] using hxA
    · simpa [mem_map_equiv] using hyA
  rw [dirSepMin_def]
  exact hcard ▸ Nat.sInf_le ⟨𝒱, rfl, hsep⟩

/-- Sperner lower bound on `dirSepMin n`: `n ≤ (dirSepMin n).choose (dirSepMin n / 2)`. -/
theorem le_choose_middle_dirSepMin (n : ℕ) :
    n ≤ (dirSepMin n).choose (dirSepMin n / 2) := by
  obtain ⟨𝒰, hcard, hsep⟩ := exists_isDirectedSeparating_card_eq_dirSepMin n
  have hle := hsep.card_le_choose_middle
  simpa [hcard] using hle

/-- If `n ≤ m.choose (m / 2)`, then `dirSepMin n ≤ m`. -/
theorem dirSepMin_le_of_le_choose_middle {n m : ℕ} (h : n ≤ m.choose (m / 2)) :
    dirSepMin n ≤ m := by
  obtain ⟨𝒰, hcard, hsep⟩ := exists_isDirectedSeparating_of_le_choose_middle h
  have hmem : 𝒰.card ∈ {k : ℕ | ∃ 𝒱 : Finset (Finset (Fin n)),
      𝒱.card = k ∧ 𝒱.IsDirectedSeparating univ} := ⟨𝒰, rfl, hsep⟩
  rw [dirSepMin_def]
  exact (Nat.sInf_le hmem).trans hcard

private theorem choose_middle_mono : Monotone (fun m : ℕ ↦ m.choose (m / 2)) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hdiv1 : 2 * k / 2 = k := by omega
    have hdiv2 : (2 * k + 1) / 2 = k := by omega
    rw [hdiv1, hdiv2]
    exact Nat.choose_le_succ (2 * k) k
  · have hdiv1 : (2 * k + 1) / 2 = k := by omega
    have hdiv2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [hdiv1, hdiv2, Nat.choose_succ_succ]
    exact Nat.le_add_right _ _

/-- Galois-style threshold characterization: `dirSepMin n ≤ m ↔ n ≤ m.choose (m / 2)`. -/
theorem dirSepMin_le_iff_le_choose_middle {n m : ℕ} :
    dirSepMin n ≤ m ↔ n ≤ m.choose (m / 2) := by
  exact ⟨fun h ↦ (le_choose_middle_dirSepMin n).trans (choose_middle_mono h),
    dirSepMin_le_of_le_choose_middle⟩

/-- Exact central-binomial `sInf` formula:
`dirSepMin n = sInf {m : ℕ | n ≤ m.choose (m / 2)}`. -/
theorem dirSepMin_eq_sInf_choose (n : ℕ) :
    dirSepMin n = sInf {m : ℕ | n ≤ m.choose (m / 2)} := by
  have hne : ({m : ℕ | n ≤ m.choose (m / 2)} : Set ℕ).Nonempty :=
    ⟨dirSepMin n, le_choose_middle_dirSepMin n⟩
  apply le_antisymm
  · exact dirSepMin_le_of_le_choose_middle (Nat.sInf_mem hne)
  · exact Nat.sInf_le (show n ≤ (dirSepMin n).choose (dirSepMin n / 2) from
      le_choose_middle_dirSepMin n)

/-- `dirSepMin` is monotone in `n`. -/
theorem dirSepMin_mono : Monotone dirSepMin := by
  intro _ _ h
  exact dirSepMin_le_of_le_choose_middle (h.trans (le_choose_middle_dirSepMin _))

/-- Exact evaluation `dirSepMin 0 = 0`. -/
@[simp]
theorem dirSepMin_zero : dirSepMin 0 = 0 := by
  simpa using dirSepMin_le_of_le_choose_middle (m := 0) (by decide)

/-- Exact evaluation `dirSepMin 1 = 0`. -/
@[simp]
theorem dirSepMin_one : dirSepMin 1 = 0 := by
  simpa using dirSepMin_le_of_le_choose_middle (m := 0) (by decide)

/-- Exact evaluation `dirSepMin 2 = 2`. -/
theorem dirSepMin_two : dirSepMin 2 = 2 := by
  apply le_antisymm (dirSepMin_le_of_le_choose_middle (by decide))
  by_contra hlt
  have hle : dirSepMin 2 ≤ 1 := by omega
  have hch := (dirSepMin_le_iff_le_choose_middle.mp hle)
  norm_num at hch

/-- Exact evaluation `dirSepMin 3 = 3`. -/
theorem dirSepMin_three : dirSepMin 3 = 3 := by
  apply le_antisymm (dirSepMin_le_of_le_choose_middle (by decide))
  by_contra hlt
  have hle : dirSepMin 3 ≤ 2 := by omega
  have hch := (dirSepMin_le_iff_le_choose_middle.mp hle)
  norm_num at hch

/-- Exact evaluation `dirSepMin 4 = 4`. -/
theorem dirSepMin_four : dirSepMin 4 = 4 := by
  apply le_antisymm (dirSepMin_le_of_le_choose_middle (by decide))
  by_contra hlt
  have hle : dirSepMin 4 ≤ 3 := by omega
  have hch := (dirSepMin_le_iff_le_choose_middle.mp hle)
  norm_num at hch

/-! ### 4. Quantitative Bounds and Chung–Graham–Winkler Asymptotic -/

/-- Minimum pair separation never exceeds minimum directed separation. -/
theorem pairSepMin_le_dirSepMin (n : ℕ) : pairSepMin n ≤ dirSepMin n := by
  obtain ⟨𝒰, hcard, hsep⟩ := exists_isDirectedSeparating_card_eq_dirSepMin n
  simpa [hcard] using hsep.isPairSeparating.pairSepMin_le

/-- Binary ceiling-logarithm lower bound: `Nat.clog 2 n ≤ dirSepMin n`. -/
theorem clog_le_dirSepMin (n : ℕ) : Nat.clog 2 n ≤ dirSepMin n := by
  simpa [pairSepMin_eq_clog] using pairSepMin_le_dirSepMin n

/-- Real base-`2` logarithm lower bound: for `1 ≤ n`, `Real.logb 2 n ≤ dirSepMin n`. -/
theorem logb_le_dirSepMin {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 n ≤ (dirSepMin n : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_natCast]
  have hpow : n ≤ 2 ^ dirSepMin n :=
    (Nat.clog_le_iff_le_pow (by decide)).mp (clog_le_dirSepMin n)
  exact_mod_cast hpow

private theorem two_pow_le_succ_mul_choose_middle (m : ℕ) :
    2 ^ m ≤ (m + 1) * m.choose (m / 2) := by
  calc
    2 ^ m = ∑ k ∈ range (m + 1), m.choose k := (Nat.sum_range_choose m).symm
    _ ≤ ∑ _k ∈ range (m + 1), m.choose (m / 2) :=
      sum_le_sum fun k _ ↦ Nat.choose_le_middle k m
    _ = (m + 1) * m.choose (m / 2) := by simp

/-- Explicit sufficient condition for `dirSepMin n ≤ m`: if `(m + 1) * n ≤ 2 ^ m`, then
`dirSepMin n ≤ m`. -/
theorem dirSepMin_le_of_mul_le_two_pow {n m : ℕ} (h : (m + 1) * n ≤ 2 ^ m) :
    dirSepMin n ≤ m := by
  apply dirSepMin_le_of_le_choose_middle
  exact Nat.le_of_mul_le_mul_left (h.trans (two_pow_le_succ_mul_choose_middle m)) (by omega)

/-- Explicit iterated-logarithmic upper bound with additive constant `1`. -/
theorem dirSepMin_le_clog_add_one (n : ℕ) :
    dirSepMin n ≤ Nat.clog 2 n + Nat.clog 2 (Nat.clog 2 n + 2) + 1 := by
  set k := Nat.clog 2 n
  set l := Nat.clog 2 (k + 2)
  apply dirSepMin_le_of_mul_le_two_pow
  have hk : n ≤ 2 ^ k := Nat.le_pow_clog (by decide) n
  have hl : k + 2 ≤ 2 ^ l := Nat.le_pow_clog (by decide) (k + 2)
  have hll : l ≤ 2 ^ l := Nat.lt_two_pow_self.le
  have hsum : k + l + 1 + 1 ≤ 2 ^ (l + 1) := by
    calc
      k + l + 1 + 1 = (k + 2) + l := by omega
      _ ≤ 2 ^ l + 2 ^ l := Nat.add_le_add hl hll
      _ = 2 ^ (l + 1) := by ring
  calc
    (k + l + 1 + 1) * n ≤ 2 ^ (l + 1) * 2 ^ k := Nat.mul_le_mul hsum hk
    _ = 2 ^ (k + l + 1) := by ring

/-- Explicit iterated-logarithmic upper bound
`dirSepMin n ≤ clog 2 n + clog 2 (clog 2 n + 2) + 2`. -/
theorem dirSepMin_le_clog_add (n : ℕ) :
    dirSepMin n ≤ Nat.clog 2 n + Nat.clog 2 (Nat.clog 2 n + 2) + 2 := by
  exact (dirSepMin_le_clog_add_one n).trans (by omega)

private theorem logb_two_sqrt {x : ℝ} (hx : 0 < x) :
    Real.logb 2 (Real.sqrt x) = (1 / 2) * Real.logb 2 x := by
  have hsq : Real.logb 2 ((Real.sqrt x) ^ 2) = Real.logb 2 x := by
    rw [Real.sq_sqrt hx.le]
  rw [Real.logb_pow, Nat.cast_ofNat] at hsq
  linarith

private theorem two_le_logb_two_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    2 ≤ Real.logb 2 (n : ℝ) := by
  have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  by_contra! hlt
  have hlt' : Real.logb 2 (n : ℝ) < Real.logb 2 4 := by linarith
  rw [Real.logb_lt_logb_iff (by norm_num) (by positivity) (by norm_num)] at hlt'
  linarith

private theorem logb_two_logb_two_pos_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  have h2 := two_le_logb_two_of_four_le hn
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
  linarith [Real.rpow_zero (2 : ℝ)]

private theorem add_two_le_two_pow {k : ℕ} (hk : 2 ≤ k) : k + 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    calc
      k + 1 + 2 = (k + 2) + 1 := by omega
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add ih hpos
      _ = 2 ^ (k + 1) := by ring

private theorem two_pow_div_sqrt_pi_mul_lt_choose_middle {m : ℕ} (hm : 2 ≤ m) :
    (2 : ℝ) ^ m / Real.sqrt (Real.pi * m) < (m.choose (m / 2) : ℝ) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hk : 1 ≤ k := by omega
    have hdiv : 2 * k / 2 = k := by omega
    rw [hdiv]
    have hwallis := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose k
    have hpow : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
      rw [pow_mul]
      norm_num
    have hrad : Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2)) ≤
        Real.sqrt (Real.pi * ((2 * k : ℕ) : ℝ)) := by
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      push_cast
      have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      linarith
    have hpos : 0 < Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2)) := by
      apply Real.sqrt_pos.mpr
      apply mul_pos Real.pi_pos
      positivity
    calc
      (2 : ℝ) ^ (2 * k) / Real.sqrt (Real.pi * ((2 * k : ℕ) : ℝ)) ≤
          (4 : ℝ) ^ k / Real.sqrt (Real.pi * ((k : ℝ) + 1 / 2)) := by
        rw [hpow]
        exact div_le_div_of_nonneg_left (by positivity) hpos hrad
      _ < ((2 * k).choose k : ℝ) := hwallis
  · have hk : 1 ≤ k := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [hdiv]
    have hchoose : 2 * (2 * k + 1).choose k = (2 * (k + 1)).choose (k + 1) := by
      have hsymm : (2 * k + 1).choose (k + 1) = (2 * k + 1).choose k := by
        simpa [show 2 * k + 1 - k = k + 1 by omega] using
          Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
      calc
        2 * (2 * k + 1).choose k =
            (2 * k + 1).choose k + (2 * k + 1).choose (k + 1) := by omega
        _ = (2 * k + 2).choose (k + 1) := (Nat.choose_succ_succ (2 * k + 1) k).symm
        _ = (2 * (k + 1)).choose (k + 1) := by ring_nf
    have hwallis := Nat.four_pow_div_sqrt_pi_mul_lt_two_mul_choose (k + 1)
    have hrad : Real.sqrt (Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2)) ≤
        Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)) := by
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
      push_cast
      have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      linarith
    have hpos : 0 < Real.sqrt (Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2)) := by
      apply Real.sqrt_pos.mpr
      apply mul_pos Real.pi_pos
      positivity
    have hpow : (4 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ (2 * k + 1) := by
      calc
        (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * (k + 1)) := by
          rw [pow_mul]
          norm_num
        _ = 2 * (2 : ℝ) ^ (2 * k + 1) := by ring
    have hlt2 : 2 * ((2 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ))) <
        2 * (((2 * k + 1).choose k : ℕ) : ℝ) := by
      calc
        2 * ((2 : ℝ) ^ (2 * k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ))) =
            (4 : ℝ) ^ (k + 1) / Real.sqrt (Real.pi * ((2 * k + 1 : ℕ) : ℝ)) := by
          rw [hpow, mul_div_assoc]
        _ ≤ (4 : ℝ) ^ (k + 1) / Real.sqrt (Real.pi * (((k + 1 : ℕ) : ℝ) + 1 / 2)) :=
          div_le_div_of_nonneg_left (by positivity) hpos hrad
        _ < ((2 * (k + 1)).choose (k + 1) : ℝ) := hwallis
        _ = 2 * (((2 * k + 1).choose k : ℕ) : ℝ) := by exact_mod_cast hchoose.symm
    linarith

/-- Non-asymptotic Chung–Graham–Winkler lower bound: for all `2 ≤ n`,
`Real.logb 2 n + (1 / 2) * Real.logb 2 (Real.logb 2 n) ≤ dirSepMin n`. -/
theorem logb_add_half_logb_logb_le_dirSepMin {n : ℕ} (hn : 2 ≤ n) :
    Real.logb 2 n + (1 / 2) * Real.logb 2 (Real.logb 2 n) ≤ (dirSepMin n : ℝ) := by
  set m := dirSepMin n
  have hn1 : 1 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_ge_one : 1 ≤ Real.logb 2 n := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    by_contra! hlt
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      Real.logb_lt_logb_iff (by norm_num) hnpos (by norm_num)] at hlt
    linarith
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have hm_ge_log : Real.logb 2 n ≤ (m : ℝ) := logb_le_dirSepMin hn1
  have hsqrt_le : Real.sqrt (Real.logb 2 n) ≤ Real.sqrt ((m : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hn_le_ch : (n : ℝ) ≤ (m.choose (m / 2) : ℝ) :=
    Nat.cast_le.mpr (le_choose_middle_dirSepMin n)
  have hprod : (n : ℝ) * Real.sqrt (Real.logb 2 n) ≤ (2 : ℝ) ^ m := by
    calc
      (n : ℝ) * Real.sqrt (Real.logb 2 n) ≤
          (m.choose (m / 2) : ℝ) * Real.sqrt ((m : ℝ) + 1) :=
        mul_le_mul hn_le_ch hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ m := Nat.choose_middle_mul_sqrt_le_two_pow m
  have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 n) := Real.sqrt_pos.mpr hlog_pos
  have hlog_prod : Real.logb 2 ((n : ℝ) * Real.sqrt (Real.logb 2 n)) ≤ (m : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (mul_pos hnpos hsqrt_pos), Real.rpow_natCast]
    exact hprod
  rw [Real.logb_mul hnpos.ne' hsqrt_pos.ne', logb_two_sqrt hlog_pos] at hlog_prod
  exact hlog_prod

/-- Non-asymptotic Chung–Graham–Winkler upper bound: for all `4 ≤ n`,
`dirSepMin n < Real.logb 2 n + (1 / 2) * Real.logb 2 (Real.logb 2 n) + Real.logb 2 (4 * √π)`. -/
theorem dirSepMin_lt_logb_add_half_logb_logb_add {n : ℕ} (hn : 4 ≤ n) :
    (dirSepMin n : ℝ) <
      Real.logb 2 n + (1 / 2) * Real.logb 2 (Real.logb 2 n) +
        Real.logb 2 (4 * Real.sqrt Real.pi) := by
  set m := dirSepMin n
  have hm4 : 4 ≤ m := by
    simpa [dirSepMin_four] using dirSepMin_mono hn
  have hm_pred2 : 2 ≤ m - 1 := by omega
  have hmin : (m - 1).choose ((m - 1) / 2) < n := by
    by_contra hge
    have hle := dirSepMin_le_of_le_choose_middle (Nat.not_lt.mp hge)
    omega
  have hwallis : (2 : ℝ) ^ (m - 1) / Real.sqrt (Real.pi * ((m - 1 : ℕ) : ℝ)) < (n : ℝ) :=
    (two_pow_div_sqrt_pi_mul_lt_choose_middle hm_pred2).trans_le (Nat.cast_le.mpr hmin.le)
  have hrad_pos : 0 < Real.sqrt (Real.pi * ((m - 1 : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr (by omega)))
  have hpow_pred : (2 : ℝ) ^ (m - 1) < (n : ℝ) * Real.sqrt (Real.pi * ((m - 1 : ℕ) : ℝ)) :=
    (div_lt_iff₀ hrad_pos).mp hwallis
  have hlog_ge_two : 2 ≤ Real.logb 2 n := two_le_logb_two_of_four_le hn
  have hlog_pos : 0 < Real.logb 2 n := by linarith
  have hk2 : 2 ≤ Nat.clog 2 n := by
    rw [← (show Nat.clog 2 4 = 2 by decide)]
    exact Nat.clog_mono_right 2 hn
  have hl_le_k : Nat.clog 2 (Nat.clog 2 n + 2) ≤ Nat.clog 2 n :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (add_two_le_two_pow hk2)
  have hk_lt_log : (Nat.clog 2 n : ℝ) < Real.logb 2 n + 1 := by
    have hpred_lt : 2 ^ (Nat.clog 2 n - 1) < n :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have hlt_log : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 n := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast hpred_lt
    have hk1 : 1 ≤ Nat.clog 2 n := by omega
    rw [Nat.cast_sub hk1, Nat.cast_one] at hlt_log
    linarith
  have hm_le_four_log : (m : ℝ) ≤ 4 * Real.logb 2 n := by
    have hm_le_2k1 : m ≤ 2 * Nat.clog 2 n + 1 := by
      have h1 := dirSepMin_le_clog_add_one n
      omega
    have hmR : (m : ℝ) ≤ 2 * (Nat.clog 2 n : ℝ) + 1 := by exact_mod_cast hm_le_2k1
    linarith
  have hsqrt_m_lt : Real.sqrt (Real.pi * ((m - 1 : ℕ) : ℝ)) <
      2 * Real.sqrt Real.pi * Real.sqrt (Real.logb 2 n) := by
    have hm1_lt : ((m - 1 : ℕ) : ℝ) < 4 * Real.logb 2 n := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hlt_sq : Real.sqrt (Real.pi * ((m - 1 : ℕ) : ℝ)) <
        Real.sqrt (Real.pi * (4 * Real.logb 2 n)) := by
      apply Real.sqrt_lt_sqrt (by positivity)
      exact mul_lt_mul_of_pos_left hm1_lt Real.pi_pos
    have hrhs : Real.sqrt (Real.pi * (4 * Real.logb 2 n)) =
        2 * Real.sqrt Real.pi * Real.sqrt (Real.logb 2 n) := by
      calc
        Real.sqrt (Real.pi * (4 * Real.logb 2 n)) =
            Real.sqrt ((2 : ℝ) ^ 2 * (Real.pi * Real.logb 2 n)) := by ring_nf
        _ = Real.sqrt ((2 : ℝ) ^ 2) * Real.sqrt (Real.pi * Real.logb 2 n) :=
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2) _
        _ = 2 * (Real.sqrt Real.pi * Real.sqrt (Real.logb 2 n)) := by
          rw [Real.sqrt_sq (by norm_num), Real.sqrt_mul Real.pi_pos.le]
        _ = 2 * Real.sqrt Real.pi * Real.sqrt (Real.logb 2 n) := by ring
    exact hlt_sq.trans_eq hrhs
  have htwo_pow_m : (2 : ℝ) ^ m <
      (n : ℝ) * Real.sqrt (Real.logb 2 n) * (4 * Real.sqrt Real.pi) := by
    have hm_split : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ m by omega)]
      ring
    have hnpos : (0 : ℝ) < n := by positivity
    calc
      (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := hm_split
      _ < 2 * ((n : ℝ) * Real.sqrt (Real.pi * ((m - 1 : ℕ) : ℝ))) := by linarith
      _ < 2 * ((n : ℝ) * (2 * Real.sqrt Real.pi * Real.sqrt (Real.logb 2 n))) := by
        nlinarith [mul_lt_mul_of_pos_left hsqrt_m_lt hnpos]
      _ = (n : ℝ) * Real.sqrt (Real.logb 2 n) * (4 * Real.sqrt Real.pi) := by ring
  have hrhs_pos : 0 < (n : ℝ) * Real.sqrt (Real.logb 2 n) * (4 * Real.sqrt Real.pi) :=
    mul_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr hlog_pos))
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
  have hlog_lt : (m : ℝ) <
      Real.logb 2 ((n : ℝ) * Real.sqrt (Real.logb 2 n) * (4 * Real.sqrt Real.pi)) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hrhs_pos, Real.rpow_natCast]
    exact htwo_pow_m
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hsq_ne : Real.sqrt (Real.logb 2 n) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
  have hpi_ne : 4 * Real.sqrt Real.pi ≠ 0 :=
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)).ne'
  rw [Real.logb_mul (mul_ne_zero hn_ne hsq_ne) hpi_ne, Real.logb_mul hn_ne hsq_ne,
    logb_two_sqrt hlog_pos] at hlog_lt
  exact hlog_lt

/-- Chung–Graham–Winkler (1985) exact second-order asymptotic for the minimum directed-separating
family size:
$$\lim_{n \to \infty} \frac{\mathrm{dirSepMin}(n) - \log_2 n}{\log_2 (\log_2 n)} = \frac{1}{2}.$$ -/
theorem tendsto_dirSepMin_sub_logb_div_logb_logb :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((dirSepMin n : ℝ) - Real.logb 2 n) / Real.logb 2 (Real.logb 2 n))
      Filter.atTop (nhds (1 / 2)) := by
  have hlog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hloglog_atTop : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (Real.logb 2 (n : ℝ)))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp hlog_atTop
  have herr : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb 2 (4 * Real.sqrt Real.pi) / Real.logb 2 (Real.logb 2 (n : ℝ)))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hloglog_atTop
  have hupper_lim : Filter.Tendsto
      (fun n : ℕ ↦
        (1 / 2 : ℝ) +
          Real.logb 2 (4 * Real.sqrt Real.pi) / Real.logb 2 (Real.logb 2 (n : ℝ)))
      Filter.atTop (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hll_pos := logb_two_logb_two_pos_of_four_le hn
    have hlow := logb_add_half_logb_logb_le_dirSepMin (by omega : 2 ≤ n)
    rw [le_div_iff₀ hll_pos]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    have hll_pos := logb_two_logb_two_pos_of_four_le hn
    have hhigh := (dirSepMin_lt_logb_add_half_logb_logb_add hn).le
    rw [div_le_iff₀ hll_pos]
    have hmul : ((1 / 2 : ℝ) +
          Real.logb 2 (4 * Real.sqrt Real.pi) / Real.logb 2 (Real.logb 2 (n : ℝ))) *
        Real.logb 2 (Real.logb 2 (n : ℝ)) =
        (1 / 2) * Real.logb 2 (Real.logb 2 (n : ℝ)) +
          Real.logb 2 (4 * Real.sqrt Real.pi) := by
      rw [add_mul, div_mul_cancel₀ _ hll_pos.ne']
    linarith

end Finset
