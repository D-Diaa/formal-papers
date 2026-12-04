module

public import PaperLib.Topology.TopologicalSpace.Semitopology.Closure
public import Mathlib.Data.Set.Card

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Nonempty Open Interiors, All-but-$f$-many Semitopologies, and $n$-Twined Quorum Spaces

This module develops quorum-intersection properties on semitopological spaces
(`PaperLib.Semitopology`): subsets with nonempty open interior and their complement duality with
`PaperLib.Semitopology.Dense`, the all-but-`f`-many semitopology `PaperLib.Semitopology.allBut`
on `Fin N` (together with its open-interior, density, discrete, indiscrete, and
intersection-closure characterizations), and `n`-twined semitopologies
(`PaperLib.Semitopology.IsNTwined`), including monotonicity in `n`, characterizations via
density of finite intersections and `PaperLib.Semitopology.IsTopen`, the exact `n * f < N`
threshold for `PaperLib.Semitopology.allBut`, and concrete sharpness and non-topological
witnesses.

## Main definitions

- `PaperLib.Semitopology.HasNonemptyOpenInterior`, `PaperLib.Semitopology.allBut`,
  `PaperLib.Semitopology.IsNTwined`.

## Main results

- `PaperLib.Semitopology.hasNonemptyOpenInterior_def`,
  `PaperLib.Semitopology.hasNonemptyOpenInterior_iff`,
  `PaperLib.Semitopology.hasNonemptyOpenInterior_iff_interior_nonempty`,
  `PaperLib.Semitopology.dense_iff_not_hasNonemptyOpenInterior_compl`,
  `PaperLib.Semitopology.hasNonemptyOpenInterior_iff_not_dense_compl`,
  `PaperLib.Semitopology.Dense.mono`, `PaperLib.Semitopology.dense_univ`,
  `PaperLib.Semitopology.dense_empty_iff`.
- `PaperLib.Semitopology.isOpen_allBut_iff`, `PaperLib.Semitopology.allBut_def`,
  `PaperLib.Semitopology.mem_nonemptyOpens_allBut_iff`,
  `PaperLib.Semitopology.mem_nonemptyOpens_allBut_iff_of_lt`,
  `PaperLib.Semitopology.hasNonemptyOpenInterior_allBut_iff`,
  `PaperLib.Semitopology.hasNonemptyOpenInterior_allBut_iff_of_lt`,
  `PaperLib.Semitopology.dense_allBut_iff`, `PaperLib.Semitopology.dense_allBut_of_eq`,
  `PaperLib.Semitopology.allBut_eq_discrete_iff`,
  `PaperLib.Semitopology.allBut_eq_indiscrete_iff`,
  `PaperLib.Semitopology.forall_isOpen_inter_allBut_iff`.
- `PaperLib.Semitopology.isNTwined_def`, `PaperLib.Semitopology.isNTwined_iff`,
  `PaperLib.Semitopology.isNTwined_zero_iff`, `PaperLib.Semitopology.isNTwined_one`,
  `PaperLib.Semitopology.isNTwined_two_iff`, `PaperLib.Semitopology.isNTwined_three_iff`,
  `PaperLib.Semitopology.isNTwined_two_iff_isTopen_univ`,
  `PaperLib.Semitopology.IsNTwined.mono_of_pos`, `PaperLib.Semitopology.IsNTwined.mono`,
  `PaperLib.Semitopology.isNTwined_succ_iff_inter_dense`,
  `PaperLib.Semitopology.isNTwined_two_iff_forall_nonemptyOpens_dense`,
  `PaperLib.Semitopology.isNTwined_succ_iff_hasNonemptyOpenInterior_dense`,
  `PaperLib.Semitopology.isNTwined_allBut_of_mul_lt`,
  `PaperLib.Semitopology.isNTwined_allBut_iff`,
  `PaperLib.Semitopology.isNTwined_allBut_iff_of_lt`, and concrete witnesses
  (`PaperLib.Semitopology.allBut_zero_zero_isNTwined`,
  `PaperLib.Semitopology.allBut_one_one_isNTwined`,
  `PaperLib.Semitopology.allBut_four_one_isNTwined_three`,
  `PaperLib.Semitopology.not_isNTwined_four_allBut_four_one`,
  `PaperLib.Semitopology.not_forall_isOpen_inter_allBut_four_one`).

## References

- M. J. Gabbay, *Semitopology: distributed collaborative action via topology, algebra, and logic*,
  2024, arXiv:2402.03253.
- M. J. Gabbay, *Semiframes: the algebra of semitopologies and actionable coalitions*,
  Math. Structures Comput. Sci. (2026), DOI `10.1017/s096012952510042x`.
- R. Engelking, *General Topology*, Heldermann Verlag, 1989, ISBN `3-88538-006-4`.
- N. Bourbaki, *Elements of Mathematics. General Topology. Part 1*, Hermann / Addison-Wesley,
  1966, MR0205210.
-/

public section

namespace PaperLib

namespace Semitopology

/-! ### Nonempty open interiors and density duality -/

section InteriorAndDensity

variable {α : Type*} [Semitopology α]

/-- A subset `s` has **nonempty open interior** if it contains a nonempty open subset. -/
def HasNonemptyOpenInterior (s : Set α) : Prop :=
  ∃ O ∈ nonemptyOpens α, O ⊆ s

theorem hasNonemptyOpenInterior_def (s : Set α) :
    HasNonemptyOpenInterior s = (∃ O ∈ nonemptyOpens α, O ⊆ s) := by
  rw [HasNonemptyOpenInterior]

theorem hasNonemptyOpenInterior_iff {s : Set α} :
    HasNonemptyOpenInterior s ↔ ∃ O ∈ nonemptyOpens α, O ⊆ s := Iff.rfl

/-- A subset has nonempty open interior iff its `Semitopology.interior` is nonempty. -/
theorem hasNonemptyOpenInterior_iff_interior_nonempty {s : Set α} :
    HasNonemptyOpenInterior s ↔ (interior s).Nonempty := by
  constructor
  · rintro ⟨O, hO, hOs⟩
    rw [mem_nonemptyOpens_iff] at hO
    exact hO.2.mono ((subset_interior_iff hO.1).mpr hOs)
  · rintro ⟨p, hp⟩
    exact ⟨interior s, mem_nonemptyOpens_iff.mpr ⟨isOpen_interior, ⟨p, hp⟩⟩, interior_subset⟩

/-- Having nonempty open interior is monotone under set inclusion. -/
theorem HasNonemptyOpenInterior.mono {s t : Set α} (hs : HasNonemptyOpenInterior s)
    (hst : s ⊆ t) : HasNonemptyOpenInterior t :=
  let ⟨O, hO, hOs⟩ := hs
  ⟨O, hO, hOs.trans hst⟩

/-- Every nonempty open subset has nonempty open interior. -/
theorem HasNonemptyOpenInterior.of_mem_nonemptyOpens {O : Set α} (hO : O ∈ nonemptyOpens α) :
    HasNonemptyOpenInterior O :=
  ⟨O, hO, Set.Subset.rfl⟩

/-- Any subset with nonempty open interior is nonempty. -/
theorem HasNonemptyOpenInterior.nonempty {s : Set α} (hs : HasNonemptyOpenInterior s) :
    s.Nonempty :=
  let ⟨_, hO, hOs⟩ := hs
  (mem_nonemptyOpens_iff.mp hO).2.mono hOs

/-- In a nonempty semitopological space, `Set.univ` has nonempty open interior. -/
@[simp] theorem hasNonemptyOpenInterior_univ [Nonempty α] :
    HasNonemptyOpenInterior (Set.univ : Set α) :=
  ⟨Set.univ, mem_nonemptyOpens_iff.mpr ⟨isOpen_univ, Set.univ_nonempty⟩, Set.Subset.rfl⟩

/-- The empty set does not have nonempty open interior. -/
@[simp] theorem not_hasNonemptyOpenInterior_empty :
    ¬ HasNonemptyOpenInterior (∅ : Set α) :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- A subset is dense iff its complement has no nonempty open interior. -/
theorem dense_iff_not_hasNonemptyOpenInterior_compl {s : Set α} :
    Dense s ↔ ¬ HasNonemptyOpenInterior sᶜ := by
  rw [dense_iff_forall_nonemptyOpens_inter, hasNonemptyOpenInterior_iff]
  constructor
  · rintro hd ⟨O, hO, hOsub⟩
    obtain ⟨x, hxO, hxs⟩ := hd O hO
    exact hOsub hxO hxs
  · intro hno O hO
    by_contra hne
    apply hno
    exact ⟨O, hO, fun x hxO hxs ↦ hne ⟨x, hxO, hxs⟩⟩

/-- A subset has nonempty open interior iff its complement is not dense. -/
theorem hasNonemptyOpenInterior_iff_not_dense_compl {s : Set α} :
    HasNonemptyOpenInterior s ↔ ¬ Dense sᶜ := by
  rw [dense_iff_not_hasNonemptyOpenInterior_compl, compl_compl, not_not]

/-- Density is monotone under set inclusion. -/
theorem Dense.mono {s t : Set α} (hs : Dense s) (hst : s ⊆ t) : Dense t := by
  rw [dense_iff_closure_eq] at hs ⊢
  exact Set.eq_univ_of_subset (hs ▸ closure_mono hst) rfl

/-- The whole space `Set.univ` is dense in any semitopological space. -/
@[simp] theorem dense_univ : Dense (Set.univ : Set α) :=
  dense_iff_closure_eq.mpr closure_univ

/-- The empty set is dense iff the ambient space is empty. -/
@[simp] theorem dense_empty_iff : Dense (∅ : Set α) ↔ IsEmpty α := by
  rw [dense_iff_closure_eq, closure_empty, eq_comm, Set.univ_eq_empty_iff]

end InteriorAndDensity

/-! ### All-but-`f`-many semitopologies on `Fin N` -/

section AllBut

/-- The **all-but-`f`-many semitopology** on `Fin N` (for `f ≤ N`): a subset is open iff it is
empty or has cardinality at least `N - f`. -/
@[expose, instance_reducible] def allBut (N f : ℕ) (hf : f ≤ N) : Semitopology (Fin N) where
  carrier := {O : Set (Fin N) | O = ∅ ∨ N - f ≤ O.ncard}
  empty_mem' := Or.inl rfl
  univ_mem' := Or.inr <| by
    rw [Set.ncard_univ, Nat.card_fin]
    calc N - f ≤ N - f + f := Nat.le_add_right _ _
      _ = N := Nat.sub_add_cancel hf
  sUnion_mem' S hS := by
    classical
    by_cases hne : ∃ s ∈ S, s ≠ ∅
    · obtain ⟨s, hsS, hsne⟩ := hne
      rcases hS s hsS with rfl | hcard
      · exact False.elim (hsne rfl)
      · exact Or.inr (hcard.trans (Set.ncard_le_ncard (Set.subset_sUnion_of_mem hsS)))
    · push Not at hne
      exact Or.inl (Set.sUnion_eq_empty.mpr hne)

/-- Characterization of open sets in `allBut N f hf`. -/
@[simp] theorem isOpen_allBut_iff {N f : ℕ} {hf : f ≤ N} {O : Set (Fin N)} :
    @IsOpen (Fin N) (allBut N f hf) O ↔ O = ∅ ∨ N - f ≤ O.ncard := Iff.rfl

/-- Definitional unfolding of `PaperLib.Semitopology.allBut`. -/
theorem allBut_def (N f : ℕ) (hf : f ≤ N) :
    allBut N f hf =
      { carrier := {O : Set (Fin N) | O = ∅ ∨ N - f ≤ O.ncard}
        empty_mem' := Or.inl rfl
        univ_mem' := isOpen_allBut_iff.mp (@isOpen_univ (Fin N) (allBut N f hf))
        sUnion_mem' := fun S hS ↦
          isOpen_allBut_iff.mp (@isOpen_sUnion (Fin N) (allBut N f hf) S fun s hs ↦
            isOpen_allBut_iff.mpr (hS s hs)) } :=
  ext fun _ ↦ Iff.rfl

/-- Characterization of nonempty open sets in `allBut N f hf`. -/
theorem mem_nonemptyOpens_allBut_iff {N f : ℕ} {hf : f ≤ N} {O : Set (Fin N)} :
    O ∈ @nonemptyOpens (Fin N) (allBut N f hf) ↔ O.Nonempty ∧ N - f ≤ O.ncard := by
  let _ := allBut N f hf
  rw [mem_nonemptyOpens_iff, isOpen_allBut_iff]
  constructor
  · rintro ⟨rfl | hcard, hne⟩
    · exact False.elim (Set.not_nonempty_empty hne)
    · exact ⟨hne, hcard⟩
  · rintro ⟨hne, hcard⟩
    exact ⟨Or.inr hcard, hne⟩

/-- When `f < N`, a subset is nonempty open in `allBut N f hf` iff it has cardinality at least
`N - f`. -/
theorem mem_nonemptyOpens_allBut_iff_of_lt {N f : ℕ} {hf : f ≤ N} (hlt : f < N)
    {O : Set (Fin N)} :
    O ∈ @nonemptyOpens (Fin N) (allBut N f hf) ↔ N - f ≤ O.ncard := by
  rw [mem_nonemptyOpens_allBut_iff]
  refine ⟨fun h ↦ h.2, fun hcard ↦ ⟨?_, hcard⟩⟩
  exact Set.nonempty_of_ncard_ne_zero (by have := Nat.sub_pos_of_lt hlt; omega)

/-- In `allBut N f hf`, a subset has nonempty open interior iff it is nonempty and has cardinality
at least `N - f`. -/
theorem hasNonemptyOpenInterior_allBut_iff {N f : ℕ} {hf : f ≤ N} {P : Set (Fin N)} :
    @HasNonemptyOpenInterior (Fin N) (allBut N f hf) P ↔ P.Nonempty ∧ N - f ≤ P.ncard := by
  let _ := allBut N f hf
  rw [hasNonemptyOpenInterior_iff]
  constructor
  · rintro ⟨O, hO, hOP⟩
    rw [mem_nonemptyOpens_allBut_iff] at hO
    exact ⟨hO.1.mono hOP, hO.2.trans (Set.ncard_le_ncard hOP)⟩
  · rintro ⟨hne, hcard⟩
    exact ⟨P, mem_nonemptyOpens_allBut_iff.mpr ⟨hne, hcard⟩, Set.Subset.rfl⟩

/-- When `f < N`, a subset has nonempty open interior in `allBut N f hf` iff it has cardinality at
least `N - f`. -/
theorem hasNonemptyOpenInterior_allBut_iff_of_lt {N f : ℕ} {hf : f ≤ N} (hlt : f < N)
    {P : Set (Fin N)} :
    @HasNonemptyOpenInterior (Fin N) (allBut N f hf) P ↔ N - f ≤ P.ncard := by
  rw [hasNonemptyOpenInterior_allBut_iff]
  refine ⟨fun h ↦ h.2, fun hcard ↦ ⟨?_, hcard⟩⟩
  exact Set.nonempty_of_ncard_ne_zero (by have := Nat.sub_pos_of_lt hlt; omega)

/-- When `f < N`, a subset `P` is dense in `allBut N f hf` iff `f + 1 ≤ P.ncard`. -/
theorem dense_allBut_iff {N f : ℕ} {hf : f ≤ N} (hlt : f < N) {P : Set (Fin N)} :
    @Dense (Fin N) (allBut N f hf) P ↔ f + 1 ≤ P.ncard := by
  let _ := allBut N f hf
  rw [dense_iff_not_hasNonemptyOpenInterior_compl, hasNonemptyOpenInterior_allBut_iff_of_lt hlt,
    Set.ncard_compl, Nat.card_fin]
  have hle : P.ncard ≤ N := by
    simpa [Set.ncard_univ, Nat.card_fin] using Set.ncard_le_ncard (Set.subset_univ P)
  omega

/-- When `f = N`, a subset `P` is dense in `allBut N f hf` iff `P = Set.univ`. -/
theorem dense_allBut_of_eq {N f : ℕ} {hf : f ≤ N} (heq : f = N) {P : Set (Fin N)} :
    @Dense (Fin N) (allBut N f hf) P ↔ P = Set.univ := by
  let _ := allBut N f hf
  rw [dense_iff_not_hasNonemptyOpenInterior_compl, hasNonemptyOpenInterior_allBut_iff, heq,
    Nat.sub_self, and_iff_left (Nat.zero_le _), Set.not_nonempty_iff_eq_empty,
    Set.compl_empty_iff]

/-- `allBut N f hf` equals the discrete semitopology on `Fin N` iff `N ≤ f + 1`. -/
theorem allBut_eq_discrete_iff {N f : ℕ} {hf : f ≤ N} :
    allBut N f hf = discrete (Fin N) ↔ N ≤ f + 1 := by
  constructor
  · intro heq
    by_cases hN : N = 0
    · omega
    · have h0 : @IsOpen (Fin N) (allBut N f hf) ({⟨0, Nat.pos_of_ne_zero hN⟩} : Set (Fin N)) := by
        rw [heq]; exact isOpen_discrete _
      rcases isOpen_allBut_iff.mp h0 with hbot | hcard
      · exact False.elim (Set.singleton_ne_empty _ hbot)
      · rw [Set.ncard_singleton] at hcard; omega
  · intro hle
    refine ext fun O ↦ ⟨fun _ ↦ isOpen_discrete O, fun _ ↦ ?_⟩
    rw [isOpen_allBut_iff]
    rcases O.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (le_trans (by omega) hne.ncard_pos)

/-- `allBut N f hf` equals the indiscrete semitopology on `Fin N` iff `f = 0` or `N ≤ 1`. -/
theorem allBut_eq_indiscrete_iff {N f : ℕ} {hf : f ≤ N} :
    allBut N f hf = indiscrete (Fin N) ↔ f = 0 ∨ N ≤ 1 := by
  constructor
  · intro heq
    by_contra h
    push Not at h
    obtain ⟨hfpos, hNgt⟩ := h
    let z : Fin N := ⟨0, by omega⟩
    let O : Set (Fin N) := ({z} : Set (Fin N))ᶜ
    have hOcard : O.ncard = N - 1 := by
      simp [O, Set.ncard_compl]
    have hOopen : @IsOpen (Fin N) (allBut N f hf) O :=
      isOpen_allBut_iff.mpr (Or.inr (by omega))
    rw [heq, isOpen_indiscrete_iff] at hOopen
    rcases hOopen with hbot | huniv
    · have : O.ncard = 0 := by rw [hbot, Set.ncard_empty]
      omega
    · have hz : z ∈ O := huniv ▸ Set.mem_univ z
      exact hz rfl
  · rintro (rfl | hN)
    · refine ext fun O ↦ ?_
      rw [isOpen_allBut_iff, isOpen_indiscrete_iff, Nat.sub_zero]
      refine or_congr_right ?_
      have hle : O.ncard ≤ N := by
        simpa [Set.ncard_univ, Nat.card_fin] using Set.ncard_le_ncard (Set.subset_univ O)
      rw [Set.eq_univ_iff_ncard, Nat.card_fin]
      exact ⟨fun h ↦ le_antisymm hle h, fun h ↦ h.ge⟩
    · have : Subsingleton (Fin N) := ⟨fun a b ↦ Fin.ext (by omega)⟩
      refine ext fun O ↦ ?_
      rw [isOpen_indiscrete_iff]
      constructor
      · intro _
        rcases O.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · exact Or.inl rfl
        · exact Or.inr (Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y x ▸ hx)
      · rintro (rfl | rfl)
        · exact @isOpen_empty (Fin N) (allBut N f hf)
        · exact @isOpen_univ (Fin N) (allBut N f hf)

/-- The open sets of `allBut N f hf` are closed under binary intersections iff `f = 0` or
`N ≤ f + 1`. -/
theorem forall_isOpen_inter_allBut_iff {N f : ℕ} {hf : f ≤ N} :
    (∀ O₁ O₂ : Set (Fin N), @IsOpen (Fin N) (allBut N f hf) O₁ →
      @IsOpen (Fin N) (allBut N f hf) O₂ → @IsOpen (Fin N) (allBut N f hf) (O₁ ∩ O₂)) ↔
      f = 0 ∨ N ≤ f + 1 := by
  constructor
  · intro hinter
    by_contra h
    push Not at h
    obtain ⟨hfpos, hNgt⟩ := h
    let O₁ : Set (Fin N) := {i | i.val ≠ 0}
    let O₂ : Set (Fin N) := {i | f < i.val ∨ i.val = 0}
    have hO₁c : O₁ᶜ = ({⟨0, by omega⟩} : Set (Fin N)) := by
      ext i; simp [O₁, Fin.ext_iff]
    have hO₁open : @IsOpen (Fin N) (allBut N f hf) O₁ := by
      refine isOpen_allBut_iff.mpr (Or.inr ?_)
      have hcard : O₁.ncard = N - 1 := by
        rw [← compl_compl O₁, Set.ncard_compl, Nat.card_fin, hO₁c, Set.ncard_singleton]
      omega
    have hO₂c : O₂ᶜ = Set.range (fun k : Fin f ↦ (⟨k.val + 1, by omega⟩ : Fin N)) := by
      ext i
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, O₂, not_or, not_lt, Set.mem_range]
      constructor
      · rintro ⟨hle, hne⟩
        exact ⟨⟨i.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨k, rfl⟩
        exact ⟨by dsimp; omega, by dsimp; omega⟩
    have hO₂open : @IsOpen (Fin N) (allBut N f hf) O₂ := by
      refine isOpen_allBut_iff.mpr (Or.inr ?_)
      have hinj : Function.Injective (fun k : Fin f ↦ (⟨k.val + 1, by omega⟩ : Fin N)) :=
        fun a b hab ↦ Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      have hcard : O₂.ncard = N - f := by
        rw [← compl_compl O₂, Set.ncard_compl, Nat.card_fin, hO₂c,
          Set.ncard_range_of_injective hinj, Nat.card_fin]
      exact hcard.ge
    have hI := isOpen_allBut_iff.mp (hinter O₁ O₂ hO₁open hO₂open)
    have hIc : (O₁ ∩ O₂)ᶜ =
        Set.range (fun k : Fin (f + 1) ↦ (⟨k.val, by omega⟩ : Fin N)) := by
      ext i
      simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, O₁, O₂, not_and,
        not_or, not_lt, Set.mem_range]
      constructor
      · intro hi
        have hle : i.val ≤ f := by by_cases h0 : i.val = 0 <;> [omega; exact (hi h0).1]
        exact ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨k, rfl⟩ hne
        exact ⟨by dsimp; omega, hne⟩
    rcases hI with hbot | hcard
    · have hmem : (⟨f + 1, hNgt⟩ : Fin N) ∈ O₁ ∩ O₂ :=
        ⟨by simp [O₁], Or.inl (by simp)⟩
      rw [hbot] at hmem
      exact hmem
    · have hinj : Function.Injective (fun k : Fin (f + 1) ↦ (⟨k.val, by omega⟩ : Fin N)) :=
        fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)
      have hIcard : (O₁ ∩ O₂).ncard = N - (f + 1) := by
        rw [← compl_compl (O₁ ∩ O₂), Set.ncard_compl, Nat.card_fin, hIc,
          Set.ncard_range_of_injective hinj, Nat.card_fin]
      omega
  · rintro (rfl | hle) O₁ O₂ hO₁ hO₂
    · have hind : allBut N 0 hf = indiscrete (Fin N) :=
        allBut_eq_indiscrete_iff.mpr (Or.inl rfl)
      rw [hind, isOpen_indiscrete_iff] at hO₁ hO₂ ⊢
      rcases hO₁ with rfl | rfl <;> rcases hO₂ with rfl | rfl <;> simp
    · have hdisc : allBut N f hf = discrete (Fin N) := allBut_eq_discrete_iff.mpr hle
      rw [hdisc]
      exact isOpen_discrete _

end AllBut

/-! ### `n`-Twined semitopologies and quorum intersections -/

section NTwined

/-- A semitopological space `α` is **`n`-twined** if every family of `n` nonempty open subsets
has a nonempty common intersection. -/
def IsNTwined (α : Type*) [Semitopology α] (n : ℕ) : Prop :=
  ∀ O : Fin n → Set α, (∀ i, O i ∈ nonemptyOpens α) → (⋂ i, O i).Nonempty

theorem isNTwined_def (α : Type*) [Semitopology α] (n : ℕ) :
    IsNTwined α n = ∀ O : Fin n → Set α, (∀ i, O i ∈ nonemptyOpens α) → (⋂ i, O i).Nonempty := by
  rw [IsNTwined]

theorem isNTwined_iff {α : Type*} [Semitopology α] {n : ℕ} :
    IsNTwined α n ↔ ∀ O : Fin n → Set α, (∀ i, O i ∈ nonemptyOpens α) → (⋂ i, O i).Nonempty :=
  Iff.rfl

section NTwinedProps

variable {α : Type*} [Semitopology α]

/-- A semitopological space is `0`-twined iff it is nonempty. -/
@[simp] theorem isNTwined_zero_iff : IsNTwined α 0 ↔ Nonempty α := by
  rw [isNTwined_iff]
  constructor
  · intro h
    obtain ⟨x, _⟩ := h Fin.elim0 fun i ↦ Fin.elim0 i
    exact ⟨x⟩
  · intro _ O _
    rw [Set.iInter_of_empty]
    exact Set.univ_nonempty

/-- Every semitopological space is `1`-twined. -/
@[simp] theorem isNTwined_one : IsNTwined α 1 := by
  rw [isNTwined_iff]
  intro O hO
  have heq : (⋂ i : Fin 1, O i) = O 0 := by
    ext x; simp [Fin.forall_fin_one]
  rw [heq]
  exact (mem_nonemptyOpens_iff.mp (hO 0)).2

/-- A semitopological space is `2`-twined iff every two nonempty open subsets intersect. -/
theorem isNTwined_two_iff :
    IsNTwined α 2 ↔ ∀ O₁ ∈ nonemptyOpens α, ∀ O₂ ∈ nonemptyOpens α, (O₁ ∩ O₂).Nonempty := by
  rw [isNTwined_iff]
  constructor
  · intro h O₁ hO₁ O₂ hO₂
    let O : Fin 2 → Set α := fun i ↦ match i with | 0 => O₁ | 1 => O₂
    have hO : ∀ i : Fin 2, O i ∈ nonemptyOpens α := fun i ↦ by
      match i with | 0 => exact hO₁ | 1 => exact hO₂
    have heq : (⋂ i : Fin 2, O i) = O₁ ∩ O₂ := by
      ext x; simp [O, Fin.forall_fin_two]
    exact heq ▸ h O hO
  · intro h O hO
    have heq : (⋂ i : Fin 2, O i) = O 0 ∩ O 1 := by
      ext x; simp [Fin.forall_fin_two]
    exact heq ▸ h (O 0) (hO 0) (O 1) (hO 1)

/-- A semitopological space is `3`-twined iff every three nonempty open subsets have a common
intersection. -/
theorem isNTwined_three_iff :
    IsNTwined α 3 ↔ ∀ O₁ ∈ nonemptyOpens α, ∀ O₂ ∈ nonemptyOpens α, ∀ O₃ ∈ nonemptyOpens α,
      (O₁ ∩ O₂ ∩ O₃).Nonempty := by
  rw [isNTwined_iff]
  constructor
  · intro h O₁ hO₁ O₂ hO₂ O₃ hO₃
    let O : Fin 3 → Set α := fun i ↦ match i with | 0 => O₁ | 1 => O₂ | 2 => O₃
    have hO : ∀ i : Fin 3, O i ∈ nonemptyOpens α := fun i ↦ by
      match i with | 0 => exact hO₁ | 1 => exact hO₂ | 2 => exact hO₃
    have heq : (⋂ i : Fin 3, O i) = O₁ ∩ O₂ ∩ O₃ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ, Fin.isValue]
      constructor
      · intro hx; exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2.1⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3, fun i ↦ Fin.elim0 i⟩
    exact heq ▸ h O hO
  · intro h O hO
    have heq : (⋂ i : Fin 3, O i) = O 0 ∩ O 1 ∩ O 2 := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, Fin.forall_fin_succ, Fin.isValue]
      constructor
      · intro hx; exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2.1⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3, fun i ↦ Fin.elim0 i⟩
    exact heq ▸ h (O 0) (hO 0) (O 1) (hO 1) (O 2) (hO 2)

/-- A semitopological space is `2`-twined iff every nonempty open subset is dense. -/
theorem isNTwined_two_iff_forall_nonemptyOpens_dense :
    IsNTwined α 2 ↔ ∀ O ∈ nonemptyOpens α, Dense O := by
  rw [isNTwined_two_iff]
  refine forall₂_congr fun O₁ _ ↦ ?_
  rw [dense_iff_forall_nonemptyOpens_inter]
  refine forall₂_congr fun O₂ _ ↦ ?_
  rw [Set.inter_comm]

/-- On a nonempty semitopological space, `2`-twinedness is equivalent to `Set.univ` being a
topen. -/
theorem isNTwined_two_iff_isTopen_univ [Nonempty α] :
    IsNTwined α 2 ↔ IsTopen (Set.univ : Set α) :=
  isNTwined_two_iff_forall_nonemptyOpens_dense.trans
    isTopen_univ_iff_forall_nonemptyOpens_dense.symm

/-- For positive `m ≤ n`, `n`-twinedness implies `m`-twinedness. -/
theorem IsNTwined.mono_of_pos {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hn : IsNTwined α n) :
    IsNTwined α m := by
  rw [isNTwined_iff] at hn ⊢
  intro O hO
  let O' : Fin n → Set α := fun j ↦ if hj : j.val < m then O ⟨j.val, hj⟩ else O ⟨0, hm⟩
  have hO' : ∀ j : Fin n, O' j ∈ nonemptyOpens α := fun j ↦ by
    dsimp only [O']
    split_ifs
    · exact hO _
    · exact hO _
  obtain ⟨x, hx⟩ := hn O' hO'
  refine ⟨x, Set.mem_iInter.mpr fun i ↦ ?_⟩
  have hj := Set.mem_iInter.mp hx ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
  simpa [O', i.isLt] using hj

/-- In a nonempty semitopological space, `n`-twinedness implies `m`-twinedness for all `m ≤ n`.
-/
theorem IsNTwined.mono [Nonempty α] {m n : ℕ} (hmn : m ≤ n) (hn : IsNTwined α n) :
    IsNTwined α m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact isNTwined_zero_iff.mpr inferInstance
  · exact hn.mono_of_pos hm hmn

/-- A semitopological space is `(n + 1)`-twined iff the intersection of any `n` nonempty open
subsets is dense. -/
theorem isNTwined_succ_iff_inter_dense (n : ℕ) :
    IsNTwined α (n + 1) ↔
      ∀ O : Fin n → Set α, (∀ i, O i ∈ nonemptyOpens α) → Dense (⋂ i, O i) := by
  rw [isNTwined_iff]
  constructor
  · intro h O hO
    rw [dense_iff_forall_nonemptyOpens_inter]
    intro U hU
    let O' : Fin (n + 1) → Set α := fun i ↦ if hi : i.val < n then O ⟨i.val, hi⟩ else U
    have hO' : ∀ i : Fin (n + 1), O' i ∈ nonemptyOpens α := fun i ↦ by
      dsimp only [O']
      split_ifs
      · exact hO _
      · exact hU
    obtain ⟨x, hx⟩ := h O' hO'
    refine ⟨x, ?_, Set.mem_iInter.mpr fun i ↦ ?_⟩
    · have hlast := Set.mem_iInter.mp hx ⟨n, Nat.lt_succ_self n⟩
      simpa [O'] using hlast
    · have hi := Set.mem_iInter.mp hx ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      simpa [O', i.isLt] using hi
  · intro h O' hO'
    let O : Fin n → Set α := fun i ↦ O' ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hd : Dense (⋂ i, O i) := h O fun i ↦ hO' _
    obtain ⟨x, hxU, hxI⟩ :=
      dense_iff_forall_nonemptyOpens_inter.mp hd (O' ⟨n, Nat.lt_succ_self n⟩) (hO' _)
    refine ⟨x, Set.mem_iInter.mpr fun j ↦ ?_⟩
    by_cases hj : j.val < n
    · have hij := Set.mem_iInter.mp hxI ⟨j.val, hj⟩
      simpa [O] using hij
    · have hj_eq : j = ⟨n, Nat.lt_succ_self n⟩ :=
        Fin.ext (by dsimp only; have := j.isLt; omega)
      exact hj_eq ▸ hxU

/-- A semitopological space is `(n + 1)`-twined iff the intersection of any `n` subsets with
nonempty open interior is dense. -/
theorem isNTwined_succ_iff_hasNonemptyOpenInterior_dense (n : ℕ) :
    IsNTwined α (n + 1) ↔
      ∀ P : Fin n → Set α, (∀ i, HasNonemptyOpenInterior (P i)) → Dense (⋂ i, P i) := by
  rw [isNTwined_succ_iff_inter_dense]
  constructor
  · intro h P hP
    choose O hO hOP using hP
    exact (h O hO).mono (Set.iInter_mono hOP)
  · intro h O hO
    exact h O fun i ↦ HasNonemptyOpenInterior.of_mem_nonemptyOpens (hO i)

end NTwinedProps

private lemma ncard_iUnion_le_mul {α : Type*} [Finite α] (f : ℕ) :
    ∀ {m : ℕ} (A : Fin m → Set α), (∀ i, (A i).ncard ≤ f) → (⋃ i, A i).ncard ≤ m * f
  | 0, _, _ => by simp [Set.iUnion_of_empty]
  | m + 1, A, hA => by
    have heq : (⋃ i : Fin (m + 1), A i) =
        (⋃ i : Fin m, A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ∪ A ⟨m, Nat.lt_succ_self m⟩ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        by_cases h : i.val < m
        · exact Or.inl ⟨⟨i.val, h⟩, hi⟩
        · have heq' : i = ⟨m, Nat.lt_succ_self m⟩ :=
            Fin.ext (by dsimp only; have := i.isLt; omega)
          exact Or.inr (heq' ▸ hi)
      · rintro (⟨i, hi⟩ | hm)
        · exact ⟨_, hi⟩
        · exact ⟨_, hm⟩
    rw [heq]
    have hrec := ncard_iUnion_le_mul f (fun i : Fin m ↦ A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      fun i ↦ hA _
    have hle := Set.ncard_union_le (⋃ i : Fin m, A ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (A ⟨m, Nat.lt_succ_self m⟩)
    have hlast := hA ⟨m, Nat.lt_succ_self m⟩
    rw [Nat.succ_mul]
    omega

/-- If `0 < n` and `n * f < N`, then `allBut N f hf` is `n`-twined. -/
theorem isNTwined_allBut_of_mul_lt {N f : ℕ} {hf : f ≤ N} {n : ℕ}
    (hn : 0 < n) (hlt : n * f < N) : @IsNTwined (Fin N) (allBut N f hf) n := by
  let _ := allBut N f hf
  rw [isNTwined_iff]
  intro O hO
  have hfN : f < N := lt_of_le_of_lt (Nat.le_mul_of_pos_left f hn) hlt
  have hcompl : ∀ i : Fin n, (O i)ᶜ.ncard ≤ f := fun i ↦ by
    have hcard := (mem_nonemptyOpens_allBut_iff_of_lt hfN).mp (hO i)
    rw [Set.ncard_compl, Nat.card_fin]
    omega
  have hunion : (⋃ i : Fin n, (O i)ᶜ).ncard ≤ n * f :=
    ncard_iUnion_le_mul f (fun i ↦ (O i)ᶜ) hcompl
  have hicard : (⋂ i : Fin n, O i)ᶜ.ncard < N := by
    rw [Set.compl_iInter]
    exact lt_of_le_of_lt hunion hlt
  refine Set.nonempty_of_ncard_ne_zero ?_
  have hcompl_eq := Set.ncard_compl (⋂ i : Fin n, O i)
  have hle : (⋂ i : Fin n, O i).ncard ≤ N := by
    simpa [Set.ncard_univ, Nat.card_fin] using
      Set.ncard_le_ncard (Set.subset_univ (⋂ i : Fin n, O i))
  rw [Nat.card_fin] at hcompl_eq
  omega

/-- For `2 ≤ n` and `1 < N ∨ f < N`, `allBut N f hf` is `n`-twined iff `n * f < N`. -/
theorem isNTwined_allBut_iff {N f : ℕ} {hf : f ≤ N} {n : ℕ}
    (hn : 2 ≤ n) (hNf : 1 < N ∨ f < N) :
    @IsNTwined (Fin N) (allBut N f hf) n ↔ n * f < N := by
  refine ⟨fun htw ↦ ?_,
    fun hlt ↦ isNTwined_allBut_of_mul_lt (lt_of_lt_of_le (by decide) hn) hlt⟩
  let _ := allBut N f hf
  by_contra hle
  rw [not_lt] at hle
  rcases eq_or_lt_of_le hf with heq | hfN
  · have h1N : 1 < N := hNf.elim id fun hlt ↦ False.elim (lt_irrefl N (heq ▸ hlt))
    let O : Fin n → Set (Fin N) := fun i ↦
      if i.val = 0 then {⟨0, by omega⟩} else {⟨1, h1N⟩}
    have hO : ∀ i : Fin n, O i ∈ nonemptyOpens (Fin N) := fun i ↦ by
      rw [mem_nonemptyOpens_allBut_iff, heq, Nat.sub_self]
      dsimp only [O]
      split_ifs <;> simp
    obtain ⟨x, hx⟩ := isNTwined_iff.mp htw O hO
    have hx0 := Set.mem_iInter.mp hx ⟨0, by omega⟩
    have hx1 := Set.mem_iInter.mp hx ⟨1, hn⟩
    simp only [O, ↓reduceIte, Set.mem_singleton_iff] at hx0 hx1
    have h01 : (⟨0, by omega⟩ : Fin N) = ⟨1, h1N⟩ := hx0.symm.trans hx1
    have hval := congrArg Fin.val h01
    dsimp only at hval
    exact absurd hval Nat.zero_ne_one
  · have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le f) hfN
    have hfpos : 0 < f := by
      rcases Nat.eq_zero_or_pos f with rfl | hf0
      · simp at hle; omega
      · exact hf0
    let B : Fin n → Set (Fin N) := fun i ↦
      {x : Fin N | i.val * f ≤ x.val ∧ x.val < (i.val + 1) * f}
    let O : Fin n → Set (Fin N) := fun i ↦ (B i)ᶜ
    have hBcard : ∀ i : Fin n, (B i).ncard ≤ f := fun i ↦ by
      let g : Fin N → Fin f := fun x ↦
        if hx : x ∈ B i then
          ⟨x.val - i.val * f, by
            have hx2 := hx.2
            rw [Nat.add_mul, Nat.one_mul] at hx2
            have hx1 := hx.1
            omega⟩
        else ⟨0, hfpos⟩
      have hinj : Set.InjOn g (B i) := fun x hx y hy hxy ↦ by
        have hval := congrArg Fin.val hxy
        simp only [g, hx, hy, ↓reduceDIte] at hval
        dsimp [B] at hx hy
        exact Fin.ext (by omega)
      have hle_univ := Set.ncard_le_ncard_of_injOn g (fun _ _ ↦ Set.mem_univ _) hinj
      simpa [Set.ncard_univ, Nat.card_fin] using hle_univ
    have hO : ∀ i : Fin n, O i ∈ nonemptyOpens (Fin N) := fun i ↦ by
      rw [mem_nonemptyOpens_allBut_iff_of_lt hfN]
      have hOc : (O i).ncard = N - (B i).ncard := by
        dsimp only [O]
        rw [Set.ncard_compl, Nat.card_fin]
      have := hBcard i
      omega
    obtain ⟨x, hx⟩ := isNTwined_iff.mp htw O hO
    have hxlt : x.val < n * f := lt_of_lt_of_le x.isLt hle
    have hqlt : x.val / f < n := by
      by_contra hqn
      rw [not_lt] at hqn
      have : n * f ≤ (x.val / f) * f := Nat.mul_le_mul_right f hqn
      have := Nat.div_mul_le_self x.val f
      omega
    have hmem : x ∈ B ⟨x.val / f, hqlt⟩ := by
      have hdm := Nat.div_add_mod x.val f
      rw [Nat.mul_comm f (x.val / f)] at hdm
      have hmlt := Nat.mod_lt x.val hfpos
      have hle1 : (x.val / f) * f ≤ x.val := Nat.div_mul_le_self x.val f
      refine ⟨hle1, ?_⟩
      dsimp only
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hxO := Set.mem_iInter.mp hx ⟨x.val / f, hqlt⟩
    exact hxO hmem

/-- When `2 ≤ n` and `f < N`, `allBut N f hf` is `n`-twined iff `n * f < N`. -/
theorem isNTwined_allBut_iff_of_lt {N f : ℕ} {hf : f ≤ N} {n : ℕ}
    (hn : 2 ≤ n) (hlt : f < N) :
    @IsNTwined (Fin N) (allBut N f hf) n ↔ n * f < N :=
  isNTwined_allBut_iff hn (Or.inr hlt)

section Witnesses

/-- On the empty space `Fin 0`, `allBut 0 0 le_rfl` is `n`-twined for every `n > 0`, showing
that the side condition `1 < N ∨ f < N` in `isNTwined_allBut_iff` is necessary. -/
theorem allBut_zero_zero_isNTwined {n : ℕ} (hn : 0 < n) :
    @IsNTwined (Fin 0) (allBut 0 0 le_rfl) n := by
  let _ := allBut 0 0 le_rfl
  rw [isNTwined_iff]
  intro O hO
  obtain ⟨x, _⟩ := (mem_nonemptyOpens_allBut_iff.mp (hO ⟨0, hn⟩)).1
  exact Fin.elim0 x

/-- On the singleton space `Fin 1`, `allBut 1 1 le_rfl` is `n`-twined for all `n : ℕ`, showing
that `1 < N ∨ f < N` is sharp even on nonempty spaces. -/
theorem allBut_one_one_isNTwined (n : ℕ) :
    @IsNTwined (Fin 1) (allBut 1 1 le_rfl) n := by
  let _ := allBut 1 1 le_rfl
  rw [isNTwined_iff]
  intro O hO
  refine ⟨0, Set.mem_iInter.mpr fun i ↦ ?_⟩
  obtain ⟨x, hx⟩ := (mem_nonemptyOpens_allBut_iff.mp (hO i)).1
  exact Subsingleton.elim (0 : Fin 1) x ▸ hx

/-- The `4`-element quorum space `allBut 4 1 (by decide)` is `3`-twined. -/
theorem allBut_four_one_isNTwined_three :
    @IsNTwined (Fin 4) (allBut 4 1 (by decide)) 3 :=
  isNTwined_allBut_of_mul_lt (by decide) (by decide)

/-- The `4`-element quorum space `allBut 4 1 (by decide)` is not `4`-twined. -/
theorem not_isNTwined_four_allBut_four_one :
    ¬ @IsNTwined (Fin 4) (allBut 4 1 (by decide)) 4 := by
  rw [isNTwined_allBut_iff (by decide) (Or.inl (by decide))]
  decide

/-- The `4`-element quorum space `allBut 4 1 (by decide)` is not closed under binary
intersections of open sets, hence is a genuinely non-topological `3`-twined semitopology. -/
theorem not_forall_isOpen_inter_allBut_four_one :
    ¬ ∀ O₁ O₂ : Set (Fin 4),
      @IsOpen (Fin 4) (allBut 4 1 (by decide)) O₁ →
        @IsOpen (Fin 4) (allBut 4 1 (by decide)) O₂ →
          @IsOpen (Fin 4) (allBut 4 1 (by decide)) (O₁ ∩ O₂) := by
  rw [forall_isOpen_inter_allBut_iff]
  decide

end Witnesses

end NTwined

end Semitopology

end PaperLib
