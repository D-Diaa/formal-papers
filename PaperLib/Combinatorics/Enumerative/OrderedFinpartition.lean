module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Partition.Finpartition

/-!
# Maximum-Ordered Finite Set Partitions, Block-Interleaving Permutations, and Extension Bijections

This module develops canonical block ordering and inductive extension combinatorics for finite set
partitions `Finpartition (Finset.univ : Finset (Fin n))` underlying Faà di Bruno higher chain rules:

1. **Maximum-ordered block lists** (`Finpartition.maxOrderedBlocks`):
   canonical duplicate-free enumeration `[s_0, …, s_{|π| - 1}]` of the nonempty blocks of `π`
   sorted strictly increasingly by their maximum element (`s_0.max < ⋯ < s_{|π| - 1}.max`),
   together with uniqueness under `List.Pairwise`.
2. **Block-interleaving permutations** (`Finpartition.tauPerm`):
   prefix block-offsets `Finpartition.tauBlockOffset` and the permutation
   `Finpartition.tauPerm : Equiv.Perm (Fin (#π.parts + n))` interleaving each block header with
   the elements of that block in increasing order.
3. **Inductive pointed-partition extension equivalence** (`Finpartition.extendZeroEquiv`):
   canonical equivalence between `(Σ π : Finpartition univ, Fin (#π.parts + 1))` and
   `Finpartition (Finset.univ : Finset (Fin (n + 1)))` obtained by shifting `Fin n` along
   `Fin.succ` and either adjoining `{0}` as a new singleton block or inserting `0` into the `k`-th
   maximum-ordered block, together with exact block-list and block-cardinality formulas.

## Main declarations

- `Finpartition.maxOrderedBlocks`, `Finpartition.length_maxOrderedBlocks`,
  `Finpartition.nodup_maxOrderedBlocks`, `Finpartition.mem_maxOrderedBlocks_iff`,
  `Finpartition.pairwise_max_lt_maxOrderedBlocks`,
  `Finpartition.eq_maxOrderedBlocks_of_pairwise`.
- `Finpartition.tauBlockOffset`, `Finpartition.tauPerm`, `Finpartition.tauPerm_header`,
  `Finpartition.tauPerm_elem`, `Finpartition.tauPerm_zero`.
- `Finpartition.extendZeroEquiv`, `Finpartition.maxOrderedBlocks_extendZeroEquiv_zero`,
  `Finpartition.card_parts_extendZeroEquiv_zero`,
  `Finpartition.card_head_maxOrderedBlocks_extendZeroEquiv_zero`,
  `Finpartition.card_tail_maxOrderedBlocks_extendZeroEquiv_zero`,
  `Finpartition.maxOrderedBlocks_extendZeroEquiv_succ`,
  `Finpartition.card_parts_extendZeroEquiv_succ`,
  `Finpartition.card_maxOrderedBlocks_extendZeroEquiv_succ_ne`,
  `Finpartition.card_maxOrderedBlocks_extendZeroEquiv_succ_self`.
-/

public section

open Finset

namespace Finpartition

section OrderedPartitions

private def maximaFinset {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ ∀ y ∈ π.part x, y ≤ x

private lemma mem_maximaFinset_iff {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) :
    x ∈ maximaFinset π ↔ ∀ y ∈ π.part x, y ≤ x := by
  simp [maximaFinset]

private lemma max_part_of_mem_maximaFinset {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) {x : Fin n} (hx : x ∈ maximaFinset π) :
    (π.part x).max = ↑x := by
  refine le_antisymm ?_ (Finset.le_max (π.mem_part (Finset.mem_univ x)))
  rw [Finset.max_le_iff]
  intro y hy
  exact WithBot.coe_le_coe.mpr ((mem_maximaFinset_iff π x).mp hx y hy)

private lemma max'_mem_maximaFinset {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    {s : Finset (Fin n)} (hs : s ∈ π.parts) :
    s.max' (π.nonempty_of_mem_parts hs) ∈ maximaFinset π := by
  rw [mem_maximaFinset_iff]
  have hm := Finset.max'_mem s (π.nonempty_of_mem_parts hs)
  rw [π.part_eq_of_mem hs hm]
  intro y hy
  exact Finset.le_max' s y hy

private lemma injOn_part_maximaFinset {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Set.InjOn π.part (maximaFinset π) := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hm := congrArg Finset.max heq
  rw [max_part_of_mem_maximaFinset π hx₁, max_part_of_mem_maximaFinset π hx₂] at hm
  exact WithBot.coe_inj.mp hm

private lemma image_part_maximaFinset {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (maximaFinset π).image π.part = π.parts := by
  ext s
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, _, rfl⟩
    exact π.part_mem.mpr (Finset.mem_univ x)
  · intro hs
    refine ⟨s.max' (π.nonempty_of_mem_parts hs), max'_mem_maximaFinset π hs, ?_⟩
    exact π.part_eq_of_mem hs (Finset.max'_mem s (π.nonempty_of_mem_parts hs))

/-- Canonical list `[s_0, …, s_{|π| - 1}]` of blocks of `π : Finpartition (univ : Finset (Fin n))`
ordered strictly increasingly by their maximum element (`s_0.max < ⋯ < s_{|π| - 1}.max`). -/
@[expose] def maxOrderedBlocks {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    List (Finset (Fin n)) :=
  ((Finset.univ.filter fun x : Fin n ↦ ∀ y ∈ π.part x, y ≤ x).sort (· ≤ ·)).map π.part

private lemma maxOrderedBlocks_eq_map_maximaFinset {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    maxOrderedBlocks π = ((maximaFinset π).sort (· ≤ ·)).map π.part :=
  rfl

/-- `(maxOrderedBlocks π).length = #π.parts`. -/
@[simp]
theorem length_maxOrderedBlocks {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (maxOrderedBlocks π).length = #π.parts := by
  rw [maxOrderedBlocks_eq_map_maximaFinset, List.length_map, Finset.length_sort,
    ← image_part_maximaFinset π, Finset.card_image_of_injOn (injOn_part_maximaFinset π)]

/-- `maxOrderedBlocks π` has no duplicate blocks. -/
theorem nodup_maxOrderedBlocks {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (maxOrderedBlocks π).Nodup := by
  rw [maxOrderedBlocks_eq_map_maximaFinset]
  refine List.Nodup.map_on ?_ ((maximaFinset π).sort_nodup (· ≤ ·))
  intro x₁ hx₁ x₂ hx₂ heq
  exact injOn_part_maximaFinset π ((Finset.mem_sort (· ≤ ·)).mp hx₁)
    ((Finset.mem_sort (· ≤ ·)).mp hx₂) heq

/-- Membership in `maxOrderedBlocks π` coincides with membership in `π.parts`. -/
@[simp]
theorem mem_maxOrderedBlocks_iff {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (s : Finset (Fin n)) :
    s ∈ maxOrderedBlocks π ↔ s ∈ π.parts := by
  rw [maxOrderedBlocks_eq_map_maximaFinset, List.mem_map]
  simp_rw [Finset.mem_sort (· ≤ ·)]
  rw [← Finset.mem_image, image_part_maximaFinset π]

/-- At `n = 0`, `maxOrderedBlocks π = []`. -/
@[simp]
theorem maxOrderedBlocks_zero (π : Finpartition (Finset.univ : Finset (Fin 0))) :
    maxOrderedBlocks π = [] := by
  rw [← List.length_eq_zero_iff, length_maxOrderedBlocks]
  have hempty : (Finset.univ : Finset (Fin 0)) = ⊥ := rfl
  rw [π.parts_eq_empty_iff.mpr hempty]
  rfl

/-- `maxOrderedBlocks π` is strictly sorted by `Finset.max`. -/
theorem pairwise_max_lt_maxOrderedBlocks {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (maxOrderedBlocks π).Pairwise (fun s t ↦ s.max < t.max) := by
  rw [maxOrderedBlocks_eq_map_maximaFinset, List.pairwise_map]
  have hle := (maximaFinset π).pairwise_sort (· ≤ ·)
  have hne : ((maximaFinset π).sort (· ≤ ·)).Pairwise (· ≠ ·) :=
    (maximaFinset π).sort_nodup (· ≤ ·)
  have hlt : ((maximaFinset π).sort (· ≤ ·)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle hne ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hle i j hi hj hij) (hne i j hi hj hij)
  refine List.Pairwise.imp_of_mem ?_ hlt
  intro x y hx hy hxy
  rw [max_part_of_mem_maximaFinset π ((Finset.mem_sort (· ≤ ·)).mp hx),
    max_part_of_mem_maximaFinset π ((Finset.mem_sort (· ≤ ·)).mp hy)]
  exact WithBot.coe_lt_coe.mpr hxy

/-- Uniqueness characterization of `maxOrderedBlocks π`: any list of subsets strictly sorted by
`Finset.max` whose members are precisely `π.parts` equals `maxOrderedBlocks π`. -/
theorem eq_maxOrderedBlocks_of_pairwise {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    {L : List (Finset (Fin n))} (hpair : L.Pairwise (fun s t ↦ s.max < t.max))
    (hmem : ∀ s, s ∈ L ↔ s ∈ π.parts) :
    L = maxOrderedBlocks π := by
  have hnodup : L.Nodup :=
    List.Pairwise.imp
      (fun {s t} (hst : s.max < t.max) ↦
        show s ≠ t from fun h ↦ lt_irrefl s.max (by rw [← h] at hst; exact hst))
      hpair
  have hperm : L.Perm (maxOrderedBlocks π) :=
    (List.perm_ext_iff_of_nodup hnodup (nodup_maxOrderedBlocks π)).mpr fun s ↦
      (hmem s).trans (mem_maxOrderedBlocks_iff π s).symm
  have hrel_le : ∀ a b : Finset (Fin n), a ∈ L → b ∈ maxOrderedBlocks π →
      a.max ≤ b.max → b.max ≤ a.max → a = b := by
    intro a b ha hb hab hba
    have hmax : a.max = b.max := le_antisymm hab hba
    have ha_p : a ∈ π.parts := (hmem a).mp ha
    have hb_p : b ∈ π.parts := (mem_maxOrderedBlocks_iff π b).mp hb
    let ma := a.max' (π.nonempty_of_mem_parts ha_p)
    let mb := b.max' (π.nonempty_of_mem_parts hb_p)
    have hma : a.max = ↑ma := (Finset.coe_max' (π.nonempty_of_mem_parts ha_p)).symm
    have hmb : b.max = ↑mb := (Finset.coe_max' (π.nonempty_of_mem_parts hb_p)).symm
    have heq_m : ma = mb := WithBot.coe_inj.mp (hma.symm.trans (hmax.trans hmb))
    have hmb_mem : mb ∈ b := Finset.max'_mem b (π.nonempty_of_mem_parts hb_p)
    exact π.eq_of_mem_parts ha_p hb_p (Finset.max'_mem a _) (heq_m ▸ hmb_mem)
  have hp1 : L.Pairwise (fun s t ↦ s.max ≤ t.max) := hpair.imp fun h ↦ le_of_lt h
  have hp2 : (maxOrderedBlocks π).Pairwise (fun s t ↦ s.max ≤ t.max) :=
    (pairwise_max_lt_maxOrderedBlocks π).imp fun h ↦ le_of_lt h
  exact List.Perm.eq_of_pairwise hrel_le hp1 hp2 hperm

/-- Prefix block-offset `∑_{r < i} (1 + |s_r|)` for the `i`-th max-ordered block of `π`. -/
@[expose] def tauBlockOffset {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin #π.parts) : ℕ :=
  ∑ r : Fin #π.parts with r < i,
    (1 + #((maxOrderedBlocks π)[r.1]'(by rw [length_maxOrderedBlocks]; exact r.isLt)))

private lemma sum_one_add_card_maxOrderedBlocks {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (∑ r : Fin #π.parts,
      (1 + #((maxOrderedBlocks π)[r.1]'(by rw [length_maxOrderedBlocks]; exact r.isLt)))) =
    #π.parts + n := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsmul : #π.parts • (1 : ℕ) = #π.parts := Nat.mul_one #π.parts
  rw [hsmul]
  congr 1
  let g : Fin #π.parts → Finset (Fin n) :=
    fun r ↦ (maxOrderedBlocks π)[r.1]'(by rw [length_maxOrderedBlocks]; exact r.isLt)
  have hg_inj : Function.Injective g := by
    intro r₁ r₂ h
    exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_maxOrderedBlocks π)).mp h)
  have hg_img : Finset.univ.image g = π.parts := by
    ext s
    rw [Finset.mem_image, ← mem_maxOrderedBlocks_iff π s, List.mem_iff_getElem]
    constructor
    · rintro ⟨r, _, rfl⟩
      exact ⟨r.1, by rw [length_maxOrderedBlocks]; exact r.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by rw [← length_maxOrderedBlocks]; exact hi⟩, Finset.mem_univ _, rfl⟩
  have hsum_eq : (∑ r : Fin #π.parts, #(g r)) = ∑ s ∈ π.parts, #s := by
    conv_rhs => rw [← hg_img]
    exact (Finset.sum_image (fun _ _ _ _ h ↦ hg_inj h)).symm
  exact hsum_eq.trans (π.sum_card_parts.trans (by simp))

private lemma sum_nat_le_of_subset {α : Type*} {s₁ s₂ : Finset α}
    (hsub : s₁ ⊆ s₂) (f : α → ℕ) :
    (∑ x ∈ s₁, f x) ≤ ∑ x ∈ s₂, f x := by
  classical
  have h := Finset.sum_sdiff hsub (f := f)
  omega

private lemma tauBlockOffset_add_le {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    {i j : Fin #π.parts} (hij : i < j) :
    tauBlockOffset π i +
        (1 + #((maxOrderedBlocks π)[i.1]'(by rw [length_maxOrderedBlocks]; exact i.isLt))) ≤
      tauBlockOffset π j := by
  let f : Fin #π.parts → ℕ :=
    fun r ↦ 1 + #((maxOrderedBlocks π)[r.1]'(by rw [length_maxOrderedBlocks]; exact r.isLt))
  change (∑ r ∈ Finset.univ.filter (· < i), f r) + f i ≤ ∑ r ∈ Finset.univ.filter (· < j), f r
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  rw [add_comm, ← Finset.sum_insert hnot]
  refine sum_nat_le_of_subset (fun r hr ↦ ?_) f
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  rcases hr with rfl | hri
  · exact hij
  · exact lt_trans hri hij

private lemma tauBlockOffset_lt_total {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin #π.parts) :
    tauBlockOffset π i +
        (1 + #((maxOrderedBlocks π)[i.1]'(by rw [length_maxOrderedBlocks]; exact i.isLt))) ≤
      #π.parts + n := by
  let f : Fin #π.parts → ℕ :=
    fun r ↦ 1 + #((maxOrderedBlocks π)[r.1]'(by rw [length_maxOrderedBlocks]; exact r.isLt))
  rw [← sum_one_add_card_maxOrderedBlocks π]
  change (∑ r ∈ Finset.univ.filter (· < i), f r) + f i ≤ ∑ r ∈ Finset.univ, f r
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  rw [add_comm, ← Finset.sum_insert hnot]
  exact sum_nat_le_of_subset (Finset.subset_univ _) f

private def blockIndexOfElem {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) : Fin #π.parts :=
  ⟨(maxOrderedBlocks π).idxOf (π.part x), by
    rw [← length_maxOrderedBlocks]
    exact List.idxOf_lt_length_of_mem ((mem_maxOrderedBlocks_iff π _).mpr
      (π.part_mem.mpr (Finset.mem_univ x)))⟩

private lemma getElem_blockIndexOfElem {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) :
    (maxOrderedBlocks π)[(blockIndexOfElem π x).1]'(by
      rw [length_maxOrderedBlocks]; exact (blockIndexOfElem π x).isLt) = π.part x :=
  List.getElem_idxOf _

private lemma card_lt_in_part_lt {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) :
    #((π.part x).filter (· < x)) < #(π.part x) :=
  Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ by
    have hx := hsub (π.mem_part (Finset.mem_univ x))
    simp at hx⟩

private def tauPermFun {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (p : Fin (#π.parts + n)) : Fin (#π.parts + n) :=
  if hp : p.1 < #π.parts then
    ⟨tauBlockOffset π ⟨p.1, hp⟩, by
      have h := tauBlockOffset_lt_total π ⟨p.1, hp⟩
      omega⟩
  else
    let x : Fin n := ⟨p.1 - #π.parts, by omega⟩
    let i : Fin #π.parts := blockIndexOfElem π x
    ⟨tauBlockOffset π i + 1 + #((π.part x).filter (· < x)), by
      have htot := tauBlockOffset_lt_total π i
      have heq := getElem_blockIndexOfElem π x
      have hcard : #((maxOrderedBlocks π)[i.1]'(by rw [length_maxOrderedBlocks]; exact i.isLt)) =
          #(π.part x) := congrArg Finset.card heq
      have hlt := card_lt_in_part_lt π x
      omega⟩

private lemma tauPermFun_injective {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Function.Injective (tauPermFun π) := by
  have hinterval : ∀ (i₁ i₂ : Fin #π.parts) (r₁ r₂ : ℕ),
      r₁ < 1 + #((maxOrderedBlocks π)[i₁.1]'(by
        rw [length_maxOrderedBlocks]; exact i₁.isLt)) →
      r₂ < 1 + #((maxOrderedBlocks π)[i₂.1]'(by
        rw [length_maxOrderedBlocks]; exact i₂.isLt)) →
      tauBlockOffset π i₁ + r₁ = tauBlockOffset π i₂ + r₂ → i₁ = i₂ ∧ r₁ = r₂ := by
    intro i₁ i₂ r₁ r₂ hr₁ hr₂ heq
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have hle := tauBlockOffset_add_le π hlt
      omega
    · exact ⟨rfl, by omega⟩
    · have hle := tauBlockOffset_add_le π hgt
      omega
  intro p₁ p₂ h
  have hval := congrArg Fin.val h
  dsimp only [tauPermFun] at hval
  split_ifs at hval with hp₁ hp₂ hp₂
  · dsimp only at hval
    have ⟨hi, _⟩ := hinterval ⟨p₁.1, hp₁⟩ ⟨p₂.1, hp₂⟩ 0 0 (by omega) (by omega)
      (by simpa using hval)
    exact Fin.ext (Fin.mk.inj_iff.mp hi)
  · dsimp only at hval
    let x₂ : Fin n := ⟨p₂.1 - #π.parts, by omega⟩
    let i₂ := blockIndexOfElem π x₂
    have hcard₂ :
        #((maxOrderedBlocks π)[i₂.1]'(by rw [length_maxOrderedBlocks]; exact i₂.isLt)) =
          #(π.part x₂) := congrArg Finset.card (getElem_blockIndexOfElem π x₂)
    have hlt₂ := card_lt_in_part_lt π x₂
    have heq_val : tauBlockOffset π ⟨p₁.1, hp₁⟩ + 0 =
        tauBlockOffset π i₂ + (1 + #((π.part x₂).filter (· < x₂))) := by
      change tauBlockOffset π ⟨p₁.1, hp₁⟩ =
        tauBlockOffset π i₂ + 1 + #((π.part x₂).filter (· < x₂)) at hval
      omega
    have ⟨_, hr⟩ := hinterval ⟨p₁.1, hp₁⟩ i₂ 0 (1 + #((π.part x₂).filter (· < x₂)))
      (by omega) (by omega) heq_val
    omega
  · dsimp only at hval
    let x₁ : Fin n := ⟨p₁.1 - #π.parts, by omega⟩
    let i₁ := blockIndexOfElem π x₁
    have hcard₁ :
        #((maxOrderedBlocks π)[i₁.1]'(by rw [length_maxOrderedBlocks]; exact i₁.isLt)) =
          #(π.part x₁) := congrArg Finset.card (getElem_blockIndexOfElem π x₁)
    have hlt₁ := card_lt_in_part_lt π x₁
    have heq_val : tauBlockOffset π i₁ + (1 + #((π.part x₁).filter (· < x₁))) =
        tauBlockOffset π ⟨p₂.1, hp₂⟩ + 0 := by
      change tauBlockOffset π i₁ + 1 + #((π.part x₁).filter (· < x₁)) =
        tauBlockOffset π ⟨p₂.1, hp₂⟩ at hval
      omega
    have ⟨_, hr⟩ := hinterval i₁ ⟨p₂.1, hp₂⟩ (1 + #((π.part x₁).filter (· < x₁))) 0
      (by omega) (by omega) heq_val
    omega
  · dsimp only at hval
    let x₁ : Fin n := ⟨p₁.1 - #π.parts, by omega⟩
    let x₂ : Fin n := ⟨p₂.1 - #π.parts, by omega⟩
    let i₁ := blockIndexOfElem π x₁
    let i₂ := blockIndexOfElem π x₂
    have hcard₁ :
        #((maxOrderedBlocks π)[i₁.1]'(by rw [length_maxOrderedBlocks]; exact i₁.isLt)) =
          #(π.part x₁) := congrArg Finset.card (getElem_blockIndexOfElem π x₁)
    have hcard₂ :
        #((maxOrderedBlocks π)[i₂.1]'(by rw [length_maxOrderedBlocks]; exact i₂.isLt)) =
          #(π.part x₂) := congrArg Finset.card (getElem_blockIndexOfElem π x₂)
    have hlt₁ := card_lt_in_part_lt π x₁
    have hlt₂ := card_lt_in_part_lt π x₂
    have heq_val : tauBlockOffset π i₁ + (1 + #((π.part x₁).filter (· < x₁))) =
        tauBlockOffset π i₂ + (1 + #((π.part x₂).filter (· < x₂))) := by
      change tauBlockOffset π i₁ + 1 + #((π.part x₁).filter (· < x₁)) =
        tauBlockOffset π i₂ + 1 + #((π.part x₂).filter (· < x₂)) at hval
      omega
    have ⟨hi, hr⟩ := hinterval i₁ i₂
      (1 + #((π.part x₁).filter (· < x₁))) (1 + #((π.part x₂).filter (· < x₂)))
      (by omega) (by omega) heq_val
    have hpart : π.part x₁ = π.part x₂ := by
      rw [← getElem_blockIndexOfElem π x₁, ← getElem_blockIndexOfElem π x₂]
      exact congrArg (fun r : Fin #π.parts ↦
        (maxOrderedBlocks π)[r.1]'(by rw [length_maxOrderedBlocks]; exact r.isLt)) hi
    have hrank : #((π.part x₁).filter (· < x₁)) = #((π.part x₁).filter (· < x₂)) := by
      rw [hpart] at hr ⊢
      omega
    have hx_eq : x₁ = x₂ := by
      rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
      · exfalso
        have hstrict : (π.part x₁).filter (· < x₁) ⊂ (π.part x₁).filter (· < x₂) := by
          refine ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
          · simp only [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, lt_trans hy.2 hlt⟩
          · have hx₁_in : x₁ ∈ (π.part x₁).filter (· < x₂) :=
              Finset.mem_filter.mpr ⟨π.mem_part (Finset.mem_univ x₁), hlt⟩
            have hx₁_bad := hsub hx₁_in
            simp at hx₁_bad
        exact absurd hrank (ne_of_lt (Finset.card_lt_card hstrict))
      · exact heq
      · exfalso
        have hstrict : (π.part x₁).filter (· < x₂) ⊂ (π.part x₁).filter (· < x₁) := by
          refine ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
          · simp only [Finset.mem_filter] at hy ⊢
            exact ⟨hy.1, lt_trans hy.2 hgt⟩
          · have hx₂_mem : x₂ ∈ π.part x₁ := hpart ▸ π.mem_part (Finset.mem_univ x₂)
            have hx₂_in : x₂ ∈ (π.part x₁).filter (· < x₁) :=
              Finset.mem_filter.mpr ⟨hx₂_mem, hgt⟩
            have hx₂_bad := hsub hx₂_in
            simp at hx₂_bad
        exact absurd hrank.symm (ne_of_lt (Finset.card_lt_card hstrict))
    have hx_val : p₁.1 - #π.parts = p₂.1 - #π.parts := congrArg Fin.val hx_eq
    exact Fin.ext (by omega)

/-- Block-interleaving permutation `τ_π : Equiv.Perm (Fin (#π.parts + n))` associated to a
partition `π` of `Fin n`. -/
noncomputable def tauPerm {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n))) :
    Equiv.Perm (Fin (#π.parts + n)) :=
  Equiv.ofBijective (tauPermFun π) (Finite.injective_iff_bijective.mp (tauPermFun_injective π))

/-- Evaluation of `tauPerm π` on the `i`-th header index (`i < #π.parts`). -/
theorem tauPerm_header {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (i : Fin #π.parts) :
    (tauPerm π ⟨i.1, by omega⟩).1 = tauBlockOffset π i := by
  simp [tauPerm, tauPermFun, i.isLt]

/-- Evaluation of `tauPerm π` on the element index `#π.parts + x` (`x ∈ s_i`). -/
theorem tauPerm_elem {n : ℕ} (π : Finpartition (Finset.univ : Finset (Fin n)))
    (x : Fin n) (i : Fin #π.parts)
    (hxi : x ∈ (maxOrderedBlocks π)[i.1]'(by rw [length_maxOrderedBlocks]; exact i.isLt)) :
    (tauPerm π ⟨#π.parts + x.1, by omega⟩).1 =
      tauBlockOffset π i + 1 +
        #(((maxOrderedBlocks π)[i.1]'(by
          rw [length_maxOrderedBlocks]; exact i.isLt)).filter (· < x)) := by
  have hnot : ¬ (#π.parts + x.1 < #π.parts) := by omega
  rw [tauPerm, Equiv.ofBijective_apply]
  dsimp only [tauPermFun]
  simp only [hnot, dite_false]
  have hx_sub : (⟨#π.parts + x.1 - #π.parts, by omega⟩ : Fin n) = x :=
    Fin.ext (by dsimp; omega)
  rw [hx_sub]
  have hmem_parts :
      (maxOrderedBlocks π)[i.1]'(by rw [length_maxOrderedBlocks]; exact i.isLt) ∈
        π.parts :=
    (mem_maxOrderedBlocks_iff π _).mp (List.getElem_mem _)
  have hpart_eq : π.part x =
      (maxOrderedBlocks π)[i.1]'(by rw [length_maxOrderedBlocks]; exact i.isLt) :=
    π.part_eq_of_mem hmem_parts hxi
  have hi_eq : blockIndexOfElem π x = i := by
    ext
    dsimp only [blockIndexOfElem]
    rw [hpart_eq]
    exact List.Nodup.idxOf_getElem (nodup_maxOrderedBlocks π) i.1 _
  rw [hi_eq, hpart_eq]

/-- At `n = 0`, `tauPerm π = 1`. -/
@[simp]
theorem tauPerm_zero (π : Finpartition (Finset.univ : Finset (Fin 0))) :
    tauPerm π = 1 := by
  have h0 : #π.parts = 0 := by
    rw [← length_maxOrderedBlocks, maxOrderedBlocks_zero]; rfl
  refine Equiv.ext fun i ↦ ?_
  exact Fin.elim0 (Fin.cast (by omega) i)

/-! #### Inductive pointed-partition extension equivalence `extendZeroEquiv` -/

private def shiftPart {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  s.map (Fin.succEmb n)

private lemma zero_notMem_shiftPart {n : ℕ} (s : Finset (Fin n)) :
    (0 : Fin (n + 1)) ∉ shiftPart s := by
  simp [shiftPart]

private lemma card_shiftPart {n : ℕ} (s : Finset (Fin n)) :
    #(shiftPart s) = #s :=
  Finset.card_map _

private lemma max_shiftPart {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) :
    (shiftPart s).max = ↑((s.max' hs).succ) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.max_le_iff]
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact WithBot.coe_le_coe.mpr (Fin.succ_le_succ_iff.mpr (Finset.le_max' s x hx))
  · exact Finset.le_max (Finset.mem_map.mpr ⟨s.max' hs, Finset.max'_mem s hs, rfl⟩)

private lemma max_insert_zero_shiftPart {n : ℕ} {s : Finset (Fin n)} (hs : s.Nonempty) :
    (insert (0 : Fin (n + 1)) (shiftPart s)).max = (shiftPart s).max := by
  rw [Finset.max_insert, max_shiftPart hs]
  exact sup_eq_right.mpr (WithBot.coe_le_coe.mpr (Fin.zero_le _))

private def extendZeroFun (n : ℕ)
    (p : Σ π : Finpartition (Finset.univ : Finset (Fin n)), Fin (#π.parts + 1)) :
    Finpartition (Finset.univ : Finset (Fin (n + 1))) :=
  p.2.cases
    (Finpartition.ofExistsUnique
      (insert ({0} : Finset (Fin (n + 1))) (p.1.parts.image shiftPart))
      (fun _ _ ↦ Finset.subset_univ _)
      (fun y _ ↦ by
        refine Fin.cases ?_ (fun x ↦ ?_) y
        · refine ⟨{0}, ⟨Finset.mem_insert_self _ _, Finset.mem_singleton_self 0⟩, ?_⟩
          rintro t ⟨ht, h0t⟩
          rcases Finset.mem_insert.mp ht with rfl | himg
          · rfl
          · rcases Finset.mem_image.mp himg with ⟨s, _, rfl⟩
            exact absurd h0t (zero_notMem_shiftPart s)
        · refine ⟨shiftPart (p.1.part x), ⟨Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (p.1.part_mem.mpr (Finset.mem_univ x))),
              Finset.mem_map.mpr ⟨x, p.1.mem_part (Finset.mem_univ x), rfl⟩⟩, ?_⟩
          rintro t ⟨ht, hxt⟩
          rcases Finset.mem_insert.mp ht with rfl | himg
          · exact absurd (Finset.mem_singleton.mp hxt) (Fin.succ_ne_zero x)
          · rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
            rcases Finset.mem_map.mp hxt with ⟨x', hx', hxx'⟩
            obtain rfl : x' = x := Fin.succ_injective n hxx'
            rw [p.1.part_eq_of_mem hs hx'])
      (by
        intro hempty
        rcases Finset.mem_insert.mp hempty with h0 | himg
        · exact Finset.singleton_ne_empty (0 : Fin (n + 1)) h0.symm
        · rcases Finset.mem_image.mp himg with ⟨s, hs, hse⟩
          have hcard := congrArg Finset.card hse
          rw [card_shiftPart, Finset.card_empty] at hcard
          exact p.1.ne_empty hs (Finset.card_eq_zero.mp hcard)))
    (fun k ↦
      let sk := (maxOrderedBlocks p.1)[k.1]'(by rw [length_maxOrderedBlocks]; exact k.isLt)
      Finpartition.ofExistsUnique
        (insert (insert (0 : Fin (n + 1)) (shiftPart sk))
          ((p.1.parts.erase sk).image shiftPart))
        (fun _ _ ↦ Finset.subset_univ _)
        (fun y _ ↦ by
          have hsk_mem : sk ∈ p.1.parts :=
            (mem_maxOrderedBlocks_iff p.1 sk).mp (List.getElem_mem _)
          refine Fin.cases ?_ (fun x ↦ ?_) y
          · refine ⟨insert 0 (shiftPart sk),
              ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩, ?_⟩
            rintro t ⟨ht, h0t⟩
            rcases Finset.mem_insert.mp ht with rfl | himg
            · rfl
            · rcases Finset.mem_image.mp himg with ⟨s, _, rfl⟩
              exact absurd h0t (zero_notMem_shiftPart s)
          · by_cases hxk : x ∈ sk
            · refine ⟨insert 0 (shiftPart sk),
                ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem
                  (Finset.mem_map.mpr ⟨x, hxk, rfl⟩)⟩, ?_⟩
              rintro t ⟨ht, hxt⟩
              rcases Finset.mem_insert.mp ht with rfl | himg
              · rfl
              · rcases Finset.mem_image.mp himg with ⟨s, hs_er, rfl⟩
                rcases Finset.mem_map.mp hxt with ⟨x', hx', hxx'⟩
                obtain rfl : x' = x := Fin.succ_injective n hxx'
                have heq := p.1.eq_of_mem_parts (Finset.mem_of_mem_erase hs_er) hsk_mem hx' hxk
                exact absurd heq (Finset.ne_of_mem_erase hs_er)
            · have hpart_ne : p.1.part x ≠ sk := fun heq ↦
                hxk (heq ▸ p.1.mem_part (Finset.mem_univ x))
              refine ⟨shiftPart (p.1.part x), ⟨Finset.mem_insert_of_mem
                  (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
                    ⟨hpart_ne, p.1.part_mem.mpr (Finset.mem_univ x)⟩)),
                  Finset.mem_map.mpr ⟨x, p.1.mem_part (Finset.mem_univ x), rfl⟩⟩, ?_⟩
              rintro t ⟨ht, hxt⟩
              rcases Finset.mem_insert.mp ht with rfl | himg
              · rcases Finset.mem_insert.mp hxt with h0 | hsk_in
                · exact absurd h0 (Fin.succ_ne_zero x)
                · rcases Finset.mem_map.mp hsk_in with ⟨x', hx', hxx'⟩
                  obtain rfl : x' = x := Fin.succ_injective n hxx'
                  exact absurd hx' hxk
              · rcases Finset.mem_image.mp himg with ⟨s, hs_er, rfl⟩
                rcases Finset.mem_map.mp hxt with ⟨x', hx', hxx'⟩
                obtain rfl : x' = x := Fin.succ_injective n hxx'
                rw [p.1.part_eq_of_mem (Finset.mem_of_mem_erase hs_er) hx'])
        (by
          intro hempty
          rcases Finset.mem_insert.mp hempty with h0 | himg
          · exact Finset.insert_ne_empty _ _ h0.symm
          · rcases Finset.mem_image.mp himg with ⟨s, hs_er, hse⟩
            have hcard := congrArg Finset.card hse
            rw [card_shiftPart, Finset.card_empty] at hcard
            exact p.1.ne_empty (Finset.mem_of_mem_erase hs_er) (Finset.card_eq_zero.mp hcard)))

private def unshiftPart {n : ℕ} (t : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x.succ ∈ t

private lemma unshiftPart_shiftPart {n : ℕ} (s : Finset (Fin n)) :
    unshiftPart (shiftPart s) = s := by
  ext x
  simp [unshiftPart, shiftPart]

private lemma unshiftPart_insert_zero_shiftPart {n : ℕ} (s : Finset (Fin n)) :
    unshiftPart (insert 0 (shiftPart s)) = s := by
  ext x
  simp [unshiftPart, shiftPart, Fin.succ_ne_zero]

private lemma shiftPart_unshiftPart {n : ℕ} {t : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ t) :
    shiftPart (unshiftPart t) = t := by
  ext y
  refine Fin.cases ?_ (fun _ ↦ ?_) y
  · simp [shiftPart, h0]
  · simp [shiftPart, unshiftPart]

private lemma insert_zero_shiftPart_unshiftPart {n : ℕ} {t : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ t) :
    insert 0 (shiftPart (unshiftPart t)) = t := by
  ext y
  refine Fin.cases ?_ (fun _ ↦ ?_) y
  · simp [h0]
  · simp [shiftPart, unshiftPart]

private def shrinkZeroPart {n : ℕ} (θ : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Finpartition (Finset.univ : Finset (Fin n)) :=
  Finpartition.ofExistsUnique
    ((θ.parts.image unshiftPart).erase ∅)
    (fun _ _ ↦ Finset.subset_univ _)
    (fun x _ ↦ by
      have hx_mem : x ∈ unshiftPart (θ.part x.succ) := by
        simp [unshiftPart, θ.mem_part (Finset.mem_univ x.succ)]
      have hne : unshiftPart (θ.part x.succ) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨x, hx_mem⟩
      refine ⟨unshiftPart (θ.part x.succ), ⟨Finset.mem_erase.mpr
          ⟨hne, Finset.mem_image_of_mem _ (θ.part_mem.mpr (Finset.mem_univ x.succ))⟩,
          hx_mem⟩, ?_⟩
      rintro s ⟨hs, hxs⟩
      rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hs) with ⟨t, ht, rfl⟩
      simp only [unshiftPart, Finset.mem_filter, Finset.mem_univ, true_and] at hxs
      rw [θ.part_eq_of_mem ht hxs])
    (Finset.notMem_erase _ _)

private def shrinkZeroFun (n : ℕ)
    (θ : Finpartition (Finset.univ : Finset (Fin (n + 1)))) :
    Σ π : Finpartition (Finset.univ : Finset (Fin n)), Fin (#π.parts + 1) :=
  let π := shrinkZeroPart θ
  if h0 : θ.part 0 = {0} then
    ⟨π, 0⟩
  else
    have hne : unshiftPart (θ.part 0) ≠ ∅ := by
      intro hempty
      apply h0
      ext y
      refine Fin.cases ?_ (fun x ↦ ?_) y
      · simp [θ.mem_part (Finset.mem_univ 0)]
      · simp only [Finset.mem_singleton, Fin.succ_ne_zero, iff_false]
        intro hx
        have hmem : x ∈ unshiftPart (θ.part 0) := by simp [unshiftPart, hx]
        rw [hempty] at hmem
        exact Finset.notMem_empty x hmem
    have hmem_π : unshiftPart (θ.part 0) ∈ π.parts :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ (θ.part_mem.mpr (Finset.mem_univ 0))⟩
    let k : Fin #π.parts :=
      ⟨(maxOrderedBlocks π).idxOf (unshiftPart (θ.part 0)), by
        rw [← length_maxOrderedBlocks]
        exact List.idxOf_lt_length_of_mem ((mem_maxOrderedBlocks_iff π _).mpr hmem_π)⟩
    ⟨π, k.succ⟩

/-- Canonical bijection `ρ_n : (Σ π : Finpartition univ, Fin (#π.parts + 1)) ≃ Finpartition univ`
between pointed partitions of `Fin n` and partitions of `Fin (n + 1)`. -/
def extendZeroEquiv (n : ℕ) :
    (Σ π : Finpartition (Finset.univ : Finset (Fin n)), Fin (#π.parts + 1)) ≃
      Finpartition (Finset.univ : Finset (Fin (n + 1))) where
  toFun := extendZeroFun n
  invFun := shrinkZeroFun n
  left_inv := fun ⟨π, i⟩ ↦ by
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · have hparts : (shrinkZeroPart (extendZeroFun n ⟨π, 0⟩)).parts = π.parts := by
        ext s
        simp only [shrinkZeroPart, ofExistsUnique_parts, Finset.mem_erase, Finset.mem_image,
          extendZeroFun, Fin.cases_zero, Finset.mem_insert]
        constructor
        · rintro ⟨hne, _, rfl | ⟨s', hs', rfl⟩, rfl⟩
          · exfalso; apply hne; ext x; simp [unshiftPart, Fin.succ_ne_zero]
          · rwa [unshiftPart_shiftPart]
        · intro hs
          exact ⟨π.ne_empty hs, shiftPart s, Or.inr ⟨s, hs, rfl⟩, unshiftPart_shiftPart s⟩
      have hπ : shrinkZeroPart (extendZeroFun n ⟨π, 0⟩) = π := Finpartition.ext hparts
      have h0 : (extendZeroFun n ⟨π, 0⟩).part 0 = {0} :=
        (extendZeroFun n ⟨π, 0⟩).part_eq_of_mem (Finset.mem_insert_self _ _)
          (Finset.mem_singleton_self 0)
      dsimp only [shrinkZeroFun]
      split_ifs with hcond
      · have hsig : ∀ (a : Finpartition (Finset.univ : Finset (Fin n))) (_ : a = π),
            (⟨a, 0⟩ : Σ p : Finpartition (Finset.univ : Finset (Fin n)), Fin (#p.parts + 1)) =
              ⟨π, 0⟩ := by
          rintro _ rfl; rfl
        exact hsig _ hπ
      · exact absurd h0 hcond
    · let sk := (maxOrderedBlocks π)[k.1]'(by rw [length_maxOrderedBlocks]; exact k.isLt)
      have hsk_mem : sk ∈ π.parts := (mem_maxOrderedBlocks_iff π sk).mp (List.getElem_mem _)
      have hsk_ne : sk.Nonempty := π.nonempty_of_mem_parts hsk_mem
      have hparts : (shrinkZeroPart (extendZeroFun n ⟨π, k.succ⟩)).parts = π.parts := by
        ext s
        simp only [shrinkZeroPart, ofExistsUnique_parts, Finset.mem_erase, Finset.mem_image,
          extendZeroFun, Fin.cases_succ, Finset.mem_insert]
        constructor
        · rintro ⟨_, _, rfl | ⟨s', hs'_er, rfl⟩, rfl⟩
          · rw [unshiftPart_insert_zero_shiftPart]
            exact hsk_mem
          · rw [unshiftPart_shiftPart]
            exact hs'_er.2
        · intro hs
          by_cases hssk : s = sk
          · rw [hssk]
            exact ⟨π.ne_empty hsk_mem, insert 0 (shiftPart sk), Or.inl rfl,
              unshiftPart_insert_zero_shiftPart sk⟩
          · exact ⟨π.ne_empty hs, shiftPart s,
              Or.inr ⟨s, ⟨hssk, hs⟩, rfl⟩, unshiftPart_shiftPart s⟩
      have hπ : shrinkZeroPart (extendZeroFun n ⟨π, k.succ⟩) = π := Finpartition.ext hparts
      have hpart0 : (extendZeroFun n ⟨π, k.succ⟩).part 0 = insert 0 (shiftPart sk) :=
        (extendZeroFun n ⟨π, k.succ⟩).part_eq_of_mem (Finset.mem_insert_self _ _)
          (Finset.mem_insert_self _ _)
      have h0_ne : (extendZeroFun n ⟨π, k.succ⟩).part 0 ≠ {0} := by
        rw [hpart0]
        rcases hsk_ne with ⟨x₀, hx₀⟩
        intro heq
        have hmem : x₀.succ ∈ ({0} : Finset (Fin (n + 1))) := by
          rw [← heq]
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x₀, hx₀, rfl⟩)
        exact Fin.succ_ne_zero x₀ (Finset.mem_singleton.mp hmem)
      dsimp only [shrinkZeroFun]
      split_ifs with hcond
      · exact absurd hcond h0_ne
      · have hsig : ∀ (a : Finpartition (Finset.univ : Finset (Fin n))) (ha : a = π)
            (idx : Fin #a.parts),
            idx.1 = (maxOrderedBlocks a).idxOf
              ((maxOrderedBlocks π)[k.1]'(by rw [length_maxOrderedBlocks]; exact k.isLt)) →
            (⟨a, idx.succ⟩ :
                Σ p : Finpartition (Finset.univ : Finset (Fin n)), Fin (#p.parts + 1)) =
              ⟨π, k.succ⟩ := by
          rintro a rfl idx hidx
          congr 1
          ext
          simp only [Fin.val_succ, hidx]
          exact congrArg (· + 1) (List.Nodup.idxOf_getElem (nodup_maxOrderedBlocks a) k.1 _)
        refine hsig (shrinkZeroPart (extendZeroFun n ⟨π, k.succ⟩)) hπ _ ?_
        dsimp only
        rw [hpart0, unshiftPart_insert_zero_shiftPart]
  right_inv := fun θ ↦ by
    have hparts_zero : ∀ π : Finpartition (Finset.univ : Finset (Fin n)),
        (extendZeroFun n ⟨π, 0⟩).parts =
          insert ({0} : Finset (Fin (n + 1))) (π.parts.image shiftPart) := by
      intro π
      dsimp only [extendZeroFun, Fin.cases_zero]
      exact ofExistsUnique_parts _ _ _ _
    have hparts_succ : ∀ (π : Finpartition (Finset.univ : Finset (Fin n))) (k : Fin #π.parts),
        (extendZeroFun n ⟨π, k.succ⟩).parts =
          insert (insert (0 : Fin (n + 1))
              (shiftPart ((maxOrderedBlocks π)[k.1]'(by
                rw [length_maxOrderedBlocks]; exact k.isLt))))
            ((π.parts.erase
              ((maxOrderedBlocks π)[k.1]'(by
                rw [length_maxOrderedBlocks]; exact k.isLt))).image shiftPart) := by
      intro π k
      dsimp only [extendZeroFun, Fin.cases_succ]
      exact ofExistsUnique_parts _ _ _ _
    dsimp only [shrinkZeroFun]
    split_ifs with h0
    · apply Finpartition.ext
      ext t
      rw [hparts_zero (shrinkZeroPart θ)]
      simp only [Finset.mem_insert, Finset.mem_image, shrinkZeroPart]
      constructor
      · rintro (rfl | ⟨s, hs, rfl⟩)
        · rw [← h0]; exact θ.part_mem.mpr (Finset.mem_univ 0)
        · rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hs) with ⟨t', ht', rfl⟩
          have h0_not : (0 : Fin (n + 1)) ∉ t' := by
            intro h0t'
            have heq := θ.part_eq_of_mem ht' h0t'
            rw [h0] at heq
            subst heq
            have hne := (Finset.mem_erase.mp hs).1
            apply hne
            ext x; simp [unshiftPart, Fin.succ_ne_zero]
          rwa [shiftPart_unshiftPart h0_not]
      · intro ht
        by_cases h0t : (0 : Fin (n + 1)) ∈ t
        · left
          have heq := θ.part_eq_of_mem ht h0t
          exact heq.symm.trans h0
        · right
          rcases θ.nonempty_of_mem_parts ht with ⟨y, hy⟩
          have hy0 : y ≠ 0 := fun hy0 ↦ h0t (hy0 ▸ hy)
          obtain ⟨x, rfl⟩ := Fin.eq_succ_of_ne_zero hy0
          have hne_un : unshiftPart t ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp ⟨x, by simp [unshiftPart, hy]⟩
          exact ⟨unshiftPart t, Finset.mem_erase.mpr ⟨hne_un, Finset.mem_image_of_mem _ ht⟩,
            shiftPart_unshiftPart h0t⟩
    · let π := shrinkZeroPart θ
      have hne_u0 : unshiftPart (θ.part 0) ≠ ∅ := by
        intro hempty
        apply h0
        ext y
        refine Fin.cases (by simp [θ.mem_part (Finset.mem_univ 0)]) (fun x ↦ ?_) y
        simp only [Finset.mem_singleton, Fin.succ_ne_zero, iff_false]
        intro hx
        have hmem : x ∈ unshiftPart (θ.part 0) := by simp [unshiftPart, hx]
        rw [hempty] at hmem
        exact Finset.notMem_empty x hmem
      have hmem_u0 : unshiftPart (θ.part 0) ∈ π.parts :=
        Finset.mem_erase.mpr
          ⟨hne_u0, Finset.mem_image_of_mem _ (θ.part_mem.mpr (Finset.mem_univ 0))⟩
      have hget_u0 :
          (maxOrderedBlocks π)[(maxOrderedBlocks π).idxOf (unshiftPart (θ.part 0))]'(
            List.idxOf_lt_length_of_mem ((mem_maxOrderedBlocks_iff π _).mpr hmem_u0)) =
          unshiftPart (θ.part 0) :=
        List.getElem_idxOf _
      apply Finpartition.ext
      ext t
      rw [hparts_succ π ⟨(maxOrderedBlocks π).idxOf (unshiftPart (θ.part 0)), by
          rw [← length_maxOrderedBlocks]
          exact List.idxOf_lt_length_of_mem ((mem_maxOrderedBlocks_iff π _).mpr hmem_u0)⟩]
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
      rw [hget_u0, insert_zero_shiftPart_unshiftPart (θ.mem_part (Finset.mem_univ 0))]
      constructor
      · rintro (rfl | ⟨s, ⟨hs_ne, hs_π⟩, rfl⟩)
        · exact θ.part_mem.mpr (Finset.mem_univ 0)
        · rcases Finset.mem_image.mp (Finset.mem_of_mem_erase hs_π) with ⟨t', ht', rfl⟩
          have h0_not : (0 : Fin (n + 1)) ∉ t' := by
            intro h0t'
            exact hs_ne (congrArg unshiftPart (θ.part_eq_of_mem ht' h0t').symm)
          rwa [shiftPart_unshiftPart h0_not]
      · intro ht
        by_cases h0t : (0 : Fin (n + 1)) ∈ t
        · left; exact (θ.part_eq_of_mem ht h0t).symm
        · right
          rcases θ.nonempty_of_mem_parts ht with ⟨y, hy⟩
          obtain ⟨x, rfl⟩ := Fin.eq_succ_of_ne_zero (fun hy0 : y = 0 ↦ h0t (hy0 ▸ hy))
          have hne_un : unshiftPart t ≠ ∅ :=
            Finset.nonempty_iff_ne_empty.mp ⟨x, by simp [unshiftPart, hy]⟩
          have hne_0 : unshiftPart t ≠ unshiftPart (θ.part 0) := by
            intro heq
            have hx0 : x ∈ unshiftPart (θ.part 0) := heq ▸ by simp [unshiftPart, hy]
            simp only [unshiftPart, Finset.mem_filter, Finset.mem_univ, true_and] at hx0
            have ht_eq := θ.eq_of_mem_parts ht (θ.part_mem.mpr (Finset.mem_univ 0)) hy hx0
            exact h0t (ht_eq ▸ θ.mem_part (Finset.mem_univ 0))
          exact ⟨unshiftPart t, ⟨hne_0, Finset.mem_erase.mpr ⟨hne_un,
            Finset.mem_image_of_mem _ ht⟩⟩, shiftPart_unshiftPart h0t⟩

/-- Max-ordered block list of `extendZeroEquiv n ⟨π, 0⟩`. -/
theorem maxOrderedBlocks_extendZeroEquiv_zero {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    maxOrderedBlocks (extendZeroEquiv n ⟨π, 0⟩) =
      ({0} : Finset (Fin (n + 1))) ::
        (maxOrderedBlocks π).map (Finset.map (Fin.succEmb n)) := by
  symm
  refine eq_maxOrderedBlocks_of_pairwise _ ?_ ?_
  · rw [List.pairwise_cons]
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · rcases List.mem_map.mp ht with ⟨s, hs, rfl⟩
      have hs_ne : s.Nonempty := π.nonempty_of_mem_parts ((mem_maxOrderedBlocks_iff π s).mp hs)
      change ({0} : Finset (Fin (n + 1))).max < (shiftPart s).max
      rw [Finset.max_singleton, max_shiftPart hs_ne]
      exact WithBot.coe_lt_coe.mpr (Fin.succ_pos _)
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (pairwise_max_lt_maxOrderedBlocks π)
      intro s₁ s₂ hs₁ hs₂ hlt
      have h1 : s₁.Nonempty := π.nonempty_of_mem_parts ((mem_maxOrderedBlocks_iff π s₁).mp hs₁)
      have h2 : s₂.Nonempty := π.nonempty_of_mem_parts ((mem_maxOrderedBlocks_iff π s₂).mp hs₂)
      change (shiftPart s₁).max < (shiftPart s₂).max
      rw [max_shiftPart h1, max_shiftPart h2]
      rw [← Finset.coe_max' h1, ← Finset.coe_max' h2] at hlt
      exact WithBot.coe_lt_coe.mpr (Fin.succ_lt_succ_iff.mpr (WithBot.coe_lt_coe.mp hlt))
  · intro t
    simp [extendZeroEquiv, extendZeroFun, shiftPart]

/-- `|(extendZeroEquiv n ⟨π, 0⟩).parts| = #π.parts + 1`. -/
@[simp]
theorem card_parts_extendZeroEquiv_zero {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    #(extendZeroEquiv n ⟨π, 0⟩).parts = #π.parts + 1 := by
  rw [← length_maxOrderedBlocks, maxOrderedBlocks_extendZeroEquiv_zero, List.length_cons,
    List.length_map, length_maxOrderedBlocks]

/-- First max-ordered block of `extendZeroEquiv n ⟨π, 0⟩` has cardinality `1`. -/
theorem card_head_maxOrderedBlocks_extendZeroEquiv_zero {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    #((maxOrderedBlocks (extendZeroEquiv n ⟨π, 0⟩))[0]'(by simp)) = 1 := by
  simp [maxOrderedBlocks_extendZeroEquiv_zero]

/-- `(r + 1)`-st max-ordered block of `extendZeroEquiv n ⟨π, 0⟩` has cardinality `#s_r`. -/
theorem card_tail_maxOrderedBlocks_extendZeroEquiv_zero {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (r : Fin #π.parts) :
    #((maxOrderedBlocks (extendZeroEquiv n ⟨π, 0⟩))[r.1 + 1]'(by simp [r.isLt])) =
      #((maxOrderedBlocks π)[r.1]'(by rw [length_maxOrderedBlocks]; exact r.isLt)) := by
  simp [maxOrderedBlocks_extendZeroEquiv_zero]

/-- Max-ordered block list of `extendZeroEquiv n ⟨π, k.succ⟩`. -/
theorem maxOrderedBlocks_extendZeroEquiv_succ {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (k : Fin #π.parts) :
    maxOrderedBlocks (extendZeroEquiv n ⟨π, k.succ⟩) =
      ((maxOrderedBlocks π).map (Finset.map (Fin.succEmb n))).set k.1
        (insert 0 (((maxOrderedBlocks π)[k.1]'(by
          rw [length_maxOrderedBlocks]; exact k.isLt)).map (Fin.succEmb n))) := by
  symm
  let L₀ := (maxOrderedBlocks π).map (Finset.map (Fin.succEmb n))
  let sk := (maxOrderedBlocks π)[k.1]'(by rw [length_maxOrderedBlocks]; exact k.isLt)
  let L := L₀.set k.1 (insert 0 (sk.map (Fin.succEmb n)))
  change L = maxOrderedBlocks (extendZeroEquiv n ⟨π, k.succ⟩)
  have hlen₀ : L₀.length = #π.parts := by simp [L₀]
  have hlen : L.length = #π.parts := by simp [L, L₀]
  have hsk_mem : sk ∈ π.parts := (mem_maxOrderedBlocks_iff π sk).mp (List.getElem_mem _)
  have hsk_ne : sk.Nonempty := π.nonempty_of_mem_parts hsk_mem
  have hpair₀ : L₀.Pairwise (fun s t ↦ s.max < t.max) := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (pairwise_max_lt_maxOrderedBlocks π)
    intro s₁ s₂ hs₁ hs₂ hlt
    have h1 : s₁.Nonempty := π.nonempty_of_mem_parts ((mem_maxOrderedBlocks_iff π s₁).mp hs₁)
    have h2 : s₂.Nonempty := π.nonempty_of_mem_parts ((mem_maxOrderedBlocks_iff π s₂).mp hs₂)
    change (shiftPart s₁).max < (shiftPart s₂).max
    rw [max_shiftPart h1, max_shiftPart h2]
    rw [← Finset.coe_max' h1, ← Finset.coe_max' h2] at hlt
    exact WithBot.coe_lt_coe.mpr (Fin.succ_lt_succ_iff.mpr (WithBot.coe_lt_coe.mp hlt))
  have hmax_eq : ∀ (r : ℕ) (hr : r < #π.parts),
      (L[r]'(by rw [hlen]; exact hr)).max = (L₀[r]'(by rw [hlen₀]; exact hr)).max := by
    intro r hr
    dsimp only [L]
    rw [List.getElem_set]
    split_ifs with hrk
    · subst hrk
      simp only [L₀, List.getElem_map]
      exact max_insert_zero_shiftPart hsk_ne
    · rfl
  refine eq_maxOrderedBlocks_of_pairwise _ ?_ ?_
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [hlen] at hi hj
    rw [hmax_eq i hi, hmax_eq j hj]
    exact List.pairwise_iff_getElem.mp hpair₀ i j (by rw [hlen₀]; exact hi)
      (by rw [hlen₀]; exact hj) hij
  · intro t
    simp only [extendZeroEquiv, Equiv.coe_fn_mk, extendZeroFun, Fin.cases_succ,
      ofExistsUnique_parts, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, shiftPart]
    constructor
    · intro ht
      rcases List.mem_iff_getElem.mp ht with ⟨r, hr, htr⟩
      rw [hlen] at hr
      dsimp only [L] at htr
      rw [List.getElem_set] at htr
      split_ifs at htr with hkr
      · left; exact htr.symm
      · right
        simp only [L₀, List.getElem_map] at htr
        have hne_sk :
            (maxOrderedBlocks π)[r]'(by rw [length_maxOrderedBlocks]; exact hr) ≠ sk := by
          intro heq
          have hidx := (List.Nodup.getElem_inj_iff (nodup_maxOrderedBlocks π)).mp heq
          exact hkr hidx.symm
        exact ⟨(maxOrderedBlocks π)[r]'(by rw [length_maxOrderedBlocks]; exact hr),
          ⟨hne_sk, (mem_maxOrderedBlocks_iff π _).mp (List.getElem_mem _)⟩, htr⟩
    · rintro (rfl | ⟨s, ⟨hs_ne, hs_mem⟩, rfl⟩)
      · refine List.mem_iff_getElem.mpr ⟨k.1, by rw [hlen]; exact k.isLt, ?_⟩
        dsimp only [L]
        rw [List.getElem_set_self]
      · rcases List.mem_iff_getElem.mp ((mem_maxOrderedBlocks_iff π s).mpr hs_mem) with
          ⟨r, hr, hsr⟩
        have hr' : r < #π.parts := by rw [← length_maxOrderedBlocks]; exact hr
        have hkr : k.1 ≠ r := by
          intro heq
          subst heq
          exact hs_ne hsr.symm
        refine List.mem_iff_getElem.mpr ⟨r, by rw [hlen]; exact hr', ?_⟩
        dsimp only [L, L₀]
        rw [List.getElem_set_ne hkr, List.getElem_map, hsr]

/-- `|(extendZeroEquiv n ⟨π, k.succ⟩).parts| = #π.parts`. -/
@[simp]
theorem card_parts_extendZeroEquiv_succ {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (k : Fin #π.parts) :
    #(extendZeroEquiv n ⟨π, k.succ⟩).parts = #π.parts := by
  rw [← length_maxOrderedBlocks, maxOrderedBlocks_extendZeroEquiv_succ, List.length_set,
    List.length_map, length_maxOrderedBlocks]

/-- For `r ≠ k`, the `r`-th max-ordered block of `extendZeroEquiv n ⟨π, k.succ⟩` has cardinality
`#s_r`. -/
theorem card_maxOrderedBlocks_extendZeroEquiv_succ_ne {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (k r : Fin #π.parts) (hrk : r ≠ k) :
    #((maxOrderedBlocks (extendZeroEquiv n ⟨π, k.succ⟩))[r.1]'(by simp [r.isLt])) =
      #((maxOrderedBlocks π)[r.1]'(by rw [length_maxOrderedBlocks]; exact r.isLt)) := by
  have hk_ne : k.1 ≠ r.1 := fun heq ↦ hrk (Fin.ext heq.symm)
  simp [maxOrderedBlocks_extendZeroEquiv_succ, List.getElem_set_ne hk_ne]

/-- The `k`-th max-ordered block of `extendZeroEquiv n ⟨π, k.succ⟩` has cardinality `#s_k + 1`. -/
theorem card_maxOrderedBlocks_extendZeroEquiv_succ_self {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (k : Fin #π.parts) :
    #((maxOrderedBlocks (extendZeroEquiv n ⟨π, k.succ⟩))[k.1]'(by simp [k.isLt])) =
      #((maxOrderedBlocks π)[k.1]'(by rw [length_maxOrderedBlocks]; exact k.isLt)) + 1 := by
  simp only [maxOrderedBlocks_extendZeroEquiv_succ, List.getElem_set_self]
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_map]

end OrderedPartitions

end Finpartition
