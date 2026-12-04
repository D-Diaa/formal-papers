module

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.RepresentationTheory.Symmetric.LittlewoodRichardson

import TauCeti.Combinatorics.Young.RimHook
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.MurnaghanNakayama

/-!
# Odd-Distinct Partitions, Principal Hooks, and Murnaghan–Nakayama Evaluation

This module develops odd-distinct partitions (`Nat.Partition.IsOddDistinct`), the principal-hook
partition $h(\lambda)$ of a self-conjugate partition (`Nat.Partition.principalHooks`), symmetric
hooks (`Nat.Partition.symHook`), inner-peeling diagrams and partitions
(`Nat.Partition.innerDiagram`, `Nat.Partition.innerPartition`), Murnaghan–Nakayama evaluation
$\chi^\lambda_{h(\lambda)} = (-1)^{(n - d(\lambda))/2}$
(`SymmetricGroup.spechtCharValue_principalHooks`), and Littlewood–Richardson rigidity for peeling a
symmetric hook from a self-conjugate partition
(`SymmetricGroup.littlewoodRichardsonCoeff_symHook_eq_one_and_zero`).

## Main declarations

* `Nat.Partition.IsOddDistinct`, `Nat.Partition.isOddDistinct_iff`
* `Nat.Partition.innerDiagram`, `Nat.Partition.innerPartition`,
  `Nat.Partition.principalHooks`, `Nat.Partition.symHook`
* `Nat.Partition.even_sub_durfee_of_conjugate_eq`,
  `Nat.Partition.two_le_durfee_of_conjugate_eq_of_even`
* `SymmetricGroup.spechtCharValue_principalHooks`,
  `SymmetricGroup.durfee_le_of_lrCoeff_pos`,
  `SymmetricGroup.littlewoodRichardsonCoeff_symHook_eq_one_and_zero`
-/

public section

open CategoryTheory
open scoped BigOperators

/-! ### Part 1: Odd-distinct partitions, principal hooks, and symmetric hooks -/

namespace Nat.Partition

/-- A partition `ρ` of `n` is **odd-distinct** if every part is odd and occurs with multiplicity
at most `1` (i.e. `ρ.parts.Nodup`). -/
def IsOddDistinct {n : ℕ} (ρ : n.Partition) : Prop :=
  (∀ k ∈ ρ.parts, Odd k) ∧ ρ.parts.Nodup

/-- Characterization of `Nat.Partition.IsOddDistinct`. -/
@[simp, grind =]
theorem isOddDistinct_iff {n : ℕ} {ρ : n.Partition} :
    ρ.IsOddDistinct ↔ (∀ k ∈ ρ.parts, Odd k) ∧ ρ.parts.Nodup :=
  Iff.rfl

private lemma colLen_eq_rowLen_of_transpose_eq {μ : YoungDiagram} (hμ : μ.transpose = μ)
    (i : ℕ) : μ.colLen i = μ.rowLen i := by
  rw [← YoungDiagram.rowLen_transpose, hμ]

/-- The inner Young diagram obtained by deleting row `0` and column `0` of `μ`. -/
def innerDiagram (μ : YoungDiagram) : YoungDiagram where
  cells := μ.cells.filterMap
    (fun c ↦ if 0 < c.1 ∧ 0 < c.2 then some (c.1 - 1, c.2 - 1) else none)
    (by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨c₁, c₂⟩ h1 h2
      split_ifs at h1 h2 with h1' h2'
      · simp only [Option.mem_def, Option.some.injEq] at h1 h2
        obtain ⟨h1a, h1b⟩ := Prod.mk.inj h1; obtain ⟨h2a, h2b⟩ := Prod.mk.inj h2
        dsimp only at h1' h2' h1a h1b h2a h2b; exact Prod.ext (by omega) (by omega)
      · simp at h2
      · simp at h1
      · simp at h1)
  isLowerSet := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨hi : i₂ ≤ i₁, hj : j₂ ≤ j₁⟩ hmem
    simp only [Finset.mem_coe, Finset.mem_filterMap, YoungDiagram.mem_cells] at hmem ⊢
    obtain ⟨⟨a, b⟩, hab, hcond⟩ := hmem
    split_ifs at hcond with hpos
    injection hcond with hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨(i₂ + 1, j₂ + 1), μ.up_left_mem (by omega) (by omega) hab, by simp⟩

/-- Cell membership characterization for `Nat.Partition.innerDiagram`. -/
@[simp, grind =]
theorem mem_innerDiagram {μ : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ innerDiagram μ ↔ (c.1 + 1, c.2 + 1) ∈ μ := by
  rw [← YoungDiagram.mem_cells]
  simp only [innerDiagram, Finset.mem_filterMap, YoungDiagram.mem_cells]
  refine ⟨?_, fun h ↦ ⟨(c.1 + 1, c.2 + 1), h, by simp⟩⟩
  rintro ⟨⟨a, b⟩, hab, hcond⟩
  split_ifs at hcond with hpos
  injection hcond with hpair; obtain ⟨ha, hb⟩ := Prod.mk.inj hpair
  dsimp only at hpos ha hb
  have : c.1 + 1 = a ∧ c.2 + 1 = b := by omega
  rwa [this.1, this.2]

/-- Row lengths of `Nat.Partition.innerDiagram μ`. -/
@[simp, grind =]
theorem rowLen_innerDiagram (μ : YoungDiagram) (i : ℕ) :
    (innerDiagram μ).rowLen i = μ.rowLen (i + 1) - 1 := by
  apply le_antisymm
  · by_contra! hgt
    have hmem : (i, μ.rowLen (i + 1) - 1) ∈ innerDiagram μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr hgt
    rw [mem_innerDiagram, YoungDiagram.mem_iff_lt_rowLen] at hmem; dsimp only at hmem; omega
  · rcases Nat.eq_zero_or_pos (μ.rowLen (i + 1) - 1) with h0 | hpos
    · omega
    · have hmem : (i, μ.rowLen (i + 1) - 2) ∈ innerDiagram μ := by
        rw [mem_innerDiagram, YoungDiagram.mem_iff_lt_rowLen]; dsimp only; omega
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem; omega

/-- `innerDiagram` preserves self-transposeness. -/
theorem transpose_innerDiagram {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    (innerDiagram μ).transpose = innerDiagram μ := by
  ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, mem_innerDiagram]
  conv_lhs => rw [← hμ]
  simp

/-- Deleting the outer hook reduces Durfee side length by `1`. -/
@[simp]
theorem durfee_innerDiagram (μ : YoungDiagram) :
    (innerDiagram μ).durfee = μ.durfee - 1 := by
  apply le_antisymm
  · by_contra! hgt
    have hmem : (μ.durfee - 1, μ.durfee - 1) ∈ innerDiagram μ := YoungDiagram.lt_durfee_iff.mp hgt
    rw [mem_innerDiagram, ← YoungDiagram.lt_durfee_iff] at hmem; omega
  · rcases Nat.eq_zero_or_pos (μ.durfee - 1) with h0 | hpos
    · omega
    · have hmem : (μ.durfee - 2, μ.durfee - 2) ∈ innerDiagram μ := by
        rw [mem_innerDiagram, ← YoungDiagram.lt_durfee_iff]; omega
      have := YoungDiagram.lt_durfee_iff.mpr hmem; omega

/-- Cell-count recurrence peeling the principal hook of a self-transpose diagram. -/
theorem card_innerDiagram_add_hook {μ : YoungDiagram} (hμ : μ.transpose = μ)
    (hne : μ ≠ ⊥) : (innerDiagram μ).card + (2 * μ.rowLen 0 - 1) = μ.card := by
  have h00 : (0, 0) ∈ μ := by
    by_contra h0; apply hne; ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
    exact fun hij ↦ h0 (μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij)
  have hr0 : 0 < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp h00
  have hc0 : μ.colLen 0 = μ.rowLen 0 := colLen_eq_rowLen_of_transpose_eq hμ 0
  have hinner_col : (innerDiagram μ).colLen 0 ≤ μ.colLen 0 := by
    by_contra! hgt
    have hmem := YoungDiagram.mem_iff_lt_colLen.mpr hgt
    rw [mem_innerDiagram] at hmem
    exact lt_irrefl _ (YoungDiagram.mem_iff_lt_colLen.mp
      (μ.up_left_mem (Nat.le_succ _) (Nat.zero_le 1) hmem))
  rw [YoungDiagram.card_eq_sum_range_rowLen μ le_rfl,
    YoungDiagram.card_eq_sum_range_rowLen (innerDiagram μ) hinner_col]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : μ.colLen 0 ≠ 0)
  rw [hk, Finset.sum_range_succ, Finset.sum_range_succ']
  have hlast : (innerDiagram μ).rowLen k = 0 := by
    rw [rowLen_innerDiagram, YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]
  rw [hlast, add_zero]
  have hsum : ∑ i ∈ Finset.range k, (innerDiagram μ).rowLen i + k =
      ∑ i ∈ Finset.range k, μ.rowLen (i + 1) := by
    calc ∑ i ∈ Finset.range k, (innerDiagram μ).rowLen i + k
        = ∑ i ∈ Finset.range k, ((μ.rowLen (i + 1) - 1) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
          exact congrArg (· + k) (Finset.sum_congr rfl fun i _ ↦ rowLen_innerDiagram μ i)
      _ = ∑ i ∈ Finset.range k, μ.rowLen (i + 1) := Finset.sum_congr rfl fun i hi ↦ by
          have : 1 ≤ μ.rowLen (i + 1) := YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [Finset.mem_range] at hi; omega))
          exact Nat.sub_add_cancel this
  omega

private theorem sum_principalHooks_diagram {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    ∑ i ∈ Finset.range μ.durfee, (2 * (μ.rowLen i - i) - 1) = μ.card := by
  induction hd : μ.durfee generalizing μ with
  | zero =>
    have hbot := YoungDiagram.durfee_eq_zero_iff.mp hd; subst hbot; simp [YoungDiagram.card]
  | succ d ih =>
    have hne : μ ≠ ⊥ := fun h ↦ by rw [h, YoungDiagram.durfee_bot] at hd; omega
    have h0 : 0 < μ.rowLen 0 :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp (by omega))
    have hih := ih (transpose_innerDiagram hμ) (by rw [durfee_innerDiagram, hd]; omega)
    rw [Finset.sum_range_succ', Nat.sub_zero, ← card_innerDiagram_add_hook hμ hne, ← hih]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range] at hi; rw [rowLen_innerDiagram]
    have : i + 1 < μ.rowLen (i + 1) :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp (by omega))
    omega

/-- The **principal-hook partition** $h(\lambda) \vdash n$ of a self-conjugate partition
$\lambda \vdash n$, whose parts are the strictly decreasing odd principal hook lengths
$2(\lambda_i - i) - 1$ for $0 \le i < d(\lambda)$. -/
def principalHooks {n : ℕ} (lam : n.Partition) (hlam : lam.conjugate = lam) : n.Partition where
  parts := (Finset.range lam.durfee).val.map fun i ↦
    2 * ((YoungDiagram.ofPartition lam).rowLen i - i) - 1
  parts_pos := by
    intro k hk; obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hk
    rw [Finset.mem_val, Finset.mem_range] at hi
    have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp hi); omega
  parts_sum := by
    have ht : (YoungDiagram.ofPartition lam).transpose = YoungDiagram.ofPartition lam := by
      rw [← YoungDiagram.ofPartition_conjugate, hlam]
    change ∑ i ∈ Finset.range (YoungDiagram.ofPartition lam).durfee,
      (2 * ((YoungDiagram.ofPartition lam).rowLen i - i) - 1) = n
    rw [sum_principalHooks_diagram ht, YoungDiagram.card_ofPartition]

/-- Definitional equation for the parts of `Nat.Partition.principalHooks`. -/
theorem principalHooks_parts {n : ℕ} (lam : n.Partition) (hlam : lam.conjugate = lam) :
    (principalHooks lam hlam).parts =
      (Finset.range lam.durfee).val.map fun i ↦
        2 * ((YoungDiagram.ofPartition lam).rowLen i - i) - 1 :=
  (rfl)

/-- The number of parts of `principalHooks lam hlam` equals the Durfee square side `lam.durfee`. -/
@[simp]
theorem card_parts_principalHooks {n : ℕ} (lam : n.Partition) (hlam : lam.conjugate = lam) :
    (principalHooks lam hlam).parts.card = lam.durfee := by
  rw [principalHooks_parts, Multiset.card_map, Finset.card_val, Finset.card_range]

/-- The principal hook lengths of a self-conjugate partition form an odd-distinct partition. -/
theorem isOddDistinct_principalHooks {n : ℕ} (lam : n.Partition) (hlam : lam.conjugate = lam) :
    (principalHooks lam hlam).IsOddDistinct := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [principalHooks_parts] at hk; obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hk
    rw [Finset.mem_val, Finset.mem_range] at hi
    have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp hi)
    exact ⟨(YoungDiagram.ofPartition lam).rowLen i - i - 1, by omega⟩
  · rw [principalHooks_parts]
    refine Multiset.coe_nodup.mpr (List.Nodup.map_on (fun i hi j hj hij ↦ ?_) List.nodup_range)
    rw [List.mem_range] at hi hj
    have hli := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp hi)
    have hlj := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp hj)
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have := (YoungDiagram.ofPartition lam).rowLen_anti i j hlt.le; omega
    · rfl
    · have := (YoungDiagram.ofPartition lam).rowLen_anti j i hgt.le; omega

/-- For any self-conjugate partition `lam : n.Partition`, `n - lam.durfee` is even. -/
theorem even_sub_durfee_of_conjugate_eq {n : ℕ} {lam : n.Partition}
    (hlam : lam.conjugate = lam) : Even (n - lam.durfee) := by
  have ht : (YoungDiagram.ofPartition lam).transpose = YoungDiagram.ofPartition lam := by
    rw [← YoungDiagram.ofPartition_conjugate, hlam]
  have hsum : ∑ i ∈ Finset.range lam.durfee,
      (2 * ((YoungDiagram.ofPartition lam).rowLen i - i) - 1) = n :=
    (sum_principalHooks_diagram ht).trans (YoungDiagram.card_ofPartition lam)
  have hle : lam.durfee ≤ n := (Nat.le_self_pow (by decide) _).trans lam.durfee_sq_le
  have hadd : ∑ i ∈ Finset.range lam.durfee,
      (2 * ((YoungDiagram.ofPartition lam).rowLen i - i - 1)) + lam.durfee = n := by
    calc _ = ∑ i ∈ Finset.range lam.durfee,
              (2 * ((YoungDiagram.ofPartition lam).rowLen i - i - 1) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      _ = ∑ i ∈ Finset.range lam.durfee,
              (2 * ((YoungDiagram.ofPartition lam).rowLen i - i) - 1) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have := YoungDiagram.mem_iff_lt_rowLen.mp
              (YoungDiagram.lt_durfee_iff.mp (Finset.mem_range.mp hi)); omega
      _ = n := hsum
  have hdiff : n - lam.durfee =
      ∑ i ∈ Finset.range lam.durfee, (2 * ((YoungDiagram.ofPartition lam).rowLen i - i - 1)) := by
    omega
  rw [hdiff, ← Finset.mul_sum]; exact even_two_mul _

/-- A self-conjugate partition of a positive even integer has Durfee side length at least `2`. -/
theorem two_le_durfee_of_conjugate_eq_of_even {n : ℕ} {lam : n.Partition}
    (hlam : lam.conjugate = lam) (heven : Even n) (hn : 0 < n) : 2 ≤ lam.durfee := by
  have hd_pos : 0 < lam.durfee := by
    by_contra h0; have hz : lam.durfee = 0 := by omega
    rw [durfee_eq_zero_iff] at hz; omega
  obtain ⟨k, hk⟩ := heven; obtain ⟨r, hr⟩ := even_sub_durfee_of_conjugate_eq hlam
  have hle : lam.durfee ≤ n := (Nat.le_self_pow (by decide) _).trans lam.durfee_sq_le
  omega

/-- The **symmetric hook** partition `(m + 1, 1^m) ⊢ 2 * m + 1`. -/
def symHook (m : ℕ) : (2 * m + 1).Partition where
  parts := (m + 1) ::ₘ Multiset.replicate m 1
  parts_pos := by
    intro k hk
    rcases Multiset.mem_cons.mp hk with rfl | hk
    · omega
    · rw [Multiset.eq_of_mem_replicate hk]; omega
  parts_sum := by rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega

/-- Defining equation for the parts of `Nat.Partition.symHook`. -/
@[simp, grind =]
theorem symHook_parts (m : ℕ) :
    (symHook m).parts = (m + 1) ::ₘ Multiset.replicate m 1 := (rfl)

/-- Row lengths of the Young diagram of `symHook m`. -/
theorem rowLen_ofPartition_symHook (m i : ℕ) :
    (YoungDiagram.ofPartition (symHook m)).rowLen i =
      if i = 0 then m + 1 else if i ≤ m then 1 else 0 := by
  have hsort : (symHook m).parts.sort (· ≥ ·) = (m + 1) :: List.replicate m 1 := by
    have hperm : ((symHook m).parts.sort (· ≥ ·)).Perm ((m + 1) :: List.replicate m 1) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, symHook_parts]; rfl
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
      (Multiset.pairwise_sort _ _) (List.pairwise_cons.mpr ⟨fun y hy ↦ ?_,
        List.pairwise_replicate.mpr (Or.inr le_rfl)⟩) hperm
    rw [List.eq_of_mem_replicate hy]; omega
  rw [YoungDiagram.rowLen_ofPartition, hsort]
  cases i with
  | zero => simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, List.getD_cons_succ]
    split_ifs with hk
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    · rw [List.getD_eq_default _ _ (by simp; omega)]

/-- Every symmetric hook `(m + 1, 1^m)` is self-conjugate. -/
@[simp]
theorem conjugate_symHook (m : ℕ) : (symHook m).conjugate = symHook m := by
  apply YoungDiagram.ofPartition_injective; rw [YoungDiagram.ofPartition_conjugate]
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, Prod.fst_swap, Prod.snd_swap,
    rowLen_ofPartition_symHook, rowLen_ofPartition_symHook]
  split_ifs <;> omega

/-- Every symmetric hook `(m + 1, 1^m)` has Durfee square side length `1`. -/
@[simp]
theorem durfee_symHook (m : ℕ) : (symHook m).durfee = 1 := by
  apply le_antisymm
  · rw [← not_lt, durfee_def, YoungDiagram.lt_durfee_iff, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_ofPartition_symHook]
    simp only [Nat.one_ne_zero, ↓reduceIte]; split_ifs <;> omega
  · rw [durfee_def, Nat.one_le_iff_ne_zero, ne_eq, YoungDiagram.durfee_eq_zero_iff]
    intro h; have hc := YoungDiagram.card_ofPartition (symHook m)
    rw [h] at hc; simp only [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty] at hc
    omega

/-- The principal hook partition of `symHook m` is the single-part partition `(2 * m + 1)`. -/
@[simp]
theorem principalHooks_symHook (m : ℕ) :
    principalHooks (symHook m) (conjugate_symHook m) = indiscrete (2 * m + 1) := by
  apply Nat.Partition.ext
  rw [principalHooks_parts, durfee_symHook, indiscrete_parts (by omega)]
  have h1 : (Finset.range 1).val = {0} := rfl
  rw [h1, Multiset.map_singleton, rowLen_ofPartition_symHook]
  simp only [↓reduceIte, Nat.sub_zero]
  exact congrArg (fun k ↦ ({k} : Multiset ℕ)) (by omega)

/-- The self-conjugate inner partition obtained by deleting the outer principal hook. -/
def innerPartition {n : ℕ} (lam : n.Partition) (hlam : lam.conjugate = lam)
    (hn : 0 < n) : (n - (2 * (YoungDiagram.ofPartition lam).rowLen 0 - 1)).Partition :=
  (innerDiagram (YoungDiagram.ofPartition lam)).toPartition (by
    have ht : (YoungDiagram.ofPartition lam).transpose = YoungDiagram.ofPartition lam := by
      rw [← YoungDiagram.ofPartition_conjugate, hlam]
    have hne : YoungDiagram.ofPartition lam ≠ ⊥ := fun h ↦ by
      have hc := YoungDiagram.card_ofPartition lam
      rw [h] at hc; simp only [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty] at hc
      omega
    have hcard := card_innerDiagram_add_hook ht hne
    rw [YoungDiagram.card_ofPartition] at hcard; omega)

/-- The Young diagram of `innerPartition lam hlam hn` is `innerDiagram (ofPartition lam)`. -/
@[simp, grind =]
theorem ofPartition_innerPartition {n : ℕ} (lam : n.Partition) (hlam : lam.conjugate = lam)
    (hn : 0 < n) :
    YoungDiagram.ofPartition (innerPartition lam hlam hn) =
      innerDiagram (YoungDiagram.ofPartition lam) :=
  YoungDiagram.ofPartition_toPartition _

/-- `innerPartition` is self-conjugate. -/
theorem conjugate_innerPartition {n : ℕ} (lam : n.Partition) (hlam : lam.conjugate = lam)
    (hn : 0 < n) : (innerPartition lam hlam hn).conjugate = innerPartition lam hlam hn := by
  apply YoungDiagram.ofPartition_injective
  have ht : (YoungDiagram.ofPartition lam).transpose = YoungDiagram.ofPartition lam := by
    rw [← YoungDiagram.ofPartition_conjugate, hlam]
  rw [YoungDiagram.ofPartition_conjugate, ofPartition_innerPartition, transpose_innerDiagram ht]

/-- Recursive cons decomposition of `principalHooks` via `innerPartition`. -/
theorem principalHooks_cons_innerPartition {n : ℕ} (lam : n.Partition)
    (hlam : lam.conjugate = lam) (hn : 0 < n) :
    (principalHooks lam hlam).parts =
      (2 * (YoungDiagram.ofPartition lam).rowLen 0 - 1) ::ₘ
        (principalHooks (innerPartition lam hlam hn)
          (conjugate_innerPartition lam hlam hn)).parts := by
  have hd_pos : 0 < lam.durfee := by
    by_contra h0; have hz : lam.durfee = 0 := by omega
    rw [durfee_eq_zero_iff] at hz; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  have hd_in : (innerPartition lam hlam hn).durfee = d := by
    rw [durfee_def, ofPartition_innerPartition, durfee_innerDiagram, durfee_ofPartition, hd]; omega
  rw [principalHooks_parts, principalHooks_parts, hd, hd_in]
  have hs : Finset.range (d + 1) =
      Finset.cons 0 ((Finset.range d).map ⟨(· + 1), Nat.succ_injective⟩) (by simp) := by
    ext x; simp only [Finset.mem_range, Finset.mem_cons, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hx; cases x with | zero => left; rfl | succ k => right; exact ⟨k, by omega, rfl⟩
    · rintro (rfl | ⟨k, hk, rfl⟩) <;> omega
  have hrange : (Finset.range (d + 1)).val = 0 ::ₘ ((Finset.range d).val.map (· + 1)) := by
    rw [hs, Finset.cons_val, Finset.map_val]; rfl
  rw [hrange, Multiset.map_cons, Multiset.map_map, Nat.sub_zero]
  congr 1; refine Multiset.map_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_val, Finset.mem_range] at hi
  simp only [Function.comp_apply, ofPartition_innerPartition, rowLen_innerDiagram]
  have hi_dur : i + 1 < (YoungDiagram.ofPartition lam).durfee := by
    rw [durfee_ofPartition, hd]; omega
  have := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.lt_durfee_iff.mp hi_dur); omega

end Nat.Partition

/-! ### Part 2: Murnaghan–Nakayama evaluation and Littlewood–Richardson hooks -/

namespace SymmetricGroup

open TauCeti
open YoungDiagram (ofPartition)

private theorem isRimHook_max_hook_iff {μ ν : YoungDiagram} (hμ : μ.transpose = μ)
    (hne : μ ≠ ⊥) (hcard : ν.card + (2 * μ.rowLen 0 - 1) = μ.card) :
    μ.IsRimHook ν ↔ ν = Nat.Partition.innerDiagram μ := by
  have h00 : (0, 0) ∈ μ := by
    by_contra h0; apply hne; ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
    exact fun hij ↦ h0 (μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij)
  have hr0 : 0 < μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp h00
  have hc0 : μ.colLen 0 = μ.rowLen 0 := by rw [← YoungDiagram.rowLen_transpose, hμ]
  constructor
  · intro hrim
    obtain ⟨a, b, hab, hrows⟩ := hrim.exists_rimHookRows_eq_Icc
    have hstep := hrim.card_add_rowLen hrows
    have hb_lt := hrim.lt_colLen_of_rimHookRows_eq_Icc hrows
    have ha_le := μ.rowLen_anti 0 a (Nat.zero_le a)
    have ha0 : a = 0 := by omega
    have hb0 : b = μ.rowLen 0 - 1 := by omega
    have hνb : ν.rowLen b = 0 := by omega
    subst ha0; apply YoungDiagram.rowLen_injective; funext i
    rw [Nat.Partition.rowLen_innerDiagram]
    rcases lt_or_ge i b with hi | hi
    · have := hrim.rowLen_succ i
        (YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc hrows (Nat.zero_le i) hi.le)
        (YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc hrows (Nat.zero_le _) hi)
      omega
    · have hνi : ν.rowLen i = 0 := le_antisymm ((ν.rowLen_anti b i hi).trans_eq hνb) (Nat.zero_le _)
      have hμi : μ.rowLen (i + 1) = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
      omega
  · rintro rfl
    have hrows_iff (i : ℕ) :
        (Nat.Partition.innerDiagram μ).rowLen i < μ.rowLen i ↔ i ≤ μ.rowLen 0 - 1 := by
      rw [Nat.Partition.rowLen_innerDiagram]
      constructor
      · intro h
        by_contra! hgt
        have := YoungDiagram.rowLen_eq_zero_of_colLen_le (μ := μ) (i := i) (by omega)
        omega
      · intro hi
        have hmem0 : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
        have := YoungDiagram.mem_iff_lt_rowLen.mp hmem0
        have := μ.rowLen_anti i (i + 1) (Nat.le_succ i); omega
    refine ⟨fun ⟨i, j⟩ hij ↦ μ.up_left_mem (Nat.le_succ i) (Nat.le_succ j)
        (Nat.Partition.mem_innerDiagram.mp hij),
      fun heq ↦ by have := Nat.Partition.card_innerDiagram_add_hook hμ hne; rw [heq] at this; omega,
      ?_, fun i _ hi' ↦ ?_⟩
    · have : {i | (Nat.Partition.innerDiagram μ).rowLen i < μ.rowLen i} =
          Set.Icc 0 (μ.rowLen 0 - 1) := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Nat.zero_le, true_and, hrows_iff]
      rw [this]; exact Set.ordConnected_Icc
    · rw [Nat.Partition.rowLen_innerDiagram]; rw [hrows_iff] at hi'
      have hmem0 : (i + 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem0
      omega

/-- **Murnaghan–Nakayama evaluation at principal hooks**: for every `n : ℕ` and every
self-conjugate partition `lam : n.Partition`, the Specht character value at the principal-hook
partition `lam.principalHooks hlam` equals `(-1) ^ ((n - lam.durfee) / 2)`. -/
theorem spechtCharValue_principalHooks {n : ℕ} (lam : n.Partition) (hlam : lam.conjugate = lam) :
    spechtCharValue lam (lam.principalHooks hlam) = (-1 : ℤ) ^ ((n - lam.durfee) / 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : lam = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
      subst this; simp [spechtCharValue_indiscrete]
    · classical
      set h0 := 2 * (ofPartition lam).rowLen 0 - 1
      have ht : (ofPartition lam).transpose = ofPartition lam := by
        rw [← YoungDiagram.ofPartition_conjugate, hlam]
      have hne : ofPartition lam ≠ ⊥ := fun h ↦ by
        have hc := YoungDiagram.card_ofPartition lam
        rw [h] at hc; simp only [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty] at hc
        omega
      have hr0 : 0 < (ofPartition lam).rowLen 0 := by
        apply YoungDiagram.mem_iff_lt_rowLen.mp; by_contra h0'; apply hne; ext ⟨i, j⟩
        simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
        exact fun hij ↦ h0' ((ofPartition lam).up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij)
      have hcard_in := Nat.Partition.card_innerDiagram_add_hook ht hne
      rw [YoungDiagram.card_ofPartition] at hcard_in
      let inner := Nat.Partition.innerPartition lam hlam hn
      have hinner_conj := Nat.Partition.conjugate_innerPartition lam hlam hn
      have hof_in : ofPartition inner = Nat.Partition.innerDiagram (ofPartition lam) :=
        Nat.Partition.ofPartition_innerPartition lam hlam hn
      rw [spechtCharValue_eq_sum_rimHook (r := h0) lam (lam.principalHooks hlam)
        (inner.principalHooks hinner_conj)
        (Nat.Partition.principalHooks_cons_innerPartition lam hlam hn)]
      have huniq (τ : (n - h0).Partition) :
          (ofPartition lam).IsRimHook (ofPartition τ) ↔ τ = inner := by
        have hτcard : (ofPartition τ).card + h0 = (ofPartition lam).card := by
          rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition]; omega
        rw [isRimHook_max_hook_iff ht hne hτcard, ← hof_in]
        exact ⟨fun h ↦ YoungDiagram.ofPartition_injective h, fun h ↦ by rw [h]⟩
      have hfilt : (Finset.univ.filter fun τ : (n - h0).Partition ↦
          (ofPartition lam).IsRimHook (ofPartition τ)) = {inner} := by ext τ; simp [huniq]
      rw [hfilt, Finset.sum_singleton, ih (n - h0) (by omega) inner hinner_conj]
      have hrows : (ofPartition lam).rimHookRows (ofPartition inner) =
          Finset.Icc 0 ((ofPartition lam).rowLen 0 - 1) := by
        ext i; rw [YoungDiagram.mem_rimHookRows, Finset.mem_Icc, hof_in,
          Nat.Partition.rowLen_innerDiagram]; simp only [Nat.zero_le, true_and]
        have hc0 : (ofPartition lam).colLen 0 = (ofPartition lam).rowLen 0 := by
          rw [← YoungDiagram.rowLen_transpose, ht]
        constructor
        · intro h
          by_contra! hgt
          have := YoungDiagram.rowLen_eq_zero_of_colLen_le (μ := ofPartition lam) (i := i)
            (by omega)
          omega
        · intro hi
          have hmem0 : (i, 0) ∈ ofPartition lam := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
          have := YoungDiagram.mem_iff_lt_rowLen.mp hmem0
          have := (ofPartition lam).rowLen_anti i (i + 1) (Nat.le_succ i); omega
      have hht : (ofPartition lam).rimHookHeight (ofPartition inner) =
          (ofPartition lam).rowLen 0 - 1 := by
        rw [YoungDiagram.rimHookHeight_eq_sub hrows, Nat.sub_zero]
      have hd_in : inner.durfee = lam.durfee - 1 := by
        rw [Nat.Partition.durfee_def, hof_in, Nat.Partition.durfee_innerDiagram,
          Nat.Partition.durfee_ofPartition]
      have hd_pos : 0 < lam.durfee := by
        by_contra h0'; have hz : lam.durfee = 0 := by omega
        rw [Nat.Partition.durfee_eq_zero_iff] at hz; omega
      have hle_in : inner.durfee ≤ n - h0 :=
        (Nat.le_self_pow (by decide) _).trans inner.durfee_sq_le
      have hexp : ((ofPartition lam).rowLen 0 - 1) + (n - h0 - inner.durfee) / 2 =
          (n - lam.durfee) / 2 := by omega
      rw [hht, ← pow_add, hexp]

private theorem littlewoodRichardsonCoeff_comm {a b : ℕ} (α : a.Partition) (β : b.Partition)
    (ν : (a + b).Partition) :
    littlewoodRichardsonCoeff α β ν =
      littlewoodRichardsonCoeff β α (Equiv.cast (congrArg Nat.Partition (Nat.add_comm a b)) ν) := by
  have hcast_schur : ∀ {m k : ℕ} (h : m = k) (p : m.Partition),
      schurPoly (Fin (a + b)) ℤ (Equiv.cast (congrArg Nat.Partition h) p) =
        schurPoly (Fin (a + b)) ℤ p := by rintro _ _ rfl _; rfl
  have hschur :
      (∑ κ : (a + b).Partition,
          (littlewoodRichardsonCoeff α β κ : ℤ) • schurPoly (Fin (a + b)) ℤ κ) =
      ∑ κ : (a + b).Partition,
        (littlewoodRichardsonCoeff β α
          (Equiv.cast (congrArg Nat.Partition (Nat.add_comm a b)) κ) : ℤ) •
            schurPoly (Fin (a + b)) ℤ κ := by
    simp only [Nat.cast_smul_eq_nsmul]
    rw [← schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff (R := ℤ) (Fin (a + b)) α β,
      mul_comm, schurPoly_mul_schurPoly_eq_sum_littlewoodRichardsonCoeff (R := ℤ) (Fin (a + b)) β α]
    refine (Equiv.sum_comp (Equiv.cast (congrArg Nat.Partition (Nat.add_comm a b)))
      (fun κ ↦ littlewoodRichardsonCoeff β α κ • schurPoly (Fin (a + b)) ℤ κ)).symm.trans ?_
    exact Finset.sum_congr rfl fun κ _ ↦ by rw [hcast_schur (Nat.add_comm a b) κ]
  exact_mod_cast (linearIndependent_schurPoly (σ := Fin (a + b)) (R := ℤ) (by simp)).eq_coords_of_eq
    hschur ν

/-- Monotonicity of Durfee side length under positive Littlewood–Richardson coefficients. -/
theorem durfee_le_of_lrCoeff_pos {a b : ℕ} {α : a.Partition} {β : b.Partition}
    {ν : (a + b).Partition} (hpos : 0 < littlewoodRichardsonCoeff α β ν) :
    α.durfee ≤ ν.durfee ∧ β.durfee ≤ ν.durfee := by
  have hleft : ∀ {x y : ℕ} {p : x.Partition} {q : y.Partition} {r : (x + y).Partition},
      0 < littlewoodRichardsonCoeff p q r → p.durfee ≤ r.durfee := fun hr ↦ by
    rw [littlewoodRichardsonCoeff_def] at hr
    obtain ⟨T⟩ := (Nat.card_pos_iff.mp hr).1
    exact YoungDiagram.durfee_mono T.1.le
  refine ⟨hleft hpos, (hleft (by rwa [← littlewoodRichardsonCoeff_comm])).trans_eq ?_⟩
  have : ∀ {m k : ℕ} (h : m = k) (p : m.Partition),
      (Equiv.cast (congrArg Nat.Partition h) p).durfee = p.durfee := by rintro _ _ rfl _; rfl
  exact this (Nat.add_comm a b) ν

/-- Littlewood–Richardson rigidity when peeling the largest symmetric hook from a self-conjugate
partition. -/
theorem littlewoodRichardsonCoeff_symHook_eq_one_and_zero {n m b : ℕ}
    (lam : n.Partition) (hlam : lam.conjugate = lam) (hn : 0 < n)
    (hm : 2 * m + 1 = 2 * (ofPartition lam).rowLen 0 - 1)
    (hb : (2 * m + 1) + b = n) (β : b.Partition) :
    (ofPartition β = Nat.Partition.innerDiagram (ofPartition lam) →
      littlewoodRichardsonCoeff (Nat.Partition.symHook m) β
        (Equiv.cast (congrArg Nat.Partition hb.symm) lam) = 1) ∧
    (ofPartition β ≠ Nat.Partition.innerDiagram (ofPartition lam) →
      littlewoodRichardsonCoeff (Nat.Partition.symHook m) β
        (Equiv.cast (congrArg Nat.Partition hb.symm) lam) = 0) := by
  classical
  have ht : (ofPartition lam).transpose = ofPartition lam := by
    rw [← YoungDiagram.ofPartition_conjugate, hlam]
  have hr0_pos : 0 < (ofPartition lam).rowLen 0 := by
    apply YoungDiagram.mem_iff_lt_rowLen.mp; by_contra h0'
    have hbot : ofPartition lam = ⊥ := by
      ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.notMem_bot, iff_false]
      exact fun hij ↦ h0' ((ofPartition lam).up_left_mem (Nat.zero_le i) (Nat.zero_le j) hij)
    have hc := YoungDiagram.card_ofPartition lam; rw [hbot] at hc
    simp only [YoungDiagram.card, YoungDiagram.cells_bot, Finset.card_empty] at hc; omega
  have hr0 : (ofPartition lam).rowLen 0 = m + 1 := by omega
  have hc0 : (ofPartition lam).colLen 0 = m + 1 := by
    rw [← YoungDiagram.rowLen_transpose, ht, hr0]
  have hof_cast : ofPartition (Equiv.cast (congrArg Nat.Partition hb.symm) lam) =
      ofPartition lam := by
    have : ∀ {x y : ℕ} (h : x = y) (p : x.Partition),
        ofPartition (Equiv.cast (congrArg Nat.Partition h) p) = ofPartition p := by
      rintro _ _ rfl _; rfl
    exact this hb.symm lam
  set D := ofPartition lam; set H := ofPartition (Nat.Partition.symHook m)
  set I := Nat.Partition.innerDiagram D
  rw [littlewoodRichardsonCoeff_def, hof_cast]
  have hrowH : ∀ i, H.rowLen i = if i = 0 then m + 1 else if i ≤ m then 1 else 0 :=
    Nat.Partition.rowLen_ofPartition_symHook m
  have hH_le_D : H ≤ D := fun ⟨i, j⟩ hij ↦ by
    rw [YoungDiagram.mem_iff_lt_rowLen, hrowH] at hij
    split_ifs at hij with hi0 him
    · subst hi0; exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
    · have : j = 0 := by omega
      subst this; exact YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    · omega
  have hmem_sdiff (i j : ℕ) :
      (i, j) ∈ D.cells \ H.cells ↔ 0 < i ∧ 0 < j ∧ (i - 1, j - 1) ∈ I := by
    rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      Nat.Partition.mem_innerDiagram]
    constructor
    · rintro ⟨hD, hH⟩
      have hi : 0 < i := by
        by_contra h0; have : i = 0 := by omega
        subst this; exact hH (YoungDiagram.mem_iff_lt_rowLen.mpr (by
          rw [hrowH, ite_eq_left rfl, ← hr0]; exact YoungDiagram.mem_iff_lt_rowLen.mp hD))
      have hj : 0 < j := by
        by_contra h0; have : j = 0 := by omega
        subst this; have := hc0 ▸ YoungDiagram.mem_iff_lt_colLen.mp hD
        exact hH (YoungDiagram.mem_iff_lt_rowLen.mpr (by
          rw [hrowH, ite_eq_right (by omega), ite_eq_left (by omega)]; omega))
      exact ⟨hi, hj, by simpa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using hD⟩
    · rintro ⟨hi, hj, hD'⟩
      refine ⟨by simpa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] using hD', fun hH ↦ ?_⟩
      rw [YoungDiagram.mem_iff_lt_rowLen, hrowH, ite_eq_right (by omega)] at hH
      split_ifs at hH <;> omega
  have hforce : ∀ {B : YoungDiagram} (T : LRTableau H D B) (i j : ℕ),
      (i, j) ∈ D.cells \ H.cells → T.1 i j = i - 1 := fun {B} T i j hij ↦ by
    obtain ⟨hi_pos, hj_pos, _⟩ := (hmem_sdiff i j).mp hij
    have hupper : ∀ r c, (r, c) ∈ D.cells \ H.cells → T.1 r c ≤ r - 1 := fun r ↦ by
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro c hrc; obtain ⟨hr_pos, _, _⟩ := (hmem_sdiff r c).mp hrc
        have hrc' := hrc
        rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
          YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, not_lt] at hrc'
        refine (T.1.row_weak_of_le (j₁ := c) (j₂ := D.rowLen r - 1) (by omega)
          (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))).trans ?_
        have hsmall : ∀ x ∈ (List.range r).flatMap T.1.rowReadingWord, x < r - 1 := fun x hx ↦ by
          obtain ⟨r', hr', hx⟩ := List.mem_flatMap.mp hx
          obtain ⟨c', hc'H, hc'D, rfl⟩ := T.1.mem_rowReadingWord.mp hx
          have hc' : (r', c') ∈ D.cells \ H.cells := by
            rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
            exact ⟨hc'D, hc'H⟩
          have := ((hmem_sdiff r' c').mp hc').1; have := ih r' (List.mem_range.mp hr') c' hc'
          have := List.mem_range.mp hr'; omega
        by_contra hm; rw [not_le] at hm
        have hpre := List.isLatticeWord_iff.mp T.2.2 _
          (T.1.flatMap_range_append_prefix_readingWord (by omega : H.rowLen r < D.rowLen r))
          (T.1 r (D.rowLen r - 1) - 1)
        rw [Nat.sub_add_cancel (by omega), List.count_append, List.count_append,
          List.count_singleton_self,
          List.count_eq_zero_of_not_mem fun h ↦ (hsmall _ h).not_ge (by omega),
          List.count_eq_zero_of_not_mem fun h ↦ (hsmall _ h).not_ge (by omega),
          List.count_eq_zero_of_not_mem (by simp; omega)] at hpre; omega
    have hlower : ∀ k, 1 ≤ k → (k, j) ∈ D.cells \ H.cells → k - 1 ≤ T.1 k j := fun k ↦ by
      induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro _ hkj; rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact Nat.zero_le _
        · have hprev_D : (k, j) ∈ D :=
            D.up_left_mem (Nat.le_succ k) le_rfl (Finset.mem_sdiff.mp hkj).1
          have hprev : (k, j) ∈ D.cells \ H.cells := (hmem_sdiff k j).mpr ⟨hkpos, hj_pos, by
            rw [Nat.Partition.mem_innerDiagram]
            simpa [Nat.sub_add_cancel hkpos, Nat.sub_add_cancel hj_pos] using hprev_D⟩
          have hcol : T.1 k j < T.1 (k + 1) j :=
            T.1.col_strict (Nat.lt_succ_self k) (Finset.mem_sdiff.mp hprev).2
              (Finset.mem_sdiff.mp hkj).1
          have := ih hkpos hprev; omega
    exact le_antisymm (hupper i j hij) (hlower i hi_pos hij)
  have hcont_of_eq : ∀ (f : ℕ → ℕ → ℕ), (∀ i j, (i, j) ∈ D.cells \ H.cells → f i j = i - 1) →
      ∀ k, ((D.cells \ H.cells).filter fun c ↦ f c.1 c.2 = k).card = I.rowLen k := by
    intro f hf k
    have hfilt : ((D.cells \ H.cells).filter fun c ↦ f c.1 c.2 = k) =
        (Finset.range (I.rowLen k)).map ⟨fun j ↦ (k + 1, j + 1), fun _ _ h ↦ by
          have := (Prod.mk.inj h).2; omega⟩ := by
      ext ⟨i, j⟩; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range]
      refine ⟨fun ⟨hsd, hval⟩ ↦ ?_, fun ⟨j', hj', hpair⟩ ↦ ?_⟩
      · rw [hf i j hsd] at hval; obtain ⟨hi, hj, hI⟩ := (hmem_sdiff i j).mp hsd
        refine ⟨j - 1, YoungDiagram.mem_iff_lt_rowLen.mp (hval ▸ hI), ?_⟩
        change (k + 1, j - 1 + 1) = (i, j); exact Prod.ext (by omega) (by omega)
      · change (k + 1, j' + 1) = (i, j) at hpair; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        have hsd : (k + 1, j' + 1) ∈ D.cells \ H.cells := (hmem_sdiff _ _).mpr
          ⟨by omega, by omega, by simpa [YoungDiagram.mem_iff_lt_rowLen] using hj'⟩
        exact ⟨hsd, by rw [hf _ _ hsd]; omega⟩
    rw [hfilt, Finset.card_map, Finset.card_range]
  constructor
  · intro hβ; rw [hβ]
    let T₀ : SkewSemistandardYoungTableau H D :=
      { entry := fun i j ↦ if (i, j) ∈ D.cells \ H.cells then i - 1 else 0
        le := hH_le_D
        row_weak' := fun {i j₁ j₂} hj h₁ h₂ ↦ by
          have h2 : (i, j₂) ∈ D.cells \ H.cells := by
            rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
            exact ⟨h₂, fun h ↦ h₁ (H.up_left_mem le_rfl hj.le h)⟩
          split_ifs <;> omega
        col_strict' := fun {i₁ i₂ j} hi h₁ h₂ ↦ by
          have h1 : (i₁, j) ∈ D.cells \ H.cells := by
            rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
            exact ⟨D.up_left_mem hi.le le_rfl h₂, h₁⟩
          have h2 : (i₂, j) ∈ D.cells \ H.cells := by
            rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells]
            exact ⟨h₂, fun h ↦ h₁ (H.up_left_mem hi.le le_rfl h)⟩
          rw [ite_eq_left h1, ite_eq_left h2]; have := ((hmem_sdiff i₁ j).mp h1).1; omega
        zeros_inner' := fun h ↦ by rw [ite_eq_right]; simp [Finset.mem_sdiff, h]
        zeros' := fun h ↦ by rw [ite_eq_right]; simp [Finset.mem_sdiff, h] }
    have hT₀_ap (i j : ℕ) : T₀ i j = if (i, j) ∈ D.cells \ H.cells then i - 1 else 0 := rfl
    have hT₀_cont : ⇑T₀.content = I.rowLen := funext fun k ↦ by
      rw [SkewSemistandardYoungTableau.content_apply]
      exact hcont_of_eq (fun i j ↦ T₀ i j) (fun i j h ↦ by rw [hT₀_ap, ite_eq_left h]) k
    have hT₀_lat : T₀.readingWord.IsLatticeWord := by
      rw [SkewSemistandardYoungTableau.isLatticeWord_readingWord_iff]; intro k x
      have hrc (r l : ℕ) : T₀.rowCount r l = if r = l + 1 then I.rowLen l else 0 := by
        rw [SkewSemistandardYoungTableau.rowCount_def]
        have hf : ((Finset.Ico (H.rowLen r) (D.rowLen r)).filter fun j ↦ T₀ r j = l) =
            if r = l + 1 then Finset.Ico (H.rowLen r) (D.rowLen r) else ∅ := by
          split_ifs with hr
          · subst hr; rw [Finset.filter_eq_self]; intro j hj; rw [Finset.mem_Ico] at hj
            have hsd : (l + 1, j) ∈ D.cells \ H.cells := by
              rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
                YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]; omega
            rw [hT₀_ap, ite_eq_left hsd]; omega
          · rw [Finset.filter_eq_empty_iff]; intro j hj; rw [Finset.mem_Ico] at hj
            have hsd : (r, j) ∈ D.cells \ H.cells := by
              rw [Finset.mem_sdiff, YoungDiagram.mem_cells, YoungDiagram.mem_cells,
                YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]; omega
            have := ((hmem_sdiff r j).mp hsd).1; rw [hT₀_ap, ite_eq_left hsd]; omega
        rw [hf]; split_ifs with hr
        · rw [Nat.card_Ico, hr, Nat.Partition.rowLen_innerDiagram, hrowH (l + 1),
            ite_eq_right (by omega)]
          split_ifs with hl
          · rfl
          · have := YoungDiagram.rowLen_eq_zero_of_colLen_le (μ := D) (i := l + 1) (by omega); omega
        · simp
      simp_rw [hrc, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with h1 h2 h2
      · exact I.rowLen_anti k (k + 1) (Nat.le_succ k)
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    have : Unique (LRTableau H D I) :=
      { default := ⟨T₀, hT₀_cont, hT₀_lat⟩
        uniq := fun T ↦ Subtype.ext <| SkewSemistandardYoungTableau.ext fun i j ↦ by
          by_cases hsd : (i, j) ∈ D.cells \ H.cells
          · rw [hforce T i j hsd, hT₀_ap, ite_eq_left hsd]
          · rw [T.1.zeros_of_notMem_sdiff hsd, hT₀_ap, ite_eq_right hsd] }
    exact Nat.card_unique
  · intro hβ
    exact @Nat.card_of_isEmpty _ ⟨fun T ↦ hβ (YoungDiagram.rowLen_injective <| funext fun k ↦ by
      rw [← T.2.1, SkewSemistandardYoungTableau.content_apply]
      exact hcont_of_eq (fun i j ↦ T.1 i j) (hforce T) k)⟩

end SymmetricGroup

