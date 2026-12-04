module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.List.GetD

/-!
# Deletion Shadows, Edit Distance, Levenshtein Equivalence, and Repetition Synchronization

This module develops the foundational combinatorics of adversarial deletions and insertions on
lists (`List α`) and fixed-length words (`Fin n → α`). All results are proved under standard Lean
axioms.

1. **Monotone index embeddings and sublist coordinates
   (`PaperLib.DeletionCode.ofFn_sublist_ofFn_iff`,
   `PaperLib.DeletionCode.strictMono_fin_bounds`)**: characterizes `List.ofFn y <+ List.ofFn x` via
   strictly monotone coordinate maps `g : Fin m → Fin n` and proves the sharp drift bounds
   `i.1 ≤ (g i).1 ≤ i.1 + (n - m)`.
2. **Deletion shadows, confusability, LCS, and insertion–deletion distance
   (`PaperLib.DeletionCode.deletionShadow`, `PaperLib.DeletionCode.AreDeletionConfusable`,
   `PaperLib.DeletionCode.lcsLength`, `PaperLib.DeletionCode.insdelDist`)**: exact attainment of
   longest common subsequence length, identity of indiscernibles, symmetry, triangle inequality,
   and deletion–insertion decomposition `insdelDist x y ≤ k`.
3. **Deletion codes, insertion–deletion codes, and Levenshtein's equivalence
   (`PaperLib.DeletionCode.deletionChannel`, `PaperLib.DeletionCode.IsDeletionCode`,
   `PaperLib.DeletionCode.IsInsdelCode`, `PaperLib.DeletionCode.maxDeletionCodeCard`,
   `PaperLib.DeletionCode.isDeletionCode_iff_isInsdelCode`)**: proves that a block code
   `C : Set (Fin N → α)` corrects `k` adversarial deletions if and only if it corrects every
   combination of adversarial insertions and deletions totaling at most `k`.
4. **Synchronized repetition codes (`PaperLib.DeletionCode.repeatWord`,
   `PaperLib.DeletionCode.decodeRepeatDel`, `PaperLib.DeletionCode.decodeRepeatInsdel`)**: proves
   exact coordinate recovery of embedded `(k + 1)`-fold repetition blocks under `k` deletions and
   strict-majority recovery of `(3k + 1)`-fold repetition blocks under up to `k` deletions and `k`
   insertions.

## Main definitions

- `PaperLib.DeletionCode.deletionShadow`, `PaperLib.DeletionCode.AreDeletionConfusable`:
  `k`-deletion shadows and deletion confusability on lists.
- `PaperLib.DeletionCode.lcsLength`, `PaperLib.DeletionCode.insdelDist`: longest common
  subsequence length and insertion–deletion edit distance on lists.
- `PaperLib.DeletionCode.deletionChannel`, `PaperLib.DeletionCode.IsDeletionCode`,
  `PaperLib.DeletionCode.IsInsdelCode`, `PaperLib.DeletionCode.maxDeletionCodeCard`:
  fixed-length deletion channels, deletion and insertion–deletion codes, and extremal binary
  deletion code cardinality.
- `PaperLib.DeletionCode.repeatWord`, `PaperLib.DeletionCode.decodeRepeatDel`,
  `PaperLib.DeletionCode.decodeRepeatInsdel`: symbol-by-symbol repetition encoding and decoders
  against adversarial deletions and insertions.

## Main results

- `PaperLib.DeletionCode.ofFn_sublist_ofFn_iff`, `PaperLib.DeletionCode.strictMono_fin_bounds`
- `PaperLib.DeletionCode.insdelDist_eq_zero_iff`, `PaperLib.DeletionCode.insdelDist_triangle`,
  `PaperLib.DeletionCode.insdelDist_le_iff_exists_sublist`
- `PaperLib.DeletionCode.isDeletionCode_iff_lcsLength_add_lt`,
  `PaperLib.DeletionCode.isDeletionCode_iff_isInsdelCode`
- `PaperLib.DeletionCode.decodeRepeatDel_eq`, `PaperLib.DeletionCode.decodeRepeatInsdel_eq`

## References

- V. I. Levenshtein, *Binary codes capable of correcting deletions, insertions, and reversals*,
  Doklady Akademii Nauk SSSR 163 (1965), 845–848 (English translation: Soviet Physics Doklady 10
  (1966), 707–710), Zbl 0149.15905.
- V. Guruswami and R. Li, *Polynomial Time Decodable Codes for the Binary Deletion Channel*,
  IEEE Transactions on Information Theory 65 (2019), 2171–2178, doi:10.1109/tit.2018.2876861.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3.
- W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, ISBN 978-0-521-78280-7.
-/

public section

open Finset Function
open scoped List

namespace PaperLib.DeletionCode

section SublistCoordinates

variable {α : Type*}

private lemma strictMono_val_lb {m n : ℕ} {g : Fin m → Fin n} (hg : StrictMono g) :
    ∀ i : Fin m, i.1 ≤ (g i).1 := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hprev := ih (Nat.lt_of_succ_lt hk)
    have hstep : (g ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (g ⟨k + 1, hk⟩).1 :=
      hg (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin m) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
    dsimp only at hprev hstep ⊢; omega

private lemma strictMono_val_ub {m n : ℕ} {g : Fin m → Fin n} (hg : StrictMono g) :
    ∀ i : Fin m, (g i).1 + (m - 1 - i.1) ≤ n - 1 := by
  intro ⟨i, hi⟩
  suffices ∀ d : ℕ, ∀ (j : ℕ) (hj : j < m), d = m - 1 - j → (g ⟨j, hj⟩).1 + d ≤ n - 1 from
    this (m - 1 - i) i hi rfl
  intro d
  induction d with
  | zero =>
    intro j hj _
    have := (g ⟨j, hj⟩).isLt
    omega
  | succ d ih =>
    intro j hj hd
    have hj1 : j + 1 < m := by omega
    have hnext := ih (j + 1) hj1 (by omega)
    have hlt : (g ⟨j, hj⟩).1 < (g ⟨j + 1, hj1⟩).1 :=
      hg (show (⟨j, hj⟩ : Fin m) < ⟨j + 1, hj1⟩ from Nat.lt_succ_self j)
    omega

/-- For any strictly monotone map `g : Fin m → Fin n`, each index `i : Fin m` satisfies
`i.1 ≤ (g i).1` and `(g i).1 ≤ i.1 + (n - m)`. -/
theorem strictMono_fin_bounds {m n : ℕ} {g : Fin m → Fin n} (hg : StrictMono g) (i : Fin m) :
    i.1 ≤ (g i).1 ∧ (g i).1 ≤ i.1 + (n - m) := by
  have hlb := strictMono_val_lb hg i
  have hub := strictMono_val_ub hg i
  have hm_le_n : m ≤ n := by
    have h0 := strictMono_val_lb hg
    by_cases hm0 : m = 0
    · omega
    · have hlast := (g ⟨m - 1, by omega⟩).isLt
      have := h0 ⟨m - 1, by omega⟩
      omega
  have := i.isLt
  omega

private lemma sublist_to_strictMono : ∀ {l₁ l₂ : List α}, l₁ <+ l₂ →
    ∃ g : Fin l₁.length → Fin l₂.length, StrictMono g ∧
      ∀ i : Fin l₁.length, l₂[g i] = l₁[i]
  | _, _, .slnil => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | l₁, _ :: l₂, .cons _ h => by
      obtain ⟨g, hg_mono, hg_eq⟩ := sublist_to_strictMono h
      refine ⟨fun i ↦ (g i).succ, fun i j hij ↦ Fin.succ_lt_succ_iff.mpr (hg_mono hij),
        fun i ↦ ?_⟩
      simpa using hg_eq i
  | _ :: l₁, _ :: l₂, .cons_cons _ h => by
      obtain ⟨g, hg_mono, hg_eq⟩ := sublist_to_strictMono h
      let g' : Fin (l₁.length + 1) → Fin (l₂.length + 1) :=
        Fin.cases 0 (fun i ↦ (g i).succ)
      refine ⟨g', fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · revert hij
        refine Fin.cases ?_ (fun i' ↦ ?_) i
        · refine Fin.cases (fun hlt ↦ (lt_irrefl _ hlt).elim)
            (fun j' _ ↦ by simp [g']) j
        · refine Fin.cases (fun hlt ↦ (Nat.not_lt_zero _ hlt).elim)
            (fun j' hlt ↦ ?_) j
          simp only [g', Fin.cases_succ, Fin.succ_lt_succ_iff] at hlt ⊢
          exact hg_mono hlt
      · refine Fin.cases (by simp [g']) (fun i' ↦ ?_) i
        simpa [g'] using hg_eq i'

private lemma strictMono_to_ofFn_sublist : ∀ {m n : ℕ} {y : Fin m → α} {x : Fin n → α}
    (g : Fin m → Fin n), StrictMono g → (∀ i : Fin m, x (g i) = y i) →
    List.ofFn y <+ List.ofFn x
  | 0, _, _, _, _, _, _ => by simp
  | m + 1, 0, _, _, g, _, _ => (g 0).elim0
  | m + 1, n + 1, y, x, g, hg, heq => by
      rw [List.ofFn_succ (f := x)]
      by_cases h0 : g 0 = 0
      · rw [List.ofFn_succ (f := y), ← heq 0, h0]
        refine List.Sublist.cons_cons _ ?_
        have hg_pos : ∀ i : Fin m, 0 < (g i.succ).1 := fun i ↦ by
          have hlt : g 0 < g i.succ := hg (Fin.succ_pos i)
          rw [h0] at hlt; exact hlt
        let g' : Fin m → Fin n := fun i ↦ ⟨(g i.succ).1 - 1, by
          have := (g i.succ).isLt; have := hg_pos i; omega⟩
        have hg'_succ : ∀ i : Fin m, (g' i).succ = g i.succ := fun i ↦ by
          ext; dsimp [g']; have := hg_pos i; omega
        refine strictMono_to_ofFn_sublist g' (fun i j hij ↦ ?_) (fun i ↦ ?_)
        · have hlt : (g i.succ).1 < (g j.succ).1 := hg (Fin.succ_lt_succ_iff.mpr hij)
          have := hg_pos i; have := hg_pos j
          change (g i.succ).1 - 1 < (g j.succ).1 - 1; omega
        · rw [hg'_succ i]; exact heq i.succ
      · have hg_pos : ∀ i : Fin (m + 1), 0 < (g i).1 := fun i ↦ by
          have hle : (g 0).1 ≤ (g i).1 :=
            if hi : i = 0 then hi ▸ le_rfl else (hg (Fin.pos_of_ne_zero hi)).le
          have h0_ne : (g 0).1 ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
          omega
        let g' : Fin (m + 1) → Fin n := fun i ↦ ⟨(g i).1 - 1, by
          have := (g i).isLt; have := hg_pos i; omega⟩
        have hg'_succ : ∀ i : Fin (m + 1), (g' i).succ = g i := fun i ↦ by
          ext; dsimp [g']; have := hg_pos i; omega
        refine List.Sublist.cons _ (strictMono_to_ofFn_sublist g' (fun i j hij ↦ ?_) (fun i ↦ ?_))
        · have hlt : (g i).1 < (g j).1 := hg hij
          have := hg_pos i; have := hg_pos j
          change (g i).1 - 1 < (g j).1 - 1; omega
        · rw [hg'_succ i]; exact heq i

/-- `List.ofFn y` is a sublist of `List.ofFn x` if and only if there exists a strictly monotone
index embedding `g : Fin m → Fin n` such that `x (g i) = y i` for all `i : Fin m`. -/
theorem ofFn_sublist_ofFn_iff {m n : ℕ} {y : Fin m → α} {x : Fin n → α} :
    List.ofFn y <+ List.ofFn x ↔ ∃ g : Fin m →
      Fin n, StrictMono g ∧ ∀ i : Fin m, x (g i) = y i := by
  constructor
  · intro h
    obtain ⟨g, hg_mono, hg_eq⟩ := sublist_to_strictMono h
    let g' : Fin m → Fin n := fun i ↦
      Fin.cast (List.length_ofFn (f := x)) (g (Fin.cast (List.length_ofFn (f := y)).symm i))
    refine ⟨g', fun i j hij ↦ hg_mono hij, fun i ↦ ?_⟩
    have he := hg_eq (Fin.cast (List.length_ofFn (f := y)).symm i)
    simp only [Fin.getElem_fin, List.getElem_ofFn] at he
    have hx : g' i = ⟨(g (Fin.cast (List.length_ofFn (f := y)).symm i)).1,
        (g _).isLt.trans_eq (List.length_ofFn (f := x))⟩ := by ext; simp [g']
    have hy : (⟨(Fin.cast (List.length_ofFn (f := y)).symm i).1, i.isLt⟩ : Fin m) = i := by
      ext; simp
    rw [hx, he, hy]
  · rintro ⟨g, hg_mono, hg_eq⟩
    exact strictMono_to_ofFn_sublist g hg_mono hg_eq

end SublistCoordinates

section DeletionAndInsdelMetric

variable {α : Type*}

/-- The `k`-deletion shadow `σ_k(x)` of a list `x : List α`: the set of all sublists of `x` of
length `x.length - k`. -/
def deletionShadow (k : ℕ) (x : List α) : Set (List α) :=
  {y : List α | y <+ x ∧ y.length = x.length - k}

/-- Definitional unfolding of `PaperLib.DeletionCode.deletionShadow`. -/
lemma deletionShadow_def (k : ℕ) (x : List α) :
    deletionShadow k x = {y : List α | y <+ x ∧ y.length = x.length - k} := by rfl

/-- Membership characterization for `PaperLib.DeletionCode.deletionShadow`. -/
@[grind =]
theorem mem_deletionShadow_iff {k : ℕ} {x y : List α} :
    y ∈ deletionShadow k x ↔ y <+ x ∧ y.length = x.length - k := by rfl

/-- Every list has a nonempty `k`-deletion shadow (witnessed by `x.take (x.length - k)`). -/
theorem deletionShadow_nonempty (k : ℕ) (x : List α) : (deletionShadow k x).Nonempty :=
  ⟨x.take (x.length - k), List.take_sublist _ _, by simp⟩

/-- Two lists `x₁, x₂` are `k`-deletion-confusable if their `k`-deletion shadows overlap. -/
def AreDeletionConfusable (k : ℕ) (x₁ x₂ : List α) : Prop :=
  (deletionShadow k x₁ ∩ deletionShadow k x₂).Nonempty

/-- Definitional unfolding of `PaperLib.DeletionCode.AreDeletionConfusable`. -/
lemma areDeletionConfusable_def (k : ℕ) (x₁ x₂ : List α) :
    AreDeletionConfusable k x₁ x₂ = (deletionShadow k x₁ ∩ deletionShadow k x₂).Nonempty := by rfl

/-- Symmetry of `PaperLib.DeletionCode.AreDeletionConfusable`. -/
theorem AreDeletionConfusable.symm {k : ℕ} {x₁ x₂ : List α}
    (h : AreDeletionConfusable k x₁ x₂) : AreDeletionConfusable k x₂ x₁ := by
  rwa [areDeletionConfusable_def, Set.inter_comm]

/-- The longest common subsequence length `lcsLength x₁ x₂` of two lists `x₁, x₂ : List α`. -/
noncomputable def lcsLength (x₁ x₂ : List α) : ℕ :=
  sSup {m : ℕ | ∃ z : List α, z <+ x₁ ∧ z <+ x₂ ∧ z.length = m}

/-- Definitional unfolding of `PaperLib.DeletionCode.lcsLength`. -/
lemma lcsLength_def (x₁ x₂ : List α) :
    lcsLength x₁ x₂ = sSup {m : ℕ | ∃ z : List α, z <+ x₁ ∧ z <+ x₂ ∧ z.length = m} := by rfl

private lemma common_sublist_lengths_bdd_and_nonempty (x₁ x₂ : List α) :
    {m : ℕ | ∃ z : List α, z <+ x₁ ∧ z <+ x₂ ∧ z.length = m}.Nonempty ∧
      BddAbove {m : ℕ | ∃ z : List α, z <+ x₁ ∧ z <+ x₂ ∧ z.length = m} :=
  ⟨⟨0, [], List.nil_sublist _, List.nil_sublist _, rfl⟩,
    ⟨min x₁.length x₂.length, fun _ ⟨_, hz₁, hz₂, hm⟩ ↦
      hm ▸ le_min hz₁.length_le hz₂.length_le⟩⟩

/-- Exact attainment of `PaperLib.DeletionCode.lcsLength`: there exists a common sublist of `x₁`
and `x₂` of length `lcsLength x₁ x₂`. -/
theorem exists_sublist_length_eq_lcsLength (x₁ x₂ : List α) :
    ∃ z : List α, z <+ x₁ ∧ z <+ x₂ ∧ z.length = lcsLength x₁ x₂ := by
  obtain ⟨hne, hbdd⟩ := common_sublist_lengths_bdd_and_nonempty x₁ x₂
  rw [lcsLength_def]
  exact Nat.sSup_mem hne hbdd

/-- Any common sublist of `x₁` and `x₂` has length at most `lcsLength x₁ x₂`. -/
theorem length_le_lcsLength_of_sublist {z x₁ x₂ : List α} (hz₁ : z <+ x₁) (hz₂ : z <+ x₂) :
    z.length ≤ lcsLength x₁ x₂ := by
  rw [lcsLength_def]
  exact le_csSup (common_sublist_lengths_bdd_and_nonempty x₁ x₂).2 ⟨z, hz₁, hz₂, rfl⟩

/-- `m ≤ lcsLength x₁ x₂` if and only if `x₁` and `x₂` share a common sublist of length `m`. -/
theorem le_lcsLength_iff {x₁ x₂ : List α} {m : ℕ} :
    m ≤ lcsLength x₁ x₂ ↔ ∃ z : List α, z <+ x₁ ∧ z <+ x₂ ∧ z.length = m := by
  constructor
  · intro hm
    obtain ⟨z, hz₁, hz₂, hlen⟩ := exists_sublist_length_eq_lcsLength x₁ x₂
    exact ⟨z.take m, (List.take_sublist m z).trans hz₁, (List.take_sublist m z).trans hz₂,
      by rw [List.length_take, hlen, min_eq_left hm]⟩
  · rintro ⟨z, hz₁, hz₂, rfl⟩
    exact length_le_lcsLength_of_sublist hz₁ hz₂

/-- Upper bound `lcsLength x₁ x₂ ≤ min x₁.length x₂.length`. -/
theorem lcsLength_le_min (x₁ x₂ : List α) : lcsLength x₁ x₂ ≤ min x₁.length x₂.length := by
  obtain ⟨z, hz₁, hz₂, hlen⟩ := exists_sublist_length_eq_lcsLength x₁ x₂
  exact hlen ▸ le_min hz₁.length_le hz₂.length_le

/-- Symmetry of `PaperLib.DeletionCode.lcsLength`. -/
theorem lcsLength_comm (x₁ x₂ : List α) : lcsLength x₁ x₂ = lcsLength x₂ x₁ := by
  apply le_antisymm
  · obtain ⟨z, hz₁, hz₂, hlen⟩ := exists_sublist_length_eq_lcsLength x₁ x₂
    exact hlen ▸ length_le_lcsLength_of_sublist hz₂ hz₁
  · obtain ⟨z, hz₂, hz₁, hlen⟩ := exists_sublist_length_eq_lcsLength x₂ x₁
    exact hlen ▸ length_le_lcsLength_of_sublist hz₁ hz₂

/-- Self-LCS identity `lcsLength x x = x.length`. -/
@[simp]
theorem lcsLength_self (x : List α) : lcsLength x x = x.length :=
  le_antisymm ((lcsLength_le_min x x).trans (min_le_left _ _))
    (length_le_lcsLength_of_sublist (List.Sublist.refl x) (List.Sublist.refl x))

/-- For equal-length lists `x₁, x₂` of length `n`, `x₁` and `x₂` are `k`-deletion-confusable if
and only if `n - k ≤ lcsLength x₁ x₂`. -/
theorem areDeletionConfusable_iff_le_lcsLength {x₁ x₂ : List α} {n k : ℕ}
    (hx₁ : x₁.length = n) (hx₂ : x₂.length = n) :
    AreDeletionConfusable k x₁ x₂ ↔ n - k ≤ lcsLength x₁ x₂ := by
  rw [areDeletionConfusable_def, le_lcsLength_iff]
  constructor
  · rintro ⟨z, ⟨hz₁, hlen₁⟩, ⟨hz₂, _⟩⟩
    exact ⟨z, hz₁, hz₂, hx₁ ▸ hlen₁⟩
  · rintro ⟨z, hz₁, hz₂, hlen⟩
    exact ⟨z, ⟨hz₁, by omega⟩, ⟨hz₂, by omega⟩⟩

/-- The insertion–deletion edit distance `insdelDist x₁ x₂ = |x₁| + |x₂| - 2 * lcsLength x₁ x₂`. -/
noncomputable def insdelDist (x₁ x₂ : List α) : ℕ :=
  x₁.length + x₂.length - 2 * lcsLength x₁ x₂

/-- Definitional unfolding of `PaperLib.DeletionCode.insdelDist`. -/
lemma insdelDist_def (x₁ x₂ : List α) :
    insdelDist x₁ x₂ = x₁.length + x₂.length - 2 * lcsLength x₁ x₂ := by rfl

/-- Self-distance vanishes: `insdelDist x x = 0`. -/
@[simp]
theorem insdelDist_self (x : List α) : insdelDist x x = 0 := by
  rw [insdelDist_def, lcsLength_self]; omega

/-- Symmetry of `PaperLib.DeletionCode.insdelDist`. -/
theorem insdelDist_comm (x₁ x₂ : List α) : insdelDist x₁ x₂ = insdelDist x₂ x₁ := by
  rw [insdelDist_def, insdelDist_def, add_comm x₁.length, lcsLength_comm]

/-- `insdelDist x₁ x₂ = 0` if and only if `x₁ = x₂`. -/
@[simp]
theorem insdelDist_eq_zero_iff {x₁ x₂ : List α} : insdelDist x₁ x₂ = 0 ↔ x₁ = x₂ := by
  constructor
  · intro h0
    have hmin := lcsLength_le_min x₁ x₂
    rw [insdelDist_def] at h0
    obtain ⟨z, hz₁, hz₂, hlen⟩ := exists_sublist_length_eq_lcsLength x₁ x₂
    have h1 : z.length = x₁.length := by omega
    have h2 : z.length = x₂.length := by omega
    exact (hz₁.eq_of_length h1).symm.trans (hz₂.eq_of_length h2)
  · rintro rfl; exact insdelDist_self x₁

private lemma common_sublist_inter_length_lb {x y z u₁ u₂ : List α}
    (hu₁x : u₁ <+ x) (hu₁y : u₁ <+ y) (hu₂y : u₂ <+ y) (hu₂z : u₂ <+ z) :
    ∃ w : List α, w <+ x ∧ w <+ z ∧ u₁.length + u₂.length ≤ y.length + w.length := by
  classical
  let m₁ := u₁.length
  let m₂ := u₂.length
  let L := y.length
  obtain ⟨f₁, hf₁_mono, hf₁_eq⟩ := sublist_to_strictMono hu₁x
  obtain ⟨g₁, hg₁_mono, hg₁_eq⟩ := sublist_to_strictMono hu₁y
  obtain ⟨g₂, hg₂_mono, hg₂_eq⟩ := sublist_to_strictMono hu₂y
  obtain ⟨f₂, hf₂_mono, hf₂_eq⟩ := sublist_to_strictMono hu₂z
  let S₁ : Finset (Fin L) := Finset.univ.image g₁
  let S₂ : Finset (Fin L) := Finset.univ.image g₂
  let I : Finset (Fin L) := S₁ ∩ S₂
  have hS₁_card : S₁.card = m₁ := by
    rw [Finset.card_image_of_injective _ hg₁_mono.injective, Finset.card_fin]
  have hS₂_card : S₂.card = m₂ := by
    rw [Finset.card_image_of_injective _ hg₂_mono.injective, Finset.card_fin]
  have hcard_lb : m₁ + m₂ ≤ L + I.card := by
    have hu := Finset.card_union_add_card_inter S₁ S₂
    have hub : (S₁ ∪ S₂).card ≤ L := (Finset.card_le_univ _).trans_eq (Fintype.card_fin L)
    dsimp only [I] at *
    omega
  let r := I.card
  let emb : Fin r ↪o Fin L := I.orderEmbOfFin rfl
  let w : List α := List.ofFn fun t : Fin r ↦ y[emb t]
  have hw_len : w.length = r := List.length_ofFn
  have hex₁ : ∀ t : Fin r, ∃ i : Fin m₁, g₁ i = emb t := fun t ↦ by
    have hmem : emb t ∈ S₁ := (Finset.mem_inter.mp (I.orderEmbOfFin_mem rfl t)).1
    exact Finset.mem_image.mp hmem |>.imp fun _ h ↦ h.2
  choose p₁ hp₁ using hex₁
  have hp₁_mono : StrictMono p₁ := fun a b hab ↦ by
    by_contra! hge
    have hle : g₁ (p₁ b) ≤ g₁ (p₁ a) := hg₁_mono.monotone hge
    rw [hp₁ b, hp₁ a] at hle
    exact not_lt_of_ge hle (emb.strictMono hab)
  have hex₂ : ∀ t : Fin r, ∃ j : Fin m₂, g₂ j = emb t := fun t ↦ by
    have hmem : emb t ∈ S₂ := (Finset.mem_inter.mp (I.orderEmbOfFin_mem rfl t)).2
    exact Finset.mem_image.mp hmem |>.imp fun _ h ↦ h.2
  choose p₂ hp₂ using hex₂
  have hp₂_mono : StrictMono p₂ := fun a b hab ↦ by
    by_contra! hge
    have hle : g₂ (p₂ b) ≤ g₂ (p₂ a) := hg₂_mono.monotone hge
    rw [hp₂ b, hp₂ a] at hle
    exact not_lt_of_ge hle (emb.strictMono hab)
  have hwx : w <+ x := by
    have hx_ofFn : List.ofFn (fun i : Fin x.length ↦ x[i]) = x := List.ofFn_getElem
    rw [← hx_ofFn]
    refine strictMono_to_ofFn_sublist (fun t ↦ f₁ (p₁ t)) (hf₁_mono.comp hp₁_mono) fun t ↦ ?_
    change x[f₁ (p₁ t)] = y[emb t]
    rw [hf₁_eq (p₁ t), ← hg₁_eq (p₁ t)]
    simp [hp₁ t]
  have hwz : w <+ z := by
    have hz_ofFn : List.ofFn (fun i : Fin z.length ↦ z[i]) = z := List.ofFn_getElem
    rw [← hz_ofFn]
    refine strictMono_to_ofFn_sublist (fun t ↦ f₂ (p₂ t)) (hf₂_mono.comp hp₂_mono) fun t ↦ ?_
    change z[f₂ (p₂ t)] = y[emb t]
    rw [hf₂_eq (p₂ t), ← hg₂_eq (p₂ t)]
    simp [hp₂ t]
  exact ⟨w, hwx, hwz, by omega⟩

/-- Triangle inequality for the insertion–deletion edit metric
`PaperLib.DeletionCode.insdelDist`. -/
theorem insdelDist_triangle (x y z : List α) :
    insdelDist x z ≤ insdelDist x y + insdelDist y z := by
  obtain ⟨u₁, hu₁x, hu₁y, hlen₁⟩ := exists_sublist_length_eq_lcsLength x y
  obtain ⟨u₂, hu₂y, hu₂z, hlen₂⟩ := exists_sublist_length_eq_lcsLength y z
  obtain ⟨w, hwx, hwz, hlb⟩ := common_sublist_inter_length_lb hu₁x hu₁y hu₂y hu₂z
  have hw_le : w.length ≤ lcsLength x z := length_le_lcsLength_of_sublist hwx hwz
  have := lcsLength_le_min x y
  have := lcsLength_le_min y z
  have := lcsLength_le_min x z
  rw [insdelDist_def, insdelDist_def, insdelDist_def]
  omega

/-- `insdelDist x y ≤ k` if and only if there exist deletion count `a` and insertion count `b` with
`a + b ≤ k` and a common sublist `u` of `x` and `y` of length `x.length - a = y.length - b`
(`a ≤ x.length`, `b ≤ y.length`). -/
theorem insdelDist_le_iff_exists_sublist {x y : List α} {k : ℕ} :
    insdelDist x y ≤ k ↔
      ∃ (a b : ℕ) (u : List α), a ≤ x.length ∧ b ≤ y.length ∧ a + b ≤ k ∧
        u <+ x ∧ u <+ y ∧ u.length = x.length - a ∧ u.length = y.length - b := by
  constructor
  · intro hk
    obtain ⟨u, hux, huy, hlen⟩ := exists_sublist_length_eq_lcsLength x y
    have := lcsLength_le_min x y
    rw [insdelDist_def] at hk
    refine ⟨x.length - u.length, y.length - u.length, u, by omega, by omega, by omega,
      hux, huy, by omega, by omega⟩
  · rintro ⟨a, b, u, ha, hb, hab, hux, huy, h1, h2⟩
    have hu_le : u.length ≤ lcsLength x y := length_le_lcsLength_of_sublist hux huy
    have := lcsLength_le_min x y
    rw [insdelDist_def]
    omega

end DeletionAndInsdelMetric

section CodesAndEquivalence

variable {α : Type*}

/-- The `k`-deletion channel `deletionChannel k x` on a length-`n` word `x : Fin n → α`, consisting
of all length-`(n - k)` words `y` whose list representation is a sublist of `List.ofFn x`. -/
def deletionChannel (k : ℕ) {n : ℕ} (x : Fin n → α) : Set (Fin (n - k) → α) :=
  {y : Fin (n - k) → α | List.Sublist (List.ofFn y) (List.ofFn x)}

/-- Definitional unfolding of `PaperLib.DeletionCode.deletionChannel`. -/
lemma deletionChannel_def (k : ℕ) {n : ℕ} (x : Fin n → α) :
    deletionChannel k x = {y : Fin (n - k) → α | List.Sublist (List.ofFn y) (List.ofFn x)} := by
  rfl

/-- Membership characterization for `PaperLib.DeletionCode.deletionChannel`. -/
@[simp, grind =]
theorem mem_deletionChannel_iff {k n : ℕ} {x : Fin n → α} {y : Fin (n - k) → α} :
    y ∈ deletionChannel k x ↔ List.Sublist (List.ofFn y) (List.ofFn x) := by rfl

/-- Every word `x : Fin n → α` has at least one output in `deletionChannel k x`. -/
theorem deletionChannel_nonempty (k : ℕ) {n : ℕ} (x : Fin n → α) :
    (deletionChannel k x).Nonempty := by
  refine ⟨fun i ↦ x ⟨i.1, by omega⟩, ?_⟩
  rw [mem_deletionChannel_iff, ofFn_sublist_ofFn_iff]
  exact ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j hij ↦ hij, fun _ ↦ rfl⟩

/-- A subset `C : Set (Fin N → α)` is a `k`-deletion code if distinct codewords in `C` have
disjoint `k`-deletion channel outputs. -/
def IsDeletionCode (k : ℕ) {N : ℕ} (C : Set (Fin N → α)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → Disjoint (deletionChannel k c₁) (deletionChannel k c₂)

/-- Definitional unfolding of `PaperLib.DeletionCode.IsDeletionCode`. -/
lemma isDeletionCode_def (k : ℕ) {N : ℕ} (C : Set (Fin N → α)) :
    IsDeletionCode k C =
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → Disjoint (deletionChannel k c₁) (deletionChannel k c₂) := by
  rfl

/-- LCS characterization of `PaperLib.DeletionCode.IsDeletionCode`: distinct codewords `c₁ ≠ c₂`
in `C` satisfy `lcsLength (List.ofFn c₁) (List.ofFn c₂) + k < N`. -/
theorem isDeletionCode_iff_lcsLength_add_lt {k N : ℕ} (C : Set (Fin N → α)) :
    IsDeletionCode k C ↔
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → lcsLength (List.ofFn c₁) (List.ofFn c₂) + k < N := by
  rw [isDeletionCode_def]
  refine forall₄_congr fun c₁ _ c₂ _ ↦ imp_congr_right fun _ ↦ ?_
  rw [Set.disjoint_left]
  constructor
  · intro hdisj
    by_contra! hle
    have hm : N - k ≤ lcsLength (List.ofFn c₁) (List.ofFn c₂) := by omega
    obtain ⟨z, hz₁, hz₂, hlen⟩ := le_lcsLength_iff.mp hm
    let y : Fin (N - k) → α := fun i ↦ z[i.1]'(by omega)
    have hyz : List.ofFn y = z := List.ext_getElem (by simp [hlen]) (fun i _ _ ↦ by simp [y])
    exact hdisj (mem_deletionChannel_iff.mpr (hyz.symm ▸ hz₁))
      (mem_deletionChannel_iff.mpr (hyz.symm ▸ hz₂))
  · intro hlt y hy₁ hy₂
    have hle := length_le_lcsLength_of_sublist
      (mem_deletionChannel_iff.mp hy₁) (mem_deletionChannel_iff.mp hy₂)
    rw [List.length_ofFn] at hle
    omega

/-- A subset `C : Set (Fin N → α)` is a `k`-insertion–deletion code if no variable-length list
`w : List α` lies within insertion–deletion edit distance `≤ k` of two distinct codewords in `C`. -/
def IsInsdelCode (k : ℕ) {N : ℕ} (C : Set (Fin N → α)) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∀ w : List α,
    ¬ (insdelDist (List.ofFn c₁) w ≤ k ∧ insdelDist (List.ofFn c₂) w ≤ k)

/-- Definitional unfolding of `PaperLib.DeletionCode.IsInsdelCode`. -/
lemma isInsdelCode_def (k : ℕ) {N : ℕ} (C : Set (Fin N → α)) :
    IsInsdelCode k C =
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ∀ w : List α,
        ¬ (insdelDist (List.ofFn c₁) w ≤ k ∧ insdelDist (List.ofFn c₂) w ≤ k) := by rfl

/-- Levenshtein's Insertion–Deletion Equivalence Theorem (1966): a length-`N` code
`C : Set (Fin N → α)` corrects `k` adversarial deletions if and only if it corrects every
combination of adversarial insertions and deletions totaling at most `k`. -/
theorem isDeletionCode_iff_isInsdelCode {k N : ℕ} (C : Set (Fin N → α)) :
    IsDeletionCode k C ↔ IsInsdelCode k C := by
  rw [isDeletionCode_iff_lcsLength_add_lt, isInsdelCode_def]
  refine forall₄_congr fun c₁ _ c₂ _ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hlt w ⟨hd₁, hd₂⟩
    have htri := insdelDist_triangle (List.ofFn c₁) w (List.ofFn c₂)
    have hmin := lcsLength_le_min (List.ofFn c₁) (List.ofFn c₂)
    rw [insdelDist_comm (List.ofFn c₂) w] at hd₂
    rw [insdelDist_def] at htri
    simp only [List.length_ofFn, min_self] at htri hmin
    omega
  · intro hall
    by_contra! hge
    by_cases hkN : N ≤ k
    · refine hall [] ⟨?_, ?_⟩
      · have hmin := lcsLength_le_min (List.ofFn c₁) []
        rw [insdelDist_def]; simp only [List.length_ofFn, List.length_nil] at hmin ⊢; omega
      · have hmin := lcsLength_le_min (List.ofFn c₂) []
        rw [insdelDist_def]; simp only [List.length_ofFn, List.length_nil] at hmin ⊢; omega
    · have hm : N - k ≤ lcsLength (List.ofFn c₁) (List.ofFn c₂) := by omega
      obtain ⟨z, hz₁, hz₂, hlen⟩ := le_lcsLength_iff.mp hm
      have hd₁ : insdelDist (List.ofFn c₁) z ≤ k := by
        have hle := length_le_lcsLength_of_sublist hz₁ (List.Sublist.refl z)
        have hmin := lcsLength_le_min (List.ofFn c₁) z
        rw [insdelDist_def, List.length_ofFn]; omega
      have hd₂ : insdelDist (List.ofFn c₂) z ≤ k := by
        have hle := length_le_lcsLength_of_sublist hz₂ (List.Sublist.refl z)
        have hmin := lcsLength_le_min (List.ofFn c₂) z
        rw [insdelDist_def, List.length_ofFn]; omega
      exact hall z ⟨hd₁, hd₂⟩

/-- Maximum cardinality `del(N, k)` of a binary `k`-deletion code of block length `N`. -/
noncomputable def maxDeletionCodeCard (N k : ℕ) : ℕ :=
  sSup {M : ℕ | ∃ C : Set (Fin N → Bool), IsDeletionCode k C ∧ C.ncard = M}

/-- Definitional unfolding of `PaperLib.DeletionCode.maxDeletionCodeCard`. -/
lemma maxDeletionCodeCard_def (N k : ℕ) :
    maxDeletionCodeCard N k =
      sSup {M : ℕ | ∃ C : Set (Fin N → Bool), IsDeletionCode k C ∧ C.ncard = M} := by rfl

end CodesAndEquivalence

section RepetitionSynchronization

variable {α : Type*}

/-- The `c`-fold symbol-by-symbol repetition `repeatWord c z : List α` of a word `z : Fin m → α`,
repeating each symbol `z j` `c` times consecutively (total length `m * c`). -/
def repeatWord (c : ℕ) {m : ℕ} (z : Fin m → α) : List α :=
  if hc : 0 < c then
    List.ofFn fun q : Fin (m * c) ↦ z ⟨q.1 / c, (Nat.div_lt_iff_lt_mul hc).mpr q.isLt⟩
  else []

/-- Definitional unfolding of `PaperLib.DeletionCode.repeatWord`. -/
lemma repeatWord_def (c : ℕ) {m : ℕ} (z : Fin m → α) :
    repeatWord c z =
      if hc : 0 < c then
        List.ofFn fun q : Fin (m * c) ↦ z ⟨q.1 / c, (Nat.div_lt_iff_lt_mul hc).mpr q.isLt⟩
      else [] := by rfl

/-- Exact length `(repeatWord c z).length = m * c`. -/
@[simp]
theorem length_repeatWord (c : ℕ) {m : ℕ} (z : Fin m → α) :
    (repeatWord c z).length = m * c := by
  by_cases hc : 0 < c
  · simp [repeatWord, hc]
  · have hc0 : c = 0 := by omega
    subst hc0; simp [repeatWord]

/-- Indexing into `repeatWord c z` (`0 < c`) at position `q < m * c` yields `z ⟨q / c, _⟩`. -/
theorem getElem_repeatWord {c m : ℕ} (hc : 0 < c) (z : Fin m → α) (q : ℕ) (hq : q < m * c) :
    (repeatWord c z)[q]'(by simpa using hq) =
      z ⟨q / c, (Nat.div_lt_iff_lt_mul hc).mpr hq⟩ := by
  simp [repeatWord, hc]

/-- Decoding an embedded `(k + 1)`-fold repetition block `repeatWord (k + 1) z` starting at offset
`a` inside `X = A ++ repeatWord (k + 1) z ++ B` from any word `X'` obtained by deleting `d ≤ k`
symbols: reads `X'` at indices `a + j * (k + 1)`. -/
def decodeRepeatDel [Inhabited α] (k a m : ℕ) (X' : List α) : Fin m → α :=
  fun j ↦ X'.getD (a + j.1 * (k + 1)) default

/-- Definitional unfolding of `PaperLib.DeletionCode.decodeRepeatDel`. -/
lemma decodeRepeatDel_def [Inhabited α] (k a m : ℕ) (X' : List α) :
    decodeRepeatDel k a m X' = fun j ↦ X'.getD (a + j.1 * (k + 1)) default := by rfl

/-- Exact recovery of an embedded `(k + 1)`-fold repetition block under at most `k` deletions
anywhere in the surrounding codeword `A ++ repeatWord (k + 1) z ++ B`. -/
theorem decodeRepeatDel_eq [Inhabited α] {k m : ℕ} (A B : List α) (z : Fin m → α)
    {X' : List α} (hsub : List.Sublist X' (A ++ repeatWord (k + 1) z ++ B))
    (hlen : A.length + m * (k + 1) + B.length - k ≤ X'.length) :
    decodeRepeatDel k A.length m X' = z := by
  let X := A ++ repeatWord (k + 1) z ++ B
  have hX_len : X.length = A.length + m * (k + 1) + B.length := by
    simp only [X, List.length_append, length_repeatWord]
  have hofFn : List.Sublist (List.ofFn (fun i : Fin X'.length ↦ X'[i.1]))
      (List.ofFn (fun i : Fin X.length ↦ X[i.1])) := by
    rw [List.ofFn_getElem, List.ofFn_getElem]; exact hsub
  obtain ⟨g, hg_mono, hg_eq⟩ := ofFn_sublist_ofFn_iff.mp hofFn
  funext j
  rw [decodeRepeatDel_def]
  dsimp only
  have hj_lt := j.isLt
  have hjm : j.1 * (k + 1) + (k + 1) ≤ m * (k + 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (k + 1) hj_lt
  have hidx_lt : A.length + j.1 * (k + 1) < X'.length := by omega
  let idx : Fin X'.length := ⟨A.length + j.1 * (k + 1), hidx_lt⟩
  rw [List.getD_eq_getElem X' default hidx_lt, ← hg_eq idx]
  obtain ⟨hlb, hub⟩ := strictMono_fin_bounds hg_mono idx
  have hlb' : A.length + j.1 * (k + 1) ≤ (g idx).1 := hlb
  have hub' : (g idx).1 ≤ A.length + j.1 * (k + 1) + (X.length - X'.length) := hub
  let q := (g idx).1 - A.length
  have hq_bounds : j.1 * (k + 1) ≤ q ∧ q ≤ j.1 * (k + 1) + k := by
    dsimp only [q]; omega
  have hq_lt : q < m * (k + 1) := by omega
  have hX_mid : X[(g idx).1] = (repeatWord (k + 1) z)[q]'(by simpa using hq_lt) := by
    have h1 : X[(g idx).1] =
        (A ++ repeatWord (k + 1) z)[(g idx).1]'(by simp; dsimp only [q] at hq_lt; omega) :=
      List.getElem_append_left (by simp; dsimp only [q] at hq_lt; omega)
    rw [h1]
    simpa [q] using List.getElem_append_right (by omega)
  rw [hX_mid, getElem_repeatWord (Nat.succ_pos k) z q hq_lt]
  have hdiv : q / (k + 1) = j.1 := by
    apply le_antisymm
    · refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mpr ?_)
      change q < (j.1 + 1) * (k + 1)
      rw [Nat.add_mul, Nat.one_mul]; omega
    · exact (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr hq_bounds.1
  congr 1; ext; exact hdiv

/-- Majority-vote decoder for an embedded binary `(3k + 1)`-fold repetition block starting at
offset `a` under up to `k` deletions and `k` insertions. -/
def decodeRepeatInsdel (k a m : ℕ) (X' : List Bool) : Fin m → Bool :=
  fun j ↦
    let L₀ := a + j.1 * (3 * k + 1)
    decide (3 * k + 2 ≤ 2 * ((Finset.range (3 * k + 1)).filter
      fun t ↦ X'.getD (L₀ + t) false = true).card)

/-- Definitional unfolding of `PaperLib.DeletionCode.decodeRepeatInsdel`. -/
lemma decodeRepeatInsdel_def (k a m : ℕ) (X' : List Bool) :
    decodeRepeatInsdel k a m X' = fun j ↦
      let L₀ := a + j.1 * (3 * k + 1)
      decide (3 * k + 2 ≤ 2 * ((Finset.range (3 * k + 1)).filter
        fun t ↦ X'.getD (L₀ + t) false = true).card) := by rfl

/-- Exact recovery of an embedded binary `(3k + 1)`-fold repetition block whenever an intermediate
word `U` is obtained from `A ++ repeatWord (3 * k + 1) z ++ B` by at most `k` deletions and `X'`
is obtained from `U` by at most `k` insertions (covering `insdelDist ≤ k`). -/
theorem decodeRepeatInsdel_eq {k m : ℕ} (A B : List Bool) (z : Fin m → Bool)
    {U X' : List Bool} (hU_sub : List.Sublist U (A ++ repeatWord (3 * k + 1) z ++ B))
    (hU_len : A.length + m * (3 * k + 1) + B.length - k ≤ U.length)
    (hX'_sub : List.Sublist U X') (hX'_len : X'.length ≤ U.length + k) :
    decodeRepeatInsdel k A.length m X' = z := by
  let X := A ++ repeatWord (3 * k + 1) z ++ B
  have hX_len : X.length = A.length + m * (3 * k + 1) + B.length := by
    simp only [X, List.length_append, length_repeatWord]
  obtain ⟨g₁, hg₁_mono, hg₁_eq⟩ := ofFn_sublist_ofFn_iff.mp
    (show List.Sublist (List.ofFn (fun i : Fin U.length ↦ U[i.1]))
      (List.ofFn (fun i : Fin X.length ↦ X[i.1])) by
        rw [List.ofFn_getElem, List.ofFn_getElem]; exact hU_sub)
  obtain ⟨g₂, hg₂_mono, hg₂_eq⟩ := ofFn_sublist_ofFn_iff.mp
    (show List.Sublist (List.ofFn (fun i : Fin U.length ↦ U[i.1]))
      (List.ofFn (fun i : Fin X'.length ↦ X'[i.1])) by
        rw [List.ofFn_getElem, List.ofFn_getElem]; exact hX'_sub)
  funext j
  rw [decodeRepeatInsdel_def]
  let L₀ := A.length + j.1 * (3 * k + 1)
  have hj_lt := j.isLt
  have hjm : j.1 * (3 * k + 1) + (3 * k + 1) ≤ m * (3 * k + 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (3 * k + 1) hj_lt
  have hU_in : ∀ t : Fin (2 * k + 1), L₀ + t.1 < U.length := fun t ↦ by
    have := t.isLt
    dsimp [L₀]; omega
  let emb : Fin (2 * k + 1) → ℕ := fun t ↦ (g₂ ⟨L₀ + t.1, hU_in t⟩).1 - L₀
  have hemb_mem : ∀ t : Fin (2 * k + 1), emb t ∈ Finset.range (3 * k + 1) := fun t ↦ by
    obtain ⟨hlb, hub⟩ := strictMono_fin_bounds hg₂_mono ⟨L₀ + t.1, hU_in t⟩
    have := t.isLt
    rw [Finset.mem_range]
    dsimp [emb, L₀] at hlb hub ⊢; omega
  have hemb_inj : Function.Injective emb := fun t₁ t₂ heq ↦ by
    obtain ⟨hlb₁, _⟩ := strictMono_fin_bounds hg₂_mono ⟨L₀ + t₁.1, hU_in t₁⟩
    obtain ⟨hlb₂, _⟩ := strictMono_fin_bounds hg₂_mono ⟨L₀ + t₂.1, hU_in t₂⟩
    change L₀ + t₁.1 ≤ (g₂ ⟨L₀ + t₁.1, hU_in t₁⟩).1 at hlb₁
    change L₀ + t₂.1 ≤ (g₂ ⟨L₀ + t₂.1, hU_in t₂⟩).1 at hlb₂
    have hval : (g₂ ⟨L₀ + t₁.1, hU_in t₁⟩).1 = (g₂ ⟨L₀ + t₂.1, hU_in t₂⟩).1 := by
      dsimp only [emb] at heq; omega
    have hinj := hg₂_mono.injective (Fin.ext hval)
    ext; simpa using congrArg Fin.val hinj
  have hemb_val : ∀ t : Fin (2 * k + 1), X'.getD (L₀ + emb t) false = z j := fun t ↦ by
    let u_idx : Fin U.length := ⟨L₀ + t.1, hU_in t⟩
    obtain ⟨hlb₂, _⟩ := strictMono_fin_bounds hg₂_mono u_idx
    have hpos_eq : L₀ + emb t = (g₂ u_idx).1 := by
      change L₀ + t.1 ≤ (g₂ ⟨L₀ + t.1, hU_in t⟩).1 at hlb₂
      dsimp only [emb, u_idx]; omega
    rw [hpos_eq, List.getD_eq_getElem X' false (g₂ u_idx).isLt]
    rw [hg₂_eq u_idx, ← hg₁_eq u_idx]
    obtain ⟨hlb₁, hub₁⟩ := strictMono_fin_bounds hg₁_mono u_idx
    have hlb₁' : A.length + j.1 * (3 * k + 1) + t.1 ≤ (g₁ u_idx).1 := hlb₁
    have hub₁' : (g₁ u_idx).1 ≤ A.length + j.1 * (3 * k + 1) + t.1 + (X.length - U.length) := hub₁
    let q := (g₁ u_idx).1 - A.length
    have hq_bounds : j.1 * (3 * k + 1) ≤ q ∧ q ≤ j.1 * (3 * k + 1) + 3 * k := by
      have := t.isLt; dsimp only [q]; omega
    have hq_lt : q < m * (3 * k + 1) := by omega
    have hX_mid : X[(g₁ u_idx).1] = (repeatWord (3 * k + 1) z)[q]'(by simpa using hq_lt) := by
      have ha : X[(g₁ u_idx).1] =
          (A ++ repeatWord (3 * k + 1) z)[(g₁ u_idx).1]'(by
            simp; dsimp only [q] at hq_lt; omega) :=
        List.getElem_append_left (by simp; dsimp only [q] at hq_lt; omega)
      rw [ha]
      simpa [q] using List.getElem_append_right (by omega)
    rw [hX_mid, getElem_repeatWord (by omega) z q hq_lt]
    have hdiv : q / (3 * k + 1) = j.1 := by
      apply le_antisymm
      · refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr ?_)
        change q < (j.1 + 1) * (3 * k + 1)
        rw [Nat.add_mul, Nat.one_mul]; omega
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr hq_bounds.1
    congr 1; ext; exact hdiv
  let T_true := (Finset.range (3 * k + 1)).filter fun t ↦ X'.getD (L₀ + t) false = true
  let T_false := (Finset.range (3 * k + 1)).filter fun t ↦ X'.getD (L₀ + t) false = false
  cases hzj : z j
  · have himg : Finset.univ.image emb ⊆ T_false := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, -, rfl⟩
      exact Finset.mem_filter.mpr ⟨hemb_mem t, by rw [hemb_val t, hzj]⟩
    have hcard_f : 2 * k + 1 ≤ T_false.card := by
      calc 2 * k + 1 = (Finset.univ.image emb).card := by
            rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
        _ ≤ T_false.card := Finset.card_le_card himg
    have hdisj_tf : Disjoint T_true T_false := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      rw [h1] at h2; cases h2
    have hsum_tf : T_true.card + T_false.card ≤ 3 * k + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj_tf]
      exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))).trans_eq (Finset.card_range _)
    change decide (3 * k + 2 ≤ 2 * T_true.card) = false
    rw [decide_eq_false_iff_not]; omega
  · have himg : Finset.univ.image emb ⊆ T_true := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, -, rfl⟩
      exact Finset.mem_filter.mpr ⟨hemb_mem t, by rw [hemb_val t, hzj]⟩
    have hcard_t : 2 * k + 1 ≤ T_true.card := by
      calc 2 * k + 1 = (Finset.univ.image emb).card := by
            rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_fin]
        _ ≤ T_true.card := Finset.card_le_card himg
    change decide (3 * k + 2 ≤ 2 * T_true.card) = true
    rw [decide_eq_true_iff]; omega

example (N : ℕ) : Nontrivial (Fin (N + 1) → Bool) := inferInstance

end RepetitionSynchronization

end PaperLib.DeletionCode
