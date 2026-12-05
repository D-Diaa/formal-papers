module

public import PaperLib.Combinatorics.SimpleGraph.DegreeSequence
public import Mathlib.Data.Finset.Sort

/-!
# Havel–Hakimi Theorem and Graph Residue

Develops the Havel–Hakimi reduction algorithm for finite nonnegative integer sequences, proves the
Havel–Hakimi characterization of graphical degree sequences, and defines the sequence and graph
residue invariants (`seqResidue` and `residue`):

1. **Descending sorted sequences (`sortDesc`, `sortDegreesDesc`)**: nonincreasing rearrangement of
   `L : List ℕ` or `d : V → ℕ` with length, sum, order, permutation, and equivalence invariance.
2. **Havel–Hakimi step and sequence residue (`hhStepDesc`, `hhStepList`, `hhResidueList`)**: one
   reduction step and the iterated zero-count residue.
3. **Havel–Hakimi theorem (`IsHHValidList`, `IsGraphicalList`)**: `IsGraphicalList L ↔
   IsHHValidList L` via degree-preserving 2-switches, vertex deletion, and vertex insertion, plus
   `IsGraphical d ↔ IsHHValidList (sortDegreesDesc d)`.
4. **Sequence and graph residue (`seqResidue`, `residue`)**: `DecidableRel`-free graph residue
   `G.residue`, isomorphism invariance, `0 < G.residue ≤ Fintype.card V`, and `⊥`/`⊤` values.
5. **Finite non-vacuity and separation witnesses** on `Fin 4`.

## Main declarations

* `SimpleGraph.sortDesc`, `SimpleGraph.sortDegreesDesc`, `SimpleGraph.hhStepDesc`,
  `SimpleGraph.hhStepList`, `SimpleGraph.hhResidueList`.
* `SimpleGraph.IsHHValidList`, `SimpleGraph.IsGraphicalList`, `SimpleGraph.isGraphicalList_perm`,
  `SimpleGraph.IsGraphicalList.hhStepList`, `SimpleGraph.IsGraphicalList.of_hhStepList`,
  `SimpleGraph.isGraphicalList_iff_isHHValidList`,
  `SimpleGraph.isGraphical_iff_isHHValidList_sortDegreesDesc`,
  `SimpleGraph.IsGraphical.isHHValidList_sortDegreesDesc`.
* `SimpleGraph.seqResidue`, `SimpleGraph.residue`, `SimpleGraph.Iso.residue_eq`,
  `SimpleGraph.seqResidue_le_card`, `SimpleGraph.residue_le_card`, `SimpleGraph.seqResidue_pos`,
  `SimpleGraph.residue_pos`, `SimpleGraph.residue_bot`, `SimpleGraph.residue_top_of_nonempty`.
* `SimpleGraph.isHHValidList_fin4_star_witness`, `SimpleGraph.not_isHHValidList_fin4_witness`,
  `SimpleGraph.hhResidueList_fin4_path_witness`.
-/

public section

namespace SimpleGraph

open Finset
open scoped List

/-! ### 1. Descending Sorted Sequences -/

section SortDesc

/-- The nonincreasing rearrangement of a list `L : List ℕ`. -/
def sortDesc (L : List ℕ) : List ℕ := (L : Multiset ℕ).sort (· ≥ ·)

/-- Definitional unfolding of `SimpleGraph.sortDesc`. -/
theorem sortDesc_def (L : List ℕ) : sortDesc L = (L : Multiset ℕ).sort (· ≥ ·) := by rw [sortDesc]

private lemma coe_sortDesc (L : List ℕ) : ((sortDesc L : List ℕ) : Multiset ℕ) = L := by
  rw [sortDesc_def]; exact Multiset.sort_eq _ _

/-- `sortDesc L` is a permutation of `L`. -/
theorem sortDesc_perm (L : List ℕ) : sortDesc L ~ L := Multiset.coe_eq_coe.mp (coe_sortDesc L)

@[simp, grind =] theorem length_sortDesc (L : List ℕ) :
    (sortDesc L).length = L.length := (sortDesc_perm L).length_eq

/-- `sortDesc L` is sorted in nonincreasing order (`Pairwise (· ≥ ·)`). -/
theorem pairwise_ge_sortDesc (L : List ℕ) : (sortDesc L).Pairwise (· ≥ ·) := by
  rw [sortDesc_def]; exact Multiset.pairwise_sort _ _

@[simp, grind =] theorem sum_sortDesc (L : List ℕ) :
    (sortDesc L).sum = L.sum := (sortDesc_perm L).sum_eq

/-- Permuted lists have identical descending sortings. -/
theorem sortDesc_eq_of_perm {L₁ L₂ : List ℕ} (h : L₁ ~ L₂) : sortDesc L₁ = sortDesc L₂ := by
  rw [sortDesc_def, sortDesc_def, Multiset.coe_eq_coe.mpr h]

@[simp] theorem mem_sortDesc {L : List ℕ} {x : ℕ} : x ∈ sortDesc L ↔ x ∈ L :=
  (sortDesc_perm L).mem_iff

@[simp] theorem sortDesc_nil : sortDesc [] = [] :=
  List.length_eq_zero_iff.mp (length_sortDesc [])

@[simp] theorem sortDesc_eq_nil_iff {L : List ℕ} : sortDesc L = [] ↔ L = [] := by
  simp only [← List.length_eq_zero_iff, length_sortDesc]

/-- Any list already sorted nonincreasingly equals its own `sortDesc`. -/
theorem sortDesc_eq_self_of_pairwise {L : List ℕ} (h : L.Pairwise (· ≥ ·)) : sortDesc L = L :=
  (sortDesc_perm L).eq_of_pairwise' (pairwise_ge_sortDesc L) h

@[simp] theorem sortDesc_sortDesc (L : List ℕ) : sortDesc (sortDesc L) = sortDesc L :=
  sortDesc_eq_self_of_pairwise (pairwise_ge_sortDesc L)

@[simp] theorem sortDesc_replicate (n c : ℕ) :
    sortDesc (List.replicate n c) = List.replicate n c :=
  sortDesc_eq_self_of_pairwise (List.pairwise_replicate.mpr (Or.inr le_rfl))

/-- A list whose entries all equal `c` equals its own `sortDesc`. -/
theorem sortDesc_const {L : List ℕ} {c : ℕ} (h : ∀ x ∈ L, x = c) : sortDesc L = L := by
  have hrep : L = List.replicate L.length c := List.eq_replicate_iff.mpr ⟨rfl, h⟩
  rw [hrep, sortDesc_replicate]

/-- The nonincreasing sorted list of values of a finite sequence `d : V → ℕ`. -/
def sortDegreesDesc {V : Type*} [Fintype V] (d : V → ℕ) : List ℕ :=
  (Finset.univ.val.map d).sort (· ≥ ·)

/-- Definitional unfolding of `SimpleGraph.sortDegreesDesc`. -/
theorem sortDegreesDesc_def {V : Type*} [Fintype V] (d : V → ℕ) :
    sortDegreesDesc d = (Finset.univ.val.map d).sort (· ≥ ·) := by rw [sortDegreesDesc]

private lemma coe_sortDegreesDesc {V : Type*} [Fintype V] (d : V → ℕ) :
    ((sortDegreesDesc d : List ℕ) : Multiset ℕ) = Finset.univ.val.map d := by
  rw [sortDegreesDesc_def]; exact Multiset.sort_eq _ _

@[simp, grind =] theorem length_sortDegreesDesc {V : Type*} [Fintype V] (d : V → ℕ) :
    (sortDegreesDesc d).length = Fintype.card V := by
  rw [sortDegreesDesc_def, Multiset.length_sort, Multiset.card_map]; rfl

/-- `sortDegreesDesc d` is sorted in nonincreasing order (`Pairwise (· ≥ ·)`). -/
theorem pairwise_ge_sortDegreesDesc {V : Type*} [Fintype V] (d : V → ℕ) :
    (sortDegreesDesc d).Pairwise (· ≥ ·) := by
  rw [sortDegreesDesc_def]; exact Multiset.pairwise_sort _ _

@[simp, grind =] theorem sum_sortDegreesDesc {V : Type*} [Fintype V] (d : V → ℕ) :
    (sortDegreesDesc d).sum = ∑ v, d v := by rw [← Multiset.sum_coe, coe_sortDegreesDesc]; rfl

@[simp, grind =] theorem sortDegreesDesc_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : W ≃ V) (d : V → ℕ) : sortDegreesDesc (d ∘ e) = sortDegreesDesc d := by
  rw [sortDegreesDesc_def, sortDegreesDesc_def, ← Multiset.map_map]
  exact congrArg (fun s ↦ (s.map d).sort (· ≥ ·)) (congrArg Finset.val (Finset.map_univ_equiv e))

@[simp] theorem sortDegreesDesc_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (d : V → ℕ) :
    sortDegreesDesc d = [] := by
  rw [← List.length_eq_zero_iff, length_sortDegreesDesc, Fintype.card_eq_zero]

/-- The descending sorted list of a constant sequence `c` on `V`. -/
theorem sortDegreesDesc_const {V : Type*} [Fintype V] (c : ℕ) :
    sortDegreesDesc (fun _ : V ↦ c) = List.replicate (Fintype.card V) c := by
  have hp : sortDegreesDesc (fun _ : V ↦ c) ~ List.replicate (Fintype.card V) c := by
    rw [← Multiset.coe_eq_coe, coe_sortDegreesDesc, Multiset.coe_replicate]; simp
  exact hp.eq_of_pairwise' (pairwise_ge_sortDegreesDesc _)
    (List.pairwise_replicate.mpr (Or.inr le_rfl))

/-- On `Fin n`, `sortDegreesDesc d` coincides with `sortDesc (List.ofFn d)`. -/
theorem sortDegreesDesc_eq_sortDesc_ofFn {n : ℕ} (d : Fin n → ℕ) :
    sortDegreesDesc d = sortDesc (List.ofFn d) := by
  have hp : sortDegreesDesc d ~ sortDesc (List.ofFn d) := by
    refine List.Perm.trans ?_ (sortDesc_perm (List.ofFn d)).symm
    rw [← Multiset.coe_eq_coe, coe_sortDegreesDesc, List.ofFn_eq_map, ← Multiset.map_coe]; rfl
  exact hp.eq_of_pairwise' (pairwise_ge_sortDegreesDesc d) (pairwise_ge_sortDesc _)

end SortDesc

/-! ### 2. Havel–Hakimi Step and Sequence Residue -/

section StepAndResidue

/-- One Havel–Hakimi reduction step on a list assumed to be sorted nonincreasingly: deletes the
head `k + 1`, decrements the next `k + 1` entries by `1`, and re-sorts nonincreasingly. -/
def hhStepDesc : List ℕ → List ℕ
  | [] => []
  | 0 :: rest => 0 :: rest
  | (k + 1) :: rest => sortDesc ((rest.take (k + 1)).map (· - 1) ++ rest.drop (k + 1))

@[simp] theorem hhStepDesc_nil : hhStepDesc [] = [] := by rw [hhStepDesc]

@[simp] theorem hhStepDesc_zero_cons (rest : List ℕ) : hhStepDesc (0 :: rest) = 0 :: rest := by
  rw [hhStepDesc]

@[simp] theorem hhStepDesc_succ_cons (k : ℕ) (rest : List ℕ) :
    hhStepDesc ((k + 1) :: rest) =
      sortDesc ((rest.take (k + 1)).map (· - 1) ++ rest.drop (k + 1)) := by rw [hhStepDesc]

/-- One Havel–Hakimi reduction step applied to an arbitrary list `L : List ℕ`. -/
def hhStepList (L : List ℕ) : List ℕ := hhStepDesc (sortDesc L)

/-- Definitional unfolding of `SimpleGraph.hhStepList`. -/
theorem hhStepList_def (L : List ℕ) : hhStepList L = hhStepDesc (sortDesc L) := by rw [hhStepList]

/-- Permuted lists have identical Havel–Hakimi steps. -/
theorem hhStepList_eq_of_perm {L₁ L₂ : List ℕ} (h : L₁ ~ L₂) : hhStepList L₁ = hhStepList L₂ := by
  rw [hhStepList_def, hhStepList_def, sortDesc_eq_of_perm h]

@[simp] theorem hhStepList_nil : hhStepList [] = [] := by
  rw [hhStepList_def, sortDesc_nil, hhStepDesc_nil]

theorem hhStepList_of_head_zero {L rest : List ℕ} (h : sortDesc L = 0 :: rest) :
    hhStepList L = 0 :: rest := by rw [hhStepList_def, h, hhStepDesc_zero_cons]

theorem hhStepList_of_head_succ {L rest : List ℕ} {k : ℕ} (h : sortDesc L = (k + 1) :: rest) :
    hhStepList L = sortDesc ((rest.take (k + 1)).map (· - 1) ++ rest.drop (k + 1)) := by
  rw [hhStepList_def, h, hhStepDesc_succ_cons]

private lemma length_hh_step_raw (k : ℕ) (rest : List ℕ) :
    ((rest.take (k + 1)).map (· - 1) ++ rest.drop (k + 1)).length = rest.length := by
  simp only [List.length_append, List.length_map, List.length_take, List.length_drop]; omega

/-- The **Havel–Hakimi residue** of `L : List ℕ`: the number of remaining zeros obtained by
iterating Havel–Hakimi reduction until the largest entry reaches `0` (or `0` at `[]`). -/
def hhResidueList (L : List ℕ) : ℕ :=
  match h : sortDesc L with
  | [] => 0
  | 0 :: _ => L.length
  | (k + 1) :: rest => hhResidueList ((rest.take (k + 1)).map (· - 1) ++ rest.drop (k + 1))
termination_by L.length
decreasing_by
  have hlen : (sortDesc L).length = L.length := length_sortDesc L
  rw [h, List.length_cons] at hlen; rw [length_hh_step_raw]; omega

@[simp] theorem hhResidueList_nil : hhResidueList [] = 0 := by
  rw [hhResidueList]; split <;> simp_all

theorem hhResidueList_of_head_zero {L rest : List ℕ} (h : sortDesc L = 0 :: rest) :
    hhResidueList L = L.length := by rw [hhResidueList]; split <;> simp_all

theorem hhResidueList_of_head_succ {L rest : List ℕ} {k : ℕ} (h : sortDesc L = (k + 1) :: rest) :
    hhResidueList L = hhResidueList ((rest.take (k + 1)).map (· - 1) ++ rest.drop (k + 1)) := by
  rw [hhResidueList]; split <;> simp_all

/-- Permuted lists have equal Havel–Hakimi residues. -/
theorem hhResidueList_eq_of_perm {L₁ L₂ : List ℕ} (h : L₁ ~ L₂) :
    hhResidueList L₁ = hhResidueList L₂ := by
  have hs := sortDesc_eq_of_perm h
  cases h₁ : sortDesc L₁ with
  | nil =>
    have hn₁ := sortDesc_eq_nil_iff.mp h₁; have hn₂ := sortDesc_eq_nil_iff.mp (hs ▸ h₁)
    rw [hn₁, hn₂]
  | cons a rest =>
    have h₂ : sortDesc L₂ = a :: rest := hs ▸ h₁
    cases a with
    | zero => rw [hhResidueList_of_head_zero h₁, hhResidueList_of_head_zero h₂, h.length_eq]
    | succ k => rw [hhResidueList_of_head_succ h₁]; conv_rhs => rw [hhResidueList_of_head_succ h₂]

@[simp] theorem hhResidueList_sortDesc (L : List ℕ) :
    hhResidueList (sortDesc L) = hhResidueList L := hhResidueList_eq_of_perm (sortDesc_perm L)

@[simp] theorem hhResidueList_replicate_zero (n : ℕ) :
    hhResidueList (List.replicate n 0) = n := by
  rcases n with _ | n
  · simp
  · rw [hhResidueList_of_head_zero (by rw [sortDesc_replicate, List.replicate_succ]),
      List.length_replicate]

/-- When `sortDesc L = (k + 1) :: rest`, `hhResidueList L = hhResidueList (hhStepList L)`. -/
theorem hhResidueList_eq_hhStepList {L rest : List ℕ} {k : ℕ}
    (h : sortDesc L = (k + 1) :: rest) : hhResidueList L = hhResidueList (hhStepList L) := by
  rw [hhResidueList_of_head_succ h, hhStepList_of_head_succ h, hhResidueList_sortDesc]

/-- The Havel–Hakimi residue never exceeds the list length. -/
theorem hhResidueList_le_length (L : List ℕ) : hhResidueList L ≤ L.length := by
  suffices h : ∀ n (M : List ℕ), M.length = n → hhResidueList M ≤ M.length from h L.length L rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro M hM; cases hs : sortDesc M with
  | nil => rw [sortDesc_eq_nil_iff.mp hs]; simp
  | cons a rest =>
    cases a with
    | zero => rw [hhResidueList_of_head_zero hs]
    | succ k =>
      have hlen := length_sortDesc M; rw [hs, List.length_cons] at hlen
      rw [hhResidueList_of_head_succ hs]
      exact (ih _ (by rw [length_hh_step_raw]; omega) _ rfl).trans
        (by rw [length_hh_step_raw]; omega)

/-- Any nonempty list whose entries are strictly bounded by its length has strictly positive
Havel–Hakimi residue. -/
theorem hhResidueList_pos_of_ne_nil {L : List ℕ} (hne : L ≠ [])
    (hlt : ∀ x ∈ L, x < L.length) : 0 < hhResidueList L := by
  suffices h : ∀ n (M : List ℕ), M.length = n → M ≠ [] → (∀ x ∈ M, x < M.length) →
      0 < hhResidueList M from h L.length L rfl hne hlt
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro M hM hMne hMlt; cases hs : sortDesc M with
  | nil => exact absurd (sortDesc_eq_nil_iff.mp hs) hMne
  | cons a rest =>
    cases a with
    | zero => rw [hhResidueList_of_head_zero hs]; exact List.length_pos_of_ne_nil hMne
    | succ k =>
      have hk_lt : k + 1 < M.length := hMlt (k + 1) (mem_sortDesc.mp (hs ▸ List.mem_cons_self))
      have hlen := length_sortDesc M; rw [hs, List.length_cons] at hlen
      have hM'_len := length_hh_step_raw k rest
      have hpw := (List.pairwise_cons.mp (hs ▸ pairwise_ge_sortDesc M)).1
      rw [hhResidueList_of_head_succ hs]
      refine ih _ (by omega) _ rfl (List.ne_nil_of_length_pos (by omega)) fun y hy ↦ ?_
      rcases List.mem_append.mp hy with hy1 | hy2
      · rcases List.mem_map.mp hy1 with ⟨x, hx, rfl⟩
        have := hMlt x (mem_sortDesc.mp (hs ▸ List.mem_cons_of_mem _ (List.mem_of_mem_take hx)))
        omega
      · have : k + 1 < rest.length := by
          by_contra hge; exact List.ne_nil_of_mem hy2 (List.drop_eq_nil_of_le (by omega))
        have := hpw y (List.mem_of_mem_drop hy2); omega

end StepAndResidue

/-! ### 3. Havel–Hakimi Validity and Theorem -/

section HavelHakimiTheorem

/-- Inductive Havel–Hakimi validity predicate on `L : List ℕ`. -/
def IsHHValidList (L : List ℕ) : Prop :=
  match h : sortDesc L with
  | [] => True
  | 0 :: _ => True
  | (k + 1) :: rest =>
    k + 1 ≤ rest.length ∧ (∀ x ∈ rest.take (k + 1), 1 ≤ x) ∧ IsHHValidList (hhStepList L)
termination_by L.length
decreasing_by
  have hlen : (sortDesc L).length = L.length := length_sortDesc L
  rw [h, List.length_cons] at hlen
  rw [hhStepList_of_head_succ h, length_sortDesc, length_hh_step_raw]; omega

@[simp] theorem isHHValidList_nil : IsHHValidList [] := by rw [IsHHValidList]; split <;> simp_all

theorem isHHValidList_of_head_zero {L rest : List ℕ} (h : sortDesc L = 0 :: rest) :
    IsHHValidList L := by rw [IsHHValidList]; split <;> simp_all

@[simp] theorem isHHValidList_replicate_zero (n : ℕ) : IsHHValidList (List.replicate n 0) :=
  n.rec isHHValidList_nil fun n _ ↦
    isHHValidList_of_head_zero (by rw [sortDesc_replicate, List.replicate_succ])

theorem isHHValidList_iff_of_head_succ {L rest : List ℕ} {k : ℕ}
    (h : sortDesc L = (k + 1) :: rest) :
    IsHHValidList L ↔
      k + 1 ≤ rest.length ∧ (∀ x ∈ rest.take (k + 1), 1 ≤ x) ∧ IsHHValidList (hhStepList L) := by
  rw [IsHHValidList]; split <;> simp_all

/-- Disjunctive characterization of `SimpleGraph.IsHHValidList`. -/
theorem isHHValidList_iff (L : List ℕ) :
    IsHHValidList L ↔ sortDesc L = [] ∨ (∃ rest, sortDesc L = 0 :: rest) ∨
      (∃ k rest, sortDesc L = (k + 1) :: rest ∧ k + 1 ≤ rest.length ∧
        (∀ x ∈ rest.take (k + 1), 1 ≤ x) ∧ IsHHValidList (hhStepList L)) := by
  cases hs : sortDesc L with
  | nil => rw [sortDesc_eq_nil_iff.mp hs]; simp
  | cons a rest =>
    cases a with
    | zero => exact iff_of_true (isHHValidList_of_head_zero hs) (Or.inr (Or.inl ⟨rest, rfl⟩))
    | succ k => rw [isHHValidList_iff_of_head_succ hs]; simp

/-- Permuted lists have equivalent Havel–Hakimi validity. -/
theorem isHHValidList_eq_of_perm {L₁ L₂ : List ℕ} (h : L₁ ~ L₂) :
    IsHHValidList L₁ ↔ IsHHValidList L₂ := by
  have hs := sortDesc_eq_of_perm h
  cases h₁ : sortDesc L₁ with
  | nil =>
    have hn₁ := sortDesc_eq_nil_iff.mp h₁; have hn₂ := sortDesc_eq_nil_iff.mp (hs ▸ h₁)
    rw [hn₁, hn₂]
  | cons a rest =>
    have h₂ : sortDesc L₂ = a :: rest := hs ▸ h₁
    cases a with
    | zero => simp [isHHValidList_of_head_zero h₁, isHHValidList_of_head_zero h₂]
    | succ k =>
      rw [isHHValidList_iff_of_head_succ h₁, isHHValidList_iff_of_head_succ h₂,
        hhStepList_eq_of_perm h]

@[simp] theorem isHHValidList_sortDesc (L : List ℕ) :
    IsHHValidList (sortDesc L) ↔ IsHHValidList L := isHHValidList_eq_of_perm (sortDesc_perm L)

/-- A list `L : List ℕ` is graphical if `fun i : Fin L.length ↦ L[i]` is graphical. -/
def IsGraphicalList (L : List ℕ) : Prop := IsGraphical (fun i : Fin L.length ↦ L[i])

/-- Definitional unfolding of `SimpleGraph.IsGraphicalList`. -/
theorem isGraphicalList_def (L : List ℕ) :
    IsGraphicalList L ↔ IsGraphical (fun i : Fin L.length ↦ L[i]) := by rw [IsGraphicalList]

private lemma exists_equiv_of_perm {L₁ L₂ : List ℕ} (h : L₁ ~ L₂) :
    ∃ e : Fin L₁.length ≃ Fin L₂.length, ∀ i, L₂[e i] = L₁[i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  | cons _ _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨⟨Fin.cases 0 (fun i ↦ (e i).succ), Fin.cases 0 (fun j ↦ (e.symm j).succ),
      Fin.cases rfl (fun i ↦ by simp), Fin.cases rfl (fun j ↦ by simp)⟩,
      Fin.cases rfl fun i ↦ by simpa using he i⟩
  | swap _ _ l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) 1, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | k, hk⟩ <;> simp [Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁; obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₂ (e₁ i)).trans (he₁ i)⟩

/-- Graphicality of lists is invariant under permutations. -/
theorem isGraphicalList_perm {L₁ L₂ : List ℕ} (h : L₁ ~ L₂) :
    IsGraphicalList L₁ ↔ IsGraphicalList L₂ := by
  obtain ⟨e, he⟩ := exists_equiv_of_perm h
  rw [isGraphicalList_def, isGraphicalList_def, show (fun i : Fin L₁.length ↦ L₁[i]) =
    (fun j : Fin L₂.length ↦ L₂[j]) ∘ e from funext fun i ↦ (he i).symm, isGraphical_comp_equiv]

@[simp] theorem isGraphicalList_sortDesc (L : List ℕ) :
    IsGraphicalList (sortDesc L) ↔ IsGraphicalList L := isGraphicalList_perm (sortDesc_perm L)

private def twoSwitch {V : Type*} (G : SimpleGraph V) (a b c d : V) : SimpleGraph V :=
  (G \ fromEdgeSet {s(a, b), s(c, d)}) ⊔ fromEdgeSet {s(a, c), s(b, d)}

private lemma twoSwitch_adj {V : Type*} (G : SimpleGraph V) {a b c d x y : V}
    (hac : a ≠ c) (hbd : b ≠ d) :
    (twoSwitch G a b c d).Adj x y ↔
      (G.Adj x y ∧ s(x, y) ≠ s(a, b) ∧ s(x, y) ≠ s(c, d)) ∨
        s(x, y) = s(a, c) ∨ s(x, y) = s(b, d) := by
  simp only [twoSwitch, sup_adj, sdiff_adj, fromEdgeSet_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hne : ∀ {u v : V}, u ≠ v → s(x, y) = s(u, v) → x ≠ y := fun huv h hxy ↦ huv
    (Sym2.mk_isDiag_iff.mp (h ▸ hxy ▸ Sym2.mk_isDiag_iff.mpr rfl))
  constructor
  · rintro (⟨hxy, hnot⟩ | ⟨h, _⟩)
    · exact Or.inl ⟨hxy, fun hs ↦ hnot ⟨Or.inl hs, hxy.ne⟩, fun hs ↦ hnot ⟨Or.inr hs, hxy.ne⟩⟩
    · exact Or.inr h
  · rintro (⟨hxy, h1, h2⟩ | h)
    · exact Or.inl ⟨hxy, by rintro ⟨h1' | h2', _⟩ <;> tauto⟩
    · exact Or.inr ⟨h, h.elim (hne hac) (hne hbd)⟩

private lemma twoSwitch_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hGab : G.Adj a b) (hGcd : G.Adj c d) (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d)
    [DecidableRel (twoSwitch G a b c d).Adj] :
    (twoSwitch G a b c d).neighborFinset a = insert c ((G.neighborFinset a).erase b) ∧
    ∀ v, (twoSwitch G a b c d).degree v = G.degree v := by
  have hsub : ∀ v x y : V, (v = a ∧ x = b ∧ y = c) ∨ (v = b ∧ x = a ∧ y = d) ∨
      (v = c ∧ x = d ∧ y = a) ∨ (v = d ∧ x = c ∧ y = b) → G.Adj v x → ¬ G.Adj v y →
      (twoSwitch G a b c d).neighborFinset v = insert y ((G.neighborFinset v).erase x) ∧
        #((twoSwitch G a b c d).neighborFinset v) = #(G.neighborFinset v) :=
    fun v x y h hvx hnvy ↦ by
    have hN : (twoSwitch G a b c d).neighborFinset v =
        insert y ((G.neighborFinset v).erase x) := by
      ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase,
        twoSwitch_adj G hac hbd, ne_eq, Sym2.eq_iff]
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        grind
    have hx := (mem_neighborFinset G v x).mpr hvx; refine ⟨hN, ?_⟩
    rw [hN, Finset.card_insert_of_notMem fun h ↦ hnvy ((mem_neighborFinset G v y).mp
      (Finset.mem_erase.mp h).2), Finset.card_erase_of_mem hx]
    have := Finset.card_pos.mpr ⟨x, hx⟩; omega
  have hNa := hsub a b c (Or.inl ⟨rfl, rfl, rfl⟩) hGab hnac
  refine ⟨hNa.1, fun v ↦ ?_⟩; simp only [← card_neighborFinset_eq_degree]
  rcases eq_or_ne v a with rfl | hva; · exact hNa.2
  rcases eq_or_ne v b with rfl | hvb; · exact (hsub v a d (by simp) hGab.symm hnbd).2
  rcases eq_or_ne v c with rfl | hvc; · exact (hsub v d a (by simp) hGcd (mt Adj.symm hnac)).2
  rcases eq_or_ne v d with rfl | hvd
  · exact (hsub v c b (by simp) hGcd.symm (mt Adj.symm hnbd)).2
  congr 1; ext z; simp only [mem_neighborFinset, twoSwitch_adj G hac hbd, ne_eq, Sym2.eq_iff]
  grind

private lemma getElem_hh_step_raw {k : ℕ} {rest : List ℕ} (hk : k + 1 ≤ rest.length)
    (j : Fin rest.length) :
    ((rest.take (k + 1)).map (· - 1) ++ rest.drop (k + 1))[j.1]'(by
      rw [length_hh_step_raw]; exact j.2) =
      if j.1 < k + 1 then rest[j.1] - 1 else rest[j.1] := by
  have htake_len : ((rest.take (k + 1)).map (· - 1)).length = k + 1 := by
    rw [List.length_map, List.length_take, Nat.min_eq_left hk]
  split_ifs with hj
  · rw [List.getElem_append_left (by omega), List.getElem_map, List.getElem_take]
  · rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega

/-- **Havel–Hakimi forward lemma**: if `L` is graphical and `sortDesc L = (k + 1) :: rest`, then
`k + 1 ≤ rest.length`, `∀ x ∈ rest.take (k + 1), 1 ≤ x`, and `hhStepList L` is graphical. -/
theorem IsGraphicalList.hhStepList {L : List ℕ} (hL : IsGraphicalList L)
    {k : ℕ} {rest : List ℕ} (hsort : sortDesc L = (k + 1) :: rest) :
    k + 1 ≤ rest.length ∧ (∀ x ∈ rest.take (k + 1), 1 ≤ x) ∧
      IsGraphicalList (SimpleGraph.hhStepList L) := by
  classical
  have hL' : IsGraphicalList ((k + 1) :: rest) :=
    (isGraphicalList_perm ((sortDesc_perm L).symm.trans (by rw [hsort]))).mp hL
  let n := rest.length; let d : Fin (n + 1) → ℕ := fun i ↦ ((k + 1) :: rest)[i]
  have hd : IsGraphical d := by simpa [isGraphicalList_def, n, d] using hL'
  have hk_le : k + 1 ≤ n := Nat.lt_succ_iff.mp (by simpa [d] using hd.lt_card 0)
  have hpw := hsort ▸ pairwise_ge_sortDesc L
  have hanti : Antitone d := fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl)
    fun hlt ↦ List.pairwise_iff_getElem.mp hpw i.1 j.1 i.2 j.2 hlt
  have hpos_take : ∀ x ∈ rest.take (k + 1), 1 ≤ x := by
    by_contra hno; push Not at hno; rcases hno with ⟨x, hx_mem, hx0⟩
    obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.getElem_of_mem hx_mem
    rw [List.length_take, Nat.min_eq_left hk_le] at hi₀_lt; rw [List.getElem_take] at hi₀_eq
    rcases (isGraphical_iff_exists_degree d).mp hd with ⟨G₀, _, hG₀⟩
    have hsub : G₀.neighborFinset 0 ⊆
        (Finset.univ : Finset (Fin i₀)).image fun t ↦ ⟨t.1 + 1, by omega⟩ := fun w hw ↦ by
      rw [mem_neighborFinset] at hw; obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hw.ne.symm
      have hj_lt : j.1 < i₀ := by
        by_contra hge
        have hdeg : 0 < d j.succ := hG₀ j.succ ▸ hw.degree_pos_right
        have hle : d j.succ ≤ d ⟨i₀ + 1, by omega⟩ := hanti (Fin.le_def.mpr (by dsimp; omega))
        change 0 < rest[j.1] at hdeg; change rest[j.1] ≤ rest[i₀] at hle; omega
      exact Finset.mem_image.mpr ⟨⟨j.1, hj_lt⟩, Finset.mem_univ _, rfl⟩
    have hle : #(G₀.neighborFinset 0) ≤ i₀ :=
      (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    rw [card_neighborFinset_eq_degree, hG₀ 0] at hle; change k + 1 ≤ i₀ at hle; omega
  refine ⟨hk_le, hpos_take, ?_⟩
  let S : Finset (Fin (n + 1)) :=
    (Finset.univ : Finset (Fin (k + 1))).image fun t ↦ ⟨t.1 + 1, by omega⟩
  have hS_card : #S = k + 1 := (Finset.card_image_of_injective _ fun _ _ h ↦
    Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))).trans (by simp)
  have hS_mem : ∀ w : Fin (n + 1), w ∈ S ↔ 1 ≤ w.1 ∧ w.1 ≤ k + 1 := fun w ↦ by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨t, ht⟩ ↦ by subst ht; simp; omega,
      fun ⟨h1, h2⟩ ↦ ⟨⟨w.1 - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩⟩
  let Adm : Finset (SimpleGraph (Fin (n + 1))) :=
    Finset.univ.filter fun G ↦ ∀ v, (G.neighborSet v).ncard = d v
  obtain ⟨G, hG_mem, hG_max⟩ := Finset.exists_max_image Adm (fun G ↦ #(G.neighborFinset 0 ∩ S))
    (let ⟨G₀, hG₀⟩ := hd; ⟨G₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG₀⟩⟩)
  have hG_deg : ∀ v, G.degree v = d v := fun v ↦ by
    rw [← G.ncard_neighborSet v, (Finset.mem_filter.mp hG_mem).2 v]
  have hN0_eq : G.neighborFinset 0 = S := by
    by_contra hne
    have hN0_card : #(G.neighborFinset 0) = k + 1 := by
      rw [card_neighborFinset_eq_degree, hG_deg 0]; rfl
    obtain ⟨u, hu⟩ : (S \ G.neighborFinset 0).Nonempty := Finset.sdiff_nonempty.mpr
      fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨w, hw⟩ : (G.neighborFinset 0 \ S).Nonempty := Finset.sdiff_nonempty.mpr
      fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    rcases Finset.mem_sdiff.mp hu with ⟨huS, huN⟩; rcases Finset.mem_sdiff.mp hw with ⟨hwN, hwS⟩
    have hu_b := (hS_mem u).mp huS; have h0w : G.Adj 0 w := (mem_neighborFinset G 0 w).mp hwN
    have hn0u : ¬ G.Adj 0 u := fun h ↦ huN ((mem_neighborFinset G 0 u).mpr h)
    have h0u : (0 : Fin (n + 1)) ≠ u := fun h ↦ by rw [← h] at hu_b; simp at hu_b
    have hw_gt : k + 1 < w.1 := by
      have := Nat.pos_of_ne_zero fun h ↦ h0w.ne (Fin.ext h.symm)
      have := (hS_mem w).not.mp hwS; omega
    have huw : u ≠ w := fun h ↦ by subst h; omega
    let A := (G.neighborFinset u).erase w; let B := ((G.neighborFinset w).erase 0).erase u
    have h0w_mem : (0 : Fin (n + 1)) ∈ G.neighborFinset w :=
      (mem_neighborFinset G w 0).mpr h0w.symm
    have hB_lt_A : #B < #A := by
      have hle_deg : #(G.neighborFinset w) ≤ #(G.neighborFinset u) := by
        rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hG_deg w, hG_deg u]
        exact hanti (Fin.le_def.mpr (by omega))
      by_cases huw_adj : G.Adj u w
      · have hw_u := (mem_neighborFinset G u w).mpr huw_adj
        have hu_w0 := Finset.mem_erase.mpr ⟨h0u.symm, (mem_neighborFinset G w u).mpr huw_adj.symm⟩
        have hpos1 : 0 < #((G.neighborFinset w).erase 0) := Finset.card_pos.mpr ⟨u, hu_w0⟩
        rw [Finset.card_erase_of_mem h0w_mem] at hpos1
        rw [Finset.card_erase_of_mem hw_u, Finset.card_erase_of_mem hu_w0,
          Finset.card_erase_of_mem h0w_mem]; omega
      · have hA : #A = #(G.neighborFinset u) := congrArg Finset.card
          (Finset.erase_eq_self.mpr fun h ↦ huw_adj ((mem_neighborFinset G u w).mp h))
        have hB : #B ≤ #(G.neighborFinset w) - 1 :=
          Finset.card_erase_le.trans_eq (Finset.card_erase_of_mem h0w_mem)
        have := Finset.card_pos.mpr ⟨0, h0w_mem⟩; omega
    obtain ⟨z, hz⟩ : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr
      fun hsub ↦ absurd (Finset.card_le_card hsub) (not_le_of_gt hB_lt_A)
    rcases Finset.mem_sdiff.mp hz with ⟨hzA, hzB⟩
    rcases Finset.mem_erase.mp hzA with ⟨hzw, huz'⟩
    have huz : G.Adj u z := (mem_neighborFinset G u z).mp huz'
    have h0z : (0 : Fin (n + 1)) ≠ z := fun h ↦ by subst h; exact hn0u huz.symm
    have hnwz : ¬ G.Adj w z := fun hwz ↦ hzB (Finset.mem_erase.mpr
      ⟨huz.ne.symm, Finset.mem_erase.mpr ⟨h0z.symm, (mem_neighborFinset G w z).mpr hwz⟩⟩)
    let G' := twoSwitch G 0 w u z
    have hsw := twoSwitch_degree G h0w.ne h0u h0z huw.symm hzw.symm huz.ne h0w huz hn0u hnwz
    have hG'_inter : G'.neighborFinset 0 ∩ S = insert u (G.neighborFinset 0 ∩ S) := by
      rw [hsw.1]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim (fun h ↦ Or.inl h) fun ⟨_, hxN⟩ ↦ Or.inr ⟨hxN, hxS⟩,
        fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, h ▸ huS⟩) fun ⟨hxN, hxS⟩ ↦
          ⟨Or.inr ⟨fun h' ↦ hwS (h' ▸ hxS), hxN⟩, hxS⟩⟩
    exact absurd (hG_max G' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦ by
      rw [G'.ncard_neighborSet v, hsw.2 v, hG_deg v]⟩)) (not_le_of_gt (by
      rw [hG'_inter, Finset.card_insert_of_notMem fun h ↦ huN (Finset.mem_inter.mp h).1]
      exact Nat.lt_succ_self _))
  let H : SimpleGraph (Fin n) := G.comap Fin.succ
  let L' := (rest.take (k + 1)).map (· - 1) ++ rest.drop (k + 1)
  have hL'_len : L'.length = n := length_hh_step_raw k rest
  have hH : ∀ j : Fin n, (H.neighborSet j).ncard = L'[j.1]'(by omega) := fun j ↦ by
    let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
    have hmap : (H.neighborFinset j).map emb = (G.neighborFinset j.succ).erase 0 := by
      ext v; simp only [Finset.mem_map, mem_neighborFinset, Finset.mem_erase, H, comap_adj,
        emb, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨i, hi, hv⟩ ↦ hv ▸ ⟨Fin.succ_ne_zero i, hi⟩,
        fun ⟨hv0, hv⟩ ↦ let ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hv0; ⟨i, hi ▸ hv, hi⟩⟩
    have hdg : #(G.neighborFinset j.succ) = rest[j.1] := by
      rw [card_neighborFinset_eq_degree, hG_deg j.succ]; rfl
    rw [H.ncard_neighborSet j, ← card_neighborFinset_eq_degree, ← Finset.card_map emb, hmap,
      getElem_hh_step_raw hk_le j]
    split_ifs with hj
    · rw [Finset.card_erase_of_mem ((mem_neighborFinset G j.succ 0).mpr ((mem_neighborFinset G 0
        j.succ).mp (hN0_eq ▸ (hS_mem j.succ).mpr ⟨by simp, by simpa using hj⟩)).symm), hdg]
    · rw [Finset.erase_eq_self.mpr fun h0 ↦ absurd ((hS_mem j.succ).mp (hN0_eq ▸
        (mem_neighborFinset G 0 j.succ).mpr ((mem_neighborFinset G j.succ 0).mp h0).symm)).2 (by
        simp; omega), hdg]
  rw [hhStepList_of_head_succ hsort]
  refine (isGraphicalList_perm (sortDesc_perm L')).mpr ?_
  rw [isGraphicalList_def, show (fun i : Fin L'.length ↦ L'[i]) =
    (fun j : Fin n ↦ L'[j.1]'(by omega)) ∘ finCongr hL'_len from rfl, isGraphical_comp_equiv]
  exact ⟨H, hH⟩

/-- **Havel–Hakimi converse lemma**: if `sortDesc L = (k + 1) :: rest`, `k + 1 ≤ rest.length`,
`∀ x ∈ rest.take (k + 1), 1 ≤ x`, and `hhStepList L` is graphical, then `L` is graphical. -/
theorem IsGraphicalList.of_hhStepList {L : List ℕ} {k : ℕ} {rest : List ℕ}
    (hsort : sortDesc L = (k + 1) :: rest) (hk : k + 1 ≤ rest.length)
    (hpos : ∀ x ∈ rest.take (k + 1), 1 ≤ x)
    (hstep : IsGraphicalList (SimpleGraph.hhStepList L)) : IsGraphicalList L := by
  let L' := (rest.take (k + 1)).map (· - 1) ++ rest.drop (k + 1)
  have hL'_len : L'.length = rest.length := length_hh_step_raw k rest
  have hGL' : IsGraphicalList L' := by
    rw [hhStepList_of_head_succ hsort] at hstep
    exact (isGraphicalList_perm (sortDesc_perm L')).mp hstep
  rw [isGraphicalList_def, show (fun i : Fin L'.length ↦ L'[i]) =
    (fun j : Fin rest.length ↦ L'[j.1]'(by omega)) ∘ finCongr hL'_len from rfl,
    isGraphical_comp_equiv] at hGL'
  rcases hGL' with ⟨H, hH⟩
  let G : SimpleGraph (Option (Fin rest.length)) :=
    { Adj := fun a b ↦ match a, b with
        | none, none => False | none, some j => j.1 < k + 1
        | some i, none => i.1 < k + 1 | some i, some j => H.Adj i j
      symm := ⟨fun a b h ↦ by
        rcases a with _ | a <;> rcases b with _ | b <;> first | exact h | exact h.symm⟩
      loopless := ⟨fun a h ↦ by
        cases a with | none => exact h | some i => exact H.loopless.irrefl i h⟩ }
  have hG_none : (G.neighborSet none).ncard = k + 1 := by
    have hset : G.neighborSet none =
        (fun t : Fin (k + 1) ↦ some (Fin.castLE hk t)) '' Set.univ := by
      ext (_ | j) <;> [simp [G]; (simp only [mem_neighborSet, Set.mem_image, Set.mem_univ,
        true_and, Option.some.injEq, G]; exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩,
        fun ⟨t, ht⟩ ↦ ht ▸ t.2⟩)]
    rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ Fin.ext
      (by simpa using congrArg Fin.val (Option.some.inj h))), Set.ncard_univ, Nat.card_fin]
  have hG_some : ∀ j : Fin rest.length, (G.neighborSet (some j)).ncard = rest[j.1] := fun j ↦ by
    have himg : (some '' H.neighborSet j).ncard = L'[j.1]'(by omega) := by
      rw [Set.ncard_image_of_injective _ (@Option.some_injective _), hH j]
    rw [getElem_hh_step_raw hk j] at himg
    by_cases hj : j.1 < k + 1
    · rw [show G.neighborSet (some j) = insert none (some '' H.neighborSet j) from by
        ext (_ | _) <;> simp [G]; omega, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
        himg, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
      have h1 : 1 ≤ rest[j.1] := hpos _ ((List.getElem_take (xs := rest) (j := k + 1)
        (i := j.1)).symm ▸ List.getElem_mem (by
          rw [List.length_take, Nat.min_eq_left hk]; exact hj))
      omega
    · rw [show G.neighborSet (some j) = some '' H.neighborSet j from by
        ext (_ | _) <;> simp [G]; omega, himg, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
  let e : Fin (((k + 1) :: rest).length) ≃ Option (Fin rest.length) :=
    { toFun := Fin.cases none some, invFun := fun x ↦ Option.elim x 0 Fin.succ
      left_inv := Fin.cases rfl fun _ ↦ rfl, right_inv := fun x ↦ by cases x <;> rfl }
  refine (isGraphicalList_perm ((sortDesc_perm L).symm.trans (by rw [hsort]))).mpr ?_
  rw [isGraphicalList_def, show (fun i : Fin (((k + 1) :: rest).length) ↦ ((k + 1) :: rest)[i]) =
    (fun v ↦ (G.neighborSet v).ncard) ∘ e from funext (Fin.cases (by simp [e, hG_none])
      fun j ↦ by simp [e, hG_some j]), isGraphical_comp_equiv]
  exact ⟨G, fun _ ↦ rfl⟩

/-- **Havel–Hakimi theorem (list form)**: `L : List ℕ` is graphical iff `IsHHValidList L`. -/
theorem isGraphicalList_iff_isHHValidList (L : List ℕ) : IsGraphicalList L ↔ IsHHValidList L := by
  suffices h : ∀ n (M : List ℕ), M.length = n → (IsGraphicalList M ↔ IsHHValidList M) from
    h L.length L rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro M hM; cases hs : sortDesc M with
  | nil =>
    rw [sortDesc_eq_nil_iff.mp hs]
    simp only [isHHValidList_nil, iff_true, isGraphicalList_def]; exact ⟨⊥, fun i ↦ i.elim0⟩
  | cons a rest =>
    cases a with
    | zero =>
      simp only [isHHValidList_of_head_zero hs, iff_true]
      have hpw := (List.pairwise_cons.mp (hs ▸ pairwise_ge_sortDesc M)).1
      have hzero : ∀ x ∈ 0 :: rest, x = 0 := fun x hx ↦
        (List.mem_cons.mp hx).elim id fun hx' ↦ by have := hpw x hx'; omega
      refine (isGraphicalList_perm ((sortDesc_perm M).symm.trans (by rw [hs]))).mpr ?_
      rw [isGraphicalList_def, show (fun i : Fin ((0 :: rest).length) ↦ (0 :: rest)[i]) = 0 from
        funext fun i ↦ hzero _ (List.getElem_mem _)]; exact isGraphical_zero
    | succ k =>
      rw [isHHValidList_iff_of_head_succ hs]
      have hlen := length_sortDesc M; rw [hs, List.length_cons] at hlen
      have hstep_len : (hhStepList M).length = rest.length := by
        rw [hhStepList_of_head_succ hs, length_sortDesc, length_hh_step_raw]
      have hih := ih (hhStepList M).length (by omega) (hhStepList M) rfl
      exact ⟨fun hG ↦ let ⟨hk, hpos, hstep⟩ := hG.hhStepList hs; ⟨hk, hpos, hih.mp hstep⟩,
        fun ⟨hk, hpos, hvalid⟩ ↦ IsGraphicalList.of_hhStepList hs hk hpos (hih.mpr hvalid)⟩

/-- **Havel–Hakimi theorem (finite-type form)**: `d : V → ℕ` is graphical iff
`IsHHValidList (sortDegreesDesc d)`. -/
theorem isGraphical_iff_isHHValidList_sortDegreesDesc {V : Type*} [Fintype V] (d : V → ℕ) :
    IsGraphical d ↔ IsHHValidList (sortDegreesDesc d) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hgr : IsGraphical d ↔ IsGraphicalList (List.ofFn (d ∘ e)) := by
    rw [← isGraphical_comp_equiv e d, isGraphicalList_def,
      show (fun i : Fin (List.ofFn (d ∘ e)).length ↦ (List.ofFn (d ∘ e))[i]) =
        (d ∘ e) ∘ finCongr List.length_ofFn from funext fun i ↦ by simp [finCongr]; rfl,
      isGraphical_comp_equiv (finCongr List.length_ofFn)]
  rw [hgr, isGraphicalList_iff_isHHValidList, ← isHHValidList_sortDesc (List.ofFn (d ∘ e)),
    ← sortDegreesDesc_eq_sortDesc_ofFn, sortDegreesDesc_comp_equiv]

/-- If `d : V → ℕ` is graphical, then `sortDegreesDesc d` is Havel–Hakimi valid. -/
theorem IsGraphical.isHHValidList_sortDegreesDesc {V : Type*} [Fintype V] {d : V → ℕ}
    (hd : IsGraphical d) : IsHHValidList (sortDegreesDesc d) :=
  (isGraphical_iff_isHHValidList_sortDegreesDesc d).mp hd

end HavelHakimiTheorem

/-! ### 4. Sequence and Graph Residue -/

section Residue

/-- The **Havel–Hakimi residue** of a finite sequence `d : V → ℕ`. -/
def seqResidue {V : Type*} [Fintype V] (d : V → ℕ) : ℕ := hhResidueList (sortDegreesDesc d)

/-- Definitional unfolding of `SimpleGraph.seqResidue`. -/
theorem seqResidue_def {V : Type*} [Fintype V] (d : V → ℕ) :
    seqResidue d = hhResidueList (sortDegreesDesc d) := by rw [seqResidue]

/-- The **residue** $R(G)$ of a finite simple graph `G` (Fajtlowicz 1988), formulated without
requiring `[DecidableRel G.Adj]`. -/
noncomputable def residue {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  seqResidue fun v ↦ (G.neighborSet v).ncard

/-- Definitional unfolding of `SimpleGraph.residue`. -/
theorem residue_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.residue = seqResidue fun v ↦ (G.neighborSet v).ncard := by rw [residue]

/-- Under decidable adjacency, `G.residue` equals `seqResidue (fun v ↦ G.degree v)`. -/
theorem residue_eq_seqResidue_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.residue = seqResidue fun v ↦ G.degree v := by
  simp_rw [residue_def, G.ncard_neighborSet]

@[simp] theorem seqResidue_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (d : V → ℕ) :
    seqResidue d = 0 := by rw [seqResidue_def, sortDegreesDesc_of_isEmpty, hhResidueList_nil]

@[simp] theorem residue_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.residue = 0 := seqResidue_of_isEmpty _

@[simp, grind =] theorem seqResidue_comp_equiv {V W : Type*} [Fintype V] [Fintype W] (e : W ≃ V)
    (d : V → ℕ) : seqResidue (d ∘ e) = seqResidue d := by
  rw [seqResidue_def, seqResidue_def, sortDegreesDesc_comp_equiv]

/-- Graph isomorphisms preserve the residue. -/
theorem Iso.residue_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : G.residue = H.residue := by
  have hfun : (fun v : V ↦ (G.neighborSet v).ncard) =
      (fun w : W ↦ (H.neighborSet w).ncard) ∘ e.toEquiv := funext fun v ↦ by
    have hset : H.neighborSet (e.toEquiv v) = e.toEquiv '' G.neighborSet v := by
      ext w; simp only [mem_neighborSet, Set.mem_image]
      exact ⟨fun h ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using h), e.apply_symm_apply w⟩,
        fun ⟨u, h, hu⟩ ↦ hu ▸ e.map_adj_iff.mpr h⟩
    rw [Function.comp_apply, hset, Set.ncard_image_of_injective _ e.toEquiv.injective]
  rw [residue_def, hfun, seqResidue_comp_equiv, ← residue_def]

/-- `seqResidue d` never exceeds `Fintype.card V`. -/
theorem seqResidue_le_card {V : Type*} [Fintype V] (d : V → ℕ) :
    seqResidue d ≤ Fintype.card V := by
  rw [seqResidue_def]; exact (hhResidueList_le_length _).trans_eq (length_sortDegreesDesc d)

/-- `G.residue` never exceeds `Fintype.card V`. -/
theorem residue_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.residue ≤ Fintype.card V := seqResidue_le_card _

/-- On a nonempty finite type, any sequence bounded strictly below `Fintype.card V` has strictly
positive `seqResidue`. -/
theorem seqResidue_pos {V : Type*} [Fintype V] [Nonempty V] {d : V → ℕ}
    (hd : ∀ v, d v < Fintype.card V) : 0 < seqResidue d := by
  rw [seqResidue_def]; refine hhResidueList_pos_of_ne_nil ?_ fun x hx ↦ ?_
  · rw [← List.length_pos_iff_ne_nil, length_sortDegreesDesc]; exact Fintype.card_pos
  · rw [length_sortDegreesDesc]; rw [← Multiset.mem_coe, coe_sortDegreesDesc] at hx
    rcases Multiset.mem_map.mp hx with ⟨v, _, rfl⟩; exact hd v

/-- On a nonempty finite vertex type, `0 < G.residue`. -/
theorem residue_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) : 0 < G.residue := by
  classical
  rw [residue_eq_seqResidue_degree]; exact seqResidue_pos fun v ↦ G.degree_lt_card_verts v

@[simp] theorem seqResidue_zero {V : Type*} [Fintype V] :
    seqResidue (0 : V → ℕ) = Fintype.card V := by
  rw [seqResidue_def, show (0 : V → ℕ) = fun _ ↦ 0 from rfl, sortDegreesDesc_const,
    hhResidueList_replicate_zero]

@[simp] theorem residue_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).residue = Fintype.card V := by
  rw [residue_def, show (fun v : V ↦ ((⊥ : SimpleGraph V).neighborSet v).ncard) = 0 from
    funext fun _ ↦ by simp, seqResidue_zero]

private lemma hhResidueList_replicate_succ_self (m : ℕ) :
    hhResidueList (List.replicate (m + 1) m) = 1 :=
  m.rec (hhResidueList_replicate_zero 1) fun m ih ↦ by
    rw [hhResidueList_of_head_succ (by rw [sortDesc_replicate, List.replicate_succ])]
    simpa [List.take_replicate, List.drop_replicate, List.map_replicate] using ih

@[simp] theorem residue_top_of_nonempty {V : Type*} [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).residue = 1 := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := V))
  rw [residue_eq_seqResidue_degree, seqResidue_def,
    show (fun v : V ↦ (⊤ : SimpleGraph V).degree v) = fun _ ↦ Fintype.card V - 1 from
      funext fun _ ↦ by simp, sortDegreesDesc_const, hm]
  simpa using hhResidueList_replicate_succ_self m

end Residue

/-! ### 5. Finite Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Positive witness on `Fin 4`: `[3, 1, 1, 1]` is Havel–Hakimi valid, graphical, and has
residue `3`. -/
theorem isHHValidList_fin4_star_witness :
    Nontrivial (Fin 4) ∧ IsHHValidList [3, 1, 1, 1] ∧ IsGraphicalList [3, 1, 1, 1] ∧
      hhResidueList [3, 1, 1, 1] = 3 := by
  have hs : sortDesc [3, 1, 1, 1] = (2 + 1) :: [1, 1, 1] :=
    sortDesc_eq_self_of_pairwise (by decide)
  have h0 : ([1, 1, 1].take 3).map (· - 1) ++ [1, 1, 1].drop 3 = List.replicate 3 0 := by decide
  have hv : IsHHValidList [3, 1, 1, 1] := by
    rw [isHHValidList_iff_of_head_succ hs]; refine ⟨by simp, by decide, ?_⟩
    rw [hhStepList_of_head_succ hs, h0, sortDesc_replicate]
    exact isHHValidList_of_head_zero (sortDesc_replicate 3 0)
  exact ⟨inferInstance, hv, (isGraphicalList_iff_isHHValidList _).mpr hv,
    by rw [hhResidueList_of_head_succ hs, h0, hhResidueList_replicate_zero]⟩

/-- Negative witness on `Fin 4`: `[3, 3, 2, 0]` fails `IsHHValidList` and is non-graphical. -/
theorem not_isHHValidList_fin4_witness :
    Nontrivial (Fin 4) ∧ ¬ IsHHValidList [3, 3, 2, 0] ∧ ¬ IsGraphicalList [3, 3, 2, 0] := by
  have hnv : ¬ IsHHValidList [3, 3, 2, 0] := by
    rw [isHHValidList_iff_of_head_succ (sortDesc_eq_self_of_pairwise (by decide) :
      sortDesc [3, 3, 2, 0] = (2 + 1) :: [3, 2, 0])]
    rintro ⟨_, hp, _⟩; have := hp 0 (by decide); omega
  exact ⟨inferInstance, hnv, fun h ↦ hnv ((isGraphicalList_iff_isHHValidList _).mp h)⟩

/-- Residue witness on `Fin 4`: `[2, 2, 1, 1]` has Havel–Hakimi residue `2`. -/
theorem hhResidueList_fin4_path_witness :
    Nontrivial (Fin 4) ∧ hhResidueList [2, 2, 1, 1] = 2 := by
  have hs1 : sortDesc [2, 2, 1, 1] = (1 + 1) :: [2, 1, 1] :=
    sortDesc_eq_self_of_pairwise (by decide)
  have hs2 : sortDesc [1, 1, 0] = (0 + 1) :: [1, 0] := sortDesc_eq_self_of_pairwise (by decide)
  refine ⟨inferInstance, ?_⟩
  rw [hhResidueList_of_head_succ hs1, (by decide :
      ([2, 1, 1].take 2).map (· - 1) ++ [2, 1, 1].drop 2 = [1, 0, 1]),
    ← hhResidueList_sortDesc, sortDesc_eq_of_perm (by decide : ([1, 0, 1] : List ℕ) ~ [1, 1, 0]),
    hhResidueList_sortDesc, hhResidueList_of_head_succ hs2, (by decide :
      ([1, 0].take 1).map (· - 1) ++ [1, 0].drop 1 = List.replicate 2 0),
    hhResidueList_replicate_zero]

end Witnesses

end SimpleGraph
