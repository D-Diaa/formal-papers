module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.SetNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import TauCeti.Order.Interval.Set.Fin
import TauCeti.Order.Interval.Set.Subdivision

/-!
# Finite Subdivisions of Intervals

Monotone and strictly monotone finite node families `s : Fin (N + 1) → α` subdividing a closed
interval `[a, b]`, together with cell disjointness, half-open and closed cell covering identities,
subdivision refinement along monotone index maps, telescoping finite sums, and canonical strict
subdivisions separating finite breakpoint sets.

## Main declarations

- `Order.IsIntervalSubdivision`, `Order.isIntervalSubdivision_def`,
  `Order.isIntervalSubdivision_iff`
- `Order.IsStrictIntervalSubdivision`, `Order.isStrictIntervalSubdivision_def`,
  `Order.isStrictIntervalSubdivision_iff`
- `Order.IsStrictIntervalSubdivision.isIntervalSubdivision`,
  `Order.IsStrictIntervalSubdivision.strictMono`,
  `Order.IsIntervalSubdivision.monotone`, `Order.IsIntervalSubdivision.apply_zero`,
  `Order.IsIntervalSubdivision.apply_last`, `Order.IsIntervalSubdivision.le`,
  `Order.IsIntervalSubdivision.mem_Icc`, `Order.IsIntervalSubdivision.apply_castSucc_le_succ`,
  `Order.IsStrictIntervalSubdivision.eq_of_zero`, `Order.IsStrictIntervalSubdivision.lt_of_pos`,
  `Order.IsStrictIntervalSubdivision.apply_castSucc_lt_succ`,
  `Order.IsIntervalSubdivision.pos_of_lt`,
  `Order.isIntervalSubdivision_two_iff`, `Order.isStrictIntervalSubdivision_two_iff`
- `Order.exists_isIntervalSubdivision_int`, `Order.exists_not_isIntervalSubdivision_int`,
  `Order.exists_isStrictIntervalSubdivision_int`,
  `Order.exists_isIntervalSubdivision_not_strict_int`
- `Order.pairwiseDisjoint_Ioo_castSucc_succ`, `Order.pairwiseDisjoint_Ioc_castSucc_succ`,
  `Order.pairwiseDisjoint_Ico_castSucc_succ`
- `Order.IsIntervalSubdivision.iUnion_Ioc_castSucc_succ`,
  `Order.IsIntervalSubdivision.insert_iUnion_Ioc_castSucc_succ`,
  `Order.IsIntervalSubdivision.iUnion_Ico_castSucc_succ`,
  `Order.IsIntervalSubdivision.iUnion_Ico_castSucc_succ_union_singleton`,
  `Order.IsIntervalSubdivision.iUnion_Icc_castSucc_succ`,
  `Order.IsIntervalSubdivision.existsUnique_mem_Ioc`,
  `Order.IsIntervalSubdivision.existsUnique_mem_Ico`
- `Order.IsIntervalSubdivision.comp`, `Order.IsStrictIntervalSubdivision.comp`,
  `Order.Icc_subset_Icc_of_refine`, `Order.Ioc_subset_Ioc_of_refine`,
  `Order.Ico_subset_Ico_of_refine`,
  `Order.biUnion_Ioc_castSucc_succ_of_le`, `Order.biUnion_Ico_castSucc_succ_of_le`
- `Order.sum_sub_apply_succ_castSucc`, `Order.sum_sub_apply_of_endpoints`,
  `Order.sum_filter_sub_apply_of_le`
- `Order.exists_strictIntervalSubdivision_disjoint_finset`
-/

public section

namespace Order

section Preorder

variable {α : Type*} [Preorder α]

/-- A finite family `s : Fin (N + 1) → α` is an interval subdivision of `[a, b]` if `s` is
monotone, starts at `s 0 = a`, and ends at `s (Fin.last N) = b`. -/
def IsIntervalSubdivision {N : ℕ} (s : Fin (N + 1) → α) (a b : α) : Prop :=
  Monotone s ∧ s 0 = a ∧ s (Fin.last N) = b

/-- Definitional expansion of `Order.IsIntervalSubdivision`. -/
theorem isIntervalSubdivision_def {N : ℕ} (s : Fin (N + 1) → α) (a b : α) :
    IsIntervalSubdivision s a b = (Monotone s ∧ s 0 = a ∧ s (Fin.last N) = b) := by
  rfl

/-- Characterization of `Order.IsIntervalSubdivision` by monotonicity and endpoint values. -/
@[simp, grind =]
theorem isIntervalSubdivision_iff {N : ℕ} {s : Fin (N + 1) → α} {a b : α} :
    IsIntervalSubdivision s a b ↔ Monotone s ∧ s 0 = a ∧ s (Fin.last N) = b := by
  rfl

/-- A finite family `s : Fin (N + 1) → α` is a strict interval subdivision of `[a, b]` if `s` is
strictly monotone, starts at `s 0 = a`, and ends at `s (Fin.last N) = b`. -/
def IsStrictIntervalSubdivision {N : ℕ} (s : Fin (N + 1) → α) (a b : α) : Prop :=
  StrictMono s ∧ s 0 = a ∧ s (Fin.last N) = b

/-- Definitional expansion of `Order.IsStrictIntervalSubdivision`. -/
theorem isStrictIntervalSubdivision_def {N : ℕ} (s : Fin (N + 1) → α) (a b : α) :
    IsStrictIntervalSubdivision s a b = (StrictMono s ∧ s 0 = a ∧ s (Fin.last N) = b) := by
  rfl

/-- Characterization of `Order.IsStrictIntervalSubdivision` by strict monotonicity and endpoint
values. -/
@[simp, grind =]
theorem isStrictIntervalSubdivision_iff {N : ℕ} {s : Fin (N + 1) → α} {a b : α} :
    IsStrictIntervalSubdivision s a b ↔ StrictMono s ∧ s 0 = a ∧ s (Fin.last N) = b := by
  rfl

/-- Every strict interval subdivision of `[a, b]` is an interval subdivision of `[a, b]`. -/
theorem IsStrictIntervalSubdivision.isIntervalSubdivision {N : ℕ} {s : Fin (N + 1) → α}
    {a b : α} (hs : IsStrictIntervalSubdivision s a b) :
    IsIntervalSubdivision s a b :=
  ⟨hs.1.monotone, hs.2.1, hs.2.2⟩

/-- Strict monotonicity of the node map of a strict interval subdivision. -/
theorem IsStrictIntervalSubdivision.strictMono {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsStrictIntervalSubdivision s a b) :
    StrictMono s :=
  hs.1

/-- Monotonicity of the node map of an interval subdivision. -/
theorem IsIntervalSubdivision.monotone {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsIntervalSubdivision s a b) :
    Monotone s :=
  hs.1

/-- An interval subdivision of `[a, b]` maps index `0` to `a`. -/
theorem IsIntervalSubdivision.apply_zero {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsIntervalSubdivision s a b) :
    s 0 = a :=
  hs.2.1

/-- An interval subdivision of `[a, b]` maps `Fin.last N` to `b`. -/
theorem IsIntervalSubdivision.apply_last {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsIntervalSubdivision s a b) :
    s (Fin.last N) = b :=
  hs.2.2

/-- If `[a, b]` admits an interval subdivision, then `a ≤ b`. -/
theorem IsIntervalSubdivision.le {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsIntervalSubdivision s a b) :
    a ≤ b :=
  hs.apply_zero ▸ hs.apply_last ▸ hs.monotone (Fin.zero_le _)

/-- Every node of an interval subdivision of `[a, b]` belongs to `Set.Icc a b`. -/
theorem IsIntervalSubdivision.mem_Icc {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsIntervalSubdivision s a b) (i : Fin (N + 1)) :
    s i ∈ Set.Icc a b :=
  hs.monotone.mem_Icc_of_map_zero_of_map_last hs.apply_zero hs.apply_last i

/-- Successive nodes of an interval subdivision are ordered by `≤`. -/
theorem IsIntervalSubdivision.apply_castSucc_le_succ {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsIntervalSubdivision s a b) (i : Fin N) :
    s i.castSucc ≤ s i.succ :=
  hs.monotone (Fin.castSucc_le_succ i)

/-- A strict interval subdivision with `N = 0` cells forces `a = b`. -/
theorem IsStrictIntervalSubdivision.eq_of_zero {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsStrictIntervalSubdivision s a b) (hN : N = 0) :
    a = b := by
  have h0 : (0 : Fin (N + 1)) = Fin.last N := Fin.ext (by simp [hN])
  exact hs.2.1.symm.trans ((congrArg s h0).trans hs.2.2)

/-- A strict interval subdivision with `0 < N` cells satisfies `a < b`. -/
theorem IsStrictIntervalSubdivision.lt_of_pos {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsStrictIntervalSubdivision s a b) (hN : 0 < N) :
    a < b := by
  have hlt : (0 : Fin (N + 1)) < Fin.last N := by
    rw [Fin.lt_def]
    simpa using hN
  exact hs.2.1 ▸ hs.2.2 ▸ hs.strictMono hlt

/-- Successive nodes of a strict interval subdivision are strictly ordered. -/
theorem IsStrictIntervalSubdivision.apply_castSucc_lt_succ {N : ℕ} {s : Fin (N + 1) → α}
    {a b : α} (hs : IsStrictIntervalSubdivision s a b) (i : Fin N) :
    s i.castSucc < s i.succ :=
  hs.strictMono i.castSucc_lt_succ

/-- The two-point family sending `0` to `a` and `1` to `b` is an interval subdivision of `[a, b]`
if and only if `a ≤ b`. -/
theorem isIntervalSubdivision_two_iff {a b : α} :
    IsIntervalSubdivision (fun i : Fin 2 ↦ if i = 0 then a else b) a b ↔ a ≤ b := by
  refine ⟨IsIntervalSubdivision.le, fun hab ↦ ⟨?_, rfl, rfl⟩⟩
  rw [Monotone, Fin.forall_fin_two]
  refine ⟨Fin.forall_fin_two.2 ⟨fun _ ↦ le_rfl, fun _ ↦ ?_⟩,
    Fin.forall_fin_two.2 ⟨fun h ↦ absurd h (by decide), fun _ ↦ le_rfl⟩⟩
  simpa using hab

/-- The two-point family sending `0` to `a` and `1` to `b` is a strict interval subdivision of
`[a, b]` if and only if `a < b`. -/
theorem isStrictIntervalSubdivision_two_iff {a b : α} :
    IsStrictIntervalSubdivision (fun i : Fin 2 ↦ if i = 0 then a else b) a b ↔ a < b := by
  refine ⟨fun hs ↦ hs.lt_of_pos Nat.one_pos, fun hab ↦ ⟨?_, rfl, rfl⟩⟩
  rw [StrictMono, Fin.forall_fin_two]
  refine ⟨Fin.forall_fin_two.2 ⟨fun h ↦ (lt_irrefl 0 h).elim, fun _ ↦ ?_⟩,
    Fin.forall_fin_two.2 ⟨fun h ↦ absurd h (by decide), fun h ↦ (lt_irrefl 1 h).elim⟩⟩
  simpa using hab

private lemma disjoint_Ioc_of_lt {N : ℕ} {s : Fin (N + 1) → α} (hs : Monotone s)
    {i j : Fin N} (hij : i < j) :
    Disjoint (Set.Ioc (s i.castSucc) (s i.succ)) (Set.Ioc (s j.castSucc) (s j.succ)) := by
  have hle : i.succ ≤ j.castSucc := by
    rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
    rw [Fin.lt_def] at hij
    omega
  have hsi : s i.succ ≤ s j.castSucc := hs hle
  exact Set.disjoint_left.2 fun x hxi hxj ↦ lt_irrefl x ((hxi.2.trans hsi).trans_lt hxj.1)

private lemma disjoint_Ico_of_lt {N : ℕ} {s : Fin (N + 1) → α} (hs : Monotone s)
    {i j : Fin N} (hij : i < j) :
    Disjoint (Set.Ico (s i.castSucc) (s i.succ)) (Set.Ico (s j.castSucc) (s j.succ)) := by
  have hle : i.succ ≤ j.castSucc := by
    rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
    rw [Fin.lt_def] at hij
    omega
  have hsi : s i.succ ≤ s j.castSucc := hs hle
  exact Set.disjoint_left.2 fun x hxi hxj ↦ lt_irrefl x ((hxi.2.trans_le hsi).trans_le hxj.1)

/-- Consecutive left-open half-open cells `(s i.castSucc, s i.succ]` of a monotone family `s`
are pairwise disjoint. -/
theorem pairwiseDisjoint_Ioc_castSucc_succ {N : ℕ} {s : Fin (N + 1) → α} (hs : Monotone s) :
    (Set.univ : Set (Fin N)).PairwiseDisjoint
      fun i : Fin N ↦ Set.Ioc (s i.castSucc) (s i.succ) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_Ioc_of_lt hs hlt
  · exact (disjoint_Ioc_of_lt hs hgt).symm

/-- Consecutive right-open half-open cells `[s i.castSucc, s i.succ)` of a monotone family `s`
are pairwise disjoint. -/
theorem pairwiseDisjoint_Ico_castSucc_succ {N : ℕ} {s : Fin (N + 1) → α} (hs : Monotone s) :
    (Set.univ : Set (Fin N)).PairwiseDisjoint
      fun i : Fin N ↦ Set.Ico (s i.castSucc) (s i.succ) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_Ico_of_lt hs hlt
  · exact (disjoint_Ico_of_lt hs hgt).symm

/-- Consecutive open cells `(s i.castSucc, s i.succ)` of a monotone family `s` are pairwise
disjoint. -/
theorem pairwiseDisjoint_Ioo_castSucc_succ {N : ℕ} {s : Fin (N + 1) → α} (hs : Monotone s) :
    (Set.univ : Set (Fin N)).PairwiseDisjoint
      fun i : Fin N ↦ Set.Ioo (s i.castSucc) (s i.succ) :=
  (pairwiseDisjoint_Ioc_castSucc_succ hs).mono fun _ ↦ Set.Ioo_subset_Ioc_self

/-- Precomposing an interval subdivision of `[a, b]` with an endpoint-preserving monotone map on
indices produces a coarsened interval subdivision of `[a, b]`. -/
theorem IsIntervalSubdivision.comp {M N : ℕ} {t : Fin (M + 1) → α} {a b : α}
    {r : Fin (N + 1) → Fin (M + 1)} (ht : IsIntervalSubdivision t a b)
    (hr : IsIntervalSubdivision r 0 (Fin.last M)) :
    IsIntervalSubdivision (t ∘ r) a b :=
  ⟨ht.monotone.comp hr.monotone, by simp [hr.apply_zero, ht.apply_zero],
    by simp [hr.apply_last, ht.apply_last]⟩

/-- Precomposing a strict interval subdivision of `[a, b]` with an endpoint-preserving strictly
monotone map on indices produces a coarsened strict interval subdivision of `[a, b]`. -/
theorem IsStrictIntervalSubdivision.comp {M N : ℕ} {t : Fin (M + 1) → α} {a b : α}
    {r : Fin (N + 1) → Fin (M + 1)} (ht : IsStrictIntervalSubdivision t a b)
    (hr : IsStrictIntervalSubdivision r 0 (Fin.last M)) :
    IsStrictIntervalSubdivision (t ∘ r) a b :=
  ⟨ht.strictMono.comp hr.strictMono,
    by simp [hr.isIntervalSubdivision.apply_zero, ht.isIntervalSubdivision.apply_zero],
    by simp [hr.isIntervalSubdivision.apply_last, ht.isIntervalSubdivision.apply_last]⟩

/-- Every fine closed cell indexed between `r i.castSucc` and `r i.succ` lies inside the
corresponding coarse closed cell of a monotone family `t`. -/
theorem Icc_subset_Icc_of_refine {M N : ℕ} {t : Fin (M + 1) → α} {r : Fin (N + 1) → Fin (M + 1)}
    {i : Fin N} {j : Fin M} (ht : Monotone t) (hlo : r i.castSucc ≤ j.castSucc)
    (hhi : j.succ ≤ r i.succ) :
    Set.Icc (t j.castSucc) (t j.succ) ⊆ Set.Icc (t (r i.castSucc)) (t (r i.succ)) :=
  Set.Icc_subset_Icc (ht hlo) (ht hhi)

/-- Every fine left-open cell indexed between `r i.castSucc` and `r i.succ` lies inside the
corresponding coarse left-open cell of a monotone family `t`. -/
theorem Ioc_subset_Ioc_of_refine {M N : ℕ} {t : Fin (M + 1) → α} {r : Fin (N + 1) → Fin (M + 1)}
    {i : Fin N} {j : Fin M} (ht : Monotone t) (hlo : r i.castSucc ≤ j.castSucc)
    (hhi : j.succ ≤ r i.succ) :
    Set.Ioc (t j.castSucc) (t j.succ) ⊆ Set.Ioc (t (r i.castSucc)) (t (r i.succ)) :=
  Set.Ioc_subset_Ioc (ht hlo) (ht hhi)

/-- Every fine right-open cell indexed between `r i.castSucc` and `r i.succ` lies inside the
corresponding coarse right-open cell of a monotone family `t`. -/
theorem Ico_subset_Ico_of_refine {M N : ℕ} {t : Fin (M + 1) → α} {r : Fin (N + 1) → Fin (M + 1)}
    {i : Fin N} {j : Fin M} (ht : Monotone t) (hlo : r i.castSucc ≤ j.castSucc)
    (hhi : j.succ ≤ r i.succ) :
    Set.Ico (t j.castSucc) (t j.succ) ⊆ Set.Ico (t (r i.castSucc)) (t (r i.succ)) :=
  Set.Ico_subset_Ico (ht hlo) (ht hhi)

end Preorder

section PartialOrder

variable {α : Type*} [PartialOrder α]

/-- In a partial order, any interval subdivision of `[a, b]` with `a < b` has at least one cell
(`0 < N`). -/
theorem IsIntervalSubdivision.pos_of_lt {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsIntervalSubdivision s a b) (hab : a < b) :
    0 < N := by
  refine Nat.pos_of_ne_zero fun hN ↦ hab.ne ?_
  have h0 : (0 : Fin (N + 1)) = Fin.last N := Fin.ext (by simp [hN])
  exact hs.apply_zero.symm.trans ((congrArg s h0).trans hs.apply_last)

end PartialOrder

section Witnesses

/-- Non-vacuity witness: `[0, 1]` in `ℤ` admits a 1-cell interval subdivision. -/
theorem exists_isIntervalSubdivision_int :
    ∃ s : Fin 2 → ℤ, IsIntervalSubdivision s 0 1 :=
  ⟨fun i ↦ if i = 0 then 0 else 1, isIntervalSubdivision_two_iff.2 (by omega)⟩

/-- Non-tautology witness: a constant family on `Fin 2 → ℤ` is not an interval subdivision of
`[0, 1]`. -/
theorem exists_not_isIntervalSubdivision_int :
    ∃ s : Fin 2 → ℤ, ¬ IsIntervalSubdivision s 0 1 :=
  ⟨fun _ ↦ 0, fun hs ↦ by have h := hs.apply_last; omega⟩

/-- Non-vacuity witness: `[0, 1]` in `ℤ` admits a 1-cell strict interval subdivision. -/
theorem exists_isStrictIntervalSubdivision_int :
    ∃ s : Fin 2 → ℤ, IsStrictIntervalSubdivision s 0 1 :=
  ⟨fun i ↦ if i = 0 then 0 else 1, isStrictIntervalSubdivision_two_iff.2 (by omega)⟩

/-- Non-tautology witness separating `IsIntervalSubdivision` from `IsStrictIntervalSubdivision`
on `ℤ`: duplicating an endpoint produces a non-strict interval subdivision. -/
theorem exists_isIntervalSubdivision_not_strict_int :
    ∃ s : Fin 3 → ℤ, IsIntervalSubdivision s 0 1 ∧ ¬ IsStrictIntervalSubdivision s 0 1 := by
  refine ⟨fun i ↦ if i.val < 2 then 0 else 1, ⟨?_, rfl, rfl⟩, fun hs ↦ ?_⟩
  · intro i j hij
    rw [Fin.le_iff_val_le_val] at hij
    dsimp only
    split_ifs with hi hj
    · exact le_rfl
    · omega
    · omega
    · exact le_rfl
  · have hlt := hs.apply_castSucc_lt_succ ⟨0, by decide⟩
    simp at hlt

end Witnesses

/-! ### Private index-block helpers via `Fin.intervalOrderEmb` -/

private theorem refineBlockBound {M N : ℕ} (r : Fin (N + 1) → Fin (M + 1)) (i : Fin N) :
    (r i.castSucc).val + (((r i.succ).val - (r i.castSucc).val) + 1) ≤ M + 1 := by
  have := (r i.castSucc).isLt
  have := (r i.succ).isLt
  omega

private def refineNodeEmb {M N : ℕ} (r : Fin (N + 1) → Fin (M + 1)) (i : Fin N) :
    Fin (((r i.succ).val - (r i.castSucc).val) + 1) ↪o Fin (M + 1) :=
  Fin.intervalOrderEmb (r i.castSucc).val (refineBlockBound r i)

private lemma refineNodeEmb_zero {M N : ℕ} (r : Fin (N + 1) → Fin (M + 1)) (i : Fin N) :
    refineNodeEmb r i 0 = r i.castSucc :=
  Fin.ext (by simp [refineNodeEmb])

private lemma refineNodeEmb_last {M N : ℕ} {r : Fin (N + 1) → Fin (M + 1)} {i : Fin N}
    (hri : r i.castSucc ≤ r i.succ) :
    refineNodeEmb r i (Fin.last ((r i.succ).val - (r i.castSucc).val)) = r i.succ := by
  apply Fin.ext
  rw [refineNodeEmb, Fin.intervalOrderEmb_apply_val, Fin.val_last]
  exact Nat.add_sub_of_le (Fin.le_iff_val_le_val.mp hri)

private def refineCellIdx {M N : ℕ} (r : Fin (N + 1) → Fin (M + 1)) (i : Fin N)
    (k : Fin ((r i.succ).val - (r i.castSucc).val)) : Fin M :=
  ⟨(r i.castSucc).val + k.val, by
    have := k.isLt
    have := (r i.succ).isLt
    omega⟩

private lemma refineCellIdx_castSucc {M N : ℕ} (r : Fin (N + 1) → Fin (M + 1)) (i : Fin N)
    (k : Fin ((r i.succ).val - (r i.castSucc).val)) :
    (refineCellIdx r i k).castSucc = refineNodeEmb r i k.castSucc :=
  Fin.ext (by simp [refineCellIdx, refineNodeEmb])

private lemma refineCellIdx_succ {M N : ℕ} (r : Fin (N + 1) → Fin (M + 1)) (i : Fin N)
    (k : Fin ((r i.succ).val - (r i.castSucc).val)) :
    (refineCellIdx r i k).succ = refineNodeEmb r i k.succ := by
  apply Fin.ext
  simp only [refineCellIdx, refineNodeEmb, Fin.val_succ, Fin.intervalOrderEmb_apply_val]
  omega

private lemma refineCellIdx_bounds {M N : ℕ} (r : Fin (N + 1) → Fin (M + 1)) (i : Fin N)
    (k : Fin ((r i.succ).val - (r i.castSucc).val)) :
    r i.castSucc ≤ (refineCellIdx r i k).castSucc ∧ (refineCellIdx r i k).succ ≤ r i.succ := by
  rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]
  dsimp only [refineCellIdx]
  have := k.isLt
  omega

private lemma refineCellIdx_injective {M N : ℕ} (r : Fin (N + 1) → Fin (M + 1)) (i : Fin N) :
    Function.Injective (refineCellIdx r i) := by
  intro k₁ k₂ hk
  apply Fin.ext
  have hv := congrArg Fin.val hk
  dsimp only [refineCellIdx] at hv
  omega

private lemma exists_refineCellIdx_eq {M N : ℕ} {r : Fin (N + 1) → Fin (M + 1)} {i : Fin N}
    {j : Fin M} (hj : r i.castSucc ≤ j.castSucc ∧ j.succ ≤ r i.succ) :
    ∃ k : Fin ((r i.succ).val - (r i.castSucc).val), refineCellIdx r i k = j := by
  rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ] at hj
  refine ⟨⟨j.val - (r i.castSucc).val, by omega⟩, Fin.ext ?_⟩
  dsimp only [refineCellIdx]
  omega

private lemma iUnion_fin_castSucc {β : Type*} {n : ℕ} (g : Fin (n + 1) → Set β) :
    (⋃ i : Fin (n + 1), g i) = (⋃ i : Fin n, g i.castSucc) ∪ g (Fin.last n) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨i, hi⟩
    exact Fin.lastCases (fun h ↦ Or.inr h) (fun k hk ↦ Or.inl ⟨k, hk⟩) i hi
  · rintro (⟨k, hk⟩ | hl)
    · exact ⟨k.castSucc, hk⟩
    · exact ⟨Fin.last n, hl⟩

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- Left-open half-open cells `(s i.castSucc, s i.succ]` of an interval subdivision of `[a, b]`
partition `Set.Ioc a b` (including in the degenerate case `N = 0`). -/
theorem IsIntervalSubdivision.iUnion_Ioc_castSucc_succ {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsIntervalSubdivision s a b) :
    (⋃ i : Fin N, Set.Ioc (s i.castSucc) (s i.succ)) = Set.Ioc a b := by
  induction N generalizing b with
  | zero =>
    have hab : a = b := hs.apply_zero.symm.trans hs.apply_last
    simp [hab]
  | succ N ih =>
    let s' : Fin (N + 1) → α := fun k ↦ s k.castSucc
    have hmono_cast : Monotone (Fin.castSucc : Fin (N + 1) → Fin (N + 2)) :=
      fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.2 h
    have hs' : IsIntervalSubdivision s' a (s (Fin.last N).castSucc) :=
      ⟨hs.monotone.comp hmono_cast, hs.apply_zero, rfl⟩
    rw [iUnion_fin_castSucc]
    have hcongr : (⋃ i : Fin N, Set.Ioc (s i.castSucc.castSucc) (s i.castSucc.succ)) =
        ⋃ i : Fin N, Set.Ioc (s' i.castSucc) (s' i.succ) :=
      Set.iUnion_congr fun i ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih hs', Fin.succ_last, hs.apply_last]
    exact Set.Ioc_union_Ioc_eq_Ioc hs'.le
      (hs.apply_last ▸ hs.apply_castSucc_le_succ (Fin.last N))

/-- Inserting the left endpoint `a` into the union of left-open cells of an interval subdivision
of `[a, b]` recovers `Set.Icc a b`. -/
theorem IsIntervalSubdivision.insert_iUnion_Ioc_castSucc_succ {N : ℕ} {s : Fin (N + 1) → α}
    {a b : α} (hs : IsIntervalSubdivision s a b) :
    insert a (⋃ i : Fin N, Set.Ioc (s i.castSucc) (s i.succ)) = Set.Icc a b := by
  rw [hs.iUnion_Ioc_castSucc_succ, Set.insert_eq, Set.union_comm, Set.Ioc_union_left hs.le]

/-- Right-open half-open cells `[s i.castSucc, s i.succ)` of an interval subdivision of `[a, b]`
partition `Set.Ico a b` (including in the degenerate case `N = 0`). -/
theorem IsIntervalSubdivision.iUnion_Ico_castSucc_succ {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsIntervalSubdivision s a b) :
    (⋃ i : Fin N, Set.Ico (s i.castSucc) (s i.succ)) = Set.Ico a b := by
  induction N generalizing b with
  | zero =>
    have hab : a = b := hs.apply_zero.symm.trans hs.apply_last
    simp [hab]
  | succ N ih =>
    let s' : Fin (N + 1) → α := fun k ↦ s k.castSucc
    have hmono_cast : Monotone (Fin.castSucc : Fin (N + 1) → Fin (N + 2)) :=
      fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.2 h
    have hs' : IsIntervalSubdivision s' a (s (Fin.last N).castSucc) :=
      ⟨hs.monotone.comp hmono_cast, hs.apply_zero, rfl⟩
    rw [iUnion_fin_castSucc]
    have hcongr : (⋃ i : Fin N, Set.Ico (s i.castSucc.castSucc) (s i.castSucc.succ)) =
        ⋃ i : Fin N, Set.Ico (s' i.castSucc) (s' i.succ) :=
      Set.iUnion_congr fun i ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih hs', Fin.succ_last, hs.apply_last]
    exact Set.Ico_union_Ico_eq_Ico hs'.le
      (hs.apply_last ▸ hs.apply_castSucc_le_succ (Fin.last N))

/-- Taking the union of the right-open cells of an interval subdivision of `[a, b]` with `{b}`
recovers `Set.Icc a b`. -/
theorem IsIntervalSubdivision.iUnion_Ico_castSucc_succ_union_singleton {N : ℕ}
    {s : Fin (N + 1) → α} {a b : α} (hs : IsIntervalSubdivision s a b) :
    (⋃ i : Fin N, Set.Ico (s i.castSucc) (s i.succ)) ∪ {b} = Set.Icc a b := by
  rw [hs.iUnion_Ico_castSucc_succ, Set.Ico_union_right hs.le]

/-- Closed cells `[s i.castSucc, s i.succ]` of an interval subdivision with `0 < N` cover
`Set.Icc a b`. -/
theorem IsIntervalSubdivision.iUnion_Icc_castSucc_succ {N : ℕ} {s : Fin (N + 1) → α} {a b : α}
    (hs : IsIntervalSubdivision s a b) (hN : 0 < N) :
    (⋃ i : Fin N, Set.Icc (s i.castSucc) (s i.succ)) = Set.Icc a b := by
  refine Set.Subset.antisymm
    (Set.iUnion_subset fun i ↦ Set.Icc_subset_Icc (hs.mem_Icc i.castSucc).1 (hs.mem_Icc i.succ).2)
    fun x hx ↦ ?_
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · refine Set.mem_iUnion.2 ⟨⟨0, hN⟩, ?_⟩
    have h0 : (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
    exact ⟨by rw [h0, hs.apply_zero], hs.apply_zero ▸ h0 ▸ hs.apply_castSucc_le_succ ⟨0, hN⟩⟩
  · have hxIoc : x ∈ Set.Ioc a b := ⟨hax, hx.2⟩
    rw [← hs.iUnion_Ioc_castSucc_succ, Set.mem_iUnion] at hxIoc
    obtain ⟨i, hi⟩ := hxIoc
    exact Set.mem_iUnion.2 ⟨i, Set.Ioc_subset_Icc_self hi⟩

/-- Every `x ∈ Set.Ioc a b` belongs to a unique left-open cell `(s i.castSucc, s i.succ]` of an
interval subdivision `s` of `[a, b]`. -/
theorem IsIntervalSubdivision.existsUnique_mem_Ioc {N : ℕ} {s : Fin (N + 1) → α} {a b x : α}
    (hs : IsIntervalSubdivision s a b) (hx : x ∈ Set.Ioc a b) :
    ∃! i : Fin N, x ∈ Set.Ioc (s i.castSucc) (s i.succ) := by
  rw [← hs.iUnion_Ioc_castSucc_succ, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Set.disjoint_left.1
    (pairwiseDisjoint_Ioc_castSucc_succ hs.monotone trivial trivial hji) hj hi

/-- Every `x ∈ Set.Ico a b` belongs to a unique right-open cell `[s i.castSucc, s i.succ)` of an
interval subdivision `s` of `[a, b]`. -/
theorem IsIntervalSubdivision.existsUnique_mem_Ico {N : ℕ} {s : Fin (N + 1) → α} {a b x : α}
    (hs : IsIntervalSubdivision s a b) (hx : x ∈ Set.Ico a b) :
    ∃! i : Fin N, x ∈ Set.Ico (s i.castSucc) (s i.succ) := by
  rw [← hs.iUnion_Ico_castSucc_succ, Set.mem_iUnion] at hx
  obtain ⟨i, hi⟩ := hx
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact Set.disjoint_left.1
    (pairwiseDisjoint_Ico_castSucc_succ hs.monotone trivial trivial hji) hj hi

/-- In a linear order, every coarse left-open cell `(t (r i.castSucc), t (r i.succ)]` with
`r i.castSucc ≤ r i.succ` decomposes into the union of fine left-open cells indexed between
`r i.castSucc` and `r i.succ`. -/
theorem biUnion_Ioc_castSucc_succ_of_le {M N : ℕ} {t : Fin (M + 1) → α}
    {r : Fin (N + 1) → Fin (M + 1)} {i : Fin N} (ht : Monotone t)
    (hri : r i.castSucc ≤ r i.succ) :
    (⋃ j ∈ {j : Fin M | r i.castSucc ≤ j.castSucc ∧ j.succ ≤ r i.succ},
      Set.Ioc (t j.castSucc) (t j.succ)) = Set.Ioc (t (r i.castSucc)) (t (r i.succ)) := by
  let u : Fin (((r i.succ).val - (r i.castSucc).val) + 1) → α := t ∘ refineNodeEmb r i
  have hu : IsIntervalSubdivision u (t (r i.castSucc)) (t (r i.succ)) :=
    ⟨ht.comp (refineNodeEmb r i).monotone,
      congrArg t (refineNodeEmb_zero r i), congrArg t (refineNodeEmb_last hri)⟩
  rw [← hu.iUnion_Ioc_castSucc_succ]
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨j, hj, hx⟩
    obtain ⟨k, rfl⟩ := exists_refineCellIdx_eq hj
    exact ⟨k, by simpa only [u, Function.comp_apply, refineCellIdx_castSucc,
      refineCellIdx_succ] using hx⟩
  · rintro ⟨k, hx⟩
    exact ⟨refineCellIdx r i k, refineCellIdx_bounds r i k, by
      simpa only [u, Function.comp_apply, refineCellIdx_castSucc, refineCellIdx_succ] using hx⟩

/-- In a linear order, every coarse right-open cell `[t (r i.castSucc), t (r i.succ))` with
`r i.castSucc ≤ r i.succ` decomposes into the union of fine right-open cells indexed between
`r i.castSucc` and `r i.succ`. -/
theorem biUnion_Ico_castSucc_succ_of_le {M N : ℕ} {t : Fin (M + 1) → α}
    {r : Fin (N + 1) → Fin (M + 1)} {i : Fin N} (ht : Monotone t)
    (hri : r i.castSucc ≤ r i.succ) :
    (⋃ j ∈ {j : Fin M | r i.castSucc ≤ j.castSucc ∧ j.succ ≤ r i.succ},
      Set.Ico (t j.castSucc) (t j.succ)) = Set.Ico (t (r i.castSucc)) (t (r i.succ)) := by
  let u : Fin (((r i.succ).val - (r i.castSucc).val) + 1) → α := t ∘ refineNodeEmb r i
  have hu : IsIntervalSubdivision u (t (r i.castSucc)) (t (r i.succ)) :=
    ⟨ht.comp (refineNodeEmb r i).monotone,
      congrArg t (refineNodeEmb_zero r i), congrArg t (refineNodeEmb_last hri)⟩
  rw [← hu.iUnion_Ico_castSucc_succ]
  ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨j, hj, hx⟩
    obtain ⟨k, rfl⟩ := exists_refineCellIdx_eq hj
    exact ⟨k, by simpa only [u, Function.comp_apply, refineCellIdx_castSucc,
      refineCellIdx_succ] using hx⟩
  · rintro ⟨k, hx⟩
    exact ⟨refineCellIdx r i k, refineCellIdx_bounds r i k, by
      simpa only [u, Function.comp_apply, refineCellIdx_castSucc, refineCellIdx_succ] using hx⟩

/-- Given `a < b` in a linear order and any finite set `P` of breakpoints, there exists a strict
interval subdivision `s` of `[a, b]` with `0 < N` cells whose nodes include all points of
`P ∩ [a, b]` and whose open cells `(s i.castSucc, s i.succ)` are disjoint from `P`. -/
theorem exists_strictIntervalSubdivision_disjoint_finset {a b : α} (hab : a < b) (P : Finset α) :
    ∃ (N : ℕ) (s : Fin (N + 1) → α), 0 < N ∧ IsStrictIntervalSubdivision s a b ∧
      (∀ p ∈ P, p ∈ Set.Icc a b → p ∈ Set.range s) ∧
      ∀ i : Fin N, Disjoint (↑P : Set α) (Set.Ioo (s i.castSucc) (s i.succ)) := by
  let Q : Finset α := insert a (insert b (P.filter fun p ↦ a ≤ p ∧ p ≤ b))
  have haQ : a ∈ Q := Finset.mem_insert_self a _
  have hbQ : b ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hcard : 1 < Q.card := Finset.one_lt_card.2 ⟨a, haQ, b, hbQ, hab.ne⟩
  let N : ℕ := Q.card - 1
  have hN : 0 < N := by omega
  have hQN : Q.card = N + 1 := by omega
  let s : Fin (N + 1) → α := Q.orderEmbOfFin hQN
  have hQ_bounds : ∀ q ∈ Q, a ≤ q ∧ q ≤ b := by
    intro q hq
    simp only [Q, Finset.mem_insert, Finset.mem_filter] at hq
    rcases hq with rfl | rfl | ⟨_, haq, hqb⟩
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨haq, hqb⟩
  have hs0 : s 0 = a := by
    have hz : s ⟨0, Nat.succ_pos N⟩ = Q.min' ⟨a, haQ⟩ :=
      Finset.orderEmbOfFin_zero hQN (Nat.succ_pos N)
    exact hz.trans
      (le_antisymm (Q.min'_le a haQ) (Q.le_min' ⟨a, haQ⟩ a fun q hq ↦ (hQ_bounds q hq).1))
  have hslast : s (Fin.last N) = b := by
    have hl : s ⟨(N + 1) - 1, Nat.sub_lt (Nat.succ_pos N) Nat.one_pos⟩ = Q.max' ⟨b, hbQ⟩ :=
      Finset.orderEmbOfFin_last hQN (Nat.succ_pos N)
    exact hl.trans
      (le_antisymm (Q.max'_le ⟨b, hbQ⟩ b fun q hq ↦ (hQ_bounds q hq).2) (Q.le_max' b hbQ))
  have hs : IsStrictIntervalSubdivision s a b := ⟨(Q.orderEmbOfFin hQN).strictMono, hs0, hslast⟩
  have hrange : ∀ p ∈ P, p ∈ Set.Icc a b → p ∈ Set.range s := by
    intro p hp hpIcc
    rw [Finset.range_orderEmbOfFin Q hQN, Finset.mem_coe]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hp, hpIcc⟩))
  refine ⟨N, s, hN, hs, hrange, fun i ↦ Set.disjoint_left.2 fun p hpP hpIoo ↦ ?_⟩
  have hpIcc : p ∈ Set.Icc a b :=
    ⟨((hs.isIntervalSubdivision.mem_Icc i.castSucc).1.trans_lt hpIoo.1).le,
      (hpIoo.2.trans_le (hs.isIntervalSubdivision.mem_Icc i.succ).2).le⟩
  obtain ⟨k, rfl⟩ := hrange p (Finset.mem_coe.1 hpP) hpIcc
  have hik : i.castSucc < k := (Q.orderEmbOfFin hQN).strictMono.lt_iff_lt.1 hpIoo.1
  have hki : k < i.succ := (Q.orderEmbOfFin hQN).strictMono.lt_iff_lt.1 hpIoo.2
  rw [Fin.lt_def, Fin.val_castSucc] at hik
  rw [Fin.lt_def, Fin.val_succ] at hki
  omega

end LinearOrder

section Telescope

variable {α G : Type*} [AddCommGroup G]

/-- Telescoping sum of increments `f (s i.succ) - f (s i.castSucc)` along any finite sequence
`s : Fin (N + 1) → α`. -/
theorem sum_sub_apply_succ_castSucc {N : ℕ} (f : α → G) (s : Fin (N + 1) → α) :
    (∑ i : Fin N, (f (s i.succ) - f (s i.castSucc))) = f (s (Fin.last N)) - f (s 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : (∑ i : Fin N, (f (s i.castSucc.succ) - f (s i.castSucc.castSucc))) =
        ∑ i : Fin N, (f ((s ∘ Fin.castSucc) i.succ) - f ((s ∘ Fin.castSucc) i.castSucc)) :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [Function.comp_apply, Fin.succ_castSucc]
    rw [hcongr, ih (s ∘ Fin.castSucc), Function.comp_apply, Function.comp_apply,
      Fin.castSucc_zero, Fin.succ_last, add_comm, sub_add_sub_cancel]

/-- Telescoping sum of increments `f (s i.succ) - f (s i.castSucc)` when `s 0 = a` and
`s (Fin.last N) = b`. -/
theorem sum_sub_apply_of_endpoints {N : ℕ} (f : α → G) {s : Fin (N + 1) → α} {a b : α}
    (ha : s 0 = a) (hb : s (Fin.last N) = b) :
    (∑ i : Fin N, (f (s i.succ) - f (s i.castSucc))) = f b - f a := by
  rw [sum_sub_apply_succ_castSucc, ha, hb]

/-- Telescoping sum of fine increments `f (t j.succ) - f (t j.castSucc)` over the indices `j`
between `r i.castSucc` and `r i.succ` equals the coarse increment
`f (t (r i.succ)) - f (t (r i.castSucc))`. -/
theorem sum_filter_sub_apply_of_le {M N : ℕ} (f : α → G) (t : Fin (M + 1) → α)
    {r : Fin (N + 1) → Fin (M + 1)} {i : Fin N} (hri : r i.castSucc ≤ r i.succ) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ r i.castSucc ≤ j.castSucc ∧ j.succ ≤ r i.succ),
      (f (t j.succ) - f (t j.castSucc))) =
      f (t (r i.succ)) - f (t (r i.castSucc)) := by
  let u : Fin (((r i.succ).val - (r i.castSucc).val) + 1) → α := t ∘ refineNodeEmb r i
  have hu0 : u 0 = t (r i.castSucc) := congrArg t (refineNodeEmb_zero r i)
  have hulast : u (Fin.last ((r i.succ).val - (r i.castSucc).val)) = t (r i.succ) :=
    congrArg t (refineNodeEmb_last hri)
  rw [← sum_sub_apply_of_endpoints f hu0 hulast]
  symm
  refine Finset.sum_bij (fun k _ ↦ refineCellIdx r i k) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, refineCellIdx_bounds r i k⟩
  · intro k₁ _ k₂ _ hk
    exact refineCellIdx_injective r i hk
  · intro j hj
    obtain ⟨k, rfl⟩ := exists_refineCellIdx_eq (Finset.mem_filter.1 hj).2
    exact ⟨k, Finset.mem_univ k, rfl⟩
  · intro k _
    simp only [u, Function.comp_apply, refineCellIdx_castSucc, refineCellIdx_succ]

end Telescope

end Order
