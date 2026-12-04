module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Cyclic Intervals, Toroidal Grid States, and Connecting Rectangles

This module develops cyclic intervals on `Fin n` together with toroidal grid states (represented
directly as permutations in `Equiv.Perm (Fin n)`) and connecting rectangles on the $n \times n$
discrete torus, including square and interior containment, marking and interior counts, connecting
rectangle cardinalities, and cyclic-shift, coordinate-transpose, and $180^\circ$ reversal
symmetries.

## Main declarations

- `Combinatorics.Grid.cyclicIco`, `Combinatorics.Grid.cyclicIoo`: half-open and open cyclic
  intervals on `Fin n`.
- `Combinatorics.Grid.ToroidalRect`: connecting rectangles between toroidal grid states in
  `Equiv.Perm (Fin n)` on the $n \times n$ discrete torus.
- `Combinatorics.Grid.ToroidalRect.ContainsSquare`,
  `Combinatorics.Grid.ToroidalRect.ContainsInterior`,
  `Combinatorics.Grid.ToroidalRect.IsEmpty`: square containment, strict interior containment, and
  interior emptiness of a toroidal rectangle.
- `Combinatorics.Grid.rectsBetween`, `Combinatorics.Grid.emptyRectsBetween`: finite sets of all
  connecting rectangles and empty connecting rectangles between two grid states.
- `Combinatorics.Grid.ToroidalRect.shift`, `Combinatorics.Grid.ToroidalRect.transpose`,
  `Combinatorics.Grid.ToroidalRect.rev`: cyclic translation, coordinate transpose, and $180^\circ$
  reversal symmetries of toroidal rectangles.
-/

@[expose] public section

section CyclicInterval

namespace Combinatorics.Grid

/-- Cyclic translation permutation `k ↦ k + s` on `Fin n`, defined via iterates of `finRotate n`
without requiring `[NeZero n]`. -/
def finAddPerm {n : ℕ} (s : Fin n) : Equiv.Perm (Fin n) := finRotate n ^ s.val

/-- Definitional expansion of `Combinatorics.Grid.finAddPerm`. -/
lemma finAddPerm_def {n : ℕ} (s : Fin n) : finAddPerm s = finRotate n ^ s.val := rfl

/-- Underlying natural-number value of `(finRotate n ^ m) k` is `(k.val + m) % n`. -/
lemma finRotate_pow_val {n : ℕ} (k : Fin n) (m : ℕ) :
    ((finRotate n ^ m) k).val = (k.val + m) % n := by
  let : NeZero n := ⟨k.pos.ne'⟩
  induction m with
  | zero => simp [Nat.mod_eq_of_lt k.isLt]
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih, Fin.val_one']
    rw [← Nat.add_assoc, Nat.add_mod (k.val + m) 1 n, Nat.add_mod_mod]

/-- Evaluation of `Combinatorics.Grid.finAddPerm s` at `k` gives `k + s`. -/
@[simp, grind =] lemma finAddPerm_apply {n : ℕ} (s k : Fin n) : finAddPerm s k = k + s := by
  ext; rw [finAddPerm, finRotate_pow_val, Fin.val_add]

/-- Evaluation of `(Combinatorics.Grid.finAddPerm s).symm` at `k` gives `k - s`. -/
@[simp, grind =] lemma finAddPerm_symm_apply {n : ℕ} (s k : Fin n) :
    (finAddPerm s).symm k = k - s := by
  let : NeZero n := ⟨s.pos.ne'⟩
  exact (finAddPerm s).injective (by rw [Equiv.apply_symm_apply, finAddPerm_apply, sub_add_cancel])

/-- For `2 ≤ n`, `finRotate n` has no fixed points. -/
lemma finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : finRotate n a ≠ a := by
  intro h; have hv : (finRotate n a).val = a.val := congrArg Fin.val h
  have h1 : (finRotate n a).val = (a.val + 1) % n := by simpa using finRotate_pow_val a 1
  rw [h1] at hv
  by_cases hlt : a.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show a.val + 1 = n by omega, Nat.mod_self] at hv; omega

/-- The half-open cyclic interval $[a, b)$ in $\mathrm{Fin}\,n$, consisting of `[a, b)` when
`a.val ≤ b.val` and `[a, n) ∪ [0, b)` when `b.val < a.val` (empty when `a = b`). -/
def cyclicIco {n : ℕ} (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k ↦
    if a.val ≤ b.val then a.val ≤ k.val ∧ k.val < b.val else a.val ≤ k.val ∨ k.val < b.val

/-- Definitional expansion of `Combinatorics.Grid.cyclicIco`. -/
lemma cyclicIco_def {n : ℕ} (a b : Fin n) :
    cyclicIco a b = Finset.univ.filter fun k ↦
      if a.val ≤ b.val then a.val ≤ k.val ∧ k.val < b.val else a.val ≤ k.val ∨ k.val < b.val := rfl

/-- The open cyclic interval $(a, b)$ in $\mathrm{Fin}\,n$, obtained by removing the left endpoint
`a` from `Combinatorics.Grid.cyclicIco a b`. -/
def cyclicIoo {n : ℕ} (a b : Fin n) : Finset (Fin n) := (cyclicIco a b).erase a

/-- Definitional expansion of `Combinatorics.Grid.cyclicIoo`. -/
lemma cyclicIoo_def {n : ℕ} (a b : Fin n) : cyclicIoo a b = (cyclicIco a b).erase a := rfl

/-- Membership characterization for `Combinatorics.Grid.cyclicIco`. -/
@[simp, grind =] lemma mem_cyclicIco {n : ℕ} {a b k : Fin n} :
    k ∈ cyclicIco a b ↔
      if a.val ≤ b.val then a.val ≤ k.val ∧ k.val < b.val else a.val ≤ k.val ∨ k.val < b.val := by
  simp [cyclicIco]

/-- When `a.val ≤ b.val`, `k ∈ cyclicIco a b` iff `a.val ≤ k.val ∧ k.val < b.val`. -/
lemma mem_cyclicIco_of_le {n : ℕ} {a b k : Fin n} (h : a.val ≤ b.val) :
    k ∈ cyclicIco a b ↔ a.val ≤ k.val ∧ k.val < b.val := by simp [h]

/-- For every `a : Fin n`, the degenerate half-open cyclic interval `cyclicIco a a` is empty. -/
@[simp, grind =] lemma cyclicIco_self {n : ℕ} (a : Fin n) : cyclicIco a a = ∅ := by
  ext k; simp only [mem_cyclicIco, le_refl, ↓reduceIte, Finset.notMem_empty, iff_false]; omega

/-- The left endpoint `a` belongs to `cyclicIco a b` if and only if `a ≠ b`. -/
lemma left_mem_cyclicIco {n : ℕ} {a b : Fin n} : a ∈ cyclicIco a b ↔ a ≠ b := by
  rw [mem_cyclicIco]; split_ifs with h
  · exact ⟨fun ⟨_, hlt⟩ heq ↦ Nat.lt_irrefl _ (heq ▸ hlt),
      fun hne ↦ ⟨le_rfl, Nat.lt_of_le_of_ne h (Fin.val_ne_of_ne hne)⟩⟩
  · exact ⟨fun _ heq ↦ h (by rw [heq]), fun _ ↦ Or.inl le_rfl⟩

/-- The right endpoint `b` never belongs to the half-open cyclic interval `cyclicIco a b`. -/
lemma right_notMem_cyclicIco {n : ℕ} (a b : Fin n) : b ∉ cyclicIco a b := by
  rw [mem_cyclicIco]; split_ifs <;> omega

/-- Membership characterization for `Combinatorics.Grid.cyclicIoo`. -/
@[simp, grind =] lemma mem_cyclicIoo {n : ℕ} {a b k : Fin n} :
    k ∈ cyclicIoo a b ↔ k ∈ cyclicIco a b ∧ k ≠ a := by
  rw [cyclicIoo, Finset.mem_erase, and_comm]

/-- For every `a : Fin n`, the degenerate open cyclic interval `cyclicIoo a a` is empty. -/
@[simp, grind =] lemma cyclicIoo_self {n : ℕ} (a : Fin n) : cyclicIoo a a = ∅ := by simp [cyclicIoo]

/-- The left endpoint `a` never belongs to the open cyclic interval `cyclicIoo a b`. -/
lemma left_notMem_cyclicIoo {n : ℕ} (a b : Fin n) : a ∉ cyclicIoo a b := by simp

/-- The right endpoint `b` never belongs to the open cyclic interval `cyclicIoo a b`. -/
lemma right_notMem_cyclicIoo {n : ℕ} (a b : Fin n) : b ∉ cyclicIoo a b :=
  fun h ↦ right_notMem_cyclicIco a b (mem_cyclicIoo.mp h).1

/-- When `a ≠ b`, adjoining `a` to `cyclicIoo a b` recovers `cyclicIco a b`. -/
lemma insert_left_cyclicIoo {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    insert a (cyclicIoo a b) = cyclicIco a b := Finset.insert_erase (left_mem_cyclicIco.mpr h)

/-- Complementary half-open cyclic intervals `[a, b)` and `[b, a)` are always disjoint. -/
lemma disjoint_cyclicIco {n : ℕ} (a b : Fin n) : Disjoint (cyclicIco a b) (cyclicIco b a) := by
  rw [Finset.disjoint_left]; intro k h1 h2
  rw [mem_cyclicIco] at h1 h2; split_ifs at h1 <;> split_ifs at h2 <;> omega

/-- When `a ≠ b`, the half-open cyclic intervals `[a, b)` and `[b, a)` cover `Fin n`. -/
lemma cyclicIco_union_symm {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    cyclicIco a b ∪ cyclicIco b a = Finset.univ := by
  have := Fin.val_ne_of_ne h
  ext k; simp only [Finset.mem_union, mem_cyclicIco, Finset.mem_univ, iff_true]
  split_ifs <;> omega

/-- When `a ≠ b`, `k : Fin n` lies in `cyclicIco b a` if and only if `k ∉ cyclicIco a b`. -/
lemma mem_cyclicIco_symm_iff {n : ℕ} {a b k : Fin n} (h : a ≠ b) :
    k ∈ cyclicIco b a ↔ k ∉ cyclicIco a b := by
  refine ⟨fun hk ↦ Finset.disjoint_right.mp (disjoint_cyclicIco a b) hk, fun hk ↦ ?_⟩
  have hu : k ∈ cyclicIco a b ∪ cyclicIco b a :=
    (cyclicIco_union_symm h).symm ▸ Finset.mem_univ k
  exact (Finset.mem_union.mp hu).resolve_left hk

/-- When `a.val ≤ b.val`, the cardinality of `cyclicIco a b` equals `b.val - a.val`. -/
lemma card_cyclicIco_of_le {n : ℕ} {a b : Fin n} (hle : a.val ≤ b.val) :
    (cyclicIco a b).card = b.val - a.val := by
  have heq : cyclicIco a b =
      (Finset.Ico a.val b.val).attach.map
        ⟨fun x ↦ ⟨x.1, Nat.lt_trans (Finset.mem_Ico.mp x.2).2 b.isLt⟩,
          fun x y h ↦ Subtype.ext (Fin.mk.inj_iff.mp h)⟩ := by
    ext k; simp only [mem_cyclicIco_of_le hle, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_Ico]
    exact ⟨fun hk ↦ ⟨k.val, hk, rfl⟩, fun ⟨m, hm, hmk⟩ ↦ hmk ▸ hm⟩
  rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ico]

/-- The cardinality of `cyclicIco a b` equals `(b.val + n - a.val) % n` for all `a b : Fin n`. -/
@[simp, grind =] lemma card_cyclicIco {n : ℕ} (a b : Fin n) :
    (cyclicIco a b).card = (b.val + n - a.val) % n := by
  by_cases hab : a = b
  · subst hab; simp [show a.val + n - a.val = n by omega]
  · by_cases hle : a.val ≤ b.val
    · have := Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne hab)
      rw [card_cyclicIco_of_le hle, show b.val + n - a.val = (b.val - a.val) + 1 * n by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · have hlt : b.val < a.val := Nat.lt_of_not_ge hle
      have hcard := Finset.card_union_of_disjoint (disjoint_cyclicIco b a)
      rw [cyclicIco_union_symm (Ne.symm hab), Finset.card_univ, Fintype.card_fin,
        card_cyclicIco_of_le (Nat.le_of_lt hlt)] at hcard
      rw [Nat.mod_eq_of_lt (by omega : b.val + n - a.val < n)]; omega

/-- The half-open cyclic interval `cyclicIco a b` has positive cardinality iff `a ≠ b`. -/
lemma card_cyclicIco_pos {n : ℕ} {a b : Fin n} : 0 < (cyclicIco a b).card ↔ a ≠ b := by
  rw [Finset.card_pos]
  exact ⟨fun ⟨k, hk⟩ h ↦ by subst h; simp at hk, fun h ↦ ⟨a, left_mem_cyclicIco.mpr h⟩⟩

/-- For distinct `a b : Fin n`, the open cyclic interval `cyclicIoo a b` is empty if and only if
`b = finRotate n a` (the cyclic successor of `a`). -/
lemma cyclicIoo_eq_empty_iff {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    cyclicIoo a b = ∅ ↔ b = finRotate n a := by
  have hn2 : 2 ≤ n := by by_contra hlt; exact h (Fin.ext (by omega))
  have hrot : (finRotate n a).val = (a.val + 1) % n := by simpa using finRotate_pow_val a 1
  rw [← Finset.card_eq_zero, cyclicIoo, Finset.card_erase_of_mem (left_mem_cyclicIco.mpr h),
    card_cyclicIco]
  have hpos : 0 < (b.val + n - a.val) % n := card_cyclicIco a b ▸ card_cyclicIco_pos.mpr h
  constructor
  · intro h0; have hmod1 : (b.val + n - a.val) % n = 1 := by omega
    apply Fin.ext; rw [hrot]
    by_cases hge : n ≤ b.val + n - a.val
    · have hsub : (b.val + n - a.val - n) % n = 1 := Nat.mod_eq_sub_mod hge ▸ hmod1
      rw [Nat.mod_eq_of_lt (by omega)] at hsub
      have hb : b.val = a.val + 1 := by omega
      rw [hb, Nat.mod_eq_of_lt (hb ▸ b.isLt)]
    · rw [Nat.mod_eq_of_lt (by omega)] at hmod1
      rw [show a.val + 1 = n by omega, show b.val = 0 by omega, Nat.mod_self]
  · intro hb_eq; rw [hb_eq, hrot]
    by_cases ha : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt ha, show a.val + 1 + n - a.val = 1 + 1 * n by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show a.val + 1 = n by omega, Nat.mod_self, show 0 + n - a.val = 1 by omega,
        Nat.mod_eq_of_lt (by omega)]

/-- When `a ≠ finRotate n a`, the unit half-open cyclic interval `cyclicIco a (finRotate n a)` is
the singleton `{a}`. -/
lemma cyclicIco_eq_singleton_of_finRotate {n : ℕ} {a : Fin n} (h : a ≠ finRotate n a) :
    cyclicIco a (finRotate n a) = {a} := by
  rw [← insert_left_cyclicIoo h, (cyclicIoo_eq_empty_iff h).mpr rfl]; rfl

/-- Right-translation covariance of `Combinatorics.Grid.cyclicIco` on `Fin n`. -/
lemma mem_cyclicIco_add_right {n : ℕ} {a b k : Fin n} (s : Fin n) :
    k + s ∈ cyclicIco (a + s) (b + s) ↔ k ∈ cyclicIco a b := by
  have hval : ∀ z : Fin n, (z + s).val = if z.val + s.val < n then z.val + s.val
      else z.val + s.val - n := fun z ↦ by
    rw [Fin.val_add]; split_ifs with hz
    · exact Nat.mod_eq_of_lt hz
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [mem_cyclicIco, hval]; split_ifs <;> omega

/-- Right-translation covariance of `Combinatorics.Grid.cyclicIoo` on `Fin n`. -/
lemma mem_cyclicIoo_add_right {n : ℕ} {a b k : Fin n} (s : Fin n) :
    k + s ∈ cyclicIoo (a + s) (b + s) ↔ k ∈ cyclicIoo a b := by
  let : NeZero n := ⟨s.pos.ne'⟩
  rw [mem_cyclicIoo, mem_cyclicIoo, mem_cyclicIco_add_right]
  exact and_congr_right' (not_congr (add_left_inj s))

/-- Splitting `[a, b)` at `m ∈ (a, b)` yields disjoint sub-intervals `[a, m)` and `[m, b)`. -/
lemma disjoint_cyclicIco_of_mem_cyclicIoo {n : ℕ} {a m b : Fin n} (hm : m ∈ cyclicIoo a b) :
    Disjoint (cyclicIco a m) (cyclicIco m b) := by
  rw [Finset.disjoint_left]; intro k h1 h2
  rw [mem_cyclicIoo, mem_cyclicIco] at hm; rcases hm with ⟨hm, hma⟩
  have := Fin.val_ne_of_ne (Ne.symm hma)
  rw [mem_cyclicIco] at h1 h2; split_ifs at hm <;> split_ifs at h1 <;> split_ifs at h2 <;> omega

/-- Splitting `[a, b)` at `m ∈ (a, b)` partitions `[a, b)` into `[a, m) ∪ [m, b)`. -/
lemma cyclicIco_union_of_mem_cyclicIoo {n : ℕ} {a m b : Fin n} (hm : m ∈ cyclicIoo a b) :
    cyclicIco a m ∪ cyclicIco m b = cyclicIco a b := by
  rw [mem_cyclicIoo, mem_cyclicIco] at hm; rcases hm with ⟨hm, hma⟩
  have := Fin.val_ne_of_ne (Ne.symm hma)
  ext k; simp only [Finset.mem_union, mem_cyclicIco]; split_ifs at hm <;> split_ifs <;> omega

/-- Indicator-sum form of splitting `[a, c)` at an interior point `b ∈ (a, c)`. -/
lemma ite_mem_cyclicIco_split {n : ℕ} {a b c k : Fin n} (hb : b ∈ cyclicIoo a c) :
    (if k ∈ cyclicIco a b then (1 : ℕ) else 0) + (if k ∈ cyclicIco b c then 1 else 0) =
      if k ∈ cyclicIco a c then 1 else 0 := by
  have hd := Finset.disjoint_left.mp (disjoint_cyclicIco_of_mem_cyclicIoo hb)
  rw [← cyclicIco_union_of_mem_cyclicIoo hb]
  by_cases h1 : k ∈ cyclicIco a b <;> by_cases h2 : k ∈ cyclicIco b c
  · exact absurd h2 (hd h1)
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- For pairwise distinct `a, b, c : Fin n`, if `b ∉ cyclicIoo a c`, then `c ∈ cyclicIoo a b`. -/
lemma mem_cyclicIoo_right_of_notMem {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (h : b ∉ cyclicIoo a c) :
    c ∈ cyclicIoo a b := by
  have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hbc; have := Fin.val_ne_of_ne hac
  rw [mem_cyclicIoo, mem_cyclicIco] at h ⊢
  refine ⟨?_, Ne.symm hac⟩; split_ifs at h <;> split_ifs <;> omega

/-- For pairwise distinct `a, b, c : Fin n`, if `b ∉ cyclicIoo a c`, then `a ∈ cyclicIoo b c`. -/
lemma mem_cyclicIoo_left_of_notMem {n : ℕ} {a b c : Fin n}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (h : b ∉ cyclicIoo a c) :
    a ∈ cyclicIoo b c := by
  have := Fin.val_ne_of_ne hab; have := Fin.val_ne_of_ne hbc; have := Fin.val_ne_of_ne hac
  rw [mem_cyclicIoo, mem_cyclicIco] at h ⊢
  refine ⟨?_, hab⟩; split_ifs at h <;> split_ifs <;> omega

/-- If `b ∈ cyclicIoo a c`, `d ∉ cyclicIco a c`, and `d ≠ c`, then `c ∈ cyclicIoo b d`. -/
lemma mem_cyclicIoo_of_mem_of_notMem {n : ℕ} {a b c d : Fin n}
    (hb : b ∈ cyclicIoo a c) (hd : d ∉ cyclicIco a c) (hdc : d ≠ c) : c ∈ cyclicIoo b d := by
  have := Fin.val_ne_of_ne hdc
  have hbc : b ≠ c := fun h ↦ right_notMem_cyclicIoo a c (h ▸ hb)
  have := Fin.val_ne_of_ne hbc
  rw [mem_cyclicIoo, mem_cyclicIco] at hb ⊢; rw [mem_cyclicIco] at hd
  rcases hb with ⟨hb, hba⟩; have := Fin.val_ne_of_ne hba
  refine ⟨?_, hbc.symm⟩; split_ifs at hb <;> split_ifs at hd <;> split_ifs <;> omega

/-- If `b ∈ cyclicIoo a c`, `d ∉ cyclicIco a c`, and `d ≠ a`, then `a ∈ cyclicIoo d b`. -/
lemma mem_cyclicIoo_left_of_mem_of_notMem {n : ℕ} {a b c d : Fin n}
    (hb : b ∈ cyclicIoo a c) (hd : d ∉ cyclicIco a c) (hda : d ≠ a) : a ∈ cyclicIoo d b := by
  have := Fin.val_ne_of_ne hda
  rw [mem_cyclicIoo, mem_cyclicIco] at hb ⊢; rw [mem_cyclicIco] at hd
  rcases hb with ⟨hb, hba⟩; have := Fin.val_ne_of_ne hba
  refine ⟨?_, hda.symm⟩; split_ifs at hb <;> split_ifs at hd <;> split_ifs <;> omega

/-- If `b ∈ cyclicIoo a c`, then `cyclicIoo a b` is contained in `cyclicIoo a c`. -/
lemma cyclicIoo_subset_left_of_mem_cyclicIoo {n : ℕ} {a b c : Fin n} (hb : b ∈ cyclicIoo a c) :
    cyclicIoo a b ⊆ cyclicIoo a c := by
  have hsub := cyclicIco_union_of_mem_cyclicIoo hb
  intro k hk; rw [mem_cyclicIoo] at hk ⊢
  exact ⟨hsub ▸ Finset.mem_union_left _ hk.1, hk.2⟩

/-- If `b ∈ cyclicIoo a c`, then `cyclicIoo b c` is contained in `cyclicIoo a c`. -/
lemma cyclicIoo_subset_right_of_mem_cyclicIoo {n : ℕ} {a b c : Fin n} (hb : b ∈ cyclicIoo a c) :
    cyclicIoo b c ⊆ cyclicIoo a c := by
  have hsub := cyclicIco_union_of_mem_cyclicIoo hb
  have hba : b ≠ a := (mem_cyclicIoo.mp hb).2
  intro k hk; rw [mem_cyclicIoo] at hk ⊢
  refine ⟨hsub ▸ Finset.mem_union_right _ hk.1, fun h ↦
    Finset.disjoint_left.mp (disjoint_cyclicIco_of_mem_cyclicIoo hb)
      (left_mem_cyclicIco.mpr hba.symm) (h ▸ hk.1)⟩

/-- Splitting characterization of `cyclicIoo a c` at an interior point `b ∈ cyclicIoo a c`. -/
lemma mem_cyclicIoo_split_iff {n : ℕ} {a b c k : Fin n} (hb : b ∈ cyclicIoo a c) :
    k ∈ cyclicIoo a c ↔ k ∈ cyclicIoo a b ∨ k = b ∨ k ∈ cyclicIoo b c := by
  rw [mem_cyclicIoo, ← cyclicIco_union_of_mem_cyclicIoo hb, Finset.mem_union,
    mem_cyclicIoo, mem_cyclicIoo]
  have hba : b ≠ a := (mem_cyclicIoo.mp hb).2
  have hb_in : b ∈ cyclicIco b c :=
    left_mem_cyclicIco.mpr fun hbc ↦ right_notMem_cyclicIoo a c (hbc ▸ hb)
  have hnot : ∀ x ∈ cyclicIco b c, x ≠ a := fun x hx hxa ↦
    Finset.disjoint_left.mp (disjoint_cyclicIco_of_mem_cyclicIoo hb)
      (left_mem_cyclicIco.mpr hba.symm) (hxa ▸ hx)
  constructor
  · rintro ⟨hk | hk, hka⟩
    · exact Or.inl ⟨hk, hka⟩
    · exact if hkb : k = b then Or.inr (Or.inl hkb) else Or.inr (Or.inr ⟨hk, hkb⟩)
  · rintro (⟨hk, hka⟩ | rfl | ⟨hk, _⟩)
    · exact ⟨Or.inl hk, hka⟩
    · exact ⟨Or.inr hb_in, hba⟩
    · exact ⟨Or.inr hk, hnot k hk⟩

/-- Order-reversal covariance of open cyclic intervals on `Fin n`. -/
lemma mem_cyclicIoo_rev {n : ℕ} {a b k : Fin n} :
    k.rev ∈ cyclicIoo b.rev a.rev ↔ k ∈ cyclicIoo a b := by
  by_cases hka : k = a
  · subst hka; simp only [right_notMem_cyclicIoo, left_notMem_cyclicIoo]
  · by_cases hkb : k = b
    · subst hkb; simp only [left_notMem_cyclicIoo, right_notMem_cyclicIoo]
    · have hkr : k.rev ≠ b.rev := Fin.rev_injective.ne hkb
      have := Fin.val_ne_of_ne hka; have := Fin.val_ne_of_ne hkb
      rw [mem_cyclicIoo, mem_cyclicIoo, and_iff_left hkr, and_iff_left hka,
        mem_cyclicIco, mem_cyclicIco]
      simp only [Fin.val_rev]; split_ifs <;> omega

/-- Order-reversal covariance of half-open cyclic intervals on `Fin n` via `finRotate n`. -/
lemma mem_cyclicIco_rev_finRotate {n : ℕ} {a b k : Fin n} :
    (finRotate n k).rev ∈ cyclicIco b.rev a.rev ↔ k ∈ cyclicIco a b := by
  have hrot : (finRotate n k).val = if k.val + 1 < n then k.val + 1 else 0 := by
    have h1 : (finRotate n k).val = (k.val + 1) % n := by simpa using finRotate_pow_val k 1
    rw [h1]; split_ifs with hk
    · exact Nat.mod_eq_of_lt hk
    · rw [show k.val + 1 = n by omega, Nat.mod_self]
  rw [mem_cyclicIco, mem_cyclicIco]; simp only [Fin.val_rev, hrot]; split_ifs <;> omega

/-- Order-reversal covariance of half-open cyclic intervals on `Fin n` in terms of
`(finRotate n).symm`. -/
lemma mem_cyclicIco_rev {n : ℕ} {a b k : Fin n} :
    k.rev ∈ cyclicIco b.rev a.rev ↔ (finRotate n).symm k ∈ cyclicIco a b := by
  have h := mem_cyclicIco_rev_finRotate (a := a) (b := b) (k := (finRotate n).symm k)
  rwa [Equiv.apply_symm_apply] at h

end Combinatorics.Grid

end CyclicInterval

section ToroidalRect

namespace Combinatorics.Grid

/-- Simultaneous horizontal and vertical cyclic translation of a permutation `x : Perm (Fin n)` by
`(dc, dr) : Fin n × Fin n`, sending `c + dc` to `x c + dr`. -/
def shiftPerm {n : ℕ} (dc dr : Fin n) (x : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (finAddPerm dc).symm.trans (x.trans (finAddPerm dr))

/-- Definitional expansion of `Combinatorics.Grid.shiftPerm`. -/
lemma shiftPerm_def {n : ℕ} (dc dr : Fin n) (x : Equiv.Perm (Fin n)) :
    shiftPerm dc dr x = (finAddPerm dc).symm.trans (x.trans (finAddPerm dr)) := rfl

/-- Evaluation of `Combinatorics.Grid.shiftPerm dc dr x` at column `c`. -/
@[simp, grind =] lemma shiftPerm_apply {n : ℕ} (dc dr : Fin n) (x : Equiv.Perm (Fin n))
    (c : Fin n) : shiftPerm dc dr x c = x (c - dc) + dr := by simp [shiftPerm]

/-- Evaluation of `Combinatorics.Grid.shiftPerm dc dr x` at the translated column `c + dc`. -/
lemma shiftPerm_add_apply {n : ℕ} (dc dr : Fin n) (x : Equiv.Perm (Fin n)) (c : Fin n) :
    shiftPerm dc dr x (c + dc) = x c + dr := by
  let : NeZero n := ⟨dc.pos.ne'⟩; simp [shiftPerm]

/-- Order-reversing conjugation `k ↦ (x k.rev).rev` of a grid state `x`. -/
def revPermState {n : ℕ} (x : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans (x.trans Fin.revPerm)

/-- Definitional expansion of `Combinatorics.Grid.revPermState`. -/
lemma revPermState_def {n : ℕ} (x : Equiv.Perm (Fin n)) :
    revPermState x = Fin.revPerm.trans (x.trans Fin.revPerm) := rfl

/-- Evaluation of `Combinatorics.Grid.revPermState x` at `k`. -/
@[simp, grind =] lemma revPermState_apply {n : ℕ} (x : Equiv.Perm (Fin n)) (k : Fin n) :
    revPermState x k = (x k.rev).rev := rfl

/-- `Combinatorics.Grid.revPermState` is an involution. -/
@[simp, grind =] lemma revPermState_revPermState {n : ℕ} (x : Equiv.Perm (Fin n)) :
    revPermState (revPermState x) = x := by ext k; simp [revPermState]

/-- `Combinatorics.Grid.revPermState` commutes with permutation inversion. -/
@[simp, grind =] lemma revPermState_symm {n : ℕ} (x : Equiv.Perm (Fin n)) :
    (revPermState x).symm = revPermState x.symm := by ext k; simp [revPermState]

/-- A toroidal rectangle on an $n \times n$ grid connecting a source state `src` to a destination
state `dst = src * Equiv.swap west east` across distinct vertical circles `west ≠ east`, spanning
horizontal rows from `south := src west` to `north := src east`. -/
@[ext]
structure ToroidalRect (n : ℕ) where
  /-- Source toroidal grid state of the rectangle. -/
  src : Equiv.Perm (Fin n)
  /-- Destination toroidal grid state of the rectangle. -/
  dst : Equiv.Perm (Fin n)
  /-- Western vertical column index of the rectangle. -/
  west : Fin n
  /-- Eastern vertical column index of the rectangle. -/
  east : Fin n
  /-- Distinctness of the western and eastern vertical boundaries. -/
  west_ne_east : west ≠ east
  /-- Transition relation identifying `dst` with `src * Equiv.swap west east`. -/
  dst_eq : dst = src * Equiv.swap west east

namespace ToroidalRect

variable {n : ℕ}

/-- Southern horizontal row boundary `r.src r.west` of a toroidal rectangle `r`. -/
def south (r : ToroidalRect n) : Fin n := r.src r.west

/-- Northern horizontal row boundary `r.src r.east` of a toroidal rectangle `r`. -/
def north (r : ToroidalRect n) : Fin n := r.src r.east

/-- Definitional expansion of `Combinatorics.Grid.ToroidalRect.south`. -/
lemma south_def : (@south n) = fun r ↦ r.src r.west := rfl

/-- Definitional expansion of `Combinatorics.Grid.ToroidalRect.north`. -/
lemma north_def : (@north n) = fun r ↦ r.src r.east := rfl

/-- The southern row boundary of `r` equals `r.src r.west`. -/
@[simp, grind =] lemma south_eq (r : ToroidalRect n) : r.south = r.src r.west := rfl

/-- The northern row boundary of `r` equals `r.src r.east`. -/
@[simp, grind =] lemma north_eq (r : ToroidalRect n) : r.north = r.src r.east := rfl

/-- The southern and northern row boundaries of a toroidal rectangle are distinct. -/
lemma south_ne_north (r : ToroidalRect n) : r.south ≠ r.north :=
  r.src.injective.ne r.west_ne_east

/-- Any toroidal rectangle on an $n \times n$ grid forces $2 \le n$. -/
lemma grid_two_le (r : ToroidalRect n) : 2 ≤ n := by
  by_contra hlt; rcases r.west with ⟨w, _⟩; rcases r.east with ⟨e, _⟩
  exact r.west_ne_east (Fin.ext (by omega))

/-- The destination state of `r` maps `r.west` to `r.north`. -/
@[simp, grind =] lemma dst_west (r : ToroidalRect n) : r.dst r.west = r.north := by
  rw [r.dst_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left, north_eq]

/-- The destination state of `r` maps `r.east` to `r.south`. -/
@[simp, grind =] lemma dst_east (r : ToroidalRect n) : r.dst r.east = r.south := by
  rw [r.dst_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_right, south_eq]

/-- Outside the columns `r.west` and `r.east`, the destination state `r.dst` agrees with `r.src`. -/
lemma dst_apply_of_ne (r : ToroidalRect n) {c : Fin n} (hw : c ≠ r.west) (he : c ≠ r.east) :
    r.dst c = r.src c := by
  rw [r.dst_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hw he]

/-- Construct the unique toroidal rectangle with source `x` and distinct vertical sides `w ≠ e`. -/
def mkOfEndpoints (x : Equiv.Perm (Fin n)) {w e : Fin n} (hwe : w ≠ e) : ToroidalRect n :=
  ⟨x, x * Equiv.swap w e, w, e, hwe, rfl⟩

/-- Definitional expansion of `Combinatorics.Grid.ToroidalRect.mkOfEndpoints`. -/
lemma mkOfEndpoints_def (x : Equiv.Perm (Fin n)) {w e : Fin n} (hwe : w ≠ e) :
    mkOfEndpoints x hwe = ⟨x, x * Equiv.swap w e, w, e, hwe, rfl⟩ := rfl

/-- Source state of `Combinatorics.Grid.ToroidalRect.mkOfEndpoints`. -/
@[simp, grind =] lemma mkOfEndpoints_src (x : Equiv.Perm (Fin n)) {w e : Fin n} (hwe : w ≠ e) :
    (mkOfEndpoints x hwe).src = x := rfl

/-- Destination state of `Combinatorics.Grid.ToroidalRect.mkOfEndpoints`. -/
@[simp, grind =] lemma mkOfEndpoints_dst (x : Equiv.Perm (Fin n)) {w e : Fin n} (hwe : w ≠ e) :
    (mkOfEndpoints x hwe).dst = x * Equiv.swap w e := rfl

/-- Western column of `Combinatorics.Grid.ToroidalRect.mkOfEndpoints`. -/
@[simp, grind =] lemma mkOfEndpoints_west (x : Equiv.Perm (Fin n)) {w e : Fin n} (hwe : w ≠ e) :
    (mkOfEndpoints x hwe).west = w := rfl

/-- Eastern column of `Combinatorics.Grid.ToroidalRect.mkOfEndpoints`. -/
@[simp, grind =] lemma mkOfEndpoints_east (x : Equiv.Perm (Fin n)) {w e : Fin n} (hwe : w ≠ e) :
    (mkOfEndpoints x hwe).east = e := rfl

/-- Decidable equality on `Combinatorics.Grid.ToroidalRect n`. -/
@[instance_reducible]
def instDecidableEq (n : ℕ) : DecidableEq (ToroidalRect n) := fun r₁ r₂ ↦
  if h : r₁.src = r₂.src ∧ r₁.dst = r₂.dst ∧ r₁.west = r₂.west ∧ r₁.east = r₂.east then
    isTrue (ToroidalRect.ext h.1 h.2.1 h.2.2.1 h.2.2.2)
  else isFalse fun heq ↦ h ⟨heq ▸ rfl, heq ▸ rfl, heq ▸ rfl, heq ▸ rfl⟩

attribute [instance] instDecidableEq

/-- Canonical equivalence between `ToroidalRect n` and triples `(x, w, e)` with `w ≠ e`. -/
def equivTriple (n : ℕ) :
    ToroidalRect n ≃ {t : Equiv.Perm (Fin n) × Fin n × Fin n // t.2.1 ≠ t.2.2} where
  toFun r := ⟨(r.src, r.west, r.east), r.west_ne_east⟩
  invFun t := mkOfEndpoints t.1.1 t.2
  left_inv r := by ext <;> simp [mkOfEndpoints, r.dst_eq]
  right_inv _ := rfl

/-- Forward application of `Combinatorics.Grid.ToroidalRect.equivTriple`. -/
@[simp, grind =] lemma equivTriple_apply (r : ToroidalRect n) :
    equivTriple n r = ⟨(r.src, r.west, r.east), r.west_ne_east⟩ := rfl

/-- Inverse application of `Combinatorics.Grid.ToroidalRect.equivTriple`. -/
@[simp, grind =] lemma equivTriple_symm_apply
    (t : {t : Equiv.Perm (Fin n) × Fin n × Fin n // t.2.1 ≠ t.2.2}) :
    (equivTriple n).symm t = mkOfEndpoints t.1.1 t.2 := rfl

/-- Finite-type instance on `Combinatorics.Grid.ToroidalRect n`. -/
instance instFintype (n : ℕ) : Fintype (ToroidalRect n) :=
  Fintype.ofEquiv _ (equivTriple n).symm

/-- A grid square `(col, row)` is contained in a toroidal rectangle `r` if `col ∈ [west, east)` and
`row ∈ [south, north)`. -/
def ContainsSquare (r : ToroidalRect n) (col row : Fin n) : Prop :=
  col ∈ cyclicIco r.west r.east ∧ row ∈ cyclicIco r.south r.north

/-- Definitional expansion of `Combinatorics.Grid.ToroidalRect.ContainsSquare`. -/
lemma containsSquare_def (r : ToroidalRect n) (col row : Fin n) :
    r.ContainsSquare col row =
      (col ∈ cyclicIco r.west r.east ∧ row ∈ cyclicIco r.south r.north) := rfl

/-- Characterization of `Combinatorics.Grid.ToroidalRect.ContainsSquare`. -/
@[simp, grind =] lemma containsSquare_iff {r : ToroidalRect n} {col row : Fin n} :
    r.ContainsSquare col row ↔
      col ∈ cyclicIco r.west r.east ∧ row ∈ cyclicIco r.south r.north := Iff.rfl

/-- Decidability of `Combinatorics.Grid.ToroidalRect.ContainsSquare`. -/
instance instDecidableContainsSquare (r : ToroidalRect n) (col row : Fin n) :
    Decidable (r.ContainsSquare col row) := inferInstanceAs (Decidable (_ ∧ _))

/-- Number of marked squares `(c, P c)` of a marking permutation `P` contained in `r`. -/
def markingCount (r : ToroidalRect n) (P : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun c : Fin n ↦ r.ContainsSquare c (P c)).card

/-- Definitional expansion of `Combinatorics.Grid.ToroidalRect.markingCount`. -/
lemma markingCount_def (r : ToroidalRect n) (P : Equiv.Perm (Fin n)) :
    r.markingCount P = (Finset.univ.filter fun c : Fin n ↦ r.ContainsSquare c (P c)).card := rfl

/-- Indicator multiplicity (`0` or `1`) of a grid square `(col, row)` in `r`. -/
def squareMult (r : ToroidalRect n) (col row : Fin n) : ℕ :=
  if r.ContainsSquare col row then 1 else 0

/-- Definitional expansion of `Combinatorics.Grid.ToroidalRect.squareMult`. -/
lemma squareMult_def (r : ToroidalRect n) (col row : Fin n) :
    r.squareMult col row = if r.ContainsSquare col row then 1 else 0 := rfl

/-- `r.markingCount P` equals the sum of `r.squareMult c (P c)` over `c : Fin n`. -/
lemma markingCount_eq_sum_squareMult (r : ToroidalRect n) (P : Equiv.Perm (Fin n)) :
    r.markingCount P = ∑ c : Fin n, r.squareMult c (P c) := by simp [markingCount, squareMult]

/-- A lattice corner `(col, row)` lies strictly in the interior of a toroidal rectangle `r` if
`col ∈ (west, east)` and `row ∈ (south, north)`. -/
def ContainsInterior (r : ToroidalRect n) (col row : Fin n) : Prop :=
  col ∈ cyclicIoo r.west r.east ∧ row ∈ cyclicIoo r.south r.north

/-- Definitional expansion of `Combinatorics.Grid.ToroidalRect.ContainsInterior`. -/
lemma containsInterior_def (r : ToroidalRect n) (col row : Fin n) :
    r.ContainsInterior col row =
      (col ∈ cyclicIoo r.west r.east ∧ row ∈ cyclicIoo r.south r.north) := rfl

/-- Characterization of `Combinatorics.Grid.ToroidalRect.ContainsInterior`. -/
@[simp, grind =] lemma containsInterior_iff {r : ToroidalRect n} {col row : Fin n} :
    r.ContainsInterior col row ↔
      col ∈ cyclicIoo r.west r.east ∧ row ∈ cyclicIoo r.south r.north := Iff.rfl

/-- Any interior lattice corner of `r` also satisfies
`Combinatorics.Grid.ToroidalRect.ContainsSquare`. -/
lemma ContainsInterior.containsSquare {r : ToroidalRect n} {col row : Fin n}
    (h : r.ContainsInterior col row) : r.ContainsSquare col row :=
  ⟨(mem_cyclicIoo.mp h.1).1, (mem_cyclicIoo.mp h.2).1⟩

/-- Decidability of `Combinatorics.Grid.ToroidalRect.ContainsInterior`. -/
instance instDecidableContainsInterior (r : ToroidalRect n) (col row : Fin n) :
    Decidable (r.ContainsInterior col row) := inferInstanceAs (Decidable (_ ∧ _))

/-- Number of points `(c, x c)` of a grid state `x` lying strictly in the interior of `r`. -/
def interiorCount (r : ToroidalRect n) (x : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun c : Fin n ↦ r.ContainsInterior c (x c)).card

/-- Definitional expansion of `Combinatorics.Grid.ToroidalRect.interiorCount`. -/
lemma interiorCount_def (r : ToroidalRect n) (x : Equiv.Perm (Fin n)) :
    r.interiorCount x = (Finset.univ.filter fun c : Fin n ↦ r.ContainsInterior c (x c)).card := rfl

/-- The source and destination states of `r` have the same number of interior points in `r`. -/
@[simp, grind =] lemma interiorCount_dst_eq_src (r : ToroidalRect n) :
    r.interiorCount r.dst = r.interiorCount r.src := by
  rw [interiorCount_def, interiorCount_def]; congr 1; ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, containsInterior_iff]
  by_cases hw : c = r.west
  · subst hw; simp only [left_notMem_cyclicIoo, false_and]
  · by_cases he : c = r.east
    · subst he; simp only [right_notMem_cyclicIoo, false_and]
    · rw [r.dst_apply_of_ne hw he]

/-- A toroidal rectangle `r` is empty if no point of `r.src` lies in the interior of `r`. -/
def IsEmpty (r : ToroidalRect n) : Prop := r.interiorCount r.src = 0

/-- Definitional expansion of `Combinatorics.Grid.ToroidalRect.IsEmpty`. -/
lemma isEmpty_def (r : ToroidalRect n) : r.IsEmpty = (r.interiorCount r.src = 0) := rfl

/-- Characterization of `Combinatorics.Grid.ToroidalRect.IsEmpty` via `interiorCount`. -/
@[simp, grind =] lemma isEmpty_iff {r : ToroidalRect n} :
    r.IsEmpty ↔ r.interiorCount r.src = 0 := Iff.rfl

/-- Pointwise characterization of `Combinatorics.Grid.ToroidalRect.IsEmpty`. -/
lemma isEmpty_iff_forall {r : ToroidalRect n} :
    r.IsEmpty ↔ ∀ c : Fin n, ¬ r.ContainsInterior c (r.src c) := by
  simp [IsEmpty, interiorCount, Finset.filter_eq_empty_iff]

/-- Decidability of `Combinatorics.Grid.ToroidalRect.IsEmpty`. -/
instance instDecidableIsEmpty (r : ToroidalRect n) : Decidable r.IsEmpty :=
  inferInstanceAs (Decidable (_ = 0))

/-- Simultaneous cyclic translation of a toroidal rectangle `r` by `(dc, dr) : Fin n × Fin n`. -/
def shift (dc dr : Fin n) (r : ToroidalRect n) : ToroidalRect n where
  src := shiftPerm dc dr r.src
  dst := shiftPerm dc dr r.dst
  west := r.west + dc
  east := r.east + dc
  west_ne_east := by
    let : NeZero n := ⟨dc.pos.ne'⟩; exact fun h ↦ r.west_ne_east (add_right_cancel h)
  dst_eq := by
    let : NeZero n := ⟨dc.pos.ne'⟩
    refine Equiv.Perm.ext fun k ↦ ?_; rw [Equiv.Perm.mul_apply]
    by_cases hw : k = r.west + dc
    · subst hw; rw [Equiv.swap_apply_left, shiftPerm_add_apply, shiftPerm_add_apply,
        r.dst_west, north_eq]
    · by_cases he : k = r.east + dc
      · subst he; rw [Equiv.swap_apply_right, shiftPerm_add_apply, shiftPerm_add_apply,
          r.dst_east, south_eq]
      · rw [Equiv.swap_apply_of_ne_of_ne hw he, shiftPerm_apply, shiftPerm_apply]
        rw [r.dst_apply_of_ne (fun h ↦ hw (by rw [← h, sub_add_cancel]))
          (fun h ↦ he (by rw [← h, sub_add_cancel]))]

/-- Definitional expansion of `Combinatorics.Grid.ToroidalRect.shift`. -/
lemma shift_def (dc dr : Fin n) (r : ToroidalRect n) :
    r.shift dc dr =
      ⟨shiftPerm dc dr r.src, shiftPerm dc dr r.dst, r.west + dc, r.east + dc,
        (r.shift dc dr).west_ne_east, (r.shift dc dr).dst_eq⟩ := rfl

/-- Source state of a cyclically shifted toroidal rectangle `r.shift dc dr`. -/
@[simp, grind =] lemma shift_src (dc dr : Fin n) (r : ToroidalRect n) :
    (r.shift dc dr).src = shiftPerm dc dr r.src := rfl

/-- Destination state of a cyclically shifted toroidal rectangle `r.shift dc dr`. -/
@[simp, grind =] lemma shift_dst (dc dr : Fin n) (r : ToroidalRect n) :
    (r.shift dc dr).dst = shiftPerm dc dr r.dst := rfl

/-- Western column of a cyclically shifted toroidal rectangle `r.shift dc dr`. -/
@[simp, grind =] lemma shift_west (dc dr : Fin n) (r : ToroidalRect n) :
    (r.shift dc dr).west = r.west + dc := rfl

/-- Eastern column of a cyclically shifted toroidal rectangle `r.shift dc dr`. -/
@[simp, grind =] lemma shift_east (dc dr : Fin n) (r : ToroidalRect n) :
    (r.shift dc dr).east = r.east + dc := rfl

/-- Southern row of a cyclically shifted toroidal rectangle `r.shift dc dr`. -/
@[grind =] lemma shift_south (dc dr : Fin n) (r : ToroidalRect n) :
    (r.shift dc dr).south = r.south + dr := by let : NeZero n := ⟨dc.pos.ne'⟩; simp [south]

/-- Northern row of a cyclically shifted toroidal rectangle `r.shift dc dr`. -/
@[grind =] lemma shift_north (dc dr : Fin n) (r : ToroidalRect n) :
    (r.shift dc dr).north = r.north + dr := by let : NeZero n := ⟨dc.pos.ne'⟩; simp [north]

/-- Square containment in a shifted rectangle reduces to containment of `(col - dc, row - dr)` in
`r`. -/
lemma containsSquare_shift (dc dr : Fin n) (r : ToroidalRect n) (col row : Fin n) :
    (r.shift dc dr).ContainsSquare col row ↔ r.ContainsSquare (col - dc) (row - dr) := by
  let : NeZero n := ⟨dc.pos.ne'⟩
  have hcol := mem_cyclicIco_add_right (a := r.west) (b := r.east) (k := col - dc) dc
  have hrow := mem_cyclicIco_add_right (a := r.south) (b := r.north) (k := row - dr) dr
  rw [sub_add_cancel] at hcol hrow
  rw [containsSquare_iff, containsSquare_iff, shift_west, shift_east, shift_south, shift_north,
    hcol, hrow]

/-- Simultaneous cyclic translation transforms `squareMult` by subtracting `(dc, dr)` from
`(col, row)`. -/
lemma squareMult_shift (dc dr : Fin n) (r : ToroidalRect n) (col row : Fin n) :
    (r.shift dc dr).squareMult col row = r.squareMult (col - dc) (row - dr) := by
  simp only [squareMult, containsSquare_shift]

/-- Invariance of `markingCount` under simultaneous cyclic translation. -/
@[simp, grind =] lemma markingCount_shift (dc dr : Fin n) (r : ToroidalRect n)
    (P : Equiv.Perm (Fin n)) :
    (r.shift dc dr).markingCount (shiftPerm dc dr P) = r.markingCount P := by
  let : NeZero n := ⟨dc.pos.ne'⟩
  rw [markingCount_eq_sum_squareMult, markingCount_eq_sum_squareMult]
  simp_rw [squareMult_shift, shiftPerm_apply, add_sub_cancel_right, ← finAddPerm_symm_apply]
  exact Equiv.sum_comp (finAddPerm dc).symm fun c ↦ r.squareMult c (P c)

/-- Invariance of `interiorCount` under simultaneous cyclic translation. -/
@[simp, grind =] lemma interiorCount_shift (dc dr : Fin n) (r : ToroidalRect n)
    (x : Equiv.Perm (Fin n)) :
    (r.shift dc dr).interiorCount (shiftPerm dc dr x) = r.interiorCount x := by
  let : NeZero n := ⟨dc.pos.ne'⟩; rw [interiorCount_def, interiorCount_def]
  rw [← (Finset.card_map (finAddPerm dc).toEmbedding :
    ((Finset.univ.filter fun c : Fin n ↦ r.ContainsInterior c (x c)).map
      (finAddPerm dc).toEmbedding).card = _)]
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
    finAddPerm_symm_apply]
  have h : (r.shift dc dr).ContainsInterior ((k - dc) + dc) (x (k - dc) + dr) ↔
      r.ContainsInterior (k - dc) (x (k - dc)) := by
    rw [containsInterior_iff, containsInterior_iff, shift_west, shift_east, shift_south,
      shift_north, mem_cyclicIoo_add_right, mem_cyclicIoo_add_right]
  rwa [sub_add_cancel, ← shiftPerm_apply] at h

/-- Simultaneous cyclic translation preserves emptiness of toroidal rectangles. -/
lemma isEmpty_shift (dc dr : Fin n) (r : ToroidalRect n) :
    (r.shift dc dr).IsEmpty ↔ r.IsEmpty := by
  rw [isEmpty_iff, isEmpty_iff, shift_src, interiorCount_shift]

/-- Coordinate-transpose of a toroidal rectangle `r` from `r.src` to `r.dst`. -/
def transpose (r : ToroidalRect n) : ToroidalRect n where
  src := r.src.symm
  dst := r.dst.symm
  west := r.south
  east := r.north
  west_ne_east := r.south_ne_north
  dst_eq := by
    refine Equiv.Perm.ext fun k ↦ ?_; rw [Equiv.Perm.mul_apply]
    by_cases hs : k = r.south
    · subst hs; rw [Equiv.swap_apply_left, north_eq, Equiv.symm_apply_apply, ← r.dst_east,
        Equiv.symm_apply_apply]
    · by_cases hn : k = r.north
      · subst hn; rw [Equiv.swap_apply_right, south_eq, Equiv.symm_apply_apply, ← r.dst_west,
          Equiv.symm_apply_apply]
      · rw [Equiv.swap_apply_of_ne_of_ne hs hn]
        apply r.dst.injective; rw [Equiv.apply_symm_apply]
        rw [r.dst_apply_of_ne (fun h ↦ hs (by rw [south_eq, ← h, Equiv.apply_symm_apply]))
          (fun h ↦ hn (by rw [north_eq, ← h, Equiv.apply_symm_apply])), Equiv.apply_symm_apply]

/-- Definitional expansion of `Combinatorics.Grid.ToroidalRect.transpose`. -/
lemma transpose_def (r : ToroidalRect n) :
    r.transpose =
      ⟨r.src.symm, r.dst.symm, r.south, r.north, r.south_ne_north, r.transpose.dst_eq⟩ := rfl

/-- Source state of the coordinate transpose `r.transpose`. -/
@[simp, grind =] lemma transpose_src (r : ToroidalRect n) : r.transpose.src = r.src.symm := rfl

/-- Destination state of the coordinate transpose `r.transpose`. -/
@[simp, grind =] lemma transpose_dst (r : ToroidalRect n) : r.transpose.dst = r.dst.symm := rfl

/-- Western column of the coordinate transpose `r.transpose` is `r.south`. -/
@[simp, grind =] lemma transpose_west (r : ToroidalRect n) : r.transpose.west = r.south := rfl

/-- Eastern column of the coordinate transpose `r.transpose` is `r.north`. -/
@[simp, grind =] lemma transpose_east (r : ToroidalRect n) : r.transpose.east = r.north := rfl

/-- The southern row boundary of `r.transpose` is `r.west`. -/
@[grind =] lemma transpose_south (r : ToroidalRect n) : r.transpose.south = r.west := by
  simp [south]

/-- The northern row boundary of `r.transpose` is `r.east`. -/
@[grind =] lemma transpose_north (r : ToroidalRect n) : r.transpose.north = r.east := by
  simp [north]

/-- Coordinate transpose is an involution on `Combinatorics.Grid.ToroidalRect n`. -/
@[simp, grind =] lemma transpose_transpose (r : ToroidalRect n) : r.transpose.transpose = r := by
  ext <;> simp [transpose]

/-- Coordinate transpose swaps the column and row arguments of
`Combinatorics.Grid.ToroidalRect.ContainsSquare`. -/
lemma containsSquare_transpose {r : ToroidalRect n} {col row : Fin n} :
    r.transpose.ContainsSquare col row ↔ r.ContainsSquare row col := by
  rw [containsSquare_iff, containsSquare_iff, transpose_west, transpose_east, transpose_south,
    transpose_north, and_comm]

/-- Coordinate-transpose swaps the column and row arguments of `squareMult`. -/
lemma squareMult_transpose (r : ToroidalRect n) (col row : Fin n) :
    r.transpose.squareMult col row = r.squareMult row col := by
  simp only [squareMult, containsSquare_transpose]

/-- Coordinate-transpose preserves `markingCount` under inversion of the marking permutation. -/
@[simp, grind =] lemma markingCount_transpose (r : ToroidalRect n) (P : Equiv.Perm (Fin n)) :
    r.transpose.markingCount P.symm = r.markingCount P := by
  rw [markingCount_eq_sum_squareMult, markingCount_eq_sum_squareMult]
  simp_rw [squareMult_transpose]
  rw [← Equiv.sum_comp P fun d ↦ r.squareMult (P.symm d) d]
  simp

/-- Coordinate transpose swaps the column and row arguments of
`Combinatorics.Grid.ToroidalRect.ContainsInterior`. -/
lemma containsInterior_transpose {r : ToroidalRect n} {col row : Fin n} :
    r.transpose.ContainsInterior col row ↔ r.ContainsInterior row col := by
  rw [containsInterior_iff, containsInterior_iff, transpose_west, transpose_east, transpose_south,
    transpose_north, and_comm]

/-- Coordinate-transpose preserves emptiness of toroidal rectangles. -/
lemma isEmpty_transpose {r : ToroidalRect n} : r.transpose.IsEmpty ↔ r.IsEmpty := by
  simp only [isEmpty_iff_forall, containsInterior_transpose, transpose_src]
  exact ⟨fun h c ↦ by simpa using h (r.src c), fun h k ↦ by simpa using h (r.src.symm k)⟩

/-- Order-reversing dual ($180^\circ$ grid rotation) of a toroidal rectangle `r`. -/
def rev (r : ToroidalRect n) : ToroidalRect n where
  src := revPermState r.src
  dst := revPermState r.dst
  west := r.east.rev
  east := r.west.rev
  west_ne_east := Fin.rev_injective.ne r.west_ne_east.symm
  dst_eq := by
    refine Equiv.Perm.ext fun k ↦ ?_; rw [Equiv.Perm.mul_apply]
    by_cases hw : k = r.east.rev
    · subst hw; simp [revPermState]
    · by_cases he : k = r.west.rev
      · subst he; simp [revPermState]
      · rw [Equiv.swap_apply_of_ne_of_ne hw he, revPermState_apply, revPermState_apply]
        rw [r.dst_apply_of_ne (fun h ↦ he (by simp [← h])) (fun h ↦ hw (by simp [← h]))]

/-- Definitional expansion of `Combinatorics.Grid.ToroidalRect.rev`. -/
lemma rev_def (r : ToroidalRect n) :
    r.rev =
      ⟨revPermState r.src, revPermState r.dst, r.east.rev, r.west.rev,
        r.rev.west_ne_east, r.rev.dst_eq⟩ := rfl

/-- Source state of the $180^\circ$ rotated rectangle `r.rev`. -/
@[simp, grind =] lemma rev_src (r : ToroidalRect n) : r.rev.src = revPermState r.src := rfl

/-- Destination state of the $180^\circ$ rotated rectangle `r.rev`. -/
@[simp, grind =] lemma rev_dst (r : ToroidalRect n) : r.rev.dst = revPermState r.dst := rfl

/-- Western column of the $180^\circ$ rotated rectangle `r.rev`. -/
@[simp, grind =] lemma rev_west (r : ToroidalRect n) : r.rev.west = r.east.rev := rfl

/-- Eastern column of the $180^\circ$ rotated rectangle `r.rev`. -/
@[simp, grind =] lemma rev_east (r : ToroidalRect n) : r.rev.east = r.west.rev := rfl

/-- $180^\circ$ rotation `Combinatorics.Grid.ToroidalRect.rev` is an involution. -/
@[simp, grind =] lemma rev_rev (r : ToroidalRect n) : r.rev.rev = r := by ext <;> simp [rev]

/-- Southern row of the $180^\circ$ rotated rectangle `r.rev`. -/
@[grind =] lemma rev_south (r : ToroidalRect n) : r.rev.south = r.north.rev := by simp [south]

/-- Northern row of the $180^\circ$ rotated rectangle `r.rev`. -/
@[grind =] lemma rev_north (r : ToroidalRect n) : r.rev.north = r.south.rev := by simp [north]

/-- Order-reversing $180^\circ$ rotation commutes with coordinate-transpose on `ToroidalRect n`. -/
lemma rev_transpose (r : ToroidalRect n) : r.rev.transpose = r.transpose.rev := by
  ext <;> simp

/-- Square containment in `r.rev` corresponds to square containment in `r` via `(finRotate n).symm`
and `Fin.rev`. -/
lemma containsSquare_rev_iff {r : ToroidalRect n} {col row : Fin n} :
    r.rev.ContainsSquare col row ↔
      r.ContainsSquare ((finRotate n).symm col.rev) ((finRotate n).symm row.rev) := by
  have hcol := mem_cyclicIco_rev (a := r.west) (b := r.east) (k := col.rev)
  have hrow := mem_cyclicIco_rev (a := r.south) (b := r.north) (k := row.rev)
  rw [Fin.rev_rev] at hcol hrow
  rw [containsSquare_iff, containsSquare_iff, rev_west, rev_east, rev_south, rev_north, hcol, hrow]

/-- Order-reversing $180^\circ$ rotation transforms `squareMult` via `(finRotate n).symm` and
`Fin.rev`. -/
lemma squareMult_rev (r : ToroidalRect n) (col row : Fin n) :
    r.rev.squareMult col row =
      r.squareMult ((finRotate n).symm col.rev) ((finRotate n).symm row.rev) := by
  simp only [squareMult, containsSquare_rev_iff]

/-- Interior containment in `r.rev` at `(col.rev, row.rev)` agrees with interior containment in `r`
at `(col, row)`. -/
lemma containsInterior_rev {r : ToroidalRect n} {col row : Fin n} :
    r.rev.ContainsInterior col.rev row.rev ↔ r.ContainsInterior col row := by
  rw [containsInterior_iff, containsInterior_iff, rev_west, rev_east, rev_south, rev_north,
    mem_cyclicIoo_rev, mem_cyclicIoo_rev]

/-- Order-reversing $180^\circ$ rotation preserves emptiness of toroidal rectangles. -/
lemma isEmpty_rev {r : ToroidalRect n} : r.rev.IsEmpty ↔ r.IsEmpty := by
  rw [isEmpty_iff_forall, isEmpty_iff_forall]
  refine ⟨fun h c ↦ ?_, fun h c ↦ ?_⟩
  · rw [← containsInterior_rev]; simpa using h c.rev
  · have hc := h c.rev
    rw [← containsInterior_rev] at hc
    simpa using hc

end ToroidalRect

/-- The finite set of all toroidal rectangles connecting `x` to `y`. -/
def rectsBetween {n : ℕ} (x y : Equiv.Perm (Fin n)) : Finset (ToroidalRect n) :=
  Finset.univ.filter fun r ↦ r.src = x ∧ r.dst = y

/-- Definitional expansion of `Combinatorics.Grid.rectsBetween`. -/
lemma rectsBetween_def {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    rectsBetween x y = Finset.univ.filter fun r ↦ r.src = x ∧ r.dst = y := rfl

/-- Membership characterization for `Combinatorics.Grid.rectsBetween`. -/
@[simp, grind =] lemma mem_rectsBetween {n : ℕ} {x y : Equiv.Perm (Fin n)} {r : ToroidalRect n} :
    r ∈ rectsBetween x y ↔ r.src = x ∧ r.dst = y := by simp [rectsBetween]

/-- When `y` does not differ from `x` by right-multiplication by a transposition of distinct
columns, `Combinatorics.Grid.rectsBetween x y` is empty. -/
lemma rectsBetween_eq_empty_of_forall_ne_mul_swap {n : ℕ} {x y : Equiv.Perm (Fin n)}
    (h : ∀ w e : Fin n, w ≠ e → y ≠ x * Equiv.swap w e) :
    rectsBetween x y = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [mem_rectsBetween] at hr
  exact h r.west r.east r.west_ne_east (hr.2.symm.trans (hr.1 ▸ r.dst_eq))

/-- When `y` does not differ from `x` by right-multiplication by a transposition of distinct
columns, `(rectsBetween x y).card = 0`. -/
lemma card_rectsBetween_of_forall_ne_mul_swap {n : ℕ} {x y : Equiv.Perm (Fin n)}
    (h : ∀ w e : Fin n, w ≠ e → y ≠ x * Equiv.swap w e) :
    (rectsBetween x y).card = 0 := by
  rw [rectsBetween_eq_empty_of_forall_ne_mul_swap h, Finset.card_empty]

/-- No toroidal rectangle connects a grid state `x` to itself. -/
@[simp, grind =] lemma rectsBetween_self {n : ℕ} (x : Equiv.Perm (Fin n)) :
    rectsBetween x x = ∅ :=
  rectsBetween_eq_empty_of_forall_ne_mul_swap fun w e hwe heq ↦ by
    have hw : x w = (x * Equiv.swap w e) w := congrArg (fun f : Equiv.Perm (Fin n) ↦ f w) heq
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at hw
    exact hwe (x.injective hw)

/-- For every grid state `x`, `(rectsBetween x x).card = 0`. -/
lemma card_rectsBetween_self {n : ℕ} (x : Equiv.Perm (Fin n)) :
    (rectsBetween x x).card = 0 := by
  rw [rectsBetween_self, Finset.card_empty]

/-- For distinct columns `w ≠ e`, the toroidal rectangles connecting `x` to `x * Equiv.swap w e`
are the two complementary rectangles with vertical boundary pairs `(w, e)` and `(e, w)`. -/
lemma rectsBetween_mul_swap {n : ℕ} (x : Equiv.Perm (Fin n)) {w e : Fin n} (hwe : w ≠ e) :
    rectsBetween x (x * Equiv.swap w e) =
      {ToroidalRect.mkOfEndpoints x hwe, ToroidalRect.mkOfEndpoints x hwe.symm} := by
  ext r
  simp only [mem_rectsBetween, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl, hdst⟩
    have hsw : Equiv.swap r.west r.east r.west = Equiv.swap w e r.west := by
      have hf := congrArg (fun f : Equiv.Perm (Fin n) ↦ f r.west) (r.dst_eq.symm.trans hdst)
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hf
      exact r.src.injective hf
    rw [Equiv.swap_apply_left] at hsw
    by_cases hw : r.west = w
    · rw [hw, Equiv.swap_apply_left] at hsw
      exact Or.inl (ToroidalRect.ext rfl hdst hw hsw)
    · by_cases he : r.west = e
      · rw [he, Equiv.swap_apply_right] at hsw
        exact Or.inr (ToroidalRect.ext rfl (hdst.trans (by rw [Equiv.swap_comm]; rfl)) he hsw)
      · rw [Equiv.swap_apply_of_ne_of_ne hw he] at hsw
        exact absurd hsw.symm r.west_ne_east
  · rintro (rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, by simp [Equiv.swap_comm]⟩

/-- Whenever `y = x * Equiv.swap w e` for distinct columns `w ≠ e`, there are `2` connecting
toroidal rectangles from `x` to `y`. -/
lemma card_rectsBetween_mul_swap {n : ℕ} (x : Equiv.Perm (Fin n)) {w e : Fin n} (hwe : w ≠ e) :
    (rectsBetween x (x * Equiv.swap w e)).card = 2 := by
  rw [rectsBetween_mul_swap x hwe]
  exact Finset.card_pair fun h ↦ hwe (congrArg ToroidalRect.west h)

/-- For any two grid states `x` and `y`, `(rectsBetween x y).card` equals either `0` or `2`. -/
lemma card_rectsBetween_eq_zero_or_two {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    (rectsBetween x y).card = 0 ∨ (rectsBetween x y).card = 2 := by
  by_cases hex : ∃ w e : Fin n, w ≠ e ∧ y = x * Equiv.swap w e
  · rcases hex with ⟨w, e, hwe, rfl⟩
    exact Or.inr (card_rectsBetween_mul_swap x hwe)
  · push Not at hex
    exact Or.inl (card_rectsBetween_of_forall_ne_mul_swap hex)

/-- The finite set of empty toroidal rectangles connecting `x` to `y`. -/
def emptyRectsBetween {n : ℕ} (x y : Equiv.Perm (Fin n)) : Finset (ToroidalRect n) :=
  (rectsBetween x y).filter ToroidalRect.IsEmpty

/-- Definitional expansion of `Combinatorics.Grid.emptyRectsBetween`. -/
lemma emptyRectsBetween_def {n : ℕ} (x y : Equiv.Perm (Fin n)) :
    emptyRectsBetween x y = (rectsBetween x y).filter ToroidalRect.IsEmpty := rfl

/-- Membership characterization for `Combinatorics.Grid.emptyRectsBetween`. -/
@[simp, grind =] lemma mem_emptyRectsBetween {n : ℕ} {x y : Equiv.Perm (Fin n)}
    {r : ToroidalRect n} : r ∈ emptyRectsBetween x y ↔ r.src = x ∧ r.dst = y ∧ r.IsEmpty := by
  simp [emptyRectsBetween, and_assoc]

/-- For `2 ≤ n`, `Combinatorics.Grid.ToroidalRect n` is nontrivial. -/
lemma nontrivial_toroidalRect {n : ℕ} (hn : 2 ≤ n) : Nontrivial (ToroidalRect n) := by
  let w : Fin n := ⟨0, by omega⟩
  have hwe : w ≠ finRotate n w := (finRotate_ne_self hn w).symm
  refine ⟨⟨ToroidalRect.mkOfEndpoints 1 hwe, ToroidalRect.mkOfEndpoints 1 hwe.symm, fun h ↦ ?_⟩⟩
  exact hwe (congrArg ToroidalRect.west h)

/-- Non-vacuity witness for `Combinatorics.Grid.ToroidalRect.IsEmpty` on a nontrivial grid. -/
lemma exists_toroidalRect_isEmpty :
    ∃ (_ : Nontrivial (ToroidalRect 3)) (r : ToroidalRect 3), r.IsEmpty :=
  ⟨nontrivial_toroidalRect (by decide),
    ToroidalRect.mkOfEndpoints 1 (w := 0) (e := 1) (by decide),
    by simp only [ToroidalRect.isEmpty_iff]; decide⟩

/-- Non-tautology witness for `Combinatorics.Grid.ToroidalRect.IsEmpty` on a $3 \times 3$ grid. -/
lemma exists_toroidalRect_not_isEmpty : ∃ r : ToroidalRect 3, ¬ r.IsEmpty :=
  ⟨ToroidalRect.mkOfEndpoints 1 (w := 0) (e := 2) (by decide),
    by simp only [ToroidalRect.isEmpty_iff]; decide⟩

/-- Non-vacuity witness for `Combinatorics.Grid.ToroidalRect.ContainsInterior` on a nontrivial
grid. -/
lemma exists_toroidalRect_containsInterior :
    ∃ (_ : Nontrivial (ToroidalRect 3)) (r : ToroidalRect 3) (col row : Fin 3),
      r.ContainsInterior col row :=
  ⟨nontrivial_toroidalRect (by decide),
    ToroidalRect.mkOfEndpoints 1 (w := 0) (e := 2) (by decide), 1, 1,
    by simp only [ToroidalRect.containsInterior_iff]; decide⟩

/-- Non-tautology witness for `Combinatorics.Grid.ToroidalRect.ContainsInterior` on a $3 \times 3$
grid. -/
lemma exists_toroidalRect_not_containsInterior :
    ∃ (r : ToroidalRect 3) (col row : Fin 3), ¬ r.ContainsInterior col row :=
  ⟨ToroidalRect.mkOfEndpoints 1 (w := 0) (e := 1) (by decide), 2, 2,
    by simp only [ToroidalRect.containsInterior_iff]; decide⟩

/-- Non-vacuity witness for `Combinatorics.Grid.ToroidalRect.ContainsSquare` on a nontrivial
grid. -/
lemma exists_toroidalRect_containsSquare :
    ∃ (_ : Nontrivial (ToroidalRect 3)) (r : ToroidalRect 3) (col row : Fin 3),
      r.ContainsSquare col row := by
  rcases exists_toroidalRect_containsInterior with ⟨hnt, r, col, row, hint⟩
  exact ⟨hnt, r, col, row, hint.containsSquare⟩

/-- Non-tautology witness for `Combinatorics.Grid.ToroidalRect.ContainsSquare` on a $3 \times 3$
grid. -/
lemma exists_toroidalRect_not_containsSquare :
    ∃ (r : ToroidalRect 3) (col row : Fin 3), ¬ r.ContainsSquare col row :=
  ⟨ToroidalRect.mkOfEndpoints 1 (w := 0) (e := 1) (by decide), 2, 2,
    by simp only [ToroidalRect.containsSquare_iff]; decide⟩

end Combinatorics.Grid

end ToroidalRect
