module

public import PaperLib.SetTheory.Descriptive.TreeSplitting
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# $M$-adic Interval Trees, Digit Rays, and Nested $M$-adic Partitions

This module develops base-$M$ ($M \ge 2$) interval geometry on $[0, 1]$, the correspondence between
infinite digit rays `ℕ → Fin M` and points in $[0, 1]$, descriptive-tree encodings `setMAdicTree`
and bounded affine rescalings `setBoundedMAdicTree`, and concrete nested $M$-adic interval
partitions `NestedMAdicPartition` together with their compressed descriptive trees.

## Main declarations

* `MeasureTheory.mAdicIndex`, `MeasureTheory.mAdicLeft`, `MeasureTheory.mAdicRight`,
  `MeasureTheory.mAdicInterval`: base-$M$ digit indices and closed $M$-adic subintervals of
  `[0, 1]`, with endpoint, prefix-nesting, and interior-disjointness API.
* `MeasureTheory.mAdicRayToPoint`, `MeasureTheory.pointToMAdicRay`: continuous surjection from
  `ℕ → Fin M` to `[0, 1]` and its canonical right-converging section on `[0, 1)` (extended
  constantly by `M - 1` at `1`), together with finitary termination on $M$-adic rationals in
  `[0, 1)`.
* `MeasureTheory.setMAdicTree`, `MeasureTheory.mAdicAffineMap`,
  `MeasureTheory.setBoundedMAdicTree`, `MeasureTheory.stickyIsoSetBoundedMAdicTree`: descriptive
  tree $\mathcal{T}(E; M)$ of a subset `E ⊆ ℝ`, residual subtree correspondence under `Set.Ico`,
  affine rescaling onto $[\ell M^r, (\ell + 1) M^r]$, and `Descriptive.Tree.StickyIso` invariance.
* `MeasureTheory.MAdicInterval`, `MeasureTheory.NestedMAdicPartition`,
  `MeasureTheory.NestedMAdicPartition.compressedTree`: concrete $M$-adic interval carrier, nested
  partitions of `[0, 1]` with vanishing diameters (witnessed by `NestedMAdicPartition.uniform`),
  and compressed partition trees on `MAdicInterval M`.
-/

public section

namespace MeasureTheory

open Descriptive Descriptive.Tree Filter Function Set TopologicalSpace Topology
open scoped BigOperators

/-! ### 1. Base-$M$ Digits and $M$-adic Intervals in `[0, 1]` -/

section MAdicIntervals

/-- Base-$M$ integer index encoded by a finite word `u : List (Fin M)` in big-endian order. -/
def mAdicIndex (M : ℕ) (u : List (Fin M)) : ℕ :=
  u.foldl (fun acc d ↦ M * acc + d.1) 0

lemma mAdicIndex_def (M : ℕ) (u : List (Fin M)) :
    mAdicIndex M u = u.foldl (fun acc d ↦ M * acc + d.1) 0 := by rfl

@[simp, grind =]
lemma mAdicIndex_nil (M : ℕ) : mAdicIndex M [] = 0 := by rfl

@[simp, grind =]
lemma mAdicIndex_snoc (M : ℕ) (u : List (Fin M)) (d : Fin M) :
    mAdicIndex M (u ++ [d]) = M * mAdicIndex M u + d.1 := by
  simp [mAdicIndex_def]

private lemma foldl_mAdicIndex_eq (M : ℕ) (init : ℕ) (v : List (Fin M)) :
    v.foldl (fun acc d ↦ M * acc + d.1) init = M ^ v.length * init + mAdicIndex M v := by
  induction v generalizing init with
  | nil => simp [mAdicIndex_def]
  | cons d v ih =>
    simp only [mAdicIndex_def, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih (M * init + d.1), ih (M * 0 + d.1), Nat.mul_zero, Nat.zero_add, pow_succ']
    ring

/-- Concatenation formula for `mAdicIndex`. -/
theorem mAdicIndex_append (M : ℕ) (u v : List (Fin M)) :
    mAdicIndex M (u ++ v) = M ^ v.length * mAdicIndex M u + mAdicIndex M v := by
  simpa [mAdicIndex_def, List.foldl_append] using foldl_mAdicIndex_eq M (mAdicIndex M u) v

/-- Strict power bound `mAdicIndex M u < M ^ u.length`. -/
theorem mAdicIndex_lt_pow (M : ℕ) (u : List (Fin M)) : mAdicIndex M u < M ^ u.length := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u d ih =>
    rw [mAdicIndex_snoc, List.length_append, List.length_singleton, pow_succ']
    have hlt : M * mAdicIndex M u + d.1 < M * (mAdicIndex M u + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_lt_add_left d.2 _
    exact hlt.trans_le (Nat.mul_le_mul_left M ih)

/-- Index of an initial prefix `u.take k` via integer division by `M ^ (u.length - k)`. -/
theorem mAdicIndex_take (M : ℕ) (u : List (Fin M)) (k : ℕ) :
    mAdicIndex M (u.take k) = mAdicIndex M u / M ^ (u.length - k) := by
  have h := mAdicIndex_append M (u.take k) (u.drop k)
  rw [List.take_append_drop, List.length_drop, add_comm] at h
  have hpos : 0 < M ^ (u.length - k) := by
    rcases Nat.eq_zero_or_pos (u.length - k) with h0 | hlt
    · simp [h0]
    · exact Nat.pow_pos (u[k]'(Nat.lt_of_sub_pos hlt)).pos
  have hdrop : mAdicIndex M (u.drop k) < M ^ (u.length - k) := by
    simpa [List.length_drop] using mAdicIndex_lt_pow M (u.drop k)
  rw [h, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hdrop, zero_add]

/-- Words of equal length with equal `mAdicIndex` are equal. -/
theorem mAdicIndex_injective_of_length_eq {M : ℕ} {u v : List (Fin M)}
    (hlen : u.length = v.length) (hidx : mAdicIndex M u = mAdicIndex M v) : u = v := by
  induction u using List.reverseRecOn generalizing v with
  | nil => exact (List.length_eq_zero_iff.mp hlen.symm).symm
  | append_singleton u a ih =>
    cases v using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton v' b =>
      simp only [List.length_append, List.length_singleton] at hlen
      rw [mAdicIndex_snoc, mAdicIndex_snoc] at hidx
      have hab : a.1 = b.1 := by
        simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] using
          congrArg (· % M) hidx
      have huv : mAdicIndex M u = mAdicIndex M v' := by
        simpa [Nat.mul_add_div a.pos, Nat.div_eq_of_lt a.2, Nat.div_eq_of_lt b.2] using
          congrArg (· / M) hidx
      rw [ih (by omega) huv, Fin.ext hab]

/-- Left endpoint `(mAdicIndex M u : ℝ) / M ^ u.length` of the $M$-adic interval of `u`. -/
noncomputable def mAdicLeft (M : ℕ) (u : List (Fin M)) : ℝ :=
  (mAdicIndex M u : ℝ) / (M : ℝ) ^ u.length

lemma mAdicLeft_def (M : ℕ) (u : List (Fin M)) :
    mAdicLeft M u = (mAdicIndex M u : ℝ) / (M : ℝ) ^ u.length := by rfl

/-- Right endpoint `((mAdicIndex M u + 1 : ℕ) : ℝ) / M ^ u.length` of the $M$-adic interval
of `u`. -/
noncomputable def mAdicRight (M : ℕ) (u : List (Fin M)) : ℝ :=
  ((mAdicIndex M u + 1 : ℕ) : ℝ) / (M : ℝ) ^ u.length

lemma mAdicRight_def (M : ℕ) (u : List (Fin M)) :
    mAdicRight M u = ((mAdicIndex M u + 1 : ℕ) : ℝ) / (M : ℝ) ^ u.length := by rfl

/-- Closed $M$-adic subinterval `[mAdicLeft M u, mAdicRight M u] ⊆ [0, 1]` indexed by `u`. -/
noncomputable def mAdicInterval (M : ℕ) (u : List (Fin M)) : Set ℝ :=
  Set.Icc (mAdicLeft M u) (mAdicRight M u)

lemma mAdicInterval_def (M : ℕ) (u : List (Fin M)) :
    mAdicInterval M u = Set.Icc (mAdicLeft M u) (mAdicRight M u) := by rfl

@[simp, grind =]
lemma mem_mAdicInterval_iff {M : ℕ} {u : List (Fin M)} {x : ℝ} :
    x ∈ mAdicInterval M u ↔ mAdicLeft M u ≤ x ∧ x ≤ mAdicRight M u := by rfl

@[simp, grind =]
lemma mAdicLeft_nil (M : ℕ) : mAdicLeft M [] = 0 := by simp [mAdicLeft_def]

@[simp, grind =]
lemma mAdicRight_nil (M : ℕ) : mAdicRight M [] = 1 := by simp [mAdicRight_def]

@[simp, grind =]
lemma mAdicInterval_nil (M : ℕ) : mAdicInterval M [] = Set.Icc 0 1 := by simp [mAdicInterval_def]

private lemma pow_length_pos (M : ℕ) (u : List (Fin M)) : (0 : ℝ) < (M : ℝ) ^ u.length := by
  cases u with
  | nil => simp
  | cons a _ => exact pow_pos (Nat.cast_pos.mpr a.pos) _

/-- Length formula `mAdicRight M u - mAdicLeft M u = 1 / M ^ u.length`. -/
@[simp]
theorem mAdicRight_sub_mAdicLeft (M : ℕ) (u : List (Fin M)) :
    mAdicRight M u - mAdicLeft M u = 1 / (M : ℝ) ^ u.length := by
  rw [mAdicRight_def, mAdicLeft_def]; push_cast; ring

theorem mAdicLeft_nonneg (M : ℕ) (u : List (Fin M)) : 0 ≤ mAdicLeft M u := by
  rw [mAdicLeft_def]; positivity

theorem mAdicLeft_lt_mAdicRight (M : ℕ) (u : List (Fin M)) :
    mAdicLeft M u < mAdicRight M u := by
  rw [← sub_pos, mAdicRight_sub_mAdicLeft]
  exact one_div_pos.mpr (pow_length_pos M u)

theorem mAdicLeft_le_mAdicRight (M : ℕ) (u : List (Fin M)) :
    mAdicLeft M u ≤ mAdicRight M u :=
  (mAdicLeft_lt_mAdicRight M u).le

theorem mAdicRight_le_one (M : ℕ) (u : List (Fin M)) : mAdicRight M u ≤ 1 := by
  rw [mAdicRight_def, div_le_one (pow_length_pos M u)]
  exact_mod_cast (mAdicIndex_lt_pow M u : mAdicIndex M u + 1 ≤ M ^ u.length)

theorem mAdicLeft_lt_one (M : ℕ) (u : List (Fin M)) : mAdicLeft M u < 1 :=
  (mAdicLeft_lt_mAdicRight M u).trans_le (mAdicRight_le_one M u)

theorem mAdicInterval_subset_Icc (M : ℕ) (u : List (Fin M)) :
    mAdicInterval M u ⊆ Set.Icc 0 1 :=
  Set.Icc_subset_Icc (mAdicLeft_nonneg M u) (mAdicRight_le_one M u)

theorem nonempty_mAdicInterval (M : ℕ) (u : List (Fin M)) :
    (mAdicInterval M u).Nonempty :=
  ⟨mAdicLeft M u, le_rfl, mAdicLeft_le_mAdicRight M u⟩

theorem isClosed_mAdicInterval (M : ℕ) (u : List (Fin M)) : IsClosed (mAdicInterval M u) :=
  isClosed_Icc

theorem isCompact_mAdicInterval (M : ℕ) (u : List (Fin M)) : IsCompact (mAdicInterval M u) :=
  isCompact_Icc

@[simp]
theorem diam_mAdicInterval (M : ℕ) (u : List (Fin M)) :
    Metric.diam (mAdicInterval M u) = 1 / (M : ℝ) ^ u.length := by
  rw [mAdicInterval_def, Real.diam_Icc (mAdicLeft_le_mAdicRight M u), mAdicRight_sub_mAdicLeft]

/-- Child left endpoint formula `mAdicLeft M (u ++ [d])`. -/
theorem mAdicLeft_snoc (M : ℕ) (u : List (Fin M)) (d : Fin M) :
    mAdicLeft M (u ++ [d]) = mAdicLeft M u + (d.1 : ℝ) / (M : ℝ) ^ (u.length + 1) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
  have hpow : (M : ℝ) ^ u.length ≠ 0 := (pow_length_pos M u).ne'
  rw [mAdicLeft_def, mAdicIndex_snoc, List.length_append, List.length_singleton, mAdicLeft_def]
  push_cast; rw [pow_succ']; field_simp

/-- Child right endpoint formula `mAdicRight M (u ++ [d])`. -/
theorem mAdicRight_snoc (M : ℕ) (u : List (Fin M)) (d : Fin M) :
    mAdicRight M (u ++ [d]) =
      mAdicLeft M u + ((d.1 + 1 : ℕ) : ℝ) / (M : ℝ) ^ (u.length + 1) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
  have hpow : (M : ℝ) ^ u.length ≠ 0 := (pow_length_pos M u).ne'
  rw [mAdicRight_def, mAdicIndex_snoc, List.length_append, List.length_singleton, mAdicLeft_def]
  push_cast; rw [pow_succ']; field_simp; ring

private lemma mAdicLeft_le_of_prefix {M : ℕ} {u v : List (Fin M)} (h : v <+: u) :
    mAdicLeft M v ≤ mAdicLeft M u := by
  obtain ⟨w, rfl⟩ := h
  have hvpos : (0 : ℝ) < (M : ℝ) ^ v.length := pow_length_pos M v
  have hwpos : (0 : ℝ) < (M : ℝ) ^ w.length := pow_length_pos M w
  rw [mAdicLeft_def, mAdicLeft_def, mAdicIndex_append, List.length_append, pow_add,
    div_le_div_iff₀ hvpos (mul_pos hvpos hwpos)]
  push_cast
  have hw0 : (0 : ℝ) ≤ (mAdicIndex M w : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma mAdicRight_le_of_prefix {M : ℕ} {u v : List (Fin M)} (h : v <+: u) :
    mAdicRight M u ≤ mAdicRight M v := by
  obtain ⟨w, rfl⟩ := h
  have hvpos : (0 : ℝ) < (M : ℝ) ^ v.length := pow_length_pos M v
  have hwpos : (0 : ℝ) < (M : ℝ) ^ w.length := pow_length_pos M w
  rw [mAdicRight_def, mAdicRight_def, mAdicIndex_append, List.length_append, pow_add,
    div_le_div_iff₀ (mul_pos hvpos hwpos) hvpos]
  have hltR : (mAdicIndex M w : ℝ) + 1 ≤ (M : ℝ) ^ w.length := by
    exact_mod_cast (mAdicIndex_lt_pow M w : mAdicIndex M w + 1 ≤ M ^ w.length)
  push_cast
  nlinarith [hvpos]

/-- Prefix inclusion implies containment of $M$-adic intervals. -/
theorem mAdicInterval_subset_of_prefix {M : ℕ} {u v : List (Fin M)} (h : v <+: u) :
    mAdicInterval M u ⊆ mAdicInterval M v :=
  Set.Icc_subset_Icc (mAdicLeft_le_of_prefix h) (mAdicRight_le_of_prefix h)

private lemma exists_split_of_not_prefix {α : Type*} {u v : List α}
    (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    ∃ (w : List α) (a b : α) (r s : List α),
      a ≠ b ∧ u = w ++ a :: r ∧ v = w ++ b :: s := by
  induction u generalizing v with
  | nil => exact (h1 List.nil_prefix).elim
  | cons c u ih =>
    cases v with
    | nil => exact (h2 List.nil_prefix).elim
    | cons d v =>
      by_cases hcd : c = d
      · subst hcd
        obtain ⟨w, a, b, r, s, hab, hu, hv⟩ :=
          ih (fun h ↦ h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
            (fun h ↦ h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        exact ⟨c :: w, a, b, r, s, hab, by simp [hu], by simp [hv]⟩
      · exact ⟨[], c, d, u, v, hcd, rfl, rfl⟩

/-- Any two prefix-incomparable $M$-adic words have separated intervals: one lies entirely to the
left of the other. -/
theorem mAdicRight_le_mAdicLeft_or_of_not_prefix {M : ℕ} {u v : List (Fin M)}
    (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    mAdicRight M u ≤ mAdicLeft M v ∨ mAdicRight M v ≤ mAdicLeft M u := by
  obtain ⟨w, a, b, r, s, hab, rfl, rfl⟩ := exists_split_of_not_prefix h1 h2
  have hstep : ∀ (x y : Fin M) (p q : List (Fin M)), x.1 < y.1 →
      mAdicRight M (w ++ x :: p) ≤ mAdicLeft M (w ++ y :: q) := by
    intro x y p q hxy
    refine (mAdicRight_le_of_prefix (v := w ++ [x]) ⟨p, by simp⟩).trans
      (le_trans ?_ (mAdicLeft_le_of_prefix (v := w ++ [y]) ⟨q, by simp⟩))
    rw [mAdicRight_snoc, mAdicLeft_snoc]
    gcongr
    exact_mod_cast Nat.succ_le_of_lt hxy
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · exact Or.inl (hstep a b r s hlt)
  · exact Or.inr (hstep b a s r hgt)

/-- Prefix-incomparable words have disjoint interior `(mAdicLeft M u, mAdicRight M u)` and closed
interval `mAdicInterval M v`. -/
theorem disjoint_Ioo_mAdicInterval_of_not_prefix {M : ℕ} {u v : List (Fin M)}
    (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    Disjoint (Set.Ioo (mAdicLeft M u) (mAdicRight M u)) (mAdicInterval M v) := by
  refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  rcases mAdicRight_le_mAdicLeft_or_of_not_prefix h1 h2 with h | h <;>
    linarith [hx1.1, hx1.2, hx2.1, hx2.2]

/-- Prefix-incomparable words have disjoint open interiors. -/
theorem disjoint_Ioo_mAdicInterval {M : ℕ} {u v : List (Fin M)}
    (h1 : ¬ u <+: v) (h2 : ¬ v <+: u) :
    Disjoint (Set.Ioo (mAdicLeft M u) (mAdicRight M u))
      (Set.Ioo (mAdicLeft M v) (mAdicRight M v)) :=
  (disjoint_Ioo_mAdicInterval_of_not_prefix h1 h2).mono_right Set.Ioo_subset_Icc_self

/-- For `2 ≤ M`, prefix order is equivalent to reverse containment of $M$-adic intervals. -/
theorem prefix_iff_mAdicInterval_subset {M : ℕ} (hM : 2 ≤ M) {u v : List (Fin M)} :
    v <+: u ↔ mAdicInterval M u ⊆ mAdicInterval M v := by
  refine ⟨mAdicInterval_subset_of_prefix, fun hsub ↦ ?_⟩
  have hleft : mAdicLeft M v ≤ mAdicLeft M u := (hsub ⟨le_rfl, mAdicLeft_le_mAdicRight M u⟩).1
  have hright : mAdicRight M u ≤ mAdicRight M v := (hsub ⟨mAdicLeft_le_mAdicRight M u, le_rfl⟩).2
  have hlen_sub : mAdicRight M u - mAdicLeft M u ≤ mAdicRight M v - mAdicLeft M v := by linarith
  rw [mAdicRight_sub_mAdicLeft, mAdicRight_sub_mAdicLeft] at hlen_sub
  have hpow : (M : ℝ) ^ v.length ≤ (M : ℝ) ^ u.length :=
    (one_div_le_one_div (pow_length_pos M u) (pow_length_pos M v)).mp hlen_sub
  have hM1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hlen : v.length ≤ u.length := (pow_le_pow_iff_right₀ hM1).mp hpow
  by_cases hvu : v <+: u
  · exact hvu
  · by_cases huv : u <+: v
    · rw [huv.eq_of_length (le_antisymm huv.length_le hlen)]
    · have hlt := mAdicLeft_lt_mAdicRight M u
      have hmid : (mAdicLeft M u + mAdicRight M u) / 2 ∈
          Set.Ioo (mAdicLeft M u) (mAdicRight M u) := ⟨by linarith, by linarith⟩
      exact False.elim (Set.disjoint_left.mp (disjoint_Ioo_mAdicInterval_of_not_prefix huv hvu)
        hmid (hsub (Set.Ioo_subset_Icc_self hmid)))

end MAdicIntervals

/-! ### 2. Rays and Points in `[0, 1]` -/

section RaysAndPoints

/-- Real number in `[0, 1]` determined by an infinite base-$M$ digit ray `r : ℕ → Fin M`. -/
noncomputable def mAdicRayToPoint (M : ℕ) (r : ℕ → Fin M) : ℝ :=
  ⨆ n : ℕ, mAdicLeft M (Descriptive.seqPrefix r n)

lemma mAdicRayToPoint_def (M : ℕ) (r : ℕ → Fin M) :
    mAdicRayToPoint M r = ⨆ n : ℕ, mAdicLeft M (Descriptive.seqPrefix r n) := by rfl

private lemma mAdicLeft_seqPrefix_mono (M : ℕ) (r : ℕ → Fin M) :
    Monotone (fun n : ℕ ↦ mAdicLeft M (Descriptive.seqPrefix r n)) :=
  fun _ _ hmn ↦ mAdicLeft_le_of_prefix (seqPrefix_prefix_of_le r hmn)

private lemma mAdicRight_seqPrefix_anti (M : ℕ) (r : ℕ → Fin M) :
    Antitone (fun n : ℕ ↦ mAdicRight M (Descriptive.seqPrefix r n)) :=
  fun _ _ hmn ↦ mAdicRight_le_of_prefix (seqPrefix_prefix_of_le r hmn)

/-- Partial-sum expansion of `mAdicLeft M (seqPrefix r n)`. -/
theorem mAdicLeft_seqPrefix_eq_sum (M : ℕ) (r : ℕ → Fin M) (n : ℕ) :
    mAdicLeft M (Descriptive.seqPrefix r n) =
      ∑ k ∈ Finset.range n, ((r k).1 : ℝ) / (M : ℝ) ^ (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqPrefix_succ, mAdicLeft_snoc, length_seqPrefix, ih, Finset.sum_range_succ]

/-- `mAdicRayToPoint M r` lies in every prefix interval `mAdicInterval M (seqPrefix r n)`. -/
theorem mAdicRayToPoint_mem_mAdicInterval (M : ℕ) (r : ℕ → Fin M) (n : ℕ) :
    mAdicRayToPoint M r ∈ mAdicInterval M (Descriptive.seqPrefix r n) := by
  have hbdd : BddAbove (Set.range (fun k : ℕ ↦ mAdicLeft M (Descriptive.seqPrefix r k))) :=
    ⟨1, by rintro _ ⟨k, rfl⟩; exact (mAdicLeft_lt_one M _).le⟩
  rw [mAdicRayToPoint_def, mem_mAdicInterval_iff]
  refine ⟨le_ciSup hbdd n, ciSup_le fun k ↦ ?_⟩
  rcases le_total n k with hnk | hkn
  · exact (mAdicLeft_le_mAdicRight M _).trans (mAdicRight_seqPrefix_anti M r hnk)
  · exact (mAdicLeft_seqPrefix_mono M r hkn).trans (mAdicLeft_le_mAdicRight M _)

theorem mAdicRayToPoint_mem_Icc (M : ℕ) (r : ℕ → Fin M) :
    mAdicRayToPoint M r ∈ Set.Icc 0 1 := by
  simpa using mAdicRayToPoint_mem_mAdicInterval M r 0

/-- For `2 ≤ M`, the nested intervals along `r` intersect exclusively at `mAdicRayToPoint M r`. -/
theorem iInter_mAdicInterval_seqPrefix {M : ℕ} (hM : 2 ≤ M) (r : ℕ → Fin M) :
    (⋂ n : ℕ, mAdicInterval M (Descriptive.seqPrefix r n)) = {mAdicRayToPoint M r} := by
  ext y
  simp only [Set.mem_iInter, Set.mem_singleton_iff]
  refine ⟨fun hy ↦ eq_of_forall_dist_le fun ε hε ↦ ?_, fun hy n ↦
    hy ▸ mAdicRayToPoint_mem_mAdicInterval M r n⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hinv_lt : (1 / (M : ℝ)) < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast (by omega : 1 < M))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hinv_lt
  have hyn := (mem_mAdicInterval_iff).mp (hy n)
  have hrn := (mem_mAdicInterval_iff).mp (mAdicRayToPoint_mem_mAdicInterval M r n)
  have hsub : mAdicRight M (Descriptive.seqPrefix r n) -
      mAdicLeft M (Descriptive.seqPrefix r n) = (1 / (M : ℝ)) ^ n := by
    rw [mAdicRight_sub_mAdicLeft, length_seqPrefix, one_div_pow]
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma mAdicRayToPoint_eq_ofDigits (M : ℕ) (r : ℕ → Fin M) :
    mAdicRayToPoint M r = Real.ofDigits r := by
  have hterm : ∀ k : ℕ, Real.ofDigitsTerm r k = ((r k).1 : ℝ) / (M : ℝ) ^ (k + 1) := fun k ↦ by
    simp [Real.ofDigitsTerm, div_eq_mul_inv]
  have hs : Tendsto (fun n : ℕ ↦ mAdicLeft M (Descriptive.seqPrefix r n))
      atTop (𝓝 (Real.ofDigits r)) := by
    simp_rw [mAdicLeft_seqPrefix_eq_sum, ← hterm]
    exact Real.summable_ofDigitsTerm.hasSum.tendsto_sum_nat
  have hbdd : BddAbove (Set.range (fun n : ℕ ↦ mAdicLeft M (Descriptive.seqPrefix r n))) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (mAdicLeft_lt_one M _).le⟩
  exact tendsto_nhds_unique (tendsto_atTop_ciSup (mAdicLeft_seqPrefix_mono M r) hbdd) hs

/-- Infinite-series representation `mAdicRayToPoint M r = ∑' n, (r n : ℝ) / M ^ (n + 1)`. -/
theorem mAdicRayToPoint_eq_tsum (M : ℕ) (r : ℕ → Fin M) :
    mAdicRayToPoint M r = ∑' n : ℕ, ((r n).1 : ℝ) / (M : ℝ) ^ (n + 1) := by
  rw [mAdicRayToPoint_eq_ofDigits, Real.ofDigits]
  exact tsum_congr fun n ↦ by simp [Real.ofDigitsTerm, div_eq_mul_inv]

/-- Continuity of `mAdicRayToPoint M : (ℕ → Fin M) → ℝ`. -/
theorem continuous_mAdicRayToPoint (M : ℕ) : Continuous (mAdicRayToPoint M) := by
  simpa only [funext (mAdicRayToPoint_eq_ofDigits M)] using Real.continuous_ofDigits

/-- Canonical base-$M$ digit ray associated to `x ∈ ℝ`: constantly `M - 1` when `1 ≤ x`, and the
right-converging floor expansion `⌊max x 0 * M ^ (n + 1)⌋₊ % M` when `x < 1`. -/
noncomputable def pointToMAdicRay (M : ℕ) (hM : 2 ≤ M) (x : ℝ) : ℕ → Fin M :=
  if 1 ≤ x then fun _ ↦ ⟨M - 1, by omega⟩
  else fun n ↦ ⟨Nat.floor (max x 0 * (M : ℝ) ^ (n + 1)) % M, Nat.mod_lt _ (by omega)⟩

lemma pointToMAdicRay_def (M : ℕ) (hM : 2 ≤ M) (x : ℝ) :
    pointToMAdicRay M hM x =
      if 1 ≤ x then fun _ ↦ ⟨M - 1, by omega⟩
      else fun n ↦ ⟨Nat.floor (max x 0 * (M : ℝ) ^ (n + 1)) % M, Nat.mod_lt _ (by omega)⟩ := by rfl

@[simp]
theorem pointToMAdicRay_of_one_le {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    pointToMAdicRay M hM x n = ⟨M - 1, by omega⟩ := by
  simp [pointToMAdicRay_def, hx]

theorem pointToMAdicRay_of_lt_one {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (hx : x < 1) (n : ℕ) :
    (pointToMAdicRay M hM x n).1 = Nat.floor (max x 0 * (M : ℝ) ^ (n + 1)) % M := by
  simp [pointToMAdicRay_def, hx.not_ge]

private lemma floor_mul_nat_div {z : ℝ} (hz : 0 ≤ z) {M : ℕ} (hM : 0 < M) :
    Nat.floor (z * (M : ℝ)) / M = Nat.floor z := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 : Nat.floor z * M ≤ Nat.floor (z * (M : ℝ)) := by
    refine Nat.le_floor ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.floor_le hz) hMpos.le
  have h2 : Nat.floor (z * (M : ℝ)) < (Nat.floor z + 1) * M := by
    refine (Nat.floor_lt (mul_nonneg hz hMpos.le)).mpr ?_
    push_cast
    nlinarith [Nat.lt_floor_add_one z]
  have hlo : Nat.floor z ≤ Nat.floor (z * (M : ℝ)) / M := (Nat.le_div_iff_mul_le hM).mpr h1
  have hhi : Nat.floor (z * (M : ℝ)) / M < Nat.floor z + 1 := (Nat.div_lt_iff_lt_mul hM).mpr h2
  omega

/-- Exact prefix index for `pointToMAdicRay M hM x` when `x < 1`. -/
theorem mAdicIndex_seqPrefix_pointToMAdicRay_of_lt_one {M : ℕ} (hM : 2 ≤ M) {x : ℝ}
    (hx : x < 1) (n : ℕ) :
    mAdicIndex M (Descriptive.seqPrefix (pointToMAdicRay M hM x) n) =
      Nat.floor (max x 0 * (M : ℝ) ^ n) := by
  induction n with
  | zero => simp [Nat.floor_eq_zero.mpr (max_lt hx zero_lt_one)]
  | succ n ih =>
    rw [seqPrefix_succ, mAdicIndex_snoc, ih, pointToMAdicRay_of_lt_one hM hx]
    have hdiv := floor_mul_nat_div (by positivity : 0 ≤ max x 0 * (M : ℝ) ^ n) (by omega : 0 < M)
    rw [show max x 0 * (M : ℝ) ^ (n + 1) = (max x 0 * (M : ℝ) ^ n) * (M : ℝ) by
      rw [pow_succ]; ring, ← hdiv]
    exact Nat.div_add_mod _ M

/-- Exact prefix index for `pointToMAdicRay M hM x` on `x ∈ [0, 1)`. -/
theorem mAdicIndex_seqPrefix_pointToMAdicRay {M : ℕ} (hM : 2 ≤ M) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    mAdicIndex M (Descriptive.seqPrefix (pointToMAdicRay M hM x) n) =
      Nat.floor (x * (M : ℝ) ^ n) := by
  simpa [max_eq_left hx0] using mAdicIndex_seqPrefix_pointToMAdicRay_of_lt_one hM hx1 n

/-- Exact prefix index for `pointToMAdicRay M hM x` when `1 ≤ x`. -/
theorem mAdicIndex_seqPrefix_pointToMAdicRay_of_one_le {M : ℕ} (hM : 2 ≤ M) {x : ℝ}
    (hx : 1 ≤ x) (n : ℕ) :
    mAdicIndex M (Descriptive.seqPrefix (pointToMAdicRay M hM x) n) = M ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqPrefix_succ, mAdicIndex_snoc, ih, pointToMAdicRay_of_one_le hM hx]
    have hpos : 1 ≤ M ^ n := Nat.one_le_pow n M (by omega)
    have hM_le : M ≤ M * M ^ n := Nat.le_mul_of_pos_right M hpos
    dsimp only
    rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
    omega

/-- Half-open interval containment `x ∈ [mAdicLeft, mAdicRight)` along `pointToMAdicRay` on
`[0, 1)`. -/
theorem mem_Ico_mAdicInterval_seqPrefix_pointToMAdicRay {M : ℕ} (hM : 2 ≤ M) {x : ℝ}
    (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    x ∈ Set.Ico (mAdicLeft M (Descriptive.seqPrefix (pointToMAdicRay M hM x) n))
      (mAdicRight M (Descriptive.seqPrefix (pointToMAdicRay M hM x) n)) := by
  rw [Set.mem_Ico, mAdicLeft_def, mAdicRight_def, length_seqPrefix,
    mAdicIndex_seqPrefix_pointToMAdicRay hM hx.1 hx.2 n]
  have hpow : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < M)) n
  refine ⟨(div_le_iff₀ hpow).mpr (Nat.floor_le (mul_nonneg hx.1 hpow.le)),
    (lt_div_iff₀ hpow).mpr ?_⟩
  push_cast
  exact Nat.lt_floor_add_one (x * (M : ℝ) ^ n)

/-- Every `x ∈ [0, 1]` lies in `mAdicInterval M (seqPrefix (pointToMAdicRay M hM x) n)`. -/
theorem mem_mAdicInterval_seqPrefix_pointToMAdicRay {M : ℕ} (hM : 2 ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc 0 1) (n : ℕ) :
    x ∈ mAdicInterval M (Descriptive.seqPrefix (pointToMAdicRay M hM x) n) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [mem_mAdicInterval_iff, mAdicLeft_def, mAdicRight_def, length_seqPrefix,
      mAdicIndex_seqPrefix_pointToMAdicRay_of_one_le hM le_rfl n]
    have hpow_nat : 1 ≤ M ^ n := Nat.one_le_pow n M (by omega)
    have hpow : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < M)) n
    refine ⟨(div_le_one hpow).mpr (by exact_mod_cast Nat.sub_le (M ^ n) 1), ?_⟩
    rw [Nat.sub_add_cancel hpow_nat, Nat.cast_pow, div_self hpow.ne']
  · exact Set.Ico_subset_Icc_self (mem_Ico_mAdicInterval_seqPrefix_pointToMAdicRay hM ⟨hx.1, hx1⟩ n)

/-- `pointToMAdicRay M hM` is a right inverse of `mAdicRayToPoint M` on `[0, 1]`. -/
theorem mAdicRayToPoint_pointToMAdicRay {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    mAdicRayToPoint M (pointToMAdicRay M hM x) = x := by
  have hx_iInter : x ∈ ⋂ n : ℕ,
      mAdicInterval M (Descriptive.seqPrefix (pointToMAdicRay M hM x) n) :=
    Set.mem_iInter.mpr (mem_mAdicInterval_seqPrefix_pointToMAdicRay hM hx)
  rw [iInter_mAdicInterval_seqPrefix hM] at hx_iInter
  exact (Set.mem_singleton_iff.mp hx_iInter).symm

/-- Finitary rational property: if `x ∈ [0, 1)` satisfies `x * M ^ k = j` for some `j : ℕ`, then
all digits of `pointToMAdicRay M hM x` from index `k` onward vanish. -/
theorem pointToMAdicRay_eq_zero_of_mul_pow_eq {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x < 1) {k j : ℕ} (hxk : x * (M : ℝ) ^ k = (j : ℝ)) :
    ∀ n ≥ k, (pointToMAdicRay M hM x n).1 = 0 := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pointToMAdicRay_of_lt_one hM hx1, max_eq_left hx0]
  have hmul : x * (M : ℝ) ^ (k + d + 1) = ((j * M ^ (d + 1) : ℕ) : ℝ) := by
    rw [add_assoc, pow_add, ← mul_assoc, hxk]
    push_cast; ring
  rw [hmul, Nat.floor_natCast, pow_succ, ← mul_assoc, Nat.mul_mod_left]

/-- `pointToMAdicRay M hM` recovers `u` as its `u.length`-prefix at `mAdicLeft M u`. -/
theorem seqPrefix_pointToMAdicRay_mAdicLeft {M : ℕ} (hM : 2 ≤ M) (u : List (Fin M)) :
    Descriptive.seqPrefix (pointToMAdicRay M hM (mAdicLeft M u)) u.length = u := by
  refine mAdicIndex_injective_of_length_eq (by simp) ?_
  rw [mAdicIndex_seqPrefix_pointToMAdicRay hM (mAdicLeft_nonneg M u) (mAdicLeft_lt_one M u),
    mAdicLeft_def, div_mul_cancel₀ _ (pow_length_pos M u).ne', Nat.floor_natCast]

end RaysAndPoints

/-! ### 3. Tree Encoding `setMAdicTree` and Bounded Affine Rescaling -/

section SetTrees

/-- The $M$-adic descriptive tree $\mathcal{T}(E; M)$ encoding `E ∩ [0, 1]` via
`pointToMAdicRay M hM`, augmented with the root `[]` so that it is always nonempty. -/
noncomputable def setMAdicTree (M : ℕ) (hM : 2 ≤ M) (E : Set ℝ) : Descriptive.tree (Fin M) :=
  Descriptive.Tree.rootOnlyTree (Fin M) ⊔
    Descriptive.Tree.prefixTree (pointToMAdicRay M hM '' (E ∩ Set.Icc 0 1))

lemma setMAdicTree_def (M : ℕ) (hM : 2 ≤ M) (E : Set ℝ) :
    setMAdicTree M hM E =
      Descriptive.Tree.rootOnlyTree (Fin M) ⊔
        Descriptive.Tree.prefixTree (pointToMAdicRay M hM '' (E ∩ Set.Icc 0 1)) := by rfl

theorem mem_setMAdicTree_iff {M : ℕ} {hM : 2 ≤ M} {E : Set ℝ} {u : List (Fin M)} :
    u ∈ setMAdicTree M hM E ↔
      u = [] ∨
        ∃ x ∈ E ∩ Set.Icc 0 1, Descriptive.seqPrefix (pointToMAdicRay M hM x) u.length = u := by
  rw [setMAdicTree_def]
  change u ∈ Descriptive.Tree.rootOnlyTree (Fin M) ∨
      u ∈ Descriptive.Tree.prefixTree (pointToMAdicRay M hM '' (E ∩ Set.Icc 0 1)) ↔ _
  rw [mem_rootOnlyTree_iff, mem_prefixTree_iff_length]
  simp [Set.mem_image]

@[simp]
theorem nil_mem_setMAdicTree (M : ℕ) (hM : 2 ≤ M) (E : Set ℝ) : [] ∈ setMAdicTree M hM E :=
  mem_setMAdicTree_iff.mpr (Or.inl rfl)

@[gcongr]
theorem setMAdicTree_mono {M : ℕ} (hM : 2 ≤ M) {E₁ E₂ : Set ℝ} (hE : E₁ ⊆ E₂) :
    setMAdicTree M hM E₁ ≤ setMAdicTree M hM E₂ := by
  rw [setMAdicTree_def, setMAdicTree_def]
  exact sup_le_sup_left (prefixTree_mono (Set.image_mono (Set.inter_subset_inter_left _ hE))) _

@[simp]
theorem setMAdicTree_empty (M : ℕ) (hM : 2 ≤ M) :
    setMAdicTree M hM ∅ = Descriptive.Tree.rootOnlyTree (Fin M) := by
  simp [setMAdicTree_def]

/-- When `E ∩ [0, 1]` is nonempty, `setMAdicTree M hM E` equals the pure prefix tree of
`pointToMAdicRay M hM '' (E ∩ [0, 1])`. -/
theorem setMAdicTree_eq_prefixTree {M : ℕ} (hM : 2 ≤ M) {E : Set ℝ}
    (hE : (E ∩ Set.Icc 0 1).Nonempty) :
    setMAdicTree M hM E =
      Descriptive.Tree.prefixTree (pointToMAdicRay M hM '' (E ∩ Set.Icc 0 1)) := by
  rw [setMAdicTree_def, sup_eq_right]
  intro u hu
  obtain rfl := mem_rootOnlyTree_iff.mp hu
  obtain ⟨x, hx⟩ := hE
  exact mem_prefixTree_iff_length.mpr ⟨_, ⟨x, hx, rfl⟩, by simp⟩

@[simp]
theorem setMAdicTree_Icc_zero_one (M : ℕ) (hM : 2 ≤ M) :
    setMAdicTree M hM (Set.Icc 0 1) = ⊤ := by
  ext u
  change u ∈ setMAdicTree M hM (Set.Icc 0 1) ↔ u ∈ (⊤ : Descriptive.tree (Fin M))
  rw [mem_setMAdicTree_iff, Set.inter_self]
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  exact Or.inr ⟨mAdicLeft M u, ⟨mAdicLeft_nonneg M u, (mAdicLeft_lt_one M u).le⟩,
    seqPrefix_pointToMAdicRay_mAdicLeft hM u⟩

/-- Whenever `E ∩ [0, 1]` is nonempty, `setMAdicTree M hM E` is pruned. -/
theorem isPruned_setMAdicTree {M : ℕ} (hM : 2 ≤ M) {E : Set ℝ}
    (hE : (E ∩ Set.Icc 0 1).Nonempty) :
    Descriptive.Tree.IsPruned (setMAdicTree M hM E) := by
  rw [setMAdicTree_eq_prefixTree hM hE]
  exact isPruned_prefixTree _

theorem pointToMAdicRay_mem_body_setMAdicTree {M : ℕ} (hM : 2 ≤ M) {E : Set ℝ} {x : ℝ}
    (hx : x ∈ E ∩ Set.Icc 0 1) :
    pointToMAdicRay M hM x ∈ Descriptive.Tree.body (setMAdicTree M hM E) := by
  rw [setMAdicTree_def]
  exact body_mono le_sup_right (subset_body_prefixTree _ ⟨x, hx, rfl⟩)

/-- Every ray in `body (setMAdicTree M hM E)` evaluates under `mAdicRayToPoint` to a point in
`closure (E ∩ [0, 1])`. -/
theorem mAdicRayToPoint_mem_closure_inter_of_mem_body_setMAdicTree {M : ℕ} {hM : 2 ≤ M}
    {E : Set ℝ} {r : ℕ → Fin M} (hr : r ∈ Descriptive.Tree.body (setMAdicTree M hM E)) :
    mAdicRayToPoint M r ∈ closure (E ∩ Set.Icc 0 1) := by
  refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hinv_lt : (1 / (M : ℝ)) < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast (by omega : 1 < M))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hinv_lt
  have hne_nil : Descriptive.seqPrefix r (n + 1) ≠ [] := fun h ↦ by
    have hlen := congrArg List.length h
    rw [length_seqPrefix] at hlen
    simp at hlen
  obtain ⟨x, hx, hpref⟩ := (mem_setMAdicTree_iff.mp (hr (n + 1))).resolve_left hne_nil
  have hpref_n : Descriptive.seqPrefix (pointToMAdicRay M hM x) n = Descriptive.seqPrefix r n := by
    simpa [Nat.min_eq_left (Nat.le_succ n)] using congrArg (List.take n) hpref
  have hxr := (mem_mAdicInterval_iff).mp (mAdicRayToPoint_mem_mAdicInterval M r n)
  have hxx := (mem_mAdicInterval_iff).mp
    (hpref_n ▸ mem_mAdicInterval_seqPrefix_pointToMAdicRay hM hx.2 n)
  have hsub : mAdicRight M (Descriptive.seqPrefix r n) -
      mAdicLeft M (Descriptive.seqPrefix r n) = (1 / (M : ℝ)) ^ n := by
    rw [mAdicRight_sub_mAdicLeft, length_seqPrefix, one_div_pow]
  refine ⟨x, hx, ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Every ray in `body (setMAdicTree M hM E)` evaluates under `mAdicRayToPoint` to a point in
`closure E`. -/
theorem mAdicRayToPoint_mem_closure_of_mem_body_setMAdicTree {M : ℕ} {hM : 2 ≤ M}
    {E : Set ℝ} {r : ℕ → Fin M} (hr : r ∈ Descriptive.Tree.body (setMAdicTree M hM E)) :
    mAdicRayToPoint M r ∈ closure E :=
  closure_mono Set.inter_subset_left
    (mAdicRayToPoint_mem_closure_inter_of_mem_body_setMAdicTree hr)

/-- Every node `u ∈ setMAdicTree M hM E` corresponds to an interval meeting `E` when
`E ∩ [0, 1]` is nonempty. -/
theorem nonempty_mAdicInterval_inter_of_mem_setMAdicTree {M : ℕ} {hM : 2 ≤ M} {E : Set ℝ}
    (hE : (E ∩ Set.Icc 0 1).Nonempty) {u : List (Fin M)} (hu : u ∈ setMAdicTree M hM E) :
    (mAdicInterval M u ∩ E).Nonempty := by
  rcases mem_setMAdicTree_iff.mp hu with rfl | ⟨x, hx, hpref⟩
  · obtain ⟨x, hxE, hx01⟩ := hE
    exact ⟨x, by simpa using hx01, hxE⟩
  · exact ⟨x, hpref ▸ mem_mAdicInterval_seqPrefix_pointToMAdicRay hM hx.2 u.length, hx.1⟩

/-- Affine rescaling map `x ↦ x * M ^ (-r) - ℓ` sending `[ℓ * M ^ r, (ℓ + 1) * M ^ r]` onto
`[0, 1]`. -/
noncomputable def mAdicAffineMap (M : ℕ) (ℓ r : ℤ) (x : ℝ) : ℝ :=
  x * (M : ℝ) ^ (-r) - (ℓ : ℝ)

lemma mAdicAffineMap_def (M : ℕ) (ℓ r : ℤ) (x : ℝ) :
    mAdicAffineMap M ℓ r x = x * (M : ℝ) ^ (-r) - (ℓ : ℝ) := by rfl

@[simp]
lemma mAdicAffineMap_zero_zero_apply (M : ℕ) (x : ℝ) :
    mAdicAffineMap M 0 0 x = x := by
  simp [mAdicAffineMap_def]

@[simp]
lemma mAdicAffineMap_zero_zero (M : ℕ) : mAdicAffineMap M 0 0 = id := by
  ext x; simp

private lemma mAdicAffineMap_cancel {M : ℕ} (hM : 0 < M) (ℓ r : ℤ) (y : ℝ) :
    mAdicAffineMap M ℓ r ((y + (ℓ : ℝ)) * (M : ℝ) ^ r) = y := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [mAdicAffineMap_def, mul_assoc, ← zpow_add₀ hMpos.ne', add_neg_cancel, zpow_zero, mul_one,
    add_sub_cancel_right]

theorem mAdicAffineMap_mem_Icc_iff {M : ℕ} (hM : 0 < M) (ℓ r : ℤ) {x : ℝ} :
    mAdicAffineMap M ℓ r x ∈ Set.Icc 0 1 ↔
      x ∈ Set.Icc ((ℓ : ℝ) * (M : ℝ) ^ r) (((ℓ + 1 : ℤ) : ℝ) * (M : ℝ) ^ r) := by
  have hpow : (0 : ℝ) < (M : ℝ) ^ r := zpow_pos (Nat.cast_pos.mpr hM) r
  rw [Set.mem_Icc, Set.mem_Icc, mAdicAffineMap_def, zpow_neg, ← div_eq_mul_inv, sub_nonneg,
    sub_le_iff_le_add', le_div_iff₀ hpow, div_le_iff₀ hpow]
  push_cast
  rfl

theorem mAdicAffineMap_image_Icc {M : ℕ} (hM : 0 < M) (ℓ r : ℤ) :
    mAdicAffineMap M ℓ r ''
        Set.Icc ((ℓ : ℝ) * (M : ℝ) ^ r) (((ℓ + 1 : ℤ) : ℝ) * (M : ℝ) ^ r) =
      Set.Icc 0 1 := by
  ext y
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact (mAdicAffineMap_mem_Icc_iff hM ℓ r).mpr hx, fun hy ↦ ?_⟩
  refine ⟨(y + (ℓ : ℝ)) * (M : ℝ) ^ r, ?_, mAdicAffineMap_cancel hM ℓ r y⟩
  exact (mAdicAffineMap_mem_Icc_iff hM ℓ r).mp (by simpa [mAdicAffineMap_cancel hM ℓ r y] using hy)

private lemma pointToMAdicRay_shift_of_mem_Ico {M : ℕ} (hM : 2 ≤ M) {u : List (Fin M)} {x : ℝ}
    (hx : x ∈ Set.Ico (mAdicLeft M u) (mAdicRight M u)) :
    Descriptive.seqPrefix (pointToMAdicRay M hM x) u.length = u ∧
      ∀ n : ℕ,
        pointToMAdicRay M hM x (u.length + n) =
          pointToMAdicRay M hM (x * (M : ℝ) ^ u.length - (mAdicIndex M u : ℝ)) n := by
  have hpow : (0 : ℝ) < (M : ℝ) ^ u.length := pow_length_pos M u
  have hx0 : 0 ≤ x := (mAdicLeft_nonneg M u).trans hx.1
  have hx1 : x < 1 := lt_of_lt_of_le hx.2 (mAdicRight_le_one M u)
  have hleft : (mAdicIndex M u : ℝ) ≤ x * (M : ℝ) ^ u.length := by
    have h := hx.1; rw [mAdicLeft_def] at h; exact (div_le_iff₀ hpow).mp h
  have hright : x * (M : ℝ) ^ u.length < (mAdicIndex M u : ℝ) + 1 := by
    have h := hx.2; rw [mAdicRight_def] at h; exact_mod_cast (lt_div_iff₀ hpow).mp h
  have hfloor : Nat.floor (x * (M : ℝ) ^ u.length) = mAdicIndex M u :=
    Nat.floor_eq_iff (mul_nonneg hx0 hpow.le) |>.mpr ⟨hleft, hright⟩
  have hpref : Descriptive.seqPrefix (pointToMAdicRay M hM x) u.length = u := by
    refine mAdicIndex_injective_of_length_eq (by simp) ?_
    rw [mAdicIndex_seqPrefix_pointToMAdicRay hM hx0 hx1 u.length, hfloor]
  refine ⟨hpref, fun n ↦ Fin.ext ?_⟩
  let y : ℝ := x * (M : ℝ) ^ u.length - (mAdicIndex M u : ℝ)
  have hy0 : 0 ≤ y := sub_nonneg.mpr hleft
  have hy1 : y < 1 := sub_lt_iff_lt_add'.mpr (by simpa [add_comm] using hright)
  rw [pointToMAdicRay_of_lt_one hM hx1, pointToMAdicRay_of_lt_one hM hy1,
    max_eq_left hx0, max_eq_left hy0]
  have heq : x * (M : ℝ) ^ (u.length + n + 1) =
      y * (M : ℝ) ^ (n + 1) + ((mAdicIndex M u * M ^ (n + 1) : ℕ) : ℝ) := by
    dsimp [y]; push_cast; rw [add_assoc, pow_add]; ring
  rw [heq, Nat.floor_add_natCast (by positivity), Nat.pow_succ, ← mul_assoc,
    Nat.add_mul_mod_self_right]

/-- Residual subtree `subAt (setMAdicTree M hM E) u` when `E ⊆ [mAdicLeft M u, mAdicRight M u)`
and `u ∈ setMAdicTree M hM E`. -/
theorem subAt_setMAdicTree_of_mem_of_subset_Ico {M : ℕ} (hM : 2 ≤ M) {E : Set ℝ}
    {u : List (Fin M)} (hu : u ∈ setMAdicTree M hM E)
    (hE : E ⊆ Set.Ico (mAdicLeft M u) (mAdicRight M u)) :
    Descriptive.Tree.subAt (setMAdicTree M hM E) u =
      setMAdicTree M hM
        (mAdicAffineMap M (mAdicIndex M u) (-(u.length : ℤ)) '' E) := by
  have hmap_eq : ∀ x : ℝ, mAdicAffineMap M (mAdicIndex M u) (-(u.length : ℤ)) x =
      x * (M : ℝ) ^ u.length - (mAdicIndex M u : ℝ) := fun x ↦ by
    simp [mAdicAffineMap_def]
  ext v
  rw [mem_subAt, mem_setMAdicTree_iff, mem_setMAdicTree_iff]
  cases v with
  | nil =>
    simp only [List.append_nil, List.length_nil, true_or, iff_true]
    exact mem_setMAdicTree_iff.mp hu
  | cons d v' =>
    have hne1 : u ++ d :: v' ≠ [] := by simp
    have hne2 : d :: v' ≠ [] := by simp
    simp only [hne1, hne2, false_or]
    constructor
    · rintro ⟨x, ⟨hxE, _⟩, hpref⟩
      obtain ⟨_, hshift⟩ := pointToMAdicRay_shift_of_mem_Ico hM (hE hxE)
      have hy01 : mAdicAffineMap M (mAdicIndex M u) (-(u.length : ℤ)) x ∈ Set.Icc 0 1 := by
        rw [mAdicAffineMap_mem_Icc_iff (by omega : 0 < M)]
        have hxu := hE hxE
        have h1 : ((mAdicIndex M u : ℤ) : ℝ) * (M : ℝ) ^ (-(u.length : ℤ)) = mAdicLeft M u := by
          rw [mAdicLeft_def, Int.cast_natCast, zpow_neg, zpow_natCast, div_eq_mul_inv]
        have h2 : (((mAdicIndex M u : ℤ) + 1 : ℤ) : ℝ) * (M : ℝ) ^ (-(u.length : ℤ)) =
            mAdicRight M u := by
          rw [mAdicRight_def, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add,
            Nat.cast_one, zpow_neg, zpow_natCast, div_eq_mul_inv]
        rw [h1, h2]
        exact ⟨hxu.1, hxu.2.le⟩
      refine ⟨_, ⟨⟨x, hxE, rfl⟩, hy01⟩, seqPrefix_eq_iff.mpr fun i hi ↦ ?_⟩
      have hget := seqPrefix_eq_iff.mp hpref (u.length + i)
        (by simp only [List.length_append]; omega)
      simp only [List.getElem_append_right (Nat.le_add_right u.length i),
        Nat.add_sub_cancel_left] at hget
      rw [hmap_eq, ← hshift i, hget]
    · rintro ⟨y, ⟨⟨x, hxE, rfl⟩, _⟩, hpref⟩
      obtain ⟨hpref_u, hshift⟩ := pointToMAdicRay_shift_of_mem_Ico hM (hE hxE)
      refine ⟨x, ⟨hxE, mAdicInterval_subset_Icc M u (Set.Ico_subset_Icc_self (hE hxE))⟩,
        seqPrefix_eq_iff.mpr fun i hi ↦ ?_⟩
      rcases lt_or_ge i u.length with hiu | hiu
      · rw [List.getElem_append_left hiu]
        exact seqPrefix_eq_iff.mp hpref_u i hiu
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hiu
        have hj : j < (d :: v').length := by simp only [List.length_append] at hi; omega
        simp only [List.getElem_append_right (Nat.le_add_right u.length j),
          Nat.add_sub_cancel_left]
        rw [hshift j, ← hmap_eq x]
        exact seqPrefix_eq_iff.mp hpref j hj

/-- Residual subtree `subAt (setMAdicTree M hM E) u` when `E` is a nonempty subset of
`[mAdicLeft M u, mAdicRight M u)`. -/
theorem subAt_setMAdicTree_of_subset_Ico {M : ℕ} (hM : 2 ≤ M) {E : Set ℝ} (hE_ne : E.Nonempty)
    {u : List (Fin M)} (hE : E ⊆ Set.Ico (mAdicLeft M u) (mAdicRight M u)) :
    Descriptive.Tree.subAt (setMAdicTree M hM E) u =
      setMAdicTree M hM
        (mAdicAffineMap M (mAdicIndex M u) (-(u.length : ℤ)) '' E) := by
  obtain ⟨x, hxE⟩ := hE_ne
  have hu : u ∈ setMAdicTree M hM E := by
    rw [mem_setMAdicTree_iff]
    refine Or.inr ⟨x, ⟨hxE, mAdicInterval_subset_Icc M u (Set.Ico_subset_Icc_self (hE hxE))⟩,
      (pointToMAdicRay_shift_of_mem_Ico hM (hE hxE)).1⟩
  exact subAt_setMAdicTree_of_mem_of_subset_Ico hM hu hE

/-- Subtree inclusion `subAt (setMAdicTree M hM E) u ≤ ...` for any (possibly empty)
`E ⊆ [mAdicLeft M u, mAdicRight M u)`. -/
theorem subAt_setMAdicTree_le_of_subset_Ico {M : ℕ} (hM : 2 ≤ M) {E : Set ℝ}
    {u : List (Fin M)} (hE : E ⊆ Set.Ico (mAdicLeft M u) (mAdicRight M u)) :
    Descriptive.Tree.subAt (setMAdicTree M hM E) u ≤
      setMAdicTree M hM
        (mAdicAffineMap M (mAdicIndex M u) (-(u.length : ℤ)) '' E) := by
  by_cases hu : u ∈ setMAdicTree M hM E
  · exact (subAt_setMAdicTree_of_mem_of_subset_Ico hM hu hE).le
  · intro v hv
    change v ∈ Descriptive.Tree.subAt (setMAdicTree M hM E) u at hv
    rw [mem_subAt] at hv
    exact False.elim (hu (mem_of_append hv))

/-- Rescaled $M$-adic tree $\mathcal{T}_{\ell, r}(E; M)$ encoding
`E ∩ [ℓ * M ^ r, (ℓ + 1) * M ^ r]` by affine rescaling onto `[0, 1]`. -/
noncomputable def setBoundedMAdicTree (M : ℕ) (hM : 2 ≤ M) (ℓ r : ℤ) (E : Set ℝ) :
    Descriptive.tree (Fin M) :=
  setMAdicTree M hM
    (mAdicAffineMap M ℓ r ''
      (E ∩ Set.Icc ((ℓ : ℝ) * (M : ℝ) ^ r) (((ℓ + 1 : ℤ) : ℝ) * (M : ℝ) ^ r)))

lemma setBoundedMAdicTree_def (M : ℕ) (hM : 2 ≤ M) (ℓ r : ℤ) (E : Set ℝ) :
    setBoundedMAdicTree M hM ℓ r E =
      setMAdicTree M hM
        (mAdicAffineMap M ℓ r ''
          (E ∩ Set.Icc ((ℓ : ℝ) * (M : ℝ) ^ r)
            (((ℓ + 1 : ℤ) : ℝ) * (M : ℝ) ^ r))) := by rfl

@[simp]
theorem setBoundedMAdicTree_zero_zero (M : ℕ) (hM : 2 ≤ M) (E : Set ℝ) :
    setBoundedMAdicTree M hM 0 0 E = setMAdicTree M hM E := by
  rw [setBoundedMAdicTree_def, mAdicAffineMap_zero_zero, Set.image_id]
  simp only [Int.cast_zero, zpow_zero, zero_mul, zero_add, Int.cast_one, one_mul]
  rw [setMAdicTree_def, setMAdicTree_def, Set.inter_assoc, Set.inter_self]

@[simp]
theorem setBoundedMAdicTree_Icc (M : ℕ) (hM : 2 ≤ M) (ℓ r : ℤ) :
    setBoundedMAdicTree M hM ℓ r
        (Set.Icc ((ℓ : ℝ) * (M : ℝ) ^ r) (((ℓ : ℝ) + 1) * (M : ℝ) ^ r)) = ⊤ := by
  have hcast : ((ℓ : ℝ) + 1) * (M : ℝ) ^ r = ((ℓ + 1 : ℤ) : ℝ) * (M : ℝ) ^ r := by
    push_cast
    ring
  rw [hcast, setBoundedMAdicTree_def, Set.inter_self,
    mAdicAffineMap_image_Icc (by omega : 0 < M) ℓ r, setMAdicTree_Icc_zero_one]

/-- Exact affine invariance of `setBoundedMAdicTree` under the inverse scaling
`x ↦ (x + ℓ) * M ^ r`. -/
theorem setBoundedMAdicTree_image_affine (M : ℕ) (hM : 2 ≤ M) (ℓ r : ℤ) (E : Set ℝ) :
    setBoundedMAdicTree M hM ℓ r ((fun x ↦ (x + (ℓ : ℝ)) * (M : ℝ) ^ r) '' E) =
      setMAdicTree M hM E := by
  have himg :
      mAdicAffineMap M ℓ r ''
          (((fun x ↦ (x + (ℓ : ℝ)) * (M : ℝ) ^ r) '' E) ∩
            Set.Icc ((ℓ : ℝ) * (M : ℝ) ^ r) (((ℓ + 1 : ℤ) : ℝ) * (M : ℝ) ^ r)) =
        E ∩ Set.Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨_, ⟨⟨x, hxE, rfl⟩, hxI⟩, rfl⟩
      have haff := mAdicAffineMap_cancel (by omega : 0 < M) ℓ r x
      rw [haff]
      exact ⟨hxE, haff ▸ (mAdicAffineMap_mem_Icc_iff (by omega : 0 < M) ℓ r).mpr hxI⟩
    · rintro ⟨hyE, hy01⟩
      refine ⟨(y + (ℓ : ℝ)) * (M : ℝ) ^ r, ⟨⟨y, hyE, rfl⟩, ?_⟩,
        mAdicAffineMap_cancel (by omega : 0 < M) ℓ r y⟩
      exact (mAdicAffineMap_mem_Icc_iff (by omega : 0 < M) ℓ r).mp
        (by simpa [mAdicAffineMap_cancel (by omega : 0 < M) ℓ r y] using hy01)
  rw [setBoundedMAdicTree_def, himg, setMAdicTree_def, setMAdicTree_def, Set.inter_assoc,
    Set.inter_self]

/-- Canonical sticky isomorphism relating `setMAdicTree M hM E` and the affinely rescaled
bounded tree `setBoundedMAdicTree M hM ℓ r ((fun x ↦ (x + ℓ) * M ^ r) '' E)`. -/
noncomputable def stickyIsoSetBoundedMAdicTree (M : ℕ) (hM : 2 ≤ M) (ℓ r : ℤ) (E : Set ℝ) :
    Descriptive.Tree.StickyIso (setMAdicTree M hM E)
      (setBoundedMAdicTree M hM ℓ r ((fun x ↦ (x + (ℓ : ℝ)) * (M : ℝ) ^ r) '' E)) where
  toEquiv :=
    { toFun := fun u ↦ ⟨u.1, (setBoundedMAdicTree_image_affine M hM ℓ r E).symm ▸ u.2⟩
      invFun := fun v ↦ ⟨v.1, (setBoundedMAdicTree_image_affine M hM ℓ r E) ▸ v.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  length_map' _ := rfl
  prefix_iff' _ _ := Iff.rfl

lemma stickyIsoSetBoundedMAdicTree_def (M : ℕ) (hM : 2 ≤ M) (ℓ r : ℤ) (E : Set ℝ) :
    stickyIsoSetBoundedMAdicTree M hM ℓ r E =
      { toEquiv :=
          { toFun := fun u ↦ ⟨u.1, (setBoundedMAdicTree_image_affine M hM ℓ r E).symm ▸ u.2⟩
            invFun := fun v ↦ ⟨v.1, (setBoundedMAdicTree_image_affine M hM ℓ r E) ▸ v.2⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
        length_map' := fun _ ↦ rfl
        prefix_iff' := fun _ _ ↦ Iff.rfl } := by rfl

@[simp]
lemma stickyIsoSetBoundedMAdicTree_apply (M : ℕ) (hM : 2 ≤ M) (ℓ r : ℤ) (E : Set ℝ)
    (u : setMAdicTree M hM E) :
    (stickyIsoSetBoundedMAdicTree M hM ℓ r E u).1 = u.1 := by rfl

/-- Splitting number is invariant under $M$-adic affine rescaling. -/
theorem splittingNumber_setBoundedMAdicTree_image_affine (M : ℕ) (hM : 2 ≤ M) (ℓ r : ℤ)
    (E : Set ℝ) :
    Descriptive.Tree.splittingNumber
        (setBoundedMAdicTree M hM ℓ r ((fun x ↦ (x + (ℓ : ℝ)) * (M : ℝ) ^ r) '' E)) =
      Descriptive.Tree.splittingNumber (setMAdicTree M hM E) :=
  (stickyIsoSetBoundedMAdicTree M hM ℓ r E).splittingNumber_eq.symm

end SetTrees

/-! ### 4. Concrete $M$-adic Interval Carrier and Nested Partitions -/

section ConcreteIntervalsAndPartitions

/-- Concrete $M$-adic subinterval of `[0, 1]` specified by its subdivision level `level : ℕ` and
position index `index < M ^ level`. -/
@[ext]
structure MAdicInterval (M : ℕ) where
  /-- Subdivision level `l : ℕ` (length of the corresponding digit word). -/
  level : ℕ
  /-- Zero-based index `0 ≤ index < M ^ level` at level `level`. -/
  index : ℕ
  /-- Upper bound ensuring the interval lies within `[0, 1]`. -/
  index_lt : index < M ^ level
  deriving DecidableEq

namespace MAdicInterval

/-- Left endpoint `(Q.index : ℝ) / M ^ Q.level` of an `MAdicInterval M`. -/
noncomputable def left {M : ℕ} (Q : MAdicInterval M) : ℝ :=
  (Q.index : ℝ) / (M : ℝ) ^ Q.level

lemma left_def {M : ℕ} (Q : MAdicInterval M) :
    Q.left = (Q.index : ℝ) / (M : ℝ) ^ Q.level := by rfl

/-- Right endpoint `((Q.index + 1 : ℕ) : ℝ) / M ^ Q.level` of an `MAdicInterval M`. -/
noncomputable def right {M : ℕ} (Q : MAdicInterval M) : ℝ :=
  ((Q.index + 1 : ℕ) : ℝ) / (M : ℝ) ^ Q.level

lemma right_def {M : ℕ} (Q : MAdicInterval M) :
    Q.right = ((Q.index + 1 : ℕ) : ℝ) / (M : ℝ) ^ Q.level := by rfl

/-- Length `Q.right - Q.left` of an `MAdicInterval M`. -/
noncomputable def length {M : ℕ} (Q : MAdicInterval M) : ℝ :=
  Q.right - Q.left

lemma length_def {M : ℕ} (Q : MAdicInterval M) :
    Q.length = Q.right - Q.left := by rfl

/-- Underlying closed interval `Set.Icc Q.left Q.right` in `[0, 1]`. -/
noncomputable def toSet {M : ℕ} (Q : MAdicInterval M) : Set ℝ :=
  Set.Icc Q.left Q.right

lemma toSet_def {M : ℕ} (Q : MAdicInterval M) :
    Q.toSet = Set.Icc Q.left Q.right := by rfl

@[simp, grind =]
lemma mem_toSet_iff {M : ℕ} {Q : MAdicInterval M} {x : ℝ} :
    x ∈ Q.toSet ↔ Q.left ≤ x ∧ x ≤ Q.right := by rfl

private lemma pow_level_pos {M : ℕ} (Q : MAdicInterval M) : (0 : ℝ) < (M : ℝ) ^ Q.level := by
  rcases Nat.eq_zero_or_pos Q.level with h0 | hpos
  · simp [h0]
  · have hM : 0 < M := Nat.pos_of_ne_zero fun hM0 ↦ by
      have h0 : M ^ Q.level = 0 := by simp [hM0, hpos.ne']
      exact absurd (h0 ▸ Q.index_lt) (Nat.not_lt_zero _)
    exact pow_pos (Nat.cast_pos.mpr hM) _

@[simp]
theorem length_eq_inv_pow {M : ℕ} (Q : MAdicInterval M) :
    Q.length = 1 / (M : ℝ) ^ Q.level := by
  rw [length_def, right_def, left_def]; push_cast; ring

theorem left_nonneg {M : ℕ} (Q : MAdicInterval M) : 0 ≤ Q.left := by
  rw [left_def]; positivity

theorem length_pos {M : ℕ} (Q : MAdicInterval M) : 0 < Q.length := by
  rw [length_eq_inv_pow]; exact one_div_pos.mpr Q.pow_level_pos

theorem length_nonneg {M : ℕ} (Q : MAdicInterval M) : 0 ≤ Q.length := Q.length_pos.le

theorem left_lt_right {M : ℕ} (Q : MAdicInterval M) : Q.left < Q.right := sub_pos.mp Q.length_pos

theorem left_le_right {M : ℕ} (Q : MAdicInterval M) : Q.left ≤ Q.right := Q.left_lt_right.le

theorem right_le_one {M : ℕ} (Q : MAdicInterval M) : Q.right ≤ 1 := by
  rw [right_def, div_le_one Q.pow_level_pos]; exact_mod_cast Q.index_lt

theorem toSet_subset_Icc {M : ℕ} (Q : MAdicInterval M) : Q.toSet ⊆ Set.Icc 0 1 :=
  Set.Icc_subset_Icc Q.left_nonneg Q.right_le_one

theorem nonempty_toSet {M : ℕ} (Q : MAdicInterval M) : Q.toSet.Nonempty :=
  ⟨Q.left, le_rfl, Q.left_le_right⟩

theorem isClosed_toSet {M : ℕ} (Q : MAdicInterval M) : IsClosed Q.toSet := isClosed_Icc

theorem isCompact_toSet {M : ℕ} (Q : MAdicInterval M) : IsCompact Q.toSet := isCompact_Icc

@[simp]
theorem diam_toSet {M : ℕ} (Q : MAdicInterval M) : Metric.diam Q.toSet = Q.length := by
  rw [toSet_def, Real.diam_Icc Q.left_le_right, length_def]

/-- Root $M$-adic interval `[0, 1]` at level `0` and index `0`. -/
def root (M : ℕ) : MAdicInterval M where
  level := 0
  index := 0
  index_lt := by simp

lemma root_def (M : ℕ) : root M = ⟨0, 0, by simp⟩ := by rfl

@[simp]
lemma toSet_root (M : ℕ) : (root M).toSet = Set.Icc 0 1 := by
  simp [toSet_def, left_def, right_def, root_def]

instance instNonempty (M : ℕ) : Nonempty (MAdicInterval M) := ⟨root M⟩

/-- Canonical embedding of finite base-$M$ digit words `u : List (Fin M)` into `MAdicInterval M`.
-/
def ofList (M : ℕ) (_hM : 2 ≤ M) (u : List (Fin M)) : MAdicInterval M where
  level := u.length
  index := mAdicIndex M u
  index_lt := mAdicIndex_lt_pow M u

lemma ofList_def (M : ℕ) (hM : 2 ≤ M) (u : List (Fin M)) :
    ofList M hM u = ⟨u.length, mAdicIndex M u, mAdicIndex_lt_pow M u⟩ := by rfl

@[simp]
lemma ofList_level (M : ℕ) (hM : 2 ≤ M) (u : List (Fin M)) :
    (ofList M hM u).level = u.length := by rfl

@[simp]
lemma ofList_index (M : ℕ) (hM : 2 ≤ M) (u : List (Fin M)) :
    (ofList M hM u).index = mAdicIndex M u := by rfl

@[simp]
theorem left_ofList (M : ℕ) (hM : 2 ≤ M) (u : List (Fin M)) :
    (ofList M hM u).left = mAdicLeft M u := by rfl

@[simp]
theorem right_ofList (M : ℕ) (hM : 2 ≤ M) (u : List (Fin M)) :
    (ofList M hM u).right = mAdicRight M u := by rfl

theorem length_ofList (M : ℕ) (hM : 2 ≤ M) (u : List (Fin M)) :
    (ofList M hM u).length = 1 / (M : ℝ) ^ u.length := by
  simp [length_eq_inv_pow]

@[simp]
theorem toSet_ofList (M : ℕ) (hM : 2 ≤ M) (u : List (Fin M)) :
    (ofList M hM u).toSet = mAdicInterval M u := by rfl

theorem ofList_injective (M : ℕ) (hM : 2 ≤ M) : Function.Injective (ofList M hM) :=
  fun _ _ huv ↦ mAdicIndex_injective_of_length_eq (congrArg level huv) (congrArg index huv)

end MAdicInterval

/-- A nested sequence of finite $M$-adic partitions of `[0, 1]` whose interval diameters tend to
zero. -/
structure NestedMAdicPartition (M : ℕ) (hM : 2 ≤ M) where
  /-- Finite family of $M$-adic intervals at level `l : ℕ`. -/
  part : ℕ → Finset (MAdicInterval M)
  /-- Level-`l` intervals cover `[0, 1]`. -/
  cover : ∀ l : ℕ, (⋃ Q ∈ part l, Q.toSet) = Set.Icc (0 : ℝ) 1
  /-- Distinct level-`l` intervals have disjoint open interiors. -/
  disjoint_interiors : ∀ l : ℕ, ∀ Q₁ ∈ part l, ∀ Q₂ ∈ part l, Q₁ ≠ Q₂ →
    Disjoint (Set.Ioo Q₁.left Q₁.right) (Set.Ioo Q₂.left Q₂.right)
  /-- Every interval at level `l` is contained in an interval at any coarser level `k < l`. -/
  nested : ∀ ⦃k l : ℕ⦄, k < l → ∀ Q ∈ part l, ∃ Q' ∈ part k, Q.toSet ⊆ Q'.toSet
  /-- Maximum diameter at level `l` tends to `0` as `l → ∞`. -/
  diam_tendsto : ∀ ε > 0, ∃ L : ℕ, ∀ l ≥ L, ∀ Q ∈ part l, Q.length < ε

namespace NestedMAdicPartition

section PartitionAPI

variable {M : ℕ} {hM : 2 ≤ M}

theorem part_nonempty (P : NestedMAdicPartition M hM) (l : ℕ) : (P.part l).Nonempty := by
  have h0 : (0 : ℝ) ∈ ⋃ Q ∈ P.part l, Q.toSet := by rw [P.cover l]; exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨Q, hQ, -⟩ := Set.mem_iUnion₂.mp h0
  exact ⟨Q, hQ⟩

private lemma mid_mem_Ioo_of_subset {Q Q' : MAdicInterval M} (hsub : Q.toSet ⊆ Q'.toSet) :
    (Q.left + Q.right) / 2 ∈ Set.Ioo Q'.left Q'.right := by
  have hlt := Q.left_lt_right
  have h1 : Q'.left ≤ Q.left := (hsub ⟨le_rfl, Q.left_le_right⟩).1
  have h2 : Q.right ≤ Q'.right := (hsub ⟨Q.left_le_right, le_rfl⟩).2
  exact ⟨by linarith, by linarith⟩

/-- Unique parent interval at any coarser level `k ≤ l`. -/
theorem exists_unique_parent (P : NestedMAdicPartition M hM) {k l : ℕ} (hkl : k ≤ l)
    {Q : MAdicInterval M} (hQ : Q ∈ P.part l) :
    ∃! Q' : MAdicInterval M, Q' ∈ P.part k ∧ Q.toSet ⊆ Q'.toSet := by
  rcases eq_or_lt_of_le hkl with rfl | hlt
  · refine ⟨Q, ⟨hQ, Subset.rfl⟩, fun Q' ⟨hQ', hsub⟩ ↦ by_contra fun hne ↦ ?_⟩
    exact Set.disjoint_left.mp (P.disjoint_interiors k Q hQ Q' hQ' (Ne.symm hne))
      (mid_mem_Ioo_of_subset Subset.rfl) (mid_mem_Ioo_of_subset hsub)
  · obtain ⟨Q', hQ', hsub⟩ := P.nested hlt Q hQ
    refine ⟨Q', ⟨hQ', hsub⟩, fun Q'' ⟨hQ'', hsub''⟩ ↦ by_contra fun hne ↦ ?_⟩
    exact Set.disjoint_left.mp (P.disjoint_interiors k Q'' hQ'' Q' hQ' hne)
      (mid_mem_Ioo_of_subset hsub'') (mid_mem_Ioo_of_subset hsub)

/-- Every point `x ∈ Q.toSet` for `Q ∈ P.part k` lies in some child `Q' ∈ P.part (k + 1)` with
`Q'.toSet ⊆ Q.toSet`. -/
theorem exists_child_mem_of_mem (P : NestedMAdicPartition M hM) {k : ℕ}
    {Q : MAdicInterval M} (hQ : Q ∈ P.part k) {x : ℝ} (hx : x ∈ Q.toSet) :
    ∃ Q' ∈ P.part (k + 1), Q'.toSet ⊆ Q.toSet ∧ x ∈ Q'.toSet := by
  classical
  let S : Finset (MAdicInterval M) := (P.part (k + 1)).filter fun Q' ↦ Q'.toSet ⊆ Q.toSet
  have hIoo : Set.Ioo Q.left Q.right ⊆ ⋃ Q' ∈ S, Q'.toSet := by
    intro y hy
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := Q.toSet_subset_Icc (Set.Ioo_subset_Icc_self hy)
    rw [← P.cover (k + 1)] at hy01
    obtain ⟨Q', hQ'mem, hyQ'⟩ := Set.mem_iUnion₂.mp hy01
    obtain ⟨Q'', hQ''mem, hsub⟩ := P.nested (Nat.lt_succ_self k) Q' hQ'mem
    have hQ''_eq : Q'' = Q := by
      by_contra hne
      have hy_cl : y ∈ closure (Set.Ioo Q'.left Q'.right) := by
        rw [closure_Ioo Q'.left_lt_right.ne]; exact hyQ'
      obtain ⟨z, hzQ, hzQ'⟩ := mem_closure_iff.mp hy_cl (Set.Ioo Q.left Q.right) isOpen_Ioo hy
      have h1 : Q''.left ≤ Q'.left := (hsub ⟨le_rfl, Q'.left_le_right⟩).1
      have h2 : Q'.right ≤ Q''.right := (hsub ⟨Q'.left_le_right, le_rfl⟩).2
      exact Set.disjoint_left.mp (P.disjoint_interiors k Q hQ Q'' hQ''mem (Ne.symm hne))
        hzQ ⟨h1.trans_lt hzQ'.1, hzQ'.2.trans_le h2⟩
    subst hQ''_eq
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hQ'mem, hsub⟩) hyQ'
  have hclos : closure (Set.Ioo Q.left Q.right) ⊆ ⋃ Q' ∈ S, Q'.toSet :=
    closure_minimal hIoo (S.finite_toSet.isClosed_biUnion fun Q' _ ↦ Q'.isClosed_toSet)
  rw [closure_Ioo Q.left_lt_right.ne] at hclos
  obtain ⟨Q', hQ'S, hxQ'⟩ := Set.mem_iUnion₂.mp (hclos hx)
  obtain ⟨hQ'mem, hsub⟩ := Finset.mem_filter.mp hQ'S
  exact ⟨Q', hQ'mem, hsub, hxQ'⟩

/-- Level-wise supremum of interval lengths tends to `0`. -/
theorem tendsto_sup_length_zero (P : NestedMAdicPartition M hM) :
    Tendsto (fun l : ℕ ↦ ⨆ Q ∈ P.part l, Q.length) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨L, hL⟩ := P.diam_tendsto (ε / 2) (half_pos hε)
  refine ⟨L, fun l hl ↦ ?_⟩
  have h0 : 0 ≤ ⨆ Q ∈ P.part l, Q.length := by
    obtain ⟨Q₀, hQ₀⟩ := P.part_nonempty l
    have hbdd : BddAbove (Set.range fun Q : MAdicInterval M ↦ ⨆ (_ : Q ∈ P.part l), Q.length) :=
      ⟨1, by
        rintro _ ⟨Q, rfl⟩
        dsimp only
        by_cases hQ : Q ∈ P.part l
        · rw [ciSup_pos hQ, MAdicInterval.length_def]
          linarith [Q.left_nonneg, Q.right_le_one]
        · simp [hQ]⟩
    exact le_ciSup_of_le hbdd Q₀ (by rw [ciSup_pos hQ₀]; exact Q₀.length_nonneg)
  have hle : (⨆ Q ∈ P.part l, Q.length) ≤ ε / 2 := by
    refine ciSup_le fun Q ↦ ?_
    by_cases hQ : Q ∈ P.part l
    · rw [ciSup_pos hQ]; exact (hL l hl Q hQ).le
    · simp only [hQ]
      rw [iSup, Set.range_eq_empty, Real.sSup_empty]
      exact (half_pos hε).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

end PartitionAPI

/-- Uniform $M$-adic partition of `[0, 1]` whose level `l` consists of all `M ^ l` intervals of
length `M ^ (-l)`. -/
def uniform (M : ℕ) (hM : 2 ≤ M) : NestedMAdicPartition M hM where
  part l := (Finset.univ : Finset (Fin (M ^ l))).image fun j ↦ ⟨l, j.1, j.2⟩
  cover l := by
    refine Subset.antisymm (Set.iUnion₂_subset fun Q _ ↦ Q.toSet_subset_Icc) fun x hx ↦ ?_
    have hpow_nat : 0 < M ^ l := Nat.pow_pos (by omega)
    have hpow : (0 : ℝ) < (M : ℝ) ^ l := pow_pos (by exact_mod_cast (by omega : 0 < M)) l
    rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · let j : Fin (M ^ l) := ⟨M ^ l - 1, Nat.sub_lt hpow_nat zero_lt_one⟩
      let Q : MAdicInterval M := ⟨l, j.1, j.2⟩
      refine Set.mem_biUnion (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) ?_
      rw [MAdicInterval.mem_toSet_iff]
      have htop : j.1 + 1 = M ^ l := Nat.sub_add_cancel hpow_nat
      have hQright : Q.right = 1 := by
        rw [MAdicInterval.right_def, show Q.index + 1 = M ^ l from htop, Nat.cast_pow]
        exact div_self hpow.ne'
      exact ⟨Q.left_le_right.trans_eq hQright, hQright.ge⟩
    · have hk_lt : Nat.floor (x * (M : ℝ) ^ l) < M ^ l :=
        (Nat.floor_lt (mul_nonneg hx.1 hpow.le)).mpr
          (by exact_mod_cast mul_lt_of_lt_one_left hpow hx1)
      let j : Fin (M ^ l) := ⟨Nat.floor (x * (M : ℝ) ^ l), hk_lt⟩
      refine Set.mem_biUnion (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) ?_
      rw [MAdicInterval.mem_toSet_iff, MAdicInterval.left_def, MAdicInterval.right_def]
      refine ⟨(div_le_iff₀ hpow).mpr (Nat.floor_le (mul_nonneg hx.1 hpow.le)),
        (le_div_iff₀ hpow).mpr ?_⟩
      push_cast
      exact (Nat.lt_floor_add_one (x * (M : ℝ) ^ l)).le
  disjoint_interiors l Q₁ hQ₁ Q₂ hQ₂ hne := by
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hQ₁
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hQ₂
    have hj : j₁.1 ≠ j₂.1 := fun h ↦ hne (MAdicInterval.ext rfl h)
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have hlt_le : ∀ {a b : Fin (M ^ l)}, a.1 < b.1 →
        (⟨l, a.1, a.2⟩ : MAdicInterval M).right ≤ (⟨l, b.1, b.2⟩ : MAdicInterval M).left := by
      intro a b hab
      rw [MAdicInterval.right_def, MAdicInterval.left_def]
      gcongr; exact_mod_cast Nat.succ_le_of_lt hab
    rcases lt_or_gt_of_ne hj with h | h
    · linarith [hx₁.2, hx₂.1, hlt_le h]
    · linarith [hx₂.2, hx₁.1, hlt_le h]
  nested k l hkl Q hQ := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ
    have hdpos : 0 < M ^ (l - k) := Nat.pow_pos (by omega)
    have hsplit : M ^ l = M ^ k * M ^ (l - k) := by rw [← pow_add, Nat.add_sub_of_le hkl.le]
    have hq_lt : j.1 / M ^ (l - k) < M ^ k := by
      rw [Nat.div_lt_iff_lt_mul hdpos, ← hsplit]; exact j.2
    let j' : Fin (M ^ k) := ⟨j.1 / M ^ (l - k), hq_lt⟩
    refine ⟨⟨k, j'.1, j'.2⟩, Finset.mem_image.mpr ⟨j', Finset.mem_univ j', rfl⟩, ?_⟩
    have hpow_k : (0 : ℝ) < (M : ℝ) ^ k := pow_pos (by exact_mod_cast (by omega : 0 < M)) k
    have hpow_d : (0 : ℝ) < (M : ℝ) ^ (l - k) := pow_pos (by exact_mod_cast (by omega : 0 < M)) _
    have hpow_l : (M : ℝ) ^ l = (M : ℝ) ^ k * (M : ℝ) ^ (l - k) := by exact_mod_cast hsplit
    rw [MAdicInterval.toSet_def, MAdicInterval.toSet_def]
    refine Set.Icc_subset_Icc ?_ ?_
    · rw [MAdicInterval.left_def, MAdicInterval.left_def, hpow_l,
        div_le_div_iff₀ hpow_k (mul_pos hpow_k hpow_d)]
      have hmulR : (j'.1 : ℝ) * (M : ℝ) ^ (l - k) ≤ (j.1 : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self j.1 (M ^ (l - k))
      nlinarith
    · rw [MAdicInterval.right_def, MAdicInterval.right_def, hpow_l,
        div_le_div_iff₀ (mul_pos hpow_k hpow_d) hpow_k]
      have hmul_lt : j.1 < (j'.1 + 1) * M ^ (l - k) := by
        simpa [j', Nat.add_mul] using Nat.lt_div_mul_add hdpos (a := j.1)
      have hmulR : ((j.1 + 1 : ℕ) : ℝ) ≤ ((j'.1 + 1 : ℕ) : ℝ) * (M : ℝ) ^ (l - k) := by
        exact_mod_cast Nat.succ_le_of_lt hmul_lt
      nlinarith
  diam_tendsto ε hε := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hinv_lt : (1 / (M : ℝ)) < 1 :=
      (div_lt_one hMpos).mpr (by exact_mod_cast (by omega : 1 < M))
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hε hinv_lt
    refine ⟨L, fun l hl Q hQ ↦ ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hQ
    rw [MAdicInterval.length_eq_inv_pow, ← one_div_pow]
    exact (pow_le_pow_of_le_one (by positivity) hinv_lt.le hl).trans_lt hL

lemma uniform_def (M : ℕ) (hM : 2 ≤ M) (l : ℕ) :
    (uniform M hM).part l =
      (Finset.univ : Finset (Fin (M ^ l))).image fun j ↦ ⟨l, j.1, j.2⟩ := by rfl

section CompressedTree

variable {M : ℕ} {hM : 2 ≤ M}

/-- Compressed descriptive tree associated to a nested $M$-adic partition `P` and a set `E ⊆ ℝ`:
its level-`n` nodes are nested chains `[Q₀, …, Q_{n-1}]` with `Q_i ∈ P.part i` and
`(Q_i.toSet ∩ E).Nonempty`. -/
def compressedTree (P : NestedMAdicPartition M hM) (E : Set ℝ) :
    Descriptive.tree (MAdicInterval M) where
  val := {u : List (MAdicInterval M) |
    (∀ (i : ℕ) (_ : i < u.length), u[i] ∈ P.part i ∧ (u[i].toSet ∩ E).Nonempty) ∧
    (∀ (i : ℕ) (_ : i + 1 < u.length), u[i + 1].toSet ⊆ u[i].toSet)}
  property := by
    rintro u Q ⟨h1, h2⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hi' : i < (u ++ [Q]).length := by simp; omega
      simpa [List.getElem_append_left hi] using h1 i hi'
    · have hi' : i + 1 < (u ++ [Q]).length := by simp; omega
      have hsub := h2 i hi'
      rwa [List.getElem_append_left (by omega : i + 1 < u.length),
        List.getElem_append_left (by omega : i < u.length)] at hsub

lemma compressedTree_def (P : NestedMAdicPartition M hM) (E : Set ℝ) :
    (P.compressedTree E : Set (List (MAdicInterval M))) =
      {u : List (MAdicInterval M) |
        (∀ (i : ℕ) (_ : i < u.length), u[i] ∈ P.part i ∧ (u[i].toSet ∩ E).Nonempty) ∧
        (∀ (i : ℕ) (_ : i + 1 < u.length), u[i + 1].toSet ⊆ u[i].toSet)} := by rfl

@[simp, grind =]
theorem mem_compressedTree_iff (P : NestedMAdicPartition M hM) (E : Set ℝ)
    {u : List (MAdicInterval M)} :
    u ∈ P.compressedTree E ↔
      (∀ (i : ℕ) (_ : i < u.length), u[i] ∈ P.part i ∧ (u[i].toSet ∩ E).Nonempty) ∧
      (∀ (i : ℕ) (_ : i + 1 < u.length), u[i + 1].toSet ⊆ u[i].toSet) := by rfl

theorem nil_mem_compressedTree (P : NestedMAdicPartition M hM) (E : Set ℝ) :
    [] ∈ P.compressedTree E := by simp

theorem mem_part_of_mem_compressedTree {P : NestedMAdicPartition M hM} {E : Set ℝ}
    {u : List (MAdicInterval M)} (hu : u ∈ P.compressedTree E) {i : ℕ} (hi : i < u.length) :
    u[i] ∈ P.part i :=
  ((mem_compressedTree_iff P E).mp hu).1 i hi |>.1

theorem nonempty_inter_of_mem_compressedTree {P : NestedMAdicPartition M hM} {E : Set ℝ}
    {u : List (MAdicInterval M)} (hu : u ∈ P.compressedTree E) {i : ℕ} (hi : i < u.length) :
    (u[i].toSet ∩ E).Nonempty :=
  ((mem_compressedTree_iff P E).mp hu).1 i hi |>.2

/-- Nesting along any pair of indices `i ≤ j < u.length` in `P.compressedTree E`. -/
theorem toSet_subset_of_mem_compressedTree {P : NestedMAdicPartition M hM} {E : Set ℝ}
    {u : List (MAdicInterval M)} (hu : u ∈ P.compressedTree E) {i j : ℕ}
    (hij : i ≤ j) (hj : j < u.length) :
    u[j].toSet ⊆ u[i].toSet := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    exact (((mem_compressedTree_iff P E).mp hu).2 (i + d) (by omega)).trans
      (ih (by omega) (by omega))

/-- One-step extension characterization in `P.compressedTree E`. -/
theorem mem_compressedTree_append_singleton_iff {P : NestedMAdicPartition M hM} {E : Set ℝ}
    {u : List (MAdicInterval M)} (hu : u ∈ P.compressedTree E) (Q : MAdicInterval M) :
    u ++ [Q] ∈ P.compressedTree E ↔
      Q ∈ P.part u.length ∧ (Q.toSet ∩ E).Nonempty ∧
        ∀ hpos : 0 < u.length, Q.toSet ⊆ u[u.length - 1].toSet := by
  rw [mem_compressedTree_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hlast := h1 u.length (by simp)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hlast
    refine ⟨hlast.1, hlast.2, fun hpos ↦ ?_⟩
    have hstep := h2 (u.length - 1) (by simp; omega)
    have hidx1 : u.length - 1 + 1 = u.length := Nat.sub_add_cancel hpos
    simpa [hidx1, List.getElem_append_left (by omega : u.length - 1 < u.length)] using hstep
  · rintro ⟨hQ, hQE, hsub⟩
    obtain ⟨hu1, hu2⟩ := (mem_compressedTree_iff P E).mp hu
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp (by simpa using hi) with hiu | rfl
      · simpa [List.getElem_append_left hiu] using hu1 i hiu
      · simpa using And.intro hQ hQE
    · have hi' : i + 1 ≤ u.length := by simpa using hi
      rcases eq_or_lt_of_le hi' with heq | hlt
      · have hpos : 0 < u.length := by omega
        have hi_eq : i = u.length - 1 := by omega
        subst hi_eq
        simpa [Nat.sub_add_cancel hpos,
          List.getElem_append_left (by omega : u.length - 1 < u.length)] using hsub hpos
      · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
        exact hu2 i hlt

@[gcongr]
theorem compressedTree_mono (P : NestedMAdicPartition M hM) {E₁ E₂ : Set ℝ} (hE : E₁ ⊆ E₂) :
    P.compressedTree E₁ ≤ P.compressedTree E₂ := by
  intro u hu
  change u ∈ P.compressedTree E₁ at hu
  change u ∈ P.compressedTree E₂
  rw [mem_compressedTree_iff] at hu ⊢
  exact ⟨fun i hi ↦ ⟨(hu.1 i hi).1, (hu.1 i hi).2.mono (Set.inter_subset_inter_right _ hE)⟩, hu.2⟩

@[simp]
theorem compressedTree_empty (P : NestedMAdicPartition M hM) :
    P.compressedTree ∅ = Descriptive.Tree.rootOnlyTree (MAdicInterval M) := by
  ext u
  rw [mem_compressedTree_iff, mem_rootOnlyTree_iff]
  refine ⟨fun ⟨h1, _⟩ ↦ by_contra fun hne ↦ ?_, fun h ↦ by subst h; simp⟩
  simpa using (h1 0 (List.length_pos_iff.mpr hne)).2

/-- Whenever `E ∩ [0, 1]` is nonempty, `P.compressedTree E` is pruned. -/
theorem isPruned_compressedTree (P : NestedMAdicPartition M hM) {E : Set ℝ}
    (hE : (E ∩ Set.Icc 0 1).Nonempty) :
    Descriptive.Tree.IsPruned (P.compressedTree E) := by
  intro u hu
  cases u using List.reverseRecOn with
  | nil =>
    obtain ⟨x, hxE, hx01⟩ := hE
    rw [← P.cover 0] at hx01
    obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp hx01
    exact ⟨Q, (mem_compressedTree_append_singleton_iff hu Q).mpr
      ⟨hQ, ⟨x, hxQ, hxE⟩, fun h ↦ by simp at h⟩⟩
  | append_singleton u Q =>
    have hQmem := mem_part_of_mem_compressedTree hu (i := u.length) (by simp)
    have hQE := nonempty_inter_of_mem_compressedTree hu (i := u.length) (by simp)
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] at hQmem hQE
    obtain ⟨x, hxQ, hxE⟩ := hQE
    obtain ⟨Q', hQ'mem, hsub, hxQ'⟩ := P.exists_child_mem_of_mem hQmem hxQ
    refine ⟨Q', (mem_compressedTree_append_singleton_iff hu Q').mpr ?_⟩
    exact ⟨by simpa using hQ'mem, ⟨x, hxQ', hxE⟩, fun _ ↦ by simpa using hsub⟩

/-- Every point `x ∈ E ∩ [0, 1]` is tracked by an infinite branch in `body (P.compressedTree E)`.
-/
theorem exists_mem_body_compressedTree_of_mem (P : NestedMAdicPartition M hM) {E : Set ℝ}
    {x : ℝ} (hxE : x ∈ E) (hx01 : x ∈ Set.Icc 0 1) :
    ∃ r ∈ Descriptive.Tree.body (P.compressedTree E), ∀ n : ℕ, x ∈ (r n).toSet := by
  have hQ0 : ∃ Q : MAdicInterval M, Q ∈ P.part 0 ∧ x ∈ Q.toSet := by
    rw [← P.cover 0] at hx01
    obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp hx01
    exact ⟨Q, hQ, hxQ⟩
  let Q₀ : {Q : MAdicInterval M // Q ∈ P.part 0 ∧ x ∈ Q.toSet} := ⟨hQ0.choose, hQ0.choose_spec⟩
  let step : ∀ n, {Q : MAdicInterval M // Q ∈ P.part n ∧ x ∈ Q.toSet} →
      {Q' : MAdicInterval M // Q' ∈ P.part (n + 1) ∧ x ∈ Q'.toSet} := fun _ ⟨Q, hQ, hxQ⟩ ↦
    let h := P.exists_child_mem_of_mem hQ hxQ
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩
  let seq : ∀ n : ℕ, {Q : MAdicInterval M // Q ∈ P.part n ∧ x ∈ Q.toSet} := Nat.rec Q₀ step
  let r : ℕ → MAdicInterval M := fun n ↦ (seq n).1
  refine ⟨r, fun n ↦ (mem_compressedTree_iff P E).mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
    fun n ↦ (seq n).2.2⟩
  · rw [length_seqPrefix] at hi
    rw [getElem_seqPrefix]
    exact ⟨(seq i).2.1, ⟨x, (seq i).2.2, hxE⟩⟩
  · rw [length_seqPrefix] at hi
    rw [getElem_seqPrefix r n (i + 1) (by rw [length_seqPrefix]; omega), getElem_seqPrefix]
    exact (P.exists_child_mem_of_mem (seq i).2.1 (seq i).2.2).choose_spec.2.1

/-- Every infinite branch `r ∈ body (P.compressedTree E)` intersects at a unique point
`x ∈ closure (E ∩ [0, 1])`. -/
theorem iInter_toSet_of_mem_body_compressedTree (P : NestedMAdicPartition M hM) {E : Set ℝ}
    {r : ℕ → MAdicInterval M} (hr : r ∈ Descriptive.Tree.body (P.compressedTree E)) :
    ∃ x ∈ closure (E ∩ Set.Icc 0 1), (⋂ n : ℕ, (r n).toSet) = {x} := by
  have hnest : ∀ n : ℕ, (r (n + 1)).toSet ⊆ (r n).toSet := fun n ↦ by
    have hmem := (mem_compressedTree_iff P E).mp (mem_body_iff.mp hr (n + 2))
    have hsub := hmem.2 n (by rw [length_seqPrefix]; omega)
    rwa [getElem_seqPrefix, getElem_seqPrefix] at hsub
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n ↦ (r n).toSet) hnest (fun n ↦ (r n).nonempty_toSet)
    (r 0).isCompact_toSet (fun n ↦ (r n).isClosed_toSet)
  have hpart : ∀ n : ℕ, r n ∈ P.part n := fun n ↦ by
    have hmem := mem_part_of_mem_compressedTree (mem_body_iff.mp hr (n + 1))
      (i := n) (by rw [length_seqPrefix]; omega)
    rwa [getElem_seqPrefix] at hmem
  have hInter_eq : (⋂ n : ℕ, (r n).toSet) = {x} := by
    ext y
    refine ⟨fun hy ↦ eq_of_forall_dist_le fun ε hε ↦ ?_, fun hy ↦ hy ▸ hx⟩
    obtain ⟨L, hL⟩ := P.diam_tendsto ε hε
    have hlen := hL L le_rfl (r L) (hpart L)
    have hxL := (MAdicInterval.mem_toSet_iff).mp (Set.mem_iInter.mp hx L)
    have hyL := (MAdicInterval.mem_toSet_iff).mp (Set.mem_iInter.mp hy L)
    rw [MAdicInterval.length_def] at hlen
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hx_cl : x ∈ closure (E ∩ Set.Icc 0 1) := by
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨L, hL⟩ := P.diam_tendsto ε hε
    have hlen := hL L le_rfl (r L) (hpart L)
    have hne : ((r L).toSet ∩ E).Nonempty := by
      have hmem := nonempty_inter_of_mem_compressedTree (mem_body_iff.mp hr (L + 1))
        (i := L) (by rw [length_seqPrefix]; omega)
      rwa [getElem_seqPrefix] at hmem
    obtain ⟨z, hzL, hzE⟩ := hne
    have hxL := (MAdicInterval.mem_toSet_iff).mp (Set.mem_iInter.mp hx L)
    have hzL' := (MAdicInterval.mem_toSet_iff).mp hzL
    rw [MAdicInterval.length_def] at hlen
    refine ⟨z, ⟨hzE, (r L).toSet_subset_Icc hzL⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  exact ⟨x, hx_cl, hInter_eq⟩

end CompressedTree

end NestedMAdicPartition

end ConcreteIntervalsAndPartitions

end MeasureTheory
