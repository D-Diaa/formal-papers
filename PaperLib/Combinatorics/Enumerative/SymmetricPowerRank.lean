module

public import PaperLib.Combinatorics.Enumerative.RectangularPartition
public import Mathlib.Data.Sym.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Symmetric-Power Ranks, Betti Generating Series, Stabilization, and Codimension Two

Combinatorics and formal generating series of the symmetric-power cohomology / Chow ranks
$r_{n, d}(i) = \#\{(j_0, \dots, j_{d-1}) \in \{0, \dots, n\}^d : j_0 \le \dots \le j_{d-1},\;
\sum_a j_a = i\}$ and their Betti-weighted generalizations for arbitrary finitely supported even
Betti profiles: canonical bijections with rectangular partitions and unordered tuples in
`Sym (Fin (n + 1)) d`, two-variable generating series in `PowerSeries (PowerSeries ℤ)`,
zero-padding stabilization and one-variable generating series in `PowerSeries ℤ`, codimension-two
rank counts with sharpness witnesses, and worked examples at `(3, 6)` and `(3, 16, 16)`.

## Main declarations

- `symPowerTuples`, `symPowerRank`, `symPowerTuplesEquivRectPartitions`,
  `symPowerRank_eq_card_rectPartitions`, `symPowerRank_eq_card_partition`,
  `symPowerTuplesEquivSym`, `symPowerRank_eq_card_sym`, `symPowerTuplesComplementEquiv`,
  `symPowerRank_sub`, `symPowerRank_eq_zero_of_gt`, `symPowerRank_zero_right`, `symPowerRank_mul`,
  `symPowerRank_zero_left`, `symPowerRank_zero_mid`, `symPowerRank_one_mid`,
  `symPowerRank_one_left`, `sum_symPowerRank`.
- `bettiSymPowerConfigs`, `bettiSymPowerRank`, `symPowerTuplesEquivBettiConfigs`,
  `bettiSymPowerRank_range_const_one`, `bettiSymPowerRankSeries`, `symPowerRankSeries`,
  `bettiSymPowerRankSeries_mul_prod`, `bettiSymPowerRankSeries_eq_invOfUnit`,
  `symPowerRankSeries_mul_prod`, `symPowerRankSeries_eq_invOfUnit`, `symPowerRank_succ_succ`,
  `symPowerRankRec`, `symPowerRankRec_eq`.
- `symPowerTuplesZeroPadEquiv`, `symPowerRank_succ_of_le`, `symPowerRank_eq_of_le`,
  `stableSymPowerRank`, `symPowerRank_eq_stableSymPowerRank`,
  `stableSymPowerRank_eq_card_restricted`, `stableSymPowerRank_succ`, `stableSymPowerRankSeries`,
  `stableSymPowerRankSeries_zero`, `stableSymPowerRankSeries_mul_prod`,
  `stableSymPowerRankSeries_eq_invOfUnit`, `stableSymPowerRank_zero`, `stableSymPowerRank_one`,
  `stableSymPowerRank_two`, `stableSymPowerRank_three`.
- `symPowerRank_two`, `symPowerRank_codim_two`, `symPowerRank_one_left_sub_two`,
  `symPowerRank_one_mid_sub_two`, `symPowerRank_three_six_list`, `sum_symPowerRank_three_six`,
  `stableSymPowerRank_three_sixteen`, `symPowerRank_three_sixteen_sixteen`,
  `exists_symPowerRank_witness`.
-/

@[expose] public section

open scoped Finset

/-! ### Symmetric-Power Tuples, Ranks, and Canonical Bijections -/

section TuplesAndBijections

/-- Weakly increasing `d`-tuples `j : Fin d → ℕ` bounded by `n` with coordinate sum `i`, indexing
the $\mathfrak{S}_d$-orbits on $\{0, \dots, n\}^d$ of weight `i`. -/
def symPowerTuples (n d i : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic n).filter fun j ↦
    (∀ a b : Fin d, a ≤ b → j a ≤ j b) ∧ ∑ a, j a = i

/-- Definitional unfolding of `symPowerTuples`. -/
theorem symPowerTuples_def (n d i : ℕ) :
    symPowerTuples n d i =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Iic n).filter fun j ↦
        (∀ a b : Fin d, a ≤ b → j a ≤ j b) ∧ ∑ a, j a = i := rfl

/-- Membership characterization for `symPowerTuples`. -/
@[simp, grind =]
theorem mem_symPowerTuples_iff {n d i : ℕ} {j : Fin d → ℕ} :
    j ∈ symPowerTuples n d i ↔ Monotone j ∧ (∀ a, j a ≤ n) ∧ ∑ a, j a = i := by
  simp only [symPowerTuples_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
  exact ⟨fun ⟨hle, hmono, hsum⟩ ↦ ⟨fun _ _ hab ↦ hmono _ _ hab, hle, hsum⟩,
    fun ⟨hmono, hle, hsum⟩ ↦ ⟨hle, fun _ _ hab ↦ hmono hab, hsum⟩⟩

/-- Symmetric-power cohomology / Chow rank `r_{n, d}(i)`: the number of weakly increasing
`d`-tuples in `{0, ..., n}` with coordinate sum `i`. -/
def symPowerRank (n d i : ℕ) : ℕ := #(symPowerTuples n d i)

/-- Definitional unfolding of `symPowerRank`. -/
theorem symPowerRank_def (n d i : ℕ) : symPowerRank n d i = #(symPowerTuples n d i) := rfl

/-- Order-reversal bijection `symPowerTuples n d i ≃ rectPartitions d n i` (`j ↦ j ∘ Fin.rev`). -/
def symPowerTuplesEquivRectPartitions (n d i : ℕ) :
    symPowerTuples n d i ≃ rectPartitions d n i where
  toFun j := ⟨fun a ↦ j.1 (Fin.rev a), by
    have hj := mem_symPowerTuples_iff.mp j.2
    refine mem_rectPartitions_iff.mpr ⟨fun _ _ hab ↦ hj.1 (Fin.rev_le_rev.mpr hab),
      fun a ↦ hj.2.1 (Fin.rev a), ?_⟩
    simpa [hj.2.2] using
      Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ j.1 fun _ ↦ rfl⟩
  invFun lam := ⟨fun a ↦ lam.1 (Fin.rev a), by
    have hlam := mem_rectPartitions_iff.mp lam.2
    refine mem_symPowerTuples_iff.mpr ⟨fun _ _ hab ↦ hlam.1 (Fin.rev_le_rev.mpr hab),
      fun a ↦ hlam.2.1 (Fin.rev a), ?_⟩
    simpa [hlam.2.2] using
      Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ lam.1 fun _ ↦ rfl⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ by simp
  right_inv _ := Subtype.ext <| funext fun _ ↦ by simp

/-- Forward evaluation of `symPowerTuplesEquivRectPartitions`. -/
@[simp]
theorem symPowerTuplesEquivRectPartitions_apply_coe (n d i : ℕ) (j : symPowerTuples n d i)
    (a : Fin d) :
    (symPowerTuplesEquivRectPartitions n d i j : Fin d → ℕ) a = (j : Fin d → ℕ) (Fin.rev a) := rfl

/-- Inverse evaluation of `symPowerTuplesEquivRectPartitions`. -/
@[simp]
theorem symPowerTuplesEquivRectPartitions_symm_apply_coe (n d i : ℕ) (lam : rectPartitions d n i)
    (a : Fin d) :
    ((symPowerTuplesEquivRectPartitions n d i).symm lam : Fin d → ℕ) a =
      (lam : Fin d → ℕ) (Fin.rev a) := rfl

/-- `symPowerRank n d i` equals `#(rectPartitions d n i)`. -/
theorem symPowerRank_eq_card_rectPartitions (n d i : ℕ) :
    symPowerRank n d i = #(rectPartitions d n i) := by
  simpa only [symPowerRank_def, Fintype.card_coe] using
    Fintype.card_congr (symPowerTuplesEquivRectPartitions n d i)

/-- `symPowerRank n d i` counts partitions of `i` with at most `d` parts, each at most `n`. -/
theorem symPowerRank_eq_card_partition (n d i : ℕ) :
    symPowerRank n d i =
      #{μ : Nat.Partition i | μ.parts.card ≤ d ∧ ∀ x ∈ μ.parts, x ≤ n} := by
  rw [symPowerRank_eq_card_rectPartitions, card_rectPartitions_eq_card_partition]

/-- Explicit bijection between `symPowerTuples n d i` and weight-`i` unordered `d`-tuples in
`Sym (Fin (n + 1)) d`, identifying nondecreasing tuples with $\mathfrak{S}_d$-orbits on
$\{0, \dots, n\}^d$. -/
def symPowerTuplesEquivSym (n d i : ℕ) :
    symPowerTuples n d i ≃
      {s : Sym (Fin (n + 1)) d // ((s : Multiset (Fin (n + 1))).map Fin.val).sum = i} where
  toFun j :=
    let hj := mem_symPowerTuples_iff.mp j.2
    let f : Fin d → Fin (n + 1) := fun a ↦ ⟨j.1 a, Nat.lt_succ_of_le (hj.2.1 a)⟩
    ⟨⟨(List.ofFn f : Multiset (Fin (n + 1))), by simp⟩, by
      change ((List.ofFn f : Multiset (Fin (n + 1))).map Fin.val).sum = i
      rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]; exact hj.2.2⟩
  invFun s :=
    let l : List (Fin (n + 1)) := (s.1 : Multiset (Fin (n + 1))).sort (· ≤ ·)
    have hlen : l.length = d := by rw [Multiset.length_sort, Sym.card_coe]
    ⟨fun a : Fin d ↦ (l[a.1]'(hlen.symm ▸ a.2)).val, by
      refine mem_symPowerTuples_iff.mpr
        ⟨?_, fun a ↦ Nat.lt_succ_iff.mp (l[a.1]'(hlen.symm ▸ a.2)).2, ?_⟩
      · intro a b hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ _)
            a.1 b.1 (Nat.lt_of_lt_of_eq a.2 hlen.symm) (Nat.lt_of_lt_of_eq b.2 hlen.symm) hlt
      · have hl_eq : List.ofFn (fun a : Fin d ↦ (l[a.1]'(hlen.symm ▸ a.2)).val) =
            l.map Fin.val := List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
        rw [← List.sum_ofFn, hl_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
        exact s.2⟩
  left_inv j := by
    apply Subtype.ext; funext a; dsimp only
    have hj := mem_symPowerTuples_iff.mp j.2
    let f : Fin d → Fin (n + 1) := fun b ↦ ⟨j.1 b, Nat.lt_succ_of_le (hj.2.1 b)⟩
    have hperm : ((List.ofFn f : Multiset (Fin (n + 1))).sort (· ≤ ·)).Perm (List.ofFn f) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    have hpair : (List.ofFn f).Pairwise (· ≤ ·) :=
      List.pairwise_iff_getElem.mpr fun a b ha hb hab ↦ by
        simp only [List.length_ofFn] at ha hb; simp only [List.getElem_ofFn]
        exact hj.1 (Fin.le_def.mpr (le_of_lt hab))
    have hsort : ((List.ofFn f : Multiset (Fin (n + 1))).sort (· ≤ ·)) = List.ofFn f :=
      hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpair
    change (((List.ofFn f : Multiset (Fin (n + 1))).sort (· ≤ ·))[a.1]'(by simp)).val = j.1 a
    simp [hsort, f]
  right_inv s := by
    apply Subtype.ext; apply Sym.ext; dsimp only
    let l : List (Fin (n + 1)) := (s.1 : Multiset (Fin (n + 1))).sort (· ≤ ·)
    have hlen : l.length = d := by rw [Multiset.length_sort, Sym.card_coe]
    have hl_eq : List.ofFn (fun a : Fin d ↦
        (⟨(l[a.1]'(hlen.symm ▸ a.2)).val, (l[a.1]'(hlen.symm ▸ a.2)).2⟩ : Fin (n + 1))) = l :=
      List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp
    change (List.ofFn (fun a : Fin d ↦
      (⟨(l[a.1]'(hlen.symm ▸ a.2)).val, _⟩ : Fin (n + 1))) : Multiset (Fin (n + 1))) =
      (s.1 : Multiset (Fin (n + 1)))
    rw [hl_eq, Multiset.sort_eq]

/-- Forward evaluation of `symPowerTuplesEquivSym` on the underlying multiset. -/
@[simp]
theorem symPowerTuplesEquivSym_apply_coe (n d i : ℕ) (j : symPowerTuples n d i) :
    ((symPowerTuplesEquivSym n d i j).1 : Multiset (Fin (n + 1))) =
      ↑(List.ofFn fun a : Fin d ↦
        (⟨(j : Fin d → ℕ) a, Nat.lt_succ_of_le ((mem_symPowerTuples_iff.mp j.2).2.1 a)⟩ :
          Fin (n + 1))) := rfl

/-- Inverse evaluation of `symPowerTuplesEquivSym` at coordinate `a : Fin d`. -/
@[simp]
theorem symPowerTuplesEquivSym_symm_apply_coe (n d i : ℕ)
    (s : {s : Sym (Fin (n + 1)) d // ((s : Multiset (Fin (n + 1))).map Fin.val).sum = i})
    (a : Fin d) :
    ((symPowerTuplesEquivSym n d i).symm s : Fin d → ℕ) a =
      (((s.1 : Multiset (Fin (n + 1))).sort (· ≤ ·))[a.1]'(by
        rw [Multiset.length_sort, Sym.card_coe]; exact a.2)).val := rfl

/-- `symPowerRank n d i` counts the weight-`i` elements of `Sym (Fin (n + 1)) d`. -/
theorem symPowerRank_eq_card_sym (n d i : ℕ) :
    symPowerRank n d i =
      #{s : Sym (Fin (n + 1)) d | ((s : Multiset (Fin (n + 1))).map Fin.val).sum = i} := by
  rw [symPowerRank_def, ← Fintype.card_coe, Fintype.card_congr (symPowerTuplesEquivSym n d i),
    Fintype.card_subtype]

/-- Box-complement membership: reversing and subtracting from `n` preserves `symPowerTuples`. -/
theorem mem_symPowerTuples_complement {n d i : ℕ} {j : Fin d → ℕ}
    (hj : j ∈ symPowerTuples n d i) :
    (fun a ↦ n - j (Fin.rev a)) ∈ symPowerTuples n d (n * d - i) := by
  obtain ⟨hmono, hle, hsum⟩ := mem_symPowerTuples_iff.mp hj
  refine mem_symPowerTuples_iff.mpr
    ⟨fun _ _ hab ↦ Nat.sub_le_sub_left (hmono (Fin.rev_le_rev.mpr hab)) n,
     fun _ ↦ Nat.sub_le n _, ?_⟩
  have hrev : ∑ a : Fin d, j (Fin.rev a) = i := by
    simpa [hsum] using Fintype.sum_bijective Fin.rev Fin.rev_involutive.bijective _ j fun _ ↦ rfl
  have hadd : (∑ a : Fin d, (n - j (Fin.rev a))) + ∑ a : Fin d, j (Fin.rev a) = n * d := by
    rw [← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun a _ ↦ Nat.sub_add_cancel (hle (Fin.rev a))]
    simp [Nat.mul_comm]
  omega

/-- Box-complement bijection `symPowerTuples n d i ≃ symPowerTuples n d (n * d - i)` for
`i ≤ n * d`, sending `j a ↦ n - j (Fin.rev a)`. -/
def symPowerTuplesComplementEquiv {n d i : ℕ} (hi : i ≤ n * d) :
    symPowerTuples n d i ≃ symPowerTuples n d (n * d - i) where
  toFun j := ⟨fun a ↦ n - j.1 (Fin.rev a), mem_symPowerTuples_complement j.2⟩
  invFun j := ⟨fun a ↦ n - j.1 (Fin.rev a), by
    simpa [Nat.sub_sub_self hi] using mem_symPowerTuples_complement j.2⟩
  left_inv j := Subtype.ext <| funext fun a ↦ by
    simpa using Nat.sub_sub_self ((mem_symPowerTuples_iff.mp j.2).2.1 a)
  right_inv j := Subtype.ext <| funext fun a ↦ by
    simpa using Nat.sub_sub_self ((mem_symPowerTuples_iff.mp j.2).2.1 a)

/-- Forward evaluation of `symPowerTuplesComplementEquiv`. -/
@[simp]
theorem symPowerTuplesComplementEquiv_apply_coe {n d i : ℕ} (hi : i ≤ n * d)
    (j : symPowerTuples n d i) (a : Fin d) :
    (symPowerTuplesComplementEquiv hi j : Fin d → ℕ) a = n - (j : Fin d → ℕ) (Fin.rev a) := rfl

/-- Inverse evaluation of `symPowerTuplesComplementEquiv`. -/
@[simp]
theorem symPowerTuplesComplementEquiv_symm_apply_coe {n d i : ℕ} (hi : i ≤ n * d)
    (j : symPowerTuples n d (n * d - i)) (a : Fin d) :
    ((symPowerTuplesComplementEquiv hi).symm j : Fin d → ℕ) a =
      n - (j : Fin d → ℕ) (Fin.rev a) := rfl

/-- Complement symmetry: `r_{n, d}(n * d - i) = r_{n, d}(i)` for `i ≤ n * d`. -/
theorem symPowerRank_sub {n d i : ℕ} (hi : i ≤ n * d) :
    symPowerRank n d (n * d - i) = symPowerRank n d i := by
  rw [symPowerRank_def, symPowerRank_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (symPowerTuplesComplementEquiv hi)).symm

/-- If `n * d < i`, then `symPowerTuples n d i` is empty. -/
theorem symPowerTuples_eq_empty_of_gt {n d i : ℕ} (h : n * d < i) : symPowerTuples n d i = ∅ :=
  Finset.eq_empty_of_forall_notMem fun j hj ↦ by
    obtain ⟨_, hle, hsum⟩ := mem_symPowerTuples_iff.mp hj
    have hle' : i ≤ n * d := calc i = ∑ a : Fin d, j a := hsum.symm
      _ ≤ ∑ _ : Fin d, n := Finset.sum_le_sum fun a _ ↦ hle a
      _ = n * d := by simp [Nat.mul_comm]
    omega

/-- Vanishing above the top degree: `symPowerRank n d i = 0` whenever `n * d < i`. -/
theorem symPowerRank_eq_zero_of_gt {n d i : ℕ} (h : n * d < i) : symPowerRank n d i = 0 := by
  rw [symPowerRank_def, symPowerTuples_eq_empty_of_gt h, Finset.card_empty]

/-- The unique zero-weight tuple in `symPowerTuples n d 0` is the constant zero tuple. -/
@[simp]
theorem symPowerTuples_zero_right (n d : ℕ) : symPowerTuples n d 0 = {fun _ ↦ 0} := by
  ext j; simp only [mem_symPowerTuples_iff, Finset.mem_singleton, Finset.sum_eq_zero_iff,
    Finset.mem_univ, true_implies]
  exact ⟨fun hj ↦ funext hj.2.2,
    by rintro rfl; exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ Nat.zero_le n, fun _ ↦ rfl⟩⟩

/-- Boundary value at weight `0`: `symPowerRank n d 0 = 1`. -/
@[simp, grind =]
theorem symPowerRank_zero_right (n d : ℕ) : symPowerRank n d 0 = 1 := by
  rw [symPowerRank_def, symPowerTuples_zero_right, Finset.card_singleton]

/-- Boundary value at top weight `n * d`: `symPowerRank n d (n * d) = 1`. -/
@[simp, grind =]
theorem symPowerRank_mul (n d : ℕ) : symPowerRank n d (n * d) = 1 := by
  simpa using symPowerRank_sub (n := n) (d := d) (i := 0) (Nat.zero_le _)

/-- Boundary value at `n = 0`: `symPowerRank 0 d i = if i = 0 then 1 else 0`. -/
@[simp, grind =]
theorem symPowerRank_zero_left (d i : ℕ) : symPowerRank 0 d i = if i = 0 then 1 else 0 := by
  split_ifs with hi
  · subst hi; exact symPowerRank_zero_right 0 d
  · exact symPowerRank_eq_zero_of_gt (by simp; omega)

/-- Boundary value at `d = 0`: `symPowerRank n 0 i = if i = 0 then 1 else 0`. -/
@[simp, grind =]
theorem symPowerRank_zero_mid (n i : ℕ) : symPowerRank n 0 i = if i = 0 then 1 else 0 := by
  split_ifs with hi
  · subst hi; exact symPowerRank_zero_right n 0
  · exact symPowerRank_eq_zero_of_gt (by simp; omega)

/-- Boundary value at `d = 1`: `symPowerRank n 1 i = if i ≤ n then 1 else 0`. -/
theorem symPowerRank_one_mid (n i : ℕ) : symPowerRank n 1 i = if i ≤ n then 1 else 0 := by
  split_ifs with hi
  · have hsing : symPowerTuples n 1 i = {fun _ ↦ i} := by
      ext j
      simp only [mem_symPowerTuples_iff, Finset.mem_singleton, Fin.sum_univ_one]
      refine ⟨fun hj ↦ funext fun a ↦ by rw [Fin.eq_zero a, hj.2.2], ?_⟩
      rintro rfl; exact ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ hi, rfl⟩
    rw [symPowerRank_def, hsing, Finset.card_singleton]
  · exact symPowerRank_eq_zero_of_gt (by omega)

/-- Boundary value at `n = 1`: `symPowerRank 1 d i = if i ≤ d then 1 else 0`. -/
theorem symPowerRank_one_left (d i : ℕ) : symPowerRank 1 d i = if i ≤ d then 1 else 0 := by
  split_ifs with hi
  · rw [symPowerRank_eq_card_partition]
    let μ₀ : Nat.Partition i :=
      ⟨Multiset.replicate i 1, fun hx ↦ by have h := Multiset.eq_of_mem_replicate hx; omega,
        by simp⟩
    have hsing :
        (Finset.univ.filter fun μ : Nat.Partition i ↦ μ.parts.card ≤ d ∧ ∀ x ∈ μ.parts, x ≤ 1) =
          {μ₀} := by
      ext μ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hle⟩
        apply Nat.Partition.ext
        have h1 : ∀ x ∈ μ.parts, x = 1 := fun x hx ↦ le_antisymm (hle x hx) (μ.parts_pos hx)
        have hsum := μ.parts_sum
        rw [Multiset.eq_replicate_card.mpr h1, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
        exact Multiset.eq_replicate.mpr ⟨hsum, h1⟩
      · rintro rfl
        exact ⟨by simpa [μ₀] using hi, fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]⟩
    rw [hsing, Finset.card_singleton]
  · exact symPowerRank_eq_zero_of_gt (by omega)

/-- Total sum of symmetric-power ranks across `0 ≤ i ≤ n * d` equals `(n + d).choose d`. -/
theorem sum_symPowerRank (n d : ℕ) :
    ∑ i ∈ Finset.range (n * d + 1), symPowerRank n d i = (n + d).choose d := by
  let w : Sym (Fin (n + 1)) d → ℕ := fun s ↦ ((s : Multiset (Fin (n + 1))).map Fin.val).sum
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Sym (Fin (n + 1)) d)),
      w s ∈ Finset.range (n * d + 1) := by
    intro s _
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hle : ∀ x ∈ (s : Multiset (Fin (n + 1))).map Fin.val, x ≤ n := fun x hx ↦ by
      rcases Multiset.mem_map.mp hx with ⟨y, _, rfl⟩; exact Nat.lt_succ_iff.mp y.2
    calc w s ≤ Multiset.card ((s : Multiset (Fin (n + 1))).map Fin.val) • n :=
          Multiset.sum_le_card_nsmul _ n hle
      _ = n * d := by simp [Nat.mul_comm]
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin,
    show n + 1 + d - 1 = n + d by omega] at hfib
  rw [hfib]; exact Finset.sum_congr rfl fun i _ ↦ symPowerRank_eq_card_sym n d i

end TuplesAndBijections

/-! ### Betti-Weighted Configurations and Two-Variable Generating Series -/

section BettiGeneratingSeries

/-- Multiplicity assignments on the Betti basis `Σ j : s, Fin (b j.1)` of degree `d` and weight
`i`. -/
def bettiSymPowerConfigs (s : Finset ℕ) (b : ℕ → ℕ) (d i : ℕ) :
    Finset ((Σ j : s, Fin (b j.1)) → ℕ) :=
  (Fintype.piFinset fun _ : (Σ j : s, Fin (b j.1)) ↦ Finset.Iic d).filter fun f ↦
    (∑ x, f x = d) ∧ ∑ x, x.1.1 * f x = i

/-- Definitional unfolding of `bettiSymPowerConfigs`. -/
theorem bettiSymPowerConfigs_def (s : Finset ℕ) (b : ℕ → ℕ) (d i : ℕ) :
    bettiSymPowerConfigs s b d i =
      (Fintype.piFinset fun _ : (Σ j : s, Fin (b j.1)) ↦ Finset.Iic d).filter fun f ↦
        (∑ x, f x = d) ∧ ∑ x, x.1.1 * f x = i := rfl

/-- Membership characterization for `bettiSymPowerConfigs`. -/
@[simp, grind =]
theorem mem_bettiSymPowerConfigs_iff {s : Finset ℕ} {b : ℕ → ℕ} {d i : ℕ}
    {f : (Σ j : s, Fin (b j.1)) → ℕ} :
    f ∈ bettiSymPowerConfigs s b d i ↔ (∑ x, f x = d) ∧ ∑ x, x.1.1 * f x = i := by
  simp only [bettiSymPowerConfigs_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic]
  refine ⟨And.right, fun ⟨hd, hi⟩ ↦ ⟨fun x ↦ ?_, hd, hi⟩⟩
  rw [← hd]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)

/-- Betti-weighted symmetric-power rank for a finitely supported even Betti profile `(s, b)` at
symmetric degree `d` and cycle dimension `i`. -/
def bettiSymPowerRank (s : Finset ℕ) (b : ℕ → ℕ) (d i : ℕ) : ℕ :=
  #(bettiSymPowerConfigs s b d i)

/-- Definitional unfolding of `bettiSymPowerRank`. -/
theorem bettiSymPowerRank_def (s : Finset ℕ) (b : ℕ → ℕ) (d i : ℕ) :
    bettiSymPowerRank s b d i = #(bettiSymPowerConfigs s b d i) := rfl

private lemma bettiSymPowerRank_eq_of_equiv {s₁ s₂ : Finset ℕ} {b₁ b₂ : ℕ → ℕ}
    (e : (Σ j : s₁, Fin (b₁ j.1)) ≃ (Σ j : s₂, Fin (b₂ j.1)))
    (hw : ∀ x, (e x).1.1 = x.1.1) (d i : ℕ) :
    bettiSymPowerRank s₁ b₁ d i = bettiSymPowerRank s₂ b₂ d i := by
  rw [bettiSymPowerRank_def, bettiSymPowerRank_def]
  refine Finset.card_bij (fun f _ ↦ f ∘ e.symm) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hd, hi⟩ := mem_bettiSymPowerConfigs_iff.mp hf
    refine mem_bettiSymPowerConfigs_iff.mpr
      ⟨(Fintype.sum_equiv e.symm (fun x ↦ f (e.symm x)) f fun _ ↦ rfl).trans hd,
       (Fintype.sum_equiv e.symm (fun x ↦ x.1.1 * f (e.symm x)) (fun y ↦ y.1.1 * f y) fun x ↦ by
         have h := hw (e.symm x); simp only [Equiv.apply_symm_apply] at h; rw [h]).trans hi⟩
  · intro _ _ _ _ hEq; funext x; simpa using congrFun hEq (e x)
  · intro g hg
    obtain ⟨hd, hi⟩ := mem_bettiSymPowerConfigs_iff.mp hg
    refine ⟨g ∘ e, mem_bettiSymPowerConfigs_iff.mpr
      ⟨(Fintype.sum_equiv e (fun x ↦ g (e x)) g fun _ ↦ rfl).trans hd,
       (Fintype.sum_equiv e (fun x ↦ x.1.1 * g (e x)) (fun y ↦ y.1.1 * g y) fun x ↦ by
         rw [hw x]).trans hi⟩, funext fun x ↦ by simp⟩

/-- Congruence of `bettiSymPowerRank`: depends only on the values of `b` on `s`. -/
theorem bettiSymPowerRank_congr {s : Finset ℕ} {b₁ b₂ : ℕ → ℕ} (h : ∀ j ∈ s, b₁ j = b₂ j)
    (d i : ℕ) : bettiSymPowerRank s b₁ d i = bettiSymPowerRank s b₂ d i :=
  bettiSymPowerRank_eq_of_equiv (Equiv.sigmaCongrRight fun j ↦ finCongr (h j.1 j.2))
    (fun _ ↦ rfl) d i

/-- Extending `s ⊆ t` by indices where `b` vanishes does not change `bettiSymPowerRank`. -/
theorem bettiSymPowerRank_subset_of_zero {s t : Finset ℕ} {b : ℕ → ℕ} (hst : s ⊆ t)
    (hzero : ∀ j ∈ t, j ∉ s → b j = 0) (d i : ℕ) :
    bettiSymPowerRank t b d i = bettiSymPowerRank s b d i :=
  (bettiSymPowerRank_eq_of_equiv
    { toFun := fun ⟨⟨j, hj⟩, k⟩ ↦ ⟨⟨j, hst hj⟩, k⟩
      invFun := fun ⟨⟨j, hj⟩, k⟩ ↦
        ⟨⟨j, by by_contra hns; have hk : k.1 < b j := k.2; have hb0 := hzero j hj hns; omega⟩, k⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    (fun ⟨⟨_, _⟩, _⟩ ↦ rfl) d i).symm

/-- Weight sum of a multiset over `Fin (n + 1)` expressed via element multiplicities. -/
theorem multiset_map_val_sum_eq_sum_mul_count {n : ℕ} (m : Multiset (Fin (n + 1))) :
    (m.map Fin.val).sum = ∑ k : Fin (n + 1), k.1 * m.count k := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    have hsplit :
        (∑ k : Fin (n + 1), k.1 * (a ::ₘ m).count k) =
          (∑ k : Fin (n + 1), k.1 * m.count k) + ∑ k : Fin (n + 1), if a = k then k.1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Multiset.count_cons]
      by_cases h : k = a
      · subst h; simp [mul_add]
      · have h' : a ≠ k := Ne.symm h; simp [h, h']
    rw [hsplit, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a), add_comm]

/-- Explicit equivalence between `symPowerTuples n d i` and unit-Betti configurations on
`Finset.range (n + 1)`, mediated by `Sym (Fin (n + 1)) d`. -/
noncomputable def symPowerTuplesEquivBettiConfigs (n d i : ℕ) :
    symPowerTuples n d i ≃ bettiSymPowerConfigs (Finset.range (n + 1)) (fun _ ↦ 1) d i :=
  let eIdx : Fin (n + 1) ≃ (Σ _ : Finset.range (n + 1), Fin 1) :=
    { toFun := fun k ↦ ⟨⟨k.1, Finset.mem_range.mpr k.2⟩, 0⟩
      invFun := fun x ↦ ⟨x.1.1, Finset.mem_range.mp x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, k⟩ ↦ by cases Fin.eq_zero k; rfl }
  let eSym := Sym.equivNatSumOfFintype (Fin (n + 1)) d
  (symPowerTuplesEquivSym n d i).trans
    { toFun := fun s ↦
        ⟨fun x ↦ (eSym s.1).1 (eIdx.symm x), mem_bettiSymPowerConfigs_iff.mpr
          ⟨(Fintype.sum_equiv eIdx.symm _ _ fun _ ↦ rfl).trans (eSym s.1).2,
           (Fintype.sum_equiv eIdx.symm _ _ fun x ↦ by
              simp [eSym, Sym.coe_equivNatSumOfFintype_apply_apply, eIdx]).trans
             ((multiset_map_val_sum_eq_sum_mul_count (s.1 : Multiset (Fin (n + 1)))).symm.trans
               s.2)⟩⟩
      invFun := fun f ↦
        let hf := mem_bettiSymPowerConfigs_iff.mp f.2
        let P : {P : Fin (n + 1) → ℕ // ∑ k, P k = d} :=
          ⟨fun k ↦ f.1 (eIdx k), (Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl).trans hf.1⟩
        ⟨eSym.symm P, by
          rw [multiset_map_val_sum_eq_sum_mul_count]
          refine (Fintype.sum_equiv eIdx _ _ fun k ↦ ?_).trans hf.2
          have hcnt : ((eSym.symm P : Sym (Fin (n + 1)) d) : Multiset (Fin (n + 1))).count k =
              P.1 k := by
            have h := congrArg (fun Q : {P : Fin (n + 1) → ℕ // ∑ k, P k = d} ↦ Q.1 k)
              (eSym.apply_symm_apply P)
            simpa only [eSym, Sym.coe_equivNatSumOfFintype_apply_apply] using h
          rw [hcnt]; rfl⟩
      left_inv := fun s ↦ by
        apply Subtype.ext; dsimp only
        have hP : (⟨fun k ↦ (eSym s.1).1 (eIdx.symm (eIdx k)),
            (Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl).trans
              ((Fintype.sum_equiv eIdx.symm _ _ fun _ ↦ rfl).trans (eSym s.1).2)⟩ :
            {P : Fin (n + 1) → ℕ // ∑ k, P k = d}) = eSym s.1 := by
          apply Subtype.ext; funext k; simp
        rw [hP]; exact eSym.symm_apply_apply s.1
      right_inv := fun f ↦ by
        apply Subtype.ext; funext x; dsimp only; simp only [Equiv.apply_symm_apply] }

/-- Specialization of `bettiSymPowerRank` to `Finset.range (n + 1)` and unit Betti numbers
recovers `symPowerRank n d i`. -/
@[simp]
theorem bettiSymPowerRank_range_const_one (n d i : ℕ) :
    bettiSymPowerRank (Finset.range (n + 1)) (fun _ ↦ 1) d i = symPowerRank n d i := by
  rw [bettiSymPowerRank_def, symPowerRank_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (symPowerTuplesEquivBettiConfigs n d i)).symm

/-- Two-variable generating series $\sum_{d, i \ge 0} r_{s, b}(d, i)\, u^i t^d$ in
`PowerSeries (PowerSeries ℤ)` (outer `t` for degree `d`, inner `u` for weight `i`). -/
noncomputable def bettiSymPowerRankSeries (s : Finset ℕ) (b : ℕ → ℕ) :
    PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun d ↦ PowerSeries.mk fun i ↦ (bettiSymPowerRank s b d i : ℤ)

/-- Definitional unfolding of `bettiSymPowerRankSeries`. -/
theorem bettiSymPowerRankSeries_def (s : Finset ℕ) (b : ℕ → ℕ) :
    bettiSymPowerRankSeries s b =
      PowerSeries.mk fun d ↦ PowerSeries.mk fun i ↦ (bettiSymPowerRank s b d i : ℤ) := rfl

/-- Extracting the coefficient of `t ^ d * u ^ i` in `bettiSymPowerRankSeries s b`. -/
@[simp, grind =]
theorem coeff_coeff_bettiSymPowerRankSeries (s : Finset ℕ) (b : ℕ → ℕ) (d i : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff d (bettiSymPowerRankSeries s b)) =
      (bettiSymPowerRank s b d i : ℤ) := by simp [bettiSymPowerRankSeries_def]

/-- Two-variable generating series $\sum_{d, i \ge 0} r_{n, d}(i)\, u^i t^d$ in
`PowerSeries (PowerSeries ℤ)` for projective space $\mathbb{P}^n$. -/
noncomputable def symPowerRankSeries (n : ℕ) : PowerSeries (PowerSeries ℤ) :=
  PowerSeries.mk fun d ↦ PowerSeries.mk fun i ↦ (symPowerRank n d i : ℤ)

/-- Definitional unfolding of `symPowerRankSeries`. -/
theorem symPowerRankSeries_def (n : ℕ) :
    symPowerRankSeries n =
      PowerSeries.mk fun d ↦ PowerSeries.mk fun i ↦ (symPowerRank n d i : ℤ) := rfl

/-- Extracting the coefficient of `t ^ d * u ^ i` in `symPowerRankSeries n`. -/
@[simp, grind =]
theorem coeff_coeff_symPowerRankSeries (n d i : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff d (symPowerRankSeries n)) = (symPowerRank n d i : ℤ) :=
  by simp [symPowerRankSeries_def]

/-- `bettiSymPowerRankSeries` specializes to `symPowerRankSeries n` on `Finset.range (n + 1)` with
constant unit Betti numbers. -/
@[simp]
theorem bettiSymPowerRankSeries_range_const_one (n : ℕ) :
    bettiSymPowerRankSeries (Finset.range (n + 1)) (fun _ ↦ 1) = symPowerRankSeries n := by
  ext d i; simp

private lemma bettiSymPowerRankSeries_eq_prod_geom (s : Finset ℕ) (b : ℕ → ℕ) :
    bettiSymPowerRankSeries s b =
      ∏ x : (Σ j : s, Fin (b j.1)),
        PowerSeries.mk fun k ↦ ((PowerSeries.X : PowerSeries ℤ) ^ x.1.1) ^ k := by
  ext d i
  rw [coeff_coeff_bettiSymPowerRankSeries, PowerSeries.coeff_prod, map_sum]
  have hterm : ∀ l : (Σ j : s, Fin (b j.1)) →₀ ℕ,
      PowerSeries.coeff i
        (∏ x : (Σ j : s, Fin (b j.1)),
          PowerSeries.coeff (l x)
            (PowerSeries.mk fun k ↦ ((PowerSeries.X : PowerSeries ℤ) ^ x.1.1) ^ k)) =
        if ∑ x : (Σ j : s, Fin (b j.1)), x.1.1 * l x = i then (1 : ℤ) else 0 := fun l ↦ by
    have hprod :
        (∏ x : (Σ j : s, Fin (b j.1)),
          PowerSeries.coeff (l x)
            (PowerSeries.mk fun k ↦ ((PowerSeries.X : PowerSeries ℤ) ^ x.1.1) ^ k)) =
          (PowerSeries.X : PowerSeries ℤ) ^ (∑ x : (Σ j : s, Fin (b j.1)), x.1.1 * l x) := by
      simp_rw [PowerSeries.coeff_mk, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    rw [hprod, PowerSeries.coeff_X_pow]; simp only [eq_comm]
  simp_rw [hterm]; rw [Finset.sum_boole]; congr 1; rw [bettiSymPowerRank_def]
  refine Finset.card_bij (fun f _ ↦ Finsupp.equivFunOnFinite.symm f) ?_
    (fun _ _ _ _ hEq ↦ Finsupp.equivFunOnFinite.symm.injective hEq) ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
    exact mem_bettiSymPowerConfigs_iff.mp hf
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true] at hl
    exact ⟨⇑l, mem_bettiSymPowerConfigs_iff.mpr hl, by ext x; rfl⟩

/-- **General Betti two-variable generating series identity**: in `PowerSeries (PowerSeries ℤ)`,
`bettiSymPowerRankSeries s b` is the reciprocal of
`∏ j ∈ s, (1 - PowerSeries.C (PowerSeries.X ^ j) * PowerSeries.X) ^ b j`. -/
theorem bettiSymPowerRankSeries_mul_prod (s : Finset ℕ) (b : ℕ → ℕ) :
    bettiSymPowerRankSeries s b *
      ∏ j ∈ s, (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ) ^ j) * PowerSeries.X) ^ b j =
      1 := by
  have hprod :
      (∏ j ∈ s,
        (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ) ^ j) * PowerSeries.X) ^ b j) =
        ∏ x : (Σ j : s, Fin (b j.1)),
          (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ) ^ x.1.1) * PowerSeries.X) := by
    rw [Fintype.prod_sigma]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Finset.prod_coe_sort s fun j ↦
      (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ) ^ j) * PowerSeries.X) ^ b j).symm
  rw [bettiSymPowerRankSeries_eq_prod_geom, hprod, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun x _ ↦
    TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one
      ((PowerSeries.X : PowerSeries ℤ) ^ x.1.1)

private lemma isUnit_of_left_mul_eq_one {R : Type*} [CommRing R] {a b : R} (h : a * b = 1) :
    IsUnit b := ⟨⟨b, a, (mul_comm _ _).trans h, h⟩, rfl⟩

/-- The denominator product `∏ j ∈ s, (1 - C (X ^ j) * X) ^ b j` is a unit. -/
theorem isUnit_prod_one_sub_C_X_pow_mul_X_pow (s : Finset ℕ) (b : ℕ → ℕ) :
    IsUnit (∏ j ∈ s,
      (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ) ^ j) * PowerSeries.X) ^ b j) :=
  isUnit_of_left_mul_eq_one (bettiSymPowerRankSeries_mul_prod s b)

private lemma eq_invOfUnit_one_of_mul_eq_one {R : Type*} [CommRing R]
    {F Q : PowerSeries R} (hmul : F * Q = 1) (hQ0 : PowerSeries.constantCoeff Q = (1 : Rˣ)) :
    F = PowerSeries.invOfUnit Q 1 := by
  calc F = F * (Q * PowerSeries.invOfUnit Q 1) := by
          rw [PowerSeries.mul_invOfUnit Q 1 hQ0, mul_one]
    _ = (F * Q) * PowerSeries.invOfUnit Q 1 := by rw [mul_assoc]
    _ = PowerSeries.invOfUnit Q 1 := by rw [hmul, one_mul]

/-- Inverse form of `bettiSymPowerRankSeries_mul_prod` using `PowerSeries.invOfUnit`. -/
theorem bettiSymPowerRankSeries_eq_invOfUnit (s : Finset ℕ) (b : ℕ → ℕ) :
    bettiSymPowerRankSeries s b =
      PowerSeries.invOfUnit (∏ j ∈ s,
        (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ) ^ j) * PowerSeries.X) ^ b j) 1 :=
  eq_invOfUnit_one_of_mul_eq_one (bettiSymPowerRankSeries_mul_prod s b) <| by
    simp only [map_prod, Units.val_one]; exact Finset.prod_eq_one fun _ _ ↦ by simp

/-- **Projective-space two-variable generating series identity**: `symPowerRankSeries n` is the
reciprocal of `∏ j ∈ Finset.range (n + 1), (1 - C (X ^ j) * X)`. -/
theorem symPowerRankSeries_mul_prod (n : ℕ) :
    symPowerRankSeries n *
      ∏ j ∈ Finset.range (n + 1),
        (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ) ^ j) * PowerSeries.X) = 1 := by
  simpa only [bettiSymPowerRankSeries_range_const_one, pow_one] using
    bettiSymPowerRankSeries_mul_prod (Finset.range (n + 1)) (fun _ ↦ 1)

/-- The denominator product `∏ j ∈ Finset.range (n + 1), (1 - C (X ^ j) * X)` is a unit. -/
theorem isUnit_prod_one_sub_C_X_pow_mul_X (n : ℕ) :
    IsUnit (∏ j ∈ Finset.range (n + 1),
      (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ) ^ j) * PowerSeries.X)) :=
  isUnit_of_left_mul_eq_one (symPowerRankSeries_mul_prod n)

/-- Inverse form of `symPowerRankSeries_mul_prod` using `PowerSeries.invOfUnit`. -/
theorem symPowerRankSeries_eq_invOfUnit (n : ℕ) :
    symPowerRankSeries n =
      PowerSeries.invOfUnit (∏ j ∈ Finset.range (n + 1),
        (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ) ^ j) * PowerSeries.X)) 1 := by
  simpa only [bettiSymPowerRankSeries_range_const_one, pow_one] using
    bettiSymPowerRankSeries_eq_invOfUnit (Finset.range (n + 1)) (fun _ ↦ 1)

/-- One-step factor relation: multiplying `symPowerRankSeries (n + 1)` by `1 - C (X ^ (n + 1)) * X`
yields `symPowerRankSeries n`. -/
theorem symPowerRankSeries_succ_mul (n : ℕ) :
    symPowerRankSeries (n + 1) *
      (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1)) * PowerSeries.X) =
      symPowerRankSeries n := by
  set P : PowerSeries (PowerSeries ℤ) :=
    ∏ j ∈ Finset.range (n + 1),
      (1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ) ^ j) * PowerSeries.X)
  set F : PowerSeries (PowerSeries ℤ) :=
    1 - PowerSeries.C ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1)) * PowerSeries.X
  have h1 : symPowerRankSeries (n + 1) * (P * F) = 1 := by
    simpa [P, F, Finset.prod_range_succ] using symPowerRankSeries_mul_prod (n + 1)
  calc symPowerRankSeries (n + 1) * F
      = symPowerRankSeries (n + 1) * F * (P * symPowerRankSeries n) := by
          rw [mul_comm P, symPowerRankSeries_mul_prod n, mul_one]
    _ = (symPowerRankSeries (n + 1) * (P * F)) * symPowerRankSeries n := by ring
    _ = symPowerRankSeries n := by rw [h1, one_mul]

/-- Triangular recurrence:
`r_{n + 1, d + 1}(i) = r_{n, d + 1}(i) + (if n + 1 ≤ i then r_{n + 1, d}(i - (n + 1)) else 0)`. -/
theorem symPowerRank_succ_succ (n d i : ℕ) :
    symPowerRank (n + 1) (d + 1) i =
      symPowerRank n (d + 1) i +
        if n + 1 ≤ i then symPowerRank (n + 1) d (i - (n + 1)) else 0 := by
  have h := congrArg (fun S ↦ PowerSeries.coeff i (PowerSeries.coeff (d + 1) S))
    (symPowerRankSeries_succ_mul n)
  rw [mul_sub, mul_one, ← mul_assoc, map_sub, map_sub, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mul_C, coeff_coeff_symPowerRankSeries, coeff_coeff_symPowerRankSeries,
    mul_comm _ ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1)), PowerSeries.coeff_X_pow_mul'] at h
  simp only [coeff_coeff_symPowerRankSeries] at h
  refine Nat.cast_injective (R := ℤ) ?_
  split_ifs at h ⊢ with hi <;> (push_cast; omega)

/-- Pure-`Nat` recursive evaluator for `symPowerRank n d i` driven by `symPowerRank_succ_succ`. -/
def symPowerRankRec : ℕ → ℕ → ℕ → ℕ
  | 0, _, i => if i = 0 then 1 else 0
  | n + 1, d, i => match d with
      | 0 => if i = 0 then 1 else 0
      | d' + 1 => symPowerRankRec n (d' + 1) i +
          if n + 1 ≤ i then symPowerRankRec (n + 1) d' (i - (n + 1)) else 0
termination_by n d _ => n + d

/-- Unfolding of `symPowerRankRec` at successor indices. -/
theorem symPowerRankRec_def (n d i : ℕ) :
    symPowerRankRec (n + 1) (d + 1) i =
      symPowerRankRec n (d + 1) i +
        if n + 1 ≤ i then symPowerRankRec (n + 1) d (i - (n + 1)) else 0 := by rw [symPowerRankRec]

/-- `symPowerRankRec n d i` equals `symPowerRank n d i` for all `n, d, i : ℕ`. -/
theorem symPowerRankRec_eq (n d i : ℕ) : symPowerRankRec n d i = symPowerRank n d i := by
  induction n generalizing d i with
  | zero => simp [symPowerRankRec]
  | succ n ihn =>
    induction d generalizing i with
    | zero => simp [symPowerRankRec]
    | succ d ihd =>
      rw [symPowerRankRec_def, symPowerRank_succ_succ, ihn (d + 1) i]
      split_ifs <;> simp [ihd]

end BettiGeneratingSeries

/-! ### Stabilization and One-Variable Generating Series -/

section Stabilization

/-- When `i ≤ d`, every tuple in `symPowerTuples n (d + 1) i` has leading entry `0`. -/
theorem symPowerTuples_zero_apply_of_le {n d i : ℕ} (hi : i ≤ d) {j : Fin (d + 1) → ℕ}
    (hj : j ∈ symPowerTuples n (d + 1) i) : j 0 = 0 := by
  obtain ⟨hmono, _, hsum⟩ := mem_symPowerTuples_iff.mp hj
  by_contra h0
  have hge : d + 1 ≤ ∑ a : Fin (d + 1), j a := by
    calc d + 1 = ∑ _ : Fin (d + 1), 1 := by simp
      _ ≤ ∑ a : Fin (d + 1), j a := Finset.sum_le_sum fun a _ ↦
            le_trans (Nat.one_le_iff_ne_zero.mpr h0) (hmono (Fin.zero_le a))
  omega

/-- Explicit zero-padding bijection `symPowerTuples n d i ≃ symPowerTuples n (d + 1) i` for
`i ≤ d`, prepending `0` at index `0` and inversely dropping the forced leading zero. -/
def symPowerTuplesZeroPadEquiv {n d i : ℕ} (hi : i ≤ d) :
    symPowerTuples n d i ≃ symPowerTuples n (d + 1) i where
  toFun j := ⟨Fin.cons 0 j.1, by
    obtain ⟨hmono, hle, hsum⟩ := mem_symPowerTuples_iff.mp j.2
    refine mem_symPowerTuples_iff.mpr ⟨?_, fun a ↦ Fin.cases (Nat.zero_le n) hle a,
      by simp [Fin.sum_univ_succ, hsum]⟩
    intro a b hab
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · exact le_rfl
    · exact Nat.zero_le _
    · exact absurd hab (Fin.succ_pos a').not_ge
    · simpa using hmono (Fin.succ_le_succ_iff.mp hab)⟩
  invFun j := ⟨fun a ↦ j.1 a.succ, by
    obtain ⟨hmono, hle, hsum⟩ := mem_symPowerTuples_iff.mp j.2
    have h0 := symPowerTuples_zero_apply_of_le hi j.2
    refine mem_symPowerTuples_iff.mpr ⟨fun _ _ hab ↦ hmono (Fin.succ_le_succ_iff.mpr hab),
      fun a ↦ hle a.succ, ?_⟩
    rw [Fin.sum_univ_succ, h0, zero_add] at hsum; exact hsum⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ by simp
  right_inv j := Subtype.ext <| funext fun a ↦
    Fin.cases (symPowerTuples_zero_apply_of_le hi j.2).symm (fun _ ↦ rfl) a

/-- Forward evaluation of `symPowerTuplesZeroPadEquiv`. -/
@[simp]
theorem symPowerTuplesZeroPadEquiv_apply_coe {n d i : ℕ} (hi : i ≤ d) (j : symPowerTuples n d i) :
    (symPowerTuplesZeroPadEquiv hi j : Fin (d + 1) → ℕ) = Fin.cons 0 (j : Fin d → ℕ) := rfl

/-- Inverse evaluation of `symPowerTuplesZeroPadEquiv`. -/
@[simp]
theorem symPowerTuplesZeroPadEquiv_symm_apply_coe {n d i : ℕ} (hi : i ≤ d)
    (j : symPowerTuples n (d + 1) i) (a : Fin d) :
    ((symPowerTuplesZeroPadEquiv hi).symm j : Fin d → ℕ) a = (j : Fin (d + 1) → ℕ) a.succ := rfl

/-- One-step stabilization: for `i ≤ d`, `symPowerRank n (d + 1) i = symPowerRank n d i`. -/
theorem symPowerRank_succ_of_le {n d i : ℕ} (hi : i ≤ d) :
    symPowerRank n (d + 1) i = symPowerRank n d i := by
  rw [symPowerRank_def, symPowerRank_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (symPowerTuplesZeroPadEquiv hi)).symm

/-- Range stabilization: for `i ≤ d`, `symPowerRank n d i = symPowerRank n i i`. -/
theorem symPowerRank_eq_of_le {n d i : ℕ} (hi : i ≤ d) :
    symPowerRank n d i = symPowerRank n i i := by
  induction d, hi using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [symPowerRank_succ_of_le hm, ih]

/-- Stable symmetric-power rank `r_n^{st}(q) := r_{n, q}(q)`, counting partitions of `q` into parts
at most `n`. -/
def stableSymPowerRank (n q : ℕ) : ℕ := symPowerRank n q q

/-- Definitional unfolding of `stableSymPowerRank`. -/
theorem stableSymPowerRank_def (n q : ℕ) : stableSymPowerRank n q = symPowerRank n q q := rfl

/-- For `q ≤ d`, `symPowerRank n d q = stableSymPowerRank n q`. -/
theorem symPowerRank_eq_stableSymPowerRank {n d q : ℕ} (hq : q ≤ d) :
    symPowerRank n d q = stableSymPowerRank n q := symPowerRank_eq_of_le hq

/-- `stableSymPowerRank n q` counts integer partitions of `q` with all parts at most `n`. -/
theorem stableSymPowerRank_eq_card_restricted (n q : ℕ) :
    stableSymPowerRank n q = #(Nat.Partition.restricted q (· ≤ n)) := by
  rw [stableSymPowerRank_def, symPowerRank_eq_card_partition, Nat.Partition.restricted]
  congr 1; ext μ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro _
  calc μ.parts.card = μ.parts.card • 1 := by simp
    _ ≤ μ.parts.sum := Multiset.card_nsmul_le_sum fun _ hx ↦ μ.parts_pos hx
    _ = q := μ.parts_sum

/-- One-step recurrence for `stableSymPowerRank`. -/
theorem stableSymPowerRank_succ (n q : ℕ) :
    stableSymPowerRank (n + 1) q =
      stableSymPowerRank n q +
        if n + 1 ≤ q then stableSymPowerRank (n + 1) (q - (n + 1)) else 0 := by
  cases q with
  | zero => simp [stableSymPowerRank_def]
  | succ r =>
    rw [stableSymPowerRank_def, stableSymPowerRank_def, symPowerRank_succ_succ]
    split_ifs with h
    · rw [symPowerRank_eq_stableSymPowerRank (by omega : r + 1 - (n + 1) ≤ r)]
    · rfl

/-- When `q < n + 1`, increasing `n` does not change `stableSymPowerRank`. -/
theorem stableSymPowerRank_succ_of_lt {n q : ℕ} (h : q < n + 1) :
    stableSymPowerRank (n + 1) q = stableSymPowerRank n q := by
  rw [stableSymPowerRank_succ, ite_eq_right (by omega), add_zero]

/-- For `q ≤ n`, `stableSymPowerRank n q = stableSymPowerRank q q`. -/
theorem stableSymPowerRank_eq_of_le {n q : ℕ} (h : q ≤ n) :
    stableSymPowerRank n q = stableSymPowerRank q q := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [stableSymPowerRank_succ_of_lt (by omega), ih]

/-- Closed form at `n = 0`: `stableSymPowerRank 0 q = if q = 0 then 1 else 0`. -/
@[simp, grind =]
theorem stableSymPowerRank_zero (q : ℕ) : stableSymPowerRank 0 q = if q = 0 then 1 else 0 :=
  symPowerRank_zero_left q q

/-- Closed form at `n = 1`: `stableSymPowerRank 1 q = 1`. -/
@[simp, grind =]
theorem stableSymPowerRank_one (q : ℕ) : stableSymPowerRank 1 q = 1 := by
  rw [stableSymPowerRank_def, symPowerRank_one_left, ite_eq_left le_rfl]

/-- Closed form at `n = 2`: `stableSymPowerRank 2 q = q / 2 + 1`. -/
theorem stableSymPowerRank_two (q : ℕ) : stableSymPowerRank 2 q = q / 2 + 1 := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rw [stableSymPowerRank_succ 1 q, stableSymPowerRank_one]
    split_ifs with h
    · rw [ih (q - 2) (by omega)]; omega
    · omega

/-- Closed form at `n = 3`. -/
theorem stableSymPowerRank_three (q : ℕ) :
    stableSymPowerRank 3 q = ∑ c ∈ Finset.range (q / 3 + 1), ((q - 3 * c) / 2 + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rw [stableSymPowerRank_succ 2 q, stableSymPowerRank_two]
    split_ifs with h
    · rw [show q / 3 = (q - 3) / 3 + 1 by omega, Finset.sum_range_succ', mul_zero, Nat.sub_zero,
        ih (q - 3) (by omega), add_comm]
      congr 1; refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 2; omega
    · simp [show q / 3 = 0 by omega]

/-- One-variable generating series $\sum_{q = 0}^{\infty} r_n^{\mathrm{st}}(q) z^q$ in
`PowerSeries ℤ`. -/
noncomputable def stableSymPowerRankSeries (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun q ↦ (stableSymPowerRank n q : ℤ)

/-- Definitional unfolding of `stableSymPowerRankSeries`. -/
theorem stableSymPowerRankSeries_def (n : ℕ) :
    stableSymPowerRankSeries n = PowerSeries.mk fun q ↦ (stableSymPowerRank n q : ℤ) := rfl

/-- The `q`-th coefficient of `stableSymPowerRankSeries n` is `stableSymPowerRank n q`. -/
@[simp, grind =]
theorem coeff_stableSymPowerRankSeries (n q : ℕ) :
    PowerSeries.coeff q (stableSymPowerRankSeries n) = (stableSymPowerRank n q : ℤ) :=
  PowerSeries.coeff_mk q _

/-- At `n = 0`, `stableSymPowerRankSeries 0 = 1`. -/
@[simp]
theorem stableSymPowerRankSeries_zero : stableSymPowerRankSeries 0 = 1 := by
  ext q; simp [PowerSeries.coeff_one]

/-- One-step factor relation for `stableSymPowerRankSeries`. -/
theorem stableSymPowerRankSeries_succ_mul (n : ℕ) :
    stableSymPowerRankSeries (n + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (n + 1)) =
      stableSymPowerRankSeries n := by
  ext q
  rw [mul_sub, mul_one, map_sub, mul_comm _ ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1)),
    PowerSeries.coeff_X_pow_mul', coeff_stableSymPowerRankSeries, coeff_stableSymPowerRankSeries,
    stableSymPowerRank_succ]
  split_ifs <;> simp [coeff_stableSymPowerRankSeries]

/-- **Stable one-variable generating series identity**:
`stableSymPowerRankSeries n * ∏ j ∈ Finset.Icc 1 n, (1 - PowerSeries.X ^ j) = 1`. -/
theorem stableSymPowerRankSeries_mul_prod (n : ℕ) :
    stableSymPowerRankSeries n *
      ∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ j) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp), ← mul_assoc, stableSymPowerRankSeries_succ_mul, ih]

/-- The product `∏ j ∈ Finset.Icc 1 n, (1 - PowerSeries.X ^ j)` is a unit in `PowerSeries ℤ`. -/
theorem isUnit_prod_Icc_one_sub_X_pow (n : ℕ) :
    IsUnit (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ j)) :=
  isUnit_of_left_mul_eq_one (stableSymPowerRankSeries_mul_prod n)

/-- Inverse form of `stableSymPowerRankSeries_mul_prod` using `PowerSeries.invOfUnit`. -/
theorem stableSymPowerRankSeries_eq_invOfUnit (n : ℕ) :
    stableSymPowerRankSeries n =
      PowerSeries.invOfUnit (∏ j ∈ Finset.Icc 1 n, (1 - (PowerSeries.X : PowerSeries ℤ) ^ j)) 1 :=
  eq_invOfUnit_one_of_mul_eq_one (stableSymPowerRankSeries_mul_prod n) <| by
    simp only [map_prod, Units.val_one]
    exact Finset.prod_eq_one fun j hj ↦ by
      have hj0 : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
      simp [hj0]

end Stabilization

/-! ### Codimension-Two Rank, Sharpness, and Worked Examples -/

section CodimTwoAndExamples

/-- For `2 ≤ n` and `2 ≤ d`, `symPowerRank n d 2 = 2`. -/
theorem symPowerRank_two {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) : symPowerRank n d 2 = 2 := by
  rw [symPowerRank_eq_stableSymPowerRank hd, stableSymPowerRank_eq_of_le hn,
    stableSymPowerRank_two]

/-- **Codimension-two rank formula**: for `2 ≤ n` and `2 ≤ d`, `symPowerRank n d (n * d - 2) = 2`,
corresponding to the two codimension-two orbits `(2, 0, ..., 0)` and `(1, 1, 0, ..., 0)`. -/
theorem symPowerRank_codim_two {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    symPowerRank n d (n * d - 2) = 2 := by
  rw [symPowerRank_sub ((by decide : 2 ≤ 2 * 2).trans (Nat.mul_le_mul hn hd)),
    symPowerRank_two hn hd]

/-- Sharpness of `2 ≤ n` in `symPowerRank_codim_two`: for `2 ≤ d` at `n = 1`, rank drops to `1`. -/
theorem symPowerRank_one_left_sub_two {d : ℕ} (hd : 2 ≤ d) : symPowerRank 1 d (1 * d - 2) = 1 := by
  rw [one_mul, symPowerRank_one_left, ite_eq_left (by omega)]

/-- Sharpness of `2 ≤ d` in `symPowerRank_codim_two`: for `2 ≤ n` at `d = 1`, rank drops to `1`. -/
theorem symPowerRank_one_mid_sub_two {n : ℕ} (hn : 2 ≤ n) : symPowerRank n 1 (n * 1 - 2) = 1 := by
  rw [mul_one, symPowerRank_one_mid, ite_eq_left (by omega)]

/-- Concrete sharpness witness for `n = 1`: `symPowerRank 1 6 4 = 1`. -/
theorem symPowerRank_one_six_four : symPowerRank 1 6 4 = 1 :=
  symPowerRank_one_left_sub_two (d := 6) (by decide)

/-- Concrete sharpness witness for `d = 1`: `symPowerRank 3 1 1 = 1`. -/
theorem symPowerRank_three_one_one : symPowerRank 3 1 1 = 1 :=
  symPowerRank_one_mid_sub_two (n := 3) (by decide)

/-- Exact rank vector for `X_{3, 6}` (`n = 3, d = 6`) across `0 ≤ i ≤ 18`. -/
theorem symPowerRank_three_six_list :
    (List.range 19).map (symPowerRank 3 6) =
      [1, 1, 2, 3, 4, 5, 7, 7, 8, 8, 8, 7, 7, 5, 4, 3, 2, 1, 1] := by
  have hfun : symPowerRank 3 6 = symPowerRankRec 3 6 :=
    funext fun i ↦ (symPowerRankRec_eq 3 6 i).symm
  rw [hfun]
  have hrec := symPowerRankRec_def
  simp only [List.range_succ_eq_map, List.range_zero, List.map_cons, List.map_nil, hrec,
    symPowerRankRec]
  decide

/-- Total rank sum for `X_{3, 6}`: `∑_{i=0}^{18} r_{3, 6}(i) = 84 = Nat.choose 9 6`. -/
theorem sum_symPowerRank_three_six :
    ∑ i ∈ Finset.range 19, symPowerRank 3 6 i = 84 ∧ Nat.choose 9 6 = 84 :=
  ⟨by simpa using (sum_symPowerRank 3 6).trans (by decide : Nat.choose (3 + 6) 6 = 84), by decide⟩

/-- Stable rank at `(n, q) = (3, 16)`: equals `30` via the `n = 3` closed sum. -/
theorem stableSymPowerRank_three_sixteen :
    stableSymPowerRank 3 16 = 30 ∧ ∑ c ∈ Finset.range 6, ((16 - 3 * c) / 2 + 1) = 30 := by
  have hsum : ∑ c ∈ Finset.range 6, ((16 - 3 * c) / 2 + 1) = 30 := by decide
  exact ⟨by simpa [show 16 / 3 + 1 = 6 by decide] using (stableSymPowerRank_three 16).trans hsum,
    hsum⟩

/-- Exact rank at `(n, d, q) = (3, 16, 16)`: `symPowerRank 3 16 16 = 30`. -/
theorem symPowerRank_three_sixteen_sixteen : symPowerRank 3 16 16 = 30 :=
  stableSymPowerRank_three_sixteen.1

/-- Non-vacuity, separation, codimension-two, and sharpness witnesses on `Fin 2 → ℕ`. -/
theorem exists_symPowerRank_witness :
    Nontrivial (Fin 2) ∧ (![0, 2] : Fin 2 → ℕ) ∈ symPowerTuples 2 2 2 ∧
      (![1, 1] : Fin 2 → ℕ) ∈ symPowerTuples 2 2 2 ∧ (![0, 2] : Fin 2 → ℕ) ≠ ![1, 1] ∧
      (![2, 0] : Fin 2 → ℕ) ∉ symPowerTuples 2 2 2 ∧ symPowerRank 3 6 16 = 2 ∧
      symPowerRank 1 6 4 = 1 ∧ symPowerRank 3 1 1 = 1 := by
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, symPowerRank_codim_two (by decide) (by decide),
    symPowerRank_one_six_four, symPowerRank_three_one_one⟩ <;> decide
end CodimTwoAndExamples
