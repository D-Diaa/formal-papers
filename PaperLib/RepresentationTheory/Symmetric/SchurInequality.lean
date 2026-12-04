module

public import PaperLib.AlgebraicTopology.CharacteristicClass.ChernPolynomial
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi

import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Bounded Weight Partitions, Jacobi–Trudi Schur Determinants, and Two-Row Schur Inequalities

This module develops bounded weight-$i$ partitions $\Gamma(i, r)$, Jacobi–Trudi Schur
determinants $S_\lambda(c_1, \dots, c_r)$ over any commutative ring, their bridge to
`TauCeti.schurPoly`, and the abstract multiplicative-cone and ordered-ring two-row Schur
inequality engine bounding every Chern monomial $c_\lambda$ between $c_i$ and $c_1^i$.

## Main declarations

- `IsBoundedWeightPartition`, `boundedWeightPartitions`, `twoRowPartition`: bounded weight-$i$
  partitions $\Gamma(i, r)$ with parts at most $r$, finite enumeration, and two-row partitions.
- `IsBoundedWeightPartition.toPartition`, `IsBoundedWeightPartition.conjugatePartition`,
  `colLen_ofPartition_conjugatePartition`, `rowLen_zero_ofPartition_conjugatePartition_le`,
  `colLen_zero_ofPartition_conjugatePartition_le`: bridge from $\Gamma(i, r)$ to `Nat.Partition i`
  and transposed Young diagrams.
- `chernLookup`, `jacobiTrudiMatrix`, `jacobiTrudiSchur`, `map_jacobiTrudiSchur`:
  integer-indexed Chern lookup and Jacobi–Trudi Schur determinants over any commutative ring.
- `jacobiTrudiSchur_topChernPartition`, `jacobiTrudiSchur_twoRowPartition_eq_chernLookup`,
  `jacobiTrudiSchur_twoRowPartition`, `jacobiTrudiSchur_unitChernPartition_recurrence`,
  `jacobiTrudiSchur_esymm_eq_schurPoly`: exact evaluations for top, two-row, and unit partitions
  (dual Segre recurrence) and identification with `TauCeti.schurPoly`.
- `chern_step_sub_mem`, `chern_split_sub_mem`, `chernMonomial_sub_top_mem`,
  `chern_pow_one_sub_mem_of_first_row`, `pow_one_sub_chernMonomial_mem_of_first_row`,
  `chern_pow_one_sub_mem`, `pow_one_sub_chernMonomial_mem`: subsemiring-cone two-row Schur
  inequality engine and first-row-only upper bound.
- `chern_le_chernMonomial`, `chernMonomial_le_pow_one_of_first_row`, `chernMonomial_le_pow_one`,
  `chernMonomial_bounds`, `chernMonomial_eq_zero_of_first_pow_eq_zero`,
  `chernMonomial_pos_of_top_pos`, `dualChernSeq_inequalities`: ordered-ring Chern monomial
  bounds, vanishing and positivity propagation, and dual signed Chern inequalities.
- `firstRowSharpnessSeq`, `exists_first_row_sub_nonneg_and_chernMonomial_lt_top`,
  `binomialChernSeq`, `exists_two_row_schur_nonneg_witness`,
  `exists_isBoundedWeightPartition`, `exists_not_isBoundedWeightPartition`: sharpness
  counterexample for the first-row condition and `[Nontrivial]` non-vacuity witnesses.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Bounded weight-$i$ partitions $\Gamma(i, r)$ -/

section BoundedWeightPartitions

/-- A weight-$i$ partition bounded by rank $r$: a nonincreasing tuple
$\lambda : \mathrm{Fin}\,i \to \mathbb{N}$ with $\lambda_a \le r$ and $\sum_a \lambda_a = i$. -/
def IsBoundedWeightPartition (i r : ℕ) (lam : Fin i → ℕ) : Prop :=
  (∀ a b : Fin i, a ≤ b → lam b ≤ lam a) ∧ (∀ a : Fin i, lam a ≤ r) ∧ (∑ a : Fin i, lam a = i)

/-- Definitional expansion of `IsBoundedWeightPartition`. -/
lemma isBoundedWeightPartition_def (i r : ℕ) (lam : Fin i → ℕ) :
    IsBoundedWeightPartition i r lam ↔
      (∀ a b : Fin i, a ≤ b → lam b ≤ lam a) ∧
        (∀ a : Fin i, lam a ≤ r) ∧ (∑ a : Fin i, lam a = i) := Iff.rfl

/-- Characterization of `IsBoundedWeightPartition` via `Antitone`, rank bound, and weight sum. -/
@[simp, grind =] lemma isBoundedWeightPartition_iff (i r : ℕ) (lam : Fin i → ℕ) :
    IsBoundedWeightPartition i r lam ↔
      Antitone lam ∧ (∀ a : Fin i, lam a ≤ r) ∧ (∑ a : Fin i, lam a = i) := Iff.rfl

/-- Decidability of `IsBoundedWeightPartition i r lam`. -/
instance instDecidableIsBoundedWeightPartition (i r : ℕ) (lam : Fin i → ℕ) :
    Decidable (IsBoundedWeightPartition i r lam) :=
  inferInstanceAs (Decidable ((∀ a b : Fin i, a ≤ b → lam b ≤ lam a) ∧
    (∀ a : Fin i, lam a ≤ r) ∧ (∑ a : Fin i, lam a = i)))

/-- A bounded weight-$i$ partition is antitone. -/
theorem IsBoundedWeightPartition.antitone {i r : ℕ} {lam : Fin i → ℕ}
    (h : IsBoundedWeightPartition i r lam) : Antitone lam := fun _ _ hab ↦ h.1 _ _ hab

/-- Every entry of a bounded weight-$i$ partition is bounded by $r$. -/
theorem IsBoundedWeightPartition.le_rank {i r : ℕ} {lam : Fin i → ℕ}
    (h : IsBoundedWeightPartition i r lam) (a : Fin i) : lam a ≤ r := h.2.1 a

/-- The entries of a bounded weight-$i$ partition sum to $i$. -/
theorem IsBoundedWeightPartition.sum_eq {i r : ℕ} {lam : Fin i → ℕ}
    (h : IsBoundedWeightPartition i r lam) : ∑ a : Fin i, lam a = i := h.2.2

/-- Monotonicity inequality $\lambda_b \le \lambda_a$ for $a \le b$ in a bounded weight
partition. -/
theorem IsBoundedWeightPartition.le_of_le {i r : ℕ} {lam : Fin i → ℕ}
    (h : IsBoundedWeightPartition i r lam) {a b : Fin i} (hab : a ≤ b) : lam b ≤ lam a :=
  h.1 a b hab

/-- The leading entry of a bounded weight-$i$ partition ($i > 0$) is at most $r$. -/
theorem IsBoundedWeightPartition.head_le {i r : ℕ} {lam : Fin i → ℕ}
    (h : IsBoundedWeightPartition i r lam) (hi : 0 < i) : lam ⟨0, hi⟩ ≤ r := h.2.1 ⟨0, hi⟩

/-- Every entry of a bounded weight-$i$ partition is at most $i$. -/
theorem IsBoundedWeightPartition.le_weight {i r : ℕ} {lam : Fin i → ℕ}
    (h : IsBoundedWeightPartition i r lam) (a : Fin i) : lam a ≤ i := by
  calc lam a ≤ ∑ b : Fin i, lam b :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    _ = i := h.sum_eq

/-- Rank monotonicity: $\Gamma(i, r) \subseteq \Gamma(i, r')$ whenever $r \le r'$. -/
theorem IsBoundedWeightPartition.mono_rank {i r r' : ℕ} {lam : Fin i → ℕ}
    (h : IsBoundedWeightPartition i r lam) (hr : r ≤ r') : IsBoundedWeightPartition i r' lam :=
  ⟨h.1, fun a ↦ (h.le_rank a).trans hr, h.sum_eq⟩

/-- The finite set $\Gamma(i, r)$ of all bounded weight-$i$ partitions with parts at most $r$. -/
def boundedWeightPartitions (i r : ℕ) : Finset (Fin i → ℕ) :=
  (Fintype.piFinset fun _ : Fin i ↦ Finset.range (r + 1)).filter (IsBoundedWeightPartition i r)

/-- Definitional expansion of `boundedWeightPartitions`. -/
lemma boundedWeightPartitions_def (i r : ℕ) :
    boundedWeightPartitions i r =
      (Fintype.piFinset fun _ : Fin i ↦ Finset.range (r + 1)).filter
        (IsBoundedWeightPartition i r) := rfl

/-- Membership characterization for `boundedWeightPartitions i r`. -/
@[simp, grind =] theorem mem_boundedWeightPartitions_iff {i r : ℕ} {lam : Fin i → ℕ} :
    lam ∈ boundedWeightPartitions i r ↔ IsBoundedWeightPartition i r lam := by
  rw [boundedWeightPartitions_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨And.right, fun h ↦ ⟨fun a ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (h.le_rank a)), h⟩⟩

/-- The top Chern partition $(i, 0, \dots, 0)$ lies in $\Gamma(i, r)$ whenever $i \le r$. -/
theorem isBoundedWeightPartition_topChernPartition {i r : ℕ} (hir : i ≤ r) :
    IsBoundedWeightPartition i r (topChernPartition i) := by
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_, sum_topChernPartition i⟩
  · simp only [topChernPartition_apply]
    split_ifs with hb ha ha
    · exact le_rfl
    · exact absurd (Nat.le_zero.mp (hb ▸ hab)) ha
    · exact Nat.zero_le _
    · exact le_rfl
  · simp only [topChernPartition_apply]; split_ifs
    · exact hir
    · exact Nat.zero_le _

/-- The unit Chern partition $(1, \dots, 1)$ lies in $\Gamma(i, r)$ when $i = 0$ or $1 \le r$. -/
theorem isBoundedWeightPartition_unitChernPartition {i r : ℕ} (hr : i = 0 ∨ 1 ≤ r) :
    IsBoundedWeightPartition i r (unitChernPartition i) := by
  refine ⟨fun _ _ _ ↦ le_rfl, fun a ↦ ?_, sum_unitChernPartition i⟩
  rcases hr with rfl | h1
  · exact a.elim0
  · exact h1

/-- Two-row partition $(i - k, k, 0, \dots, 0) : \mathrm{Fin}\,i \to \mathbb{N}$. -/
def twoRowPartition (i k : ℕ) : Fin i → ℕ :=
  fun a ↦ if a.val = 0 then i - k else if a.val = 1 then k else 0

/-- Definitional expansion of `twoRowPartition`. -/
lemma twoRowPartition_def (i k : ℕ) :
    twoRowPartition i k =
      fun a : Fin i ↦ if a.val = 0 then i - k else if a.val = 1 then k else 0 := rfl

/-- Evaluation of `twoRowPartition i k` at coordinate $a \in \mathrm{Fin}\,i$. -/
@[simp, grind =] lemma twoRowPartition_apply (i k : ℕ) (a : Fin i) :
    twoRowPartition i k a = if a.val = 0 then i - k else if a.val = 1 then k else 0 := rfl

/-- Total weight of `twoRowPartition i k` equals $i$ when $2 \le i$ and $k \le i$. -/
theorem sum_twoRowPartition {i k : ℕ} (hi : 2 ≤ i) (hk : k ≤ i) :
    ∑ a : Fin i, twoRowPartition i k a = i := by
  let a0 : Fin i := ⟨0, by omega⟩
  let a1 : Fin i := ⟨1, by omega⟩
  have hne : a0 ≠ a1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  have hsub : ∑ a : Fin i, twoRowPartition i k a =
      ∑ a ∈ ({a0, a1} : Finset (Fin i)), twoRowPartition i k a := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    have h0 : a.val ≠ 0 := fun h ↦ ha.1 (Fin.ext h)
    have h1 : a.val ≠ 1 := fun h ↦ ha.2 (Fin.ext h)
    simp [twoRowPartition_apply, h0, h1]
  rw [hsub, Finset.sum_pair hne]
  simp only [twoRowPartition_apply, a0, a1, ↓reduceIte, one_ne_zero]; omega

/-- For $2 \le i$, $k \le i - k$, and $i - k \le r$, `twoRowPartition i k` lies in
$\Gamma(i, r)$. -/
theorem isBoundedWeightPartition_twoRowPartition {i r k : ℕ} (hi : 2 ≤ i) (hk : k ≤ i - k)
    (hkr : i - k ≤ r) : IsBoundedWeightPartition i r (twoRowPartition i k) := by
  refine ⟨fun a b hab ↦ ?_, fun a ↦ ?_, sum_twoRowPartition hi (by omega)⟩
  · simp only [twoRowPartition_apply]; split_ifs <;> omega
  · simp only [twoRowPartition_apply]; split_ifs <;> omega

/-- Evaluating `chernMonomial` at `twoRowPartition i k` yields $c_{i-k} c_k$ whenever $2 \le i$
and $c_0 = 1$. -/
@[simp, grind =] theorem chernMonomial_twoRowPartition {R : Type*} [CommRing R] {c : ℕ → R}
    (hc0 : c 0 = 1) {i k : ℕ} (hi : 2 ≤ i) :
    chernMonomial c (twoRowPartition i k) = c (i - k) * c k := by
  let a0 : Fin i := ⟨0, by omega⟩
  let a1 : Fin i := ⟨1, by omega⟩
  have hne : a0 ≠ a1 := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  rw [chernMonomial_def]
  have hsub : ∏ a : Fin i, c (twoRowPartition i k a) =
      ∏ a ∈ ({a0, a1} : Finset (Fin i)), c (twoRowPartition i k a) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun a _ ha ↦ ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    have h0 : a.val ≠ 0 := fun h ↦ ha.1 (Fin.ext h)
    have h1 : a.val ≠ 1 := fun h ↦ ha.2 (Fin.ext h)
    simp [twoRowPartition_apply, h0, h1, hc0]
  rw [hsub, Finset.prod_pair hne]
  simp [twoRowPartition_apply, a0, a1]

/-! #### Bridge to `Nat.Partition` and `YoungDiagram` -/

private lemma pairwise_ge_ofFn_of_antitone {i : ℕ} {lam : Fin i → ℕ} (hanti : Antitone lam) :
    (List.ofFn lam).Pairwise (· ≥ ·) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.length_ofFn] at ha hb
  simp only [List.getElem_ofFn]
  exact hanti (Fin.mk_le_mk.mpr (Nat.le_of_lt hab))

private lemma filter_pos_eq_takeWhile_of_pairwise_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l.filter fun m ↦ decide (0 < m)) = (l.takeWhile fun m ↦ decide (0 < m)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    by_cases ha : 0 < a
    · simp [ha, ih hl.2]
    · have ht : ∀ x ∈ t, ¬(0 < x) := fun x hx ↦ by have := hl.1 x hx; omega
      have hfilt : (t.filter fun m ↦ decide (0 < m)) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx ↦ by simp [ht x hx]
      simp [ha, hfilt]

private lemma eq_zero_of_mem_dropWhile_pos {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) {x : ℕ}
    (hx : x ∈ l.dropWhile fun m ↦ decide (0 < m)) : x = 0 := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    by_cases ha : 0 < a
    · rw [List.dropWhile_cons_of_pos (by simpa using ha)] at hx; exact ih hl.2 hx
    · rw [List.dropWhile_cons_of_neg (by simpa using ha), List.mem_cons] at hx
      rcases hx with rfl | ht
      · omega
      · have := hl.1 x ht; omega

private lemma getD_takeWhile_pos_of_pairwise_ge {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) (k : ℕ) :
    (l.takeWhile fun m ↦ decide (0 < m)).getD k 0 = l.getD k 0 := by
  set p := l.takeWhile fun m ↦ decide (0 < m)
  set q := l.dropWhile fun m ↦ decide (0 < m)
  have hcat : p ++ q = l := List.takeWhile_append_dropWhile
  rw [← hcat]
  by_cases hk : k < p.length
  · rw [List.getD_eq_getElem _ _ hk,
      List.getD_eq_getElem _ _ (by simp [List.length_append]; omega), List.getElem_append_left hk]
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
    by_cases hkl : k < (p ++ q).length
    · rw [List.getD_eq_getElem _ _ hkl, List.getElem_append_right (Nat.le_of_not_lt hk)]
      exact (eq_zero_of_mem_dropWhile_pos hl (List.getElem_mem _)).symm
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hkl)]

/-- Convert a bounded weight-$i$ partition $\lambda \in \Gamma(i, r)$ to a `Nat.Partition i`
whose parts are the positive entries of $\lambda$. -/
def IsBoundedWeightPartition.toPartition {i r : ℕ} {lam : Fin i → ℕ}
    (hlam : IsBoundedWeightPartition i r lam) : i.Partition where
  parts := ((List.ofFn lam).filter fun m ↦ decide (0 < m) : List ℕ)
  parts_pos := fun hx ↦ decide_eq_true_eq.mp (List.mem_filter.mp (Multiset.mem_coe.mp hx)).2
  parts_sum := by
    have hsum : ∀ l : List ℕ, (l.filter fun m ↦ decide (0 < m)).sum = l.sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        by_cases ha : 0 < a
        · simp [ha, ih]
        · have ha0 : a = 0 := by omega
          simp [ha0, ih]
    rw [Multiset.sum_coe, hsum, List.sum_ofFn, hlam.sum_eq]

/-- Definitional expansion of the parts of `IsBoundedWeightPartition.toPartition`. -/
lemma IsBoundedWeightPartition.toPartition_parts {i r : ℕ} {lam : Fin i → ℕ}
    (hlam : IsBoundedWeightPartition i r lam) :
    hlam.toPartition.parts = ((List.ofFn lam).filter fun m ↦ decide (0 < m) : List ℕ) := rfl

/-- The conjugate `Nat.Partition i` associated with $\lambda \in \Gamma(i, r)$, obtained by
transposing the Young diagram of `hlam.toPartition`. -/
def IsBoundedWeightPartition.conjugatePartition {i r : ℕ} {lam : Fin i → ℕ}
    (hlam : IsBoundedWeightPartition i r lam) : i.Partition :=
  hlam.toPartition.conjugate

/-- Definitional expansion of `IsBoundedWeightPartition.conjugatePartition`. -/
lemma IsBoundedWeightPartition.conjugatePartition_def {i r : ℕ} {lam : Fin i → ℕ}
    (hlam : IsBoundedWeightPartition i r lam) :
    hlam.conjugatePartition = hlam.toPartition.conjugate := rfl

/-- Row lengths of `YoungDiagram.ofPartition hlam.toPartition` agree with `lam` on `Fin i`. -/
theorem rowLen_ofPartition_toPartition {i r : ℕ} {lam : Fin i → ℕ}
    (hlam : IsBoundedWeightPartition i r lam) (a : Fin i) :
    (YoungDiagram.ofPartition hlam.toPartition).rowLen a = lam a := by
  have hpair := pairwise_ge_ofFn_of_antitone hlam.antitone
  rw [YoungDiagram.rowLen_ofPartition, IsBoundedWeightPartition.toPartition_parts,
    Multiset.coe_sort, List.mergeSort_eq_self _ (hpair.filter _),
    filter_pos_eq_takeWhile_of_pairwise_ge hpair,
    getD_takeWhile_pos_of_pairwise_ge hpair, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- Column lengths of `YoungDiagram.ofPartition hlam.conjugatePartition` agree with `lam` on
`Fin i`. -/
theorem colLen_ofPartition_conjugatePartition {i r : ℕ} {lam : Fin i → ℕ}
    (hlam : IsBoundedWeightPartition i r lam) (a : Fin i) :
    (YoungDiagram.ofPartition hlam.conjugatePartition).colLen a = lam a := by
  rw [IsBoundedWeightPartition.conjugatePartition_def, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.colLen_transpose, rowLen_ofPartition_toPartition hlam a]

/-- The first row of `YoungDiagram.ofPartition hlam.conjugatePartition` has length at most $i$. -/
theorem rowLen_zero_ofPartition_conjugatePartition_le {i r : ℕ} {lam : Fin i → ℕ}
    (hlam : IsBoundedWeightPartition i r lam) :
    (YoungDiagram.ofPartition hlam.conjugatePartition).rowLen 0 ≤ i := by
  rw [IsBoundedWeightPartition.conjugatePartition_def, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.rowLen_transpose, YoungDiagram.colLen_zero_ofPartition,
    IsBoundedWeightPartition.toPartition_parts, Multiset.coe_card]
  exact (List.length_filter_le _ _).trans (by rw [List.length_ofFn])

/-- The first column of `YoungDiagram.ofPartition hlam.conjugatePartition` has length at most
$r$. -/
theorem colLen_zero_ofPartition_conjugatePartition_le {i r : ℕ} {lam : Fin i → ℕ}
    (hlam : IsBoundedWeightPartition i r lam) :
    (YoungDiagram.ofPartition hlam.conjugatePartition).colLen 0 ≤ r := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [IsBoundedWeightPartition.conjugatePartition_def, YoungDiagram.ofPartition_conjugate,
      YoungDiagram.colLen_transpose, YoungDiagram.rowLen_ofPartition,
      IsBoundedWeightPartition.toPartition_parts]
    simp
  · simpa using (colLen_ofPartition_conjugatePartition hlam ⟨0, hi⟩).le.trans (hlam.head_le hi)

end BoundedWeightPartitions

/-! ### Integer-indexed Chern lookup and Jacobi–Trudi Schur determinants -/

section ChernLookup

variable {R S : Type*}

/-- Integer-indexed Chern lookup truncated at rank $r$: $1$ at $k = 0$, $c_k$ for $1 \le k \le r$,
and $0$ otherwise. -/
def chernLookup [Zero R] [One R] (r : ℕ) (c : ℕ → R) (k : ℤ) : R :=
  if k = 0 then 1 else if 1 ≤ k ∧ k ≤ r then c k.toNat else 0

/-- Definitional expansion of `chernLookup`. -/
lemma chernLookup_def [Zero R] [One R] (r : ℕ) (c : ℕ → R) (k : ℤ) :
    chernLookup r c k = if k = 0 then 1 else if 1 ≤ k ∧ k ≤ r then c k.toNat else 0 := rfl

/-- Degree-$0$ normalization of `chernLookup`: $c_0 = 1$. -/
@[simp, grind =] theorem chernLookup_zero [Zero R] [One R] (r : ℕ) (c : ℕ → R) :
    chernLookup r c 0 = 1 := by simp [chernLookup_def]

/-- Negative-degree vanishing of `chernLookup`. -/
theorem chernLookup_neg [Zero R] [One R] (r : ℕ) (c : ℕ → R) {k : ℤ} (hk : k < 0) :
    chernLookup r c k = 0 := by
  rw [chernLookup_def]; split_ifs <;> first | rfl | omega

/-- Above-rank vanishing of `chernLookup`. -/
theorem chernLookup_gt [Zero R] [One R] (r : ℕ) (c : ℕ → R) {k : ℤ} (hk : (r : ℤ) < k) :
    chernLookup r c k = 0 := by
  rw [chernLookup_def]; split_ifs <;> first | rfl | omega

/-- Evaluation of `chernLookup` in the active range $1 \le k \le r$. -/
theorem chernLookup_of_pos_le [Zero R] [One R] (r : ℕ) (c : ℕ → R) {k : ℤ} (hk1 : 1 ≤ k)
    (hkr : k ≤ r) : chernLookup r c k = c k.toNat := by
  rw [chernLookup_def]; split_ifs <;> first | rfl | omega

/-- Evaluation of `chernLookup` at a natural number $m \le r$ when $c_0 = 1$. -/
theorem chernLookup_natCast_of_le [Zero R] [One R] {r : ℕ} {c : ℕ → R} (hc0 : c 0 = 1)
    {m : ℕ} (hm : m ≤ r) : chernLookup r c (m : ℤ) = c m := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp [hc0]
  · rw [chernLookup_of_pos_le r c (by omega) (by exact_mod_cast hm), Int.toNat_natCast]

/-- Evaluation of `chernLookup` at any natural number $m$ when $c_0 = 1$ and $c_k = 0$ for
$k > r$. -/
theorem chernLookup_natCast [Zero R] [One R] {r : ℕ} {c : ℕ → R} (hc0 : c 0 = 1)
    (hcr : ∀ k > r, c k = 0) (m : ℕ) : chernLookup r c (m : ℤ) = c m := by
  by_cases hm : m ≤ r
  · exact chernLookup_natCast_of_le hc0 hm
  · rw [chernLookup_gt r c (by omega), hcr m (by omega)]

/-- Ring-homomorphism functoriality of `chernLookup`. -/
theorem map_chernLookup [Semiring R] [Semiring S] (f : R →+* S) (r : ℕ) (c : ℕ → R) (k : ℤ) :
    f (chernLookup r c k) = chernLookup r (f ∘ c) k := by
  rw [chernLookup_def, chernLookup_def]; split_ifs <;> simp

/-- On elementary symmetric polynomials in $r$ variables, `chernLookup` agrees pointwise with
`TauCeti.esymmInt`. -/
theorem chernLookup_esymm_eq_esymmInt (r : ℕ) (R : Type*) [CommSemiring R] (k : ℤ) :
    chernLookup r (fun m ↦ MvPolynomial.esymm (Fin r) R m) k =
      TauCeti.esymmInt (Fin r) R k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hneg : k < 0
    · rw [chernLookup_neg r _ hneg, TauCeti.esymmInt_of_neg hneg]
    · by_cases hle : k ≤ r
      · rw [chernLookup_of_pos_le r _ (by omega) hle, TauCeti.esymmInt_of_nonneg (by omega)]
      · rw [chernLookup_gt r _ (by omega), TauCeti.esymmInt_of_nonneg (by omega),
          ← chernClass_X_eq_esymm]
        exact (chernClass_eq_zero_of_card_lt _ (by simp; omega)).symm

end ChernLookup

section JacobiTrudi

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The $i \times i$ Jacobi–Trudi matrix $(c_{\lambda_a - a + b})_{a, b \in \mathrm{Fin}\,i}$
with entries given by `chernLookup r c`. -/
def jacobiTrudiMatrix (r : ℕ) (c : ℕ → R) {i : ℕ} (lam : Fin i → ℕ) : Matrix (Fin i) (Fin i) R :=
  Matrix.of fun a b : Fin i ↦ chernLookup r c ((lam a : ℤ) - (a : ℕ) + (b : ℕ))

/-- Definitional expansion of `jacobiTrudiMatrix`. -/
lemma jacobiTrudiMatrix_def (r : ℕ) (c : ℕ → R) {i : ℕ} (lam : Fin i → ℕ) :
    jacobiTrudiMatrix r c lam =
      Matrix.of fun a b : Fin i ↦ chernLookup r c ((lam a : ℤ) - (a : ℕ) + (b : ℕ)) := rfl

/-- Entry evaluation of `jacobiTrudiMatrix`. -/
@[simp, grind =] lemma jacobiTrudiMatrix_apply (r : ℕ) (c : ℕ → R) {i : ℕ} (lam : Fin i → ℕ)
    (a b : Fin i) :
    jacobiTrudiMatrix r c lam a b = chernLookup r c ((lam a : ℤ) - (a : ℕ) + (b : ℕ)) := rfl

/-- The Jacobi–Trudi Schur polynomial $S_\lambda(c_1, \dots, c_r) = \det(c_{\lambda_a - a + b})$. -/
def jacobiTrudiSchur (r : ℕ) (c : ℕ → R) {i : ℕ} (lam : Fin i → ℕ) : R :=
  (jacobiTrudiMatrix r c lam).det

/-- Definitional expansion of `jacobiTrudiSchur`. -/
lemma jacobiTrudiSchur_def (r : ℕ) (c : ℕ → R) {i : ℕ} (lam : Fin i → ℕ) :
    jacobiTrudiSchur r c lam = (jacobiTrudiMatrix r c lam).det := rfl

/-- Ring-homomorphism functoriality of `jacobiTrudiMatrix`. -/
theorem map_jacobiTrudiMatrix (f : R →+* S) (r : ℕ) (c : ℕ → R) {i : ℕ} (lam : Fin i → ℕ) :
    (jacobiTrudiMatrix r c lam).map f = jacobiTrudiMatrix r (f ∘ c) lam := by
  ext a b; simp [map_chernLookup]

/-- Ring-homomorphism functoriality of `jacobiTrudiSchur`. -/
theorem map_jacobiTrudiSchur (f : R →+* S) (r : ℕ) (c : ℕ → R) {i : ℕ} (lam : Fin i → ℕ) :
    f (jacobiTrudiSchur r c lam) = jacobiTrudiSchur r (f ∘ c) lam := by
  rw [jacobiTrudiSchur_def, jacobiTrudiSchur_def, RingHom.map_det, RingHom.mapMatrix_apply,
    map_jacobiTrudiMatrix]

/-- Degree-$0$ Jacobi–Trudi Schur determinant equals $1$. -/
@[simp, grind =] theorem jacobiTrudiSchur_zero (r : ℕ) (c : ℕ → R) (lam : Fin 0 → ℕ) :
    jacobiTrudiSchur r c lam = 1 := by simp [jacobiTrudiSchur_def]

/-- Degree-$0$ evaluation $S_{(0)}(c) = 1$ at `topChernPartition 0`. -/
theorem jacobiTrudiSchur_topChernPartition_zero (r : ℕ) (c : ℕ → R) :
    jacobiTrudiSchur r c (topChernPartition 0) = 1 := jacobiTrudiSchur_zero r c _

/-- Exact evaluation at `topChernPartition i`: $S_{(i, 0, \dots, 0)}(c) = c_i$ for
$1 \le i \le r$. -/
theorem jacobiTrudiSchur_topChernPartition {r i : ℕ} (c : ℕ → R) (hi : 1 ≤ i) (hir : i ≤ r) :
    jacobiTrudiSchur r c (topChernPartition i) = c i := by
  rw [jacobiTrudiSchur_def]
  have hut : (jacobiTrudiMatrix r c (topChernPartition i)).IsUpperTriangular := by
    intro a b hab
    have hba : b.val < a.val := hab
    have ha0 : a.val ≠ 0 := by omega
    simp only [jacobiTrudiMatrix_apply, topChernPartition_apply, ha0, ↓reduceIte, Nat.cast_zero,
      zero_sub]
    exact chernLookup_neg r c (by omega)
  rw [Matrix.det_of_isUpperTriangular hut]
  let a0 : Fin i := ⟨0, hi⟩
  rw [Finset.prod_eq_single a0]
  · simp only [jacobiTrudiMatrix_apply, topChernPartition_apply, a0, ↓reduceIte, Nat.cast_zero,
      sub_zero, add_zero]
    rw [chernLookup_of_pos_le r c (by exact_mod_cast hi) (by exact_mod_cast hir),
      Int.toNat_natCast]
  · intro a _ ha
    have ha0 : a.val ≠ 0 := fun h ↦ ha (Fin.ext h)
    simp [jacobiTrudiMatrix_apply, topChernPartition_apply, ha0]
  · intro h; exact (h (Finset.mem_univ a0)).elim

/-- General evaluation of `jacobiTrudiSchur` on `twoRowPartition i k` ($2 \le i$) in terms of
`chernLookup`, requiring no assumptions on $c_0$ or $c_m$ for $m > r$. -/
theorem jacobiTrudiSchur_twoRowPartition_eq_chernLookup (r : ℕ) (c : ℕ → R) {i k : ℕ}
    (hi : 2 ≤ i) :
    jacobiTrudiSchur r c (twoRowPartition i k) =
      chernLookup r c ((i - k : ℕ) : ℤ) * chernLookup r c (k : ℤ) -
        chernLookup r c ((i - k + 1 : ℕ) : ℤ) * chernLookup r c ((k : ℤ) - 1) := by
  rw [jacobiTrudiSchur_def]
  set M := jacobiTrudiMatrix r c (twoRowPartition i k)
  let p : Fin i → Prop := fun a ↦ a.val < 2
  have hzero : ∀ a, ¬p a → ∀ b, p b → M a b = 0 := by
    intro a ha b hb
    have h0 : a.val ≠ 0 := by dsimp [p] at ha; omega
    have h1 : a.val ≠ 1 := by dsimp [p] at ha; omega
    simp only [M, jacobiTrudiMatrix_apply, twoRowPartition_apply, h0, h1, ↓reduceIte,
      Nat.cast_zero, zero_sub]
    exact chernLookup_neg r c (by dsimp [p] at ha hb; omega)
  rw [Matrix.twoBlockTriangular_det M p hzero]
  have hbot : (M.toSquareBlockProp fun a ↦ ¬p a).det = 1 := by
    have hut : (M.toSquareBlockProp fun a ↦ ¬p a).IsUpperTriangular := by
      intro a b hab
      have hlt : b.1.val < a.1.val := hab
      have h0 : a.1.val ≠ 0 := by have := a.2; dsimp [p] at this; omega
      have h1 : a.1.val ≠ 1 := by have := a.2; dsimp [p] at this; omega
      change M a.1 b.1 = 0
      simp only [M, jacobiTrudiMatrix_apply, twoRowPartition_apply, h0, h1, ↓reduceIte,
        Nat.cast_zero, zero_sub]
      exact chernLookup_neg r c (by omega)
    rw [Matrix.det_of_isUpperTriangular hut]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    have h0 : a.1.val ≠ 0 := by have := a.2; dsimp [p] at this; omega
    have h1 : a.1.val ≠ 1 := by have := a.2; dsimp [p] at this; omega
    change M a.1 a.1 = 1
    simp [M, jacobiTrudiMatrix_apply, twoRowPartition_apply, h0, h1]
  rw [hbot, mul_one]
  let e : { a : Fin i // p a } ≃ Fin 2 :=
    { toFun := fun a ↦ ⟨a.1.val, a.2⟩
      invFun := fun j ↦ ⟨⟨j.val, by omega⟩, j.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
  have h00 : (Matrix.reindex e e (M.toSquareBlockProp p)) 0 0 =
      chernLookup r c ((i - k : ℕ) : ℤ) := by
    change M ⟨0, by omega⟩ ⟨0, by omega⟩ = _
    simp [M, jacobiTrudiMatrix_apply, twoRowPartition_apply]
  have h11 : (Matrix.reindex e e (M.toSquareBlockProp p)) 1 1 =
      chernLookup r c (k : ℤ) := by
    change M ⟨1, by omega⟩ ⟨1, by omega⟩ = _
    simp [M, jacobiTrudiMatrix_apply, twoRowPartition_apply]
  have h01 : (Matrix.reindex e e (M.toSquareBlockProp p)) 0 1 =
      chernLookup r c ((i - k + 1 : ℕ) : ℤ) := by
    change M ⟨0, by omega⟩ ⟨1, by omega⟩ = _
    simp only [M, jacobiTrudiMatrix_apply, twoRowPartition_apply, ↓reduceIte, Nat.cast_zero,
      sub_zero, Nat.cast_one]
    congr 1
  have h10 : (Matrix.reindex e e (M.toSquareBlockProp p)) 1 0 =
      chernLookup r c ((k : ℤ) - 1) := by
    change M ⟨1, by omega⟩ ⟨0, by omega⟩ = _
    simp [M, jacobiTrudiMatrix_apply, twoRowPartition_apply]
  rw [h00, h11, h01, h10]

/-- Exact evaluation of `jacobiTrudiSchur` on `twoRowPartition i k`:
$S_{(i - k, k, 0, \dots, 0)}(c) = c_{i - k} c_k - c_{i - k + 1} c_{k - 1}$ for $2 \le i$ and
$1 \le k$ whenever $c_0 = 1$ and $c_m = 0$ for $m > r$. -/
theorem jacobiTrudiSchur_twoRowPartition {r : ℕ} {c : ℕ → R} (hc0 : c 0 = 1)
    (hcr : ∀ m > r, c m = 0) {i k : ℕ} (hi : 2 ≤ i) (hk1 : 1 ≤ k) :
    jacobiTrudiSchur r c (twoRowPartition i k) = c (i - k) * c k - c (i - k + 1) * c (k - 1) := by
  rw [jacobiTrudiSchur_twoRowPartition_eq_chernLookup r c hi,
    chernLookup_natCast hc0 hcr (i - k), chernLookup_natCast hc0 hcr k,
    chernLookup_natCast hc0 hcr (i - k + 1),
    show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega,
    chernLookup_natCast hc0 hcr (k - 1)]

private lemma det_submatrix_unitChernPartition (r : ℕ) (c : ℕ → R) (m : ℕ) (b : Fin (m + 1)) :
    ((jacobiTrudiMatrix r c (unitChernPartition (m + 1))).submatrix Fin.succ b.succAbove).det =
      jacobiTrudiSchur r c (unitChernPartition (m - b.val)) := by
  set M := (jacobiTrudiMatrix r c (unitChernPartition (m + 1))).submatrix Fin.succ b.succAbove
  let p : Fin m → Prop := fun a ↦ a.val < b.val
  have hM_lt : ∀ a d : Fin m, d.val < b.val →
      M a d = chernLookup r c ((d.val : ℤ) - (a.val : ℤ)) := by
    intro a d hd
    have hsb : (b.succAbove d).val = d.val := by
      rw [Fin.succAbove_of_castSucc_lt b d (Fin.mk_lt_mk.mpr hd), Fin.val_castSucc]
    simp only [M, Matrix.submatrix_apply, jacobiTrudiMatrix_apply, unitChernPartition_apply,
      Fin.val_succ, hsb]
    congr 1; push_cast; ring
  have hM_ge : ∀ a d : Fin m, b.val ≤ d.val →
      M a d = chernLookup r c (1 - (a.val : ℤ) + (d.val : ℤ)) := by
    intro a d hd
    have hsb : (b.succAbove d).val = d.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc b d (Fin.mk_le_mk.mpr hd), Fin.val_succ]
    simp only [M, Matrix.submatrix_apply, jacobiTrudiMatrix_apply, unitChernPartition_apply,
      Fin.val_succ, hsb]
    congr 1; push_cast; ring
  have hzero : ∀ a, ¬p a → ∀ d, p d → M a d = 0 := by
    intro a ha d hd
    rw [hM_lt a d hd]
    exact chernLookup_neg r c (by dsimp [p] at ha hd; omega)
  rw [Matrix.twoBlockTriangular_det M p hzero]
  have htop : (M.toSquareBlockProp p).det = 1 := by
    have hut : (M.toSquareBlockProp p).IsUpperTriangular := by
      intro a d had
      change M a.1 d.1 = 0
      rw [hM_lt a.1 d.1 d.2]
      have hlt : d.1.val < a.1.val := had
      exact chernLookup_neg r c (by omega)
    rw [Matrix.det_of_isUpperTriangular hut]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    change M a.1 a.1 = 1
    rw [hM_lt a.1 a.1 a.2, sub_self, chernLookup_zero]
  rw [htop, one_mul, jacobiTrudiSchur_def]
  let e : { a : Fin m // ¬p a } ≃ Fin (m - b.val) :=
    { toFun := fun a ↦ ⟨a.1.val - b.val, by have := a.1.isLt; have := a.2; dsimp [p] at this; omega⟩
      invFun := fun k ↦ ⟨⟨b.val + k.val, by omega⟩, by dsimp [p]; omega⟩
      left_inv := fun ⟨⟨a, ha⟩, hna⟩ ↦ Subtype.ext (Fin.ext (by dsimp only [p] at hna ⊢; omega))
      right_inv := fun ⟨k, hk⟩ ↦ Fin.ext (by dsimp; omega) }
  rw [← Matrix.det_reindex_self e]
  congr 1
  ext x y
  change M ⟨b.val + x.val, by omega⟩ ⟨b.val + y.val, by omega⟩ = _
  rw [hM_ge ⟨b.val + x.val, by omega⟩ ⟨b.val + y.val, by omega⟩ (by dsimp; omega)]
  simp only [jacobiTrudiMatrix_apply, unitChernPartition_apply]
  congr 1; push_cast; ring

/-- Dual Segre recurrence for `jacobiTrudiSchur` on unit partitions:
$\sum_{j=0}^{i} (-1)^j c_j \, S_{(1^{i-j})}(c) = 0$ for $1 \le i$ whenever $c_0 = 1$ and $c_m = 0$
for $m > r$. -/
theorem jacobiTrudiSchur_unitChernPartition_recurrence {r : ℕ} {c : ℕ → R} (hc0 : c 0 = 1)
    (hcr : ∀ m > r, c m = 0) {i : ℕ} (hi : 1 ≤ i) :
    ∑ j ∈ Finset.range (i + 1),
      (-1 : R) ^ j * c j * jacobiTrudiSchur r c (unitChernPartition (i - j)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hdet : jacobiTrudiSchur r c (unitChernPartition (m + 1)) =
      ∑ b : Fin (m + 1), (-1 : R) ^ b.val * c (b.val + 1) *
        jacobiTrudiSchur r c (unitChernPartition (m - b.val)) := by
    rw [jacobiTrudiSchur_def, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [det_submatrix_unitChernPartition r c m b]
    simp only [jacobiTrudiMatrix_apply, unitChernPartition_apply, Fin.val_zero, Nat.cast_zero,
      sub_zero, Nat.cast_one]
    have hidx : (1 : ℤ) + (b.val : ℕ) = ((b.val + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hidx, chernLookup_natCast hc0 hcr (b.val + 1), mul_assoc]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ (-1 : R) ^ j * c (j + 1) * jacobiTrudiSchur r c (unitChernPartition (m - j)))]
    at hdet
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, hc0, Nat.sub_zero]
  have hneg : ∑ k ∈ Finset.range (m + 1),
      (-1 : R) ^ (k + 1) * c (k + 1) *
        jacobiTrudiSchur r c (unitChernPartition (m + 1 - (k + 1))) =
      -(∑ k ∈ Finset.range (m + 1),
        (-1 : R) ^ k * c (k + 1) * jacobiTrudiSchur r c (unitChernPartition (m - k))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [congrArg (fun n ↦ jacobiTrudiSchur r c (unitChernPartition n))
      (Nat.add_sub_add_right m 1 k), pow_succ]
    ring
  rw [hneg, hdet, neg_add_cancel]

/-- Bridge to `TauCeti.schurPoly`: for any bounded weight-$i$ partition $\lambda \in \Gamma(i, r)$,
evaluating `jacobiTrudiSchur` on the elementary symmetric polynomials in $r$ variables yields the
Schur polynomial of the conjugate partition `hlam.conjugatePartition`. -/
theorem jacobiTrudiSchur_esymm_eq_schurPoly {i r : ℕ} {lam : Fin i → ℕ}
    (hlam : IsBoundedWeightPartition i r lam) :
    jacobiTrudiSchur r (fun k ↦ MvPolynomial.esymm (Fin r) R k) lam =
      TauCeti.schurPoly (Fin r) R hlam.conjugatePartition := by
  rw [Nat.Partition.schurPoly_eq_det_esymmInt hlam.conjugatePartition
    (rowLen_zero_ofPartition_conjugatePartition_le hlam), jacobiTrudiSchur_def]
  congr 1
  ext a b
  simp only [jacobiTrudiMatrix_apply, Matrix.of_apply,
    colLen_ofPartition_conjugatePartition hlam a, chernLookup_esymm_eq_esymmInt]

end JacobiTrudi

/-! ### Multiplicative-cone (`Subsemiring`) two-row Schur inequality engine -/

section SubsemiringConeBounds

variable {R : Type*} [CommRing R]

/-- Two-row adjacent step in a subsemiring cone $P \le R$: under the two-row Schur positivity
hypothesis, $c_j c_k - c_{j+1} c_{k-1} \in P$ for all $1 \le k \le j$ with $j + k \le n$. -/
theorem chern_step_sub_mem {r n : ℕ} {P : Subsemiring R} {c : ℕ → R} (hc0 : c 0 = 1)
    (hcr : ∀ k > r, c k = 0)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      jacobiTrudiSchur r c (twoRowPartition i k) ∈ P)
    {j k : ℕ} (hk1 : 1 ≤ k) (hkj : k ≤ j) (hjk : j + k ≤ n) :
    c j * c k - c (j + 1) * c (k - 1) ∈ P := by
  by_cases hjr : j ≤ r
  · have hmem := htwo (j + k) (by omega) hjk k hk1 (by omega) (by omega)
    rw [jacobiTrudiSchur_twoRowPartition hc0 hcr (by omega) hk1, Nat.add_sub_cancel] at hmem
    exact hmem
  · rw [hcr j (by omega), hcr (j + 1) (by omega), zero_mul, zero_mul, sub_zero]
    exact P.zero_mem

private theorem chern_split_sub_mem_of_le {r n : ℕ} {P : Subsemiring R} {c : ℕ → R}
    (hc0 : c 0 = 1) (hcr : ∀ k > r, c k = 0)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      jacobiTrudiSchur r c (twoRowPartition i k) ∈ P) :
    ∀ b a : ℕ, b ≤ a → a + b ≤ n → c a * c b - c (a + b) ∈ P := by
  intro b
  induction b with
  | zero => intro a _ _; simp [hc0, P.zero_mem]
  | succ b ih =>
    intro a hba hab
    have hstep : c a * c (b + 1) - c (a + 1) * c b ∈ P := by
      simpa only [Nat.add_sub_cancel] using
        chern_step_sub_mem hc0 hcr htwo (j := a) (k := b + 1) (by omega) hba hab
    have htail : c (a + 1) * c b - c (a + 1 + b) ∈ P := ih (a + 1) (by omega) (by omega)
    have hsum := P.add_mem hstep htail
    have heq : (c a * c (b + 1) - c (a + 1) * c b) + (c (a + 1) * c b - c (a + 1 + b)) =
        c a * c (b + 1) - c (a + (b + 1)) := by
      rw [show a + 1 + b = a + (b + 1) by omega]; ring
    rwa [heq] at hsum

/-- Splitting inequality in a subsemiring cone $P \le R$: $c_a c_b - c_{a+b} \in P$ whenever
$a + b \le n$. -/
theorem chern_split_sub_mem {r n : ℕ} {P : Subsemiring R} {c : ℕ → R} (hc0 : c 0 = 1)
    (hcr : ∀ k > r, c k = 0)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      jacobiTrudiSchur r c (twoRowPartition i k) ∈ P)
    {a b : ℕ} (hab : a + b ≤ n) : c a * c b - c (a + b) ∈ P := by
  rcases le_total b a with hba | hab'
  · exact chern_split_sub_mem_of_le hc0 hcr htwo b a hba hab
  · rw [mul_comm, add_comm]
    exact chern_split_sub_mem_of_le hc0 hcr htwo a b hab' (by omega)

private theorem prod_chern_sub_sum_mem {ι : Type*} {r n : ℕ} {P : Subsemiring R}
    {c : ℕ → R} (hc0 : c 0 = 1) (hcr : ∀ k > r, c k = 0) (hc_mem : ∀ k ≤ n, c k ∈ P)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      jacobiTrudiSchur r c (twoRowPartition i k) ∈ P)
    (s : Finset ι) (f : ι → ℕ) (hf : ∑ a ∈ s, f a ≤ n) :
    (∏ a ∈ s, c (f a)) - c (∑ a ∈ s, f a) ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hc0, P.zero_mem]
  | @insert a s has ih =>
    rw [Finset.sum_insert has] at hf ⊢
    rw [Finset.prod_insert has]
    have hfa : c (f a) ∈ P := hc_mem (f a) (by omega)
    have hrest : (∏ x ∈ s, c (f x)) - c (∑ x ∈ s, f x) ∈ P := ih (by omega)
    have hsplit : c (f a) * c (∑ x ∈ s, f x) - c (f a + ∑ x ∈ s, f x) ∈ P :=
      chern_split_sub_mem hc0 hcr htwo hf
    have hmem := P.add_mem (P.mul_mem hfa hrest) hsplit
    have heq : c (f a) * ((∏ x ∈ s, c (f x)) - c (∑ x ∈ s, f x)) +
        (c (f a) * c (∑ x ∈ s, f x) - c (f a + ∑ x ∈ s, f x)) =
        c (f a) * (∏ x ∈ s, c (f x)) - c (f a + ∑ x ∈ s, f x) := by ring
    rwa [heq] at hmem

/-- Lower bound in a subsemiring cone $P \le R$: for every $i \le n$ and every
$\lambda \in \Gamma(i, r)$, $c_\lambda - c_i \in P$. -/
theorem chernMonomial_sub_top_mem {r n : ℕ} {P : Subsemiring R} {c : ℕ → R} (hc0 : c 0 = 1)
    (hcr : ∀ k > r, c k = 0) (hc_mem : ∀ k ≤ n, c k ∈ P)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      jacobiTrudiSchur r c (twoRowPartition i k) ∈ P)
    {i : ℕ} (hi : i ≤ n) {lam : Fin i → ℕ} (hlam : IsBoundedWeightPartition i r lam) :
    chernMonomial c lam - c i ∈ P := by
  have h := prod_chern_sub_sum_mem hc0 hcr hc_mem htwo Finset.univ lam
    (by rw [hlam.sum_eq]; exact hi)
  rwa [hlam.sum_eq, ← chernMonomial_def] at h

private theorem prod_sub_prod_mem {ι : Type*} {P : Subsemiring R}
    (s : Finset ι) (x y : ι → R) (hx : ∀ a ∈ s, x a ∈ P) (hy : ∀ a ∈ s, y a ∈ P)
    (hsub : ∀ a ∈ s, y a - x a ∈ P) : (∏ a ∈ s, y a) - (∏ a ∈ s, x a) ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.zero_mem]
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have hya : y a - x a ∈ P := hsub a (Finset.mem_insert_self a s)
    have hxa : x a ∈ P := hx a (Finset.mem_insert_self a s)
    have hys : ∏ b ∈ s, y b ∈ P :=
      P.prod_mem fun b hb ↦ hy b (Finset.mem_insert_of_mem hb)
    have hrest : (∏ b ∈ s, y b) - (∏ b ∈ s, x b) ∈ P :=
      ih (fun b hb ↦ hx b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hy b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hsub b (Finset.mem_insert_of_mem hb))
    have hmem := P.add_mem (P.mul_mem hya hys) (P.mul_mem hxa hrest)
    have heq : (y a - x a) * (∏ b ∈ s, y b) + x a * ((∏ b ∈ s, y b) - (∏ b ∈ s, x b)) =
        y a * (∏ b ∈ s, y b) - x a * (∏ b ∈ s, x b) := by ring
    rwa [heq] at hmem

/-- Single-factor upper bound in a subsemiring cone $P \le R$ assuming only the first-row
inequalities $c_1 c_{j-1} - c_j \in P$ ($2 \le j \le n$): $c_1^a - c_a \in P$ for $a \le n$. -/
theorem chern_pow_one_sub_mem_of_first_row {n : ℕ} {P : Subsemiring R} {c : ℕ → R} (hc0 : c 0 = 1)
    (hc_mem : ∀ k ≤ n, c k ∈ P) (hfirst : ∀ j, 2 ≤ j → j ≤ n → c 1 * c (j - 1) - c j ∈ P)
    {a : ℕ} (ha : a ≤ n) : c 1 ^ a - c a ∈ P := by
  induction a with
  | zero => simp [hc0, P.zero_mem]
  | succ m ih =>
    cases m with
    | zero => simp [P.zero_mem]
    | succ k =>
      have hc1 : c 1 ∈ P := hc_mem 1 (by omega)
      have hih : c 1 ^ (k + 1) - c (k + 1) ∈ P := ih (by omega)
      have hf : c 1 * c (k + 1) - c (k + 2) ∈ P := by
        have h := hfirst (k + 2) (by omega) ha
        rwa [show k + 2 - 1 = k + 1 by omega] at h
      have hmem := P.add_mem (P.mul_mem hc1 hih) hf
      have heq : c 1 * (c 1 ^ (k + 1) - c (k + 1)) + (c 1 * c (k + 1) - c (k + 2)) =
          c 1 ^ (k + 2) - c (k + 2) := by rw [pow_succ']; ring
      rwa [heq] at hmem

/-- Monomial upper bound in a subsemiring cone $P \le R$ assuming only the first-row inequalities
$c_1 c_{j-1} - c_j \in P$: for every $i \le n$ and $\lambda \in \Gamma(i, r)$,
$c_1^i - c_\lambda \in P$. -/
theorem pow_one_sub_chernMonomial_mem_of_first_row {r n : ℕ} {P : Subsemiring R} {c : ℕ → R}
    (hc0 : c 0 = 1) (hc_mem : ∀ k ≤ n, c k ∈ P)
    (hfirst : ∀ j, 2 ≤ j → j ≤ n → c 1 * c (j - 1) - c j ∈ P)
    {i : ℕ} (hi : i ≤ n) {lam : Fin i → ℕ} (hlam : IsBoundedWeightPartition i r lam) :
    c 1 ^ i - chernMonomial c lam ∈ P := by
  rw [chernMonomial_def]
  have hpow : c 1 ^ i = ∏ a : Fin i, c 1 ^ lam a := by
    rw [Finset.prod_pow_eq_pow_sum, hlam.sum_eq]
  rw [hpow]
  refine prod_sub_prod_mem Finset.univ (fun a ↦ c (lam a)) (fun a ↦ c 1 ^ lam a)
    (fun a _ ↦ hc_mem (lam a) ((hlam.le_weight a).trans hi)) (fun a _ ↦ ?_)
    (fun a _ ↦ chern_pow_one_sub_mem_of_first_row hc0 hc_mem hfirst ((hlam.le_weight a).trans hi))
  rcases Nat.eq_zero_or_pos (lam a) with h0 | hpos
  · rw [h0, pow_zero]; exact P.one_mem
  · exact P.pow_mem (hc_mem 1 (by have := hlam.le_weight a; omega)) (lam a)

private lemma first_row_sub_mem_of_two_row {r n : ℕ} {P : Subsemiring R} {c : ℕ → R}
    (hc0 : c 0 = 1) (hcr : ∀ k > r, c k = 0)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      jacobiTrudiSchur r c (twoRowPartition i k) ∈ P) :
    ∀ j, 2 ≤ j → j ≤ n → c 1 * c (j - 1) - c j ∈ P := by
  intro j hj2 hjn
  have hstep := chern_step_sub_mem hc0 hcr htwo (j := j - 1) (k := 1) le_rfl (by omega) (by omega)
  have heq : c (j - 1) * c 1 - c (j - 1 + 1) * c (1 - 1) = c 1 * c (j - 1) - c j := by
    rw [show j - 1 + 1 = j by omega, Nat.sub_self, hc0, mul_one, mul_comm]
  rwa [heq] at hstep

/-- Single-factor upper bound $c_1^a - c_a \in P$ ($a \le n$) under the two-row Schur cone
hypothesis. -/
theorem chern_pow_one_sub_mem {r n : ℕ} {P : Subsemiring R} {c : ℕ → R} (hc0 : c 0 = 1)
    (hcr : ∀ k > r, c k = 0) (hc_mem : ∀ k ≤ n, c k ∈ P)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      jacobiTrudiSchur r c (twoRowPartition i k) ∈ P)
    {a : ℕ} (ha : a ≤ n) : c 1 ^ a - c a ∈ P :=
  chern_pow_one_sub_mem_of_first_row hc0 hc_mem (first_row_sub_mem_of_two_row hc0 hcr htwo) ha

/-- Monomial upper bound $c_1^i - c_\lambda \in P$ for every $i \le n$ and
$\lambda \in \Gamma(i, r)$ under the two-row Schur cone hypothesis. -/
theorem pow_one_sub_chernMonomial_mem {r n : ℕ} {P : Subsemiring R} {c : ℕ → R} (hc0 : c 0 = 1)
    (hcr : ∀ k > r, c k = 0) (hc_mem : ∀ k ≤ n, c k ∈ P)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      jacobiTrudiSchur r c (twoRowPartition i k) ∈ P)
    {i : ℕ} (hi : i ≤ n) {lam : Fin i → ℕ} (hlam : IsBoundedWeightPartition i r lam) :
    c 1 ^ i - chernMonomial c lam ∈ P :=
  pow_one_sub_chernMonomial_mem_of_first_row hc0 hc_mem
    (first_row_sub_mem_of_two_row hc0 hcr htwo) hi hlam

end SubsemiringConeBounds

/-! ### Ordered-ring Chern monomial bounds, propagation, and dual inequalities -/

section OrderedRingBounds

variable {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]

/-- Lower bound $c_i \le c_\lambda$ over an ordered commutative ring under nonnegative two-row
Schur determinants. -/
theorem chern_le_chernMonomial {r n : ℕ} {c : ℕ → R} (hc0 : c 0 = 1) (hcr : ∀ k > r, c k = 0)
    (hc_nonneg : ∀ k ≤ n, 0 ≤ c k)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      0 ≤ jacobiTrudiSchur r c (twoRowPartition i k))
    {i : ℕ} (hi : i ≤ n) {lam : Fin i → ℕ} (hlam : IsBoundedWeightPartition i r lam) :
    c i ≤ chernMonomial c lam :=
  sub_nonneg.mp (chernMonomial_sub_top_mem (P := Subsemiring.nonneg R) hc0 hcr hc_nonneg htwo hi
    hlam)

/-- Upper bound $c_\lambda \le c_1^i$ over an ordered commutative ring assuming only the first-row
inequalities $c_j \le c_1 c_{j-1}$ ($2 \le j \le n$). -/
theorem chernMonomial_le_pow_one_of_first_row {r n : ℕ} {c : ℕ → R} (hc0 : c 0 = 1)
    (hc_nonneg : ∀ k ≤ n, 0 ≤ c k) (hfirst : ∀ j, 2 ≤ j → j ≤ n → c j ≤ c 1 * c (j - 1))
    {i : ℕ} (hi : i ≤ n) {lam : Fin i → ℕ} (hlam : IsBoundedWeightPartition i r lam) :
    chernMonomial c lam ≤ c 1 ^ i :=
  sub_nonneg.mp (pow_one_sub_chernMonomial_mem_of_first_row (P := Subsemiring.nonneg R) hc0
    hc_nonneg (fun j hj2 hjn ↦ sub_nonneg.mpr (hfirst j hj2 hjn)) hi hlam)

/-- Upper bound $c_\lambda \le c_1^i$ over an ordered commutative ring under nonnegative two-row
Schur determinants. -/
theorem chernMonomial_le_pow_one {r n : ℕ} {c : ℕ → R} (hc0 : c 0 = 1) (hcr : ∀ k > r, c k = 0)
    (hc_nonneg : ∀ k ≤ n, 0 ≤ c k)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      0 ≤ jacobiTrudiSchur r c (twoRowPartition i k))
    {i : ℕ} (hi : i ≤ n) {lam : Fin i → ℕ} (hlam : IsBoundedWeightPartition i r lam) :
    chernMonomial c lam ≤ c 1 ^ i :=
  sub_nonneg.mp (pow_one_sub_chernMonomial_mem (P := Subsemiring.nonneg R) hc0 hcr hc_nonneg htwo
    hi hlam)

/-- Full ordered-ring Chern monomial sandwich:
$0 \le c_i \le c_\lambda \le c_1^i$ for all $i \le n$ and $\lambda \in \Gamma(i, r)$. -/
theorem chernMonomial_bounds {r n : ℕ} {c : ℕ → R} (hc0 : c 0 = 1) (hcr : ∀ k > r, c k = 0)
    (hc_nonneg : ∀ k ≤ n, 0 ≤ c k)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      0 ≤ jacobiTrudiSchur r c (twoRowPartition i k))
    {i : ℕ} (hi : i ≤ n) {lam : Fin i → ℕ} (hlam : IsBoundedWeightPartition i r lam) :
    0 ≤ c i ∧ c i ≤ chernMonomial c lam ∧ chernMonomial c lam ≤ c 1 ^ i :=
  ⟨hc_nonneg i hi, chern_le_chernMonomial hc0 hcr hc_nonneg htwo hi hlam,
    chernMonomial_le_pow_one hc0 hcr hc_nonneg htwo hi hlam⟩

/-- Vanishing propagation: if $c_1^n = 0$, then $c_\lambda = 0$ for every $\lambda \in \Gamma(n, r)$
and $c_n = 0$. -/
theorem chernMonomial_eq_zero_of_first_pow_eq_zero {r n : ℕ} {c : ℕ → R} (hc0 : c 0 = 1)
    (hcr : ∀ k > r, c k = 0) (hc_nonneg : ∀ k ≤ n, 0 ≤ c k)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      0 ≤ jacobiTrudiSchur r c (twoRowPartition i k))
    (hc1 : c 1 ^ n = 0) {lam : Fin n → ℕ} (hlam : IsBoundedWeightPartition n r lam) :
    chernMonomial c lam = 0 ∧ c n = 0 := by
  obtain ⟨h0, hlo, hhi⟩ := chernMonomial_bounds hc0 hcr hc_nonneg htwo le_rfl hlam
  rw [hc1] at hhi
  exact ⟨le_antisymm hhi (h0.trans hlo), le_antisymm (hlo.trans hhi) h0⟩

/-- Strict positivity propagation: if $0 < c_n$, then $0 < c_\lambda$ and $0 < c_1^n$ for every
$\lambda \in \Gamma(n, r)$. -/
theorem chernMonomial_pos_of_top_pos {r n : ℕ} {c : ℕ → R} (hc0 : c 0 = 1)
    (hcr : ∀ k > r, c k = 0) (hc_nonneg : ∀ k ≤ n, 0 ≤ c k)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      0 ≤ jacobiTrudiSchur r c (twoRowPartition i k))
    (hpos : 0 < c n) {lam : Fin n → ℕ} (hlam : IsBoundedWeightPartition n r lam) :
    0 < chernMonomial c lam ∧ 0 < c 1 ^ n := by
  obtain ⟨_, hlo, hhi⟩ := chernMonomial_bounds hc0 hcr hc_nonneg htwo le_rfl hlam
  exact ⟨lt_of_lt_of_le hpos hlo, lt_of_lt_of_le (lt_of_lt_of_le hpos hlo) hhi⟩

/-- Dual signed Chern inequalities: if `dualChernSeq c` satisfies the nonnegativity and two-row
Schur hypotheses, then $0 \le s_i(c_i) \le s_i(c_\lambda) \le s_i(c_1^i)$ for every $i \le n$
and $\lambda \in \Gamma(i, r)$. -/
theorem dualChernSeq_inequalities {r n : ℕ} {c : ℕ → R} (hc0 : c 0 = 1) (hcr : ∀ k > r, c k = 0)
    (hc_nonneg : ∀ k ≤ n, 0 ≤ dualChernSeq c k)
    (htwo : ∀ i, 2 ≤ i → i ≤ n → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ r →
      0 ≤ jacobiTrudiSchur r (dualChernSeq c) (twoRowPartition i k))
    {i : ℕ} (hi : i ≤ n) {lam : Fin i → ℕ} (hlam : IsBoundedWeightPartition i r lam) :
    0 ≤ signedChernVal i (c i) ∧
      signedChernVal i (c i) ≤ signedChernVal i (chernMonomial c lam) ∧
      signedChernVal i (chernMonomial c lam) ≤ signedChernVal i (c 1 ^ i) := by
  have hd0 : dualChernSeq c 0 = 1 := by rw [dualChernSeq_zero, hc0]
  have hdr : ∀ k > r, dualChernSeq c k = 0 := fun k hk ↦ by
    rw [dualChernSeq_def, hcr k hk, signedChernVal_zero_right]
  obtain ⟨h0, hlo, hhi⟩ := chernMonomial_bounds hd0 hdr hc_nonneg htwo hi hlam
  rw [dualChernSeq_def] at h0 hlo
  rw [chernMonomial_dualChernSeq_of_sum_eq c lam hlam.sum_eq] at hlo hhi
  have hpow : dualChernSeq c 1 ^ i = signedChernVal i (c 1 ^ i) := by
    rw [dualChernSeq_apply, pow_one, mul_pow, signedChernVal_def]
  rw [hpow] at hhi
  exact ⟨h0, hlo, hhi⟩

end OrderedRingBounds

/-! ### Sharpness counterexample and non-vacuity witnesses -/

section SharpnessAndWitnesses

/-- Integer sequence $(1, 2, 1, 2, 2, 0, \dots)$ showing that the first-row inequalities
$c_1 c_{j-1} \ge c_j$ do not suffice for the lower bound $c_n \le c_\lambda$. -/
def firstRowSharpnessSeq : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | _ + 5 => 0

/-- Definitional expansion of `firstRowSharpnessSeq`. -/
lemma firstRowSharpnessSeq_def (k : ℕ) :
    firstRowSharpnessSeq k = match k with
      | 0 => 1
      | 1 => 2
      | 2 => 1
      | 3 => 2
      | 4 => 2
      | _ + 5 => 0 := rfl

/-- Sharpness of the two-row hypothesis: there exists a nonnegative sequence $c : \mathbb{N} \to
\mathbb{Z}$ supported on $\{0, \dots, 4\}$ with $c_0 = 1$ and $c_1 c_{j-1} - c_j \ge 0$ for all
$2 \le j \le 4$, yet $c_4 > c_{(2, 2, 0, 0)}$ (and $S_{(2, 2, 0, 0)}(c) < 0$). -/
theorem exists_first_row_sub_nonneg_and_chernMonomial_lt_top :
    ∃ c : ℕ → ℤ,
      c 0 = 1 ∧
      (∀ k > 4, c k = 0) ∧
      (∀ k ≤ 4, 0 ≤ c k) ∧
      (∀ j, 2 ≤ j → j ≤ 4 → 0 ≤ c 1 * c (j - 1) - c j) ∧
      IsBoundedWeightPartition 4 4 (twoRowPartition 4 2) ∧
      chernMonomial c (twoRowPartition 4 2) < c 4 ∧
      jacobiTrudiSchur 4 c (twoRowPartition 4 2) < 0 := by
  refine ⟨firstRowSharpnessSeq, rfl, ?_, ?_, ?_,
    isBoundedWeightPartition_twoRowPartition (by omega) (by omega) (by omega), ?_, ?_⟩
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ k by omega)
    rfl
  · intro k hk; interval_cases k <;> decide
  · intro j hj2 hj4; interval_cases j <;> decide
  · rw [chernMonomial_twoRowPartition rfl (by omega)]; decide
  · rw [jacobiTrudiSchur_twoRowPartition rfl (fun m hm ↦ by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (show 5 ≤ m by omega); rfl)
      (by omega) (by omega)]
    decide

/-- Binomial Chern sequence $k \mapsto \binom{r}{k} \in \mathbb{Z}$. -/
def binomialChernSeq (r k : ℕ) : ℤ := (r.choose k : ℤ)

/-- Definitional expansion of `binomialChernSeq`. -/
lemma binomialChernSeq_def (r k : ℕ) : binomialChernSeq r k = (r.choose k : ℤ) := rfl

/-- Non-vacuity positive witness in $\mathbb{Z}$: $c_k = \binom{3}{k}$ satisfies all hypotheses of
the two-row Schur inequality engine for $r = n = 3$, with strict inequalities
$0 < c_3 < c_{(2, 1, 0)} < c_1^3$. -/
theorem exists_two_row_schur_nonneg_witness :
    ∃ c : ℕ → ℤ,
      c 0 = 1 ∧
      (∀ k > 3, c k = 0) ∧
      (∀ k ≤ 3, 0 ≤ c k) ∧
      (∀ i, 2 ≤ i → i ≤ 3 → ∀ k, 1 ≤ k → k ≤ i - k → i - k ≤ 3 →
        0 ≤ jacobiTrudiSchur 3 c (twoRowPartition i k)) ∧
      IsBoundedWeightPartition 3 3 (twoRowPartition 3 1) ∧
      0 < c 3 ∧ c 3 < chernMonomial c (twoRowPartition 3 1) ∧
      chernMonomial c (twoRowPartition 3 1) < c 1 ^ 3 := by
  have hc0 : binomialChernSeq 3 0 = 1 := by decide
  have hcr : ∀ k > 3, binomialChernSeq 3 k = 0 := fun k hk ↦ by
    simp [binomialChernSeq_def, Nat.choose_eq_zero_of_lt hk]
  refine ⟨binomialChernSeq 3, hc0, hcr, fun k _ ↦ Int.natCast_nonneg _, ?_,
    isBoundedWeightPartition_twoRowPartition (by omega) (by omega) (by omega),
    by decide, ?_, ?_⟩
  · intro i hi2 hi3 k hk1 hki _
    rw [jacobiTrudiSchur_twoRowPartition hc0 hcr hi2 hk1]
    have hk1' : k = 1 := by omega
    subst hk1'
    interval_cases i <;> decide
  · rw [chernMonomial_twoRowPartition hc0 (by omega)]; decide
  · rw [chernMonomial_twoRowPartition hc0 (by omega)]; decide

/-- Non-vacuity witness for `IsBoundedWeightPartition` on weight $i = 3$, rank $r = 3$. -/
theorem exists_isBoundedWeightPartition : ∃ lam : Fin 3 → ℕ, IsBoundedWeightPartition 3 3 lam :=
  ⟨twoRowPartition 3 1, isBoundedWeightPartition_twoRowPartition (by omega) (by omega) (by omega)⟩

/-- Non-tautology witness failing `IsBoundedWeightPartition` on weight $i = 3$, rank $r = 3$. -/
theorem exists_not_isBoundedWeightPartition :
    ∃ lam : Fin 3 → ℕ, ¬ IsBoundedWeightPartition 3 3 lam :=
  ⟨fun _ ↦ 0, fun h ↦ by have := h.sum_eq; norm_num at this⟩

end SharpnessAndWitnesses

end AlgebraicTopology
