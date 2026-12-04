module

public import PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Extremal Knapsack Structure: First-Excluded, First-Selected, and Complementation

Structural characterizations and complementation dualities for inclusion-wise extremal knapsack
packings and minimal covers, extending
`PaperLib.Optimization.IntegerProgramming.ExtremalKnapsack.Basic`:

1. **Extremal-item characterizations (`Optimization.isMaximalPacking_iff_lt_min_excluded`,
   `Optimization.isMaximalPacking_iff_lt_min_excluded_int`,
   `Optimization.isMaximalPacking_univ_iff`, `Optimization.isMinimalCover_iff_sub_min_lt`,
   `Optimization.isMinimalCover_iff_sub_min_lt_int`, `Optimization.isMinimalCover_empty_iff`)**:
   - Equivalence of maximal packing with the slack bound `c - w(P) < min_{j ∉ P} w_j` and
     its integer two-sided interval form, plus the full-ground-set characterization.
   - Equivalence of minimal cover with the excess bound `w(C) - min_{j ∈ C} w_j < d` and
     its integer two-sided interval form, plus the empty-cover characterization.
2. **Ordered first-excluded and first-selected decompositions on `Fin n`
   (`Optimization.prefixFin`, `Optimization.suffixFin`, `Optimization.prefixWeight`,
   `Optimization.isMaximalPacking_iff_firstExcluded`,
   `Optimization.existsUnique_firstExcluded`,
   `Optimization.isMinimalCover_iff_firstSelected`,
   `Optimization.existsUnique_firstSelected`)**:
   - Prefix/suffix intervals and prefix weight on `Fin n`, two-sided residual weight windows for
     maximal packings by first excluded item (with reconstruction and additive value split), and
     two-sided residual weight windows for minimal covers by first selected item.
3. **Exact filling (`Optimization.totalWeight_eq_of_isMaximalPacking_of_excluded_unit`,
   `Optimization.totalWeight_eq_of_isMinimalCover_of_mem_unit`)**:
   - Any unit-weight excluded item forces a maximal packing to saturate capacity `c`, and any
     unit-weight included item forces a minimal cover to hit threshold `d` exactly.
4. **Complementation duality and affine gap transfer (`Optimization.isMinimalCover_compl_iff`,
   `Optimization.isMaximalPacking_compl_iff`,
   `Optimization.optMaxMinCover_eq_totalValue_sub_optMinMaxPack`,
   `Optimization.optMaxMinCoverNat_eq_totalValue_sub_optMinMaxPackNat`,
   `Optimization.totalValue_compl_ge_of_isPackApprox`,
   `Optimization.optMaxMinCover_ge_of_optMinMaxPack_le`,
   `Optimization.optMaxMinCover_le_of_optMinMaxPack_ge`)**:
   - Bijection between maximal packings at capacity `c` and minimal covers at threshold
     `d = w(I) - c`, exact affine duality of real and natural-number optima, and one-sided gap
     transfer under `α`-approximation.
5. **Four-item non-vacuity benchmark (`Optimization.structure_fourItem_witness`)**:
   - Concrete `Fin 4` verification with weights `![1, 2, 4, 5]` and capacities `c = d = 6`,
     exhibiting complementary maximal packings and minimal covers.

## Main declarations

- **Extremal-item characterizations**: `Optimization.isMaximalPacking_iff_lt_min_excluded`,
  `Optimization.isMaximalPacking_iff_lt_min_excluded_int`,
  `Optimization.isMaximalPacking_iff_lt_min_excluded_nat`,
  `Optimization.isMaximalPacking_univ_iff`, `Optimization.isMinimalCover_iff_sub_min_lt`,
  `Optimization.isMinimalCover_iff_sub_min_lt_int`, `Optimization.isMinimalCover_empty_iff`.
- **Prefix/suffix & ordered decompositions**: `Optimization.prefixFin`,
  `Optimization.prefixFin_def`, `Optimization.mem_prefixFin`, `Optimization.suffixFin`,
  `Optimization.suffixFin_def`, `Optimization.mem_suffixFin`,
  `Optimization.disjoint_prefixFin_suffixFin`,
  `Optimization.insert_prefixFin_union_suffixFin`,
  `Optimization.prefixFin_union_insert_suffixFin`,
  `Optimization.prefixWeight`, `Optimization.prefixWeight_def`,
  `Optimization.isMaximalPacking_iff_firstExcluded`,
  `Optimization.isMaximalPacking_iff_firstExcluded_window`,
  `Optimization.existsUnique_firstExcluded`,
  `Optimization.isMaximalPacking_prefixFin_union`, `Optimization.totalValue_prefixFin_union`,
  `Optimization.isMinimalCover_iff_firstSelected`,
  `Optimization.isMinimalCover_iff_firstSelected_empty`,
  `Optimization.isMinimalCover_iff_firstSelected_window`,
  `Optimization.existsUnique_firstSelected`.
- **Exact filling**: `Optimization.totalWeight_eq_of_isMaximalPacking_of_excluded_unit`,
  `Optimization.totalWeight_eq_of_isMinimalCover_of_mem_unit`.
- **Complementation & gap transfer**: `Optimization.isMinimalCover_compl_iff`,
  `Optimization.isMaximalPacking_compl_iff`,
  `Optimization.optMaxMinCover_eq_totalValue_sub_optMinMaxPack`,
  `Optimization.optMaxMinCoverNat_eq_totalValue_sub_optMinMaxPackNat`,
  `Optimization.totalValue_compl_ge_of_isPackApprox`,
  `Optimization.optMaxMinCover_ge_of_optMinMaxPack_le`,
  `Optimization.optMaxMinCover_le_of_optMinMaxPack_ge`.
- **Non-vacuity benchmark**: `Optimization.structure_fourItem_witness`.
-/

public section

namespace Optimization

/-! ### Section 1: Extremal-Item Characterizations -/

section ExtremalItemCharacterizations

/-- A packing `P` with nonempty complement `Finset.univ \ P` is maximal for capacity `c` if and
only if its total weight is at most `c` and the remaining slack `c - totalWeight w P` is strictly
less than the minimum weight among excluded items. -/
theorem isMaximalPacking_iff_lt_min_excluded {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (c : ℕ) (P : Finset ι) (h : (Finset.univ \ P).Nonempty) :
    IsMaximalPacking w c P ↔
      totalWeight w P ≤ c ∧ c - totalWeight w P < (Finset.univ \ P).inf' h w := by
  rw [isMaximalPacking_iff, and_congr_right_iff]
  intro hle
  rw [Finset.lt_inf'_iff]
  constructor
  · intro hex j hj
    have hjP : j ∉ P := (Finset.mem_sdiff.mp hj).2
    have hlt := hex j hjP
    omega
  · intro hinf j hjP
    have hj : j ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjP⟩
    have hlt := hinf j hj
    omega

/-- Two-sided integer interval characterization of maximal packings when `Finset.univ \ P` is
nonempty. -/
theorem isMaximalPacking_iff_lt_min_excluded_int {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (c : ℕ) (P : Finset ι) (h : (Finset.univ \ P).Nonempty) :
    IsMaximalPacking w c P ↔
      (c : ℤ) - (((Finset.univ \ P).inf' h w : ℕ) : ℤ) + 1 ≤ (totalWeight w P : ℤ) ∧
        (totalWeight w P : ℤ) ≤ (c : ℤ) := by
  rw [isMaximalPacking_iff_lt_min_excluded w c P h]
  omega

/-- Two-sided natural-number interval characterization of maximal packings when
`Finset.univ \ P` is nonempty and the minimum excluded weight does not exceed `c + 1`. -/
theorem isMaximalPacking_iff_lt_min_excluded_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (c : ℕ) (P : Finset ι) (h : (Finset.univ \ P).Nonempty)
    (hmin : (Finset.univ \ P).inf' h w ≤ c + 1) :
    IsMaximalPacking w c P ↔
      c + 1 - (Finset.univ \ P).inf' h w ≤ totalWeight w P ∧ totalWeight w P ≤ c := by
  rw [isMaximalPacking_iff_lt_min_excluded w c P h]
  omega

/-- The full ground set `Finset.univ` is a maximal packing for capacity `c` if and only if
`totalWeight w Finset.univ ≤ c`. -/
theorem isMaximalPacking_univ_iff {ι : Type*} [Fintype ι] (w : ι → ℕ) (c : ℕ) :
    IsMaximalPacking w c Finset.univ ↔ totalWeight w Finset.univ ≤ c := by
  rw [isMaximalPacking_iff]
  simp

/-- A nonempty subset `C` is a minimal cover for threshold `d` if and only if `d ≤ totalWeight w C`
and removing a lightest item drops the weight strictly below `d`, i.e.,
`totalWeight w C - C.inf' h w < d`. -/
theorem isMinimalCover_iff_sub_min_lt {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (d : ℕ)
    (C : Finset ι) (h : C.Nonempty) :
    IsMinimalCover w d C ↔ d ≤ totalWeight w C ∧ totalWeight w C - C.inf' h w < d := by
  rw [isMinimalCover_iff, and_congr_right_iff]
  intro hd
  constructor
  · intro hmin
    obtain ⟨j, hjC, hjmin⟩ := Finset.exists_mem_eq_inf' h w
    have hlt := hmin j hjC
    rw [totalWeight_erase w hjC, ← hjmin] at hlt
    exact hlt
  · intro hsub j hjC
    rw [totalWeight_erase w hjC]
    have hjle : C.inf' h w ≤ w j := Finset.inf'_le w hjC
    omega

/-- Two-sided integer interval characterization of minimal covers when `C` is nonempty and
`0 < C.inf' h w`. -/
theorem isMinimalCover_iff_sub_min_lt_int {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (d : ℕ)
    (C : Finset ι) (h : C.Nonempty) (hpos : 0 < C.inf' h w) :
    IsMinimalCover w d C ↔ d ≤ totalWeight w C ∧ totalWeight w C ≤ d + C.inf' h w - 1 := by
  rw [isMinimalCover_iff_sub_min_lt w d C h]
  have ⟨j, hjC⟩ := h
  have hle : C.inf' h w ≤ totalWeight w C := by
    have h1 := Finset.inf'_le w hjC
    have h2 : w j ≤ totalWeight w C := by
      simpa [totalWeight_singleton] using
        totalWeight_subset_le w (Finset.singleton_subset_iff.mpr hjC)
    omega
  omega

/-- The empty subset `∅` is a minimal cover for threshold `d` if and only if `d = 0`. -/
theorem isMinimalCover_empty_iff {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (d : ℕ) :
    IsMinimalCover w d (∅ : Finset ι) ↔ d = 0 := by
  rw [isMinimalCover_iff]
  simp

end ExtremalItemCharacterizations

/-! ### Section 2: Ordered First-Excluded and First-Selected Decompositions -/

section OrderedDecompositions

/-- Prefix of indices strictly below `i` in `Fin n`. -/
def prefixFin {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (· < i)

/-- Definitional unfolding lemma for `Optimization.prefixFin`. -/
lemma prefixFin_def {n : ℕ} (i : Fin n) :
    prefixFin i = Finset.univ.filter (· < i) := by
  unfold prefixFin
  rfl

/-- Membership characterization for `Optimization.prefixFin`. -/
@[simp, grind =]
lemma mem_prefixFin {n : ℕ} {i j : Fin n} : j ∈ prefixFin i ↔ j < i := by
  simp [prefixFin_def]

/-- `i` is not an element of `prefixFin i`. -/
lemma self_notMem_prefixFin {n : ℕ} (i : Fin n) : i ∉ prefixFin i := by
  simp

/-- Suffix of indices strictly above `i` in `Fin n`. -/
def suffixFin {n : ℕ} (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (i < ·)

/-- Definitional unfolding lemma for `Optimization.suffixFin`. -/
lemma suffixFin_def {n : ℕ} (i : Fin n) :
    suffixFin i = Finset.univ.filter (i < ·) := by
  unfold suffixFin
  rfl

/-- Membership characterization for `Optimization.suffixFin`. -/
@[simp, grind =]
lemma mem_suffixFin {n : ℕ} {i j : Fin n} : j ∈ suffixFin i ↔ i < j := by
  simp [suffixFin_def]

/-- `i` is not an element of `suffixFin i`. -/
lemma self_notMem_suffixFin {n : ℕ} (i : Fin n) : i ∉ suffixFin i := by
  simp

/-- `prefixFin i` and `suffixFin i` are disjoint for every `i : Fin n`. -/
@[simp]
lemma disjoint_prefixFin_suffixFin {n : ℕ} (i : Fin n) :
    Disjoint (prefixFin i) (suffixFin i) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [mem_prefixFin] at hj1
  rw [mem_suffixFin] at hj2
  exact absurd (lt_trans hj1 hj2) (lt_irrefl j)

/-- Disjoint trichotomy partition of `Finset.univ` around `i : Fin n`. -/
@[simp, grind =]
lemma insert_prefixFin_union_suffixFin {n : ℕ} (i : Fin n) :
    insert i (prefixFin i ∪ suffixFin i) = Finset.univ := by
  ext j
  simp only [Finset.mem_insert, Finset.mem_union, mem_prefixFin, mem_suffixFin, Finset.mem_univ,
    iff_true]
  rcases lt_trichotomy j i with h | rfl | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h)

/-- Trichotomy union form `prefixFin i ∪ insert i (suffixFin i) = Finset.univ`. -/
lemma prefixFin_union_insert_suffixFin {n : ℕ} (i : Fin n) :
    prefixFin i ∪ insert i (suffixFin i) = Finset.univ := by
  simp

/-- Disjointness of `prefixFin i` and any subset `S ⊆ suffixFin i`. -/
lemma disjoint_prefixFin_of_subset_suffixFin {n : ℕ} {i : Fin n} {S : Finset (Fin n)}
    (hS : S ⊆ suffixFin i) : Disjoint (prefixFin i) S :=
  (disjoint_prefixFin_suffixFin i).mono_right hS

/-- Total weight of all items strictly preceding `i` in `Fin n`. -/
def prefixWeight {n : ℕ} (w : Fin n → ℕ) (i : Fin n) : ℕ :=
  totalWeight w (prefixFin i)

/-- Definitional unfolding lemma for `Optimization.prefixWeight`. -/
lemma prefixWeight_def {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    prefixWeight w i = totalWeight w (prefixFin i) := by
  unfold prefixWeight
  rfl

private lemma sdiff_prefixFin_subset_insert_suffixFin {n : ℕ} {i : Fin n} {P : Finset (Fin n)}
    (hsub : prefixFin i ⊆ P) (hi : i ∉ P) :
    P \ prefixFin i = P ∩ suffixFin i := by
  ext j
  simp only [Finset.mem_sdiff, Finset.mem_inter, mem_prefixFin, mem_suffixFin]
  constructor
  · rintro ⟨hjP, hjlt⟩
    refine ⟨hjP, ?_⟩
    rcases lt_trichotomy j i with h | rfl | h
    · exact absurd h hjlt
    · exact absurd hjP hi
    · exact h
  · rintro ⟨hjP, hgt⟩
    exact ⟨hjP, not_lt.mpr (le_of_lt hgt)⟩

private lemma totalWeight_eq_prefixWeight_add_inter_suffix {n : ℕ} (w : Fin n → ℕ)
    {i : Fin n} {P : Finset (Fin n)} (hsub : prefixFin i ⊆ P) (hi : i ∉ P) :
    totalWeight w P = prefixWeight w i + totalWeight w (P ∩ suffixFin i) := by
  have hdisj : Disjoint (prefixFin i) (P ∩ suffixFin i) :=
    disjoint_prefixFin_of_subset_suffixFin Finset.inter_subset_right
  have hunion : prefixFin i ∪ (P ∩ suffixFin i) = P := by
    rw [← sdiff_prefixFin_subset_insert_suffixFin hsub hi, Finset.union_sdiff_of_subset hsub]
  conv_lhs => rw [← hunion]
  rw [totalWeight_union_disjoint w hdisj, prefixWeight_def]

/-- First-excluded decomposition of maximal packings for monotone weights on `Fin n`:
whenever `prefixFin i ⊆ P` and `i ∉ P`, `P` is a maximal packing for capacity `c` if and only if
the suffix weight places `prefixWeight w i + totalWeight w (P ∩ suffixFin i)` in the window
`(c - w i, c]` (in strict inequality form). -/
theorem isMaximalPacking_iff_firstExcluded {n : ℕ} {w : Fin n → ℕ} (hw : Monotone w)
    (c : ℕ) {P : Finset (Fin n)} {i : Fin n} (hsub : prefixFin i ⊆ P) (hi : i ∉ P) :
    IsMaximalPacking w c P ↔
      c < prefixWeight w i + w i + totalWeight w (P ∩ suffixFin i) ∧
        prefixWeight w i + totalWeight w (P ∩ suffixFin i) ≤ c := by
  have hwt := totalWeight_eq_prefixWeight_add_inter_suffix w hsub hi
  rw [isMaximalPacking_iff, hwt]
  constructor
  · rintro ⟨hle, hex⟩
    have hi_lt := hex i hi
    omega
  · rintro ⟨hlt, hle⟩
    refine ⟨hle, fun j hj ↦ ?_⟩
    have hnot : ¬ j < i := fun hjlt ↦ hj (hsub (mem_prefixFin.mpr hjlt))
    have hij : i ≤ j := le_of_not_gt hnot
    have hwij : w i ≤ w j := hw hij
    omega

/-- Two-sided residual capacity window characterization for a maximal packing whose first excluded
item is `i`, under `0 < w i` and `prefixWeight w i + w i ≤ c + 1`. -/
theorem isMaximalPacking_iff_firstExcluded_window {n : ℕ} {w : Fin n → ℕ} (hw : Monotone w)
    (c : ℕ) {P : Finset (Fin n)} {i : Fin n} (hsub : prefixFin i ⊆ P) (hi : i ∉ P)
    (hwi : 0 < w i) (hc : prefixWeight w i + w i ≤ c + 1) :
    IsMaximalPacking w c P ↔
      c + 1 - prefixWeight w i - w i ≤ totalWeight w (P ∩ suffixFin i) ∧
        totalWeight w (P ∩ suffixFin i) ≤ c - prefixWeight w i := by
  rw [isMaximalPacking_iff_firstExcluded hw c hsub hi]
  omega

/-- Every proper subset `P ≠ Finset.univ` of `Fin n` possesses a unique first excluded item `i`,
characterized by `i ∉ P` and `prefixFin i ⊆ P`. -/
theorem existsUnique_firstExcluded {n : ℕ} {P : Finset (Fin n)} (hP : P ≠ Finset.univ) :
    ∃! i : Fin n, i ∉ P ∧ prefixFin i ⊆ P := by
  have hne : (Finset.univ \ P).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hP (Finset.Subset.antisymm (Finset.subset_univ P) hemp)
  refine ⟨(Finset.univ \ P).min' hne, ?_, ?_⟩
  · have hmem := Finset.min'_mem (Finset.univ \ P) hne
    refine ⟨(Finset.mem_sdiff.mp hmem).2, fun j hj ↦ ?_⟩
    rw [mem_prefixFin] at hj
    by_contra hjP
    have hj' : j ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjP⟩
    exact absurd (Finset.min'_le _ j hj') (not_le_of_gt hj)
  · rintro j ⟨hjP, hjsub⟩
    have hjmem : j ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjP⟩
    refine le_antisymm ?_ (Finset.min'_le _ j hjmem)
    by_contra hlt
    rw [not_le] at hlt
    have hmin_mem : (Finset.univ \ P).min' hne ∈ P :=
      hjsub (mem_prefixFin.mpr hlt)
    exact (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2 hmin_mem

/-- Reconstruction of a maximal packing from any pivot index `i : Fin n` and any suffix subset
`S ⊆ suffixFin i` whose weight satisfies the two-sided residual window. -/
theorem isMaximalPacking_prefixFin_union {n : ℕ} {w : Fin n → ℕ} (hw : Monotone w)
    (c : ℕ) (i : Fin n) {S : Finset (Fin n)} (hS : S ⊆ suffixFin i)
    (hlt : c < prefixWeight w i + w i + totalWeight w S)
    (hle : prefixWeight w i + totalWeight w S ≤ c) :
    IsMaximalPacking w c (prefixFin i ∪ S) := by
  have hsub : prefixFin i ⊆ prefixFin i ∪ S := Finset.subset_union_left
  have hi : i ∉ prefixFin i ∪ S := by
    rw [Finset.mem_union, not_or]
    exact ⟨self_notMem_prefixFin i, fun h ↦ self_notMem_suffixFin i (hS h)⟩
  have hinter : (prefixFin i ∪ S) ∩ suffixFin i = S := by
    rw [Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp (disjoint_prefixFin_suffixFin i),
      Finset.empty_union, Finset.inter_eq_left.mpr hS]
  rw [isMaximalPacking_iff_firstExcluded hw c hsub hi, hinter]
  exact ⟨hlt, hle⟩

/-- Additive decomposition of `totalValue v (prefixFin i ∪ S)` for `S ⊆ suffixFin i`. -/
theorem totalValue_prefixFin_union {n : ℕ} {β : Type*} [AddCommMonoid β] (v : Fin n → β)
    (i : Fin n) {S : Finset (Fin n)} (hS : S ⊆ suffixFin i) :
    totalValue v (prefixFin i ∪ S) = totalValue v (prefixFin i) + totalValue v S :=
  totalValue_union_disjoint v (disjoint_prefixFin_of_subset_suffixFin hS)

/-- First-selected characterization of minimal covers for monotone weights on `Fin n`:
for `0 < d`, `i : Fin n`, and `S ⊆ suffixFin i`, the set `insert i S` is a minimal cover for `d`
if and only if `d ≤ w i + totalWeight w S` and `totalWeight w S + 1 ≤ d`. -/
theorem isMinimalCover_iff_firstSelected {n : ℕ} {w : Fin n → ℕ} (hw : Monotone w)
    {d : ℕ} (hd : 0 < d) (i : Fin n) {S : Finset (Fin n)} (hS : S ⊆ suffixFin i) :
    IsMinimalCover w d (insert i S) ↔
      d ≤ w i + totalWeight w S ∧ totalWeight w S + 1 ≤ d := by
  have hiS : i ∉ S := fun h ↦ self_notMem_suffixFin i (hS h)
  rw [isMinimalCover_iff, totalWeight_insert w hiS]
  constructor
  · rintro ⟨hcov, hmin⟩
    refine ⟨hcov, ?_⟩
    have hir := hmin i (Finset.mem_insert_self i S)
    rw [Finset.erase_insert hiS] at hir
    omega
  · rintro ⟨hcov, hSlt⟩
    refine ⟨hcov, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · rw [Finset.erase_insert hiS]
      omega
    · have hij : i < j := mem_suffixFin.mp (hS hjS)
      have hwij : w i ≤ w j := hw (le_of_lt hij)
      have hjmem : j ∈ insert i S := Finset.mem_insert_of_mem hjS
      rw [totalWeight_erase w hjmem, totalWeight_insert w hiS]
      have hjle : w j ≤ totalWeight w S := by
        simpa [totalWeight_singleton] using
          totalWeight_subset_le w (Finset.singleton_subset_iff.mpr hjS)
      omega

/-- When `d ≤ w i`, a first-selected minimal cover `insert i S` with `S ⊆ suffixFin i` for
monotone weights cannot include any tail item, i.e., `S = ∅`. -/
theorem isMinimalCover_iff_firstSelected_empty {n : ℕ} {w : Fin n → ℕ} (hw : Monotone w)
    {d : ℕ} (hd : 0 < d) {i : Fin n} (hdi : d ≤ w i)
    {S : Finset (Fin n)} (hS : S ⊆ suffixFin i) :
    IsMinimalCover w d (insert i S) ↔ S = ∅ := by
  rw [isMinimalCover_iff_firstSelected hw hd i hS]
  constructor
  · rintro ⟨_, hSlt⟩
    by_contra hne
    obtain ⟨j, hjS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hwij : w i ≤ w j := hw (le_of_lt (mem_suffixFin.mp (hS hjS)))
    have hjle : w j ≤ totalWeight w S := by
      simpa [totalWeight_singleton] using
        totalWeight_subset_le w (Finset.singleton_subset_iff.mpr hjS)
    omega
  · rintro rfl
    simp only [totalWeight_empty, add_zero, zero_add]
    exact ⟨hdi, hd⟩

/-- Two-sided residual threshold window for a first-selected minimal cover `insert i S` when
`0 < d` and `w i ≤ d`. -/
theorem isMinimalCover_iff_firstSelected_window {n : ℕ} {w : Fin n → ℕ} (hw : Monotone w)
    {d : ℕ} (hd : 0 < d) {i : Fin n} (hid : w i ≤ d) {S : Finset (Fin n)}
    (hS : S ⊆ suffixFin i) :
    IsMinimalCover w d (insert i S) ↔
      d - w i ≤ totalWeight w S ∧ totalWeight w S ≤ d - 1 := by
  rw [isMinimalCover_iff_firstSelected hw hd i hS]
  omega

/-- Every nonempty cover `C : Finset (Fin n)` has a unique minimum index `i ∈ C`, decomposing `C`
into `insert i (C ∩ suffixFin i)` with `i ∉ C ∩ suffixFin i`. -/
theorem existsUnique_firstSelected {n : ℕ} {C : Finset (Fin n)} (hC : C.Nonempty) :
    ∃! i : Fin n, i ∈ C ∧ (∀ j ∈ C, i ≤ j) ∧
      C = insert i (C ∩ suffixFin i) ∧ i ∉ C ∩ suffixFin i := by
  refine ⟨C.min' hC, ?_, ?_⟩
  · have hmin_mem : C.min' hC ∈ C := Finset.min'_mem C hC
    have hmin_le : ∀ j ∈ C, C.min' hC ≤ j := fun j hj ↦ Finset.min'_le C j hj
    refine ⟨hmin_mem, hmin_le, ?_, ?_⟩
    · ext j
      simp only [Finset.mem_insert, Finset.mem_inter, mem_suffixFin]
      constructor
      · intro hjC
        rcases eq_or_lt_of_le (hmin_le j hjC) with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨hjC, h⟩
      · rintro (rfl | ⟨hjC, _⟩)
        · exact hmin_mem
        · exact hjC
    · simp
  · rintro j ⟨hjC, hjle, _, _⟩
    exact le_antisymm (hjle _ (Finset.min'_mem C hC)) (Finset.min'_le C j hjC)

end OrderedDecompositions

/-! ### Section 3: Exact Filling by Unit-Weight Items -/

section ExactFilling

/-- If `P` is a maximal packing for capacity `c` and excludes an item `j` of unit weight
`w j = 1`, then `P` fills capacity `c` with equality `totalWeight w P = c`. -/
theorem totalWeight_eq_of_isMaximalPacking_of_excluded_unit {ι : Type*} (w : ι → ℕ)
    {c : ℕ} {P : Finset ι} (hP : IsMaximalPacking w c P) {j : ι} (hj : j ∉ P)
    (hwj : w j = 1) : totalWeight w P = c := by
  obtain ⟨hle, hex⟩ := (isMaximalPacking_iff w c P).mp hP
  have hlt := hex j hj
  omega

/-- If `C` is a minimal cover for threshold `d` and contains an item `j` of unit weight
`w j = 1`, then `C` achieves threshold `d` with equality `totalWeight w C = d`. -/
theorem totalWeight_eq_of_isMinimalCover_of_mem_unit {ι : Type*} [DecidableEq ι] (w : ι → ℕ)
    {d : ℕ} {C : Finset ι} (hC : IsMinimalCover w d C) {j : ι} (hj : j ∈ C)
    (hwj : w j = 1) : totalWeight w C = d := by
  obtain ⟨hd, hmin⟩ := (isMinimalCover_iff w d C).mp hC
  have hlt := hmin j hj
  rw [totalWeight_erase w hj, hwj] at hlt
  omega

end ExactFilling

/-! ### Section 4: Complementation Duality and Affine Gap Transfer -/

section ComplementationDuality

/-- Complementation duality: when `c ≤ totalWeight w Finset.univ` and
`d = totalWeight w Finset.univ - c`, the complement `Pᶜ` is a minimal cover for threshold `d` if
and only if `P` is a maximal packing for capacity `c`. -/
theorem isMinimalCover_compl_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ)
    {c d : ℕ} (hc : c ≤ totalWeight w Finset.univ) (hd : d = totalWeight w Finset.univ - c)
    (P : Finset ι) : IsMinimalCover w d Pᶜ ↔ IsMaximalPacking w c P := by
  have hpart := totalWeight_compl_add w P
  rw [isMinimalCover_iff, isMaximalPacking_iff]
  constructor
  · rintro ⟨hd_le, hmin⟩
    have hle : totalWeight w P ≤ c := by omega
    refine ⟨hle, fun j hjP ↦ ?_⟩
    have hjPc : j ∈ Pᶜ := Finset.mem_compl.mpr hjP
    have hlt := hmin j hjPc
    rw [totalWeight_erase w hjPc] at hlt
    have hwj : w j ≤ totalWeight w Pᶜ := by
      simpa [totalWeight_singleton] using
        totalWeight_subset_le w (Finset.singleton_subset_iff.mpr hjPc)
    omega
  · rintro ⟨hle, hex⟩
    have hd_le : d ≤ totalWeight w Pᶜ := by omega
    refine ⟨hd_le, fun j hjPc ↦ ?_⟩
    have hjP : j ∉ P := Finset.mem_compl.mp hjPc
    have hlt := hex j hjP
    rw [totalWeight_erase w hjPc]
    have hwj : w j ≤ totalWeight w Pᶜ := by
      simpa [totalWeight_singleton] using
        totalWeight_subset_le w (Finset.singleton_subset_iff.mpr hjPc)
    omega

/-- Dual complementation equivalence: when `d ≤ totalWeight w Finset.univ` and
`c = totalWeight w Finset.univ - d`, the complement `Cᶜ` is a maximal packing for capacity `c` if
and only if `C` is a minimal cover for threshold `d`. -/
theorem isMaximalPacking_compl_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℕ)
    {c d : ℕ} (hd : d ≤ totalWeight w Finset.univ) (hc : c = totalWeight w Finset.univ - d)
    (C : Finset ι) : IsMaximalPacking w c Cᶜ ↔ IsMinimalCover w d C := by
  have hc' : c ≤ totalWeight w Finset.univ := by omega
  have hd' : d = totalWeight w Finset.univ - c := by omega
  simpa [compl_compl] using (isMinimalCover_compl_iff w hc' hd' Cᶜ).symm

/-- Exact affine duality of real optimal objectives: for `c ≤ totalWeight w Finset.univ`,
`d = totalWeight w Finset.univ - c`, and positive item weights,
`optMaxMinCover w v d = totalValue v Finset.univ - optMinMaxPack w v c`. -/
theorem optMaxMinCover_eq_totalValue_sub_optMinMaxPack {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (v : ι → ℝ) {c d : ℕ}
    (hc : c ≤ totalWeight w Finset.univ) (hd : d = totalWeight w Finset.univ - c) :
    optMaxMinCover w v d = totalValue v Finset.univ - optMinMaxPack w v c := by
  have hdle : d ≤ totalWeight w Finset.univ := by omega
  obtain ⟨P, hP, hPopt⟩ := exists_isMaximalPacking_eq_optMinMaxPack w hw v c
  obtain ⟨C, hC, hCopt⟩ := exists_isMinimalCover_eq_optMaxMinCover w v d hdle
  have hPc : IsMinimalCover w d Pᶜ := (isMinimalCover_compl_iff w hc hd P).mpr hP
  have hCc : IsMaximalPacking w c Cᶜ :=
    (isMaximalPacking_compl_iff w hdle (by omega) C).mpr hC
  have h1 : totalValue v Finset.univ - totalValue v P ≤ optMaxMinCover w v d := by
    rw [← totalValue_compl v P]
    exact le_optMaxMinCover_of_isMinimalCover w v d hPc
  have h2 : optMinMaxPack w v c ≤ totalValue v Finset.univ - totalValue v C := by
    rw [← totalValue_compl v C]
    exact optMinMaxPack_le_of_isMaximalPacking w v c hCc
  linarith

/-- Exact affine duality of integer optimal objectives: for `c ≤ totalWeight w Finset.univ`,
`d = totalWeight w Finset.univ - c`, and positive item weights,
`optMaxMinCoverNat w v d = totalValue v Finset.univ - optMinMaxPackNat w v c`. -/
theorem optMaxMinCoverNat_eq_totalValue_sub_optMinMaxPackNat {ι : Type*} [Fintype ι]
    [DecidableEq ι] (w v : ι → ℕ) (hw : ∀ i, 0 < w i) {c d : ℕ}
    (hc : c ≤ totalWeight w Finset.univ) (hd : d = totalWeight w Finset.univ - c) :
    optMaxMinCoverNat w v d = totalValue v Finset.univ - optMinMaxPackNat w v c := by
  have hdle : d ≤ totalWeight w Finset.univ := by omega
  obtain ⟨P, hP, hPopt⟩ := exists_isMaximalPacking_eq_optMinMaxPackNat w v hw c
  obtain ⟨C, hC, hCopt⟩ := exists_isMinimalCover_eq_optMaxMinCoverNat w v d hdle
  have hPc : IsMinimalCover w d Pᶜ := (isMinimalCover_compl_iff w hc hd P).mpr hP
  have hCc : IsMaximalPacking w c Cᶜ :=
    (isMaximalPacking_compl_iff w hdle (by omega) C).mpr hC
  have h1 : totalValue v Pᶜ ≤ optMaxMinCoverNat w v d :=
    le_optMaxMinCoverNat_of_isMinimalCover w v d hPc
  have h2 : optMinMaxPackNat w v c ≤ totalValue v Cᶜ :=
    optMinMaxPackNat_le_of_isMaximalPacking w v c hCc
  have hPadd := totalValue_compl_add v P
  have hCadd := totalValue_compl_add v C
  omega

/-- Additive approximation error transfer under complementation: an `α`-approximate maximal
packing `P` for `(w, v, c)` yields a minimal cover `Pᶜ` for threshold
`d = totalWeight w Finset.univ - c` whose value is at least
`optMaxMinCover w v d - (α - 1) * optMinMaxPack w v c`. -/
theorem totalValue_compl_ge_of_isPackApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (v : ι → ℝ) {c d : ℕ}
    (hc : c ≤ totalWeight w Finset.univ) (hd : d = totalWeight w Finset.univ - c)
    {α : ℝ} {P : Finset ι} (hP : IsPackApprox w v c α P) :
    optMaxMinCover w v d - (α - 1) * optMinMaxPack w v c ≤ totalValue v Pᶜ := by
  rw [optMaxMinCover_eq_totalValue_sub_optMinMaxPack w hw v hc hd, totalValue_compl v P]
  have hle : totalValue v P ≤ α * optMinMaxPack w v c := (isPackApprox_iff _ _ _ _ _).mp hP |>.2
  linarith

/-- Lower bound transfer under complementation: if `optMinMaxPack w v c ≤ B`, then
`totalValue v Finset.univ - B ≤ optMaxMinCover w v d`. -/
theorem optMaxMinCover_ge_of_optMinMaxPack_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (v : ι → ℝ) {c d : ℕ}
    (hc : c ≤ totalWeight w Finset.univ) (hd : d = totalWeight w Finset.univ - c)
    {B : ℝ} (hB : optMinMaxPack w v c ≤ B) :
    totalValue v Finset.univ - B ≤ optMaxMinCover w v d := by
  rw [optMaxMinCover_eq_totalValue_sub_optMinMaxPack w hw v hc hd]
  linarith

/-- Upper bound transfer under complementation: if `B ≤ optMinMaxPack w v c`, then
`optMaxMinCover w v d ≤ totalValue v Finset.univ - B`. -/
theorem optMaxMinCover_le_of_optMinMaxPack_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (v : ι → ℝ) {c d : ℕ}
    (hc : c ≤ totalWeight w Finset.univ) (hd : d = totalWeight w Finset.univ - c)
    {B : ℝ} (hB : B ≤ optMinMaxPack w v c) :
    optMaxMinCover w v d ≤ totalValue v Finset.univ - B := by
  rw [optMaxMinCover_eq_totalValue_sub_optMinMaxPack w hw v hc hd]
  linarith

end ComplementationDuality

/-! ### Section 5: Concrete Four-Item Non-Vacuity Benchmark -/

section ConcreteWitness

/-- Non-vacuity benchmark on `Fin 4` with monotone weights `w = ![1, 2, 4, 5]` and complementary
capacity/threshold `c = d = 6`, verifying maximal packings `P₁ = {1, 2}`, `P₂ = {0, 2}` (with exact
filling of `P₁` by excluded unit-weight item `0 ∉ P₁` vs non-exactness for `P₂`) and their
complementary minimal covers `C₁ = {0, 3}`, `C₂ = {1, 3}`. -/
theorem structure_fourItem_witness :
    let w : Fin 4 → ℕ := ![1, 2, 4, 5]
    let P₁ : Finset (Fin 4) := {1, 2}
    let P₂ : Finset (Fin 4) := {0, 2}
    let C₁ : Finset (Fin 4) := {0, 3}
    let C₂ : Finset (Fin 4) := {1, 3}
    Monotone w ∧
    totalWeight w Finset.univ = 12 ∧
    IsMaximalPacking w 6 P₁ ∧
    IsMaximalPacking w 6 P₂ ∧
    IsMinimalCover w 6 C₁ ∧
    IsMinimalCover w 6 C₂ ∧
    P₁ᶜ = C₁ ∧
    P₂ᶜ = C₂ ∧
    totalWeight w P₁ = 6 ∧
    totalWeight w P₂ = 5 ∧
    totalWeight w C₁ = 6 ∧
    totalWeight w C₂ = 7 := by
  dsimp only
  have hwmono : Monotone (![1, 2, 4, 5] : Fin 4 → ℕ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  refine ⟨hwmono, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

end ConcreteWitness

end Optimization
