module

public import PaperLib.RepresentationTheory.Symmetric.Branching
public import TauCeti.RepresentationTheory.Symmetric.Four.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Decomposition
public import TauCeti.RepresentationTheory.Symmetric.Specht.SmallDegrees
public import TauCeti.RepresentationTheory.Symmetric.Standard

import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.Symmetric.Specht.Completeness
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow

/-!
# Minimal Faithful Representation Dimension of the Symmetric Group

This module proves that over any field $k$ of characteristic zero, the minimal dimension of a
faithful finite-dimensional representation of the symmetric group $S_n = \mathrm{Equiv.Perm}
(\mathrm{Fin}\,n)$ is $n - 1$ for every $n \in \mathbb{N}$ (where $0 - 1 = 0$ in $\mathbb{N}$).

The proof is completely elementary and (under standard Lean axioms):
1. Using Young's corner degree recurrence `TauCeti.finrank_spechtModule_eq_sum_corners`, we prove
   by induction on $n \ge 5$ that every nonlinear partition $\mu \vdash n$ (i.e., $\mu \ne (n)$ and
   $\mu \ne (1^n)$) satisfies $n - 1 \le \dim_{\mathbb{Q}} S^\mu$
   (`TauCeti.finrank_spechtModule_ge_pred`).
2. Identifying the character of the Young-symmetrizer left ideal $k[S_n] c_\mu$ with the scalar
   extension $k \otimes_{\mathbb{Q}} S^\mu$, we combine `Representation.youngSymmetrizerEquiv`
   and `Representation.finrank_eq_sum_finrank_spechtModule_mul_finrank_range` to deduce
   $n - 1 \le \dim_k V$ for every faithful finite-dimensional representation $\rho : S_n \to
   \mathrm{GL}(V)$ over any characteristic-zero field $k$
   (`TauCeti.pred_le_finrank_of_faithful_perm`).
   For $n = 4$, the exceptional two-dimensional Specht module $S^{(2,2)}$ factors through
   $S_4 / V_4 \simeq S_3$ (`TauCeti.symmetricGroupFourTwoDimensionalRepresentation`), so the double
   transposition $(0\,1)(2\,3) \in V_4$ acts trivially on $(4)$, $(1^4)$, and $(2, 2)$, forcing any
   faithful representation of $S_4$ to contain a three-dimensional constituent.
3. Tightness is witnessed by the zero representation for $n \le 1$, the sign representation for
   $n = 2$, and the standard representation `TauCeti.standardRepresentation k (Fin n)` for
   $n \ge 3$ (`TauCeti.exists_faithful_representation_perm_finrank_eq`,
   `TauCeti.isLeast_finrank_faithful_perm`).

## Main declarations

* `TauCeti.finrank_spechtModule_ge_pred`: for $n \ge 5$ and any partition $\mu \vdash n$ other than
  `(n)` and `(1^n)`, `n - 1 ≤ Module.finrank ℚ (spechtModule (R := ℚ) μ)`.
* `TauCeti.pred_le_finrank_of_faithful_perm`: any faithful finite-dimensional representation of
  $S_n$ over a characteristic-zero field $k$ has dimension at least $n - 1$.
* `TauCeti.exists_faithful_representation_perm_finrank_eq`: for every characteristic-zero field $k$
  and $n \in \mathbb{N}$, there exists a faithful representation of $S_n$ over $k$ of dimension
  $n - 1$.
* `TauCeti.isLeast_finrank_faithful_perm`: $n - 1$ is the exact minimum dimension of a faithful
  representation of $S_n$ over any characteristic-zero field $k$.
* `TauCeti.not_injective_symmetricGroupFourTwoDimensionalRepresentation`: sharpness witness for
  $n = 4$, showing that the irreducible $2$-dimensional representation of $S_4$ has dimension
  $2 < 4 - 1$ and is not faithful.
-/

public section

open Module YoungDiagram

/-! ### Young-Diagram Characterization of Linear vs. Nonlinear Partitions -/

namespace YoungDiagram

/-- A partition $\mu \vdash n$ equals $(n)$ if and only if its Young diagram has at most one
row. -/
theorem eq_indiscrete_iff_colLen_le_one {n : ℕ} (μ : n.Partition) :
    μ = Nat.Partition.indiscrete n ↔ (ofPartition μ).colLen 0 ≤ 1 := by
  refine ⟨fun h ↦ h ▸ colLen_ofPartition_indiscrete_le_one n, fun h ↦ ?_⟩
  rw [colLen_zero_ofPartition] at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  · have hpos : 0 < μ.parts.card := by
      by_contra h0
      have hemp : μ.parts = 0 := Multiset.card_eq_zero.mp (by omega)
      have hsum := μ.parts_sum
      rw [hemp, Multiset.sum_zero] at hsum
      omega
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (by omega : μ.parts.card = 1)
    have han : a = n := by
      have hsum := μ.parts_sum
      rw [ha, Multiset.sum_singleton] at hsum
      exact hsum
    exact Nat.Partition.ext <| by rw [ha, han, Nat.Partition.indiscrete_parts hn.ne']

/-- A partition $\mu \vdash n$ equals $(1^n)$ if and only if its Young diagram has at most one
column. -/
theorem eq_ones_iff_rowLen_le_one {n : ℕ} (μ : n.Partition) :
    μ = TauCeti.Nat.Partition.ones n ↔ (ofPartition μ).rowLen 0 ≤ 1 := by
  refine ⟨fun h ↦ h ▸ rowLen_ofPartition_ones_le_one n 0, fun h ↦ ?_⟩
  have hcol1 : (ofPartition μ).colLen 1 = 0 := by
    by_contra hne
    have hmem : (0, 1) ∈ ofPartition μ := mem_iff_lt_colLen.mpr (by omega)
    have hlt := mem_iff_lt_rowLen.mp hmem
    omega
  rw [colLen_ofPartition, Multiset.card_eq_zero, Multiset.filter_eq_nil] at hcol1
  have hall : ∀ x ∈ μ.parts, x = 1 := fun x hx ↦ by
    have hpos := μ.parts_pos hx
    have hle := hcol1 x hx
    omega
  have hrep : μ.parts = Multiset.replicate μ.parts.card 1 :=
    Multiset.eq_replicate.mpr ⟨rfl, hall⟩
  have hcard : μ.parts.card = n := by
    have hsum := μ.parts_sum
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    exact hsum
  exact Nat.Partition.ext <| by rw [hrep, hcard, TauCeti.Nat.Partition.ones_parts]

end YoungDiagram

/-! ### Combinatorial Lower Bound on Nonlinear Specht Dimensions -/

namespace TauCeti

private theorem nonlinear_iff_cells_mem {n : ℕ} {μ : n.Partition} :
    (μ ≠ Nat.Partition.indiscrete n ∧ μ ≠ Nat.Partition.ones n) ↔
      ((1, 0) ∈ ofPartition μ ∧ (0, 1) ∈ ofPartition μ) := by
  rw [ne_eq, eq_indiscrete_iff_colLen_le_one, ne_eq, eq_ones_iff_rowLen_le_one,
    mem_iff_lt_colLen, mem_iff_lt_rowLen]
  omega

/-- The rightmost cell of the bottom nonempty row of a nonempty Young diagram is a corner. -/
private theorem isCorner_bottom_row {D : YoungDiagram} (hD : 0 < D.colLen 0) :
    D.IsCorner (D.colLen 0 - 1, D.rowLen (D.colLen 0 - 1) - 1) := by
  have hmem0 : (D.colLen 0 - 1, 0) ∈ D := mem_iff_lt_colLen.mpr (by omega)
  have hrpos : 0 < D.rowLen (D.colLen 0 - 1) := mem_iff_lt_rowLen.mp hmem0
  refine (isCorner_def D _).mpr ⟨mem_iff_lt_rowLen.mpr (by omega), ?_, ?_⟩
  · rw [mem_iff_lt_rowLen]; dsimp only; omega
  · intro hbelow
    have h0 := D.up_left_mem le_rfl (Nat.zero_le _) hbelow
    have := mem_iff_lt_colLen.mp h0
    dsimp only at this
    omega

/-- The bottommost cell of the rightmost nonempty column of a nonempty Young diagram is a
corner. -/
private theorem isCorner_right_col {D : YoungDiagram} (hD : 0 < D.rowLen 0) :
    D.IsCorner (D.colLen (D.rowLen 0 - 1) - 1, D.rowLen 0 - 1) := by
  have hmem0 : (0, D.rowLen 0 - 1) ∈ D := mem_iff_lt_rowLen.mpr (by omega)
  have hcpos : 0 < D.colLen (D.rowLen 0 - 1) := mem_iff_lt_colLen.mp hmem0
  refine (isCorner_def D _).mpr ⟨mem_iff_lt_colLen.mpr (by omega), ?_, ?_⟩
  · intro hright
    have h0 := D.up_left_mem (Nat.zero_le _) le_rfl hright
    have := mem_iff_lt_rowLen.mp h0
    dsimp only at this
    omega
  · rw [mem_iff_lt_colLen]; dsimp only; omega

/-- If a Young diagram has at least `4` cells and contains both `(1, 0)` and `(0, 1)`, then
at least one of its bottom-row or rightmost-column corners leaves both `(1, 0)` and `(0, 1)`
present upon erasure. -/
private theorem exists_corner_erase_nonlinear {D : YoungDiagram} (hcard : 4 ≤ D.card)
    (h10 : (1, 0) ∈ D) (h01 : (0, 1) ∈ D) :
    ∃ c, D.IsCorner c ∧ (1, 0) ∈ D.erase c ∧ (0, 1) ∈ D.erase c := by
  have hcol : 2 ≤ D.colLen 0 := by have := mem_iff_lt_colLen.mp h10; omega
  have hrow : 2 ≤ D.rowLen 0 := by have := mem_iff_lt_rowLen.mp h01; omega
  set c_bot := (D.colLen 0 - 1, D.rowLen (D.colLen 0 - 1) - 1)
  set c_right := (D.colLen (D.rowLen 0 - 1) - 1, D.rowLen 0 - 1)
  have hbot : D.IsCorner c_bot := isCorner_bottom_row (by omega)
  have hright : D.IsCorner c_right := isCorner_right_col (by omega)
  by_cases hbot_ne : c_bot ≠ (1, 0)
  · refine ⟨c_bot, hbot, hbot.mem_erase_iff.mpr ⟨h10, hbot_ne.symm⟩,
      hbot.mem_erase_iff.mpr ⟨h01, fun h ↦ by
        have := congrArg Prod.fst h; simp [c_bot] at this; omega⟩⟩
  · by_cases hright_ne : c_right ≠ (0, 1)
    · refine ⟨c_right, hright,
        hright.mem_erase_iff.mpr ⟨h10, fun h ↦ by
          have := congrArg Prod.snd h; simp [c_right] at this; omega⟩,
        hright.mem_erase_iff.mpr ⟨h01, hright_ne.symm⟩⟩
    · push Not at hbot_ne hright_ne
      have hc0 : D.colLen 0 = 2 := by
        have := congrArg Prod.fst hbot_ne; dsimp [c_bot] at this; omega
      have hr1 : D.rowLen 1 = 1 := by
        have h1 := hbot.rowLen_eq_snd_add_one
        rw [hbot_ne] at h1; exact h1
      have hr0 : D.rowLen 0 = 2 := by
        have := congrArg Prod.snd hright_ne; dsimp [c_right] at this; omega
      have hsub : D.cells ⊆ {(0, 0), (0, 1), (1, 0)} := by
        rintro ⟨i, j⟩ hx
        have hxi : i < 2 := by
          have := mem_iff_lt_colLen.mp (D.up_left_mem le_rfl (Nat.zero_le j) hx); omega
        have hxj : j < D.rowLen i := mem_iff_lt_rowLen.mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        interval_cases i <;> omega
      have hle := Finset.card_le_card hsub
      have h3 : ({((0 : ℕ), (0 : ℕ)), (0, 1), (1, 0)} : Finset (ℕ × ℕ)).card ≤ 3 := by decide
      change D.card ≤ _ at hle
      omega

/-- A nonempty Young diagram whose bottom-row and rightmost-column corners coincide is a rectangle
of dimensions `D.colLen 0 × D.rowLen 0`. -/
private theorem mem_iff_of_corners_card_le_one {D : YoungDiagram} (hcol : 0 < D.colLen 0)
    (hrow : 0 < D.rowLen 0) (hcard1 : D.corners.card ≤ 1) (x : ℕ × ℕ) :
    x ∈ D ↔ x.1 < D.colLen 0 ∧ x.2 < D.rowLen 0 := by
  have hbot : D.IsCorner (D.colLen 0 - 1, D.rowLen (D.colLen 0 - 1) - 1) :=
    isCorner_bottom_row hcol
  have hright : D.IsCorner (D.colLen (D.rowLen 0 - 1) - 1, D.rowLen 0 - 1) :=
    isCorner_right_col hrow
  have heq : (D.colLen 0 - 1, D.rowLen (D.colLen 0 - 1) - 1) =
      (D.colLen (D.rowLen 0 - 1) - 1, D.rowLen 0 - 1) :=
    Finset.card_le_one.mp hcard1 _ (mem_corners.mpr hbot) _ (mem_corners.mpr hright)
  have hcorner : (D.colLen 0 - 1, D.rowLen 0 - 1) ∈ D := by
    have hmem := hbot.mem
    have hsnd := congrArg Prod.snd heq
    dsimp only at hsnd
    rwa [hsnd] at hmem
  refine ⟨fun hx ↦ ⟨mem_iff_lt_colLen.mp (D.up_left_mem le_rfl (Nat.zero_le x.2) hx),
    mem_iff_lt_rowLen.mp (D.up_left_mem (Nat.zero_le x.1) le_rfl hx)⟩,
    fun ⟨hi, hj⟩ ↦ D.up_left_mem (by omega) (by omega) hcorner⟩

/-- A rectangular Young diagram of dimensions `a × b` has cardinality `a * b`. -/
private theorem card_eq_mul_of_mem_iff_rect {D : YoungDiagram} {a b : ℕ}
    (hrect : ∀ x, x ∈ D ↔ x.1 < a ∧ x.2 < b) : D.card = a * b := by
  have hcells : D.cells = Finset.range a ×ˢ Finset.range b := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_product, Finset.mem_range, hrect]
  rw [YoungDiagram.card, hcells, Finset.card_product, Finset.card_range, Finset.card_range]

/-- Base case `n = 5` of the nonlinear Specht dimension lower bound. -/
private theorem finrank_spechtModule_ge_four_of_five {μ : Nat.Partition 5}
    (h1 : μ ≠ Nat.Partition.indiscrete 5) (h2 : μ ≠ Nat.Partition.ones 5) :
    4 ≤ Module.finrank ℚ (spechtModule (R := ℚ) μ) := by
  have hne5 : μ.parts.sort (· ≥ ·) ≠ [5] := fun h ↦ h1 <| Nat.Partition.sort_parts_injective <| by
    dsimp only
    rw [h, Nat.Partition.indiscrete_parts (by omega : (5 : ℕ) ≠ 0), Multiset.sort_singleton]
  have hne1 : μ.parts.sort (· ≥ ·) ≠ [1, 1, 1, 1, 1] := fun h ↦
    h2 <| Nat.Partition.ext <| by
      have hcoe : μ.parts = ([1, 1, 1, 1, 1] : List ℕ) := by
        rw [← Multiset.sort_eq μ.parts (· ≥ ·), h]
      rw [hcoe, Nat.Partition.ones_parts]
      rfl
  rw [Nat.Partition.finrank_spechtModule_five]
  rcases μ.sort_parts_five with h | h | h | h | h | h | h
  · exact absurd h hne5
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · exact absurd h hne1

/-- For `n = 5`, if `μ` has sorted parts `[3, 2]` or `[2, 2, 1]` then `dim S^μ = 5`. -/
private theorem finrank_spechtModule_five_of_two_corners {μ : Nat.Partition 5}
    (hrow : (ofPartition μ).rowLen 0 ≤ 3) (hcol : (ofPartition μ).colLen 0 ≤ 3) :
    5 ≤ Module.finrank ℚ (spechtModule (R := ℚ) μ) := by
  rw [rowLen_ofPartition] at hrow
  rw [colLen_zero_ofPartition, ← Multiset.length_sort (· ≥ ·)] at hcol
  rw [Nat.Partition.finrank_spechtModule_five]
  rcases μ.sort_parts_five with h | h | h | h | h | h | h <;> simp [h] at hrow hcol ⊢

/-- Distinct corners of a Young diagram yield distinct partitions upon erasure. -/
private theorem erasePartition_ne_of_ne {n : ℕ} {μ : (n + 1).Partition} {c d : ℕ × ℕ}
    (hc : (ofPartition μ).IsCorner c) (hd : (ofPartition μ).IsCorner d) (hne : c ≠ d) :
    hc.erasePartition ≠ hd.erasePartition := by
  intro heq
  have hmem : c ∈ ofPartition hd.erasePartition := by
    rw [ofPartition_erasePartition, hd.mem_erase_iff]; exact ⟨hc.mem, hne⟩
  rw [← heq, ofPartition_erasePartition] at hmem
  exact notMem_erase hmem

/-- Erasing a corner produces a lower partition in the Young lattice, so its Specht dimension is
bounded above by `dim S^μ`. -/
private theorem finrank_spechtModule_erasePartition_le {n : ℕ} {μ : (n + 1).Partition} {c : ℕ × ℕ}
    (hc : (ofPartition μ).IsCorner c) :
    Module.finrank ℚ (spechtModule (R := ℚ) hc.erasePartition) ≤
      Module.finrank ℚ (spechtModule (R := ℚ) μ) := by
  rw [finrank_spechtModule_eq_sum_le μ]
  refine Finset.single_le_sum (f := fun ν : n.Partition ↦
      Module.finrank ℚ (spechtModule (R := ℚ) ν)) (fun _ _ ↦ Nat.zero_le _) ?_
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, ofPartition_erasePartition hc ▸ erase_le _ _⟩

/-- Two distinct corners of `μ ⊢ n + 1` contribute their combined Specht dimensions to `dim S^μ`. -/
private theorem finrank_spechtModule_erasePartition_add_le {n : ℕ} {μ : (n + 1).Partition}
    {c d : ℕ × ℕ} (hc : (ofPartition μ).IsCorner c) (hd : (ofPartition μ).IsCorner d)
    (hne : c ≠ d) :
    Module.finrank ℚ (spechtModule (R := ℚ) hc.erasePartition) +
        Module.finrank ℚ (spechtModule (R := ℚ) hd.erasePartition) ≤
      Module.finrank ℚ (spechtModule (R := ℚ) μ) := by
  rw [finrank_spechtModule_eq_sum_le μ]
  have hsub : ({hc.erasePartition, hd.erasePartition} : Finset n.Partition) ⊆
      Finset.univ.filter fun ν : n.Partition ↦ ofPartition ν ≤ ofPartition μ := by
    intro ν hν
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hν with rfl | hν'
    · exact ofPartition_erasePartition hc ▸ erase_le _ _
    · rw [Finset.mem_singleton.mp hν']; exact ofPartition_erasePartition hd ▸ erase_le _ _
  calc _ = ∑ ν ∈ ({hc.erasePartition, hd.erasePartition} : Finset n.Partition),
        Module.finrank ℚ (spechtModule (R := ℚ) ν) := by
          rw [Finset.sum_pair (erasePartition_ne_of_ne hc hd hne)]
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

/-- Strong-induction step for the nonlinear Specht dimension lower bound. -/
private theorem finrank_spechtModule_ge_pred_aux :
    ∀ n : ℕ, 5 ≤ n → ∀ μ : n.Partition,
      μ ≠ Nat.Partition.indiscrete n → μ ≠ Nat.Partition.ones n →
      n - 1 ≤ Module.finrank ℚ (spechtModule (R := ℚ) μ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro hm μ h1 h2
    rcases eq_or_lt_of_le hm with rfl | hgt
    · exact finrank_spechtModule_ge_four_of_five h1 h2
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn5 : 5 ≤ n := by omega
    obtain ⟨h10, h01⟩ := nonlinear_iff_cells_mem.mp ⟨h1, h2⟩
    have hDcard : (ofPartition μ).card = n + 1 := card_ofPartition μ
    by_cases hcards : 2 ≤ (ofPartition μ).corners.card
    · -- At least two corners: delete one keeping nonlinearity, and add `≥ 1` from another corner.
      obtain ⟨c, hc, hc10, hc01⟩ := exists_corner_erase_nonlinear (by omega) h10 h01
      obtain ⟨d, hd, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (ofPartition μ).corners.card) c
      have hpair := finrank_spechtModule_erasePartition_add_le hc (mem_corners.mp hd) hne.symm
      have hnl : hc.erasePartition ≠ Nat.Partition.indiscrete n ∧
          hc.erasePartition ≠ Nat.Partition.ones n :=
        nonlinear_iff_cells_mem.mpr (by rw [ofPartition_erasePartition]; exact ⟨hc10, hc01⟩)
      have hih := ih n (by omega) hn5 hc.erasePartition hnl.1 hnl.2
      have hpos := finrank_spechtModule_pos (R := ℚ) (mem_corners.mp hd).erasePartition
      omega
    · -- Unique corner: `ofPartition μ` is an `a × b` rectangle with `a, b ≥ 2`, `a * b = n + 1`.
      have hcard1 : (ofPartition μ).corners.card ≤ 1 := by omega
      have ha2 : 2 ≤ (ofPartition μ).colLen 0 := by have := mem_iff_lt_colLen.mp h10; omega
      have hb2 : 2 ≤ (ofPartition μ).rowLen 0 := by have := mem_iff_lt_rowLen.mp h01; omega
      set a := (ofPartition μ).colLen 0
      set b := (ofPartition μ).rowLen 0
      have hrect : ∀ x, x ∈ ofPartition μ ↔ x.1 < a ∧ x.2 < b :=
        mem_iff_of_corners_card_le_one (by omega) (by omega) hcard1
      have hab : a * b = n + 1 := by rw [← hDcard, card_eq_mul_of_mem_iff_rect hrect]
      have hc : (ofPartition μ).IsCorner (a - 1, b - 1) := by
        refine (isCorner_def _ _).mpr ⟨(hrect _).mpr ⟨by omega, by omega⟩, ?_, ?_⟩
        · rw [hrect]; omega
        · rw [hrect]; omega
      set ν := hc.erasePartition
      have hle_nu : Module.finrank ℚ (spechtModule (R := ℚ) ν) ≤
          Module.finrank ℚ (spechtModule (R := ℚ) μ) :=
        finrank_spechtModule_erasePartition_le hc
      rcases eq_or_lt_of_le hn5 with rfl | hn6
      · -- `n + 1 = 6`: `a * b = 6` with `a, b ≥ 2`, so `a ≤ 3` and `b ≤ 3`, hence `dim S^ν ≥ 5`.
        have ha3 : a ≤ 3 := by
          have : a * 2 ≤ a * b := Nat.mul_le_mul_left a hb2
          omega
        have hb3 : b ≤ 3 := by
          have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
          omega
        have hνrow : (ofPartition ν).rowLen 0 ≤ 3 := by
          rw [ofPartition_erasePartition, hc.rowLen_erase]
          split_ifs <;> omega
        have hνcol : (ofPartition ν).colLen 0 ≤ 3 := by
          rw [ofPartition_erasePartition, hc.colLen_erase]
          split_ifs <;> omega
        have h5 := finrank_spechtModule_five_of_two_corners hνrow hνcol
        omega
      · -- `n ≥ 6` (`a * b = n + 1 ≥ 7`): deleting `(a-1, b-1)` leaves two corners whose
        -- erasures are both nonlinear of size `n - 1 ≥ 5`.
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have hk5 : 5 ≤ k := by omega
        have hmem_nu : ∀ x, x ∈ ofPartition ν ↔ (x.1 < a ∧ x.2 < b) ∧ x ≠ (a - 1, b - 1) := by
          intro x; rw [ofPartition_erasePartition, hc.mem_erase_iff, hrect]
        have hc1 : (ofPartition ν).IsCorner (a - 2, b - 1) := by
          refine (isCorner_def _ _).mpr ⟨(hmem_nu _).mpr ⟨⟨by omega, by omega⟩,
            fun h ↦ by have := congrArg Prod.fst h; omega⟩, ?_, ?_⟩
          · rw [hmem_nu]; omega
          · rw [hmem_nu]; intro ⟨_, hne⟩; exact hne (Prod.ext (by omega) rfl)
        have hc2 : (ofPartition ν).IsCorner (a - 1, b - 2) := by
          refine (isCorner_def _ _).mpr ⟨(hmem_nu _).mpr ⟨⟨by omega, by omega⟩,
            fun h ↦ by have := congrArg Prod.snd h; omega⟩, ?_, ?_⟩
          · rw [hmem_nu]; intro ⟨_, hne⟩; exact hne (Prod.ext rfl (by omega))
          · rw [hmem_nu]; omega
        have hnot22 : ¬ (a = 2 ∧ b = 2) := by
          rintro ⟨ha, hb⟩; rw [ha, hb] at hab; omega
        have hnl1 : hc1.erasePartition ≠ Nat.Partition.indiscrete k ∧
            hc1.erasePartition ≠ Nat.Partition.ones k := by
          refine nonlinear_iff_cells_mem.mpr ?_
          rw [ofPartition_erasePartition, hc1.mem_erase_iff, hc1.mem_erase_iff, hmem_nu, hmem_nu]
          refine ⟨⟨⟨⟨by omega, by omega⟩, fun h ↦ ?_⟩, fun h ↦ ?_⟩,
            ⟨⟨⟨by omega, by omega⟩, fun h ↦ ?_⟩, fun h ↦ ?_⟩⟩
          · have := congrArg Prod.snd h; omega
          · have := congrArg Prod.snd h; omega
          · have := congrArg Prod.fst h; omega
          · exact hnot22 ⟨by have := congrArg Prod.fst h; omega,
              by have := congrArg Prod.snd h; omega⟩
        have hnl2 : hc2.erasePartition ≠ Nat.Partition.indiscrete k ∧
            hc2.erasePartition ≠ Nat.Partition.ones k := by
          refine nonlinear_iff_cells_mem.mpr ?_
          rw [ofPartition_erasePartition, hc2.mem_erase_iff, hc2.mem_erase_iff, hmem_nu, hmem_nu]
          refine ⟨⟨⟨⟨by omega, by omega⟩, fun h ↦ ?_⟩, fun h ↦ ?_⟩,
            ⟨⟨⟨by omega, by omega⟩, fun h ↦ ?_⟩, fun h ↦ ?_⟩⟩
          · have := congrArg Prod.snd h; omega
          · exact hnot22 ⟨by have := congrArg Prod.fst h; omega,
              by have := congrArg Prod.snd h; omega⟩
          · have := congrArg Prod.fst h; omega
          · have := congrArg Prod.fst h; omega
        have hih1 := ih k (by omega) hk5 hc1.erasePartition hnl1.1 hnl1.2
        have hih2 := ih k (by omega) hk5 hc2.erasePartition hnl2.1 hnl2.2
        have hne12 : ((a - 2, b - 1) : ℕ × ℕ) ≠ (a - 1, b - 2) := fun h ↦ by
          have := congrArg Prod.fst h; omega
        have hpair := finrank_spechtModule_erasePartition_add_le hc1 hc2 hne12
        omega

/-- **Rasala–James Specht dimension lower bound**: for every $n \ge 5$ and every nonlinear
partition $\mu \vdash n$ (i.e., $\mu \ne (n)$ and $\mu \ne (1^n)$), the Specht module $S^\mu$ has
dimension at least $n - 1$. -/
theorem finrank_spechtModule_ge_pred {n : ℕ} (hn : 5 ≤ n) {μ : Nat.Partition n}
    (h1 : μ ≠ Nat.Partition.indiscrete n) (h2 : μ ≠ Nat.Partition.ones n) :
    n - 1 ≤ Module.finrank ℚ (spechtModule (R := ℚ) μ) :=
  finrank_spechtModule_ge_pred_aux n hn μ h1 h2

/-! ### Young-Symmetrizer Ideals, Character Comparison, and the $S_4$ Exceptional Kernel -/

/-- **Character of the Young-symmetrizer left ideal**: over any characteristic-zero field $k$,
left multiplication of $S_n$ on $k[S_n] c_\mu$ has character equal to the integer Specht character
$\chi^\mu$ cast into $k$. -/
theorem character_ofModule'_span_youngSymmetrizer {k : Type*} [Field k] [CharZero k] {n : ℕ}
    (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    (Representation.ofModule' (k := k) (G := Equiv.Perm (Fin n))
      (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin n))))).character
        σ = (spechtChar μ σ : k) := by
  have hfℚ : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
  have hnℚ : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hκ : algebraMap ℚ k ((n.factorial : ℚ) / Module.finrank ℚ (spechtModule (R := ℚ) μ)) ≠ 0 :=
    (map_ne_zero (algebraMap ℚ k)).mpr (div_ne_zero hnℚ hfℚ)
  have hmul := Representation.mul_char_ofModule'_span_singleton (μ.youngSymmetrizer_mul_self k) σ
  set e : Equiv.Perm (Fin (ofPartition μ).card) ≃* Equiv.Perm (Fin n) :=
    (finCongr (card_ofPartition μ)).permCongrHom
  set t := (StandardYoungTableau.rowSuperstandard (ofPartition μ)).toTableau
  have hsum_k : ∑ τ : Equiv.Perm (Fin n), (μ.youngSymmetrizer k).coeff (τ⁻¹ * σ⁻¹ * τ) =
      algebraMap ℚ k (∑ ρ : Equiv.Perm (Fin (ofPartition μ).card),
        (YoungTableau.youngSymmetrizer (R := ℚ) t).coeff (ρ⁻¹ * (e.symm σ)⁻¹ * ρ)) := by
    rw [map_sum]
    refine Fintype.sum_equiv e.symm.toEquiv _ _ fun τ ↦ ?_
    have harg : e.symm (τ⁻¹ * σ⁻¹ * τ) = (e.symm τ)⁻¹ * (e.symm σ)⁻¹ * e.symm τ := by
      simp [map_mul, map_inv]
    rw [Nat.Partition.youngSymmetrizer_def, MonoidAlgebra.coeff_domCongr, harg,
      YoungTableau.youngSymmetrizerOver_coeff]
    rfl
  -- Conjugacy of a permutation with its inverse over `ℚ`.
  obtain ⟨u, hu⟩ := isConj_iff.mp
    (Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv (e.symm σ)).symm)
  have hsum_conj : ∑ ρ : Equiv.Perm (Fin (ofPartition μ).card),
        (YoungTableau.youngSymmetrizer (R := ℚ) t).coeff (ρ⁻¹ * (e.symm σ)⁻¹ * ρ) =
      ∑ ρ : Equiv.Perm (Fin (ofPartition μ).card),
        (YoungTableau.youngSymmetrizer (R := ℚ) t).coeff (ρ * e.symm σ * ρ⁻¹) :=
    Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulRight u)) _ _ fun ρ ↦ by
      simp [← hu, mul_assoc]
  have hfac := YoungTableau.factorial_mul_char_spechtSubrepresentation t (e.symm σ)
  have hcard : ((ofPartition μ).card.factorial : ℚ) = n.factorial := by rw [card_ofPartition]
  have hspecht : (spechtSubrepresentation (R := ℚ) (ofPartition μ)).toRepresentation.character
      (e.symm σ) = (spechtChar μ σ : ℚ) := by
    rw [spechtChar_cast, character_spechtModule_apply]; rfl
  have hfin : (Module.finrank ℚ (spechtSubrepresentation (R := ℚ) (ofPartition μ)).toSubmodule : ℚ)
      = Module.finrank ℚ (spechtModule (R := ℚ) μ) := rfl
  have hsum_val : ∑ ρ : Equiv.Perm (Fin (ofPartition μ).card),
      (YoungTableau.youngSymmetrizer (R := ℚ) t).coeff (ρ * e.symm σ * ρ⁻¹) =
      ((n.factorial : ℚ) / Module.finrank ℚ (spechtModule (R := ℚ) μ)) * (spechtChar μ σ : ℚ) := by
    rw [hcard, hspecht, hfin] at hfac
    field_simp
    linarith
  rw [hsum_k, hsum_conj, hsum_val, map_mul, map_intCast] at hmul
  exact mul_left_cancel₀ hκ hmul

/-- Over any characteristic-zero field `k`, the left ideal `k[S_n] c_μ` is equivalent as an
`S_n`-representation to `spechtModuleBaseChange k μ`. -/
private theorem nonempty_equiv_ofModule'_span_youngSymmetrizer_spechtModuleBaseChange
    {k : Type*} [Field k] [CharZero k] {n : ℕ} (μ : n.Partition) :
    Nonempty ((Representation.ofModule' (k := k) (G := Equiv.Perm (Fin n))
      (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin n))))).Equiv
      (spechtModuleBaseChange k μ).ρ) := by
  have : FiniteDimensional k (Ideal.span {μ.youngSymmetrizer k} :
      Ideal (MonoidAlgebra k (Equiv.Perm (Fin n)))) :=
    Module.finite_of_finrank_pos (by
      rw [Nat.Partition.finrank_span_youngSymmetrizer]; exact finrank_spechtModule_pos μ)
  refine Representation.nonempty_equiv_of_character_eq _ _ (funext fun σ ↦ ?_)
  rw [character_ofModule'_span_youngSymmetrizer, ← character_spechtModuleBaseChange k μ σ]
  rfl

/-- If `σ` acts as the identity on `spechtModule (R := ℚ) μ`, then it also acts as the identity
on the Young-symmetrizer left ideal `k[S_n] c_μ` over any characteristic-zero field `k`. -/
private theorem ofModule'_span_youngSymmetrizer_eq_one_of_spechtModule_eq_one
    {k : Type*} [Field k] [CharZero k] {n : ℕ} {μ : n.Partition} {σ : Equiv.Perm (Fin n)}
    (hσ : (spechtModule (R := ℚ) μ).ρ σ = 1) :
    Representation.ofModule' (k := k) (G := Equiv.Perm (Fin n))
      (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin n)))) σ = 1 := by
  obtain ⟨e⟩ := nonempty_equiv_ofModule'_span_youngSymmetrizer_spechtModuleBaseChange (k := k) μ
  have hbc : (spechtModuleBaseChange k μ).ρ σ = 1 := by
    rw [spechtModuleBaseChange_def]
    exact (Representation.baseChange_apply (spechtModule (R := ℚ) μ).ρ σ).trans <| by
      rw [hσ]; exact LinearMap.baseChange_one ℚ _
  refine LinearMap.ext fun x ↦ e.toLinearEquiv.injective ?_
  have hcomm := LinearMap.congr_fun (e.isIntertwining' σ) x
  change e.toLinearEquiv _ = (spechtModuleBaseChange k μ).ρ σ (e.toLinearEquiv x) at hcomm
  rw [hcomm, hbc, one_apply_eq_self, one_apply_eq_self]

/-- The double transposition `(0 1)(2 3) ∈ S₄` is nontrivial and even. -/
private def s4DoubleSwap : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 1 * Equiv.swap 2 3

private theorem s4DoubleSwap_ne_one : s4DoubleSwap ≠ 1 := by
  decide

private theorem sign_s4DoubleSwap : Equiv.Perm.sign s4DoubleSwap = 1 := by
  decide

/-- **Sharpness witness for $n = 4$**: the two-dimensional representation
`TauCeti.symmetricGroupFourTwoDimensionalRepresentation k` of $S_4$ over any characteristic-zero
field $k$ is irreducible of dimension $2 < 4 - 1$, yet is not faithful because the nontrivial
double transposition $(0\,1)(2\,3)$ lies in its kernel. -/
theorem not_injective_symmetricGroupFourTwoDimensionalRepresentation (k : Type*) [Field k]
    [CharZero k] :
    (symmetricGroupFourTwoDimensionalRepresentation k).IsIrreducible ∧
      Module.finrank k (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule =
        2 ∧
      ¬ Function.Injective (symmetricGroupFourTwoDimensionalRepresentation k) := by
  refine ⟨isIrreducible_symmetricGroupFourTwoDimensionalRepresentation (by norm_num),
    by rw [finrank_augmentationSubrepresentation, Fintype.card_fin], fun hinj ↦ ?_⟩
  have hker : s4DoubleSwap ∈ (symmetricGroupFourTwoDimensionalRepresentation k).ker := by
    rw [ker_symmetricGroupFourTwoDimensionalRepresentation, MonoidHom.mem_ker]
    exact symmetricGroupFourMatchingHom_swap_zero_one_mul_swap_two_three
  exact s4DoubleSwap_ne_one (hinj (by simpa [MonoidHom.mem_ker] using hker))

/-- The two-dimensional Specht module $S^{(2,2)}$ of $S_4$ fixes the double transposition
$(0\,1)(2\,3)$. -/
private theorem spechtModule_two_two_s4DoubleSwap {μ : Nat.Partition 4}
    (hμ : μ.parts.sort (· ≥ ·) = [2, 2]) :
    (spechtModule (R := ℚ) μ).ρ s4DoubleSwap = 1 := by
  have hirr : (symmetricGroupFourTwoDimensionalRepresentation ℚ).IsIrreducible :=
    isIrreducible_symmetricGroupFourTwoDimensionalRepresentation (by norm_num)
  obtain ⟨ν, ⟨e⟩, -⟩ :=
    existsUnique_nonempty_equiv_spechtModule (symmetricGroupFourTwoDimensionalRepresentation ℚ)
  have hdim : Module.finrank ℚ (spechtModule (R := ℚ) ν) = 2 := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_augmentationSubrepresentation, Fintype.card_fin]
  have hν_sort : ν.parts.sort (· ≥ ·) = [2, 2] := by
    have h4 := Nat.Partition.finrank_spechtModule_four ν
    rw [hdim] at h4
    rcases ν.sort_parts_four with h | h | h | h | h <;> simp [h] at h4 ⊢
  have hμν : μ = ν := Nat.Partition.sort_parts_injective (hμ.trans hν_sort.symm)
  subst hμν
  have hE1 : symmetricGroupFourTwoDimensionalRepresentation ℚ s4DoubleSwap = 1 := by
    rw [symmetricGroupFourTwoDimensionalRepresentation_apply, s4DoubleSwap,
      symmetricGroupFourMatchingHom_swap_zero_one_mul_swap_two_three, map_one]
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
  have hcomm := LinearMap.congr_fun (e.isIntertwining' s4DoubleSwap) y
  change e.toLinearEquiv (symmetricGroupFourTwoDimensionalRepresentation ℚ s4DoubleSwap y) =
    (spechtModule (R := ℚ) μ).ρ s4DoubleSwap (e.toLinearEquiv y) at hcomm
  rw [← hcomm, hE1, one_apply_eq_self, one_apply_eq_self]

/-- If a permutation `σ ∈ S_n` acts as `1` on `k[S_n] c_μ` for every partition `μ` whose
Young-symmetrizer image `c_μ V` is nonzero, then `ρ σ = 1`. -/
private theorem eq_one_of_forall_range_ne_bot {k : Type*} [Field k] [CharZero k] {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {n : ℕ}
    (ρ : Representation k (Equiv.Perm (Fin n)) V) {σ : Equiv.Perm (Fin n)}
    (hact : ∀ μ : n.Partition,
      LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k)) ≠ ⊥ →
      Representation.ofModule' (k := k) (G := Equiv.Perm (Fin n))
        (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin n)))) σ = 1) :
    ρ σ = 1 := by
  have hfix : ∀ x : DirectSum n.Partition fun μ : n.Partition ↦
      TensorProduct k
        (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin n))))
        (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))),
      (Representation.directSum fun μ : n.Partition ↦
        (Representation.ofModule' (k := k) (G := Equiv.Perm (Fin n))
          (Ideal.span {μ.youngSymmetrizer k} : Ideal (MonoidAlgebra k (Equiv.Perm (Fin n))))).tprod
        (Representation.trivial k (Equiv.Perm (Fin n))
          (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))))) σ x = x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact map_zero _
    | of μ z =>
      rw [Representation.directSum_apply, ← DirectSum.lof_eq_of k, DirectSum.lmap_lof]
      congr 1
      by_cases hbot : LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k)) = ⊥
      · have hsub : Subsingleton (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) := by
          rw [hbot]; infer_instance
        have hz : z = 0 := by
          induction z using TensorProduct.inductionOn with
          | tmul a w => rw [Subsingleton.elim w 0, TensorProduct.tmul_zero]
          | add u v hu hv => rw [hu, hv, add_zero]
        rw [hz, map_zero]
      · have htriv : Representation.trivial k (Equiv.Perm (Fin n))
            (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) σ = LinearMap.id :=
          LinearMap.ext fun _ ↦ rfl
        rw [Representation.tprod_apply, hact μ hbot, htriv, Module.End.one_eq_id,
          TensorProduct.map_id, LinearMap.id_apply]
    | add x y hx hy => rw [map_add, hx, hy]
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨x, rfl⟩ := ρ.youngSymmetrizerEval_surjective v
  have hcomp := LinearMap.congr_fun (ρ.youngSymmetrizerEval_comp σ) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hfix x] at hcomp
  rw [← hcomp, one_apply_eq_self]

/-- Every faithful representation `ρ` of `S_n` over a characteristic-zero field admits a partition
`μ` with `c_μ V ≠ ⊥` on which a given nontrivial permutation `σ` acts nontrivially; consequently
`dim S^μ ≤ dim V`. -/
private theorem exists_partition_finrank_le_of_faithful {k : Type*} [Field k] [CharZero k]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {n : ℕ}
    (ρ : Representation k (Equiv.Perm (Fin n)) V) (hρ : Function.Injective ρ)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∃ μ : n.Partition,
      (spechtModule (R := ℚ) μ).ρ σ ≠ 1 ∧
      Module.finrank ℚ (spechtModule (R := ℚ) μ) ≤ Module.finrank k V := by
  by_contra hnone
  push Not at hnone
  have h1 : ρ σ = 1 := eq_one_of_forall_range_ne_bot ρ fun μ hne ↦ by
    have hpos : 0 < Module.finrank k (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) := by
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have : Nontrivial (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) :=
        ⟨⟨⟨v, hv⟩, 0, fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    have hle : Module.finrank ℚ (spechtModule (R := ℚ) μ) ≤ Module.finrank k V := by
      rw [ρ.finrank_eq_sum_finrank_spechtModule_mul_finrank_range]
      calc Module.finrank ℚ (spechtModule (R := ℚ) μ)
          ≤ Module.finrank ℚ (spechtModule (R := ℚ) μ) *
              Module.finrank k (LinearMap.range (ρ.asAlgebraHom (μ.youngSymmetrizer k))) :=
            Nat.le_mul_of_pos_right _ hpos
        _ ≤ _ := Finset.single_le_sum (f := fun ν : n.Partition ↦
            Module.finrank ℚ (spechtModule (R := ℚ) ν) *
              Module.finrank k (LinearMap.range (ρ.asAlgebraHom (ν.youngSymmetrizer k))))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ μ)
    by_contra hact
    have hne_specht : (spechtModule (R := ℚ) μ).ρ σ ≠ 1 := fun h ↦
      hact (ofModule'_span_youngSymmetrizer_eq_one_of_spechtModule_eq_one h)
    exact absurd hle (not_le.mpr (hnone μ hne_specht))
  exact hσ (hρ (h1.trans (map_one ρ).symm))

/-- A nontrivial even permutation (the 3-cycle `(0 1 2)`) in `S_n` for `n ≥ 3`. -/
private theorem exists_ne_one_sign_eq_one {n : ℕ} (hn : 3 ≤ n) :
    ∃ σ : Equiv.Perm (Fin n), σ ≠ 1 ∧ Equiv.Perm.sign σ = 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  refine ⟨Equiv.swap i0 i1 * Equiv.swap i1 i2, ?_, ?_⟩
  · intro h
    have h0 := Equiv.Perm.congr_fun h i0
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left,
      Equiv.Perm.one_apply] at h0
    exact h01 h0.symm
  · rw [map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]
    norm_num

/-! ### Minimal Faithful Representation Dimension of $S_n$ -/

/-- **Lower bound for faithful representations of $S_n$**: over any field $k$ of characteristic
zero, every faithful finite-dimensional representation of $S_n$ has dimension at least $n - 1$. -/
theorem pred_le_finrank_of_faithful_perm {k : Type*} [Field k] [CharZero k] {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {n : ℕ}
    (ρ : Representation k (Equiv.Perm (Fin n)) V) (hρ : Function.Injective ρ) :
    n - 1 ≤ Module.finrank k V := by
  rcases lt_or_ge n 5 with hlt | hn5
  · interval_cases n
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · -- `n = 2`: `S₂` has order `2`, so `V` cannot be zero-dimensional.
      have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
      have hρne : ρ (Equiv.swap 0 1) ≠ ρ 1 := hρ.ne hne
      have hnt : Nontrivial V := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        exact hρne (Subsingleton.elim _ _)
      exact Module.finrank_pos.nat_succ_le
    · -- `n = 3`: the 3-cycle `(0 1 2)` forces a nonlinear Specht constituent `(2, 1)` of dim `2`.
      obtain ⟨σ, hσne, hσsign⟩ := exists_ne_one_sign_eq_one (n := 3) (by omega)
      obtain ⟨μ, hμne, hμle⟩ := exists_partition_finrank_le_of_faithful ρ hρ hσne
      have hne_ind : μ ≠ Nat.Partition.indiscrete 3 := fun h ↦ hμne <| by
        subst h
        exact LinearMap.ext fun x ↦ (spechtModule_indiscrete_ρ_apply 3 σ x).trans
          (one_apply_eq_self x).symm
      have hne_ones : μ ≠ Nat.Partition.ones 3 := fun h ↦ hμne <| by
        subst h
        refine LinearMap.ext fun x ↦ ?_
        rw [spechtModule_ones_ρ_apply, hσsign, Units.val_one, Int.cast_one, one_smul,
          one_apply_eq_self]
      obtain ⟨h10, h01⟩ := nonlinear_iff_cells_mem.mp ⟨hne_ind, hne_ones⟩
      have hcol : 2 ≤ (ofPartition μ).colLen 0 := by have := mem_iff_lt_colLen.mp h10; omega
      have hrow : 2 ≤ (ofPartition μ).rowLen 0 := by have := mem_iff_lt_rowLen.mp h01; omega
      have hμ21 : μ = Nat.Partition.singletonSecondRow 1 := by
        rw [colLen_zero_ofPartition] at hcol
        rw [rowLen_ofPartition] at hrow
        have hlen : (μ.parts.sort (· ≥ ·)).length = μ.parts.card := Multiset.length_sort _
        have hsum : (μ.parts.sort (· ≥ ·)).sum = 3 := Nat.Partition.sum_sort_parts μ
        have hpos : ∀ x ∈ μ.parts.sort (· ≥ ·), 0 < x := fun x hx ↦
          μ.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
        cases hlist : μ.parts.sort (· ≥ ·) with
        | nil => simp [hlist] at hsum
        | cons a tl =>
          cases tl with
          | nil => rw [hlist] at hlen; simp at hlen; omega
          | cons b tl' =>
            cases tl' with
            | nil =>
              rw [hlist] at hrow hsum
              have ha : 2 ≤ a := by simpa using hrow
              have hb : 0 < b := hpos b (by rw [hlist]; simp)
              have hab : a = 2 ∧ b = 1 := by simp at hsum; omega
              exact Nat.Partition.sort_parts_injective <| by
                dsimp only
                rw [hlist, hab.1, hab.2, Nat.Partition.sort_parts_singletonSecondRow]
            | cons c tl'' =>
              have ha : 2 ≤ a := by rw [hlist] at hrow; simpa using hrow
              have hb : 0 < b := hpos b (by rw [hlist]; simp)
              have hc : 0 < c := hpos c (by rw [hlist]; simp)
              rw [hlist] at hsum; simp at hsum; omega
      rw [hμ21, finrank_spechtModule_singletonSecondRow] at hμle
      omega
    · -- `n = 4`: `(0 1)(2 3)` acts trivially on `(4)`, `(1^4)`, and `(2, 2)`, forcing dim `≥ 3`.
      obtain ⟨μ, hμne, hμle⟩ := exists_partition_finrank_le_of_faithful ρ hρ s4DoubleSwap_ne_one
      have hne_ind : μ ≠ Nat.Partition.indiscrete 4 := fun h ↦ hμne <| by
        subst h
        exact LinearMap.ext fun x ↦ (spechtModule_indiscrete_ρ_apply 4 s4DoubleSwap x).trans
          (one_apply_eq_self x).symm
      have hne_ones : μ ≠ Nat.Partition.ones 4 := fun h ↦ hμne <| by
        subst h
        refine LinearMap.ext fun x ↦ ?_
        rw [spechtModule_ones_ρ_apply, sign_s4DoubleSwap, Units.val_one, Int.cast_one, one_smul,
          one_apply_eq_self]
      have hne_4 : μ.parts.sort (· ≥ ·) ≠ [4] := fun h ↦ hne_ind <|
        Nat.Partition.sort_parts_injective <| by
          dsimp only
          rw [h, Nat.Partition.indiscrete_parts (by omega : (4 : ℕ) ≠ 0), Multiset.sort_singleton]
      have hne_1 : μ.parts.sort (· ≥ ·) ≠ [1, 1, 1, 1] := fun h ↦ hne_ones <|
        Nat.Partition.ext <| by
          have hcoe : μ.parts = ([1, 1, 1, 1] : List ℕ) := by
            rw [← Multiset.sort_eq μ.parts (· ≥ ·), h]
          rw [hcoe, Nat.Partition.ones_parts]
          rfl
      have hne_22 : μ.parts.sort (· ≥ ·) ≠ [2, 2] := fun h ↦
        hμne (spechtModule_two_two_s4DoubleSwap h)
      rw [Nat.Partition.finrank_spechtModule_four] at hμle
      rcases μ.sort_parts_four with h | h | h | h | h
      · exact absurd h hne_4
      · simp [h] at hμle; omega
      · exact absurd h hne_22
      · simp [h] at hμle; omega
      · exact absurd h hne_1
  · -- `n ≥ 5`: the 3-cycle `(0 1 2)` forces a nonlinear Specht constituent of dim `≥ n - 1`.
    obtain ⟨σ, hσne, hσsign⟩ := exists_ne_one_sign_eq_one (by omega : 3 ≤ n)
    obtain ⟨μ, hμne, hμle⟩ := exists_partition_finrank_le_of_faithful ρ hρ hσne
    have hne_ind : μ ≠ Nat.Partition.indiscrete n := fun h ↦ hμne <| by
      subst h
      exact LinearMap.ext fun x ↦ (spechtModule_indiscrete_ρ_apply n σ x).trans
        (one_apply_eq_self x).symm
    have hne_ones : μ ≠ Nat.Partition.ones n := fun h ↦ hμne <| by
      subst h
      refine LinearMap.ext fun x ↦ ?_
      rw [spechtModule_ones_ρ_apply, hσsign, Units.val_one, Int.cast_one, one_smul,
        one_apply_eq_self]
    exact (finrank_spechtModule_ge_pred hn5 hne_ind hne_ones).trans hμle

section MinimalDimension

universe u

/-- **Existence of a minimal faithful representation of $S_n$**: over any characteristic-zero
field $k$ and for every $n \in \mathbb{N}$, there exists a faithful representation of $S_n$ over
$k$ of dimension $n - 1$. -/
theorem exists_faithful_representation_perm_finrank_eq (k : Type u) [Field k] [CharZero k]
    (n : ℕ) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
      (ρ : Representation k (Equiv.Perm (Fin n)) V),
      Function.Injective ρ ∧ Module.finrank k V = n - 1 := by
  rcases lt_or_ge n 3 with hlt | hn3
  · interval_cases n
    · exact ⟨PUnit, inferInstance, inferInstance, inferInstance,
        Representation.trivial k (Equiv.Perm (Fin 0)) PUnit,
        fun a b _ ↦ Subsingleton.elim a b, Module.finrank_zero_of_subsingleton⟩
    · exact ⟨PUnit, inferInstance, inferInstance, inferInstance,
        Representation.trivial k (Equiv.Perm (Fin 1)) PUnit,
        fun a b _ ↦ Subsingleton.elim a b, Module.finrank_zero_of_subsingleton⟩
    · refine ⟨k, inferInstance, inferInstance, inferInstance,
        Representation.ofLinearCharacter (signLinearCharacter k (Fin 2)), ?_,
        Module.finrank_self k⟩
      intro σ τ h
      have h1 := LinearMap.congr_fun h 1
      simp only [Representation.ofLinearCharacter_apply, coe_signLinearCharacter_apply,
        mul_one] at h1
      have hsign : Equiv.Perm.sign σ = Equiv.Perm.sign τ :=
        Units.ext (Int.cast_injective (α := k) h1)
      have h2 : ∀ a b : Equiv.Perm (Fin 2), Equiv.Perm.sign a = Equiv.Perm.sign b → a = b := by
        decide
      exact h2 σ τ hsign
  · exact ⟨(augmentationSubrepresentation k (Equiv.Perm (Fin n)) (Fin n)).toSubmodule,
      inferInstance, inferInstance, inferInstance, standardRepresentation k (Fin n),
      standardRepresentation_injective (α := Fin n) (by simpa using hn3),
      by rw [finrank_augmentationSubrepresentation, Fintype.card_fin]⟩

/-- **Minimal faithful representation dimension of $S_n$**: over any characteristic-zero field $k$,
$n - 1$ is the least dimension of a faithful finite-dimensional representation of $S_n$. -/
theorem isLeast_finrank_faithful_perm (k : Type u) [Field k] [CharZero k] (n : ℕ) :
    IsLeast {d : ℕ | ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module k V)
        (_ : FiniteDimensional k V) (ρ : Representation k (Equiv.Perm (Fin n)) V),
        Function.Injective ρ ∧ Module.finrank k V = d} (n - 1) :=
  ⟨exists_faithful_representation_perm_finrank_eq k n, by
    rintro d ⟨V, _, _, _, ρ, hρ, rfl⟩
    exact pred_le_finrank_of_faithful_perm ρ hρ⟩

end MinimalDimension

end TauCeti
