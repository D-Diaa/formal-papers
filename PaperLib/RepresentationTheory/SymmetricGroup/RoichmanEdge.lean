module

public import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanRimHook
public import TauCeti.Combinatorics.Young.Diagram
public import TauCeti.Combinatorics.Young.RimHook

import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanCorner
import TauCeti.Combinatorics.Young.HookLength.Basic
import TauCeti.Combinatorics.Young.HookLength.Formula

/-!
# Edge-Regime Rim-Hook Estimates for Roichman's Theorem

This module proves the three structural rim-hook dimension estimates used in the edge regime
(`2 ≤ d`, `1000 * d ≤ n`, where `d = D.card - D.rowLen 0`) of Roichman's (1996) uniform
character ratio bound:

1. **Type 1 (`D.rimHookRows ν = {0}`)**: `PaperLib.Roichman.eq_of_rimHookRows_eq_singleton_zero`
   (uniqueness) and `PaperLib.Roichman.standardCount_le_of_rimHookRows_zero`
   (`f^ν ≤ (1 - d / D.card) ^ r * f^D` via the hook-length formula).
2. **Type 2 (`0 ∉ D.rimHookRows ν`)**: `PaperLib.Roichman.sum_standardCount_type2_le`
   (`∑_{Type 2} f^ν ≤ (2 * d / D.card) ^ r * f^D` via corner-probability telescoping at
   `(0, rowLen 0 - 1)` and skew-SYT recursion `belowStep`).
3. **Type 3 (`0, 1 ∈ D.rimHookRows ν`)**: `PaperLib.Roichman.lt_of_type3_rimHook` (emptiness when
   `r ≤ D.card - 2 * d`) and `PaperLib.Roichman.sum_standardCount_type3_le`
   (`∑_{Type 3} f^ν ≤ d * (1 / 200) ^ d * f^D` via the row-shifted diagram `shiftRow D` and
   multiplicative hook-length bounds).

## References

- Y. Roichman, *Upper bound on the characters of the symmetric groups*, Invent. Math. **125**
  (1996), 451–485.
-/

public section

open scoped BigOperators Nat

namespace PaperLib.Roichman

open YoungDiagram

/-! ### 1. Elementary Real, Factorial, and Row/Column Helper Inequalities -/

/-- Bernoulli's inequality: `1 - k * x ≤ (1 - x) ^ k` for `x ≤ 1`. -/
theorem one_sub_mul_le_one_sub_pow {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg x)]

/-- `4 * d ≤ 20 ^ d` for all `d ≥ 1`. -/
theorem four_mul_le_twenty_pow {d : ℕ} (hd : 1 ≤ d) : 4 * d ≤ 20 ^ d := by
  induction d with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · have := ih hm
      rw [pow_succ]
      omega

/-- Cardinality of row `i` of a Young diagram equals `D.rowLen i`. -/
private theorem card_row_eq_rowLen (D : YoungDiagram) (i : ℕ) : (D.row i).card = D.rowLen i := by
  have hrow : D.row i = (Finset.range (D.rowLen i)).image fun j => (i, j) := by
    ext ⟨a, b⟩
    simp only [mem_row_iff, mem_iff_lt_rowLen, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hb, rfl⟩; exact ⟨b, hb, rfl, rfl⟩
    · rintro ⟨k, hk, rfl, rfl⟩; exact ⟨hk, rfl⟩
  rw [hrow, Finset.card_image_of_injective _ (fun _ _ h => by simpa using h), Finset.card_range]

/-- Product of consecutive integers from `L + r` down to `r + 1` divided by `L!`. -/
private theorem prod_range_add_div_sub (L r : ℕ) :
    ∏ j ∈ Finset.range L, (((L + r - j : ℕ) : ℝ) / ((L - j : ℕ) : ℝ)) =
      ((L + r)! : ℝ) / ((L ! : ℝ) * (r ! : ℝ)) := by
  induction L with
  | zero =>
    have hr : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    simp [div_self hr]
  | succ m ih =>
    rw [Finset.prod_range_succ']
    have hshift :
        (∏ j ∈ Finset.range m, (((m + 1 + r - (j + 1) : ℕ) : ℝ) / ((m + 1 - (j + 1) : ℕ) : ℝ))) =
          ∏ j ∈ Finset.range m, (((m + r - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : m + 1 + r - (j + 1) = m + r - j := by omega
      have h2 : m + 1 - (j + 1) = m - j := by omega
      rw [h1, h2]
    rw [hshift, ih]
    simp only [Nat.sub_zero]
    have hm1 : ((m + 1)! : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hmr1 : ((m + 1 + r)! : ℝ) = ((m + 1 + r : ℕ) : ℝ) * ((m + r)! : ℝ) := by
      have : m + 1 + r = (m + r) + 1 := by omega
      rw [this, Nat.factorial_succ]
      push_cast
      ring
    rw [hm1, hmr1]
    have hpos1 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hpos2 : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have hpos3 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

/-- Product of `a + r - j` over `j ∈ [a, a + r)` equals `r!`. -/
private theorem prod_Ico_sub_eq_factorial (a r : ℕ) :
    ∏ j ∈ Finset.Ico a (a + r), (a + r - j) = r ! := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico a (a + (m + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp)]
    have hshift : ∏ j ∈ Finset.Ico (a + 1) (a + 1 + m), (a + (m + 1) - j) =
        ∏ j ∈ Finset.Ico a (a + m), (a + m - j) := by
      refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro b hb; refine ⟨b + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hb ⊢; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
    rw [hshift, ih]
    have : a + (m + 1) - a = m + 1 := by omega
    rw [this, Nat.factorial_succ]

/-- Product of `L - j` over `j ∈ range L` equals `L!`. -/
private theorem prod_range_sub_eq_factorial (L : ℕ) :
    ∏ j ∈ Finset.range L, (L - j) = L ! := by
  have h := prod_Ico_sub_eq_factorial 0 L
  simpa [Nat.Ico_zero_eq_range] using h

/-- Descending product `∏ t ∈ range r, (m - t)` times `(m - r)!` equals `m!` when `r ≤ m`. -/
private theorem prod_range_sub_mul_factorial {m r : ℕ} (hr : r ≤ m) :
    (∏ t ∈ Finset.range r, (m - t)) * (m - r)! = m ! := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_assoc]
    have hfac : (m - k) * (m - (k + 1))! = (m - k)! := by
      have h1 : m - k = (m - (k + 1)) + 1 := by omega
      rw [h1, Nat.factorial_succ]
    rw [hfac]
    exact ih (by omega)

/-- Telescoping product `∏ j ∈ Ico a b, (b + 1 - j) / (b - j) = b + 1 - a` for `a ≤ b`. -/
private theorem prod_Ico_telescope {a b : ℕ} (hab : a ≤ b) :
    ∏ j ∈ Finset.Ico a b, (((b + 1 - j : ℕ) : ℝ) / ((b - j : ℕ) : ℝ)) =
      ((b + 1 - a : ℕ) : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  clear hab
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico a (a + (m + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + m)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp)]
    have hshift :
        ∏ j ∈ Finset.Ico (a + 1) (a + 1 + m),
          (((a + (m + 1) + 1 - j : ℕ) : ℝ) / ((a + (m + 1) - j : ℕ) : ℝ)) =
        ∏ j ∈ Finset.Ico a (a + m),
          (((a + m + 1 - j : ℕ) : ℝ) / ((a + m - j : ℕ) : ℝ)) := by
      refine Finset.prod_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro x hx; refine ⟨x + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hx ⊢; omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        have h1 : a + (m + 1) + 1 - j = a + m + 1 - (j - 1) := by omega
        have h2 : a + (m + 1) - j = a + m - (j - 1) := by omega
        rw [h1, h2]
    rw [hshift, ih]
    have h1 : a + (m + 1) + 1 - a = m + 2 := by omega
    have h2 : a + (m + 1) - a = m + 1 := by omega
    have h3 : a + m + 1 - a = m + 1 := by omega
    rw [h1, h2, h3]
    have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

/-- Row-sum bound `D.rowLen 0 + D.rowLen 1 ≤ D.card`. -/
theorem rowLen_zero_add_one_le_card (D : YoungDiagram) :
    D.rowLen 0 + D.rowLen 1 ≤ D.card := by
  have h01 : Disjoint (D.row 0) (D.row 1) := by
    rw [Finset.disjoint_left]
    intro c hc0 hc1
    rw [mem_row_iff] at hc0 hc1
    omega
  have hsub : D.row 0 ∪ D.row 1 ⊆ D.cells := by
    intro c hc
    rcases Finset.mem_union.mp hc with h | h <;> exact (mem_row_iff.mp h).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint h01, card_row_eq_rowLen, card_row_eq_rowLen] at hcard
  exact hcard

/-- Column-0 bound `D.colLen 0 - 1 ≤ D.card - D.rowLen 0`. -/
theorem colLen_zero_sub_one_le_card_sub_rowLen_zero (D : YoungDiagram) :
    D.colLen 0 - 1 ≤ D.card - D.rowLen 0 := by
  have hsum := D.card_eq_sum_range_rowLen (N := D.colLen 0) le_rfl
  rcases Nat.eq_zero_or_pos (D.colLen 0) with hc0 | hc0
  · omega
  · have hrange : Finset.range (D.colLen 0) = insert 0 (Finset.Ico 1 (D.colLen 0)) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)] at hsum
    have h1 : (Finset.Ico 1 (D.colLen 0)).card ≤ ∑ i ∈ Finset.Ico 1 (D.colLen 0), D.rowLen i := by
      calc
        (Finset.Ico 1 (D.colLen 0)).card = ∑ _i ∈ Finset.Ico 1 (D.colLen 0), 1 := by simp
        _ ≤ ∑ i ∈ Finset.Ico 1 (D.colLen 0), D.rowLen i := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' := (Finset.mem_Ico.mp hi).2
            have hmem : (i, 0) ∈ D := mem_iff_lt_colLen.mpr hi'
            exact mem_iff_lt_rowLen.mp hmem
    rw [Nat.card_Ico] at h1
    omega

/-! ### 2. Type 1 Rim Hook Bound (`D.rimHookRows ν = {0}`) -/

/-- Type 1 uniqueness: at most one `ν ∈ rimHookRemovals D r` has `D.rimHookRows ν = {0}`. -/
theorem eq_of_rimHookRows_eq_singleton_zero {D ν₁ ν₂ : YoungDiagram} {r : ℕ}
    (h₁ : ν₁ ∈ rimHookRemovals D r) (h₂ : ν₂ ∈ rimHookRemovals D r)
    (hr₁ : D.rimHookRows ν₁ = {0}) (hr₂ : D.rimHookRows ν₂ = {0}) : ν₁ = ν₂ := by
  obtain ⟨hrim₁, hcard₁⟩ := mem_rimHookRemovals.mp h₁
  obtain ⟨hrim₂, hcard₂⟩ := mem_rimHookRemovals.mp h₂
  have hrow₁ : ∀ i, 1 ≤ i → ν₁.rowLen i = D.rowLen i := fun i hi =>
    rowLen_eq_of_notMem_rimHookRows hrim₁.le (by rw [hr₁]; simp; omega)
  have hrow₂ : ∀ i, 1 ≤ i → ν₂.rowLen i = D.rowLen i := fun i hi =>
    rowLen_eq_of_notMem_rimHookRows hrim₂.le (by rw [hr₂]; simp; omega)
  have h0₁ : ν₁.rowLen 0 + r = D.rowLen 0 := by
    have h := hrim₁.card_add_rowLen (a := 0) (b := 0) (by simpa using hr₁)
    omega
  have h0₂ : ν₂.rowLen 0 + r = D.rowLen 0 := by
    have h := hrim₂.card_add_rowLen (a := 0) (b := 0) (by simpa using hr₂)
    omega
  refine le_antisymm ?_ ?_
  · refine le_of_forall_rowLen_le fun i => ?_
    rcases i with _ | i
    · omega
    · rw [hrow₁ (i + 1) (by omega), hrow₂ (i + 1) (by omega)]
  · refine le_of_forall_rowLen_le fun i => ?_
    rcases i with _ | i
    · omega
    · rw [hrow₁ (i + 1) (by omega), hrow₂ (i + 1) (by omega)]

/-- Type 1 dimension bound: if `ν ∈ rimHookRemovals D r` with `D.rimHookRows ν = {0}` and
`d = D.card - D.rowLen 0`, then `f^ν ≤ (1 - d / D.card) ^ r * f^D`. -/
theorem standardCount_le_of_rimHookRows_zero {D ν : YoungDiagram} {r : ℕ}
    (hν : ν ∈ rimHookRemovals D r) (hrows : D.rimHookRows ν = {0}) :
    (TauCeti.standardCount ν : ℝ) ≤
      (1 - ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ)) ^ r *
        (TauCeti.standardCount D : ℝ) := by
  obtain ⟨hrim, hcard⟩ := mem_rimHookRemovals.mp hν
  have hrow_ge1 : ∀ i, 1 ≤ i → ν.rowLen i = D.rowLen i := fun i hi =>
    rowLen_eq_of_notMem_rimHookRows hrim.le (by rw [hrows]; simp; omega)
  have hrow0 : ν.rowLen 0 + r = D.rowLen 0 := by
    have h := hrim.card_add_rowLen (a := 0) (b := 0) (by simpa using hrows)
    omega
  have hcol_eq : ∀ j < ν.rowLen 0, D.colLen j = ν.colLen j := by
    intro j hj
    have hle : ν.colLen j ≤ D.colLen j := colLen_le_of_le hrim.le j
    refine le_antisymm ?_ hle
    by_contra hlt
    push Not at hlt
    have hmem : (ν.colLen j, j) ∈ D := mem_iff_lt_colLen.mpr hlt
    have hpos : 1 ≤ ν.colLen j := by
      have : (0, j) ∈ ν := mem_iff_lt_rowLen.mpr hj
      exact mem_iff_lt_colLen.mp this
    have hltD : j < D.rowLen (ν.colLen j) := mem_iff_lt_rowLen.mp hmem
    rw [← hrow_ge1 (ν.colLen j) hpos] at hltD
    have hmemν : (ν.colLen j, j) ∈ ν := mem_iff_lt_rowLen.mpr hltD
    exact lt_irrefl _ (mem_iff_lt_colLen.mp hmemν)
  have hhook_ge1 : ∀ c ∈ ν.cells, 1 ≤ c.1 → D.hookLength c = ν.hookLength c := by
    intro c hc h1
    have hcj : c.2 < ν.rowLen 0 :=
      (mem_iff_lt_rowLen.mp hc).trans_le (ν.rowLen_anti 0 c.1 (Nat.zero_le c.1))
    rw [hookLength_def, hookLength_def, armLength_def, armLength_def, legLength_def, legLength_def,
      hrow_ge1 c.1 h1, hcol_eq c.2 hcj]
  have hhook_row0 : ∀ j < ν.rowLen 0, D.hookLength (0, j) = ν.hookLength (0, j) + r := by
    intro j hj
    simp only [hookLength_def, armLength_def, legLength_def, hcol_eq j hj]
    omega
  have hhook_removed : ∀ j, ν.rowLen 0 ≤ j → j < D.rowLen 0 →
      D.hookLength (0, j) = D.rowLen 0 - j := by
    intro j hj1 hj2
    have hcol1 : D.colLen j = 1 := by
      have hge : 1 ≤ D.colLen j := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hj2)
      have hle : D.colLen j ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have hmem : (1, j) ∈ D := mem_iff_lt_colLen.mpr (by omega)
        have hlt1 : j < D.rowLen 1 := mem_iff_lt_rowLen.mp hmem
        rw [← hrow_ge1 1 le_rfl] at hlt1
        have := ν.rowLen_anti 0 1 (Nat.zero_le 1)
        omega
      omega
    simp only [hookLength_def, armLength_def, legLength_def, hcol1]
    omega
  -- Split `D.cells = ν.cells ∪ (D.cells \ ν.cells)`
  have hdiff_eq : D.cells \ ν.cells =
      (Finset.Ico (ν.rowLen 0) (D.rowLen 0)).image fun j => (0, j) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, mem_cells, mem_iff_lt_rowLen, Finset.mem_image, Finset.mem_Ico,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases i with _ | i
      · exact ⟨j, ⟨by omega, h1⟩, rfl, rfl⟩
      · rw [hrow_ge1 (i + 1) (by omega)] at h2; exact absurd h1 h2
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl, rfl⟩
      exact ⟨hk2, by omega⟩
  have hprod_diff : ∏ c ∈ D.cells \ ν.cells, D.hookLength c = r ! := by
    rw [hdiff_eq, Finset.prod_image (by intro a _ b _ h; simpa using h)]
    have hcongr : ∏ j ∈ Finset.Ico (ν.rowLen 0) (D.rowLen 0), D.hookLength (0, j) =
        ∏ j ∈ Finset.Ico (ν.rowLen 0) (ν.rowLen 0 + r), (ν.rowLen 0 + r - j) := by
      rw [← hrow0]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      rw [hhook_removed j hj.1 (by omega), hrow0]
    rw [hcongr]
    exact prod_Ico_sub_eq_factorial (ν.rowLen 0) r
  -- Split `ν.cells` into row 0 and rows `≥ 1`
  have hν_split : ∏ c ∈ ν.cells, ((D.hookLength c : ℝ) / (ν.hookLength c : ℝ)) =
      ∏ j ∈ Finset.range (ν.rowLen 0), ((D.hookLength (0, j) : ℝ) / (ν.hookLength (0, j) : ℝ)) := by
    have hpart : ν.cells = ν.row 0 ∪ ν.cells.filter (1 ≤ ·.1) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, mem_row_iff, Finset.mem_filter, mem_cells]
      rcases i with _ | i <;> simp
    have hdisj : Disjoint (ν.row 0) (ν.cells.filter (1 ≤ ·.1)) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      rw [mem_row_iff] at hc1
      rw [Finset.mem_filter] at hc2
      omega
    rw [hpart, Finset.prod_union hdisj]
    have hge1_one : ∏ c ∈ ν.cells.filter (1 ≤ ·.1),
        ((D.hookLength c : ℝ) / (ν.hookLength c : ℝ)) = 1 := by
      refine Finset.prod_eq_one fun c hc => ?_
      rw [Finset.mem_filter] at hc
      rw [hhook_ge1 c hc.1 hc.2, div_self (Nat.cast_ne_zero.mpr (hookLength_pos ν c).ne')]
    rw [hge1_one, mul_one]
    have hrow0_eq : ν.row 0 = (Finset.range (ν.rowLen 0)).image fun j => (0, j) := by
      ext ⟨i, j⟩
      simp only [mem_row_iff, mem_iff_lt_rowLen, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨hj, rfl⟩; exact ⟨j, hj, rfl, rfl⟩
      · rintro ⟨k, hk, rfl, rfl⟩; exact ⟨hk, rfl⟩
    rw [hrow0_eq, Finset.prod_image (by intro a _ b _ h; simpa using h)]
  have hrow0_ratio_le :
      ∏ j ∈ Finset.range (ν.rowLen 0), ((D.hookLength (0, j) : ℝ) / (ν.hookLength (0, j) : ℝ)) ≤
        (((D.rowLen 0)! : ℝ) / (((ν.rowLen 0)! : ℝ) * (r ! : ℝ))) := by
    have hle : ∏ j ∈ Finset.range (ν.rowLen 0),
        ((D.hookLength (0, j) : ℝ) / (ν.hookLength (0, j) : ℝ)) ≤
        ∏ j ∈ Finset.range (ν.rowLen 0),
          (((ν.rowLen 0 + r - j : ℕ) : ℝ) / ((ν.rowLen 0 - j : ℕ) : ℝ)) := by
      refine Finset.prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [hhook_row0 j hj]
      have hν_ge : ν.rowLen 0 - j ≤ ν.hookLength (0, j) := by
        simp only [hookLength_def, armLength_def]; omega
      have hpos1 : (0 : ℝ) < ((ν.rowLen 0 - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hpos2 : (0 : ℝ) < (ν.hookLength (0, j) : ℝ) := Nat.cast_pos.mpr (hookLength_pos ν _)
      rw [div_le_div_iff₀ hpos2 hpos1]
      have h1 : (ν.rowLen 0 + r - j : ℕ) = (ν.rowLen 0 - j) + r := by omega
      rw [h1]
      push_cast
      have hgeR : ((ν.rowLen 0 - j : ℕ) : ℝ) ≤ (ν.hookLength (0, j) : ℝ) := by exact_mod_cast hν_ge
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    rw [← hrow0]
    exact hle.trans_eq (prod_range_add_div_sub (ν.rowLen 0) r)
  -- Combine with the hook-length formula
  have hHL_D : (TauCeti.standardCount D : ℝ) * ∏ c ∈ D.cells, (D.hookLength c : ℝ) =
      (D.card ! : ℝ) := by exact_mod_cast TauCeti.standardCount_mul_prod_hookLength D
  have hHL_ν : (TauCeti.standardCount ν : ℝ) * ∏ c ∈ ν.cells, (ν.hookLength c : ℝ) =
      (ν.card ! : ℝ) := by exact_mod_cast TauCeti.standardCount_mul_prod_hookLength ν
  have hprod_D_split : ∏ c ∈ D.cells, (D.hookLength c : ℝ) =
      (∏ c ∈ ν.cells, (D.hookLength c : ℝ)) * (r ! : ℝ) := by
    have hunion : D.cells = ν.cells ∪ (D.cells \ ν.cells) :=
      (Finset.union_sdiff_of_subset hrim.le).symm
    conv_lhs => rw [hunion]
    rw [Finset.prod_union disjoint_sdiff_self_right]
    congr 1
    exact_mod_cast hprod_diff
  have hprod_D_pos : (0 : ℝ) < ∏ c ∈ D.cells, (D.hookLength c : ℝ) :=
    Finset.prod_pos fun c _ => Nat.cast_pos.mpr (hookLength_pos D c)
  have hprod_ν_pos : (0 : ℝ) < ∏ c ∈ ν.cells, (ν.hookLength c : ℝ) :=
    Finset.prod_pos fun c _ => Nat.cast_pos.mpr (hookLength_pos ν c)
  have hr_fac_pos : (0 : ℝ) < (r ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hratio_hook : (∏ c ∈ D.cells, (D.hookLength c : ℝ)) /
      (∏ c ∈ ν.cells, (ν.hookLength c : ℝ)) ≤ ((D.rowLen 0)! : ℝ) / ((ν.rowLen 0)! : ℝ) := by
    rw [hprod_D_split, mul_div_right_comm, ← Finset.prod_div_distrib, hν_split]
    calc
      (∏ j ∈ Finset.range (ν.rowLen 0),
          ((D.hookLength (0, j) : ℝ) / (ν.hookLength (0, j) : ℝ))) * (r ! : ℝ)
        ≤ (((D.rowLen 0)! : ℝ) / (((ν.rowLen 0)! : ℝ) * (r ! : ℝ))) * (r ! : ℝ) :=
            mul_le_mul_of_nonneg_right hrow0_ratio_le hr_fac_pos.le
      _ = ((D.rowLen 0)! : ℝ) / ((ν.rowLen 0)! : ℝ) := by field_simp
  have hfac_ratio :
      ((ν.card ! : ℝ) / (D.card ! : ℝ)) * (((D.rowLen 0)! : ℝ) / ((ν.rowLen 0)! : ℝ)) ≤
        (1 - ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ)) ^ r := by
    have hr_le_D : r ≤ D.card := by omega
    have hr_le_row0 : r ≤ D.rowLen 0 := by omega
    have hD_desc : (∏ t ∈ Finset.range r, ((D.card - t : ℕ) : ℝ)) * (ν.card ! : ℝ) =
        (D.card ! : ℝ) := by
      have h1 : D.card - r = ν.card := by omega
      have h := prod_range_sub_mul_factorial hr_le_D
      rw [h1] at h
      exact_mod_cast h
    have hR_desc : (∏ t ∈ Finset.range r, ((D.rowLen 0 - t : ℕ) : ℝ)) * ((ν.rowLen 0)! : ℝ) =
        ((D.rowLen 0)! : ℝ) := by
      have h1 : D.rowLen 0 - r = ν.rowLen 0 := by omega
      have h := prod_range_sub_mul_factorial hr_le_row0
      rw [h1] at h
      exact_mod_cast h
    have hprod_Ddesc_pos : (0 : ℝ) < ∏ t ∈ Finset.range r, ((D.card - t : ℕ) : ℝ) :=
      Finset.prod_pos fun t ht => Nat.cast_pos.mpr (by rw [Finset.mem_range] at ht; omega)
    have hν_fac_pos : (0 : ℝ) < ((ν.rowLen 0)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have heq : ((ν.card ! : ℝ) / (D.card ! : ℝ)) * (((D.rowLen 0)! : ℝ) / ((ν.rowLen 0)! : ℝ)) =
        ∏ t ∈ Finset.range r, (((D.rowLen 0 - t : ℕ) : ℝ) / ((D.card - t : ℕ) : ℝ)) := by
      rw [Finset.prod_div_distrib]
      rw [← hD_desc, ← hR_desc]
      field_simp
    rw [heq]
    have hpow : (1 - ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ)) ^ r =
        ∏ _t ∈ Finset.range r, (1 - ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ)) := by
      simp
    rw [hpow]
    refine Finset.prod_le_prod₀ (fun t _ => by positivity) fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hDt_pos : (0 : ℝ) < ((D.card - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrow_le_card : D.rowLen 0 ≤ D.card := by
      have := rowLen_zero_add_one_le_card D; omega
    have h1 : ((D.rowLen 0 - t : ℕ) : ℝ) / ((D.card - t : ℕ) : ℝ) =
        1 - ((D.card - D.rowLen 0 : ℕ) : ℝ) / ((D.card - t : ℕ) : ℝ) := by
      rw [one_sub_div hDt_pos.ne']
      congr 1
      have hnat : (D.rowLen 0 - t) + (D.card - D.rowLen 0) = D.card - t := by omega
      have hR : ((D.rowLen 0 - t : ℕ) : ℝ) + ((D.card - D.rowLen 0 : ℕ) : ℝ) =
          ((D.card - t : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    rw [h1]
    have hle_den : ((D.card - t : ℕ) : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast Nat.sub_le D.card t
    have hdiv_ge : ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ) ≤
        ((D.card - D.rowLen 0 : ℕ) : ℝ) / ((D.card - t : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDt_pos hle_den
    linarith
  have hf_eq : (TauCeti.standardCount ν : ℝ) =
      (((ν.card ! : ℝ) / (D.card ! : ℝ)) *
        ((∏ c ∈ D.cells, (D.hookLength c : ℝ)) / (∏ c ∈ ν.cells, (ν.hookLength c : ℝ)))) *
        (TauCeti.standardCount D : ℝ) := by
    have hfD : (TauCeti.standardCount D : ℝ) =
        (D.card ! : ℝ) / ∏ c ∈ D.cells, (D.hookLength c : ℝ) :=
      eq_div_of_mul_eq hprod_D_pos.ne' hHL_D
    have hfν : (TauCeti.standardCount ν : ℝ) =
        (ν.card ! : ℝ) / ∏ c ∈ ν.cells, (ν.hookLength c : ℝ) :=
      eq_div_of_mul_eq hprod_ν_pos.ne' hHL_ν
    rw [hfD, hfν]
    field_simp
  rw [hf_eq]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    ((ν.card ! : ℝ) / (D.card ! : ℝ)) *
        ((∏ c ∈ D.cells, (D.hookLength c : ℝ)) / (∏ c ∈ ν.cells, (ν.hookLength c : ℝ)))
      ≤ ((ν.card ! : ℝ) / (D.card ! : ℝ)) * (((D.rowLen 0)! : ℝ) / ((ν.rowLen 0)! : ℝ)) :=
          mul_le_mul_of_nonneg_left hratio_hook (by positivity)
    _ ≤ (1 - ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ)) ^ r := hfac_ratio

/-! ### 3. Type 2 Rim Hook Bound (`0 ∉ D.rimHookRows ν`) -/

/-- For any diagram `E` with `2 * (E.card - E.rowLen 0) < E.card`, the rightmost cell of row 0 is a
corner whose corner probability is at least `1 - 2 * (E.card - E.rowLen 0) / E.card`. -/
private theorem sum_cornerProb_below_le {E : YoungDiagram}
    (hdom : 2 * (E.card - E.rowLen 0) < E.card) :
    ∑ c ∈ E.corners.filter (1 ≤ ·.1), cornerProb E c ≤
      2 * ((E.card - E.rowLen 0 : ℕ) : ℝ) / (E.card : ℝ) := by
  have hE_pos : 0 < E.card := by omega
  have hrow0_pos : 0 < E.rowLen 0 := by omega
  have hrow1_le_d : E.rowLen 1 ≤ E.card - E.rowLen 0 := by
    have := rowLen_zero_add_one_le_card E; omega
  have hrow1_lt : E.rowLen 1 < E.rowLen 0 := by omega
  set cstar : ℕ × ℕ := (0, E.rowLen 0 - 1)
  have hcstar : E.IsCorner cstar := by
    rw [isCorner_def]
    refine ⟨mem_iff_lt_rowLen.mpr (by omega), ?_, ?_⟩
    · intro h
      have := mem_iff_lt_rowLen.mp h
      dsimp only [cstar] at this
      omega
    · intro h
      have := mem_iff_lt_rowLen.mp h
      simp only [cstar, Nat.zero_add] at this
      omega
  have hprob_ge :
      (((E.rowLen 0 - E.rowLen 1 : ℕ) : ℝ) / (E.card : ℝ)) ≤ cornerProb E cstar := by
    rw [cornerProb_eq_prod_hookLength hcstar]
    simp only [cstar, Finset.range_zero, Finset.prod_empty, mul_one]
    have hsplit : Finset.range (E.rowLen 0 - 1) =
        Finset.range (E.rowLen 1) ∪ Finset.Ico (E.rowLen 1) (E.rowLen 0 - 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj :
        Disjoint (Finset.range (E.rowLen 1)) (Finset.Ico (E.rowLen 1) (E.rowLen 0 - 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_range] at hj1
      rw [Finset.mem_Ico] at hj2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have hge1 : 1 ≤ ∏ j ∈ Finset.range (E.rowLen 1),
        ((E.hookLength (0, j) : ℝ) / ((E.hookLength (0, j) : ℝ) - 1)) := by
      refine Finset.one_le_prod₀ fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hhl_ge2 : 2 ≤ E.hookLength (0, j) := by
        simp only [hookLength_def, armLength_def]; omega
      have hden_pos : (0 : ℝ) < (E.hookLength (0, j) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (E.hookLength (0, j) : ℝ) := by exact_mod_cast hhl_ge2
        linarith
      rw [one_le_div hden_pos]
      linarith
    have htele : ∏ j ∈ Finset.Ico (E.rowLen 1) (E.rowLen 0 - 1),
        ((E.hookLength (0, j) : ℝ) / ((E.hookLength (0, j) : ℝ) - 1)) =
        ((E.rowLen 0 - E.rowLen 1 : ℕ) : ℝ) := by
      have hcongr : ∏ j ∈ Finset.Ico (E.rowLen 1) (E.rowLen 0 - 1),
          ((E.hookLength (0, j) : ℝ) / ((E.hookLength (0, j) : ℝ) - 1)) =
          ∏ j ∈ Finset.Ico (E.rowLen 1) (E.rowLen 0 - 1),
            ((((E.rowLen 0 - 1) + 1 - j : ℕ) : ℝ) / (((E.rowLen 0 - 1) - j : ℕ) : ℝ)) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hcol1 : E.colLen j = 1 := by
          have hge : 1 ≤ E.colLen j := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
          have hle : E.colLen j ≤ 1 := by
            by_contra hgt
            push Not at hgt
            have : j < E.rowLen 1 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
            omega
          omega
        have hhl : E.hookLength (0, j) = E.rowLen 0 - j := by
          simp only [hookLength_def, armLength_def, legLength_def, hcol1]; omega
        have hnum : (E.rowLen 0 - 1) + 1 - j = E.rowLen 0 - j := by omega
        have hden : ((E.hookLength (0, j) : ℝ) - 1) = (((E.rowLen 0 - 1) - j : ℕ) : ℝ) := by
          rw [hhl]
          have hsub : (E.rowLen 0 - 1) - j + 1 = E.rowLen 0 - j := by omega
          have hR : (((E.rowLen 0 - 1) - j : ℕ) : ℝ) + 1 = ((E.rowLen 0 - j : ℕ) : ℝ) := by
            exact_mod_cast hsub
          linarith
        rw [hnum, ← hhl, hden]
      rw [hcongr, prod_Ico_telescope (by omega)]
      congr 1; omega
    rw [htele]
    have hnonneg : (0 : ℝ) ≤ ((E.rowLen 0 - E.rowLen 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmul : ((E.rowLen 0 - E.rowLen 1 : ℕ) : ℝ) ≤
        (∏ j ∈ Finset.range (E.rowLen 1),
          ((E.hookLength (0, j) : ℝ) / ((E.hookLength (0, j) : ℝ) - 1))) *
          ((E.rowLen 0 - E.rowLen 1 : ℕ) : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hge1 hnonneg
    calc
      ((E.rowLen 0 - E.rowLen 1 : ℕ) : ℝ) / (E.card : ℝ)
        = (1 / (E.card : ℝ)) * ((E.rowLen 0 - E.rowLen 1 : ℕ) : ℝ) := by ring
      _ ≤ (1 / (E.card : ℝ)) *
          ((∏ j ∈ Finset.range (E.rowLen 1),
            ((E.hookLength (0, j) : ℝ) / ((E.hookLength (0, j) : ℝ) - 1))) *
            ((E.rowLen 0 - E.rowLen 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  have hdisj_c : Disjoint (E.corners.filter (1 ≤ ·.1)) {cstar} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    intro h; simp [cstar] at h
  have hsub : E.corners.filter (1 ≤ ·.1) ∪ {cstar} ⊆ E.corners := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_filter.mp h).1
    · rw [Finset.mem_singleton.mp h]; exact mem_corners.mpr hcstar
  have hsum_le : (∑ c ∈ E.corners.filter (1 ≤ ·.1), cornerProb E c) + cornerProb E cstar ≤ 1 := by
    rw [← sum_cornerProb_eq_one hE_pos]
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ => cornerProb_nonneg E c
    rwa [Finset.sum_union hdisj_c, Finset.sum_singleton] at this
  have hdiff_ge : 1 - 2 * ((E.card - E.rowLen 0 : ℕ) : ℝ) / (E.card : ℝ) ≤
      ((E.rowLen 0 - E.rowLen 1 : ℕ) : ℝ) / (E.card : ℝ) := by
    have hE_posR : (0 : ℝ) < (E.card : ℝ) := Nat.cast_pos.mpr hE_pos
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hE_posR, one_mul]
    have hnat : E.card ≤ (E.rowLen 0 - E.rowLen 1) + 2 * (E.card - E.rowLen 0) := by omega
    have hR : (E.card : ℝ) ≤
        ((E.rowLen 0 - E.rowLen 1 : ℕ) : ℝ) + 2 * ((E.card - E.rowLen 0 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  linarith

/-- Recursive weight of removing `r` cells exclusively from rows `≥ 1`. -/
private noncomputable def belowStep (D : YoungDiagram) : ℕ → ℕ
  | 0 => TauCeti.standardCount D
  | r + 1 => ∑ c ∈ D.corners.filter (1 ≤ ·.1), belowStep (D.erase c) r

/-- Exact identity relating `belowStep D r` to skew SYT over subdiagrams preserving row 0. -/
private theorem belowStep_eq_sum_skewSYT (D : YoungDiagram) (r : ℕ) :
    belowStep D r =
      ∑ ν ∈ (subdiagramsOfSub D r).filter (fun ν => ν.rowLen 0 = D.rowLen 0),
        (Fintype.card (TauCeti.SkewStandardYoungTableau ν D)) * TauCeti.standardCount ν := by
  classical
  induction r generalizing D with
  | zero =>
    have hfilt : (subdiagramsOfSub D 0).filter (fun ν => ν.rowLen 0 = D.rowLen 0) = {D} := by
      ext ν
      simp only [Finset.mem_filter, mem_subdiagramsOfSub, Finset.mem_singleton, add_zero]
      constructor
      · rintro ⟨⟨hle, hcard⟩, _⟩
        have hsub : ν.cells ⊆ D.cells := hle
        exact YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub hcard.le)
      · rintro rfl; exact ⟨⟨le_rfl, rfl⟩, rfl⟩
    rw [hfilt, Finset.sum_singleton, card_skewSYT_self, one_mul]
    rfl
  | succ t ih =>
    simp only [belowStep]
    have hrewrite :
        ∑ c ∈ D.corners.filter (1 ≤ ·.1), belowStep (D.erase c) t =
        ∑ c ∈ D.corners.filter (1 ≤ ·.1),
          ∑ ν ∈ (subdiagramsOfSub (D.erase c) t).filter
              (fun ν => ν.rowLen 0 = (D.erase c).rowLen 0),
            Fintype.card (TauCeti.SkewStandardYoungTableau ν (D.erase c)) *
              TauCeti.standardCount ν :=
      Finset.sum_congr rfl fun c _ => ih (D.erase c)
    rw [hrewrite]
    set S := (subdiagramsOfSub D (t + 1)).filter (fun ν => ν.rowLen 0 = D.rowLen 0)
    have hrhs :
        ∑ ν ∈ S, Fintype.card (TauCeti.SkewStandardYoungTableau ν D) * TauCeti.standardCount ν =
        ∑ ν ∈ S, ∑ c ∈ D.corners.filter (fun c => 1 ≤ c.1 ∧ c ∉ ν),
          Fintype.card (TauCeti.SkewStandardYoungTableau ν (D.erase c)) *
            TauCeti.standardCount ν := by
      refine Finset.sum_congr rfl fun ν hν => ?_
      obtain ⟨hsub, hrow0⟩ := Finset.mem_filter.mp hν
      obtain ⟨hle, hcard⟩ := mem_subdiagramsOfSub.mp hsub
      rw [card_skewSYT_eq_sum_corners hle (by omega), Finset.sum_mul]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext c
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hc, hcν⟩
        refine ⟨hc, ?_, hcν⟩
        by_contra h0
        have hc0 : c.1 = 0 := by omega
        have hcr : c.2 < D.rowLen 0 := by
          have := (mem_corners.mp hc).mem
          rw [← hc0]; exact mem_iff_lt_rowLen.mp this
        have hmemν : c ∈ ν := by
          rw [← Prod.mk.eta (p := c), hc0]
          exact mem_iff_lt_rowLen.mpr (by omega)
        exact hcν hmemν
      · rintro ⟨hc, _, hcν⟩; exact ⟨hc, hcν⟩
    rw [hrhs]
    have hL :
        ∑ c ∈ D.corners.filter (1 ≤ ·.1),
          ∑ ν ∈ (subdiagramsOfSub (D.erase c) t).filter
              (fun ν => ν.rowLen 0 = (D.erase c).rowLen 0),
            Fintype.card (TauCeti.SkewStandardYoungTableau ν (D.erase c)) *
              TauCeti.standardCount ν =
        ∑ c ∈ D.corners.filter (1 ≤ ·.1), ∑ ν ∈ S,
          if c ∉ ν then
            Fintype.card (TauCeti.SkewStandardYoungTableau ν (D.erase c)) *
              TauCeti.standardCount ν
          else 0 := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc_cor : D.IsCorner c := mem_corners.mp (Finset.mem_filter.mp hc).1
      have hc1 : 1 ≤ c.1 := (Finset.mem_filter.mp hc).2
      have her_row0 : (D.erase c).rowLen 0 = D.rowLen 0 := by
        refine le_antisymm (rowLen_le_of_le (erase_le D c) 0) ?_
        by_contra hlt
        push Not at hlt
        have hmemD : (0, (D.erase c).rowLen 0) ∈ D := mem_iff_lt_rowLen.mpr hlt
        have hne : (0, (D.erase c).rowLen 0) ≠ c := by
          intro heq; have := congrArg Prod.fst heq; dsimp at this; omega
        have hmemE : (0, (D.erase c).rowLen 0) ∈ D.erase c :=
          hc_cor.mem_erase_iff.mpr ⟨hmemD, hne⟩
        exact lt_irrefl _ (mem_iff_lt_rowLen.mp hmemE)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ν
      simp only [S, Finset.mem_filter, mem_subdiagramsOfSub, her_row0]
      constructor
      · rintro ⟨⟨hleE, hcardE⟩, hrow0⟩
        have hcard_er := hc_cor.card_erase
        have hcν : c ∉ ν := fun hm => (hc_cor.mem_erase_iff.mp (hleE hm)).2 rfl
        exact ⟨⟨⟨hleE.trans (erase_le D c), by omega⟩, hrow0⟩, hcν⟩
      · rintro ⟨⟨⟨hleD, hcardD⟩, hrow0⟩, hcν⟩
        have hcard_er := hc_cor.card_erase
        have hleE : ν ≤ D.erase c := fun x hx =>
          hc_cor.mem_erase_iff.mpr ⟨hleD hx, fun hxc => hcν (hxc ▸ hx)⟩
        exact ⟨⟨hleE, by omega⟩, hrow0⟩
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Finset.sum_filter, Finset.filter_filter]

/-- Inductive decay bound for `belowStep D r`: for `2 * (D.card - D.rowLen 0) < D.card` and
`r ≤ D.card - D.rowLen 0`, `belowStep D r ≤ (2 * (D.card - D.rowLen 0) / D.card) ^ r * f^D`. -/
private theorem belowStep_le {D : YoungDiagram} {r : ℕ}
    (hdom : 2 * (D.card - D.rowLen 0) < D.card) (hr : r ≤ D.card - D.rowLen 0) :
    (belowStep D r : ℝ) ≤
      (2 * ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ)) ^ r *
        (TauCeti.standardCount D : ℝ) := by
  induction r generalizing D with
  | zero => simp [belowStep]
  | succ t ih =>
    simp only [belowStep, Nat.cast_sum]
    have hD_pos : 0 < D.card := by omega
    have hstep :
        ∑ c ∈ D.corners.filter (1 ≤ ·.1), (belowStep (D.erase c) t : ℝ) ≤
        (2 * ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ)) ^ t *
          ∑ c ∈ D.corners.filter (1 ≤ ·.1), (TauCeti.standardCount (D.erase c) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun c hc => ?_
      have hc_cor : D.IsCorner c := mem_corners.mp (Finset.mem_filter.mp hc).1
      have hc1 : 1 ≤ c.1 := (Finset.mem_filter.mp hc).2
      have hcard_er := hc_cor.card_erase
      have her_row0 : (D.erase c).rowLen 0 = D.rowLen 0 := by
        refine le_antisymm (rowLen_le_of_le (erase_le D c) 0) ?_
        by_contra hlt
        push Not at hlt
        have hmemD : (0, (D.erase c).rowLen 0) ∈ D := mem_iff_lt_rowLen.mpr hlt
        have hne : (0, (D.erase c).rowLen 0) ≠ c := by
          intro heq; have := congrArg Prod.fst heq; dsimp at this; omega
        exact lt_irrefl _ (mem_iff_lt_rowLen.mp (hc_cor.mem_erase_iff.mpr ⟨hmemD, hne⟩))
      have hih := ih (D := D.erase c) (by omega) (by omega)
      have hfrac_le :
          2 * (((D.erase c).card - (D.erase c).rowLen 0 : ℕ) : ℝ) / ((D.erase c).card : ℝ) ≤
            2 * ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ) := by
        have h1 : (D.erase c).card - (D.erase c).rowLen 0 = D.card - D.rowLen 0 - 1 := by omega
        have h2 : (D.erase c).card = D.card - 1 := by omega
        rw [h1, h2]
        have hp1 : (0 : ℝ) < ((D.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hp2 : (0 : ℝ) < (D.card : ℝ) := Nat.cast_pos.mpr hD_pos
        rw [div_le_div_iff₀ hp1 hp2]
        have hnat : (D.card - D.rowLen 0 - 1) * D.card ≤ (D.card - D.rowLen 0) * (D.card - 1) := by
          have hd_le : D.card - D.rowLen 0 ≤ D.card := Nat.sub_le _ _
          have hmul1 : (D.card - D.rowLen 0 - 1) * D.card + D.card =
              (D.card - D.rowLen 0) * D.card := by
            have : D.card - D.rowLen 0 - 1 + 1 = D.card - D.rowLen 0 := by omega
            calc
              (D.card - D.rowLen 0 - 1) * D.card + D.card
                = (D.card - D.rowLen 0 - 1 + 1) * D.card := by ring
              _ = (D.card - D.rowLen 0) * D.card := by rw [this]
          have hmul2 : (D.card - D.rowLen 0) * (D.card - 1) + (D.card - D.rowLen 0) =
              (D.card - D.rowLen 0) * D.card := by
            have : D.card - 1 + 1 = D.card := by omega
            calc
              (D.card - D.rowLen 0) * (D.card - 1) + (D.card - D.rowLen 0)
                = (D.card - D.rowLen 0) * (D.card - 1 + 1) := by ring
              _ = (D.card - D.rowLen 0) * D.card := by rw [this]
          omega
        have hR : ((D.card - D.rowLen 0 - 1 : ℕ) : ℝ) * (D.card : ℝ) ≤
            ((D.card - D.rowLen 0 : ℕ) : ℝ) * ((D.card - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hpow_le := pow_le_pow_left₀ (by positivity) hfrac_le t
      exact hih.trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
    have hsum_corners :
        ∑ c ∈ D.corners.filter (1 ≤ ·.1), (TauCeti.standardCount (D.erase c) : ℝ) =
          (∑ c ∈ D.corners.filter (1 ≤ ·.1), cornerProb D c) * (TauCeti.standardCount D : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [cornerProb_def]
      have hfpos : (TauCeti.standardCount D : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (standardCount_pos D).ne'
      field_simp
    have hprob := sum_cornerProb_below_le hdom
    calc
      ∑ c ∈ D.corners.filter (1 ≤ ·.1), (belowStep (D.erase c) t : ℝ)
        ≤ (2 * ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ)) ^ t *
            ((∑ c ∈ D.corners.filter (1 ≤ ·.1), cornerProb D c) *
              (TauCeti.standardCount D : ℝ)) := by
            rw [← hsum_corners]; exact hstep
      _ ≤ (2 * ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ)) ^ t *
            ((2 * ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ)) *
              (TauCeti.standardCount D : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hprob (Nat.cast_nonneg _)) (by positivity)
      _ = (2 * ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ)) ^ (t + 1) *
            (TauCeti.standardCount D : ℝ) := by ring

/-- Type 2 sum bound: the sum of `f^ν` over rim-hook removals `ν ∈ rimHookRemovals D r` not
touching row 0 is at most `(2 * (D.card - D.rowLen 0) / D.card) ^ r * f^D`. -/
theorem sum_standardCount_type2_le {D : YoungDiagram} {r : ℕ}
    (hdom : 2 * (D.card - D.rowLen 0) < D.card) :
    ∑ ν ∈ (rimHookRemovals D r).filter (fun ν => 0 ∉ D.rimHookRows ν),
        (TauCeti.standardCount ν : ℝ) ≤
      (2 * ((D.card - D.rowLen 0 : ℕ) : ℝ) / (D.card : ℝ)) ^ r *
        (TauCeti.standardCount D : ℝ) := by
  by_cases hr : r ≤ D.card - D.rowLen 0
  · have hnat :
        ∑ ν ∈ (rimHookRemovals D r).filter (fun ν => 0 ∉ D.rimHookRows ν),
          TauCeti.standardCount ν ≤ belowStep D r := by
      rw [belowStep_eq_sum_skewSYT]
      have hsub : (rimHookRemovals D r).filter (fun ν => 0 ∉ D.rimHookRows ν) ⊆
          (subdiagramsOfSub D r).filter (fun ν => ν.rowLen 0 = D.rowLen 0) := by
        intro ν hν
        obtain ⟨hrem, h0⟩ := Finset.mem_filter.mp hν
        obtain ⟨hrim, hcard⟩ := mem_rimHookRemovals.mp hrem
        exact Finset.mem_filter.mpr
          ⟨mem_subdiagramsOfSub.mpr ⟨hrim.le, hcard⟩, rowLen_eq_of_notMem_rimHookRows hrim.le h0⟩
      calc
        ∑ ν ∈ (rimHookRemovals D r).filter (fun ν => 0 ∉ D.rimHookRows ν),
            TauCeti.standardCount ν
          ≤ ∑ ν ∈ (rimHookRemovals D r).filter (fun ν => 0 ∉ D.rimHookRows ν),
              Fintype.card (TauCeti.SkewStandardYoungTableau ν D) * TauCeti.standardCount ν := by
            refine Finset.sum_le_sum fun ν hν => ?_
            have hrim := (mem_rimHookRemovals.mp (Finset.mem_filter.mp hν).1).1
            have hpos := card_skewSYT_pos hrim.le
            exact Nat.le_mul_of_pos_left _ hpos
        _ ≤ ∑ ν ∈ (subdiagramsOfSub D r).filter (fun ν => ν.rowLen 0 = D.rowLen 0),
              Fintype.card (TauCeti.SkewStandardYoungTableau ν D) * TauCeti.standardCount ν :=
            Finset.sum_le_sum_of_subset hsub
    have hR : (∑ ν ∈ (rimHookRemovals D r).filter (fun ν => 0 ∉ D.rimHookRows ν),
        (TauCeti.standardCount ν : ℝ)) ≤ (belowStep D r : ℝ) := by exact_mod_cast hnat
    exact hR.trans (belowStep_le hdom hr)
  · have hempty : (rimHookRemovals D r).filter (fun ν => 0 ∉ D.rimHookRows ν) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ν hν h0
      obtain ⟨hrim, hcard⟩ := mem_rimHookRemovals.mp hν
      have hrow0 := rowLen_eq_of_notMem_rimHookRows hrim.le h0
      have hrow_le : ν.rowLen 0 ≤ ν.card := by
        have := rowLen_zero_add_one_le_card ν; omega
      omega
    rw [hempty, Finset.sum_empty]
    positivity

/-! ### 4. Row-Shifted Diagram and Type 3 Rim Hook Bound (`0, 1 ∈ D.rimHookRows ν`) -/

/-- The Young diagram obtained by deleting row 0 of `D` and shifting all remaining rows up by 1. -/
private def shiftRow (D : YoungDiagram) : YoungDiagram where
  cells := (D.cells.filter (1 ≤ ·.1)).image fun c => (c.1 - 1, c.2)
  isLowerSet := by
    intro a b hab ha
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter] at ha ⊢
    obtain ⟨c, ⟨hcD, hc1⟩, hceq⟩ := ha
    have ha_eq : (a.1 + 1, a.2) = c := by
      rcases c with ⟨ci, cj⟩
      have h1 : ci - 1 = a.1 := congrArg Prod.fst hceq
      have h2 : cj = a.2 := congrArg Prod.snd hceq
      exact Prod.ext (by omega) h2.symm
    have hb_le : (b.1 + 1, b.2) ≤ c := by
      rw [← ha_eq]
      exact Prod.mk_le_mk.mpr ⟨Nat.add_le_add_right hab.1 1, hab.2⟩
    exact ⟨(b.1 + 1, b.2), ⟨(mem_cells _).mpr (D.isLowerSet hb_le ((mem_cells _).mp hcD)),
      by omega⟩, by simp⟩

private theorem mem_shiftRow {D : YoungDiagram} {i j : ℕ} :
    (i, j) ∈ shiftRow D ↔ (i + 1, j) ∈ D := by
  change (i, j) ∈ (D.cells.filter (1 ≤ ·.1)).image (fun c => (c.1 - 1, c.2)) ↔ (i + 1, j) ∈ D
  simp only [Finset.mem_image, Finset.mem_filter, mem_cells, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ci, cj⟩, ⟨hcD, hc1⟩, hi, hj⟩
    have hci : ci = i + 1 := by omega
    subst hci; subst hj; exact hcD
  · intro h
    exact ⟨(i + 1, j), ⟨h, by omega⟩, by simp⟩

private theorem shiftRow_mono {D E : YoungDiagram} (hle : E ≤ D) : shiftRow E ≤ shiftRow D := by
  intro ⟨i, j⟩ h
  exact mem_shiftRow.mpr (hle (mem_shiftRow.mp h))

private theorem rowLen_shiftRow (D : YoungDiagram) (i : ℕ) :
    (shiftRow D).rowLen i = D.rowLen (i + 1) := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    have hmem : (i, D.rowLen (i + 1)) ∈ shiftRow D := mem_iff_lt_rowLen.mpr hgt
    exact lt_irrefl _ (mem_iff_lt_rowLen.mp (mem_shiftRow.mp hmem))
  · by_contra hgt
    push Not at hgt
    have hmem : (i + 1, (shiftRow D).rowLen i) ∈ D := mem_iff_lt_rowLen.mpr hgt
    exact lt_irrefl _ (mem_iff_lt_rowLen.mp (mem_shiftRow.mpr hmem))

private theorem colLen_shiftRow (D : YoungDiagram) (j : ℕ) :
    (shiftRow D).colLen j = D.colLen j - 1 := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    have hmem : (D.colLen j - 1, j) ∈ shiftRow D := mem_iff_lt_colLen.mpr hgt
    have hmemD : (D.colLen j - 1 + 1, j) ∈ D := mem_shiftRow.mp hmem
    have hlt := mem_iff_lt_colLen.mp hmemD
    omega
  · by_contra hgt
    push Not at hgt
    have hmemD : ((shiftRow D).colLen j + 1, j) ∈ D := mem_iff_lt_colLen.mpr (by omega)
    exact lt_irrefl _ (mem_iff_lt_colLen.mp (mem_shiftRow.mpr hmemD))

private theorem card_shiftRow_add_rowLen_zero (D : YoungDiagram) :
    (shiftRow D).card + D.rowLen 0 = D.card := by
  have hpart : D.cells = D.row 0 ∪ D.cells.filter (1 ≤ ·.1) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, mem_row_iff, Finset.mem_filter, mem_cells]
    rcases i with _ | i <;> simp
  have hdisj : Disjoint (D.row 0) (D.cells.filter (1 ≤ ·.1)) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rw [mem_row_iff] at hc1
    rw [Finset.mem_filter] at hc2
    omega
  have hinj : Set.InjOn (fun c : ℕ × ℕ => (c.1 - 1, c.2)) ↑(D.cells.filter (1 ≤ ·.1)) := by
    intro a ha b hb heq
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (by omega) heq.2
  have hcard_sh : (shiftRow D).card = (D.cells.filter (1 ≤ ·.1)).card :=
    Finset.card_image_of_injOn hinj
  have hcard_D : D.card = (D.row 0).card + (D.cells.filter (1 ≤ ·.1)).card := by
    change D.cells.card = _
    conv_lhs => rw [hpart]
    exact Finset.card_union_of_disjoint hdisj
  rw [card_row_eq_rowLen] at hcard_D
  omega

private theorem hookLength_shiftRow (D : YoungDiagram) {i j : ℕ} (h : (i, j) ∈ shiftRow D) :
    (shiftRow D).hookLength (i, j) = D.hookLength (i + 1, j) := by
  have hcol : 1 ≤ D.colLen j := by
    have := mem_iff_lt_colLen.mp (mem_shiftRow.mp h); omega
  simp only [hookLength_def, armLength_def, legLength_def, rowLen_shiftRow, colLen_shiftRow]
  omega

/-- Product of hook lengths of `D` factors into `shiftRow D` and row 0 of `D`. -/
private theorem prod_hookLength_eq_shiftRow_mul_row0 (D : YoungDiagram) :
    ∏ c ∈ D.cells, D.hookLength c =
      (∏ c ∈ (shiftRow D).cells, (shiftRow D).hookLength c) *
        ∏ j ∈ Finset.range (D.rowLen 0), D.hookLength (0, j) := by
  have hpart : D.cells = D.cells.filter (1 ≤ ·.1) ∪ D.row 0 := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, mem_row_iff, Finset.mem_filter, mem_cells]
    rcases i with _ | i <;> simp
  have hdisj : Disjoint (D.cells.filter (1 ≤ ·.1)) (D.row 0) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rw [Finset.mem_filter] at hc1
    rw [mem_row_iff] at hc2
    omega
  conv_lhs => rw [hpart]
  rw [Finset.prod_union hdisj]
  congr 1
  · refine Finset.prod_bij (fun c _ => (c.1 - 1, c.2)) ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      exact (mem_cells _).mpr (mem_shiftRow.mpr (by
        have h1 : c.1 - 1 + 1 = c.1 := by omega
        rw [h1]; exact (mem_cells _).mp hc.1))
    · intro a ha b hb heq
      rw [Finset.mem_filter] at ha hb
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) heq.2
    · intro b hb
      refine ⟨(b.1 + 1, b.2), Finset.mem_filter.mpr
        ⟨(mem_cells _).mpr (mem_shiftRow.mp ((mem_cells _).mp hb)), by omega⟩, by simp⟩
    · intro c hc
      rw [Finset.mem_filter] at hc
      have hmem : (c.1 - 1, c.2) ∈ shiftRow D := mem_shiftRow.mpr (by
        have h1 : c.1 - 1 + 1 = c.1 := by omega
        rw [h1]; exact (mem_cells _).mp hc.1)
      rw [hookLength_shiftRow D hmem]
      have h1 : c.1 - 1 + 1 = c.1 := by omega
      rw [h1]
  · have hrow0 : D.row 0 = (Finset.range (D.rowLen 0)).image fun j => (0, j) := by
      ext ⟨i, j⟩
      simp only [mem_row_iff, mem_iff_lt_rowLen, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨hj, rfl⟩; exact ⟨j, hj, rfl, rfl⟩
      · rintro ⟨k, hk, rfl, rfl⟩; exact ⟨hk, rfl⟩
    rw [hrow0, Finset.prod_image (by intro a _ b _ h; simpa using h)]

/-- Upper bound on `standardCount ν` in terms of `shiftRow ν`:
`f^ν ≤ (ν.card).choose (ν.rowLen 0) * f^{shiftRow ν}`. -/
private theorem standardCount_le_choose_mul_shiftRow (ν : YoungDiagram) :
    TauCeti.standardCount ν ≤ ν.card.choose (ν.rowLen 0) * TauCeti.standardCount (shiftRow ν) := by
  have hHL_ν := TauCeti.standardCount_mul_prod_hookLength ν
  have hHL_sh := TauCeti.standardCount_mul_prod_hookLength (shiftRow ν)
  rw [prod_hookLength_eq_shiftRow_mul_row0] at hHL_ν
  have hrow0_ge : (ν.rowLen 0)! ≤ ∏ j ∈ Finset.range (ν.rowLen 0), ν.hookLength (0, j) := by
    rw [← prod_range_sub_eq_factorial]
    refine Finset.prod_le_prod fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp only [hookLength_def, armLength_def]
    omega
  have hcard_sh := card_shiftRow_add_rowLen_zero ν
  have hchoose : ν.card.choose (ν.rowLen 0) * (ν.rowLen 0)! * (shiftRow ν).card ! = ν.card ! := by
    have h1 : ν.card - ν.rowLen 0 = (shiftRow ν).card := by omega
    have h := Nat.choose_mul_factorial_mul_factorial (n := ν.card) (k := ν.rowLen 0) (by omega)
    rw [h1] at h
    exact h
  set P_sh := ∏ c ∈ (shiftRow ν).cells, (shiftRow ν).hookLength c
  have hP_pos : 0 < P_sh := Finset.prod_pos fun c _ => hookLength_pos (shiftRow ν) c
  have hfac_pos : 0 < (ν.rowLen 0)! * (shiftRow ν).card ! :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hkey :
      TauCeti.standardCount ν * (P_sh * ((ν.rowLen 0)! * (shiftRow ν).card !)) ≤
        (ν.card.choose (ν.rowLen 0) * TauCeti.standardCount (shiftRow ν)) *
          (P_sh * ((ν.rowLen 0)! * (shiftRow ν).card !)) := by
    calc
      TauCeti.standardCount ν * (P_sh * ((ν.rowLen 0)! * (shiftRow ν).card !))
        = (TauCeti.standardCount ν * (P_sh * (ν.rowLen 0)!)) * (shiftRow ν).card ! := by ring
      _ ≤ (TauCeti.standardCount ν *
            (P_sh * ∏ j ∈ Finset.range (ν.rowLen 0), ν.hookLength (0, j))) *
            (shiftRow ν).card ! := by
          gcongr
      _ = ν.card ! * (shiftRow ν).card ! := by rw [hHL_ν]
      _ = (ν.card.choose (ν.rowLen 0) * (ν.rowLen 0)! * (shiftRow ν).card !) *
            (TauCeti.standardCount (shiftRow ν) * P_sh) := by rw [← hchoose, hHL_sh]
      _ = (ν.card.choose (ν.rowLen 0) * TauCeti.standardCount (shiftRow ν)) *
            (P_sh * ((ν.rowLen 0)! * (shiftRow ν).card !)) := by ring
  exact Nat.le_of_mul_le_mul_right hkey (Nat.mul_pos hP_pos hfac_pos)

/-- Lower bound on `standardCount D` in terms of `shiftRow D`:
`f^{shiftRow D} * (D.card - D.rowLen 1).choose (shiftRow D).card ≤ f^D`. -/
private theorem shiftRow_mul_choose_le_standardCount (D : YoungDiagram) :
    TauCeti.standardCount (shiftRow D) *
        (D.card - D.rowLen 1).choose (shiftRow D).card ≤
      TauCeti.standardCount D := by
  have hcard_sh := card_shiftRow_add_rowLen_zero D
  set d := (shiftRow D).card
  set w := D.rowLen 1
  set L := D.rowLen 0
  have hw_le_d : w ≤ d := by
    have h1 := rowLen_zero_add_one_le_card D; omega
  have hw_le_L : w ≤ L := D.rowLen_anti 0 1 (Nat.zero_le 1)
  have hHL_D := TauCeti.standardCount_mul_prod_hookLength D
  have hHL_sh := TauCeti.standardCount_mul_prod_hookLength (shiftRow D)
  rw [prod_hookLength_eq_shiftRow_mul_row0] at hHL_D
  set P_sh := ∏ c ∈ (shiftRow D).cells, (shiftRow D).hookLength c
  set P_0 := ∏ j ∈ Finset.range L, D.hookLength (0, j)
  have hsplit : Finset.range L = Finset.range w ∪ Finset.Ico w L := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range w) (Finset.Ico w L) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2; rw [Finset.mem_range] at hj1; rw [Finset.mem_Ico] at hj2; omega
  have hP0_le : P_0 * (D.card - w)! ≤ D.card ! * (L - w)! := by
    have hprod_eq : P_0 =
        (∏ j ∈ Finset.range w, D.hookLength (0, j)) *
          (∏ j ∈ Finset.Ico w L, D.hookLength (0, j)) := by
      change ∏ j ∈ Finset.range L, D.hookLength (0, j) = _
      rw [hsplit, Finset.prod_union hdisj]
    have hleft : ∏ j ∈ Finset.range w, D.hookLength (0, j) ≤
        ∏ j ∈ Finset.range w, (D.card - j) := by
      refine Finset.prod_le_prod fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hcol_le : D.colLen j - 1 ≤ d := by
        have h1 : D.colLen j ≤ D.colLen 0 := D.colLen_anti 0 j (Nat.zero_le j)
        have h2 := colLen_zero_sub_one_le_card_sub_rowLen_zero D
        omega
      simp only [hookLength_def, armLength_def, legLength_def]
      omega
    have hright : ∏ j ∈ Finset.Ico w L, D.hookLength (0, j) = (L - w)! := by
      have hcongr : ∏ j ∈ Finset.Ico w L, D.hookLength (0, j) =
          ∏ j ∈ Finset.Ico w (w + (L - w)), (w + (L - w) - j) := by
        have hLw : w + (L - w) = L := by omega
        rw [hLw]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hcol1 : D.colLen j = 1 := by
          have hge : 1 ≤ D.colLen j := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hj.2)
          have hle : D.colLen j ≤ 1 := by
            by_contra hgt
            push Not at hgt
            have : j < D.rowLen 1 := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
            omega
          omega
        simp only [hookLength_def, armLength_def, legLength_def, hcol1]
        omega
      rw [hcongr]
      exact prod_Ico_sub_eq_factorial w (L - w)
    have hdesc := prod_range_sub_mul_factorial (m := D.card) (r := w) (by omega)
    calc
      P_0 * (D.card - w)!
        = ((∏ j ∈ Finset.range w, D.hookLength (0, j)) * (D.card - w)!) *
            (∏ j ∈ Finset.Ico w L, D.hookLength (0, j)) := by rw [hprod_eq]; ring
      _ ≤ ((∏ j ∈ Finset.range w, (D.card - j)) * (D.card - w)!) * (L - w)! := by
          rw [hright]; gcongr
      _ = D.card ! * (L - w)! := by rw [hdesc]
  have hchoose : (D.card - w).choose d * d ! * (L - w)! = (D.card - w)! := by
    have h1 : D.card - w - d = L - w := by omega
    have h := Nat.choose_mul_factorial_mul_factorial (n := D.card - w) (k := d) (by omega)
    rw [h1] at h
    exact h
  have hP0_choose : P_0 * ((D.card - w).choose d * d !) ≤ D.card ! := by
    have h1 : P_0 * ((D.card - w).choose d * d !) * (L - w)! ≤ D.card ! * (L - w)! := by
      calc
        P_0 * ((D.card - w).choose d * d !) * (L - w)!
          = P_0 * ((D.card - w).choose d * d ! * (L - w)!) := by ring
        _ = P_0 * (D.card - w)! := by rw [hchoose]
        _ ≤ D.card ! * (L - w)! := hP0_le
    exact Nat.le_of_mul_le_mul_right h1 (Nat.factorial_pos _)
  have hP_pos : 0 < P_sh * P_0 :=
    Nat.mul_pos (Finset.prod_pos fun c _ => hookLength_pos (shiftRow D) c)
      (Finset.prod_pos fun j _ => hookLength_pos D (0, j))
  have hkey :
      (TauCeti.standardCount (shiftRow D) * (D.card - w).choose d) * (P_sh * P_0) ≤
        TauCeti.standardCount D * (P_sh * P_0) := by
    calc
      (TauCeti.standardCount (shiftRow D) * (D.card - w).choose d) * (P_sh * P_0)
        = P_0 * ((D.card - w).choose d * (TauCeti.standardCount (shiftRow D) * P_sh)) := by ring
      _ = P_0 * ((D.card - w).choose d * d !) := by rw [hHL_sh]
      _ ≤ D.card ! := hP0_choose
      _ = TauCeti.standardCount D * (P_sh * P_0) := hHL_D.symm
  exact Nat.le_of_mul_le_mul_right hkey hP_pos

/-- Type 3 emptiness: if `0 ∈ D.rimHookRows ν` and `1 ∈ D.rimHookRows ν` for
`ν ∈ rimHookRemovals D r`, then `D.card - 2 * (D.card - D.rowLen 0) < r`. -/
theorem lt_of_type3_rimHook {D ν : YoungDiagram} {r : ℕ}
    (hν : ν ∈ rimHookRemovals D r) (h0 : 0 ∈ D.rimHookRows ν) (h1 : 1 ∈ D.rimHookRows ν) :
    D.card - 2 * (D.card - D.rowLen 0) < r := by
  obtain ⟨hrim, hcard⟩ := mem_rimHookRemovals.mp hν
  have hlt0 : ν.rowLen 0 < D.rowLen 0 := mem_rimHookRows.mp h0
  have hrow0 : ν.rowLen 0 + 1 = D.rowLen 1 :=
    (hrim.rowLen_succ 0 hlt0 (mem_rimHookRows.mp h1)).symm
  have hrow1_le : D.rowLen 1 ≤ D.card - D.rowLen 0 := by
    have := rowLen_zero_add_one_le_card D; omega
  have hsh_le : (shiftRow ν).card ≤ (shiftRow D).card :=
    Finset.card_le_card (shiftRow_mono hrim.le)
  have hD_sh := card_shiftRow_add_rowLen_zero D
  have hν_sh := card_shiftRow_add_rowLen_zero ν
  omega

/-- Type 3 sum bound: when `2 ≤ d` and `1000 * d ≤ D.card` (where `d = D.card - D.rowLen 0`),
the sum of `f^ν` over Type 3 rim-hook removals `ν ∈ rimHookRemovals D r` (`0, 1 ∈ D.rimHookRows ν`)
is at most `(d : ℝ) * (1 / 200 : ℝ) ^ d * f^D`. -/
theorem sum_standardCount_type3_le {D : YoungDiagram} {r : ℕ}
    (hd2 : 2 ≤ D.card - D.rowLen 0) (hd_small : 1000 * (D.card - D.rowLen 0) ≤ D.card) :
    ∑ ν ∈ (rimHookRemovals D r).filter (fun ν => 0 ∈ D.rimHookRows ν ∧ 1 ∈ D.rimHookRows ν),
        (TauCeti.standardCount ν : ℝ) ≤
      ((D.card - D.rowLen 0 : ℕ) : ℝ) * (1 / 200 : ℝ) ^ (D.card - D.rowLen 0) *
        (TauCeti.standardCount D : ℝ) := by
  set d := D.card - D.rowLen 0
  set T3 := (rimHookRemovals D r).filter (fun ν => 0 ∈ D.rimHookRows ν ∧ 1 ∈ D.rimHookRows ν)
  have hcard_shD : (shiftRow D).card = d := by
    have := card_shiftRow_add_rowLen_zero D; omega
  -- Step 1: Bound the number of Type 3 diagrams by `d` via `maxRow ν ∈ Icc 1 d`.
  have hT3_card : T3.card ≤ d := by
    let maxRow : YoungDiagram → ℕ := fun ν =>
      if h : (D.rimHookRows ν).Nonempty then (D.rimHookRows ν).max' h else 0
    have hmaps : Set.MapsTo maxRow ↑T3 ↑(Finset.Icc 1 d) := by
      intro ν hν
      simp only [Finset.mem_coe, T3, Finset.mem_filter] at hν
      obtain ⟨hrim, _⟩ := mem_rimHookRemovals.mp hν.1
      have hne := hrim.rimHookRows_nonempty
      obtain ⟨a, b, hab_le, hab⟩ := hrim.exists_rimHookRows_eq_Icc
      have hb_lt : b < D.colLen 0 := hrim.lt_colLen_of_rimHookRows_eq_Icc hab
      have hcol_le := colLen_zero_sub_one_le_card_sub_rowLen_zero D
      have h1_mem : 1 ∈ Finset.Icc a b := by rw [← hab]; exact hν.2.2
      have h1_le_b : 1 ≤ b := (Finset.mem_Icc.mp h1_mem).2
      have hmax : maxRow ν = b := by
        simp only [maxRow, hne, ↓reduceDIte]
        refine le_antisymm ?_ ?_
        · have hmem : (D.rimHookRows ν).max' hne ∈ Finset.Icc a b := by
            rw [← hab]; exact Finset.max'_mem _ hne
          exact (Finset.mem_Icc.mp hmem).2
        · refine Finset.le_max' _ b ?_
          rw [hab]; exact Finset.mem_Icc.mpr ⟨hab_le, le_rfl⟩
      rw [hmax, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨h1_le_b, by omega⟩
    have hinj : Set.InjOn maxRow ↑T3 := by
      intro ν₁ hν₁ ν₂ hν₂ heq
      simp only [Finset.mem_coe, T3, Finset.mem_filter] at hν₁ hν₂
      obtain ⟨hrim₁, hcard₁⟩ := mem_rimHookRemovals.mp hν₁.1
      obtain ⟨hrim₂, hcard₂⟩ := mem_rimHookRemovals.mp hν₂.1
      obtain ⟨a₁, b₁, hab₁_le, hab₁⟩ := hrim₁.exists_rimHookRows_eq_Icc
      obtain ⟨a₂, b₂, hab₂_le, hab₂⟩ := hrim₂.exists_rimHookRows_eq_Icc
      have ha₁ : a₁ = 0 := by
        have h0 : 0 ∈ Finset.Icc a₁ b₁ := by rw [← hab₁]; exact hν₁.2.1
        have := Finset.mem_Icc.mp h0; omega
      have ha₂ : a₂ = 0 := by
        have h0 : 0 ∈ Finset.Icc a₂ b₂ := by rw [← hab₂]; exact hν₂.2.1
        have := Finset.mem_Icc.mp h0; omega
      subst ha₁; subst ha₂
      have hm₁ : maxRow ν₁ = b₁ := by
        have hne₁ := hrim₁.rimHookRows_nonempty
        simp only [maxRow, hne₁, ↓reduceDIte]
        refine le_antisymm ?_ ?_
        · have hmem : (D.rimHookRows ν₁).max' hne₁ ∈ Finset.Icc 0 b₁ := by
            rw [← hab₁]; exact Finset.max'_mem _ hne₁
          exact (Finset.mem_Icc.mp hmem).2
        · refine Finset.le_max' _ b₁ ?_
          rw [hab₁]; exact Finset.mem_Icc.mpr ⟨hab₁_le, le_rfl⟩
      have hm₂ : maxRow ν₂ = b₂ := by
        have hne₂ := hrim₂.rimHookRows_nonempty
        simp only [maxRow, hne₂, ↓reduceDIte]
        refine le_antisymm ?_ ?_
        · have hmem : (D.rimHookRows ν₂).max' hne₂ ∈ Finset.Icc 0 b₂ := by
            rw [← hab₂]; exact Finset.max'_mem _ hne₂
          exact (Finset.mem_Icc.mp hmem).2
        · refine Finset.le_max' _ b₂ ?_
          rw [hab₂]; exact Finset.mem_Icc.mpr ⟨hab₂_le, le_rfl⟩
      have hb_eq : b₁ = b₂ := by rw [← hm₁, ← hm₂, heq]
      subst hb_eq
      have hne_b : ∀ i, i ≠ b₁ → ν₁.rowLen i = ν₂.rowLen i := by
        intro i hi
        by_cases hlt : i < b₁
        · have h1 := hrim₁.rowLen_succ i
            (rowLen_lt_of_rimHookRows_eq_Icc hab₁ (Nat.zero_le i) (by omega))
            (rowLen_lt_of_rimHookRows_eq_Icc hab₁ (Nat.zero_le _) (by omega))
          have h2 := hrim₂.rowLen_succ i
            (rowLen_lt_of_rimHookRows_eq_Icc hab₂ (Nat.zero_le i) (by omega))
            (rowLen_lt_of_rimHookRows_eq_Icc hab₂ (Nat.zero_le _) (by omega))
          omega
        · have hnot1 : i ∉ D.rimHookRows ν₁ := by rw [hab₁, Finset.mem_Icc]; omega
          have hnot2 : i ∉ D.rimHookRows ν₂ := by rw [hab₂, Finset.mem_Icc]; omega
          have h1 := rowLen_eq_of_notMem_rimHookRows hrim₁.le hnot1
          have h2 := rowLen_eq_of_notMem_rimHookRows hrim₂.le hnot2
          rw [h1, h2]
      have hrow_b : ν₁.rowLen b₁ = ν₂.rowLen b₁ := by
        have h1 := hrim₁.card_add_rowLen hab₁
        have h2 := hrim₂.card_add_rowLen hab₂
        omega
      refine le_antisymm ?_ ?_
      · refine le_of_forall_rowLen_le fun i => ?_
        by_cases hi : i = b₁
        · subst hi; exact hrow_b.le
        · exact (hne_b i hi).le
      · refine le_of_forall_rowLen_le fun i => ?_
        by_cases hi : i = b₁
        · subst hi; exact hrow_b.ge
        · exact (hne_b i hi).ge
    calc
      T3.card ≤ (Finset.Icc 1 d).card := Finset.card_le_card_of_injOn maxRow hmaps hinj
      _ = d := by rw [Nat.card_Icc]; omega
  -- Step 2: Uniform bound `f^ν ≤ (1 / 200)^d * f^D` for each `ν ∈ T3`.
  have hterm : ∀ ν ∈ T3, (TauCeti.standardCount ν : ℝ) ≤
      (1 / 200 : ℝ) ^ d * (TauCeti.standardCount D : ℝ) := by
    intro ν hν
    obtain ⟨hrem, h0, h1⟩ := Finset.mem_filter.mp hν
    obtain ⟨hrim, _⟩ := mem_rimHookRemovals.mp hrem
    have hrow0 : ν.rowLen 0 + 1 = D.rowLen 1 :=
      (hrim.rowLen_succ 0 (mem_rimHookRows.mp h0) (mem_rimHookRows.mp h1)).symm
    have hw_le_d : D.rowLen 1 ≤ d := by
      have := rowLen_zero_add_one_le_card D; omega
    have hsh_le : shiftRow ν ≤ shiftRow D := shiftRow_mono hrim.le
    have hν_card_le : ν.card ≤ 2 * d := by
      have h1 := card_shiftRow_add_rowLen_zero ν
      have h2 : (shiftRow ν).card ≤ d := by
        rw [← hcard_shD]; exact Finset.card_le_card hsh_le
      omega
    have hfν_le : TauCeti.standardCount ν ≤ 4 ^ d * TauCeti.standardCount (shiftRow D) := by
      calc
        TauCeti.standardCount ν
          ≤ ν.card.choose (ν.rowLen 0) * TauCeti.standardCount (shiftRow ν) :=
            standardCount_le_choose_mul_shiftRow ν
        _ ≤ 2 ^ ν.card * TauCeti.standardCount (shiftRow D) := by
            refine Nat.mul_le_mul ?_ (standardCount_mono hsh_le)
            have hsum := Nat.sum_range_choose ν.card
            have hmem : ν.rowLen 0 ∈ Finset.range (ν.card + 1) := by
              rw [Finset.mem_range]
              have := rowLen_zero_add_one_le_card ν; omega
            have hle := Finset.single_le_sum (f := fun k => ν.card.choose k)
              (fun _ _ => Nat.zero_le _) hmem
            omega
        _ ≤ 2 ^ (2 * d) * TauCeti.standardCount (shiftRow D) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hν_card_le)
        _ = 4 ^ d * TauCeti.standardCount (shiftRow D) := by
            rw [pow_mul]; norm_num
    have hchoose_ge : (D.card - 2 * d) ^ d ≤ (D.card - D.rowLen 1).choose d * d ^ d := by
      have hdesc : (D.card - D.rowLen 1).choose d * d ! =
          ∏ t ∈ Finset.range d, (D.card - D.rowLen 1 - t) := by
        have h1 := Nat.choose_mul_factorial_mul_factorial (n := D.card - D.rowLen 1) (k := d)
          (by omega)
        have h2 := prod_range_sub_mul_factorial (m := D.card - D.rowLen 1) (r := d) (by omega)
        have h3 : (D.card - D.rowLen 1).choose d * d ! * (D.card - D.rowLen 1 - d)! =
            (∏ t ∈ Finset.range d, (D.card - D.rowLen 1 - t)) * (D.card - D.rowLen 1 - d)! := by
          rw [h1, h2]
        exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) h3
      have hfac_le : d ! ≤ d ^ d := Nat.factorial_le_pow d
      have hprod_ge : (D.card - 2 * d) ^ d ≤ ∏ t ∈ Finset.range d, (D.card - D.rowLen 1 - t) := by
        have hpow : (D.card - 2 * d) ^ d = ∏ _t ∈ Finset.range d, (D.card - 2 * d) := by simp
        rw [hpow]
        refine Finset.prod_le_prod fun t ht => ?_
        rw [Finset.mem_range] at ht
        omega
      calc
        (D.card - 2 * d) ^ d
          ≤ ∏ t ∈ Finset.range d, (D.card - D.rowLen 1 - t) := hprod_ge
        _ = (D.card - D.rowLen 1).choose d * d ! := hdesc.symm
        _ ≤ (D.card - D.rowLen 1).choose d * d ^ d := Nat.mul_le_mul_left _ hfac_le
    have hD_ge := shiftRow_mul_choose_le_standardCount D
    rw [hcard_shD] at hD_ge
    have hnat_bound :
        TauCeti.standardCount ν * (D.card - 2 * d) ^ d ≤
          (4 * d) ^ d * TauCeti.standardCount D := by
      calc
        TauCeti.standardCount ν * (D.card - 2 * d) ^ d
          ≤ (4 ^ d * TauCeti.standardCount (shiftRow D)) *
              ((D.card - D.rowLen 1).choose d * d ^ d) :=
            Nat.mul_le_mul hfν_le hchoose_ge
        _ = (4 * d) ^ d *
              (TauCeti.standardCount (shiftRow D) * (D.card - D.rowLen 1).choose d) := by
            rw [mul_pow]; ring
        _ ≤ (4 * d) ^ d * TauCeti.standardCount D := Nat.mul_le_mul_left _ hD_ge
    have hbase_le : (4 * d) * 200 ≤ D.card - 2 * d := by omega
    have h200 : TauCeti.standardCount ν * 200 ^ d ≤ TauCeti.standardCount D := by
      have h1 : TauCeti.standardCount ν * ((4 * d) ^ d * 200 ^ d) ≤
          (4 * d) ^ d * TauCeti.standardCount D := by
        calc
          TauCeti.standardCount ν * ((4 * d) ^ d * 200 ^ d)
            = TauCeti.standardCount ν * ((4 * d) * 200) ^ d := by rw [← mul_pow]
          _ ≤ TauCeti.standardCount ν * (D.card - 2 * d) ^ d :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase_le d)
          _ ≤ (4 * d) ^ d * TauCeti.standardCount D := hnat_bound
      have hpos : 0 < (4 * d) ^ d := Nat.pow_pos (by omega)
      have h2 : (TauCeti.standardCount ν * 200 ^ d) * (4 * d) ^ d ≤
          TauCeti.standardCount D * (4 * d) ^ d := by
        have h1' : TauCeti.standardCount ν * ((4 * d) ^ d * 200 ^ d) =
            (TauCeti.standardCount ν * 200 ^ d) * (4 * d) ^ d := by ring
        have h1'' : (4 * d) ^ d * TauCeti.standardCount D =
            TauCeti.standardCount D * (4 * d) ^ d := by ring
        omega
      exact Nat.le_of_mul_le_mul_right h2 hpos
    have h200R : (TauCeti.standardCount ν : ℝ) * (200 : ℝ) ^ d ≤ (TauCeti.standardCount D : ℝ) := by
      exact_mod_cast h200
    have hpos200 : (0 : ℝ) < (200 : ℝ) ^ d := by positivity
    rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hpos200]
    exact h200R
  calc
    ∑ ν ∈ T3, (TauCeti.standardCount ν : ℝ)
      ≤ ∑ _ν ∈ T3, ((1 / 200 : ℝ) ^ d * (TauCeti.standardCount D : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (T3.card : ℝ) * ((1 / 200 : ℝ) ^ d * (TauCeti.standardCount D : ℝ)) := by simp
    _ ≤ (d : ℝ) * ((1 / 200 : ℝ) ^ d * (TauCeti.standardCount D : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hT3_card
    _ = (d : ℝ) * (1 / 200 : ℝ) ^ d * (TauCeti.standardCount D : ℝ) := by ring

end PaperLib.Roichman
