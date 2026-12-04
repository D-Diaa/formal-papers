/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickDyadic
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickCarleson

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Polar Whitney Grid, Refined Cells, and Sharp-Tile Carleson Packing

This module establishes (under standard Lean axioms) the dyadic polar Whitney geometry and
Littlewood–Paley sharp-tile Carleson packing theory on the open unit disc `ball 0 1`:

## Main definitions

* `PaperLib.Complex.WickTiles.CoarseTile`: coarse dyadic polar Whitney tiles at radial level
  `n ≥ 1` (`[1 - 2^{-n}, 1 - 2^{-(n+1)}]`) and angular dyadic interval of width `(π / 4) * 2^{-n}`.
* `PaperLib.Complex.WickTiles.extrudedCoarseSet`: radially extruded coarse tile
  `[1 - 2^{-K₀}, 1 + σ]` over an angular interval at cutoff level `K₀`.
* `PaperLib.Complex.WickTiles.RefCell`: dyadically refined polar cells parameterized by an
  explicit refinement exponent `m : ℕ` (refinement factor `2 ^ m`), with inner annulus (`band = 0`)
  and dyadic bands (`band ≥ 1`), validity, touching, boundary-cell predicate `RefCell.isBdy`, and
  coarse parent `RefCell.parentCoarse`.
* `PaperLib.Complex.WickTiles.isSharp` and `PaperLib.Complex.WickTiles.sharpConst`: `(lo, hi)`-sharp
  coarse tiles and the Littlewood–Paley sharp-tile Carleson packing constant `sharpConst (hi - lo)`.
* `PaperLib.Complex.WickTiles.RefinedCarlesonDomain`: general refined polar grid domain bundle
  parameterized by refinement exponent `m`, separation thresholds `ε, α`, oscillation bound `η`,
  function `f`, and boundary/coarse Carleson constants `K_bdy, K_coarse`.

## Main results

* `PaperLib.Complex.WickTiles.sharp_carleson_packing`: proves via the Mean Value Theorem, Cauchy's
  derivative bound, bounded ball multiplicity (`≤ 248`), and
  `WickCarleson.isDiscCarlesonWith_one_sub_sq_mul_deriv_sq` that `(lo, hi)`-sharp coarse tiles
  form a Carleson-packed family with constant `sharpConst (hi - lo)`.
* `PaperLib.Complex.WickTiles.osc_le_on_validCell`: proves `‖f z - f w‖ ≤ 3 / 2 ^ m` on every
  valid refined cell.
* `PaperLib.Complex.WickTiles.exists_fine_maxLevel`: produces a cutoff level `K₀ ≥ 1` and extrusion
  margin `σ = min (σ_max / 2) (2^{-(K₀+2)})` on which every extruded coarse tile has oscillation
  at most `η`.

## References

* L. Carleson, *Interpolations by bounded analytic functions and the corona problem*,
  Ann. of Math. **76** (1962), 547–559, DOI `10.2307/1970375`.
* S. Treil, *The stable rank of the algebra `H∞` equals 1*,
  J. Funct. Anal. **109** (1992), 130–154, DOI `10.1016/0022-1236(92)90015-b`.
* J. B. Garnett, *Bounded Analytic Functions*, Springer, 2007, DOI `10.1007/0-387-49763-3`.
* J. B. Garnett and D. E. Marshall, *Harmonic Measure*, Cambridge University Press, 2005,
  DOI `10.1017/cbo9780511546617`.
-/

public section

noncomputable section

open Complex Filter Metric MeasureTheory Real Set Topology
open scoped ENNReal NNReal ComplexConjugate

namespace PaperLib.Complex.WickTiles

open Complex.WickDbar Complex.WickCarleson Complex.WickDyadic

/-! ### Section 1: Coarse Tiles and Dyadically Refined Polar Cells -/

/-- A coarse Whitney polar tile at radial level `level ≥ 1`
(`r ∈ [1 - 2^{-level}, 1 - 2^{-(level+1)}]`) and angular dyadic index `idx < 2^(level + 3)`
(width `(π / 4) * 2^{-level}`). -/
structure CoarseTile where
  /-- Radial dyadic level `n ≥ 1`. -/
  level : ℕ
  /-- Angular index `j < 2^(level + 3)`. -/
  idx : ℕ
  deriving DecidableEq

namespace CoarseTile

/-- Bottom radius `1 - 2^{-level}` of a coarse tile. -/
@[expose] def rBot (T : CoarseTile) : ℝ := 1 - 1 / (2 : ℝ) ^ T.level

/-- Top radius `1 - 2^{-(level + 1)}` of a coarse tile. -/
@[expose] def rTop (T : CoarseTile) : ℝ := 1 - 1 / (2 : ℝ) ^ (T.level + 1)

/-- Dyadic angular interval of `T` (level `T.level + 3`, index `T.idx`). -/
@[expose] def angInt (T : CoarseTile) : DyadicInt := ⟨T.level + 3, (T.idx : ℤ)⟩

/-- Midpoint angle of `T`. -/
@[expose] def midAng (T : CoarseTile) : ℝ := (T.angInt.left + T.angInt.right) / 2

/-- Closed polar rectangle of `T` inside `ball 0 1`. -/
@[expose] def toSet (T : CoarseTile) : Set ℂ :=
  {z : ℂ | ∃ r ∈ Icc T.rBot T.rTop, ∃ θ ∈ T.angInt.toIcc, z = polar r θ}

/-- Validity predicate for coarse tiles up to depth `K₀`. -/
@[expose] def valid (K₀ : ℕ) (T : CoarseTile) : Prop :=
  1 ≤ T.level ∧ T.level ≤ K₀ ∧ T.idx < 2 ^ (T.level + 3)

/-- Finite set of all valid coarse tiles at levels `1 ≤ n ≤ K₀`. -/
@[expose] def allTiles (K₀ : ℕ) : Finset CoarseTile :=
  (Finset.Icc 1 K₀).biUnion fun n ↦
    (Finset.range (2 ^ (n + 3))).image (fun j ↦ ⟨n, j⟩)

lemma mem_allTiles_iff {K₀ : ℕ} {T : CoarseTile} :
    T ∈ allTiles K₀ ↔ T.valid K₀ := by
  simp only [allTiles, valid, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨n, ⟨hn1, hn2⟩, j, hj, rfl⟩
    exact ⟨hn1, hn2, hj⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨T.level, ⟨h1, h2⟩, T.idx, h3, rfl⟩

lemma angInt_len (T : CoarseTile) : T.angInt.len = (π / 4) / (2 : ℝ) ^ T.level := by
  change 2 * π / (2 : ℝ) ^ (T.level + 3) = (π / 4) / (2 : ℝ) ^ T.level
  rw [pow_add]; ring

lemma rBot_nonneg (T : CoarseTile) : 0 ≤ T.rBot := by
  unfold rBot
  have h : (1 : ℝ) ≤ (2 : ℝ) ^ T.level := one_le_pow₀ (by norm_num)
  rw [sub_nonneg, div_le_one (by positivity)]
  exact h

lemma half_le_rBot {T : CoarseTile} (h1 : 1 ≤ T.level) : (1 / 2 : ℝ) ≤ T.rBot := by
  unfold rBot
  have h : (2 : ℝ) ≤ (2 : ℝ) ^ T.level := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ T.level := pow_le_pow_right₀ (by norm_num) h1
  have hd : 1 / (2 : ℝ) ^ T.level ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h
  linarith

lemma rBot_lt_rTop (T : CoarseTile) : T.rBot < T.rTop := by
  unfold rBot rTop
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (T.level + 1) := by positivity
  have heq : 1 / (2 : ℝ) ^ T.level = 2 * (1 / (2 : ℝ) ^ (T.level + 1)) := by
    rw [pow_succ]; ring
  linarith

lemma rTop_lt_one (T : CoarseTile) : T.rTop < 1 := by
  unfold rTop
  have : (0 : ℝ) < 1 / (2 : ℝ) ^ (T.level + 1) := by positivity
  linarith

lemma rTop_sub_rBot (T : CoarseTile) : T.rTop - T.rBot = 1 / (2 : ℝ) ^ (T.level + 1) := by
  unfold rBot rTop; rw [pow_succ]; ring

lemma toSet_subset_closedBall (T : CoarseTile) : T.toSet ⊆ closedBall (0 : ℂ) T.rTop := by
  rintro z ⟨r, hr, θ, _, rfl⟩
  rw [mem_closedBall_zero_iff, norm_polar (T.rBot_nonneg.trans hr.1)]
  exact hr.2

lemma toSet_subset_ball_one (T : CoarseTile) : T.toSet ⊆ ball (0 : ℂ) 1 :=
  T.toSet_subset_closedBall.trans (closedBall_subset_ball T.rTop_lt_one)

lemma midAng_mem_toIcc (T : CoarseTile) : T.midAng ∈ T.angInt.toIcc := by
  have hlt := T.angInt.left_lt_right
  refine ⟨by unfold midAng; linarith, by unfold midAng; linarith⟩

lemma abs_sub_midAng_le {T : CoarseTile} {θ : ℝ} (hθ : θ ∈ T.angInt.toIcc) :
    |θ - T.midAng| ≤ T.angInt.len / 2 := by
  have hlen := T.angInt.right_sub_left
  unfold midAng
  rw [abs_le]
  constructor <;> linarith [hθ.1, hθ.2]

end CoarseTile

/-- Radially extruded coarse tile `[1 - 2^{-K₀}, 1 + σ]` over angular interval `I(K₀, j)`. -/
@[expose] def extrudedCoarseSet (K₀ : ℕ) (σ : ℝ) (j : ℕ) : Set ℂ :=
  {z : ℂ | ∃ r ∈ Icc (1 - 1 / (2 : ℝ) ^ K₀) (1 + σ),
    ∃ θ ∈ (CoarseTile.angInt ⟨K₀, j⟩).toIcc, z = polar r θ}

/-- A refined polar grid cell at dyadic refinement exponent `m` (refinement factor `2 ^ m`):
- `band = 0`: inner annulus `[1 / (2 * 2 ^ m), 1 / 2]` with `2 ≤ row < 2 * 2 ^ m`,
  `col < 16 * 2 ^ m`;
- `band = n ≥ 1`: level-`n` dyadic ring with `0 ≤ row < 2 ^ m`,
  `col < 2 ^ (n + 3) * 2 ^ m`. -/
structure RefCell where
  /-- Band index (`0` for inner annulus, `n ≥ 1` for dyadic level `n`). -/
  band : ℕ
  /-- Radial sub-row index. -/
  row : ℕ
  /-- Angular sub-column index. -/
  col : ℕ
  deriving DecidableEq

namespace RefCell

/-- Number of angular sub-columns in band `b` at refinement exponent `m`. -/
@[expose] def colCount (m b : ℕ) : ℕ :=
  if b = 0 then 16 * 2 ^ m else 2 ^ (b + 3) * 2 ^ m

/-- Dyadic exponent `k` such that `colCount m b = 2 ^ k`. -/
@[expose] def colExp (m b : ℕ) : ℕ :=
  if b = 0 then m + 4 else b + 3 + m

lemma colCount_eq_two_pow (m b : ℕ) : colCount m b = 2 ^ colExp m b := by
  unfold colCount colExp
  split_ifs
  · rw [pow_add]; ring
  · rw [pow_add, pow_add]; ring

lemma colCount_zero_eq_one (m : ℕ) : colCount m 0 = colCount m 1 := by
  simp [colCount]

lemma colCount_succ (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    colCount m (n + 1) = 2 * colCount m n := by
  have h1 : n + 1 ≠ 0 := by omega
  have h0 : n ≠ 0 := by omega
  simp only [colCount, h1, h0, ↓reduceIte]
  rw [show n + 1 + 3 = (n + 3) + 1 by omega, pow_succ]
  ring

/-- Bottom radius of a refined cell `S` at refinement exponent `m`. -/
@[expose] def rBot (m : ℕ) (S : RefCell) : ℝ :=
  if S.band = 0 then (S.row : ℝ) / (4 * ((2 ^ m : ℕ) : ℝ))
  else 1 - 1 / (2 : ℝ) ^ S.band + (S.row : ℝ) / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ))

/-- Top radius of a refined cell `S` at refinement exponent `m`. -/
@[expose] def rTop (m : ℕ) (S : RefCell) : ℝ :=
  if S.band = 0 then ((S.row + 1 : ℕ) : ℝ) / (4 * ((2 ^ m : ℕ) : ℝ))
  else 1 - 1 / (2 : ℝ) ^ S.band +
    ((S.row + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ))

/-- Dyadic angular interval of a refined cell `S` at refinement exponent `m`. -/
@[expose] def angInt (m : ℕ) (S : RefCell) : DyadicInt :=
  ⟨colExp m S.band, (S.col : ℤ)⟩

/-- Closed polar rectangle of a refined cell `S` at refinement exponent `m`. -/
@[expose] def toSet (m : ℕ) (S : RefCell) : Set ℂ :=
  {z : ℂ | ∃ r ∈ Icc (S.rBot m) (S.rTop m), ∃ θ ∈ (S.angInt m).toIcc, z = polar r θ}

/-- Validity predicate for refined cells up to depth `K₀` at refinement exponent `m`. -/
@[expose] def valid (m K₀ : ℕ) (S : RefCell) : Prop :=
  S.band ≤ K₀ ∧ S.col < colCount m S.band ∧
    (if S.band = 0 then 2 ≤ S.row ∧ S.row < 2 * 2 ^ m else S.row < 2 ^ m)

/-- Two refined cells touch if their closed polar rectangles at refinement exponent `m`
intersect. -/
@[expose] def touching (m : ℕ) (S S' : RefCell) : Prop :=
  (S.toSet m ∩ S'.toSet m).Nonempty

/-- Boundary layer of a refined domain `inDom`: valid cells inside `inDom` touching some valid
cell outside `inDom`. -/
@[expose] def isBdy (m K₀ : ℕ) (inDom : RefCell → Prop) (S : RefCell) : Prop :=
  S.valid m K₀ ∧ inDom S ∧ ∃ S', S'.valid m K₀ ∧ S.touching m S' ∧ ¬ inDom S'

/-- Coarse parent tile of a refined cell in band `n ≥ 1` at refinement exponent `m`. -/
@[expose] def parentCoarse (m : ℕ) (S : RefCell) : CoarseTile :=
  ⟨S.band, S.col / 2 ^ m⟩

lemma rBot_nonneg (m : ℕ) (S : RefCell) : 0 ≤ S.rBot m := by
  unfold rBot
  split_ifs
  · positivity
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ S.band := one_le_pow₀ (by norm_num)
    have h2 : 1 / (2 : ℝ) ^ S.band ≤ 1 := (div_le_one (by positivity)).mpr h1
    have h3 : 0 ≤ (S.row : ℝ) / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ)) := by positivity
    linarith

lemma rTop_sub_rBot (m : ℕ) (S : RefCell) :
    S.rTop m - S.rBot m =
      if S.band = 0 then 1 / (4 * ((2 ^ m : ℕ) : ℝ))
      else 1 / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ)) := by
  unfold rTop rBot
  split_ifs <;> push_cast <;> ring

lemma rBot_lt_rTop (m : ℕ) (S : RefCell) : S.rBot m < S.rTop m := by
  have hN : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hsub := S.rTop_sub_rBot m
  split_ifs at hsub
  · have : 0 < 1 / (4 * ((2 ^ m : ℕ) : ℝ)) := by positivity
    linarith
  · have : 0 < 1 / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ)) := by positivity
    linarith

lemma rTop_le_half_of_band_zero {m K₀ : ℕ} {S : RefCell}
    (hV : S.valid m K₀) (hb : S.band = 0) : S.rTop m ≤ 1 / 2 := by
  have hN : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hrow : S.row + 1 ≤ 2 * 2 ^ m := by
    have := hV.2.2; simp only [hb, ↓reduceIte] at this; omega
  have hrowR : ((S.row + 1 : ℕ) : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hrow
  unfold rTop; simp only [hb, ↓reduceIte]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma angInt_bounds_parentCoarse {m : ℕ} {S : RefCell} (hb : 1 ≤ S.band) :
    (S.parentCoarse m).angInt.left ≤ (S.angInt m).left ∧
    (S.angInt m).right ≤ (S.parentCoarse m).angInt.right := by
  have hb0 : S.band ≠ 0 := by omega
  have hNpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hpow : (2 : ℝ) ^ (S.angInt m).level =
      ((2 ^ m : ℕ) : ℝ) * (2 : ℝ) ^ (S.parentCoarse m).angInt.level := by
    simp only [parentCoarse, CoarseTile.angInt, angInt, colExp, hb0, ↓reduceIte]
    rw [pow_add]; push_cast; ring
  have hlen : (S.parentCoarse m).angInt.len = ((2 ^ m : ℕ) : ℝ) * (S.angInt m).len := by
    change 2 * π / (2 : ℝ) ^ (S.parentCoarse m).angInt.level =
      ((2 ^ m : ℕ) : ℝ) * (2 * π / (2 : ℝ) ^ (S.angInt m).level)
    rw [hpow]
    have h1 : (2 : ℝ) ^ (S.parentCoarse m).angInt.level ≠ 0 := by positivity
    field_simp [hNpos.ne', h1]
  have hdiv_le : (S.col / 2 ^ m) * 2 ^ m ≤ S.col := Nat.div_mul_le_self S.col (2 ^ m)
  have hlt_div : S.col + 1 ≤ (S.col / 2 ^ m + 1) * 2 ^ m := by
    have h1 := Nat.lt_div_mul_add (a := S.col) (Nat.two_pow_pos m)
    rw [add_mul, one_mul]; omega
  refine ⟨?_, ?_⟩
  · change ((S.col / 2 ^ m : ℕ) : ℝ) * (S.parentCoarse m).angInt.len ≤
      ((S.col : ℕ) : ℝ) * (S.angInt m).len
    rw [hlen, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (S.angInt m).len_pos.le
    exact_mod_cast hdiv_le
  · change (((S.col : ℤ) + 1 : ℤ) : ℝ) * (S.angInt m).len ≤
      ((((S.col / 2 ^ m : ℕ) : ℤ) + 1 : ℤ) : ℝ) * (S.parentCoarse m).angInt.len
    rw [hlen, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (S.angInt m).len_pos.le
    have hcast : ((S.col + 1 : ℕ) : ℝ) ≤ (((S.col / 2 ^ m + 1) * 2 ^ m : ℕ) : ℝ) := by
      exact_mod_cast hlt_div
    push_cast at hcast ⊢
    exact hcast

lemma angInt_subset_parentCoarse {m : ℕ} {S : RefCell} (hb : 1 ≤ S.band) :
    (S.angInt m).toSet ⊆ (S.parentCoarse m).angInt.toSet := by
  obtain ⟨hcl, hcr⟩ := angInt_bounds_parentCoarse (m := m) hb
  exact fun θ hθ ↦ ⟨hcl.trans hθ.1, hθ.2.trans_le hcr⟩

lemma toSet_subset_parentCoarse {m K₀ : ℕ} {S : RefCell}
    (hV : S.valid m K₀) (hb : 1 ≤ S.band) :
    S.toSet m ⊆ (S.parentCoarse m).toSet := by
  have hb0 : S.band ≠ 0 := by omega
  have hrow : S.row < 2 ^ m := by
    have := hV.2.2; simp only [hb0, ↓reduceIte] at this; exact this
  have hNpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  obtain ⟨hcl, hcr⟩ := angInt_bounds_parentCoarse (m := m) hb
  rintro z ⟨r, hr, θ, hθ, rfl⟩
  refine ⟨r, ⟨?_, ?_⟩, θ, ⟨hcl.trans hθ.1, hθ.2.trans hcr⟩, rfl⟩
  · have hbot : (S.parentCoarse m).rBot ≤ S.rBot m := by
      unfold CoarseTile.rBot rBot parentCoarse
      simp only [hb0, ↓reduceIte]
      have : 0 ≤ (S.row : ℝ) / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ)) := by positivity
      linarith
    exact hbot.trans hr.1
  · have htop : S.rTop m ≤ (S.parentCoarse m).rTop := by
      unfold CoarseTile.rTop rTop parentCoarse
      simp only [hb0, ↓reduceIte]
      have hrow1 : ((S.row + 1 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hrow
      have hdiv : ((S.row + 1 : ℕ) : ℝ) / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ)) ≤
          1 / (2 : ℝ) ^ (S.band + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < (2 : ℝ) ^ (S.band + 1) := by positivity
        nlinarith
      have hpow : 1 / (2 : ℝ) ^ S.band = 2 * (1 / (2 : ℝ) ^ (S.band + 1)) := by
        rw [pow_succ]; ring
      linarith
    exact hr.2.trans htop

end RefCell

/-! ### Section 2: Sharp-Tile Carleson Packing via Littlewood–Paley -/

/-- A coarse tile `T` is `(lo, hi)`-sharp for `f` if `‖f‖` visits both `< lo` and `≥ hi` on
`T.toSet`. -/
@[expose] def isSharp (lo hi : ℝ) (f : ℂ → ℂ) (T : CoarseTile) : Prop :=
  (∃ z ∈ T.toSet, ‖f z‖ < lo) ∧ (∃ w ∈ T.toSet, hi ≤ ‖f w‖)

/-- Universal sharp-tile Carleson packing constant at modulus gap `γ = hi - lo`:
- `248 = 4 * 62`: pointwise overlap multiplicity across at most `4` radial levels and `62`
  angular tiles per level;
- `3200 * π = (50 * π) * 2 * 32`: Littlewood–Paley disc Carleson constant `50 * π` applied to a
  Carleson tent of radius `32 * L.len` (with `μT (ball c ρ) ≤ 2 * ρ`);
- `4 * γ ^ 4 / (36 * 96 ^ 2)`: Littlewood–Paley energy captured per unit angular length inside a
  sharp tile. -/
@[expose] def sharpConst (γ : ℝ) : ℝ :=
  248 * (3200 * π) * (36 * 96 ^ 2) / (4 * γ ^ 4)

lemma sharpConst_pos {γ : ℝ} (hγ : 0 < γ) : 0 < sharpConst γ := by
  unfold sharpConst
  positivity

@[gcongr] lemma sharpConst_anti {γ₁ γ₂ : ℝ} (h1 : 0 < γ₁) (hle : γ₁ ≤ γ₂) :
    sharpConst γ₂ ≤ sharpConst γ₁ := by
  unfold sharpConst
  have h4 : 4 * γ₁ ^ 4 ≤ 4 * γ₂ ^ 4 := by gcongr
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h4

private lemma measurable_indicator_of_continuousOn_isOpen {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {s : Set α} (hs : IsOpen s)
    {g : α → ℝ≥0∞} (hg : ContinuousOn g s) :
    Measurable (s.indicator g) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  by_cases h0 : (0 : ℝ≥0∞) ∈ U
  · have hpre : s.indicator g ⁻¹' U = (s ∩ g ⁻¹' U) ∪ sᶜ := by
      ext x; by_cases hx : x ∈ s <;> simp [hx, h0]
    rw [hpre]
    exact (hg.isOpen_inter_preimage hs hU).measurableSet.union hs.measurableSet.compl
  · have hpre : s.indicator g ⁻¹' U = s ∩ g ⁻¹' U := by
      ext x; by_cases hx : x ∈ s <;> simp [hx, h0]
    rw [hpre]
    exact (hg.isOpen_inter_preimage hs hU).measurableSet

/-- Transfer a planar `lintegral` bound from a `IsDiscCarlesonWith` measure on
`UnitAddCircle × ℝ`. -/
theorem setLIntegral_le_of_isDiscCarlesonWith {A : ℝ≥0} {w : ℂ → ℝ≥0∞} {E : Set ℂ}
    {c : UnitAddCircle} {ρ : ℝ}
    (hC : IsDiscCarlesonWith A w) (hw : Measurable w) (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ ball (0 : ℂ) 1) (hρ : 0 < ρ)
    (htent : ∀ p : UnitAddCircle × ℝ, 0 < p.2 → p.2 < 1 → upperToDisc p ∈ E →
      p ∈ MeasureTheory.carlesonTent c ρ) :
    ∫⁻ z in E, w z ≤ (A : ℝ≥0∞) * μT (ball c ρ) := by
  let g : ℂ → ℝ≥0∞ := E.indicator (fun _ ↦ 1)
  have hg_meas : Measurable g := measurable_const.indicator hE_meas
  have h1 : ∫⁻ z in E, w z = ∫⁻ z in ball (0 : ℂ) 1, g z * w z := by
    rw [← lintegral_indicator hE_meas, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ E
    · simp [g, hz, hE_sub hz]
    · by_cases hb : z ∈ ball (0 : ℂ) 1 <;> simp [g, hz, hb]
  rw [h1, lintegral_ball_eq_lintegral_discWeightMeasure hg_meas hw]
  have h2 : ∫⁻ p, g (upperToDisc p) ∂(discWeightMeasure w) ≤
      ∫⁻ p, (MeasureTheory.carlesonTent c ρ).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
        ∂(discWeightMeasure w) := by
    have hdens : Measurable (fun p : UnitAddCircle × ℝ ↦
        ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p)) :=
      (ENNReal.continuous_ofReal.measurable.comp
        (continuous_const.mul (continuous_const.sub continuous_snd)).measurable).mul
        (hw.comp continuous_upperToDisc.measurable)
    have hg_comp : Measurable (fun p : UnitAddCircle × ℝ ↦ g (upperToDisc p)) :=
      hg_meas.comp continuous_upperToDisc.measurable
    change ∫⁻ p, g (upperToDisc p) ∂((μT.prod (volume.restrict (Ioo (0 : ℝ) 1))).withDensity _) ≤
      ∫⁻ p, (MeasureTheory.carlesonTent c ρ).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
        ∂((μT.prod (volume.restrict (Ioo (0 : ℝ) 1))).withDensity _)
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens hg_comp,
      lintegral_withDensity_eq_lintegral_mul _ hdens
        (measurable_const.indicator (MeasureTheory.measurableSet_carlesonTent c ρ))]
    refine lintegral_mono_ae ?_
    have hsupp : ∀ᵐ p ∂(μT.prod (volume.restrict (Ioo (0 : ℝ) 1))), p.2 ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff, show {p : UnitAddCircle × ℝ | ¬ p.2 ∈ Ioo (0 : ℝ) 1} =
          (univ : Set UnitAddCircle) ×ˢ (Ioo (0 : ℝ) 1)ᶜ by ext p; simp, Measure.prod_prod]
      have h0 : (volume.restrict (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
      rw [h0, mul_zero]
    filter_upwards [hsupp] with p hp
    dsimp only [Pi.mul_apply]
    gcongr
    by_cases hmem : upperToDisc p ∈ E
    · simp only [g, indicator_of_mem hmem, indicator_of_mem (htent p hp.1 hp.2 hmem), le_rfl]
    · simp only [g, indicator_of_notMem hmem, zero_le]
  calc ∫⁻ p, g (upperToDisc p) ∂(discWeightMeasure w)
      ≤ ∫⁻ p, (MeasureTheory.carlesonTent c ρ).indicator (fun _ ↦ (1 : ℝ≥0∞)) p
          ∂(discWeightMeasure w) := h2
    _ = discWeightMeasure w (MeasureTheory.carlesonTent c ρ) := by
        rw [lintegral_indicator (MeasureTheory.measurableSet_carlesonTent c ρ), setLIntegral_one]
    _ ≤ (A : ℝ≥0∞) * μT (ball c ρ) := hC.2 c hρ

/-- Auxiliary lower bound on `Re(w * e^{-i θ_m})` and upper bound on `|Im(w * e^{-i θ_m})|` for
points in `T.toSet`. -/
private lemma re_im_rotated_of_mem_toSet {T : CoarseTile} (h1 : 1 ≤ T.level) {z : ℂ}
    (hz : z ∈ T.toSet) :
    1 - (17 / 16 : ℝ) / (2 : ℝ) ^ T.level ≤ (z * Complex.exp (-(T.midAng : ℂ) * I)).re ∧
    |(z * Complex.exp (-(T.midAng : ℂ) * I)).im| ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ T.level := by
  rcases hz with ⟨r, hr, θ, hθ, rfl⟩
  have hr0 : 0 ≤ r := T.rBot_nonneg.trans hr.1
  have hr1 : r ≤ 1 := hr.2.trans T.rTop_lt_one.le
  have hrot : polar r θ * Complex.exp (-(T.midAng : ℂ) * I) =
      (r : ℂ) * Complex.exp (((θ - T.midAng : ℝ) : ℂ) * I) := by
    change (r : ℂ) * Complex.exp ((θ : ℂ) * I) * Complex.exp (-(T.midAng : ℂ) * I) = _
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have hre : (polar r θ * Complex.exp (-(T.midAng : ℂ) * I)).re = r * Real.cos (θ - T.midAng) := by
    rw [hrot, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (polar r θ * Complex.exp (-(T.midAng : ℂ) * I)).im = r * Real.sin (θ - T.midAng) := by
    rw [hrot, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hφ : |θ - T.midAng| ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ T.level := by
    have h1' := T.abs_sub_midAng_le hθ
    rw [T.angInt_len] at h1'
    have hpi : π < 4 := Real.pi_lt_four
    have hpow : (0 : ℝ) < (2 : ℝ) ^ T.level := by positivity
    calc |θ - T.midAng| ≤ ((π / 4) / (2 : ℝ) ^ T.level) / 2 := h1'
      _ = (π / 8) / (2 : ℝ) ^ T.level := by ring
      _ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ T.level :=
          div_le_div_of_nonneg_right (by linarith) hpow.le
  have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ T.level := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ T.level := pow_le_pow_right₀ (by norm_num) h1
  set t : ℝ := 1 / (2 : ℝ) ^ T.level
  have ht_pos : 0 < t := by positivity
  have ht_le : t ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h2le
  constructor
  · rw [hre]
    have hcos : 1 - (θ - T.midAng) ^ 2 / 2 ≤ Real.cos (θ - T.midAng) :=
      Real.one_sub_sq_div_two_le_cos
    have hsq : (θ - T.midAng) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      simpa [t, div_eq_mul_inv, mul_comm] using hφ
    have hcos_ge : 1 - (1 / 16 : ℝ) * t ≤ Real.cos (θ - T.midAng) := by nlinarith
    have hr_ge : 1 - t ≤ r := hr.1
    have h17 : (17 / 16 : ℝ) / (2 : ℝ) ^ T.level = (17 / 16 : ℝ) * t := by
      simp only [t]; ring
    rw [h17]; nlinarith
  · rw [him, abs_mul, abs_of_nonneg hr0]
    have hsin : |Real.sin (θ - T.midAng)| ≤ |θ - T.midAng| := Real.abs_sin_le_abs
    calc r * |Real.sin (θ - T.midAng)| ≤ 1 * |θ - T.midAng| :=
          mul_le_mul hr1 hsin (abs_nonneg _) zero_le_one
      _ = |θ - T.midAng| := one_mul _
      _ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ T.level := hφ

private lemma norm_sub_one_le_of_unit {u : ℂ} {c : ℝ} (hu : ‖u‖ = 1) (hre : 0 ≤ u.re)
    (him : |u.im| ≤ c) (hc : c ≤ 1) : ‖u - 1‖ ≤ 2 * c := by
  have hu_sq : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hsq := Complex.normSq_apply u
    rw [Complex.normSq_eq_norm_sq, hu, one_pow] at hsq
    nlinarith
  have hle1 : u.re ≤ 1 := by nlinarith [sq_nonneg u.im]
  have hre1 : 1 - u.re ≤ |u.im| := by
    have h1 : (1 - u.re) * (1 + u.re) = u.im ^ 2 := by nlinarith
    have h2 : u.im ^ 2 ≤ |u.im| := by
      rw [← sq_abs]; nlinarith [abs_nonneg u.im]
    nlinarith
  have hnorm_sub : ‖u - 1‖ ≤ |u.re - 1| + |u.im| := by
    simpa using Complex.norm_le_abs_re_add_abs_im (u - 1)
  rw [abs_of_nonpos (by linarith : u.re - 1 ≤ 0)] at hnorm_sub
  linarith

/-- On every `(lo, hi)`-sharp coarse tile `T`, there is a ball `ball z₀ ρ` with
`ρ = ((hi - lo) / 96) / 2^n` carrying Littlewood–Paley energy `≥ ((hi - lo)^2 / 36) * 2^n`,
localized in radius and angle near `T`. -/
private lemma exists_sharp_ball {R lo hi : ℝ} {f : ℂ → ℂ} {T : CoarseTile}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hlo_hi : lo < hi) (h1 : 1 ≤ T.level) (hsh : isSharp lo hi f T) :
    let γ : ℝ := hi - lo
    let ρ : ℝ := (γ / 96) / (2 : ℝ) ^ T.level
    ∃ z₀ : ℂ,
      (ball z₀ ρ ⊆ ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball z₀ ρ,
        (1 / 4 : ℝ) / (2 : ℝ) ^ T.level ≤ 1 - ‖w‖ ∧
        1 - ‖w‖ ≤ 2 / (2 : ℝ) ^ T.level ∧
        (1 / 4 : ℝ) ≤ ‖w‖ ∧
        ‖w / (‖w‖ : ℂ) - polar 1 T.midAng‖ ≤ 3 / (2 : ℝ) ^ T.level ∧
        γ ^ 2 / 36 * (2 : ℝ) ^ T.level ≤ (1 - ‖w‖ ^ 2) * ‖deriv f w‖ ^ 2) := by
  intro γ ρ
  rcases hsh with ⟨⟨z₁, hz₁, hfz₁⟩, ⟨z₂, hz₂, hfz₂⟩⟩
  have hlo_pos : 0 < lo := (norm_nonneg (f z₁)).trans_lt hfz₁
  have hfz₂_le : ‖f z₂‖ ≤ 1 := hbd z₂ (ball_subset_closedBall (T.toSet_subset_ball_one hz₂))
  have hγ_pos : 0 < γ := sub_pos.mpr hlo_hi
  have hγ_le : γ ≤ 1 := by dsimp only [γ]; linarith
  set t : ℝ := 1 / (2 : ℝ) ^ T.level
  have ht_pos : 0 < t := by positivity
  have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ T.level := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ T.level := pow_le_pow_right₀ (by norm_num) h1
  have ht_le : t ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h2le
  have hdist12 : ‖z₂ - z₁‖ ≤ (3 / 2 : ℝ) * t := by
    rcases hz₁ with ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩
    rcases hz₂ with ⟨r₂, hr₂, θ₂, hθ₂, rfl⟩
    have hsub := norm_polar_sub_le (T.rBot_nonneg.trans hr₂.1) (hr₂.2.trans T.rTop_lt_one.le)
      (T.rBot_nonneg.trans hr₁.1) (hr₁.2.trans T.rTop_lt_one.le) θ₂ θ₁
    have hr_diff : |r₂ - r₁| ≤ (1 / 2 : ℝ) * t := by
      rw [abs_le]
      have hgap := T.rTop_sub_rBot
      have hpow : 1 / (2 : ℝ) ^ (T.level + 1) = (1 / 2 : ℝ) * t := by
        simp only [t]; rw [pow_succ]; ring
      constructor <;> linarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
    have hθ_diff : |θ₂ - θ₁| ≤ t := by
      have hlen := T.angInt.right_sub_left
      have hlen_eq := T.angInt_len
      have hpi : π < 4 := Real.pi_lt_four
      have h1' : |θ₂ - θ₁| ≤ T.angInt.len := by
        rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
      have hle_t : T.angInt.len ≤ t := by
        rw [hlen_eq]; dsimp only [t]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact h1'.trans hle_t
    linarith
  -- Find `z₀ ∈ segment ℝ z₁ z₂` with `‖deriv f z₀‖ ≥ (2/3) * γ * 2^n`.
  have hex_z₀ : ∃ z₀ ∈ segment ℝ z₁ z₂,
      (2 / 3 : ℝ) * γ * (2 : ℝ) ^ T.level ≤ ‖deriv f z₀‖ := by
    by_contra hno
    push Not at hno
    have hseg_sub : segment ℝ z₁ z₂ ⊆ ball (0 : ℂ) R :=
      ((convex_closedBall (0 : ℂ) T.rTop).segment_subset (T.toSet_subset_closedBall hz₁)
        (T.toSet_subset_closedBall hz₂)).trans
        ((closedBall_subset_ball T.rTop_lt_one).trans (ball_subset_ball hR.le))
    have hmv := (convex_segment z₁ z₂).norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ hf.differentiableAt (isOpen_ball.mem_nhds (hseg_sub hz)))
      (fun z hz ↦ (hno z hz).le) (left_mem_segment ℝ z₁ z₂) (right_mem_segment ℝ z₁ z₂)
    have hf_diff : γ < ‖f z₂ - f z₁‖ := by
      have htri : ‖f z₂‖ - ‖f z₁‖ ≤ ‖f z₂ - f z₁‖ := norm_sub_norm_le (f z₂) (f z₁)
      dsimp only [γ]; linarith
    have hprod : ((2 / 3 : ℝ) * γ * (2 : ℝ) ^ T.level) * ‖z₂ - z₁‖ ≤ γ := by
      have hpow_ne : (2 : ℝ) ^ T.level ≠ 0 := by positivity
      calc ((2 / 3 : ℝ) * γ * (2 : ℝ) ^ T.level) * ‖z₂ - z₁‖
          ≤ ((2 / 3 : ℝ) * γ * (2 : ℝ) ^ T.level) * ((3 / 2 : ℝ) * t) :=
            mul_le_mul_of_nonneg_left hdist12 (by positivity)
        _ = γ := by simp only [t]; field_simp [hpow_ne]
    linarith
  obtain ⟨z₀, hz₀_seg, hderiv_z₀⟩ := hex_z₀
  have hz₀_rTop : ‖z₀‖ ≤ T.rTop := mem_closedBall_zero_iff.mp
    ((convex_closedBall (0 : ℂ) T.rTop).segment_subset (T.toSet_subset_closedBall hz₁)
      (T.toSet_subset_closedBall hz₂) hz₀_seg)
  have hrot_z₀ : 1 - (17 / 16 : ℝ) * t ≤ (z₀ * Complex.exp (-(T.midAng : ℂ) * I)).re ∧
      |(z₀ * Complex.exp (-(T.midAng : ℂ) * I)).im| ≤ (1 / 2 : ℝ) * t := by
    rcases hz₀_seg with ⟨a, b, ha, hb, hab, rfl⟩
    have h1' := re_im_rotated_of_mem_toSet h1 hz₁
    have h2' := re_im_rotated_of_mem_toSet h1 hz₂
    have h17 : (17 / 16 : ℝ) / (2 : ℝ) ^ T.level = (17 / 16 : ℝ) * t := by simp only [t]; ring
    have hlin : (a • z₁ + b • z₂) * Complex.exp (-(T.midAng : ℂ) * I) =
        a • (z₁ * Complex.exp (-(T.midAng : ℂ) * I)) +
        b • (z₂ * Complex.exp (-(T.midAng : ℂ) * I)) := by
      simp only [Complex.real_smul]; ring
    rw [hlin]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    constructor
    · rw [h17] at h1' h2'; nlinarith [h1'.1, h2'.1]
    · calc |a * (z₁ * Complex.exp (-(T.midAng : ℂ) * I)).im +
              b * (z₂ * Complex.exp (-(T.midAng : ℂ) * I)).im|
          ≤ |a * (z₁ * Complex.exp (-(T.midAng : ℂ) * I)).im| +
            |b * (z₂ * Complex.exp (-(T.midAng : ℂ) * I)).im| := abs_add_le _ _
        _ = a * |(z₁ * Complex.exp (-(T.midAng : ℂ) * I)).im| +
            b * |(z₂ * Complex.exp (-(T.midAng : ℂ) * I)).im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * ((1 / 2 : ℝ) * t) + b * ((1 / 2 : ℝ) * t) := by
            have h1im : |(z₁ * Complex.exp (-(T.midAng : ℂ) * I)).im| ≤ (1 / 2 : ℝ) * t := by
              simpa [t, div_eq_mul_inv, mul_comm] using h1'.2
            have h2im : |(z₂ * Complex.exp (-(T.midAng : ℂ) * I)).im| ≤ (1 / 2 : ℝ) * t := by
              simpa [t, div_eq_mul_inv, mul_comm] using h2'.2
            exact add_le_add (mul_le_mul_of_nonneg_left h1im ha) (mul_le_mul_of_nonneg_left h2im hb)
        _ = (1 / 2 : ℝ) * t := by nlinarith
  have hρ_le : ρ ≤ (1 / 32 : ℝ) * t := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ T.level := by positivity
    have h1' : (1 / 32 : ℝ) * t = (1 / 32 : ℝ) / (2 : ℝ) ^ T.level := by simp only [t]; ring
    rw [h1']
    exact div_le_div_of_nonneg_right (by linarith) hpow.le
  have hball_sub : ball z₀ ρ ⊆ ball (0 : ℂ) 1 := by
    intro w hw
    rw [mem_ball_zero_iff]
    have hdw : ‖w - z₀‖ < ρ := by simpa [dist_eq_norm] using mem_ball.mp hw
    have hw_le : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by simpa using norm_add_le z₀ (w - z₀)
    have htop : T.rTop = 1 - (1 / 2 : ℝ) * t := by
      unfold CoarseTile.rTop; simp only [t]; rw [pow_succ]; ring
    linarith
  -- Cauchy bound on `deriv (deriv f)` on `ball z₀ (t / 8)`.
  have hderiv2_bd : ∀ ζ ∈ ball z₀ (t / 8), ‖deriv (deriv f) ζ‖ ≤ 32 * ((2 : ℝ) ^ T.level) ^ 2 := by
    intro ζ hζ
    have hdζ : ‖ζ - z₀‖ < t / 8 := by simpa [dist_eq_norm] using mem_ball.mp hζ
    have hcb_sub : closedBall ζ (t / 8) ⊆ ball (0 : ℂ) 1 := by
      intro u hu
      rw [mem_ball_zero_iff]
      have hdu : ‖u - ζ‖ ≤ t / 8 := by simpa [dist_eq_norm] using mem_closedBall.mp hu
      have hu1 : ‖u‖ ≤ ‖z₀‖ + ‖ζ - z₀‖ + ‖u - ζ‖ := by
        calc ‖u‖ = ‖z₀ + (ζ - z₀) + (u - ζ)‖ := by ring_nf
          _ ≤ ‖z₀ + (ζ - z₀)‖ + ‖u - ζ‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + ‖ζ - z₀‖ + ‖u - ζ‖ := add_le_add (norm_add_le _ _) le_rfl
      have htop : T.rTop = 1 - (1 / 2 : ℝ) * t := by
        unfold CoarseTile.rTop; simp only [t]; rw [pow_succ]; ring
      linarith
    have hderiv_bd : ∀ u ∈ closedBall ζ (t / 8), ‖deriv f u‖ ≤ 4 * (2 : ℝ) ^ T.level := by
      intro u hu
      have hdu : ‖u - ζ‖ ≤ t / 8 := by simpa [dist_eq_norm] using mem_closedBall.mp hu
      have hu_lt : ‖u‖ ≤ 1 - (1 / 4 : ℝ) * t := by
        have hu1 : ‖u‖ ≤ ‖z₀‖ + ‖ζ - z₀‖ + ‖u - ζ‖ := by
          calc ‖u‖ = ‖z₀ + (ζ - z₀) + (u - ζ)‖ := by ring_nf
            _ ≤ ‖z₀ + (ζ - z₀)‖ + ‖u - ζ‖ := norm_add_le _ _
            _ ≤ ‖z₀‖ + ‖ζ - z₀‖ + ‖u - ζ‖ := add_le_add (norm_add_le _ _) le_rfl
        have htop : T.rTop = 1 - (1 / 2 : ℝ) * t := by
          unfold CoarseTile.rTop; simp only [t]; rw [pow_succ]; ring
        linarith
      have hc := norm_deriv_le_inv_one_sub_norm hR hf hbd (hcb_sub hu)
      rw [one_div] at hc
      have h1u : (1 / 4 : ℝ) * t ≤ 1 - ‖u‖ := by linarith
      have hinv : (1 - ‖u‖)⁻¹ ≤ ((1 / 4 : ℝ) * t)⁻¹ := inv_anti₀ (by positivity) h1u
      have heq : ((1 / 4 : ℝ) * t)⁻¹ = 4 * (2 : ℝ) ^ T.level := by
        simp only [t]; field_simp
      linarith
    have hdiff_d : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) R) := hf.deriv isOpen_ball
    have hc2 := TauCeti.norm_deriv_le_of_forall_mem_closedBall_norm_le hdiff_d
      (by positivity : 0 < t / 8) (hcb_sub.trans (ball_subset_ball hR.le)) hderiv_bd
    have heq : 4 * (2 : ℝ) ^ T.level / (t / 8) = 32 * ((2 : ℝ) ^ T.level) ^ 2 := by
      simp only [t]; field_simp; ring
    linarith
  refine ⟨z₀, hball_sub, fun w hw ↦ ?_⟩
  have hdw : ‖w - z₀‖ < ρ := by simpa [dist_eq_norm] using mem_ball.mp hw
  have hw_rTop : ‖w‖ ≤ 1 - (1 / 4 : ℝ) * t := by
    have hw_le : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by simpa using norm_add_le z₀ (w - z₀)
    have htop : T.rTop = 1 - (1 / 2 : ℝ) * t := by
      unfold CoarseTile.rTop; simp only [t]; rw [pow_succ]; ring
    linarith
  have he_norm : ‖Complex.exp (-(T.midAng : ℂ) * I)‖ = 1 := by
    rw [show -(T.midAng : ℂ) * I = ((-T.midAng : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hrot_diff :
      ‖w * Complex.exp (-(T.midAng : ℂ) * I) - z₀ * Complex.exp (-(T.midAng : ℂ) * I)‖ ≤
        (1 / 32 : ℝ) * t := by
    rw [← sub_mul, norm_mul, he_norm, mul_one]; linarith
  have hre_w : 1 - (18 / 16 : ℝ) * t ≤ (w * Complex.exp (-(T.midAng : ℂ) * I)).re := by
    have h1' := Complex.abs_re_le_norm
      (w * Complex.exp (-(T.midAng : ℂ) * I) - z₀ * Complex.exp (-(T.midAng : ℂ) * I))
    rw [Complex.sub_re, abs_le] at h1'
    linarith [hrot_z₀.1, h1'.1]
  have him_w : |(w * Complex.exp (-(T.midAng : ℂ) * I)).im| ≤ (5 / 8 : ℝ) * t := by
    have h1' := Complex.abs_im_le_norm
      (w * Complex.exp (-(T.midAng : ℂ) * I) - z₀ * Complex.exp (-(T.midAng : ℂ) * I))
    rw [Complex.sub_im] at h1'
    have htri : |(w * Complex.exp (-(T.midAng : ℂ) * I)).im| ≤
        |(w * Complex.exp (-(T.midAng : ℂ) * I)).im - (z₀ * Complex.exp (-(T.midAng : ℂ) * I)).im| +
        |(z₀ * Complex.exp (-(T.midAng : ℂ) * I)).im| := by
      simpa using abs_add_le
        ((w * Complex.exp (-(T.midAng : ℂ) * I)).im - (z₀ * Complex.exp (-(T.midAng : ℂ) * I)).im)
        (z₀ * Complex.exp (-(T.midAng : ℂ) * I)).im
    linarith [hrot_z₀.2]
  have hw_ge_re : (w * Complex.exp (-(T.midAng : ℂ) * I)).re ≤ ‖w‖ := by
    have h1' := Complex.re_le_norm (w * Complex.exp (-(T.midAng : ℂ) * I))
    rw [norm_mul, he_norm, mul_one] at h1'
    exact h1'
  have hw_ge_quarter : (1 / 4 : ℝ) ≤ ‖w‖ := by linarith
  have hw_ge_716 : (7 / 16 : ℝ) ≤ ‖w‖ := by linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have hunit_close : ‖w / (‖w‖ : ℂ) - polar 1 T.midAng‖ ≤ 3 * t := by
    set u : ℂ := (w / (‖w‖ : ℂ)) * Complex.exp (-(T.midAng : ℂ) * I)
    have hnorm_eq : ‖w / (‖w‖ : ℂ) - polar 1 T.midAng‖ = ‖u - 1‖ := by
      have hmul : (w / (‖w‖ : ℂ) - polar 1 T.midAng) * Complex.exp (-(T.midAng : ℂ) * I) =
          u - 1 := by
        change (w / (‖w‖ : ℂ) - ((1 : ℝ) : ℂ) * Complex.exp ((T.midAng : ℂ) * I)) *
            Complex.exp (-(T.midAng : ℂ) * I) = u - 1
        rw [sub_mul, Complex.ofReal_one, one_mul, ← Complex.exp_add,
          show (T.midAng : ℂ) * I + -(T.midAng : ℂ) * I = 0 by ring, Complex.exp_zero]
      rw [← hmul, norm_mul, he_norm, mul_one]
    rw [hnorm_eq]
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
        div_self hw_pos.ne', one_mul, he_norm]
    have hu_re : u.re = (w * Complex.exp (-(T.midAng : ℂ) * I)).re / ‖w‖ := by
      simp only [u, div_mul_eq_mul_div, Complex.div_ofReal_re]
    have hu_im : u.im = (w * Complex.exp (-(T.midAng : ℂ) * I)).im / ‖w‖ := by
      simp only [u, div_mul_eq_mul_div, Complex.div_ofReal_im]
    have hu_re_pos : 0 ≤ u.re := by rw [hu_re]; exact div_nonneg (by linarith) hw_pos.le
    have hu_im_le : |u.im| ≤ (10 / 7 : ℝ) * t := by
      rw [hu_im, abs_div, abs_of_pos hw_pos, div_le_iff₀ hw_pos]
      nlinarith
    have hbd_u := norm_sub_one_le_of_unit hu_norm hu_re_pos hu_im_le (by linarith)
    linarith
  -- Derivative lower bound on `ball z₀ ρ` via MVT on `deriv f`.
  have hderiv_w : (1 / 3 : ℝ) * γ * (2 : ℝ) ^ T.level ≤ ‖deriv f w‖ := by
    have hρ_lt : ρ < t / 8 := by
      have hpow : (0 : ℝ) < (2 : ℝ) ^ T.level := by positivity
      dsimp only [ρ]
      rw [show t / 8 = (1 / 8 : ℝ) / (2 : ℝ) ^ T.level by simp only [t]; ring]
      exact div_lt_div_of_pos_right (by linarith) hpow
    have hsub_b : ball z₀ ρ ⊆ ball z₀ (t / 8) := ball_subset_ball hρ_lt.le
    have hmv := (convex_ball z₀ ρ).norm_image_sub_le_of_norm_deriv_le
      (fun ζ hζ ↦ (hf.deriv isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds ((hball_sub hζ) |> ball_subset_ball hR.le)))
      (fun ζ hζ ↦ hderiv2_bd ζ (hsub_b hζ)) (mem_ball_self (by positivity : 0 < ρ)) hw
    have hprod : 32 * ((2 : ℝ) ^ T.level) ^ 2 * ‖w - z₀‖ ≤
        (1 / 3 : ℝ) * γ * (2 : ℝ) ^ T.level := by
      have hpow_ne : (2 : ℝ) ^ T.level ≠ 0 := by positivity
      calc 32 * ((2 : ℝ) ^ T.level) ^ 2 * ‖w - z₀‖
          ≤ 32 * ((2 : ℝ) ^ T.level) ^ 2 * ρ :=
            mul_le_mul_of_nonneg_left hdw.le (by positivity)
        _ = (1 / 3 : ℝ) * γ * (2 : ℝ) ^ T.level := by
            dsimp only [ρ]; field_simp [hpow_ne]; ring
    have htri : ‖deriv f z₀‖ - ‖deriv f w‖ ≤ ‖deriv f w - deriv f z₀‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    linarith
  have hlp : γ ^ 2 / 36 * (2 : ℝ) ^ T.level ≤ (1 - ‖w‖ ^ 2) * ‖deriv f w‖ ^ 2 := by
    have h1w : (1 / 4 : ℝ) * t ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hd2 : ((1 / 3 : ℝ) * γ * (2 : ℝ) ^ T.level) ^ 2 ≤ ‖deriv f w‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hderiv_w 2
    have hpow_ne : (2 : ℝ) ^ T.level ≠ 0 := by positivity
    calc γ ^ 2 / 36 * (2 : ℝ) ^ T.level
        = ((1 / 4 : ℝ) * t) * ((1 / 3 : ℝ) * γ * (2 : ℝ) ^ T.level) ^ 2 := by
          simp only [t]; field_simp [hpow_ne]; ring
      _ ≤ (1 - ‖w‖ ^ 2) * ‖deriv f w‖ ^ 2 :=
          mul_le_mul h1w hd2 (by positivity)
            (by linarith [h1w, show (0 : ℝ) < (1 / 4) * t by positivity])
  exact ⟨by simpa [t, div_eq_mul_inv] using (show (1 / 4 : ℝ) * t ≤ 1 - ‖w‖ by linarith),
    by simpa [t, div_eq_mul_inv] using (show 1 - ‖w‖ ≤ 2 * t by linarith),
    hw_ge_quarter,
    by simpa [t, div_eq_mul_inv] using hunit_close,
    hlp⟩

/-- Bounded overlap of sharp balls at any point `w ∈ ball 0 1`: at most `248` valid coarse tiles
can satisfy the localization bounds at `w`. -/
private lemma sharp_ball_multiplicity_le {K₀ : ℕ} {w : ℂ} (F : Finset CoarseTile)
    (hF : ∀ T ∈ F, T.valid K₀ ∧
      (1 / 4 : ℝ) / (2 : ℝ) ^ T.level ≤ 1 - ‖w‖ ∧
      1 - ‖w‖ ≤ 2 / (2 : ℝ) ^ T.level ∧
      ‖w / (‖w‖ : ℂ) - polar 1 T.midAng‖ ≤ 3 / (2 : ℝ) ^ T.level) :
    F.card ≤ 248 := by
  by_cases hne : F.Nonempty
  · obtain ⟨T₀, hT₀, hmin⟩ := Finset.exists_min_image F (fun T ↦ T.level) hne
    set n₀ := T₀.level
    have hlev_sub : ∀ T ∈ F, T.level ∈ Finset.Icc n₀ (n₀ + 3) := fun T hT ↦ by
      refine Finset.mem_Icc.mpr ⟨hmin T hT, ?_⟩
      by_contra hgt; push Not at hgt
      have hpow : (16 : ℝ) * (2 : ℝ) ^ n₀ ≤ (2 : ℝ) ^ T.level := by
        calc (16 : ℝ) * (2 : ℝ) ^ n₀ = (2 : ℝ) ^ (n₀ + 4) := by rw [pow_add]; ring
          _ ≤ (2 : ℝ) ^ T.level := pow_le_pow_right₀ (by norm_num) hgt
      have h1' : (1 - ‖w‖) * (2 : ℝ) ^ T.level ≤ 2 :=
        (le_div_iff₀ (by positivity)).mp (hF T hT).2.2.1
      have h2' : (1 / 4 : ℝ) ≤ (1 - ‖w‖) * (2 : ℝ) ^ n₀ :=
        (div_le_iff₀ (by positivity)).mp (hF T₀ hT₀).2.1
      have h1w : 0 < 1 - ‖w‖ := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) n₀]
      nlinarith
    have hcard_lev : ∀ n ∈ Finset.Icc n₀ (n₀ + 3), (F.filter (fun T ↦ T.level = n)).card ≤ 62 := by
      intro n _
      set Fn := F.filter (fun T ↦ T.level = n)
      by_cases hFn : Fn.Nonempty
      · obtain ⟨S₀, hS₀⟩ := hFn
        have hS₀F : S₀ ∈ F := (Finset.mem_filter.mp hS₀).1
        have hS₀n : S₀.level = n := (Finset.mem_filter.mp hS₀).2
        set M := 2 ^ (n + 3)
        have hM16 : 16 ≤ M := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ (n + 3) := Nat.pow_le_pow_right (by norm_num)
                (by have := (hF S₀ hS₀F).1.1; omega)
        have hidx_two : ∀ T ∈ Fn,
            T.idx ∈ (Finset.Icc (S₀.idx - 15) (S₀.idx + 15)) ∪
              (if S₀.idx < 15 then Finset.Icc (M - 15) (M - 1) else Finset.Icc 0 15) := by
          intro T hT
          have hTF : T ∈ F := (Finset.mem_filter.mp hT).1
          have hTn : T.level = n := (Finset.mem_filter.mp hT).2
          have hTidx : T.idx < M := by simpa [M, hTn] using (hF T hTF).1.2.2
          have hSidx : S₀.idx < M := by simpa [M, hS₀n] using (hF S₀ hS₀F).1.2.2
          have htri : ‖polar 1 T.midAng - polar 1 S₀.midAng‖ ≤ 6 / (2 : ℝ) ^ n := by
            have h1 := (hF T hTF).2.2.2; rw [hTn] at h1
            have h2 := (hF S₀ hS₀F).2.2.2; rw [hS₀n] at h2
            have h6 : 3 / (2 : ℝ) ^ n + 3 / (2 : ℝ) ^ n = 6 / (2 : ℝ) ^ n := by ring
            calc ‖polar 1 T.midAng - polar 1 S₀.midAng‖
                = ‖(polar 1 T.midAng - w / (‖w‖ : ℂ)) + (w / (‖w‖ : ℂ) - polar 1 S₀.midAng)‖ := by
                  ring_nf
              _ ≤ ‖polar 1 T.midAng - w / (‖w‖ : ℂ)‖ + ‖w / (‖w‖ : ℂ) - polar 1 S₀.midAng‖ :=
                  norm_add_le _ _
              _ = ‖w / (‖w‖ : ℂ) - polar 1 T.midAng‖ + ‖w / (‖w‖ : ℂ) - polar 1 S₀.midAng‖ := by
                  rw [norm_sub_rev]
              _ ≤ 6 / (2 : ℝ) ^ n := by linarith
          set d : ℕ := if S₀.idx ≤ T.idx then T.idx - S₀.idx else S₀.idx - T.idx
          set dm : ℕ := min d (M - d)
          have hd_lt : d < M := by dsimp only [d]; split_ifs <;> omega
          have hdm_le : 2 * dm ≤ M := by dsimp only [dm]; omega
          have hmid_diff : ∀ k : ℤ,
              |T.midAng - S₀.midAng + (k : ℝ) * (2 * π)| ≤ π →
              (1 / 2 : ℝ) * |T.midAng - S₀.midAng + (k : ℝ) * (2 * π)| ≤ 6 / (2 : ℝ) ^ n := by
            intro k hk
            have hch := half_abs_le_norm_cexp_I_sub_one hk
            have hnorm_eq :
                ‖Complex.exp (((T.midAng - S₀.midAng + (k : ℝ) * (2 * π) : ℝ) : ℂ) * I) - 1‖ =
                  ‖polar 1 T.midAng - polar 1 S₀.midAng‖ := by
              have hper :
                  Complex.exp (((T.midAng - S₀.midAng + (k : ℝ) * (2 * π) : ℝ) : ℂ) * I) =
                    Complex.exp (((T.midAng - S₀.midAng : ℝ) : ℂ) * I) := by
                have h1' : (((T.midAng - S₀.midAng + (k : ℝ) * (2 * π) : ℝ) : ℂ) * I) =
                    ((T.midAng - S₀.midAng : ℝ) : ℂ) * I + (k : ℂ) * (2 * ↑π * I) := by
                  push_cast; ring
                rw [h1', Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
              rw [hper]
              have h2' : polar 1 T.midAng - polar 1 S₀.midAng =
                  Complex.exp ((S₀.midAng : ℂ) * I) *
                    (Complex.exp (((T.midAng - S₀.midAng : ℝ) : ℂ) * I) - 1) := by
                change ((1 : ℝ) : ℂ) * Complex.exp ((T.midAng : ℂ) * I) -
                    ((1 : ℝ) : ℂ) * Complex.exp ((S₀.midAng : ℂ) * I) = _
                rw [Complex.ofReal_one, one_mul, one_mul, mul_sub, mul_one, ← Complex.exp_add]
                congr 2; push_cast; ring
              rw [h2', norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
            rw [hnorm_eq] at hch; exact hch.trans htri
          have hstep : T.midAng - S₀.midAng =
              (((T.idx : ℤ) - (S₀.idx : ℤ) : ℤ) : ℝ) * ((π / 4) / (2 : ℝ) ^ n) := by
            have hlenT : T.angInt.len = (π / 4) / (2 : ℝ) ^ n := by rw [T.angInt_len, hTn]
            have hlenS : S₀.angInt.len = (π / 4) / (2 : ℝ) ^ n := by rw [S₀.angInt_len, hS₀n]
            change ((T.idx : ℝ) * T.angInt.len +
                (((T.idx : ℤ) + 1 : ℤ) : ℝ) * T.angInt.len) / 2 -
              ((S₀.idx : ℝ) * S₀.angInt.len +
                (((S₀.idx : ℤ) + 1 : ℤ) : ℝ) * S₀.angInt.len) / 2 = _
            rw [hlenT, hlenS]; push_cast; ring
          have h2pi_eq : (2 * π : ℝ) = (M : ℝ) * ((π / 4) / (2 : ℝ) ^ n) := by
            have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
            simp only [M]; push_cast; rw [pow_add]; field_simp [hpow]; ring
          have hdm_le15 : dm ≤ 15 := by
            have hstep_pos : (0 : ℝ) < (π / 4) / (2 : ℝ) ^ n := by positivity
            have hdm_bd : (dm : ℝ) * ((π / 4) / (2 : ℝ) ^ n) ≤ π := by
              have h1' : (dm : ℝ) ≤ (M : ℝ) / 2 := by
                have : (2 * dm : ℝ) ≤ (M : ℝ) := by exact_mod_cast hdm_le
                linarith
              calc (dm : ℝ) * ((π / 4) / (2 : ℝ) ^ n)
                  ≤ ((M : ℝ) / 2) * ((π / 4) / (2 : ℝ) ^ n) :=
                    mul_le_mul_of_nonneg_right h1' hstep_pos.le
                _ = π := by linarith
            have hex_k : ∃ k : ℤ, |T.midAng - S₀.midAng + (k : ℝ) * (2 * π)| =
                (dm : ℝ) * ((π / 4) / (2 : ℝ) ^ n) := by
              by_cases hle : d ≤ M - d
              · refine ⟨0, ?_⟩
                dsimp only [dm]
                rw [min_eq_left hle, hstep, Int.cast_zero, zero_mul, add_zero, abs_mul,
                  abs_of_pos hstep_pos]; congr 1
                dsimp only [d]; split_ifs with hst
                · rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ T.idx - S₀.idx by omega))]
                  exact_mod_cast (Int.ofNat_sub hst).symm
                · rw [abs_of_nonpos (by exact_mod_cast (show (T.idx : ℤ) - S₀.idx ≤ 0 by omega)),
                    Nat.cast_sub (by omega)]
                  push_cast; linarith
              · dsimp only [dm]; rw [min_eq_right (le_of_not_ge hle)]
                by_cases hst : S₀.idx ≤ T.idx
                · refine ⟨-1, ?_⟩
                  rw [hstep, h2pi_eq]; push_cast; simp only [d, hst, ↓reduceIte]
                  rw [show ((T.idx : ℝ) - (S₀.idx : ℝ)) * ((π / 4) / (2 : ℝ) ^ n) +
                      -1 * ((M : ℝ) * ((π / 4) / (2 : ℝ) ^ n)) =
                      -(((M - (T.idx - S₀.idx) : ℕ) : ℝ) * ((π / 4) / (2 : ℝ) ^ n)) by
                    rw [Nat.cast_sub (by omega), Nat.cast_sub hst]; ring,
                    abs_neg, abs_of_nonneg (by positivity)]
                · refine ⟨1, ?_⟩
                  rw [hstep, h2pi_eq]; push_cast; simp only [d, hst, ↓reduceIte]
                  rw [show ((T.idx : ℝ) - (S₀.idx : ℝ)) * ((π / 4) / (2 : ℝ) ^ n) +
                      1 * ((M : ℝ) * ((π / 4) / (2 : ℝ) ^ n)) =
                      ((M - (S₀.idx - T.idx) : ℕ) : ℝ) * ((π / 4) / (2 : ℝ) ^ n) by
                    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring,
                    abs_of_nonneg (by positivity)]
            obtain ⟨k, hk⟩ := hex_k
            have hle6 := hmid_diff k (hk.le.trans hdm_bd)
            rw [hk] at hle6
            have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
            have hmul : (dm : ℝ) * π ≤ 48 := by
              have h1' := mul_le_mul_of_nonneg_right hle6 hpow.le
              have h2' : (1 / 2 : ℝ) * ((dm : ℝ) * ((π / 4) / (2 : ℝ) ^ n)) * (2 : ℝ) ^ n =
                  (dm : ℝ) * π / 8 := by field_simp [hpow.ne']; ring
              have h3' : 6 / (2 : ℝ) ^ n * (2 : ℝ) ^ n = 6 := by field_simp [hpow.ne']
              linarith
            have hdm_lt : (dm : ℝ) < 16 := by nlinarith [Real.pi_gt_three]
            exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hdm_lt : dm < 16)
          have hd_cases : (S₀.idx ≤ T.idx ∧ d = T.idx - S₀.idx) ∨
              (T.idx < S₀.idx ∧ d = S₀.idx - T.idx) := by
            dsimp only [d]; split_ifs with hst
            · exact Or.inl ⟨hst, rfl⟩
            · exact Or.inr ⟨by omega, rfl⟩
          simp only [Finset.mem_union]
          by_cases hd15 : d ≤ 15
          · left; rw [Finset.mem_Icc]; rcases hd_cases with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
          · have h2' : M - d ≤ 15 := by dsimp only [dm] at hdm_le15; omega
            right; split_ifs with hs <;> rw [Finset.mem_Icc] <;>
              (rcases hd_cases with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
        have hinj : Set.InjOn (fun T : CoarseTile ↦ T.idx) (Fn : Set CoarseTile) := by
          intro T₁ hT₁ T₂ hT₂ heq
          have hn1 : T₁.level = n := (Finset.mem_filter.mp hT₁).2
          have hn2 : T₂.level = n := (Finset.mem_filter.mp hT₂).2
          cases T₁; cases T₂; simp only at hn1 hn2 heq; subst hn1; subst hn2; subst heq; rfl
        have hsub2 : Fn.image (fun T ↦ T.idx) ⊆
            (Finset.Icc (S₀.idx - 15) (S₀.idx + 15)) ∪
              (if S₀.idx < 15 then Finset.Icc (M - 15) (M - 1) else Finset.Icc 0 15) := by
          intro j hj; rcases Finset.mem_image.mp hj with ⟨T, hT, rfl⟩; exact hidx_two T hT
        rw [← Finset.card_image_of_injOn hinj]
        refine (Finset.card_le_card hsub2).trans ((Finset.card_union_le _ _).trans ?_)
        have hc1 : (Finset.Icc (S₀.idx - 15) (S₀.idx + 15)).card ≤ 31 := by rw [Nat.card_Icc]; omega
        have hc2 :
            (if S₀.idx < 15 then Finset.Icc (M - 15) (M - 1) else Finset.Icc 0 15).card ≤ 31 := by
          split_ifs <;> rw [Nat.card_Icc] <;> omega
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFn, Finset.card_empty]; omega
    have hpart : F.card = ∑ n ∈ Finset.Icc n₀ (n₀ + 3), (F.filter (fun T ↦ T.level = n)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext T; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hT ↦ ⟨T.level, hlev_sub T hT, hT, rfl⟩, fun ⟨_, _, hT, _⟩ ↦ hT⟩
      · intro n₁ _ n₂ _ hne
        exact Finset.disjoint_left.mpr fun T h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc ∑ n ∈ Finset.Icc n₀ (n₀ + 3), (F.filter (fun T ↦ T.level = n)).card
        ≤ ∑ _n ∈ Finset.Icc n₀ (n₀ + 3), 62 := Finset.sum_le_sum hcard_lev
      _ = (Finset.Icc n₀ (n₀ + 3)).card * 62 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 248 := by rw [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

/-- **Littlewood–Paley Sharp-Tile Packing**: for any `f` holomorphic on `ball 0 R` (`1 < R`) with
`‖f‖ ≤ 1` on `closedBall 0 1` and `lo < hi`, the `(lo, hi)`-sharp coarse tiles form a
Carleson-packed family with constant `sharpConst (hi - lo)`. -/
theorem sharp_carleson_packing {R lo hi : ℝ} {f : ℂ → ℂ} {K₀ : ℕ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hlo_hi : lo < hi) (L : DyadicInt) (F : Finset CoarseTile)
    (hF : ∀ T ∈ F, T.valid K₀ ∧ isSharp lo hi f T ∧ T.angInt.toSet ⊆ L.toSet) :
    ∑ T ∈ F, T.angInt.len ≤ sharpConst (hi - lo) * L.len := by
  classical
  set γ : ℝ := hi - lo
  have hγ_pos : 0 < γ := sub_pos.mpr hlo_hi
  have hex : ∀ T : CoarseTile, T ∈ F →
      ∃ z₀ : ℂ,
        (ball z₀ ((γ / 96) / (2 : ℝ) ^ T.level) ⊆ ball (0 : ℂ) 1) ∧
        (∀ w ∈ ball z₀ ((γ / 96) / (2 : ℝ) ^ T.level),
          (1 / 4 : ℝ) / (2 : ℝ) ^ T.level ≤ 1 - ‖w‖ ∧
          1 - ‖w‖ ≤ 2 / (2 : ℝ) ^ T.level ∧ (1 / 4 : ℝ) ≤ ‖w‖ ∧
          ‖w / (‖w‖ : ℂ) - polar 1 T.midAng‖ ≤ 3 / (2 : ℝ) ^ T.level ∧
          γ ^ 2 / 36 * (2 : ℝ) ^ T.level ≤ (1 - ‖w‖ ^ 2) * ‖deriv f w‖ ^ 2) :=
    fun T hT ↦ exists_sharp_ball hR hf hbd hlo_hi (hF T hT).1.1 (hF T hT).2.1
  let zOf : CoarseTile → ℂ := fun T ↦ if hT : T ∈ F then Classical.choose (hex T hT) else 0
  let ρOf : CoarseTile → ℝ := fun T ↦ (γ / 96) / (2 : ℝ) ^ T.level
  have hzOf_spec : ∀ T ∈ F,
      (ball (zOf T) (ρOf T) ⊆ ball (0 : ℂ) 1) ∧
      (∀ w ∈ ball (zOf T) (ρOf T),
        (1 / 4 : ℝ) / (2 : ℝ) ^ T.level ≤ 1 - ‖w‖ ∧
        1 - ‖w‖ ≤ 2 / (2 : ℝ) ^ T.level ∧ (1 / 4 : ℝ) ≤ ‖w‖ ∧
        ‖w / (‖w‖ : ℂ) - polar 1 T.midAng‖ ≤ 3 / (2 : ℝ) ^ T.level ∧
        γ ^ 2 / 36 * (2 : ℝ) ^ T.level ≤ (1 - ‖w‖ ^ 2) * ‖deriv f w‖ ^ 2) := fun T hT ↦ by
    simpa only [zOf, hT, ↓reduceDIte] using Classical.choose_spec (hex T hT)
  let lpW : ℂ → ℝ≥0∞ :=
    (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f z‖ ^ 2))
  have hlpW_meas : Measurable lpW :=
    measurable_indicator_of_continuousOn_isOpen isOpen_ball
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul
          (((hf.deriv isOpen_ball).continuousOn.mono (ball_subset_ball hR.le)).norm.pow 2)))
  have hcarl := isDiscCarlesonWith_one_sub_sq_mul_deriv_sq hR zero_le_one hf hbd
  set c₀ : ℝ := 4 * γ ^ 4 / (36 * 96 ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hball_energy : ∀ T ∈ F,
      ENNReal.ofReal (c₀ * T.angInt.len) ≤ ∫⁻ w in ball (zOf T) (ρOf T), lpW w := by
    intro T hT
    have hρ_pos : 0 < ρOf T := by dsimp only [ρOf]; positivity
    have hvol : volume (ball (zOf T) (ρOf T)) = ENNReal.ofReal (π * (ρOf T) ^ 2) := by
      rw [Complex.volume_ball, ← ENNReal.ofReal_pow hρ_pos.le,
        show (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal π by
          rw [ENNReal.ofReal_eq_coe_nnreal Real.pi_pos.le]
          exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext rfl),
        ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    have hpow_ne : (2 : ℝ) ^ T.level ≠ 0 := by positivity
    have hprod_eq : c₀ * T.angInt.len =
        (γ ^ 2 / 36 * (2 : ℝ) ^ T.level) * (π * (ρOf T) ^ 2) := by
      rw [T.angInt_len]; simp only [c₀, ρOf]; field_simp [hpow_ne]
    calc ENNReal.ofReal (c₀ * T.angInt.len)
        = ENNReal.ofReal (γ ^ 2 / 36 * (2 : ℝ) ^ T.level) *
            ENNReal.ofReal (π * (ρOf T) ^ 2) := by rw [hprod_eq, ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (γ ^ 2 / 36 * (2 : ℝ) ^ T.level) *
            volume (ball (zOf T) (ρOf T)) := by rw [hvol]
      _ = ∫⁻ _ in ball (zOf T) (ρOf T),
            ENNReal.ofReal (γ ^ 2 / 36 * (2 : ℝ) ^ T.level) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ w in ball (zOf T) (ρOf T), lpW w := by
          refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
          simp only [lpW, indicator_of_mem ((hzOf_spec T hT).1 hw)]
          exact ENNReal.ofReal_le_ofReal ((hzOf_spec T hT).2 w hw).2.2.2.2
  let E : Set ℂ := ⋃ T ∈ F, ball (zOf T) (ρOf T)
  have hE_meas : MeasurableSet E := Finset.measurableSet_biUnion F fun _ _ ↦ measurableSet_ball
  have hE_sub : E ⊆ ball (0 : ℂ) 1 := Set.iUnion₂_subset fun T hT ↦ (hzOf_spec T hT).1
  set θL : ℝ := (L.left + L.right) / 2
  let cL : UnitAddCircle := ((θL / (2 * π) : ℝ) : UnitAddCircle)
  set ρL : ℝ := 32 * L.len
  have hρL_pos : 0 < ρL := by have := L.len_pos; positivity
  have hE_tent : ∀ p : UnitAddCircle × ℝ, 0 < p.2 → p.2 < 1 → upperToDisc p ∈ E →
      p ∈ MeasureTheory.carlesonTent cL ρL := by
    intro p hp0 hp1 hpE
    rcases Set.mem_iUnion₂.mp hpE with ⟨T, hT, hw⟩
    have hloc := (hzOf_spec T hT).2 (upperToDisc p) hw
    have hnorm : ‖upperToDisc p‖ = 1 - p.2 := norm_upperToDisc hp1.le
    have hTlen_le : T.angInt.len ≤ L.len := by
      have hvol_le : volume T.angInt.toSet ≤ volume L.toSet := measure_mono (hF T hT).2.2
      rw [DyadicInt.volume_toSet, DyadicInt.volume_toSet] at hvol_le
      exact (ENNReal.ofReal_le_ofReal_iff L.len_pos.le).mp hvol_le
    have h2n_le : 1 / (2 : ℝ) ^ T.level ≤ 2 * L.len := by
      have h1' : (3 / 4 : ℝ) * (1 / (2 : ℝ) ^ T.level) ≤ T.angInt.len := by
        rw [T.angInt_len,
          show (3 / 4 : ℝ) * (1 / (2 : ℝ) ^ T.level) = (3 / 4) / (2 : ℝ) ^ T.level by ring]
        exact div_le_div_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity)
      linarith
    have hp2_lt : p.2 < ρL := by
      have h1m : p.2 ≤ 2 / (2 : ℝ) ^ T.level := by have := hloc.2.1; rw [hnorm] at this; linarith
      have h2m : 2 / (2 : ℝ) ^ T.level = 2 * (1 / (2 : ℝ) ^ T.level) := by ring
      linarith [L.len_pos]
    have hdist_lt : dist p.1 cL < ρL := by
      have hu_eq : upperToDisc p / (‖upperToDisc p‖ : ℂ) = (AddCircle.toCircle p.1 : ℂ) := by
        have hne : ((1 - p.2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        rw [hnorm, upperToDisc_apply]; field_simp [hne]
      have hT_toCircle : polar 1 T.midAng =
          (AddCircle.toCircle ((T.midAng / (2 * π) : ℝ) : UnitAddCircle) : ℂ) := by
        rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
        change ((1 : ℝ) : ℂ) * Complex.exp ((T.midAng : ℂ) * I) = _
        rw [Complex.ofReal_one, one_mul]; congr 1; push_cast
        have hpi : π ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
      have hd1 : dist p.1 ((T.midAng / (2 * π) : ℝ) : UnitAddCircle) ≤ 3 / (2 : ℝ) ^ T.level := by
        have hch := hloc.2.2.2.1; rw [hu_eq, hT_toCircle] at hch
        set s : UnitAddCircle := ((T.midAng / (2 * π) : ℝ) : UnitAddCircle)
        obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (p.1 - s)
        let v : ℝ := u - round u
        have hv_half : |v| ≤ 1 / 2 := abs_sub_round u
        have hv_coe : (v : UnitAddCircle) = p.1 - s := by
          rw [← hu]; dsimp only [v]
          rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
            rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
              AddCircle.coe_period, smul_zero], sub_zero]
        have hv_abs : |v| = dist p.1 s := by
          have hv_eq := (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
            (by simpa using hv_half)
          rw [dist_eq_norm, ← hv_coe, hv_eq]
        have hfac : (AddCircle.toCircle p.1 : ℂ) - (AddCircle.toCircle s : ℂ) =
            (AddCircle.toCircle s : ℂ) * ((AddCircle.toCircle (v : UnitAddCircle) : ℂ) - 1) := by
          rw [hv_coe, mul_sub, mul_one, ← Circle.coe_mul, ← AddCircle.toCircle_add, add_sub_cancel]
        have hnorm_fac : ‖(AddCircle.toCircle p.1 : ℂ) - (AddCircle.toCircle s : ℂ)‖ =
            ‖Complex.exp (((2 * π * v : ℝ) : ℂ) * I) - 1‖ := by
          rw [hfac, norm_mul, Circle.norm_coe, one_mul, AddCircle.toCircle_apply_mk, div_one,
            Circle.coe_exp]
        have h2piv : |2 * π * v| ≤ π := by
          rw [abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.pi_pos]
        have hlow := half_abs_le_norm_cexp_I_sub_one h2piv
        rw [← hnorm_fac, abs_mul, abs_of_pos Real.two_pi_pos, hv_abs] at hlow
        nlinarith [Real.pi_gt_three, dist_nonneg (x := p.1) (y := s)]
      have hd2 : dist ((T.midAng / (2 * π) : ℝ) : UnitAddCircle) cL ≤ L.len := by
        have hmid_in : T.midAng ∈ L.toSet := (hF T hT).2.2
          ⟨by unfold CoarseTile.midAng; linarith [T.angInt.left_lt_right],
           by unfold CoarseTile.midAng; linarith [T.angInt.left_lt_right]⟩
        have habs : |T.midAng - θL| ≤ L.len / 2 := by
          have hlen := L.right_sub_left
          dsimp only [θL]; rw [abs_le]; constructor <;> linarith [hmid_in.1, hmid_in.2]
        have hL_le : L.len ≤ 2 * π := by
          change 2 * π / (2 : ℝ) ^ L.level ≤ 2 * π
          exact div_le_self Real.two_pi_pos.le (one_le_pow₀ (by norm_num))
        have hdiv_half : |(T.midAng - θL) / (2 * π)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]; linarith
        have hq : dist ((T.midAng / (2 * π) : ℝ) : UnitAddCircle) cL =
            |(T.midAng - θL) / (2 * π)| := by
          dsimp only [cL]
          rw [dist_eq_norm, ← QuotientAddGroup.mk_sub,
            show T.midAng / (2 * π) - θL / (2 * π) = (T.midAng - θL) / (2 * π) by ring]
          exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
            (by simpa using hdiv_half)
        have h2pi1 : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
        calc dist ((T.midAng / (2 * π) : ℝ) : UnitAddCircle) cL
            = |T.midAng - θL| / (2 * π) := by rw [hq, abs_div, abs_of_pos Real.two_pi_pos]
          _ ≤ (L.len / 2) / 1 := div_le_div₀ (by linarith [L.len_pos]) habs zero_lt_one h2pi1
          _ ≤ L.len := by linarith [L.len_pos]
      have htri := dist_triangle p.1 ((T.midAng / (2 * π) : ℝ) : UnitAddCircle) cL
      have h3m : 3 / (2 : ℝ) ^ T.level = 3 * (1 / (2 : ℝ) ^ T.level) := by ring
      linarith [L.len_pos]
    exact ⟨hdist_lt, hp0, hp2_lt⟩
  have hE_int : ∫⁻ w in E, lpW w ≤ ENNReal.ofReal (50 * π * (2 * ρL)) := by
    have h1 := setLIntegral_le_of_isDiscCarlesonWith hcarl hlpW_meas hE_meas hE_sub hρL_pos hE_tent
    have hμ : μT (ball cL ρL) ≤ ENNReal.ofReal (2 * ρL) := by
      have hvol : (volume : Measure UnitAddCircle) = μT := by
        change (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle (T := 1)
        simp [AddCircle.volume_eq_smul_haarAddCircle]
      rw [← hvol]
      exact (measure_mono ball_subset_closedBall).trans
        (by rw [AddCircle.volume_closedBall]; exact ENNReal.ofReal_le_ofReal (min_le_right _ _))
    refine h1.trans ?_
    have hcoe : ENNReal.ofNNReal ⟨50 * π * 1 ^ 2, by positivity⟩ = ENNReal.ofReal (50 * π) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      exact congrArg ENNReal.ofNNReal (Subtype.ext (by simp))
    rw [hcoe]
    calc ENNReal.ofReal (50 * π) * μT (ball cL ρL)
        ≤ ENNReal.ofReal (50 * π) * ENNReal.ofReal (2 * ρL) := by gcongr
      _ = ENNReal.ofReal (50 * π * (2 * ρL)) := (ENNReal.ofReal_mul (by positivity)).symm
  have hsum_le : ∑ T ∈ F, ∫⁻ w in ball (zOf T) (ρOf T), lpW w ≤
      (248 : ℝ≥0∞) * ∫⁻ w in E, lpW w := by
    have hlhs : ∑ T ∈ F, ∫⁻ w in ball (zOf T) (ρOf T), lpW w =
        ∫⁻ w, (∑ T ∈ F, (ball (zOf T) (ρOf T)).indicator (fun _ ↦ (1 : ℝ≥0∞)) w) * lpW w := by
      have hterm : ∀ T ∈ F, ∫⁻ w in ball (zOf T) (ρOf T), lpW w =
          ∫⁻ w, (ball (zOf T) (ρOf T)).indicator (fun _ ↦ (1 : ℝ≥0∞)) w * lpW w := fun T _ ↦ by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun w ↦ ?_
        by_cases hw : w ∈ ball (zOf T) (ρOf T) <;> simp [hw]
      rw [Finset.sum_congr rfl hterm, ← lintegral_finsetSum F
        (f := fun T w ↦ (ball (zOf T) (ρOf T)).indicator (fun _ ↦ (1 : ℝ≥0∞)) w * lpW w)
        (fun T _ ↦ (measurable_const.indicator measurableSet_ball).mul hlpW_meas)]
      exact lintegral_congr fun w ↦ by rw [Finset.sum_mul]
    rw [hlhs, ← lintegral_const_mul _ hlpW_meas, ← lintegral_indicator hE_meas]
    refine lintegral_mono fun w ↦ ?_
    by_cases hwE : w ∈ E
    · simp only [indicator_of_mem hwE]
      gcongr
      set Fw := F.filter (fun T ↦ w ∈ ball (zOf T) (ρOf T))
      have hsum_eq : ∑ T ∈ F, (ball (zOf T) (ρOf T)).indicator (fun _ ↦ (1 : ℝ≥0∞)) w =
          (Fw.card : ℝ≥0∞) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        by_cases hw : w ∈ ball (zOf T) (ρOf T) <;> simp [hw]
      rw [hsum_eq]
      have hcard := sharp_ball_multiplicity_le Fw fun T hT ↦ by
        have hloc := (hzOf_spec T (Finset.mem_filter.mp hT).1).2 w (Finset.mem_filter.mp hT).2
        exact ⟨(hF T (Finset.mem_filter.mp hT).1).1, hloc.1, hloc.2.1, hloc.2.2.2.1⟩
      exact_mod_cast hcard
    · simp only [indicator_of_notMem hwE]
      have hzero : ∑ T ∈ F, (ball (zOf T) (ρOf T)).indicator (fun _ ↦ (1 : ℝ≥0∞)) w = 0 :=
        Finset.sum_eq_zero fun T hT ↦ by
          have hnot : w ∉ ball (zOf T) (ρOf T) := fun hw ↦ hwE (Set.mem_iUnion₂.mpr ⟨T, hT, hw⟩)
          simp [hnot]
      rw [hzero, zero_mul]
  have hof : ENNReal.ofReal (c₀ * ∑ T ∈ F, T.angInt.len) ≤
      ENNReal.ofReal (248 * (50 * π * (2 * ρL))) := by
    calc ENNReal.ofReal (c₀ * ∑ T ∈ F, T.angInt.len)
        = ENNReal.ofReal (∑ T ∈ F, c₀ * T.angInt.len) := by rw [Finset.mul_sum]
      _ = ∑ T ∈ F, ENNReal.ofReal (c₀ * T.angInt.len) :=
          ENNReal.ofReal_sum_of_nonneg fun T _ ↦ mul_nonneg hc₀_pos.le T.angInt.len_pos.le
      _ ≤ ∑ T ∈ F, ∫⁻ w in ball (zOf T) (ρOf T), lpW w := Finset.sum_le_sum hball_energy
      _ ≤ (248 : ℝ≥0∞) * ∫⁻ w in E, lpW w := hsum_le
      _ ≤ (248 : ℝ≥0∞) * ENNReal.ofReal (50 * π * (2 * ρL)) := by gcongr
      _ = ENNReal.ofReal (248 * (50 * π * (2 * ρL))) := by
          rw [show (248 : ℝ≥0∞) = ENNReal.ofReal 248 by norm_num,
            ← ENNReal.ofReal_mul (by norm_num)]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof
  rw [← le_div_iff₀' hc₀_pos] at hreal
  refine hreal.trans ?_
  have heq : 248 * (50 * π * (2 * ρL)) / c₀ = sharpConst γ * L.len := by
    simp only [sharpConst, c₀, ρL]; have hγne : γ ≠ 0 := hγ_pos.ne'
    field_simp [hγne]; ring
  rw [heq]

/-! ### Section 3: Refined Oscillation Bounds, Fine Cutoff Level `K₀`, and Domain Bundle -/

/-- Cauchy oscillation bound on every valid refined cell `S`: `‖f z - f w‖ ≤ 3 / 2 ^ m`. -/
theorem osc_le_on_validCell {R : ℝ} {f : ℂ → ℂ} {m K₀ : ℕ}
    (hR : 1 < R) (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    {S : RefCell} (hV : S.valid m K₀)
    {z w : ℂ} (hz : z ∈ S.toSet m) (hw : w ∈ S.toSet m) :
    ‖f z - f w‖ ≤ 3 / ((2 ^ m : ℕ) : ℝ) := by
  have hNpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  rcases hz with ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩
  rcases hw with ⟨r₂, hr₂, θ₂, hθ₂, rfl⟩
  by_cases hb : S.band = 0
  · have htop : S.rTop m ≤ 1 / 2 := RefCell.rTop_le_half_of_band_zero hV hb
    have hseg : segment ℝ (polar r₁ θ₁) (polar r₂ θ₂) ⊆ closedBall (0 : ℂ) (1 / 2) :=
      (convex_closedBall (0 : ℂ) (1 / 2)).segment_subset
        (mem_closedBall_zero_iff.mpr (by
          rw [norm_polar ((S.rBot_nonneg m).trans hr₁.1)]; exact hr₁.2.trans htop))
        (mem_closedBall_zero_iff.mpr (by
          rw [norm_polar ((S.rBot_nonneg m).trans hr₂.1)]; exact hr₂.2.trans htop))
    have hderiv : ∀ ζ ∈ segment ℝ (polar r₁ θ₁) (polar r₂ θ₂), ‖deriv f ζ‖ ≤ 2 := fun ζ hζ ↦ by
      have hc := norm_deriv_le_inv_one_sub_norm hR hf hbd
        (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1) (hseg hζ))
      have hinv2 : (1 - ‖ζ‖)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith [mem_closedBall_zero_iff.mp (hseg hζ)])
      rw [one_div] at hc; linarith
    have hmv := (convex_segment (polar r₁ θ₁) (polar r₂ θ₂)).norm_image_sub_le_of_norm_deriv_le
      (fun ζ hζ ↦ hf.differentiableAt (isOpen_ball.mem_nhds
        ((closedBall_subset_ball (by linarith : (1 / 2 : ℝ) < R)) (hseg hζ))))
      hderiv (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    have hdist : ‖polar r₁ θ₁ - polar r₂ θ₂‖ ≤ 1 / ((2 ^ m : ℕ) : ℝ) := by
      have hsub := norm_polar_sub_le ((S.rBot_nonneg m).trans hr₁.1) (hr₁.2.trans (by linarith))
        ((S.rBot_nonneg m).trans hr₂.1) (hr₂.2.trans (by linarith)) θ₁ θ₂
      have hr_diff : |r₁ - r₂| ≤ 1 / (4 * ((2 ^ m : ℕ) : ℝ)) := by
        have hgap := S.rTop_sub_rBot m; simp only [hb, ↓reduceIte] at hgap
        rw [abs_le]; constructor <;> linarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
      have hθ_diff : |θ₁ - θ₂| ≤ (S.angInt m).len := by
        have := (S.angInt m).right_sub_left
        rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
      have hlen : (S.angInt m).len ≤ 1 / (2 * ((2 ^ m : ℕ) : ℝ)) := by
        change 2 * π / (2 : ℝ) ^ (RefCell.colExp m S.band) ≤ _
        have hcc : (2 : ℝ) ^ RefCell.colExp m S.band = (RefCell.colCount m S.band : ℝ) := by
          exact_mod_cast (RefCell.colCount_eq_two_pow m S.band).symm
        rw [hcc]; simp only [RefCell.colCount, hb, ↓reduceIte]; push_cast
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_lt_four, h2m]
      have hsum : 1 / (4 * ((2 ^ m : ℕ) : ℝ)) + 1 / (2 * ((2 ^ m : ℕ) : ℝ)) ≤
          1 / ((2 ^ m : ℕ) : ℝ) := by
        field_simp [hNpos.ne']; linarith
      linarith
    have h2le3 : 2 * (1 / ((2 ^ m : ℕ) : ℝ)) ≤ 3 / ((2 ^ m : ℕ) : ℝ) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) hNpos.le
    calc ‖f (polar r₁ θ₁) - f (polar r₂ θ₂)‖
        ≤ 2 * ‖polar r₁ θ₁ - polar r₂ θ₂‖ := hmv
      _ ≤ 2 * (1 / ((2 ^ m : ℕ) : ℝ)) := by linarith
      _ ≤ 3 / ((2 ^ m : ℕ) : ℝ) := h2le3
  · have hb1 : 1 ≤ S.band := by omega
    set T := S.parentCoarse m
    have hseg : segment ℝ (polar r₁ θ₁) (polar r₂ θ₂) ⊆ closedBall (0 : ℂ) T.rTop :=
      (convex_closedBall (0 : ℂ) T.rTop).segment_subset
        (T.toSet_subset_closedBall
          (RefCell.toSet_subset_parentCoarse hV hb1 ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩))
        (T.toSet_subset_closedBall
          (RefCell.toSet_subset_parentCoarse hV hb1 ⟨r₂, hr₂, θ₂, hθ₂, rfl⟩))
    have hderiv : ∀ ζ ∈ segment ℝ (polar r₁ θ₁) (polar r₂ θ₂),
        ‖deriv f ζ‖ ≤ (2 : ℝ) ^ (S.band + 1) := fun ζ hζ ↦ by
      have hc := norm_deriv_le_inv_one_sub_norm hR hf hbd
        (closedBall_subset_ball T.rTop_lt_one (hseg hζ))
      have h1ζ : 1 / (2 : ℝ) ^ (S.band + 1) ≤ 1 - ‖ζ‖ := by
        have hle := mem_closedBall_zero_iff.mp (hseg hζ)
        unfold CoarseTile.rTop at hle; dsimp only [T, RefCell.parentCoarse] at hle; linarith
      have hinv' : (1 - ‖ζ‖)⁻¹ ≤ (1 / (2 : ℝ) ^ (S.band + 1))⁻¹ := inv_anti₀ (by positivity) h1ζ
      rw [one_div, inv_inv] at hinv'; rw [one_div] at hc; exact hc.trans hinv'
    have hmv := (convex_segment (polar r₁ θ₁) (polar r₂ θ₂)).norm_image_sub_le_of_norm_deriv_le
      (fun ζ hζ ↦ hf.differentiableAt (isOpen_ball.mem_nhds
        ((closedBall_subset_ball (T.rTop_lt_one.trans hR)) (hseg hζ))))
      hderiv (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    have hdist : ‖polar r₁ θ₁ - polar r₂ θ₂‖ ≤
        3 / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ)) := by
      have hr1_le : r₁ ≤ 1 := by
        have h1' := mem_closedBall_zero_iff.mp
          (T.toSet_subset_closedBall
            (RefCell.toSet_subset_parentCoarse hV hb1 ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩))
        rw [norm_polar ((S.rBot_nonneg m).trans hr₁.1)] at h1'
        exact h1'.trans T.rTop_lt_one.le
      have hr2_le : r₂ ≤ 1 := by
        have h2' := mem_closedBall_zero_iff.mp
          (T.toSet_subset_closedBall
            (RefCell.toSet_subset_parentCoarse hV hb1 ⟨r₂, hr₂, θ₂, hθ₂, rfl⟩))
        rw [norm_polar ((S.rBot_nonneg m).trans hr₂.1)] at h2'
        exact h2'.trans T.rTop_lt_one.le
      have hsub := norm_polar_sub_le ((S.rBot_nonneg m).trans hr₁.1) hr1_le
        ((S.rBot_nonneg m).trans hr₂.1) hr2_le θ₁ θ₂
      have hr_diff : |r₁ - r₂| ≤ 1 / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ)) := by
        have hgap := S.rTop_sub_rBot m; simp only [hb, ↓reduceIte] at hgap
        rw [abs_le]; constructor <;> linarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
      have hθ_diff : |θ₁ - θ₂| ≤ (S.angInt m).len := by
        have := (S.angInt m).right_sub_left
        rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
      have hlen : (S.angInt m).len ≤ 2 / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ)) := by
        change 2 * π / (2 : ℝ) ^ (RefCell.colExp m S.band) ≤ _
        have hcc : (2 : ℝ) ^ RefCell.colExp m S.band = (RefCell.colCount m S.band : ℝ) := by
          exact_mod_cast (RefCell.colCount_eq_two_pow m S.band).symm
        rw [hcc]; simp only [RefCell.colCount, hb, ↓reduceIte]; push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow : (2 : ℝ) ^ (S.band + 3) = 4 * (2 : ℝ) ^ (S.band + 1) := by
          rw [show S.band + 3 = (S.band + 1) + 2 by omega, pow_add]; ring
        rw [hpow]
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        nlinarith [Real.pi_lt_four,
          mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) (S.band + 1)) h2m]
      have hsum : 1 / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ)) +
          2 / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ)) =
          3 / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ)) := by ring
      linarith
    have hpow_ne : (2 : ℝ) ^ (S.band + 1) ≠ 0 := by positivity
    calc ‖f (polar r₁ θ₁) - f (polar r₂ θ₂)‖
        ≤ (2 : ℝ) ^ (S.band + 1) * ‖polar r₁ θ₁ - polar r₂ θ₂‖ := hmv
      _ ≤ (2 : ℝ) ^ (S.band + 1) * (3 / ((2 : ℝ) ^ (S.band + 1) * ((2 ^ m : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = 3 / ((2 ^ m : ℕ) : ℝ) := by field_simp [hpow_ne]

/-- Existence of a fine cutoff level `K₀ ≥ 1` and extrusion margin
`σ = min (σ_max / 2) (1 / 2^(K₀+2))` such that `‖f z - f w‖ ≤ η` on every radially extruded
coarse tile `extrudedCoarseSet K₀ σ j`. -/
theorem exists_fine_maxLevel {R η σ_max : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hη : 0 < η) (hσ_pos : 0 < σ_max) (hR_σ : 1 + σ_max < R) :
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧
      let σ : ℝ := min (σ_max / 2) (1 / (2 : ℝ) ^ (K₀ + 2))
      0 < σ ∧ σ ≤ σ_max / 2 ∧
      (∀ j < 2 ^ (K₀ + 3),
        ∀ z ∈ extrudedCoarseSet K₀ σ j, ∀ w ∈ extrudedCoarseSet K₀ σ j,
          ‖f z - f w‖ ≤ η) := by
  have huc : UniformContinuousOn f (closedBall (0 : ℂ) (1 + σ_max / 2)) :=
    (isCompact_closedBall (0 : ℂ) (1 + σ_max / 2)).uniformContinuousOn_of_continuous
      (hf.continuousOn.mono (closedBall_subset_ball (by linarith)))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := huc η hη
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / δ_uc)
  set K₀ : ℕ := max 1 K
  have hK₀1 : 1 ≤ K₀ := le_max_left _ _
  set σ : ℝ := min (σ_max / 2) (1 / (2 : ℝ) ^ (K₀ + 2))
  have hσ0 : 0 < σ := lt_min (by positivity) (by positivity)
  have hσ_le : σ ≤ σ_max / 2 := min_le_left _ _
  have hσ_pow : σ ≤ 1 / (2 : ℝ) ^ (K₀ + 2) := min_le_right _ _
  have h2K : 8 / δ_uc < (2 : ℝ) ^ K₀ := by
    have hK_le : (K : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast le_max_right 1 K
    have hpow : (K₀ : ℝ) < (2 : ℝ) ^ K₀ := by exact_mod_cast Nat.lt_two_pow_self (n := K₀)
    linarith
  refine ⟨K₀, hK₀1, hσ0, hσ_le, fun j _ z hz w hw ↦ ?_⟩
  rcases hz with ⟨r₁, hr₁, θ₁, hθ₁, rfl⟩
  rcases hw with ⟨r₂, hr₂, θ₂, hθ₂, rfl⟩
  have hr₁_nn : 0 ≤ r₁ := (CoarseTile.rBot_nonneg ⟨K₀, j⟩).trans hr₁.1
  have hr₂_nn : 0 ≤ r₂ := (CoarseTile.rBot_nonneg ⟨K₀, j⟩).trans hr₂.1
  have hz_cb : polar r₁ θ₁ ∈ closedBall (0 : ℂ) (1 + σ_max / 2) := by
    rw [mem_closedBall_zero_iff, norm_polar hr₁_nn]; linarith [hr₁.2]
  have hw_cb : polar r₂ θ₂ ∈ closedBall (0 : ℂ) (1 + σ_max / 2) := by
    rw [mem_closedBall_zero_iff, norm_polar hr₂_nn]; linarith [hr₂.2]
  have hdist_lt : dist (polar r₁ θ₁) (polar r₂ θ₂) < δ_uc := by
    rw [dist_eq_norm]
    have hsub : ‖polar r₁ θ₁ - polar r₂ θ₂‖ ≤ |r₁ - r₂| + (1 + σ) * |θ₁ - θ₂| := by
      have hdecomp : polar r₁ θ₁ - polar r₂ θ₂ =
          ((r₁ - r₂ : ℝ) : ℂ) * Complex.exp ((θ₁ : ℂ) * I) +
          (r₂ : ℂ) * (Complex.exp ((θ₁ : ℂ) * I) - Complex.exp ((θ₂ : ℂ) * I)) := by
        change (r₁ : ℂ) * Complex.exp ((θ₁ : ℂ) * I) - (r₂ : ℂ) * Complex.exp ((θ₂ : ℂ) * I) = _
        push_cast; ring
      rw [hdecomp]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₂_nn]
        have hch : ‖Complex.exp ((θ₁ : ℂ) * I) - Complex.exp ((θ₂ : ℂ) * I)‖ ≤ |θ₁ - θ₂| := by
          have h1' := norm_polar_sub_le zero_le_one le_rfl zero_le_one le_rfl θ₁ θ₂
          change ‖((1 : ℝ) : ℂ) * Complex.exp ((θ₁ : ℂ) * I) -
            ((1 : ℝ) : ℂ) * Complex.exp ((θ₂ : ℂ) * I)‖ ≤ _ at h1'
          simpa using h1'
        exact mul_le_mul hr₂.2 hch (norm_nonneg _) (by linarith)
    have hr_diff : |r₁ - r₂| ≤ 2 / (2 : ℝ) ^ K₀ := by
      have hpow4 : 1 / (2 : ℝ) ^ (K₀ + 2) ≤ 1 / (2 : ℝ) ^ K₀ :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      have h1le : r₁ ≤ 1 + σ := hr₁.2
      have h2le : r₂ ≤ 1 + σ := hr₂.2
      have h2pow : 1 / (2 : ℝ) ^ K₀ + 1 / (2 : ℝ) ^ K₀ = 2 / (2 : ℝ) ^ K₀ := by ring
      rw [abs_le]; constructor <;> linarith [hr₁.1, hr₂.1]
    have hθ_diff : |θ₁ - θ₂| ≤ 1 / (2 : ℝ) ^ K₀ := by
      have hlen := (CoarseTile.angInt ⟨K₀, j⟩).right_sub_left
      have h1' : |θ₁ - θ₂| ≤ (CoarseTile.angInt ⟨K₀, j⟩).len := by
        rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
      exact h1'.trans (by
        rw [CoarseTile.angInt_len]
        exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity))
    have hσ1 : 1 + σ ≤ 2 := by
      have : 1 / (2 : ℝ) ^ (K₀ + 2) ≤ 1 := (div_le_one (by positivity)).mpr
        (one_le_pow₀ (by norm_num))
      linarith
    have htot : ‖polar r₁ θ₁ - polar r₂ θ₂‖ ≤ 4 / (2 : ℝ) ^ K₀ := by
      have h1' : (1 + σ) * |θ₁ - θ₂| ≤ 2 * (1 / (2 : ℝ) ^ K₀) :=
        mul_le_mul hσ1 hθ_diff (abs_nonneg _) (by norm_num)
      have h24 : 2 / (2 : ℝ) ^ K₀ + 2 * (1 / (2 : ℝ) ^ K₀) = 4 / (2 : ℝ) ^ K₀ := by ring
      linarith
    have h4_lt : 4 / (2 : ℝ) ^ K₀ < δ_uc := by
      rw [div_lt_iff₀ (by positivity)]
      have h8 := (div_lt_iff₀ hδ_uc_pos).mp h2K
      linarith
    linarith
  rw [← dist_eq_norm]
  exact le_of_lt (hδ_uc (polar r₁ θ₁) hz_cb (polar r₂ θ₂) hw_cb hdist_lt)

/-- A finite-depth refined polar grid domain at refinement exponent `m` with Carleson boundary
layers separating `{‖f‖ < ε}` from `{‖f‖ ≥ α}` and uniform cell oscillation `≤ η`. -/
structure RefinedCarlesonDomain (m : ℕ) (ε α η : ℝ) (f : ℂ → ℂ)
    (K_bdy K_coarse : ℝ) where
  /-- Maximum dyadic level `K₀ ≥ 1`. -/
  maxLevel : ℕ
  /-- Lower bound `1 ≤ maxLevel`. -/
  hmaxLevel : 1 ≤ maxLevel
  /-- Extrusion width `σ > 0` above `sphere 0 1`. -/
  sigma : ℝ
  /-- Positivity `0 < sigma`. -/
  hsigma_pos : 0 < sigma
  /-- Boolean indicator of membership of the core disk `closedBall 0 (1 / (2 * 2^m))` in the
  domain. -/
  isCoreIn : Bool
  /-- Boolean indicator of membership of each refined cell in the domain. -/
  isInDom : RefCell → Bool
  /-- `isInDom` agrees with `isCoreIn` on the innermost ring `band = 0, row = 2`. -/
  hinner_ring : ∀ c < RefCell.colCount m 0, (isInDom ⟨0, 2, c⟩ = true) ↔ (isCoreIn = true)
  /-- Core disk amplitude separation. -/
  hcore_bd : ∀ z ∈ closedBall (0 : ℂ) (1 / (2 * ((2 ^ m : ℕ) : ℝ))),
    (isCoreIn = true → ‖f z‖ < α) ∧ (¬ isCoreIn = true → ε ≤ ‖f z‖)
  /-- Refined cell amplitude separation. -/
  hcell_bd : ∀ S, S.valid m maxLevel → ∀ z ∈ S.toSet m,
    (isInDom S = true → ‖f z‖ < α) ∧ (¬ isInDom S = true → ε ≤ ‖f z‖)
  /-- Refined cell oscillation bound. -/
  hcell_osc : ∀ S : RefCell, S.valid m maxLevel →
    ∀ z ∈ S.toSet m, ∀ w ∈ S.toSet m, ‖f z - f w‖ ≤ η
  /-- Level-`maxLevel` coarse uniformity and extruded oscillation/amplitude bounds. -/
  htop_coarse : ∀ j < 2 ^ (maxLevel + 3),
    (∀ r₁ < 2 ^ m, ∀ b₁ < 2 ^ m, ∀ r₂ < 2 ^ m, ∀ b₂ < 2 ^ m,
      (isInDom ⟨maxLevel, r₁, j * 2 ^ m + b₁⟩ = true) ↔
        (isInDom ⟨maxLevel, r₂, j * 2 ^ m + b₂⟩ = true)) ∧
    (∀ z ∈ extrudedCoarseSet maxLevel sigma j, ∀ w ∈ extrudedCoarseSet maxLevel sigma j,
      ‖f z - f w‖ ≤ η) ∧
    (∀ z ∈ extrudedCoarseSet maxLevel sigma j,
      (isInDom ⟨maxLevel, 0, j * 2 ^ m⟩ = true → ‖f z‖ < α) ∧
      (¬ isInDom ⟨maxLevel, 0, j * 2 ^ m⟩ = true → ε ≤ ‖f z‖))
  /-- Carleson packing of the refined boundary layer in bands `1 ≤ band ≤ maxLevel`. -/
  hbdy_carleson : ∀ L : DyadicInt, ∀ F : Finset RefCell,
    (∀ S ∈ F, RefCell.isBdy m maxLevel (fun S ↦ isInDom S = true) S ∧ 1 ≤ S.band ∧
      (S.angInt m).toSet ⊆ L.toSet) →
    ∑ S ∈ F, (S.angInt m).len ≤ K_bdy * L.len
  /-- Carleson packing of top-level coarse boundary tiles at level `maxLevel`. -/
  htop_bdy_carleson : ∀ L : DyadicInt, ∀ F : Finset ℕ,
    (∀ j ∈ F, j < 2 ^ (maxLevel + 3) ∧ isInDom ⟨maxLevel, 0, j * 2 ^ m⟩ = true ∧
      (¬ isInDom ⟨maxLevel, 0,
          ((j + 2 ^ (maxLevel + 3) - 1) % 2 ^ (maxLevel + 3)) * 2 ^ m⟩ = true ∨
       ¬ isInDom ⟨maxLevel, 0, ((j + 1) % 2 ^ (maxLevel + 3)) * 2 ^ m⟩ = true) ∧
      (CoarseTile.angInt ⟨maxLevel, j⟩).toSet ⊆ L.toSet) →
    ∑ j ∈ F, (CoarseTile.angInt ⟨maxLevel, j⟩).len ≤ K_coarse * L.len

/-- Core-disk membership predicate `D.isCoreIn = true`. -/
abbrev RefinedCarlesonDomain.coreIn {m : ℕ} {ε α η : ℝ} {f : ℂ → ℂ}
    {K_bdy K_coarse : ℝ} (D : RefinedCarlesonDomain m ε α η f K_bdy K_coarse) : Prop :=
  D.isCoreIn = true

/-- Refined-cell membership predicate `D.isInDom S = true`. -/
abbrev RefinedCarlesonDomain.inDom {m : ℕ} {ε α η : ℝ} {f : ℂ → ℂ}
    {K_bdy K_coarse : ℝ} (D : RefinedCarlesonDomain m ε α η f K_bdy K_coarse)
    (S : RefCell) : Prop :=
  D.isInDom S = true

-- Non-vacuity witness for `RefinedCarlesonDomain`.
example : Nonempty (RefinedCarlesonDomain 1 (1 / 2) 1 (1 / 2) (fun _ ↦ 0) 0 0) :=
  ⟨⟨1, le_rfl, 1 / 4, by norm_num, true, fun _ ↦ true, fun _ _ ↦ Iff.rfl,
    fun _ _ ↦ ⟨fun _ ↦ by norm_num, fun h ↦ absurd rfl h⟩,
    fun _ _ _ _ ↦ ⟨fun _ ↦ by norm_num, fun h ↦ absurd rfl h⟩,
    fun _ _ _ _ _ _ ↦ by simp,
    fun _ _ ↦ ⟨fun _ _ _ _ _ _ _ _ ↦ Iff.rfl, fun _ _ _ _ ↦ by simp,
      fun _ _ ↦ ⟨fun _ ↦ by norm_num, fun h ↦ absurd rfl h⟩⟩,
    fun _ F hF ↦ by
      simp [Finset.eq_empty_of_forall_notMem fun S hS ↦
        (hF S hS).1.2.2.elim fun _ hS' ↦ hS'.2.2 rfl],
    fun _ F hF ↦ by
      simp [Finset.eq_empty_of_forall_notMem fun j hj ↦ by
        rcases (hF j hj).2.2.1 with h | h <;> exact h rfl]⟩⟩

end PaperLib.Complex.WickTiles
