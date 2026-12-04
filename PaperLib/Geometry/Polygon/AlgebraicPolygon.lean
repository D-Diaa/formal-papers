module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# Algebraic Polygon Realization for Strictly Admissible Side Lengths

This module defines strict polygon admissibility for finite tuples of positive real side lengths
and proves that any strictly polygon-admissible tuple of at least three positive real algebraic
numbers is realized as the moduli of nonzero complex algebraic numbers summing to zero with
prescribed initial vector, all under standard Lean axioms.

## Main Definitions and Results

- `Geometry.IsStrictlyPolygonAdmissible`: strict triangle-type inequalities characterizing tuples
  of positive side lengths that bound a nondegenerate closed polygon.
- `Geometry.isStrictlyPolygonAdmissible_iff`: unfolding characterization of
  `Geometry.IsStrictlyPolygonAdmissible`.
- `Geometry.exists_algebraic_split`: splits an algebraic complex vector of length `c` into two
  algebraic complex vectors of prescribed algebraic lengths `a` and `b` satisfying
  `|a - b| < c < a + b`.
- `Geometry.exists_algebraic_polygon`: realizes any strictly polygon-admissible tuple of at least
  three positive real algebraic numbers as the moduli of nonzero complex algebraic numbers summing
  to zero with prescribed first vector.
- `Geometry.isStrictlyPolygonAdmissible_one_cons_of_mem_Ico`: uniform strict polygon
  admissibility for `(1, r 0, ..., r (⌈lam⌉ - 1))` when `1 < lam` and each `r j ∈ [1, lam)`.
-/

@[expose] public section

namespace Geometry

open scoped BigOperators

/-! ### Strict polygon admissibility -/

/-- A tuple `(ℓ 0, ..., ℓ m)` of real numbers is strictly polygon-admissible if every entry is
strictly positive and strictly less than the sum of the remaining entries. -/
def IsStrictlyPolygonAdmissible {m : ℕ} (ℓ : Fin (m + 1) → ℝ) : Prop :=
  ∀ j : Fin (m + 1), 0 < ℓ j ∧ ℓ j < ∑ k ∈ Finset.univ.erase j, ℓ k

/-- Characterization of `Geometry.IsStrictlyPolygonAdmissible` by strict positivity and strict
triangle inequalities for every side length. -/
@[simp]
theorem isStrictlyPolygonAdmissible_iff {m : ℕ} {ℓ : Fin (m + 1) → ℝ} :
    IsStrictlyPolygonAdmissible ℓ ↔
      ∀ j : Fin (m + 1), 0 < ℓ j ∧ ℓ j < ∑ k ∈ Finset.univ.erase j, ℓ k :=
  Iff.rfl

/-! ### Algebraicity helpers over `ℚ` -/

private theorem isAlgebraic_real_add {x y : ℝ}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : IsAlgebraic ℚ (x + y) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℝ).add_mem
      (mem_algebraicClosure_iff.mpr hx) (mem_algebraicClosure_iff.mpr hy))

private theorem isAlgebraic_real_sub {x y : ℝ}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : IsAlgebraic ℚ (x - y) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℝ).sub_mem
      (mem_algebraicClosure_iff.mpr hx) (mem_algebraicClosure_iff.mpr hy))

private theorem isAlgebraic_real_mul {x y : ℝ}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : IsAlgebraic ℚ (x * y) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℝ).mul_mem
      (mem_algebraicClosure_iff.mpr hx) (mem_algebraicClosure_iff.mpr hy))

private theorem isAlgebraic_real_div {x y : ℝ}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y) : IsAlgebraic ℚ (x / y) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℝ).div_mem
      (mem_algebraicClosure_iff.mpr hx) (mem_algebraicClosure_iff.mpr hy))

private theorem isAlgebraic_real_pow {x : ℝ} (hx : IsAlgebraic ℚ x) (n : ℕ) :
    IsAlgebraic ℚ (x ^ n) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℝ).pow_mem (mem_algebraicClosure_iff.mpr hx) n)

private theorem isAlgebraic_real_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx : IsAlgebraic ℚ x) :
    IsAlgebraic ℚ (Real.sqrt x) := by
  refine IsAlgebraic.of_pow (by decide : 0 < 2) ?_
  rwa [Real.sq_sqrt hx0]

private theorem isAlgebraic_complex_add {z w : ℂ}
    (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w) : IsAlgebraic ℚ (z + w) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℂ).add_mem
      (mem_algebraicClosure_iff.mpr hz) (mem_algebraicClosure_iff.mpr hw))

private theorem isAlgebraic_complex_sub {z w : ℂ}
    (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w) : IsAlgebraic ℚ (z - w) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℂ).sub_mem
      (mem_algebraicClosure_iff.mpr hz) (mem_algebraicClosure_iff.mpr hw))

private theorem isAlgebraic_complex_mul {z w : ℂ}
    (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w) : IsAlgebraic ℚ (z * w) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℂ).mul_mem
      (mem_algebraicClosure_iff.mpr hz) (mem_algebraicClosure_iff.mpr hw))

private theorem isAlgebraic_complex_div {z w : ℂ}
    (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w) : IsAlgebraic ℚ (z / w) :=
  mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℂ).div_mem
      (mem_algebraicClosure_iff.mpr hz) (mem_algebraicClosure_iff.mpr hw))

private theorem isAlgebraic_complex_I : IsAlgebraic ℚ Complex.I := by
  refine IsAlgebraic.of_pow (by decide : 0 < 2) ?_
  rw [Complex.I_sq]
  exact mem_algebraicClosure_iff.mp
    ((algebraicClosure ℚ ℂ).neg_mem (algebraicClosure ℚ ℂ).one_mem)

/-! ### Algebraic vector splitting and polygon realization -/

/-- Any complex algebraic vector `w` of length `c` splits as `x + y = w` with `x, y` algebraic
over `ℚ` and `‖x‖ = a`, `‖y‖ = b` whenever `a, b, c` are positive real algebraic numbers
satisfying `|a - b| < c < a + b`. -/
theorem exists_algebraic_split {a b c : ℝ}
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (hab_lt : |a - b| < c) (hc_lt : c < a + b)
    {w : ℂ} (hw : IsAlgebraic ℚ w) (hw_norm : ‖w‖ = c) :
    ∃ x y : ℂ, IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y ∧ x + y = w ∧ ‖x‖ = a ∧ ‖y‖ = b := by
  have hc_ne : c ≠ 0 := hc0.ne'
  have hcC_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
  set A : ℝ := (a ^ 2 + c ^ 2 - b ^ 2) / (2 * c)
  have hdiff_pos : 0 < a ^ 2 - A ^ 2 := by
    have h1 : 0 < c - (a - b) := by linarith [(abs_lt.mp hab_lt).2]
    have h2 : 0 < c + (a - b) := by linarith [(abs_lt.mp hab_lt).1]
    have h3 : 0 < a + b - c := by linarith
    have h4 : 0 < a + b + c := by linarith
    have hnum :
        4 * a ^ 2 * c ^ 2 - (a ^ 2 + c ^ 2 - b ^ 2) ^ 2 =
          (c - (a - b)) * (c + (a - b)) * (a + b - c) * (a + b + c) := by
      ring
    have hident :
        a ^ 2 - A ^ 2 =
          (4 * a ^ 2 * c ^ 2 - (a ^ 2 + c ^ 2 - b ^ 2) ^ 2) / (4 * c ^ 2) := by
      dsimp [A]
      field_simp [hc_ne]
      ring
    rw [hident, hnum]
    positivity
  set B : ℝ := Real.sqrt (a ^ 2 - A ^ 2)
  have hB_sq : B ^ 2 = a ^ 2 - A ^ 2 := Real.sq_sqrt hdiff_pos.le
  have hA_alg : IsAlgebraic ℚ A := by
    dsimp [A]
    refine isAlgebraic_real_div
      (isAlgebraic_real_sub
        (isAlgebraic_real_add (isAlgebraic_real_pow ha 2) (isAlgebraic_real_pow hc 2))
        (isAlgebraic_real_pow hb 2))
      (isAlgebraic_real_mul (isAlgebraic_natCast (R := ℚ) 2) hc)
  have hB_alg : IsAlgebraic ℚ B :=
    isAlgebraic_real_sqrt hdiff_pos.le
      (isAlgebraic_real_sub (isAlgebraic_real_pow ha 2) (isAlgebraic_real_pow hA_alg 2))
  set x₀ : ℂ := (A : ℂ) + (B : ℂ) * Complex.I
  set y₀ : ℂ := (c : ℂ) - x₀
  have hx₀_alg : IsAlgebraic ℚ x₀ :=
    isAlgebraic_complex_add hA_alg.algebraMap
      (isAlgebraic_complex_mul hB_alg.algebraMap isAlgebraic_complex_I)
  have hy₀_alg : IsAlgebraic ℚ y₀ :=
    isAlgebraic_complex_sub hc.algebraMap hx₀_alg
  have hx₀_norm : ‖x₀‖ = a := by
    have hsq : ‖x₀‖ ^ 2 = a ^ 2 := by
      rw [Complex.sq_norm]
      have hnsq : Complex.normSq x₀ = A ^ 2 + B ^ 2 := by
        simp [x₀, Complex.normSq_apply, sq]
      linarith
    nlinarith [norm_nonneg x₀]
  have hy₀_norm : ‖y₀‖ = b := by
    have h2cA : 2 * c * A = a ^ 2 + c ^ 2 - b ^ 2 := by
      dsimp [A]
      field_simp [hc_ne]
    have hsq : ‖y₀‖ ^ 2 = b ^ 2 := by
      rw [Complex.sq_norm]
      have hnsq : Complex.normSq y₀ = (c - A) ^ 2 + B ^ 2 := by
        simp [y₀, x₀, Complex.normSq_apply, sq]
      nlinarith
    nlinarith [norm_nonneg y₀]
  refine ⟨(w / (c : ℂ)) * x₀, (w / (c : ℂ)) * y₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact isAlgebraic_complex_mul (isAlgebraic_complex_div hw hc.algebraMap) hx₀_alg
  · exact isAlgebraic_complex_mul (isAlgebraic_complex_div hw hc.algebraMap) hy₀_alg
  · calc
      (w / (c : ℂ)) * x₀ + (w / (c : ℂ)) * y₀
          = (w / (c : ℂ)) * (x₀ + y₀) := by ring
      _ = (w / (c : ℂ)) * (c : ℂ) := by simp [y₀]
      _ = w := div_mul_cancel₀ w hcC_ne
  · rw [norm_mul, norm_div, hw_norm, Complex.norm_real, Real.norm_of_nonneg hc0.le,
      div_self hc_ne, one_mul, hx₀_norm]
  · rw [norm_mul, norm_div, hw_norm, Complex.norm_real, Real.norm_of_nonneg hc0.le,
      div_self hc_ne, one_mul, hy₀_norm]

private theorem sum_erase_castSucc_last {m : ℕ} (ℓ : Fin (m + 2) → ℝ) :
    ∑ k ∈ Finset.univ.erase (Fin.last m).castSucc, ℓ k =
      (∑ i : Fin m, ℓ i.castSucc.castSucc) + ℓ (Fin.last (m + 1)) := by
  have htot :
      ∑ k : Fin (m + 2), ℓ k =
        (∑ i : Fin m, ℓ i.castSucc.castSucc) + ℓ (Fin.last m).castSucc +
          ℓ (Fin.last (m + 1)) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have herase :
      (∑ k ∈ Finset.univ.erase (Fin.last m).castSucc, ℓ k) + ℓ (Fin.last m).castSucc =
        ∑ k : Fin (m + 2), ℓ k :=
    Finset.sum_erase_add Finset.univ ℓ (Finset.mem_univ _)
  linarith

private theorem sum_erase_last {m : ℕ} (ℓ : Fin (m + 2) → ℝ) :
    ∑ k ∈ Finset.univ.erase (Fin.last (m + 1)), ℓ k =
      (∑ i : Fin m, ℓ i.castSucc.castSucc) + ℓ (Fin.last m).castSucc := by
  have htot :
      ∑ k : Fin (m + 2), ℓ k =
        (∑ i : Fin m, ℓ i.castSucc.castSucc) + ℓ (Fin.last m).castSucc +
          ℓ (Fin.last (m + 1)) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have herase :
      (∑ k ∈ Finset.univ.erase (Fin.last (m + 1)), ℓ k) + ℓ (Fin.last (m + 1)) =
        ∑ k : Fin (m + 2), ℓ k :=
    Finset.sum_erase_add Finset.univ ℓ (Finset.mem_univ _)
  linarith

private theorem sum_erase_prefix {m : ℕ} (ℓ : Fin (m + 2) → ℝ) (i : Fin m) :
    ∑ k ∈ Finset.univ.erase i.castSucc.castSucc, ℓ k =
      (∑ j ∈ Finset.univ.erase i, ℓ j.castSucc.castSucc) +
        ℓ (Fin.last m).castSucc + ℓ (Fin.last (m + 1)) := by
  have htot :
      ∑ k : Fin (m + 2), ℓ k =
        (∑ j : Fin m, ℓ j.castSucc.castSucc) + ℓ (Fin.last m).castSucc +
          ℓ (Fin.last (m + 1)) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have herase1 :
      (∑ k ∈ Finset.univ.erase i.castSucc.castSucc, ℓ k) + ℓ i.castSucc.castSucc =
        ∑ k : Fin (m + 2), ℓ k :=
    Finset.sum_erase_add Finset.univ ℓ (Finset.mem_univ _)
  have herase2 :
      (∑ j ∈ Finset.univ.erase i, ℓ j.castSucc.castSucc) + ℓ i.castSucc.castSucc =
        ∑ j : Fin m, ℓ j.castSucc.castSucc :=
    Finset.sum_erase_add Finset.univ (fun j : Fin m => ℓ j.castSucc.castSucc) (Finset.mem_univ i)
  linarith

private theorem exists_rat_reduction_length {m : ℕ} (hm : 2 ≤ m)
    {ℓ : Fin (m + 2) → ℝ} (hadm : IsStrictlyPolygonAdmissible ℓ) :
    let a := ℓ (Fin.last m).castSucc
    let b := ℓ (Fin.last (m + 1))
    let R := ∑ i : Fin m, ℓ i.castSucc.castSucc
    let C := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i : Fin m => ℓ i.castSucc.castSucc)
    ∃ q : ℚ,
      |a - b| < (q : ℝ) ∧
      2 * C - R < (q : ℝ) ∧
      0 < (q : ℝ) ∧
      (q : ℝ) < a + b ∧
      (q : ℝ) < R := by
  intro a b R C
  have hm0 : 0 < m := by omega
  have ha0 : 0 < a := (hadm (Fin.last m).castSucc).1
  have hb0 : 0 < b := (hadm (Fin.last (m + 1))).1
  have hab_lt_R : |a - b| < R := by
    have ha_lt : a < R + b := by
      have h := (hadm (Fin.last m).castSucc).2
      rwa [sum_erase_castSucc_last] at h
    have hb_lt : b < R + a := by
      have h := (hadm (Fin.last (m + 1))).2
      rwa [sum_erase_last] at h
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hab_lt_add : |a - b| < a + b :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
      (fun i : Fin m => ℓ i.castSucc.castSucc)
  have hC_eq : C = ℓ i₀.castSucc.castSucc := hi₀
  have h2C_sub_R_lt_ab : 2 * C - R < a + b := by
    have hCi₀ := (hadm i₀.castSucc.castSucc).2
    rw [sum_erase_prefix] at hCi₀
    have herase_add :
        (∑ j ∈ Finset.univ.erase i₀, ℓ j.castSucc.castSucc) + C = R := by
      rw [hC_eq]
      exact Finset.sum_erase_add Finset.univ (fun j : Fin m => ℓ j.castSucc.castSucc)
        (Finset.mem_univ i₀)
    linarith
  have h2C_sub_R_lt_R : 2 * C - R < R := by
    have hex_other : ∃ i₁ : Fin m, i₁ ≠ i₀ := by
      by_cases h0 : i₀ = ⟨0, hm0⟩
      · exact ⟨⟨1, by omega⟩, by simp [h0]⟩
      · exact ⟨⟨0, hm0⟩, Ne.symm h0⟩
    obtain ⟨i₁, hi₁_ne⟩ := hex_other
    have hi₁_pos : 0 < ℓ i₁.castSucc.castSucc := (hadm i₁.castSucc.castSucc).1
    have hle : ℓ i₀.castSucc.castSucc + ℓ i₁.castSucc.castSucc ≤ R := by
      have hmem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi₁_ne, Finset.mem_univ _⟩
      have hsingle :
          ℓ i₁.castSucc.castSucc ≤
            ∑ j ∈ Finset.univ.erase i₀, ℓ j.castSucc.castSucc :=
        Finset.single_le_sum (fun j _ => (hadm j.castSucc.castSucc).1.le) hmem
      have herase_add :=
        Finset.sum_erase_add Finset.univ (fun j : Fin m => ℓ j.castSucc.castSucc)
          (Finset.mem_univ i₀)
      linarith
    linarith
  have hR_pos : 0 < R := by
    have h0_pos : 0 < ℓ (⟨0, hm0⟩ : Fin m).castSucc.castSucc :=
      (hadm (⟨0, hm0⟩ : Fin m).castSucc.castSucc).1
    have hle : ℓ (⟨0, hm0⟩ : Fin m).castSucc.castSucc ≤ R :=
      Finset.single_le_sum (fun (j : Fin m) _ => (hadm j.castSucc.castSucc).1.le)
        (Finset.mem_univ _)
    linarith
  have hL_lt_U : max |a - b| (max (2 * C - R) 0) < min (a + b) R := by
    refine lt_min (max_lt hab_lt_add (max_lt h2C_sub_R_lt_ab (by linarith))) ?_
    exact max_lt hab_lt_R (max_lt h2C_sub_R_lt_R hR_pos)
  obtain ⟨q, hqL, hqU⟩ := exists_rat_btwn hL_lt_U
  refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (le_max_left _ _) hqL
  · exact lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hqL
  · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hqL
  · exact lt_of_lt_of_le hqU (min_le_left _ _)
  · exact lt_of_lt_of_le hqU (min_le_right _ _)

/-- Any strictly polygon-admissible tuple `(ℓ 0, ..., ℓ m)` (`m ≥ 2`) of positive real algebraic
numbers is realized as the moduli of nonzero complex algebraic numbers `ξ 0, ..., ξ m` summing to
zero with `ξ 0 = ℓ 0`. -/
theorem exists_algebraic_polygon {m : ℕ} (hm : 2 ≤ m) {ℓ : Fin (m + 1) → ℝ}
    (halg : ∀ j, IsAlgebraic ℚ (ℓ j)) (hadm : IsStrictlyPolygonAdmissible ℓ) :
    ∃ ξ : Fin (m + 1) → ℂ,
      (∀ j, ξ j ≠ 0) ∧
      (∀ j, IsAlgebraic ℚ (ξ j)) ∧
      (∀ j, ‖ξ j‖ = ℓ j) ∧
      ∑ j, ξ j = 0 ∧
      ξ 0 = (ℓ 0 : ℂ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h0_pos : 0 < ℓ 0 := (hadm 0).1
    have h1_pos : 0 < ℓ 1 := (hadm 1).1
    have h2_pos : 0 < ℓ 2 := (hadm 2).1
    have h0_lt : ℓ 0 < ℓ 1 + ℓ 2 := by
      have h := (hadm 0).2
      have herase : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
      rw [herase, Finset.sum_pair (by decide)] at h
      exact h
    have h1_lt : ℓ 1 < ℓ 0 + ℓ 2 := by
      have h := (hadm 1).2
      have herase : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
      rw [herase, Finset.sum_pair (by decide)] at h
      exact h
    have h2_lt : ℓ 2 < ℓ 0 + ℓ 1 := by
      have h := (hadm 2).2
      have herase : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
      rw [herase, Finset.sum_pair (by decide)] at h
      exact h
    have hw_alg : IsAlgebraic ℚ (-(ℓ 0 : ℂ)) :=
      mem_algebraicClosure_iff.mp
        ((algebraicClosure ℚ ℂ).neg_mem (mem_algebraicClosure_iff.mpr (halg 0).algebraMap))
    have hw_norm : ‖-(ℓ 0 : ℂ)‖ = ℓ 0 := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg h0_pos.le]
    obtain ⟨x, y, hx_alg, hy_alg, hxy, hx_norm, hy_norm⟩ :=
      exists_algebraic_split (halg 1) (halg 2) (halg 0) h1_pos h2_pos h0_pos
        (abs_lt.mpr ⟨by linarith, by linarith⟩) h0_lt hw_alg hw_norm
    have hnorm : ∀ j : Fin 3, ‖(![(ℓ 0 : ℂ), x, y] : Fin 3 → ℂ) j‖ = ℓ j := by
      intro j
      fin_cases j
      · simp [Complex.norm_real, Real.norm_of_nonneg h0_pos.le]
      · exact hx_norm
      · exact hy_norm
    refine ⟨![(ℓ 0 : ℂ), x, y],
      fun j => norm_pos_iff.mp ((hnorm j).symm ▸ (hadm j).1), ?_, hnorm, ?_, rfl⟩
    · intro j
      fin_cases j
      · exact (halg 0).algebraMap
      · exact hx_alg
      · exact hy_alg
    · simp [Fin.sum_univ_three, add_assoc, hxy]
  | succ m hm ih =>
    let a : ℝ := ℓ (Fin.last m).castSucc
    let b : ℝ := ℓ (Fin.last (m + 1))
    let prefixℓ : Fin m → ℝ := fun i => ℓ i.castSucc.castSucc
    let R : ℝ := ∑ i : Fin m, prefixℓ i
    let C : ℝ := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ prefixℓ
    obtain ⟨q, hab_lt, h2CR_lt, hq0, hq_ab, hq_R⟩ := exists_rat_reduction_length hm hadm
    let δ : ℝ := (q : ℝ)
    let ℓ' : Fin (m + 1) → ℝ := Fin.snoc prefixℓ δ
    have hℓ'_alg : ∀ j : Fin (m + 1), IsAlgebraic ℚ (ℓ' j) := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [ℓ', Fin.snoc_last]
        exact isAlgebraic_ratCast ℚ q
      · intro i
        simp only [ℓ', Fin.snoc_castSucc]
        exact halg i.castSucc.castSucc
    have hℓ'_adm : IsStrictlyPolygonAdmissible ℓ' := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [ℓ', Fin.snoc_last]
        refine ⟨hq0, ?_⟩
        have herase : ∑ k ∈ Finset.univ.erase (Fin.last m), Fin.snoc prefixℓ δ k = R := by
          have herase_add :=
            Finset.sum_erase_add Finset.univ (Fin.snoc prefixℓ δ) (Finset.mem_univ (Fin.last m))
          rw [Fin.sum_univ_castSucc] at herase_add
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at herase_add
          linarith
        rw [herase]
        exact hq_R
      · intro i
        simp only [ℓ', Fin.snoc_castSucc]
        refine ⟨(hadm i.castSucc.castSucc).1, ?_⟩
        have herase :
            ∑ k ∈ Finset.univ.erase i.castSucc, Fin.snoc prefixℓ δ k =
              (R - prefixℓ i) + δ := by
          have herase_add :=
            Finset.sum_erase_add Finset.univ (Fin.snoc prefixℓ δ) (Finset.mem_univ i.castSucc)
          rw [Fin.sum_univ_castSucc] at herase_add
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at herase_add
          linarith
        rw [herase]
        have hi_le_C : prefixℓ i ≤ C :=
          Finset.le_sup' prefixℓ (Finset.mem_univ i)
        linarith
    obtain ⟨η, _, hη_alg, hη_norm, hη_sum, hη_zero⟩ := ih hℓ'_alg hℓ'_adm
    have hw_norm : ‖η (Fin.last m)‖ = δ := by
      simpa [ℓ', Fin.snoc_last] using hη_norm (Fin.last m)
    obtain ⟨x, y, hx_alg, hy_alg, hxy, hx_norm, hy_norm⟩ :=
      exists_algebraic_split (halg (Fin.last m).castSucc) (halg (Fin.last (m + 1)))
        (isAlgebraic_ratCast ℚ q) (hadm (Fin.last m).castSucc).1 (hadm (Fin.last (m + 1))).1
        hq0 hab_lt hq_ab (hη_alg (Fin.last m)) hw_norm
    let ξ : Fin (m + 2) → ℂ := Fin.snoc (Fin.snoc (fun i : Fin m => η i.castSucc) x) y
    have hξ_norm : ∀ j : Fin (m + 2), ‖ξ j‖ = ℓ j := by
      intro j
      refine Fin.lastCases ?_ (fun j' => Fin.lastCases ?_ ?_ j') j
      · simpa [ξ, b] using hy_norm
      · simpa [ξ, a] using hx_norm
      · intro i
        simpa [ξ, prefixℓ, ℓ'] using hη_norm i.castSucc
    refine ⟨ξ, fun j => norm_pos_iff.mp ((hξ_norm j).symm ▸ (hadm j).1), ?_, hξ_norm, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun j' => Fin.lastCases ?_ ?_ j') j
      · simpa [ξ] using hy_alg
      · simpa [ξ] using hx_alg
      · intro i
        simpa [ξ] using hη_alg i.castSucc
    · calc
        ∑ j : Fin (m + 2), ξ j
            = (∑ i : Fin m, η i.castSucc) + x + y := by
              simp [ξ, Fin.sum_univ_castSucc]
        _ = (∑ i : Fin m, η i.castSucc) + η (Fin.last m) := by
              rw [add_assoc, hxy]
        _ = ∑ j : Fin (m + 1), η j := by
              rw [Fin.sum_univ_castSucc]
        _ = 0 := hη_sum
    · have hzero1 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
      have hzero2 : (0 : Fin (m + 1)) = (⟨0, by omega⟩ : Fin m).castSucc := rfl
      calc
        ξ 0 = ξ (0 : Fin (m + 1)).castSucc := by rw [hzero1]
        _ = ξ (⟨0, by omega⟩ : Fin m).castSucc.castSucc := by rw [hzero2]
        _ = η (⟨0, by omega⟩ : Fin m).castSucc := by simp only [ξ, Fin.snoc_castSucc]
        _ = η 0 := by rw [← hzero2]
        _ = (ℓ' 0 : ℂ) := hη_zero
        _ = (ℓ' (⟨0, by omega⟩ : Fin m).castSucc : ℂ) := by rw [hzero2]
        _ = (ℓ (⟨0, by omega⟩ : Fin m).castSucc.castSucc : ℂ) := by
              simp only [ℓ', prefixℓ, Fin.snoc_castSucc]
        _ = (ℓ (0 : Fin (m + 1)).castSucc : ℂ) := by rw [← hzero2]
        _ = (ℓ 0 : ℂ) := by rw [← hzero1]

/-! ### Uniform polygon admissibility for `⌈lam⌉ + 1` sides -/

/-- For `1 < lam` and `M = ⌈lam⌉`, any tuple `(1, r 0, ..., r (M - 1))` with `r j ∈ [1, lam)` is
strictly polygon-admissible. -/
theorem isStrictlyPolygonAdmissible_one_cons_of_mem_Ico {lam : ℝ} (hlam : 1 < lam)
    {r : Fin (Nat.ceil lam) → ℝ} (hr : ∀ j, r j ∈ Set.Ico 1 lam) :
    IsStrictlyPolygonAdmissible (Fin.cons 1 r) := by
  have hlam_le_M : lam ≤ (Nat.ceil lam : ℝ) := Nat.le_ceil lam
  have hentry :
      ∀ k : Fin (Nat.ceil lam + 1),
        1 ≤ Fin.cons (α := fun _ => ℝ) 1 r k ∧
          Fin.cons (α := fun _ => ℝ) 1 r k < (Nat.ceil lam : ℝ) := by
    intro k
    refine Fin.cases ?_ ?_ k
    · simp only [Fin.cons_zero]
      exact ⟨le_rfl, lt_of_lt_of_le hlam hlam_le_M⟩
    · intro j
      simp only [Fin.cons_succ]
      exact ⟨(hr j).1, lt_of_lt_of_le (hr j).2 hlam_le_M⟩
  intro j
  refine ⟨lt_of_lt_of_le zero_lt_one (hentry j).1, ?_⟩
  have hsum_ge :
      (Nat.ceil lam : ℝ) ≤
        ∑ k ∈ Finset.univ.erase j, Fin.cons (α := fun _ => ℝ) 1 r k := by
    calc
      (Nat.ceil lam : ℝ) = ∑ _k ∈ Finset.univ.erase j, (1 : ℝ) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
      _ ≤ ∑ k ∈ Finset.univ.erase j, Fin.cons (α := fun _ => ℝ) 1 r k :=
        Finset.sum_le_sum fun k _ => (hentry k).1
  exact lt_of_lt_of_le (hentry j).2 hsum_ge

end Geometry
