module

public import PaperLib.NumericalAnalysis.Approximation.SplineProduct.Closure

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Spline Product Non-Vacuity and Sharpness Witnesses

Constructs concrete non-vacuity and sharpness witnesses for Mørken's spline product closure and
exact spline-product integration on the hat-spline grid `BSpline.hatGrid` and the `C¹` quadratic
grid `BSpline.c1QuadGrid`.

## Main declarations

* `BSpline.hatGrid`, `BSpline.c1QuadGrid`, `BSpline.isOpen_hatGrid`, `BSpline.isOpen_c1QuadGrid`,
  `BSpline.exists_hat_product_quadrature_witness`, `BSpline.exists_hat_product_not_mem_c1QuadGrid`
-/

@[expose] public section

open Finset Matrix MeasureTheory Polynomial
open scoped BigOperators Matrix Polynomial

namespace BSpline

open KnotVector

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

/-- Clamped degree-`1` hat-function knot vector on `[0, 1]` with breakpoints `0, 1/2, 1`. -/
noncomputable def hatGrid : KnotVector where
  numIntervals := 2
  knot := fun i ↦ (i.val : ℝ) / 2
  mult := fun i ↦ if i.val = 1 then 1 else 2
  degree := 1

theorem hatGrid_def : hatGrid = ⟨2, fun i ↦ (i.val : ℝ) / 2,
    fun i ↦ if i.val = 1 then 1 else 2, 1⟩ := rfl

/-- Clamped `C¹` quadratic knot vector on `[0, 1]` with breakpoints `0, 1/2, 1`. -/
noncomputable def c1QuadGrid : KnotVector where
  numIntervals := 2
  knot := fun i ↦ (i.val : ℝ) / 2
  mult := fun i ↦ if i.val = 1 then 1 else 3
  degree := 2

theorem c1QuadGrid_def : c1QuadGrid = ⟨2, fun i ↦ (i.val : ℝ) / 2,
    fun i ↦ if i.val = 1 then 1 else 3, 2⟩ := rfl

theorem isOpen_hatGrid : hatGrid.IsOpen := by
  refine ⟨⟨Nat.zero_lt_two, fun i j hij ↦ by
      have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij; dsimp [hatGrid]; linarith,
    fun i ↦ by fin_cases i <;> simp [hatGrid],
    fun i ↦ by fin_cases i <;> simp [hatGrid]⟩,
    by simp [hatGrid], by simp [hatGrid], fun i hi0 hilt ↦ by
      have hi1 : i.val = 1 := by dsimp [hatGrid] at hilt; omega
      simp [hatGrid, hi1]⟩

theorem isOpen_c1QuadGrid : c1QuadGrid.IsOpen := by
  refine ⟨⟨Nat.zero_lt_two, fun i j hij ↦ by
      have : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij; dsimp [c1QuadGrid]; linarith,
    fun i ↦ by fin_cases i <;> simp [c1QuadGrid],
    fun i ↦ by fin_cases i <;> simp [c1QuadGrid]⟩,
    by simp [c1QuadGrid], by simp [c1QuadGrid], fun i hi0 hilt ↦ by
      have hi1 : i.val = 1 := by dsimp [c1QuadGrid] at hilt; omega
      simp [c1QuadGrid, hi1]⟩

private lemma expandedKnot_three_half (Ξ : KnotVector) (hn : Ξ.numIntervals = 2)
    (hk : ∀ i : Fin (Ξ.numIntervals + 1), Ξ.knot i = (i.val : ℝ) / 2) (m₀ m₁ m₂ : ℕ)
    (hm₀ : Ξ.mult ⟨0, by omega⟩ = m₀) (hm₁ : Ξ.mult ⟨1, by omega⟩ = m₁)
    (hm₂ : Ξ.mult ⟨2, by omega⟩ = m₂) (_hm₀_pos : 0 < m₀) (_hm₁_pos : 0 < m₁) (_hm₂_pos : 0 < m₂)
    (idx : ℕ) :
    Ξ.expandedKnot idx = if idx < m₀ then 0 else if idx < m₀ + m₁ then 1 / 2 else 1 := by
  let i₀ : Fin (Ξ.numIntervals + 1) := ⟨0, by omega⟩
  let i₁ : Fin (Ξ.numIntervals + 1) := ⟨1, by omega⟩
  let i₂ : Fin (Ξ.numIntervals + 1) := ⟨2, by omega⟩
  have hpi₀ : Ξ.prevCumMult i₀ = 0 := Ξ.prevCumMult_zero
  have hc₀ : Ξ.cumMult i₀ = m₀ := by rw [← Ξ.prevCumMult_add_mult i₀, hpi₀, zero_add]; exact hm₀
  have hpi₁ : Ξ.prevCumMult i₁ = m₀ := by
    have hs : (⟨0, by omega⟩ : Fin Ξ.numIntervals).succ = i₁ := by ext; rfl
    have hc : (⟨0, by omega⟩ : Fin Ξ.numIntervals).castSucc = i₀ := by ext; rfl
    rw [← hs, Ξ.prevCumMult_succ, hc, hc₀]
  have hc₁ : Ξ.cumMult i₁ = m₀ + m₁ := by rw [← Ξ.prevCumMult_add_mult i₁, hpi₁, hm₁]
  have hpi₂ : Ξ.prevCumMult i₂ = m₀ + m₁ := by
    have hs : (⟨1, by omega⟩ : Fin Ξ.numIntervals).succ = i₂ := by ext; rfl
    have hc : (⟨1, by omega⟩ : Fin Ξ.numIntervals).castSucc = i₁ := by ext; rfl
    rw [← hs, Ξ.prevCumMult_succ, hc, hc₁]
  have hc₂ : Ξ.cumMult i₂ = m₀ + m₁ + m₂ := by rw [← Ξ.prevCumMult_add_mult i₂, hpi₂, hm₂]
  have hlast_i : Fin.last Ξ.numIntervals = i₂ := by ext; simp [i₂, hn]
  have htot : Ξ.totalKnots = m₀ + m₁ + m₂ := by rw [← cumMult_last, hlast_i, hc₂]
  split_ifs with h1 h2
  · rw [Ξ.expandedKnot_eq_of_mem_block (i := i₀) (by omega) (by rw [hc₀]; omega), hk]; simp [i₀]
  · rw [Ξ.expandedKnot_eq_of_mem_block (i := i₁) (by rw [hpi₁]; omega) (by rw [hc₁]; omega), hk]
    simp [i₁]
  · by_cases h3 : idx < m₀ + m₁ + m₂
    · rw [Ξ.expandedKnot_eq_of_mem_block (i := i₂) (by rw [hpi₂]; omega) (by rw [hc₂]; omega), hk]
      simp [i₂]
    · rw [Ξ.expandedKnot_eq_last_of_ge (by omega), hlast_i, hk]; simp [i₂]

private lemma hatGrid_counts :
    hatGrid.numBasis = 3 ∧ (productKnotVector hatGrid hatGrid).numBasis = 5 ∧
      c1QuadGrid.numBasis = 4 := by
  have h1 : hatGrid.totalKnots = 5 := by
    rw [KnotVector.totalKnots_def]
    change (∑ i : Fin 3, if i.val = 1 then 1 else 2) = 5
    rw [Fin.sum_univ_three]; norm_num
  have h2 : (productKnotVector hatGrid hatGrid).totalKnots = 8 := by
    have hadm := isOpen_hatGrid.isAdmissible
    rw [KnotVector.totalKnots_def]
    change (∑ i : Fin 3, (productKnotVector hatGrid hatGrid).mult ⟨i.val, i.isLt⟩) = 8
    rw [Fin.sum_univ_three]
    have m0 : (productKnotVector hatGrid hatGrid).mult ⟨(0 : Fin 3).val, (0 : Fin 3).isLt⟩ = 3 := by
      change productKnotMult 1 1 (hatGrid.mult 0) (hatGrid.knotMultAt (hatGrid.knot 0)) = 3
      rw [hatGrid.knotMultAt_knot hadm 0]; decide
    have m1 : (productKnotVector hatGrid hatGrid).mult ⟨(1 : Fin 3).val, (1 : Fin 3).isLt⟩ = 2 := by
      change productKnotMult 1 1 (hatGrid.mult 1) (hatGrid.knotMultAt (hatGrid.knot 1)) = 2
      rw [hatGrid.knotMultAt_knot hadm 1]; decide
    have m2 : (productKnotVector hatGrid hatGrid).mult ⟨(2 : Fin 3).val, (2 : Fin 3).isLt⟩ = 3 := by
      change productKnotMult 1 1 (hatGrid.mult 2) (hatGrid.knotMultAt (hatGrid.knot 2)) = 3
      rw [hatGrid.knotMultAt_knot hadm 2]; decide
    rw [m0, m1, m2]
  have h3 : c1QuadGrid.totalKnots = 7 := by
    rw [KnotVector.totalKnots_def]
    change (∑ i : Fin 3, if i.val = 1 then 1 else 3) = 7
    rw [Fin.sum_univ_three]; norm_num
  refine ⟨by rw [KnotVector.numBasis_def, h1]; rfl, ?_, by rw [KnotVector.numBasis_def, h3]; rfl⟩
  rw [KnotVector.numBasis_def, h2, productKnotVector_degree]; rfl

private lemma hatGrid_expanded (idx : ℕ) :
    hatGrid.expandedKnot idx = if idx < 2 then 0 else if idx < 3 then 1 / 2 else 1 := by
  simpa using expandedKnot_three_half hatGrid rfl (fun _ ↦ rfl) 2 1 2 rfl rfl rfl
    (by decide) (by decide) (by decide) idx

private lemma prodHatGrid_expanded (idx : ℕ) :
    (productKnotVector hatGrid hatGrid).expandedKnot idx =
      if idx < 3 then 0 else if idx < 5 then 1 / 2 else 1 := by
  have hadm := isOpen_hatGrid.isAdmissible
  have hm0 : (productKnotVector hatGrid hatGrid).mult 0 = 3 := by
    change productKnotMult 1 1 (hatGrid.mult 0) (hatGrid.knotMultAt (hatGrid.knot 0)) = 3
    rw [hatGrid.knotMultAt_knot hadm 0]; decide
  have hm1 : (productKnotVector hatGrid hatGrid).mult 1 = 2 := by
    change productKnotMult 1 1 (hatGrid.mult 1) (hatGrid.knotMultAt (hatGrid.knot 1)) = 2
    rw [hatGrid.knotMultAt_knot hadm 1]; decide
  have hm2 : (productKnotVector hatGrid hatGrid).mult 2 = 3 := by
    change productKnotMult 1 1 (hatGrid.mult 2) (hatGrid.knotMultAt (hatGrid.knot 2)) = 3
    rw [hatGrid.knotMultAt_knot hadm 2]; decide
  simpa using expandedKnot_three_half (productKnotVector hatGrid hatGrid) rfl (fun _ ↦ rfl)
    3 2 3 hm0 hm1 hm2 (by decide) (by decide) (by decide) idx

private lemma hatGrid_basis0_left {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) :
    basis hatGrid.expandedKnot 0 0 x = 0 ∧ basis hatGrid.expandedKnot 0 1 x = 1 ∧
      basis hatGrid.expandedKnot 0 2 x = 0 ∧ basis hatGrid.expandedKnot 0 3 x = 0 := by
  have e0 : hatGrid.expandedKnot 0 = 0 := by rw [hatGrid_expanded]; norm_num
  have e1 : hatGrid.expandedKnot 1 = 0 := by rw [hatGrid_expanded]; norm_num
  have e2 : hatGrid.expandedKnot 2 = 1 / 2 := by rw [hatGrid_expanded]; norm_num
  have e3 : hatGrid.expandedKnot 3 = 1 := by rw [hatGrid_expanded]; norm_num
  have e4 : hatGrid.expandedKnot 4 = 1 := by rw [hatGrid_expanded]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [basis_zero_apply, e0, e1]; split_ifs <;> linarith
  · rw [basis_zero_apply, e1, e2]; split_ifs with h <;> [rfl; exact absurd ⟨hx0, hx1⟩ h]
  · rw [basis_zero_apply, e2, e3]; split_ifs <;> linarith
  · rw [basis_zero_apply, e3, e4]; split_ifs <;> linarith

private lemma hatGrid_basis0_right {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x < 1) :
    basis hatGrid.expandedKnot 0 0 x = 0 ∧ basis hatGrid.expandedKnot 0 1 x = 0 ∧
      basis hatGrid.expandedKnot 0 2 x = 1 ∧ basis hatGrid.expandedKnot 0 3 x = 0 := by
  have e0 : hatGrid.expandedKnot 0 = 0 := by rw [hatGrid_expanded]; norm_num
  have e1 : hatGrid.expandedKnot 1 = 0 := by rw [hatGrid_expanded]; norm_num
  have e2 : hatGrid.expandedKnot 2 = 1 / 2 := by rw [hatGrid_expanded]; norm_num
  have e3 : hatGrid.expandedKnot 3 = 1 := by rw [hatGrid_expanded]; norm_num
  have e4 : hatGrid.expandedKnot 4 = 1 := by rw [hatGrid_expanded]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [basis_zero_apply, e0, e1]; split_ifs <;> linarith
  · rw [basis_zero_apply, e1, e2]; split_ifs <;> linarith
  · rw [basis_zero_apply, e2, e3]; split_ifs with h <;> [rfl; exact absurd ⟨hx0, hx1⟩ h]
  · rw [basis_zero_apply, e3, e4]; split_ifs <;> linarith

private lemma hatGrid_basis_eval (x : ℝ) :
    (0 ≤ x → x < 1 / 2 → clampedBasisFun hatGrid 0 x = 1 - 2 * x ∧
      clampedBasisFun hatGrid 1 x = 2 * x ∧ clampedBasisFun hatGrid 2 x = 0) ∧
    (1 / 2 ≤ x → x < 1 → clampedBasisFun hatGrid 0 x = 0 ∧
      clampedBasisFun hatGrid 1 x = 2 - 2 * x ∧ clampedBasisFun hatGrid 2 x = 2 * x - 1) ∧
    (clampedBasisFun hatGrid 0 1 = 0 ∧ clampedBasisFun hatGrid 1 1 = 0 ∧
      clampedBasisFun hatGrid 2 1 = 1) := by
  have hh := isOpen_hatGrid.isClampedGrid
  have hlast : hatGrid.lastKnot = 1 := by simp [lastKnot_def, hatGrid]
  have hdeg : hatGrid.degree = 1 := rfl
  refine ⟨fun hx0 hx1 ↦ ?_, fun hx0 hx1 ↦ ?_, ?_⟩
  · have hlt : x < hatGrid.lastKnot := by rw [hlast]; linarith
    obtain ⟨b0, b1, b2, b3⟩ := hatGrid_basis0_left hx0 hx1
    simp only [clampedBasisFun_eq_basis_of_lt hh _ hlt, hdeg, basis_succ_apply, hatGrid_expanded,
      b0, b1, b2, b3]
    norm_num; exact ⟨by ring, by ring⟩
  · have hlt : x < hatGrid.lastKnot := by rw [hlast]; linarith
    obtain ⟨b0, b1, b2, b3⟩ := hatGrid_basis0_right hx0 hx1
    simp only [clampedBasisFun_eq_basis_of_lt hh _ hlt, hdeg, basis_succ_apply, hatGrid_expanded,
      b0, b1, b2, b3]
    norm_num; exact ⟨by ring, by ring⟩
  · have hl_ev (k : ℕ) : clampedBasisFun hatGrid k 1 = if k = 2 then 1 else 0 := by
      conv_lhs => rw [← hlast]
      rw [clampedBasisFun_lastKnot hh, hatGrid_counts.1]
    rw [hl_ev 0, hl_ev 1, hl_ev 2]; norm_num

private lemma prodHatGrid_basis0_left {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) :
    let Ξ := productKnotVector hatGrid hatGrid
    basis Ξ.expandedKnot 0 1 x = 0 ∧ basis Ξ.expandedKnot 0 2 x = 1 ∧
      basis Ξ.expandedKnot 0 3 x = 0 ∧ basis Ξ.expandedKnot 0 4 x = 0 ∧
      basis Ξ.expandedKnot 0 5 x = 0 := by
  intro Ξ
  have e1 : Ξ.expandedKnot 1 = 0 := by rw [prodHatGrid_expanded]; norm_num
  have e2 : Ξ.expandedKnot 2 = 0 := by rw [prodHatGrid_expanded]; norm_num
  have e3 : Ξ.expandedKnot 3 = 1 / 2 := by rw [prodHatGrid_expanded]; norm_num
  have e4 : Ξ.expandedKnot 4 = 1 / 2 := by rw [prodHatGrid_expanded]; norm_num
  have e5 : Ξ.expandedKnot 5 = 1 := by rw [prodHatGrid_expanded]; norm_num
  have e6 : Ξ.expandedKnot 6 = 1 := by rw [prodHatGrid_expanded]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [basis_zero_apply, e1, e2]; split_ifs <;> linarith
  · rw [basis_zero_apply, e2, e3]; split_ifs with h <;> [rfl; exact absurd ⟨hx0, hx1⟩ h]
  · rw [basis_zero_apply, e3, e4]; split_ifs <;> linarith
  · rw [basis_zero_apply, e4, e5]; split_ifs <;> linarith
  · rw [basis_zero_apply, e5, e6]; split_ifs <;> linarith

private lemma prodHatGrid_basis0_right {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x < 1) :
    let Ξ := productKnotVector hatGrid hatGrid
    basis Ξ.expandedKnot 0 1 x = 0 ∧ basis Ξ.expandedKnot 0 2 x = 0 ∧
      basis Ξ.expandedKnot 0 3 x = 0 ∧ basis Ξ.expandedKnot 0 4 x = 1 ∧
      basis Ξ.expandedKnot 0 5 x = 0 := by
  intro Ξ
  have e1 : Ξ.expandedKnot 1 = 0 := by rw [prodHatGrid_expanded]; norm_num
  have e2 : Ξ.expandedKnot 2 = 0 := by rw [prodHatGrid_expanded]; norm_num
  have e3 : Ξ.expandedKnot 3 = 1 / 2 := by rw [prodHatGrid_expanded]; norm_num
  have e4 : Ξ.expandedKnot 4 = 1 / 2 := by rw [prodHatGrid_expanded]; norm_num
  have e5 : Ξ.expandedKnot 5 = 1 := by rw [prodHatGrid_expanded]; norm_num
  have e6 : Ξ.expandedKnot 6 = 1 := by rw [prodHatGrid_expanded]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [basis_zero_apply, e1, e2]; split_ifs <;> linarith
  · rw [basis_zero_apply, e2, e3]; split_ifs <;> linarith
  · rw [basis_zero_apply, e3, e4]; split_ifs <;> linarith
  · rw [basis_zero_apply, e4, e5]; split_ifs with h <;> [rfl; exact absurd ⟨hx0, hx1⟩ h]
  · rw [basis_zero_apply, e5, e6]; split_ifs <;> linarith

private lemma prodHatGrid_basis_eval (x : ℝ) :
    let Ξ := productKnotVector hatGrid hatGrid
    (0 ≤ x → x < 1 / 2 → clampedBasisFun Ξ 1 x = 4 * x * (1 - 2 * x) ∧
      clampedBasisFun Ξ 2 x = (2 * x) ^ 2 ∧ clampedBasisFun Ξ 3 x = 0) ∧
    (1 / 2 ≤ x → x < 1 → clampedBasisFun Ξ 1 x = 0 ∧
      clampedBasisFun Ξ 2 x = (2 - 2 * x) ^ 2 ∧
      clampedBasisFun Ξ 3 x = 2 * (2 * x - 1) * (2 - 2 * x)) ∧
    (clampedBasisFun Ξ 1 1 = 0 ∧ clampedBasisFun Ξ 2 1 = 0 ∧ clampedBasisFun Ξ 3 1 = 0) := by
  intro Ξ
  have hh := isOpen_hatGrid.isClampedGrid
  have hprod := isClampedGrid_productKnotVector hh hh (RefinesGrid.self hh.isAdmissible)
  have hlast : Ξ.lastKnot = 1 := by simp [Ξ, lastKnot_def, hatGrid]
  have hdeg' : (productKnotVector hatGrid hatGrid).degree = 2 := rfl
  refine ⟨fun hx0 hx1 ↦ ?_, fun hx0 hx1 ↦ ?_, ?_⟩
  · have hlt : x < Ξ.lastKnot := by rw [hlast]; linarith
    obtain ⟨b1, b2, b3, b4, b5⟩ := prodHatGrid_basis0_left hx0 hx1
    have b1' : basis (productKnotVector hatGrid hatGrid).expandedKnot 0 1 x = 0 := b1
    have b2' : basis (productKnotVector hatGrid hatGrid).expandedKnot 0 2 x = 1 := b2
    have b3' : basis (productKnotVector hatGrid hatGrid).expandedKnot 0 3 x = 0 := b3
    have b4' : basis (productKnotVector hatGrid hatGrid).expandedKnot 0 4 x = 0 := b4
    have b5' : basis (productKnotVector hatGrid hatGrid).expandedKnot 0 5 x = 0 := b5
    dsimp only [Ξ]
    rw [clampedBasisFun_eq_basis_of_lt hprod 1 hlt,
      clampedBasisFun_eq_basis_of_lt hprod 2 hlt,
      clampedBasisFun_eq_basis_of_lt hprod 3 hlt, hdeg']
    simp only [basis_succ_apply, prodHatGrid_expanded, b1', b2', b3', b4', b5']
    norm_num; exact ⟨by ring, by ring⟩
  · have hlt : x < Ξ.lastKnot := by rw [hlast]; linarith
    obtain ⟨b1, b2, b3, b4, b5⟩ := prodHatGrid_basis0_right hx0 hx1
    have b1' : basis (productKnotVector hatGrid hatGrid).expandedKnot 0 1 x = 0 := b1
    have b2' : basis (productKnotVector hatGrid hatGrid).expandedKnot 0 2 x = 0 := b2
    have b3' : basis (productKnotVector hatGrid hatGrid).expandedKnot 0 3 x = 0 := b3
    have b4' : basis (productKnotVector hatGrid hatGrid).expandedKnot 0 4 x = 1 := b4
    have b5' : basis (productKnotVector hatGrid hatGrid).expandedKnot 0 5 x = 0 := b5
    dsimp only [Ξ]
    rw [clampedBasisFun_eq_basis_of_lt hprod 1 hlt,
      clampedBasisFun_eq_basis_of_lt hprod 2 hlt,
      clampedBasisFun_eq_basis_of_lt hprod 3 hlt, hdeg']
    simp only [basis_succ_apply, prodHatGrid_expanded, b1', b2', b3', b4', b5']
    norm_num; exact ⟨by ring, by ring⟩
  · dsimp only [Ξ]
    have hl_ev (k : ℕ) : clampedBasisFun (productKnotVector hatGrid hatGrid) k 1 =
        if k = 4 then 1 else 0 := by
      conv_lhs => rw [← show (productKnotVector hatGrid hatGrid).lastKnot = 1 from hlast]
      rw [clampedBasisFun_lastKnot hprod, hatGrid_counts.2.1]
    rw [hl_ev 1, hl_ev 2, hl_ev 3]
    simp

/-- **Positive witness**: degree-`1` hat splines on `{0, 1/2, 1}` multiply into the `C⁰` quadratic
product space (`μ_Π(1/2) = 2`) with explicit `3 × 5` matrix `G` and exact `[0, 1]` integral
`(λ 0) / 12 + (λ 1) / 3 + (λ 2) / 12`. -/
theorem exists_hat_product_quadrature_witness :
    let Ξ₁ := hatGrid; let Ξprod := productKnotVector Ξ₁ Ξ₁
    let g₀ := clampedBasisFun Ξ₁ 1; let G := splineProductMatrix Ξ₁ Ξ₁ g₀
    Ξ₁.IsClampedGrid ∧ Ξprod.IsClampedGrid ∧ Ξprod.mult ⟨1, by decide⟩ = 2 ∧
      (∀ (j : Fin Ξ₁.numBasis) (r : Fin Ξprod.numBasis),
        G j r = if j.val = 0 ∧ r.val = 1 then 1 / 2
          else if j.val = 1 ∧ r.val = 2 then 1
          else if j.val = 2 ∧ r.val = 3 then 1 / 2 else 0) ∧
      (∀ r : Fin Ξprod.numBasis, bsplineIntegralVector Ξprod r.val =
        if r.val = 2 then 1 / 3 else 1 / 6) ∧
      ∀ lam : Fin Ξ₁.numBasis → ℝ,
        (∫ x in (0 : ℝ)..1, (∑ j : Fin Ξ₁.numBasis, lam j * clampedBasisFun Ξ₁ j.val x) * g₀ x) =
          lam ⟨0, by rw [hatGrid_counts.1]; decide⟩ / 12 +
          lam ⟨1, by rw [hatGrid_counts.1]; decide⟩ / 3 +
          lam ⟨2, by rw [hatGrid_counts.1]; decide⟩ / 12 := by
  intro Ξ₁ Ξprod g₀ G
  have hh := isOpen_hatGrid.isClampedGrid
  have hprod := isClampedGrid_productKnotVector hh hh (RefinesGrid.self hh.isAdmissible)
  have hcnt := hatGrid_counts
  let G₀ : Matrix (Fin Ξ₁.numBasis) (Fin Ξprod.numBasis) ℝ := Matrix.of fun j r ↦
    if j.val = 0 ∧ r.val = 1 then 1 / 2
    else if j.val = 1 ∧ r.val = 2 then 1
    else if j.val = 2 ∧ r.val = 3 then 1 / 2 else 0
  have hG₀ : G = G₀ := by
    refine productMatrixOn_eq_of_eq hprod G₀ fun j x ↦ ?_
    have hsum : ∑ r : Fin Ξprod.numBasis, G₀ j r * clampedBasisFun Ξprod r.val x =
        G₀ j ⟨1, by rw [hcnt.2.1]; decide⟩ * clampedBasisFun Ξprod 1 x +
          G₀ j ⟨2, by rw [hcnt.2.1]; decide⟩ * clampedBasisFun Ξprod 2 x +
          G₀ j ⟨3, by rw [hcnt.2.1]; decide⟩ * clampedBasisFun Ξprod 3 x := by
      have h5 : ∑ r : Fin Ξprod.numBasis, G₀ j r * clampedBasisFun Ξprod r.val x =
          ∑ r : Fin 5, G₀ j (r.cast hcnt.2.1.symm) * clampedBasisFun Ξprod r.val x :=
        Fintype.sum_equiv (finCongr hcnt.2.1) _ _ fun _ ↦ rfl
      rw [h5, Fin.sum_univ_five]
      have hz0 : G₀ j ((0 : Fin 5).cast hcnt.2.1.symm) = 0 := by simp [G₀]
      have h1e : G₀ j ((1 : Fin 5).cast hcnt.2.1.symm) = G₀ j ⟨1, by rw [hcnt.2.1]; decide⟩ := rfl
      have h2e : G₀ j ((2 : Fin 5).cast hcnt.2.1.symm) = G₀ j ⟨2, by rw [hcnt.2.1]; decide⟩ := rfl
      have h3e : G₀ j ((3 : Fin 5).cast hcnt.2.1.symm) = G₀ j ⟨3, by rw [hcnt.2.1]; decide⟩ := rfl
      have hz4 : G₀ j ((4 : Fin 5).cast hcnt.2.1.symm) = 0 := by simp [G₀]
      have hv1 : (1 : Fin 5).val = 1 := rfl; have hv2 : (2 : Fin 5).val = 2 := rfl
      have hv3 : (3 : Fin 5).val = 3 := rfl
      rw [hz0, hz4, h1e, h2e, h3e, hv1, hv2, hv3]; ring
    rw [hsum]
    by_cases hx_in : x ∈ Ξ₁.paramInterval
    · have hp1 : Ξ₁.firstKnot = 0 := by simp [Ξ₁, firstKnot_def, hatGrid]
      have hp2 : Ξ₁.lastKnot = 1 := by simp [Ξ₁, lastKnot_def, hatGrid]
      rw [paramInterval_def, hp1, hp2, Set.mem_Icc] at hx_in
      have hj_cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
        have hlt : j.val < 3 := hcnt.1 ▸ j.isLt; omega
      have hb1 := hatGrid_basis_eval x; have hb2 := prodHatGrid_basis_eval x
      change clampedBasisFun hatGrid j.val x * clampedBasisFun hatGrid 1 x =
        G₀ j ⟨1, by rw [hcnt.2.1]; decide⟩ * clampedBasisFun Ξprod 1 x +
          G₀ j ⟨2, by rw [hcnt.2.1]; decide⟩ * clampedBasisFun Ξprod 2 x +
          G₀ j ⟨3, by rw [hcnt.2.1]; decide⟩ * clampedBasisFun Ξprod 3 x
      rcases lt_or_ge x (1 / 2) with hlt | hge
      · obtain ⟨h0, h1, h2⟩ := hb1.1 hx_in.1 hlt; obtain ⟨q1, q2, q3⟩ := hb2.1 hx_in.1 hlt
        rw [h1]
        rcases hj_cases with hj | hj | hj
        · have c1 : G₀ j ⟨1, by rw [hcnt.2.1]; decide⟩ = 1 / 2 := by simp [G₀, hj]
          have c2 : G₀ j ⟨2, by rw [hcnt.2.1]; decide⟩ = 0 := by simp [G₀, hj]
          have c3 : G₀ j ⟨3, by rw [hcnt.2.1]; decide⟩ = 0 := by simp [G₀, hj]
          rw [hj, h0, c1, c2, c3, q1]; ring
        · have c1 : G₀ j ⟨1, by rw [hcnt.2.1]; decide⟩ = 0 := by simp [G₀, hj]
          have c2 : G₀ j ⟨2, by rw [hcnt.2.1]; decide⟩ = 1 := by simp [G₀, hj]
          have c3 : G₀ j ⟨3, by rw [hcnt.2.1]; decide⟩ = 0 := by simp [G₀, hj]
          rw [hj, h1, c1, c2, c3, q2]; ring
        · have c1 : G₀ j ⟨1, by rw [hcnt.2.1]; decide⟩ = 0 := by simp [G₀, hj]
          have c2 : G₀ j ⟨2, by rw [hcnt.2.1]; decide⟩ = 0 := by simp [G₀, hj]
          have c3 : G₀ j ⟨3, by rw [hcnt.2.1]; decide⟩ = 1 / 2 := by simp [G₀, hj]
          rw [hj, h2, c1, c2, c3, q3]; ring
      · rcases eq_or_lt_of_le hx_in.2 with rfl | hlt1
        · obtain ⟨_, h1, _⟩ := hb1.2.2; obtain ⟨q1, q2, q3⟩ := hb2.2.2
          rw [h1, mul_zero, q1, q2, q3]; ring
        · obtain ⟨h0, h1, h2⟩ := hb1.2.1 hge hlt1; obtain ⟨q1, q2, q3⟩ := hb2.2.1 hge hlt1
          rw [h1]
          rcases hj_cases with hj | hj | hj
          · have c1 : G₀ j ⟨1, by rw [hcnt.2.1]; decide⟩ = 1 / 2 := by simp [G₀, hj]
            have c2 : G₀ j ⟨2, by rw [hcnt.2.1]; decide⟩ = 0 := by simp [G₀, hj]
            have c3 : G₀ j ⟨3, by rw [hcnt.2.1]; decide⟩ = 0 := by simp [G₀, hj]
            rw [hj, h0, c1, c2, c3, q1]; ring
          · have c1 : G₀ j ⟨1, by rw [hcnt.2.1]; decide⟩ = 0 := by simp [G₀, hj]
            have c2 : G₀ j ⟨2, by rw [hcnt.2.1]; decide⟩ = 1 := by simp [G₀, hj]
            have c3 : G₀ j ⟨3, by rw [hcnt.2.1]; decide⟩ = 0 := by simp [G₀, hj]
            rw [hj, h1, c1, c2, c3, q2]; ring
          · have c1 : G₀ j ⟨1, by rw [hcnt.2.1]; decide⟩ = 0 := by simp [G₀, hj]
            have c2 : G₀ j ⟨2, by rw [hcnt.2.1]; decide⟩ = 0 := by simp [G₀, hj]
            have c3 : G₀ j ⟨3, by rw [hcnt.2.1]; decide⟩ = 1 / 2 := by simp [G₀, hj]
            rw [hj, h2, c1, c2, c3, q3]; ring
    · have hx_out : x ∉ Ξprod.paramInterval := show x ∉ Ξ₁.paramInterval from hx_in
      change clampedBasisFun Ξ₁ j.val x * clampedBasisFun Ξ₁ 1 x =
        G₀ j ⟨1, by rw [hcnt.2.1]; decide⟩ * clampedBasisFun Ξprod 1 x +
          G₀ j ⟨2, by rw [hcnt.2.1]; decide⟩ * clampedBasisFun Ξprod 2 x +
          G₀ j ⟨3, by rw [hcnt.2.1]; decide⟩ * clampedBasisFun Ξprod 3 x
      rw [clampedBasisFun_eq_zero_of_notMem hh _ hx_in, zero_mul,
        clampedBasisFun_eq_zero_of_notMem hprod _ hx_out,
        clampedBasisFun_eq_zero_of_notMem hprod _ hx_out,
        clampedBasisFun_eq_zero_of_notMem hprod _ hx_out]; ring
  have hK : ∀ r : Fin Ξprod.numBasis, bsplineIntegralVector Ξprod r.val =
      if r.val = 2 then 1 / 3 else 1 / 6 := fun r ↦ by
    have hlt : r.val < 5 := by rw [← hcnt.2.1]; exact r.isLt
    have hdegp : Ξprod.degree = 2 := rfl
    rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3 ∨ r.val = 4 by omega) with
      h | h | h | h | h
    · rw [bsplineIntegralVector_apply, h, hdegp, prodHatGrid_expanded, prodHatGrid_expanded]
      norm_num
    · rw [bsplineIntegralVector_apply, h, hdegp, prodHatGrid_expanded, prodHatGrid_expanded]
      norm_num
    · rw [bsplineIntegralVector_apply, h, hdegp, prodHatGrid_expanded, prodHatGrid_expanded]
      norm_num
    · rw [bsplineIntegralVector_apply, h, hdegp, prodHatGrid_expanded, prodHatGrid_expanded]
      norm_num
    · rw [bsplineIntegralVector_apply, h, hdegp, prodHatGrid_expanded, prodHatGrid_expanded]
      norm_num
  have hmult1 : Ξprod.mult ⟨1, by decide⟩ = 2 := by
    change productKnotMult 1 1 (hatGrid.mult 1) (hatGrid.knotMultAt (hatGrid.knot 1)) = 2
    rw [hatGrid.knotMultAt_knot hh.isAdmissible 1]; decide
  refine ⟨hh, hprod, hmult1, fun j r ↦ by rw [hG₀]; simp [G₀], hK, fun lam ↦ ?_⟩
  have hq := integral_sum_mul_splineProductMatrix_eq_dotProduct hh hh
    (RefinesGrid.self hh.isAdmissible)
    (clampedBasisFun_mem_splineSpace Ξ₁ ⟨1, by rw [hcnt.1]; decide⟩) lam
  have hf : Ξ₁.firstKnot = 0 := by simp [Ξ₁, firstKnot_def, hatGrid]
  have hl : Ξ₁.lastKnot = 1 := by simp [Ξ₁, lastKnot_def, hatGrid]
  rw [hf, hl] at hq
  rw [hq]
  change (lam ᵥ* G) ⬝ᵥ (fun r ↦ bsplineIntegralVector Ξprod r.val) = _
  rw [hG₀]
  simp only [dotProduct, Matrix.vecMul]
  have hfin_prod : ∀ f : Fin Ξprod.numBasis → ℝ, ∑ r : Fin Ξprod.numBasis, f r =
      ∑ r : Fin 5, f (r.cast hcnt.2.1.symm) := fun f ↦
    Fintype.sum_equiv (finCongr hcnt.2.1) _ _ fun _ ↦ by simp
  have hfin_1 : ∀ f : Fin Ξ₁.numBasis → ℝ, ∑ j : Fin Ξ₁.numBasis, f j =
      ∑ j : Fin 3, f (j.cast hcnt.1.symm) := fun f ↦
    Fintype.sum_equiv (finCongr hcnt.1) _ _ fun _ ↦ by simp
  rw [hfin_prod]; simp_rw [hK, hfin_1]
  rw [Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, G₀, Matrix.of_apply,
    Fin.sum_univ_three, Fin.val_cast]
  norm_num
  have hl0 : lam (Fin.cast hcnt.1.symm 0) = lam ⟨0, by rw [hatGrid_counts.1]; decide⟩ :=
    congrArg lam (Fin.ext rfl)
  have hl1 : lam (Fin.cast hcnt.1.symm 1) = lam ⟨1, by rw [hatGrid_counts.1]; decide⟩ :=
    congrArg lam (Fin.ext rfl)
  have hl2 : lam (Fin.cast hcnt.1.symm 2) = lam ⟨2, by rw [hatGrid_counts.1]; decide⟩ :=
    congrArg lam (Fin.ext rfl)
  rw [hl0, hl1, hl2]; ring

/-- **Negative sharpness witness**: `(clampedBasisFun hatGrid 1)^2` has left derivative `4` and
right derivative `-4` at `1 / 2`, so it is not in `splineSpace c1QuadGrid` (`μ(1/2) = 1`). -/
theorem exists_hat_product_not_mem_c1QuadGrid :
    (fun x ↦ clampedBasisFun hatGrid 1 x * clampedBasisFun hatGrid 1 x) ∉
      splineSpace c1QuadGrid := by
  intro hmem
  have hc1 := isOpen_c1QuadGrid.isClampedGrid
  rw [mem_splineSpace_iff_isPiecewisePolySpline hc1] at hmem
  obtain ⟨_, P, _, hIco, _, hderiv⟩ := hmem
  have hk0 : c1QuadGrid.knot 0 = 0 := by dsimp [c1QuadGrid]; norm_num
  have hk1 : c1QuadGrid.knot 1 = 1 / 2 := by dsimp [c1QuadGrid]; norm_num
  have hk2 : c1QuadGrid.knot 2 = 1 := by dsimp [c1QuadGrid]; norm_num
  have h12_L : P ⟨0, by decide⟩ = (2 * Polynomial.X) ^ 2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1 / 2)).mono fun x hx ↦ ?_)
    have hx_in : x ∈ Set.Ico (c1QuadGrid.knot 0) (c1QuadGrid.knot 1) := by
      rw [hk0, hk1, Set.mem_Ico]; exact ⟨hx.1.le, hx.2⟩
    have hb := (hatGrid_basis_eval x).1 hx.1.le hx.2
    simp only [Set.mem_ofPred_eq]
    have hfx := hIco ⟨0, by decide⟩ x hx_in
    dsimp only at hfx; rw [← hfx, hb.2.1]; simp; ring
  have h12_R : P ⟨1, by decide⟩ = (Polynomial.C 2 - 2 * Polynomial.X) ^ 2 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.Ioo_infinite (by norm_num : (1 / 2 : ℝ) < 1)).mono fun x hx ↦ ?_)
    have hx_in : x ∈ Set.Ico (c1QuadGrid.knot 1) (c1QuadGrid.knot 2) := by
      rw [hk1, hk2, Set.mem_Ico]; exact ⟨hx.1.le, hx.2⟩
    have hb := (hatGrid_basis_eval x).2.1 hx.1.le hx.2
    simp only [Set.mem_ofPred_eq]
    have hfx := hIco ⟨1, by decide⟩ x hx_in
    dsimp only at hfx; rw [← hfx, hb.2.1]; simp; ring
  have hd := hderiv 1 (by decide) (by decide) 1 (by simp [c1QuadGrid])
  change iteratedDeriv 1 (fun x ↦ (P ⟨0, by decide⟩).eval x) (c1QuadGrid.knot 1) =
    iteratedDeriv 1 (fun x ↦ (P ⟨1, by decide⟩).eval x) (c1QuadGrid.knot 1) at hd
  rw [h12_L, h12_R, hk1] at hd
  simp only [iteratedDeriv_one] at hd
  have hdl : deriv (fun x : ℝ ↦ ((2 * Polynomial.X) ^ 2).eval x) (1 / 2) = 4 := by
    have hfn : (fun x : ℝ ↦ ((2 * Polynomial.X) ^ 2).eval x) = fun x ↦ 4 * x ^ 2 := by
      ext x; simp; ring
    rw [hfn]
    have hd1 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2) (4 * (2 * (1 / 2))) (1 / 2) := by
      simpa using (hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul 4
    rw [hd1.deriv]; norm_num
  have hdr : deriv (fun x : ℝ ↦ ((Polynomial.C (2 : ℝ) - 2 * Polynomial.X) ^ 2).eval x)
      (1 / 2) = -4 := by
    have hfn : (fun x : ℝ ↦ ((Polynomial.C (2 : ℝ) - 2 * Polynomial.X) ^ 2).eval x) =
        fun x ↦ (2 - 2 * x) ^ 2 := by
      ext x; simp
    rw [hfn]
    have hd1 : HasDerivAt (fun x : ℝ ↦ (2 - 2 * x) ^ 2)
        (2 * (2 - 2 * (1 / 2)) ^ 1 * (-2)) (1 / 2) := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 - 2 * x) (-2) (1 / 2) := by
        convert (hasDerivAt_const (1 / 2 : ℝ) 2).sub ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2)
          using 1
        · funext _; rfl
        · norm_num
      exact hlin.pow 2
    rw [hd1.deriv]; norm_num
  rw [hdl, hdr] at hd; norm_num at hd

end BSpline
