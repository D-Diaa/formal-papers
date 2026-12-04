/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Positive-Split Second-Order Hyperbolic Systems and Exponential Trichotomy

Spectral decomposition, scalar Green representation, exponential decay, and asymptotic
zero/slow/fast trichotomy for `2 × 2` superlinearly perturbed second-order hyperbolic systems
`z'' = A z + G(z)` on half-lines `[y₀, ∞)`.

## Main declarations

* **Positive-split `2 × 2` matrices**: `ODE.IsPosSplitFinTwo`, `ODE.isPosSplitFinTwo_def`,
  `ODE.isPosSplitFinTwo_iff`, `ODE.IsPosSplitFinTwo.eq_smul_add_smul`,
  `ODE.IsPosSplitFinTwo.mulVec_eq`, `ODE.IsPosSplitFinTwo.exists_norm_equiv`,
  `ODE.exists_isPosSplitFinTwo_of_trace_det_disc`.
* **Scalar hyperbolic ODEs & Landau–Kolmogorov**: `ODE.norm_deriv_le_of_second_deriv_bound`,
  `ODE.tendsto_deriv_zero_of_tendsto_zero_of_bounded_second_deriv`,
  `ODE.abs_le_exp_of_second_order_scalar_perturbation`,
  `ODE.second_order_scalar_green_representation`,
  `ODE.tendsto_exp_mul_of_second_order_scalar_perturbation`,
  `ODE.second_order_scalar_zero_limit_representation`.
* **Perturbed `2 × 2` hyperbolic systems**: `ODE.tendsto_deriv_zero_of_second_order_perturbed`,
  `ODE.exists_exp_decay_of_isPosSplitFinTwo_perturbed`,
  `ODE.second_order_isPosSplitFinTwo_trichotomy`.
* **Concrete `[Nontrivial]` witnesses**: `ODE.isPosSplitFinTwo_diag_one_four`,
  `ODE.not_isPosSplitFinTwo_one`, `ODE.exists_isPosSplitFinTwo_and_not`,
  `ODE.exists_second_order_trichotomy_witnesses`.
-/

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Positive-Split `2 × 2` Real Matrices -/

section PosSplitFinTwo

/-- A `2 × 2` real matrix `A` is **positive-split** with eigenvalues `0 < lam₁ < lam₂`, right
eigenvectors `ξ₁, ξ₂`, and biorthogonal left eigenvectors `η₁, η₂`. -/
def IsPosSplitFinTwo (A : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : ℝ)
    (ξ₁ ξ₂ η₁ η₂ : Fin 2 → ℝ) : Prop :=
  0 < lam₁ ∧ lam₁ < lam₂ ∧
    A.mulVec ξ₁ = lam₁ • ξ₁ ∧ A.mulVec ξ₂ = lam₂ • ξ₂ ∧
    Aᵀ.mulVec η₁ = lam₁ • η₁ ∧ Aᵀ.mulVec η₂ = lam₂ • η₂ ∧
    dotProduct η₁ ξ₁ = 1 ∧ dotProduct η₁ ξ₂ = 0 ∧
    dotProduct η₂ ξ₁ = 0 ∧ dotProduct η₂ ξ₂ = 1

/-- Explicit defining equation for `ODE.IsPosSplitFinTwo`. -/
theorem isPosSplitFinTwo_def (A : Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ : ℝ)
    (ξ₁ ξ₂ η₁ η₂ : Fin 2 → ℝ) :
    IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂ =
      (0 < lam₁ ∧ lam₁ < lam₂ ∧
        A.mulVec ξ₁ = lam₁ • ξ₁ ∧ A.mulVec ξ₂ = lam₂ • ξ₂ ∧
        Aᵀ.mulVec η₁ = lam₁ • η₁ ∧ Aᵀ.mulVec η₂ = lam₂ • η₂ ∧
        dotProduct η₁ ξ₁ = 1 ∧ dotProduct η₁ ξ₂ = 0 ∧
        dotProduct η₂ ξ₁ = 0 ∧ dotProduct η₂ ξ₂ = 1) := rfl

/-- Equational characterization of `ODE.IsPosSplitFinTwo`. -/
@[simp, grind =]
theorem isPosSplitFinTwo_iff {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ}
    {ξ₁ ξ₂ η₁ η₂ : Fin 2 → ℝ} :
    IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂ ↔
      0 < lam₁ ∧ lam₁ < lam₂ ∧
        A.mulVec ξ₁ = lam₁ • ξ₁ ∧ A.mulVec ξ₂ = lam₂ • ξ₂ ∧
        Aᵀ.mulVec η₁ = lam₁ • η₁ ∧ Aᵀ.mulVec η₂ = lam₂ • η₂ ∧
        dotProduct η₁ ξ₁ = 1 ∧ dotProduct η₁ ξ₂ = 0 ∧
        dotProduct η₂ ξ₁ = 0 ∧ dotProduct η₂ ξ₂ = 1 := Iff.rfl

section PosSplitProps

variable {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ} {ξ₁ ξ₂ η₁ η₂ : Fin 2 → ℝ}

/-- The smaller eigenvalue of a positive-split `2 × 2` matrix is strictly positive. -/
theorem IsPosSplitFinTwo.lam₁_pos (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) : 0 < lam₁ := hA.1

/-- The smaller eigenvalue is strictly less than the larger eigenvalue. -/
theorem IsPosSplitFinTwo.lam₁_lt_lam₂ (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) :
    lam₁ < lam₂ := hA.2.1

/-- The larger eigenvalue of a positive-split `2 × 2` matrix is strictly positive. -/
theorem IsPosSplitFinTwo.lam₂_pos (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) : 0 < lam₂ :=
  hA.1.trans hA.2.1

/-- The slow right eigenvector is nonzero. -/
theorem IsPosSplitFinTwo.ξ₁_ne_zero (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) : ξ₁ ≠ 0 :=
  fun h ↦ by have h1 := hA.2.2.2.2.2.2.1; rw [h, dotProduct_zero] at h1; norm_num at h1

/-- The fast right eigenvector is nonzero. -/
theorem IsPosSplitFinTwo.ξ₂_ne_zero (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) : ξ₂ ≠ 0 :=
  fun h ↦ by have h1 := hA.2.2.2.2.2.2.2.2.2; rw [h, dotProduct_zero] at h1; norm_num at h1

/-- The slow left eigenvector is nonzero. -/
theorem IsPosSplitFinTwo.η₁_ne_zero (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) : η₁ ≠ 0 :=
  fun h ↦ by have h1 := hA.2.2.2.2.2.2.1; rw [h, zero_dotProduct] at h1; norm_num at h1

/-- The fast left eigenvector is nonzero. -/
theorem IsPosSplitFinTwo.η₂_ne_zero (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) : η₂ ≠ 0 :=
  fun h ↦ by have h1 := hA.2.2.2.2.2.2.2.2.2; rw [h, zero_dotProduct] at h1; norm_num at h1

/-- Left modal projection intertwines `A.mulVec` with multiplication by `lam₁`. -/
theorem IsPosSplitFinTwo.dotProduct_mulVec_left₁
    (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) (v : Fin 2 → ℝ) :
    dotProduct η₁ (A.mulVec v) = lam₁ * dotProduct η₁ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.2.2.2.2.1, smul_dotProduct, smul_eq_mul]

/-- Left modal projection intertwines `A.mulVec` with multiplication by `lam₂`. -/
theorem IsPosSplitFinTwo.dotProduct_mulVec_left₂
    (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) (v : Fin 2 → ℝ) :
    dotProduct η₂ (A.mulVec v) = lam₂ * dotProduct η₂ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hA.2.2.2.2.2.1, smul_dotProduct, smul_eq_mul]

private lemma eq_smul_add_smul_of_biorth {ξ₁ ξ₂ η₁ η₂ : Fin 2 → ℝ}
    (h11 : dotProduct η₁ ξ₁ = 1) (h12 : dotProduct η₁ ξ₂ = 0)
    (h21 : dotProduct η₂ ξ₁ = 0) (h22 : dotProduct η₂ ξ₂ = 1) (v : Fin 2 → ℝ) :
    v = (dotProduct η₁ v) • ξ₁ + (dotProduct η₂ v) • ξ₂ := by
  simp only [dotProduct, Fin.sum_univ_two] at h11 h12 h21 h22
  set D := η₁ 0 * η₂ 1 - η₁ 1 * η₂ 0
  have hD : D ≠ 0 := fun h ↦ by
    have hprod : D * (ξ₁ 0 * ξ₂ 1 - ξ₁ 1 * ξ₂ 0) = 1 := by
      calc D * (ξ₁ 0 * ξ₂ 1 - ξ₁ 1 * ξ₂ 0)
          = (η₁ 0 * ξ₁ 0 + η₁ 1 * ξ₁ 1) * (η₂ 0 * ξ₂ 0 + η₂ 1 * ξ₂ 1) -
            (η₁ 0 * ξ₂ 0 + η₁ 1 * ξ₂ 1) * (η₂ 0 * ξ₁ 0 + η₂ 1 * ξ₁ 1) := by dsimp [D]; ring
        _ = 1 := by rw [h11, h12, h21, h22]; norm_num
    rw [h, zero_mul] at hprod; norm_num at hprod
  ext i; refine mul_left_cancel₀ hD ?_
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      dotProduct, Fin.sum_univ_two, D]
  · linear_combination -((η₁ 0 * v 0 + η₁ 1 * v 1) * (η₂ 1 * h11 - η₁ 1 * h21) +
      (η₂ 0 * v 0 + η₂ 1 * v 1) * (η₂ 1 * h12 - η₁ 1 * h22))
  · linear_combination -((η₁ 0 * v 0 + η₁ 1 * v 1) * (η₁ 0 * h21 - η₂ 0 * h11) +
      (η₂ 0 * v 0 + η₂ 1 * v 1) * (η₁ 0 * h22 - η₂ 0 * h12))

/-- Biorthogonal basis expansion of any vector `v : Fin 2 → ℝ` in terms of `ξ₁, ξ₂` and
`η₁, η₂`. -/
theorem IsPosSplitFinTwo.eq_smul_add_smul
    (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) (v : Fin 2 → ℝ) :
    v = (dotProduct η₁ v) • ξ₁ + (dotProduct η₂ v) • ξ₂ :=
  eq_smul_add_smul_of_biorth hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.1
    hA.2.2.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2.2.2 v

/-- Spectral decomposition of `A.mulVec v` in the biorthogonal eigenbasis. -/
theorem IsPosSplitFinTwo.mulVec_eq
    (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) (v : Fin 2 → ℝ) :
    A.mulVec v = (lam₁ * dotProduct η₁ v) • ξ₁ + (lam₂ * dotProduct η₂ v) • ξ₂ := by
  conv_lhs => rw [hA.eq_smul_add_smul v]
  rw [mulVec_add, mulVec_smul, mulVec_smul, hA.2.2.1, hA.2.2.2.1, smul_smul, smul_smul,
    mul_comm _ lam₁, mul_comm _ lam₂]

private lemma abs_dotProduct_le (η v : Fin 2 → ℝ) :
    |dotProduct η v| ≤ (|η 0| + |η 1|) * ‖v‖ := by
  rw [dotProduct, Fin.sum_univ_two]
  have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
  have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
  calc |η 0 * v 0 + η 1 * v 1| ≤ |η 0| * |v 0| + |η 1| * |v 1| := by
        simpa [abs_mul] using abs_add_le (η 0 * v 0) (η 1 * v 1)
    _ ≤ (|η 0| + |η 1|) * ‖v‖ := by nlinarith [abs_nonneg (η 0), abs_nonneg (η 1)]

/-- Equivalence between the sup norm `‖v‖` on `Fin 2 → ℝ` and the `ℓ¹` modal norm
`|η₁ ⬝ᵥ v| + |η₂ ⬝ᵥ v|`. -/
theorem IsPosSplitFinTwo.exists_norm_equiv
    (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ v : Fin 2 → ℝ,
      c₁ * (|dotProduct η₁ v| + |dotProduct η₂ v|) ≤ ‖v‖ ∧
        ‖v‖ ≤ c₂ * (|dotProduct η₁ v| + |dotProduct η₂ v|) := by
  let M : ℝ := |η₁ 0| + |η₁ 1| + |η₂ 0| + |η₂ 1|
  have hM_pos : 0 < M := by
    by_contra hM; push Not at hM
    exact hA.η₁_ne_zero (funext fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;>
        exact abs_nonpos_iff.mp (by
          linarith [abs_nonneg (η₁ 0), abs_nonneg (η₁ 1), abs_nonneg (η₂ 0), abs_nonneg (η₂ 1)]))
  refine ⟨M⁻¹, inv_pos.mpr hM_pos, max ‖ξ₁‖ ‖ξ₂‖,
    lt_max_of_lt_left (norm_pos_iff.mpr hA.ξ₁_ne_zero), fun v ↦ ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ hM_pos]; linarith [abs_dotProduct_le η₁ v, abs_dotProduct_le η₂ v]
  · conv_lhs => rw [hA.eq_smul_add_smul v]
    have h1 := norm_add_le ((dotProduct η₁ v) • ξ₁) ((dotProduct η₂ v) • ξ₂)
    simp only [norm_smul, Real.norm_eq_abs] at h1
    nlinarith [le_max_left ‖ξ₁‖ ‖ξ₂‖, le_max_right ‖ξ₁‖ ‖ξ₂‖, abs_nonneg (dotProduct η₁ v),
      abs_nonneg (dotProduct η₂ v)]

end PosSplitProps

private lemma isPosSplitFinTwo_of_right_biorth {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ}
    {ξ₁ ξ₂ η₁ η₂ : Fin 2 → ℝ} (h1 : 0 < lam₁) (h2 : lam₁ < lam₂)
    (hξ₁ : A.mulVec ξ₁ = lam₁ • ξ₁) (hξ₂ : A.mulVec ξ₂ = lam₂ • ξ₂)
    (h11 : dotProduct η₁ ξ₁ = 1) (h12 : dotProduct η₁ ξ₂ = 0)
    (h21 : dotProduct η₂ ξ₁ = 0) (h22 : dotProduct η₂ ξ₂ = 1) :
    IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂ := by
  have hleft : ∀ (η : Fin 2 → ℝ) (lam : ℝ), dotProduct η ξ₁ * lam₁ = lam * dotProduct η ξ₁ →
      dotProduct η ξ₂ * lam₂ = lam * dotProduct η ξ₂ → Aᵀ.mulVec η = lam • η := fun η lam hm₁ hm₂ ↦
    funext fun j ↦ by
      have hv := eq_smul_add_smul_of_biorth h11 h12 h21 h22 (Pi.single j (1 : ℝ))
      have hdot : dotProduct (Aᵀ.mulVec η) (Pi.single j (1 : ℝ)) =
          dotProduct (lam • η) (Pi.single j (1 : ℝ)) := by
        rw [mulVec_transpose, ← dotProduct_mulVec]; conv_lhs => rw [hv]
        conv_rhs => rw [hv]
        simp only [mulVec_add, mulVec_smul, hξ₁, hξ₂, dotProduct_add, dotProduct_smul,
          smul_dotProduct, smul_eq_mul]
        linear_combination (dotProduct η₁ (Pi.single j (1 : ℝ))) * hm₁ +
          (dotProduct η₂ (Pi.single j (1 : ℝ))) * hm₂
      simpa [dotProduct_single] using hdot
  exact ⟨h1, h2, hξ₁, hξ₂, hleft η₁ lam₁ (by rw [h11]; ring) (by rw [h12]; ring),
    hleft η₂ lam₂ (by rw [h21]; ring) (by rw [h22]; ring), h11, h12, h21, h22⟩

/-- Any `2 × 2` real matrix with positive trace, positive determinant, and strictly positive
discriminant `tr(A)² - 4 det(A) > 0` is positive-split with explicit eigenvalues
`(tr(A) ± √(tr(A)² - 4 det(A))) / 2`. -/
theorem exists_isPosSplitFinTwo_of_trace_det_disc (A : Matrix (Fin 2) (Fin 2) ℝ)
    (htr : 0 < A.trace) (hdet : 0 < A.det) (hdisc : 0 < A.trace ^ 2 - 4 * A.det) :
    ∃ ξ₁ ξ₂ η₁ η₂ : Fin 2 → ℝ,
      IsPosSplitFinTwo A ((A.trace - Real.sqrt (A.trace ^ 2 - 4 * A.det)) / 2)
        ((A.trace + Real.sqrt (A.trace ^ 2 - 4 * A.det)) / 2) ξ₁ ξ₂ η₁ η₂ := by
  set tr := A.trace; set det := A.det; set s := Real.sqrt (tr ^ 2 - 4 * det)
  set lam₁ := (tr - s) / 2; set lam₂ := (tr + s) / 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = tr ^ 2 - 4 * det := Real.sq_sqrt hdisc.le
  have hlam₁_lt : lam₁ < lam₂ := by dsimp [lam₁, lam₂]; linarith
  have hlam₁_pos : 0 < lam₁ := by dsimp [lam₁]; nlinarith [hs_pos, htr, hs_sq]
  have htr_eq : tr = A 0 0 + A 1 1 := Matrix.trace_fin_two A
  have hdet_eq : det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hchar₁ : lam₁ ^ 2 - tr * lam₁ + det = 0 := by dsimp [lam₁]; nlinarith [hs_sq]
  have hchar₂ : lam₂ ^ 2 - tr * lam₂ + det = 0 := by dsimp [lam₂]; nlinarith [hs_sq]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  by_cases h01 : A 0 1 ≠ 0
  · have hdiff : lam₂ - lam₁ ≠ 0 := sub_ne_zero.mpr hlam₁_lt.ne'
    let ξ₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then A 0 1 else lam₁ - A 0 0
    let ξ₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then A 0 1 else lam₂ - A 0 0
    let η₁ : Fin 2 → ℝ := fun i ↦
      if i = 0 then (lam₂ - A 0 0) / (A 0 1 * (lam₂ - lam₁)) else -(lam₂ - lam₁)⁻¹
    let η₂ : Fin 2 → ℝ := fun i ↦
      if i = 0 then -(lam₁ - A 0 0) / (A 0 1 * (lam₂ - lam₁)) else (lam₂ - lam₁)⁻¹
    refine ⟨ξ₁, ξ₂, η₁, η₂, isPosSplitFinTwo_of_right_biorth hlam₁_pos hlam₁_lt ?_ ?_ ?_ ?_ ?_ ?_⟩
    · ext i; fin_cases i <;> simp [ξ₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · nlinarith [htr_eq, hdet_eq, hchar₁]
    · ext i; fin_cases i <;> simp [ξ₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · nlinarith [htr_eq, hdet_eq, hchar₂]
    all_goals simp only [η₁, η₂, ξ₁, ξ₂, dotProduct, Fin.sum_univ_two, ↓reduceIte, h10]
    all_goals field_simp [h01, hdiff]; ring
  · push Not at h01
    have hs_eq : s = |A 0 0 - A 1 1| := by
      have : tr ^ 2 - 4 * det = (A 0 0 - A 1 1) ^ 2 := by rw [htr_eq, hdet_eq, h01]; ring
      rw [show s = Real.sqrt (tr ^ 2 - 4 * det) from rfl, this, Real.sqrt_sq_eq_abs]
    have hne : A 0 0 - A 1 1 ≠ 0 := fun h ↦ by rw [h, abs_zero] at hs_eq; linarith
    let vA : Fin 2 → ℝ := fun i ↦ if i = 0 then A 0 0 - A 1 1 else A 1 0
    let e₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let uA : Fin 2 → ℝ := fun i ↦ if i = 0 then (A 0 0 - A 1 1)⁻¹ else 0
    let f₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then -A 1 0 * (A 0 0 - A 1 1)⁻¹ else 1
    have hvA : A.mulVec vA = A 0 0 • vA := by
      ext i; fin_cases i <;> simp [vA, h01, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have he₂ : A.mulVec e₂ = A 1 1 • e₂ := by
      ext i; fin_cases i <;> simp [e₂, h01, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h11 : dotProduct uA vA = 1 := by
      simp [uA, vA, dotProduct, Fin.sum_univ_two, inv_mul_cancel₀ hne]
    have h12 : dotProduct uA e₂ = 0 := by simp [uA, e₂, dotProduct, Fin.sum_univ_two]
    have h21 : dotProduct f₂ vA = 0 := by
      simp only [f₂, vA, dotProduct, Fin.sum_univ_two, ↓reduceIte, h10]; field_simp [hne]; ring
    have h22 : dotProduct f₂ e₂ = 1 := by simp [f₂, e₂, dotProduct, Fin.sum_univ_two]
    rcases lt_or_gt_of_ne (sub_ne_zero.mp hne) with hlt | hgt
    · have habs : s = A 1 1 - A 0 0 := by rw [hs_eq, abs_of_neg (sub_neg.mpr hlt)]; ring
      exact ⟨vA, e₂, uA, f₂, isPosSplitFinTwo_of_right_biorth hlam₁_pos hlam₁_lt
        ((by dsimp [lam₁]; linarith : lam₁ = A 0 0) ▸ hvA)
        ((by dsimp [lam₂]; linarith : lam₂ = A 1 1) ▸ he₂) h11 h12 h21 h22⟩
    · have habs : s = A 0 0 - A 1 1 := by rw [hs_eq, abs_of_pos (sub_pos.mpr hgt)]
      exact ⟨e₂, vA, f₂, uA, isPosSplitFinTwo_of_right_biorth hlam₁_pos hlam₁_lt
        ((by dsimp [lam₁]; linarith : lam₁ = A 1 1) ▸ he₂)
        ((by dsimp [lam₂]; linarith : lam₂ = A 0 0) ▸ hvA) h22 h21 h12 h11⟩

end PosSplitFinTwo

/-! ### 2. Derivative Decay and Scalar Perturbed Second-Order Hyperbolic ODEs -/

section ScalarHyperbolic

private lemma exp_mul_exp_neg_mul (a x : ℝ) : Real.exp (a * x) * Real.exp (-a * x) = 1 := by
  rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

/-- **Landau–Kolmogorov derivative interpolation**: on `[x, x + h]` with `h > 0`, a twice
differentiable curve in any real normed space with `‖f''‖ ≤ M` satisfies
`‖f' x‖ ≤ h⁻¹ * ‖f (x + h) - f x‖ + M * h`. -/
theorem norm_deriv_le_of_second_deriv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' : ℝ → E} {x h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (hf : ∀ t ∈ Icc x (x + h), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc x (x + h), HasDerivAt f' (f'' t) t)
    (hbound : ∀ t ∈ Icc x (x + h), ‖f'' t‖ ≤ M) :
    ‖f' x‖ ≤ h⁻¹ * ‖f (x + h) - f x‖ + M * h := by
  have hf'_diff : ∀ t ∈ Icc x (x + h), ‖f' t - f' x‖ ≤ M * h := fun t ht ↦
    (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f') (f' := f'') (C := M)
      (fun s hs ↦ (hf' s hs).hasDerivWithinAt) hbound (convex_Icc x (x + h))
      ⟨le_rfl, by linarith⟩ ht).trans (mul_le_mul_of_nonneg_left
        (by rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]) hM)
  let φ : ℝ → E := fun t ↦ f t - (t - x) • f' x
  have hrem := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
    (f' := fun t ↦ f' t - f' x) (C := M * h)
    (fun t ht ↦ ((hf t ht).sub
      (by simpa using ((hasDerivAt_id t).sub_const x).smul_const (f' x))).hasDerivWithinAt)
    hf'_diff (convex_Icc x (x + h)) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hrem' : ‖f (x + h) - f x - h • f' x‖ ≤ M * h * h := by
    have h1 : φ (x + h) - φ x = f (x + h) - f x - h • f' x := by
      simp only [φ, add_sub_cancel_left, sub_self, zero_smul, sub_zero]; abel
    rwa [h1, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hh] at hrem
  have htri : h * ‖f' x‖ ≤ ‖f (x + h) - f x‖ + M * h * h := by
    have h4 : ‖h • f' x‖ ≤ ‖f (x + h) - f x‖ + ‖f (x + h) - f x - h • f' x‖ := by
      conv_lhs => rw [show h • f' x = (f (x + h) - f x) - (f (x + h) - f x - h • f' x) by abel]
      exact norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at h4; linarith
  have hdiv := mul_le_mul_of_nonneg_left htri (inv_pos.mpr hh).le
  rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul, mul_add, ← mul_assoc, ← mul_assoc,
    mul_comm h⁻¹ M, mul_assoc M h⁻¹ h, inv_mul_cancel₀ hh.ne', mul_one] at hdiv
  exact hdiv

/-- If a `C²` curve `f : ℝ → E` decays to `0` at `+∞` and has uniformly bounded second derivative
on `[y₀, ∞)`, then its first derivative also decays to `0` at `+∞`. -/
theorem tendsto_deriv_zero_of_tendsto_zero_of_bounded_second_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' : ℝ → E} {y₀ M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x ≥ y₀, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ y₀, HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ≥ y₀, ‖f'' x‖ ≤ M) (hlim : Tendsto f atTop (𝓝 0)) :
    Tendsto f' atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let h : ℝ := ε / (2 * (M + 1))
  have hh : 0 < h := div_pos hε (by positivity)
  have hMh : M * h < ε / 2 := by
    dsimp [h]; rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp hlim (ε * h / 4) (by positivity)
  refine ⟨max y₀ X, fun x hx ↦ ?_⟩
  have hstep := norm_deriv_le_of_second_deriv_bound (f := f) (f' := f') (f'' := f'') hh hM
    (fun t ht ↦ hf t (((le_max_left y₀ X).trans hx).trans ht.1))
    (fun t ht ↦ hf' t (((le_max_left y₀ X).trans hx).trans ht.1))
    (fun t ht ↦ hbound t (((le_max_left y₀ X).trans hx).trans ht.1))
  have hfx : ‖f x‖ < ε * h / 4 := by
    simpa [dist_zero_right] using hX x ((le_max_right y₀ X).trans hx)
  have hfxh : ‖f (x + h)‖ < ε * h / 4 := by
    simpa [dist_zero_right] using hX (x + h) (by linarith [(le_max_right y₀ X).trans hx])
  have hinv : h⁻¹ * ‖f (x + h) - f x‖ < ε / 2 := by
    have := mul_lt_mul_of_pos_left
      ((norm_sub_le (f (x + h)) (f x)).trans_lt (by linarith : ‖f (x + h)‖ + ‖f x‖ < ε * h / 2))
      (inv_pos.mpr hh)
    rwa [show h⁻¹ * (ε * h / 2) = ε / 2 by field_simp [hh.ne']] at this
  rw [dist_zero_right]; linarith

private lemma exp_deriv_bound_of_exp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' : ℝ → E} {y₀ α Cf Cf'' : ℝ} (hα : 0 < α) (hCf : 0 ≤ Cf) (hCf'' : 0 ≤ Cf'')
    (hf : ∀ x ≥ y₀, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ y₀, HasDerivAt f' (f'' x) x)
    (hfb : ∀ x ≥ y₀, ‖f x‖ ≤ Cf * Real.exp (-α * x))
    (hf''b : ∀ x ≥ y₀, ‖f'' x‖ ≤ Cf'' * Real.exp (-α * x)) :
    ∀ x ≥ y₀, ‖f' x‖ ≤ (2 * Cf + Cf'') * Real.exp (-α * x) := fun x hx ↦ by
  have hstep := norm_deriv_le_of_second_deriv_bound (f := f) (f' := f') (f'' := f'')
    (x := x) (h := 1) (M := Cf'' * Real.exp (-α * x)) zero_lt_one (by positivity)
    (fun t ht ↦ hf t (hx.trans ht.1)) (fun t ht ↦ hf' t (hx.trans ht.1))
    (fun t ht ↦ (hf''b t (hx.trans ht.1)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.1, hα])) hCf''))
  rw [inv_one, one_mul, mul_one] at hstep
  have h1 : ‖f (x + 1)‖ ≤ Cf * Real.exp (-α * x) :=
    (hfb (x + 1) (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hα])) hCf)
  linarith [norm_sub_le (f (x + 1)) (f x), hfb x hx]

private lemma second_deriv_nonpos_of_isLocalMax {φ φ' : ℝ → ℝ} {x₀ φ''₀ : ℝ}
    (hmax : IsLocalMax φ x₀) (hφ : ∀ᶠ t in 𝓝 x₀, HasDerivAt φ (φ' t) t)
    (hφ' : HasDerivAt φ' φ''₀ x₀) : φ''₀ ≤ 0 := by
  by_contra hpos; push Not at hpos
  have hzero : φ' x₀ = 0 := hmax.hasDerivAt_eq_zero hφ.self_of_nhds
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hφ
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp hmax
  obtain ⟨δ₃, hδ₃, hball₃⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hφ'.tendsto_slope_zero_right φ''₀ hpos
  let δ : ℝ := min (min δ₁ δ₂) δ₃ / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt₁ : δ < δ₁ := by dsimp [δ]; linarith [min_le_left (min δ₁ δ₂) δ₃, min_le_left δ₁ δ₂]
  have hδ_lt₂ : δ < δ₂ := by dsimp [δ]; linarith [min_le_left (min δ₁ δ₂) δ₃, min_le_right δ₁ δ₂]
  have hδ_lt₃ : δ < δ₃ := by dsimp [δ]; linarith [min_le_right (min δ₁ δ₂) δ₃]
  have hφ_Icc : ∀ t ∈ Icc x₀ (x₀ + δ), HasDerivAt φ (φ' t) t := fun t ht ↦
    hball₁ (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope φ φ' (by linarith : x₀ < x₀ + δ)
    (fun t ht ↦ (hφ_Icc t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ_Icc t (Ioo_subset_Icc_self ht))
  have hcd : 0 < c - x₀ := sub_pos.mpr hc.1
  have hlt := hball₃ hcd (by rw [Real.dist_eq, sub_zero, abs_of_pos hcd]; linarith [hc.2])
  rw [Real.dist_eq, smul_eq_mul, add_sub_cancel, hzero, sub_zero] at hlt
  have hc_pos : 0 < φ' c := by
    have := mul_pos hcd (by linarith [(abs_lt.mp hlt).1] : 0 < (c - x₀)⁻¹ * φ' c)
    rwa [mul_inv_cancel_left₀ hcd.ne'] at this
  have hdiv : 0 < (φ (x₀ + δ) - φ x₀) / δ := by
    have h1 : 0 < (φ (x₀ + δ) - φ x₀) / (x₀ + δ - x₀) := by rwa [← hslope_eq]
    rwa [add_sub_cancel_left] at h1
  have hgt : φ x₀ < φ (x₀ + δ) := by
    have := mul_pos hdiv hδ_pos; rw [div_mul_cancel₀ _ hδ_pos.ne'] at this; linarith
  have hle : φ (x₀ + δ) ≤ φ x₀ :=
    hball₂ (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]; exact hδ_lt₂)
  linarith

private lemma exists_interior_max_of_tendsto_zero {ψ : ℝ → ℝ} {y₀ x₁ : ℝ}
    (hcont : ContinuousOn ψ (Ici y₀)) (hy₀ : ψ y₀ < 0)
    (hx₁ : y₀ ≤ x₁) (hψx₁ : 0 < ψ x₁) (hlim : Tendsto ψ atTop (𝓝 0)) :
    ∃ x₀ > y₀, 0 < ψ x₀ ∧ ∀ t ≥ y₀, ψ t ≤ ψ x₀ := by
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hlim (ψ x₁) hψx₁
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (hx₁.trans (le_max_left x₁ R))) (hcont.mono Icc_subset_Ici_self)
  have hge : ψ x₁ ≤ ψ x₀ := hx₀_max ⟨hx₁, le_max_left x₁ R⟩
  refine ⟨x₀, lt_of_le_of_ne hx₀_mem.1 (by rintro rfl; linarith), hψx₁.trans_le hge, fun t ht ↦ ?_⟩
  rcases le_or_gt t (max x₁ R) with htB | htB
  · exact hx₀_max ⟨ht, htB⟩
  · have hlt : |ψ t| < ψ x₁ := by
      simpa [Real.dist_eq, sub_zero] using hR t ((le_max_right x₁ R).trans htB.le)
    linarith [le_abs_self (ψ t)]

private lemma coupled_max_principle_decay
    {w₁ w₁' g₁ w₂ w₂' g₂ : ℝ → ℝ} {lam₁ lam₂ ε ρ Y : ℝ}
    (hρ : 0 < ρ) (hgap₁ : ρ ^ 2 ≤ lam₁ - ε) (hlam : lam₁ ≤ lam₂)
    (hw₁ : ∀ x ≥ Y, HasDerivAt w₁ (w₁' x) x) (hw₁' : ∀ x ≥ Y, HasDerivAt w₁' (lam₁ * w₁ x + g₁ x) x)
    (hw₂ : ∀ x ≥ Y, HasDerivAt w₂ (w₂' x) x) (hw₂' : ∀ x ≥ Y, HasDerivAt w₂' (lam₂ * w₂ x + g₂ x) x)
    (hg₁ : ∀ x ≥ Y, |g₁ x| ≤ ε * max |w₁ x| |w₂ x|)
    (hg₂ : ∀ x ≥ Y, |g₂ x| ≤ ε * max |w₁ x| |w₂ x|)
    (hlim₁ : Tendsto w₁ atTop (𝓝 0)) (hlim₂ : Tendsto w₂ atTop (𝓝 0)) :
    ∀ x ≥ Y, max |w₁ x| |w₂ x| ≤ max |w₁ Y| |w₂ Y| * Real.exp (-ρ * (x - Y)) := by
  have hbarrier : ∀ M > max |w₁ Y| |w₂ Y|, ∀ x ≥ Y,
      max |w₁ x| |w₂ x| ≤ M * Real.exp (-ρ * (x - Y)) := by
    intro M hM
    let ψ : ℝ → ℝ := fun x ↦ max |w₁ x| |w₂ x| - M * Real.exp (-ρ * (x - Y))
    by_contra hnot; push Not at hnot; obtain ⟨x₁, hx₁, hψx₁⟩ := hnot
    have hcont_m : ContinuousOn (fun x ↦ max |w₁ x| |w₂ x|) (Ici Y) := fun x hx ↦
      ((hw₁ x hx).continuousAt.continuousWithinAt).abs.max
        ((hw₂ x hx).continuousAt.continuousWithinAt).abs
    have hlim_e : Tendsto (fun x ↦ M * Real.exp (-ρ * (x - Y))) atTop (𝓝 0) := by
      simpa [sub_eq_add_neg] using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
        (neg_lt_zero.mpr hρ) (tendsto_id.atTop_add tendsto_const_nhds))).const_mul M
    obtain ⟨x₀, hx₀_gt, hψx₀_pos, hx₀_max⟩ := exists_interior_max_of_tendsto_zero (ψ := ψ)
      (hcont_m.fun_sub (Continuous.continuousOn (by fun_prop)))
      (by simp only [ψ, sub_self, mul_zero, Real.exp_zero, mul_one]; linarith)
      hx₁ (sub_pos.mpr hψx₁) (by simpa [ψ] using (hlim₁.abs.max hlim₂.abs).sub hlim_e)
    have hstep : ∀ (w w' g : ℝ → ℝ) (lam : ℝ), ρ ^ 2 ≤ lam - ε →
        (∀ t ≥ Y, HasDerivAt w (w' t) t) → (∀ t ≥ Y, HasDerivAt w' (lam * w t + g t) t) →
        (∀ t ≥ Y, |w t| ≤ max |w₁ t| |w₂ t|) → |w x₀| = max |w₁ x₀| |w₂ x₀| →
        |g x₀| ≤ ε * max |w₁ x₀| |w₂ x₀| → False := by
      intro w w' g lam hgap hdw hdw' hle_max heq_max hgx₀
      let s : ℝ := if 0 ≤ w x₀ then 1 else -1
      have hs_abs : s * w x₀ = |w x₀| := by
        dsimp [s]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      have hs_le : ∀ t, s * w t ≤ |w t| := fun t ↦ by
        dsimp [s]; split_ifs
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      let φ : ℝ → ℝ := fun t ↦ s * w t - M * Real.exp (-ρ * (t - Y))
      let φ' : ℝ → ℝ := fun t ↦ s * w' t + ρ * M * Real.exp (-ρ * (t - Y))
      let φ''₀ : ℝ := s * (lam * w x₀ + g x₀) - ρ ^ 2 * M * Real.exp (-ρ * (x₀ - Y))
      have he_d : ∀ t, HasDerivAt (fun u ↦ -ρ * (u - Y)) (-ρ) t := fun t ↦ by
        simpa using ((hasDerivAt_id t).sub_const Y).const_mul (-ρ)
      have hnonpos := second_deriv_nonpos_of_isLocalMax (φ := φ) (φ' := φ') (φ''₀ := φ''₀)
        (by filter_upwards [Ioi_mem_nhds hx₀_gt] with t ht
            have h1 : φ t ≤ ψ t := sub_le_sub_right ((hs_le t).trans (hle_max t ht.le)) _
            have h2 : ψ x₀ = φ x₀ := by dsimp [ψ, φ]; rw [hs_abs, heq_max]
            linarith [hx₀_max t ht.le])
        (by filter_upwards [Ioi_mem_nhds hx₀_gt] with t ht
            convert ((hdw t ht.le).const_mul s).sub (((he_d t).exp).const_mul M) using 1
            dsimp [φ']; ring)
        (by convert ((hdw' x₀ hx₀_gt.le).const_mul s).add (((he_d x₀).exp).const_mul (ρ * M))
              using 1; dsimp [φ''₀]; ring)
      have hs1 : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hsg : -(ε * (s * w x₀)) ≤ s * g x₀ :=
        (abs_le.mp (by rw [abs_mul, hs1, one_mul, hs_abs, heq_max]; exact hgx₀)).1
      have hM_pos : 0 < M := (le_max_of_le_left (abs_nonneg _)).trans_lt hM
      have hsw_gt : M * Real.exp (-ρ * (x₀ - Y)) < s * w x₀ := by
        dsimp [ψ] at hψx₀_pos; rw [hs_abs, heq_max]; linarith
      have he_pos : 0 < M * Real.exp (-ρ * (x₀ - Y)) := by positivity
      dsimp [φ''₀] at hnonpos; nlinarith [sq_pos_of_pos hρ, hgap, hsg, hsw_gt, he_pos]
    rcases le_total |w₁ x₀| |w₂ x₀| with hle | hle
    · exact hstep w₂ w₂' g₂ lam₂ (by linarith) hw₂ hw₂'
        (fun t _ ↦ le_max_right _ _) (max_eq_right hle).symm (hg₂ x₀ hx₀_gt.le)
    · exact hstep w₁ w₁' g₁ lam₁ hgap₁ hw₁ hw₁'
        (fun t _ ↦ le_max_left _ _) (max_eq_left hle).symm (hg₁ x₀ hx₀_gt.le)
  intro x hx; refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have he_pos : 0 < Real.exp (-ρ * (x - Y)) := Real.exp_pos _
  have h := hbarrier (max |w₁ Y| |w₂ Y| + η / Real.exp (-ρ * (x - Y)))
    (lt_add_of_pos_right _ (div_pos hη he_pos)) x hx
  rwa [add_mul, div_mul_cancel₀ _ he_pos.ne'] at h

/-- **Sharp exponential decay for a perturbed scalar second-order hyperbolic ODE**: if
`w'' = lam * w + g` on `[y₀, ∞)` with `lam > 0`, `|g x| ≤ ε * |w x|` for `0 < ε < lam`, and
`w(x) → 0`, then both `w` and `w'` decay at rate `√(lam - ε)`. -/
theorem abs_le_exp_of_second_order_scalar_perturbation {w w' g : ℝ → ℝ} {lam ε y₀ : ℝ}
    (hε : 0 < ε) (hε_lt : ε < lam)
    (hw : ∀ x ≥ y₀, HasDerivAt w (w' x) x) (hw' : ∀ x ≥ y₀, HasDerivAt w' (lam * w x + g x) x)
    (hg : ∀ x ≥ y₀, |g x| ≤ ε * |w x|) (hlim : Tendsto w atTop (𝓝 0)) :
    ∀ x ≥ y₀,
      |w x| ≤ |w y₀| * Real.exp (-Real.sqrt (lam - ε) * (x - y₀)) ∧
      |w' x| ≤ (2 + lam + ε) * |w y₀| * Real.exp (-Real.sqrt (lam - ε) * (x - y₀)) := by
  set ρ := Real.sqrt (lam - ε); have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (sub_pos.mpr hε_lt)
  have hlam : 0 < lam := hε.trans hε_lt
  have hw_b : ∀ x ≥ y₀, |w x| ≤ |w y₀| * Real.exp (-ρ * (x - y₀)) := fun x hx ↦ by
    have h := coupled_max_principle_decay (w₁ := w) (w₁' := w') (g₁ := g) (w₂ := 0) (w₂' := 0)
      (g₂ := 0) (lam₁ := lam) (lam₂ := lam) (ε := ε) (ρ := ρ) (Y := y₀) hρ_pos
      (Real.sq_sqrt (sub_pos.mpr hε_lt).le).le le_rfl hw hw' (fun t _ ↦ hasDerivAt_const t (0 : ℝ))
      (fun t _ ↦ by simp) (fun t ht ↦ by simpa [max_eq_left (abs_nonneg (w t))] using hg t ht)
      (fun t _ ↦ by simp only [Pi.zero_apply, abs_zero, abs_nonneg, max_eq_left]; positivity)
      hlim tendsto_const_nhds x hx
    simpa [max_eq_left (abs_nonneg (w x)), max_eq_left (abs_nonneg (w y₀))] using h
  have he : ∀ x, Real.exp (ρ * y₀) * Real.exp (-ρ * x) = Real.exp (-ρ * (x - y₀)) := fun x ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hw_shift : ∀ x ≥ y₀, ‖w x‖ ≤ (|w y₀| * Real.exp (ρ * y₀)) * Real.exp (-ρ * x) :=
    fun x hx ↦ by rw [Real.norm_eq_abs, mul_assoc, he]; exact hw_b x hx
  have hw'_b := exp_deriv_bound_of_exp_bound (f := w) (f' := w') (f'' := fun t ↦ lam * w t + g t)
    (y₀ := y₀) (α := ρ) (Cf := |w y₀| * Real.exp (ρ * y₀))
    (Cf'' := (lam + ε) * (|w y₀| * Real.exp (ρ * y₀))) hρ_pos (by positivity) (by positivity) hw hw'
    hw_shift (fun x hx ↦ by
      rw [Real.norm_eq_abs]; have h1 := abs_add_le (lam * w x) (g x)
      rw [abs_mul, abs_of_pos hlam] at h1
      have h2 := hw_shift x hx; rw [Real.norm_eq_abs] at h2; nlinarith [hg x hx])
  refine fun x hx ↦ ⟨hw_b x hx, ?_⟩
  have h1 := hw'_b x hx; rw [Real.norm_eq_abs] at h1
  calc |w' x| ≤ (2 * (|w y₀| * Real.exp (ρ * y₀)) +
          (lam + ε) * (|w y₀| * Real.exp (ρ * y₀))) * Real.exp (-ρ * x) := h1
    _ = (2 + lam + ε) * |w y₀| * Real.exp (-ρ * (x - y₀)) := by rw [← he]; ring

/-- **Exact half-line Green representation** for any decaying `C²` solution of `w'' = lam * w + g`
on `[y₀, ∞)` (`lam > 0`, `μ = √lam`), expressing both `w(x)` and `w'(x)` in closed integral form.
-/
theorem second_order_scalar_green_representation {w w' g : ℝ → ℝ} {lam y₀ : ℝ}
    (hlam : 0 < lam)
    (hw : ∀ x ≥ y₀, HasDerivAt w (w' x) x) (hw' : ∀ x ≥ y₀, HasDerivAt w' (lam * w x + g x) x)
    (hg_cont : ContinuousOn g (Ici y₀))
    (hw_lim : Tendsto w atTop (𝓝 0)) (hw'_lim : Tendsto w' atTop (𝓝 0))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-Real.sqrt lam * t) * g t) (Ioi y₀)) :
    let μ := Real.sqrt lam
    let a := -(2 * μ)⁻¹ * (Real.exp (μ * y₀) * (w' y₀ - μ * w y₀))
    ∀ x ≥ y₀,
      w x = a * Real.exp (-μ * x) - (2 * μ)⁻¹ *
        (Real.exp (-μ * x) * (∫ t in y₀..x, Real.exp (μ * t) * g t) +
          Real.exp (μ * x) * (∫ t in Ioi x, Real.exp (-μ * t) * g t)) ∧
      w' x = (-μ * a) * Real.exp (-μ * x) + (2 : ℝ)⁻¹ *
        (Real.exp (-μ * x) * (∫ t in y₀..x, Real.exp (μ * t) * g t) -
          Real.exp (μ * x) * (∫ t in Ioi x, Real.exp (-μ * t) * g t)) := by
  intro μ a x hx
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hlam
  have hμ_sq : μ * μ = lam := Real.mul_self_sqrt hlam.le
  let p : ℝ → ℝ := fun t ↦ w' t + μ * w t; let q : ℝ → ℝ := fun t ↦ w' t - μ * w t
  have hderiv : ∀ s : ℝ, s * s = lam → ∀ t ≥ y₀,
      HasDerivAt (fun u ↦ Real.exp (s * u) * (w' u - s * w u)) (Real.exp (s * t) * g t) t :=
    fun s hs t ht ↦ by
      have he : HasDerivAt (fun u ↦ Real.exp (s * u)) (Real.exp (s * t) * s) t := by
        simpa using ((hasDerivAt_id t).const_mul s).exp
      convert he.fun_mul ((hw' t ht).fun_sub ((hw t ht).const_mul s)) using 1
      linear_combination Real.exp (s * t) * w t * hs
  have hp_eq : p x = -Real.exp (μ * x) * ∫ t in Ioi x, Real.exp (-μ * t) * g t := by
    have hftc : ∀ R ≥ x, ∫ t in x..R, Real.exp (-μ * t) * g t =
        Real.exp (-μ * R) * p R - Real.exp (-μ * x) * p x := fun R hR ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.exp (-μ * s) * p s)
        (fun t ht ↦ by
          simpa [p, neg_mul, sub_neg_eq_add] using
            hderiv (-μ) (by linarith) t (hx.trans ((uIcc_of_le hR ▸ ht).1)))
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hR]
          exact (Continuous.continuousOn (by fun_prop)).mul
            (hg_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hx)))))
    have hlim_rhs : Tendsto (fun R ↦ Real.exp (-μ * R) * p R - Real.exp (-μ * x) * p x) atTop
        (𝓝 (-(Real.exp (-μ * x) * p x))) := by
      have hlim_exp := Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ_pos) tendsto_id)
      simpa using (hlim_exp.mul (by simpa [p] using hw'_lim.add (hw_lim.const_mul μ))).sub_const _
    have hlim_eq : -(Real.exp (-μ * x) * p x) = ∫ t in Ioi x, Real.exp (-μ * t) * g t :=
      tendsto_nhds_unique (hlim_rhs.congr' (by
        filter_upwards [eventually_ge_atTop x] with R hR; exact (hftc R hR).symm))
        (intervalIntegral_tendsto_integral_Ioi x (hg_int.mono_set (Ioi_subset_Ioi hx)) tendsto_id)
    rw [← hlim_eq]; linear_combination -p x * exp_mul_exp_neg_mul μ x
  have hq_eq : q x = Real.exp (-μ * x) *
      (Real.exp (μ * y₀) * q y₀ + ∫ t in y₀..x, Real.exp (μ * t) * g t) := by
    have hftc : ∫ t in y₀..x, Real.exp (μ * t) * g t =
        Real.exp (μ * x) * q x - Real.exp (μ * y₀) * q y₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ Real.exp (μ * s) * q s)
        (fun t ht ↦ hderiv μ hμ_sq t ((uIcc_of_le hx ▸ ht).1))
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hx]
          exact (Continuous.continuousOn (by fun_prop)).mul (hg_cont.mono Icc_subset_Ici_self)))
    rw [hftc]; linear_combination -q x * exp_mul_exp_neg_mul μ x
  have hw_eq : w x = (2 * μ)⁻¹ * (p x - q x) := by dsimp [p, q]; field_simp [hμ_pos.ne']; ring
  have hw'_eq : w' x = (2 : ℝ)⁻¹ * (p x + q x) := by dsimp [p, q]; ring
  exact ⟨by rw [hw_eq, hp_eq, hq_eq]; dsimp [a, q]; field_simp [hμ_pos.ne']; ring,
    by rw [hw'_eq, hp_eq, hq_eq]; dsimp [a, q]; field_simp [hμ_pos.ne']; ring⟩

private lemma integrableOn_exp_pos_and_neg {g : ℝ → ℝ} {y₀ μ : ℝ} (hμ : 0 < μ)
    (hg_cont : ContinuousOn g (Ici y₀))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (μ * t) * |g t|) (Ioi y₀)) :
    IntegrableOn (fun t ↦ Real.exp (μ * t) * g t) (Ioi y₀) ∧
      IntegrableOn (fun t ↦ Real.exp (-μ * t) * g t) (Ioi y₀) := by
  have hm : ∀ β : ℝ, AEStronglyMeasurable (fun t ↦ Real.exp (β * t) * g t)
      (volume.restrict (Ioi y₀)) := fun β ↦
    ((Continuous.continuousOn (by fun_prop)).mul
      (hg_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  refine ⟨hg_int.mono' (hm μ) (.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]),
    (hg_int.const_mul (Real.exp (-2 * μ * y₀))).mono' (hm (-μ)) ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-μ * t) ≤ Real.exp (-2 * μ * y₀) * Real.exp (μ * t) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.out, hμ])
  calc Real.exp (-μ * t) * |g t| ≤ (Real.exp (-2 * μ * y₀) * Real.exp (μ * t)) * |g t| := by gcongr
    _ = Real.exp (-2 * μ * y₀) * (Real.exp (μ * t) * |g t|) := by ring

/-- **Asymptotic limit of `exp (√lam * x) * w(x)` and `exp (√lam * x) * w'(x)`** when
`exp (√lam * t) * |g(t)|` is integrable on `(y₀, ∞)`. -/
theorem tendsto_exp_mul_of_second_order_scalar_perturbation {w w' g : ℝ → ℝ} {lam y₀ : ℝ}
    (hlam : 0 < lam)
    (hw : ∀ x ≥ y₀, HasDerivAt w (w' x) x) (hw' : ∀ x ≥ y₀, HasDerivAt w' (lam * w x + g x) x)
    (hg_cont : ContinuousOn g (Ici y₀))
    (hw_lim : Tendsto w atTop (𝓝 0)) (hw'_lim : Tendsto w' atTop (𝓝 0))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (Real.sqrt lam * t) * |g t|) (Ioi y₀)) :
    let μ := Real.sqrt lam
    let c := -(2 * μ)⁻¹ * (Real.exp (μ * y₀) * (w' y₀ - μ * w y₀) +
      ∫ t in Ioi y₀, Real.exp (μ * t) * g t)
    Tendsto (fun x ↦ Real.exp (μ * x) * w x) atTop (𝓝 c) ∧
      Tendsto (fun x ↦ Real.exp (μ * x) * w' x) atTop (𝓝 (-μ * c)) := by
  intro μ c
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hlam
  obtain ⟨hg_int_pos, hg_int_neg⟩ := integrableOn_exp_pos_and_neg hμ_pos hg_cont hg_int
  have hgreen := second_order_scalar_green_representation hlam hw hw' hg_cont hw_lim hw'_lim
    hg_int_neg
  have htail_lim : Tendsto (fun x ↦ Real.exp (2 * μ * x) *
      ∫ t in Ioi x, Real.exp (-μ * t) * g t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x ↦ ∫ t in Ioi x, Real.exp (μ * t) * |g t|) ?_
      (tendsto_integral_Ioi_zero tendsto_id)
    filter_upwards [eventually_ge_atTop y₀] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hnorm := MeasureTheory.norm_integral_le_integral_norm
      (f := fun t ↦ Real.exp (-μ * t) * g t) (μ := volume.restrict (Ioi x))
    rw [Real.norm_eq_abs] at hnorm
    have hint_x : IntegrableOn (fun t ↦ Real.exp (-μ * t) * |g t|) (Ioi x) :=
      ((hg_int_neg.mono_set (Ioi_subset_Ioi hx)).norm).congr (.of_forall fun t ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
    calc Real.exp (2 * μ * x) * |∫ t in Ioi x, Real.exp (-μ * t) * g t|
        ≤ Real.exp (2 * μ * x) * ∫ t in Ioi x, ‖Real.exp (-μ * t) * g t‖ := by gcongr
      _ = ∫ t in Ioi x, Real.exp (2 * μ * x) * (Real.exp (-μ * t) * |g t|) := by
          rw [← MeasureTheory.integral_const_mul]
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ ∫ t in Ioi x, Real.exp (μ * t) * |g t| := by
          refine MeasureTheory.setIntegral_mono_on (hint_x.const_mul _)
            (hg_int.mono_set (Ioi_subset_Ioi hx)) measurableSet_Ioi fun t ht ↦ ?_
          have hexp : Real.exp (2 * μ * x) * Real.exp (-μ * t) ≤ Real.exp (μ * t) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [ht.out, hμ_pos])
          rw [← mul_assoc]; gcongr
  have hhead_lim := intervalIntegral_tendsto_integral_Ioi y₀ hg_int_pos tendsto_id
  let a := -(2 * μ)⁻¹ * (Real.exp (μ * y₀) * (w' y₀ - μ * w y₀))
  have hexp2 : ∀ x : ℝ, Real.exp (μ * x) * Real.exp (μ * x) = Real.exp (2 * μ * x) := fun x ↦ by
    rw [← Real.exp_add]; congr 1; ring
  constructor
  · refine (by
      rw [show c = a - (2 * μ)⁻¹ * ∫ t in Ioi y₀, Real.exp (μ * t) * g t by dsimp [c, a]; ring]
      simpa using tendsto_const_nhds.sub ((hhead_lim.add htail_lim).const_mul (2 * μ)⁻¹) :
      Tendsto (fun x ↦ a - (2 * μ)⁻¹ * ((∫ t in y₀..x, Real.exp (μ * t) * g t) +
        Real.exp (2 * μ * x) * ∫ t in Ioi x, Real.exp (-μ * t) * g t)) atTop (𝓝 c)).congr' (by
      filter_upwards [eventually_ge_atTop y₀] with x hx; rw [(hgreen x hx).1]
      linear_combination (a - (2 * μ)⁻¹ * (∫ t in y₀..x, Real.exp (μ * t) * g t)) *
        (exp_mul_exp_neg_mul μ x).symm -
        (2 * μ)⁻¹ * (∫ t in Ioi x, Real.exp (-μ * t) * g t) * (hexp2 x).symm)
  · refine (by
      rw [show -μ * c = -μ * a + (2 : ℝ)⁻¹ * ∫ t in Ioi y₀, Real.exp (μ * t) * g t by
        dsimp [c, a]; field_simp [hμ_pos.ne']]
      simpa using tendsto_const_nhds.add ((hhead_lim.sub htail_lim).const_mul (2 : ℝ)⁻¹) :
      Tendsto (fun x ↦ -μ * a + (2 : ℝ)⁻¹ * ((∫ t in y₀..x, Real.exp (μ * t) * g t) -
        Real.exp (2 * μ * x) * ∫ t in Ioi x, Real.exp (-μ * t) * g t)) atTop (𝓝 (-μ * c))).congr'
      (by
      filter_upwards [eventually_ge_atTop y₀] with x hx; rw [(hgreen x hx).2]
      linear_combination (-μ * a + (2 : ℝ)⁻¹ * (∫ t in y₀..x, Real.exp (μ * t) * g t)) *
        (exp_mul_exp_neg_mul μ x).symm -
        (2 : ℝ)⁻¹ * (∫ t in Ioi x, Real.exp (-μ * t) * g t) * (hexp2 x).symm)

/-- **Zero-limit pure-tail Green representation**: if `exp (√lam * x) * w(x) → 0` under the
integrability hypothesis of `ODE.tendsto_exp_mul_of_second_order_scalar_perturbation`, then
`w(x)` is given purely by tail integrals over `(x, ∞)`. -/
theorem second_order_scalar_zero_limit_representation {w w' g : ℝ → ℝ} {lam y₀ : ℝ}
    (hlam : 0 < lam)
    (hw : ∀ x ≥ y₀, HasDerivAt w (w' x) x) (hw' : ∀ x ≥ y₀, HasDerivAt w' (lam * w x + g x) x)
    (hg_cont : ContinuousOn g (Ici y₀))
    (hw_lim : Tendsto w atTop (𝓝 0)) (hw'_lim : Tendsto w' atTop (𝓝 0))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (Real.sqrt lam * t) * |g t|) (Ioi y₀))
    (hzero : Tendsto (fun x ↦ Real.exp (Real.sqrt lam * x) * w x) atTop (𝓝 0)) :
    let μ := Real.sqrt lam
    ∀ x ≥ y₀,
      w x = (2 * μ)⁻¹ *
        (Real.exp (-μ * x) * (∫ t in Ioi x, Real.exp (μ * t) * g t) -
          Real.exp (μ * x) * (∫ t in Ioi x, Real.exp (-μ * t) * g t)) := by
  intro μ x hx
  obtain ⟨hg_int_pos, hg_int_neg⟩ := integrableOn_exp_pos_and_neg (Real.sqrt_pos.mpr hlam) hg_cont
    hg_int
  have hasymp := tendsto_exp_mul_of_second_order_scalar_perturbation hlam hw hw' hg_cont hw_lim
    hw'_lim hg_int
  have hc0 : -(2 * μ)⁻¹ * (Real.exp (μ * y₀) * (w' y₀ - μ * w y₀) +
      ∫ t in Ioi y₀, Real.exp (μ * t) * g t) = 0 := tendsto_nhds_unique hasymp.1 hzero
  have ha_eq : -(2 * μ)⁻¹ * (Real.exp (μ * y₀) * (w' y₀ - μ * w y₀)) =
      (2 * μ)⁻¹ * ∫ t in Ioi y₀, Real.exp (μ * t) * g t := by linarith
  have hsplit := intervalIntegral.integral_interval_add_Ioi hg_int_pos
    (hg_int_pos.mono_set (Ioi_subset_Ioi hx))
  rw [(second_order_scalar_green_representation hlam hw hw' hg_cont hw_lim hw'_lim
    hg_int_neg x hx).1, ha_eq, ← hsplit]; ring

private lemma exp_mul_abs_le_exp_sub {g : ℝ → ℝ} {t β α B : ℝ}
    (h : |g t| ≤ B * Real.exp (-α * t)) :
    Real.exp (β * t) * |g t| ≤ B * Real.exp ((β - α) * t) := by
  calc Real.exp (β * t) * |g t| ≤ Real.exp (β * t) * (B * Real.exp (-α * t)) := by gcongr
    _ = B * Real.exp ((β - α) * t) := by
        rw [show (β - α) * t = β * t + -α * t by ring, Real.exp_add]; ring

private lemma integrableOn_exp_mul_abs_of_exp_bound {g : ℝ → ℝ} {y₀ β α B : ℝ}
    (hg_cont : ContinuousOn g (Ici y₀)) (hβ : β < α)
    (hg : ∀ t ≥ y₀, |g t| ≤ B * Real.exp (-α * t)) :
    IntegrableOn (fun t ↦ Real.exp (β * t) * |g t|) (Ioi y₀) := by
  refine ((integrableOn_exp_mul_Ioi (a := β - α) (sub_neg.mpr hβ) y₀).const_mul B).mono'
    (((Continuous.continuousOn (by fun_prop)).mul
      (hg_cont.abs.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
  exact exp_mul_abs_le_exp_sub (hg t ht.out.le)

private lemma abs_integral_exp_tail_le {g : ℝ → ℝ} {y₀ x β α B : ℝ}
    (hx : y₀ ≤ x) (hβ : β < α) (hg_cont : ContinuousOn g (Ici y₀))
    (hg : ∀ t ≥ y₀, |g t| ≤ B * Real.exp (-α * t)) :
    Real.exp (-β * x) * |∫ t in Ioi x, Real.exp (β * t) * g t| ≤
      B / (α - β) * Real.exp (-α * x) := by
  have h1 := MeasureTheory.norm_integral_le_integral_norm
    (f := fun t ↦ Real.exp (β * t) * g t) (μ := volume.restrict (Ioi x))
  rw [Real.norm_eq_abs] at h1
  have hnorm_eq : ∫ t in Ioi x, ‖Real.exp (β * t) * g t‖ = ∫ t in Ioi x, Real.exp (β * t) * |g t| :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hmono : ∫ t in Ioi x, Real.exp (β * t) * |g t| ≤
      ∫ t in Ioi x, B * Real.exp ((β - α) * t) :=
    MeasureTheory.setIntegral_mono_on
      ((integrableOn_exp_mul_abs_of_exp_bound hg_cont hβ hg).mono_set (Ioi_subset_Ioi hx))
      ((integrableOn_exp_mul_Ioi (sub_neg.mpr hβ) x).const_mul B) measurableSet_Ioi fun t ht ↦
        exp_mul_abs_le_exp_sub (hg t (hx.trans ht.out.le))
  have heval : ∫ t in Ioi x, B * Real.exp ((β - α) * t) = B * Real.exp ((β - α) * x) / (α - β) := by
    rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr hβ) x]
    have h1' : α - β ≠ 0 := (sub_pos.mpr hβ).ne'; have h2' : β - α ≠ 0 := (sub_neg.mpr hβ).ne
    field_simp [h1', h2']; ring
  have he : Real.exp (-β * x) * Real.exp ((β - α) * x) = Real.exp (-α * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-β * x) * |∫ t in Ioi x, Real.exp (β * t) * g t|
      ≤ Real.exp (-β * x) * (B * Real.exp ((β - α) * x) / (α - β)) := by gcongr; linarith
    _ = B / (α - β) * Real.exp (-α * x) := by rw [← he]; ring

private lemma abs_le_exp_of_zero_limit_of_exp_bound {w w' g : ℝ → ℝ} {lam y₀ α B : ℝ}
    (hlam : 0 < lam) (hα : Real.sqrt lam < α)
    (hw : ∀ x ≥ y₀, HasDerivAt w (w' x) x) (hw' : ∀ x ≥ y₀, HasDerivAt w' (lam * w x + g x) x)
    (hg_cont : ContinuousOn g (Ici y₀))
    (hw_lim : Tendsto w atTop (𝓝 0)) (hw'_lim : Tendsto w' atTop (𝓝 0))
    (hg : ∀ t ≥ y₀, |g t| ≤ B * Real.exp (-α * t))
    (hzero : Tendsto (fun x ↦ Real.exp (Real.sqrt lam * x) * w x) atTop (𝓝 0)) :
    let μ := Real.sqrt lam
    ∀ x ≥ y₀, |w x| ≤ (α / (μ * (α ^ 2 - μ ^ 2))) * B * Real.exp (-α * x) := by
  intro μ x hx
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hlam
  have hrep := second_order_scalar_zero_limit_representation hlam hw hw' hg_cont hw_lim hw'_lim
    (integrableOn_exp_mul_abs_of_exp_bound hg_cont hα hg) hzero x hx
  have hI₁ := abs_integral_exp_tail_le hx hα hg_cont hg
  have hI₂ : Real.exp (μ * x) * |∫ t in Ioi x, Real.exp (-μ * t) * g t| ≤
      B / (α + μ) * Real.exp (-α * x) := by
    simpa [neg_neg, sub_neg_eq_add] using abs_integral_exp_tail_le (β := -μ) hx (by linarith)
      hg_cont hg
  rw [hrep, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * μ))]
  calc (2 * μ)⁻¹ * |Real.exp (-μ * x) * (∫ t in Ioi x, Real.exp (μ * t) * g t) -
          Real.exp (μ * x) * (∫ t in Ioi x, Real.exp (-μ * t) * g t)|
      ≤ (2 * μ)⁻¹ * (Real.exp (-μ * x) * |∫ t in Ioi x, Real.exp (μ * t) * g t| +
          Real.exp (μ * x) * |∫ t in Ioi x, Real.exp (-μ * t) * g t|) := by
        gcongr; refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    _ ≤ (2 * μ)⁻¹ * (B / (α - μ) * Real.exp (-α * x) + B / (α + μ) * Real.exp (-α * x)) := by gcongr
    _ = (α / (μ * (α ^ 2 - μ ^ 2))) * B * Real.exp (-α * x) := by
        have h1 : α - μ ≠ 0 := (sub_pos.mpr hα).ne'; have h2 : α + μ ≠ 0 := by linarith
        have h3 : α ^ 2 - μ ^ 2 ≠ 0 := by nlinarith
        field_simp [hμ_pos.ne', h1, h2, h3]; ring

private lemma exists_abs_le_exp_of_exp_bound_lt {w w' g : ℝ → ℝ} {lam y₀ α B : ℝ}
    (hlam : 0 < lam) (hα_pos : 0 < α) (hα_lt : α < Real.sqrt lam) (hB : 0 ≤ B)
    (hw : ∀ x ≥ y₀, HasDerivAt w (w' x) x) (hw' : ∀ x ≥ y₀, HasDerivAt w' (lam * w x + g x) x)
    (hg_cont : ContinuousOn g (Ici y₀))
    (hw_lim : Tendsto w atTop (𝓝 0)) (hw'_lim : Tendsto w' atTop (𝓝 0))
    (hg : ∀ t ≥ y₀, |g t| ≤ B * Real.exp (-α * t)) :
    ∃ C > 0, ∀ x ≥ y₀, |w x| ≤ C * Real.exp (-α * x) := by
  set μ := Real.sqrt lam
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr hlam
  have hint_neg : IntegrableOn (fun t ↦ Real.exp (-μ * t) * g t) (Ioi y₀) :=
    (integrableOn_exp_mul_abs_of_exp_bound hg_cont (β := -μ) (by linarith) hg).mono'
      (((Continuous.continuousOn (by fun_prop)).mul
        (hg_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      (.of_forall fun t ↦ by rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
  have hgreen := second_order_scalar_green_representation hlam hw hw' hg_cont hw_lim hw'_lim
    hint_neg
  let a := -(2 * μ)⁻¹ * (Real.exp (μ * y₀) * (w' y₀ - μ * w y₀))
  let C : ℝ := |a| * Real.exp (-(μ - α) * y₀) + (2 * μ)⁻¹ * (B / (μ - α) + B / (μ + α)) + 1
  have hsub_pos : 0 < μ - α := sub_pos.mpr hα_lt
  refine ⟨C, by dsimp [C]; positivity, fun x hx ↦ ?_⟩
  have hhead : Real.exp (-μ * x) * |∫ t in y₀..x, Real.exp (μ * t) * g t| ≤
      B / (μ - α) * Real.exp (-α * x) := by
    have hnorm := intervalIntegral.norm_integral_le_integral_norm hx
      (f := fun t ↦ Real.exp (μ * t) * g t) (μ := volume)
    rw [Real.norm_eq_abs] at hnorm
    have h1 : |∫ t in y₀..x, Real.exp (μ * t) * g t| ≤
        ∫ t in y₀..x, B * Real.exp ((μ - α) * t) :=
      hnorm.trans (intervalIntegral.integral_mono_on hx (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hx]
        exact ((Continuous.continuousOn (by fun_prop)).mul
          (hg_cont.mono Icc_subset_Ici_self)).norm))
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact exp_mul_abs_le_exp_sub (hg t ht.1))
    have heval : ∫ t in y₀..x, B * Real.exp ((μ - α) * t) ≤
        B * (Real.exp ((μ - α) * x) / (μ - α)) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun s ↦ Real.exp s) hsub_pos.ne',
        integral_exp, smul_eq_mul, div_eq_inv_mul]
      gcongr; linarith [Real.exp_pos ((μ - α) * y₀)]
    have he : Real.exp (-μ * x) * Real.exp ((μ - α) * x) = Real.exp (-α * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-μ * x) * |∫ t in y₀..x, Real.exp (μ * t) * g t|
        ≤ Real.exp (-μ * x) * (B * (Real.exp ((μ - α) * x) / (μ - α))) := by gcongr; linarith
      _ = B / (μ - α) * Real.exp (-α * x) := by rw [← he]; ring
  have htail : Real.exp (μ * x) * |∫ t in Ioi x, Real.exp (-μ * t) * g t| ≤
      B / (μ + α) * Real.exp (-α * x) := by
    simpa [neg_neg, sub_neg_eq_add, add_comm] using
      abs_integral_exp_tail_le (β := -μ) hx (by linarith) hg_cont hg
  have hterm1 : |a| * Real.exp (-μ * x) ≤ |a| * Real.exp (-(μ - α) * y₀) * Real.exp (-α * x) := by
    have he : Real.exp (-μ * x) = Real.exp (-(μ - α) * x) * Real.exp (-α * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hle : Real.exp (-(μ - α) * x) ≤ Real.exp (-(μ - α) * y₀) :=
      Real.exp_le_exp.mpr (by nlinarith [hα_lt, hx])
    rw [he, ← mul_assoc]; gcongr
  have hinv_pos : 0 < (2 * μ)⁻¹ := inv_pos.mpr (by positivity)
  have hcomb : |w x| ≤ |a| * Real.exp (-μ * x) + (2 * μ)⁻¹ *
      (Real.exp (-μ * x) * |∫ t in y₀..x, Real.exp (μ * t) * g t| +
        Real.exp (μ * x) * |∫ t in Ioi x, Real.exp (-μ * t) * g t|) := by
    rw [(hgreen x hx).1]
    refine (abs_sub _ _).trans (add_le_add (by rw [abs_mul, abs_of_pos (Real.exp_pos _)]) ?_)
    rw [abs_mul, abs_of_pos hinv_pos]; gcongr
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hstep := add_le_add hterm1 (mul_le_mul_of_nonneg_left (add_le_add hhead htail) hinv_pos.le)
  have hexp_nn : 0 ≤ Real.exp (-α * x) := (Real.exp_pos _).le
  dsimp [C]; nlinarith

end ScalarHyperbolic

/-! ### 3. Superlinearly Perturbed `2 × 2` Second-Order Hyperbolic Systems -/

section PerturbedSystem

private lemma norm_mulVec_le (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    ‖A.mulVec v‖ ≤ max (|A 0 0| + |A 0 1|) (|A 1 0| + |A 1 1|) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]; fin_cases i
  · exact (abs_dotProduct_le (fun j ↦ A 0 j) v).trans (by gcongr; exact le_max_left _ _)
  · exact (abs_dotProduct_le (fun j ↦ A 1 j) v).trans (by gcongr; exact le_max_right _ _)

private lemma norm_linear_add_quad_le (A : Matrix (Fin 2) (Fin 2) ℝ)
    {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {δ K : ℝ} (hK : 0 ≤ K) {v : Fin 2 → ℝ} (hv : ‖v‖ ≤ δ)
    (hGbound : ∀ u, ‖u‖ ≤ δ → ‖G u‖ ≤ K * ‖u‖ ^ 2) :
    ‖A.mulVec v + G v‖ ≤ (max (|A 0 0| + |A 0 1|) (|A 1 0| + |A 1 1|) + K * δ) * ‖v‖ := by
  have h1 := (norm_add_le _ _).trans (add_le_add (norm_mulVec_le A v) (hGbound v hv))
  have h2 : ‖v‖ ^ 2 ≤ δ * ‖v‖ := by rw [sq]; exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  nlinarith

private lemma hasDerivAt_dotProduct {f : ℝ → Fin 2 → ℝ} {v : Fin 2 → ℝ} {x : ℝ} (η : Fin 2 → ℝ)
    (hf : HasDerivAt f v x) : HasDerivAt (fun t ↦ dotProduct η (f t)) (dotProduct η v) x := by
  have hpi := hasDerivAt_pi.mp hf
  simpa only [dotProduct, Fin.sum_univ_two] using
    ((hpi 0).const_mul (η 0)).fun_add ((hpi 1).const_mul (η 1))

private lemma hasDerivAt_modal_second {A : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ} {η : Fin 2 → ℝ}
    {z z' : ℝ → Fin 2 → ℝ} {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {x : ℝ}
    (hleft : ∀ v, dotProduct η (A.mulVec v) = lam * dotProduct η v)
    (hz' : HasDerivAt z' (A.mulVec (z x) + G (z x)) x) :
    HasDerivAt (fun t ↦ dotProduct η (z' t))
      (lam * dotProduct η (z x) + dotProduct η (G (z x))) x := by
  have h := hasDerivAt_dotProduct η hz'; rwa [dotProduct_add, hleft] at h

private lemma continuousOn_dotProduct {f : ℝ → Fin 2 → ℝ} {s : Set ℝ} (η : Fin 2 → ℝ)
    (hf : ContinuousOn f s) : ContinuousOn (fun x ↦ dotProduct η (f x)) s := by
  simpa only [dotProduct, Fin.sum_univ_two, Function.comp_apply] using
    (continuousOn_const.fun_mul ((continuous_apply 0).comp_continuousOn hf)).fun_add
      (continuousOn_const.fun_mul ((continuous_apply 1).comp_continuousOn hf))

private lemma tendsto_dotProduct_zero {f : ℝ → Fin 2 → ℝ} (η : Fin 2 → ℝ)
    (hf : Tendsto f atTop (𝓝 0)) : Tendsto (fun x ↦ dotProduct η (f x)) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun x ↦ by simpa [Real.norm_eq_abs] using abs_dotProduct_le η (f x))
    (by simpa using hf.norm.const_mul (|η 0| + |η 1|))

private lemma exp_bound_downgrade {f : ℝ → ℝ} {Y₀ α₁ α₂ B : ℝ}
    (hα : α₂ ≤ α₁) (hB : 0 ≤ B) (hf : ∀ t ≥ Y₀, |f t| ≤ B * Real.exp (-α₁ * t)) :
    ∀ t ≥ Y₀, |f t| ≤ (B * Real.exp (-(α₁ - α₂) * Y₀)) * Real.exp (-α₂ * t) := fun t ht ↦ by
  have he : Real.exp (-α₁ * t) = Real.exp (-(α₁ - α₂) * t) * Real.exp (-α₂ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hle : Real.exp (-(α₁ - α₂) * t) ≤ Real.exp (-(α₁ - α₂) * Y₀) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc |f t| ≤ B * Real.exp (-α₁ * t) := hf t ht
    _ = B * Real.exp (-(α₁ - α₂) * t) * Real.exp (-α₂ * t) := by rw [he]; ring
    _ ≤ (B * Real.exp (-(α₁ - α₂) * Y₀)) * Real.exp (-α₂ * t) := by gcongr

private lemma quad_forcing_exp_bound {z : ℝ → Fin 2 → ℝ} {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {Y₀ δ K r C : ℝ} (hK : 0 ≤ K) (η : Fin 2 → ℝ)
    (hGbound : ∀ u, ‖u‖ ≤ δ → ‖G u‖ ≤ K * ‖u‖ ^ 2)
    (hz_small : ∀ t ≥ Y₀, ‖z t‖ ≤ δ) (hzb : ∀ t ≥ Y₀, ‖z t‖ ≤ C * Real.exp (-r * t)) :
    ∀ t ≥ Y₀, |dotProduct η (G (z t))| ≤
      ((|η 0| + |η 1|) * K * C ^ 2) * Real.exp (-(2 * r) * t) := fun t ht ↦ by
  have hsq : (C * Real.exp (-r * t)) ^ 2 = C ^ 2 * Real.exp (-(2 * r) * t) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hGz : ‖G (z t)‖ ≤ K * (C ^ 2 * Real.exp (-(2 * r) * t)) :=
    hsq ▸ (hGbound (z t) (hz_small t ht)).trans (by gcongr; exact hzb t ht)
  calc |dotProduct η (G (z t))| ≤ (|η 0| + |η 1|) * ‖G (z t)‖ := abs_dotProduct_le η (G (z t))
    _ ≤ (|η 0| + |η 1|) * (K * (C ^ 2 * Real.exp (-(2 * r) * t))) := by gcongr
    _ = ((|η 0| + |η 1|) * K * C ^ 2) * Real.exp (-(2 * r) * t) := by ring

/-- **Derivative decay** for a decaying `C²` solution of a superlinearly perturbed `2 × 2`
second-order system `z'' = A z + G(z)` on `[y₀, ∞)`. -/
theorem tendsto_deriv_zero_of_second_order_perturbed
    {A : Matrix (Fin 2) (Fin 2) ℝ} {z z' : ℝ → Fin 2 → ℝ}
    {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : ℝ}
    (hz : ∀ x ≥ y₀, HasDerivAt z (z' x) x)
    (hz' : ∀ x ≥ y₀, HasDerivAt z' (A.mulVec (z x) + G (z x)) x)
    (hz_lim : Tendsto z atTop (𝓝 0))
    (hG : ∃ δ > 0, ∃ K ≥ 0, ∀ u, ‖u‖ ≤ δ → ‖G u‖ ≤ K * ‖u‖ ^ 2) :
    Tendsto z' atTop (𝓝 0) := by
  obtain ⟨δ, hδ, K, hK, hGbound⟩ := hG
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp hz_lim δ hδ
  let MA := max (|A 0 0| + |A 0 1|) (|A 1 0| + |A 1 1|)
  refine tendsto_deriv_zero_of_tendsto_zero_of_bounded_second_deriv (y₀ := max y₀ X)
    (M := MA * δ + K * δ ^ 2) (by positivity)
    (fun x hx ↦ hz x ((le_max_left y₀ X).trans hx))
    (fun x hx ↦ hz' x ((le_max_left y₀ X).trans hx)) (fun x hx ↦ ?_) hz_lim
  have hzx : ‖z x‖ ≤ δ := by
    have := hX x ((le_max_right y₀ X).trans hx); rw [dist_zero_right] at this; exact this.le
  calc ‖A.mulVec (z x) + G (z x)‖ ≤ MA * ‖z x‖ + K * ‖z x‖ ^ 2 :=
        (norm_add_le _ _).trans (add_le_add (norm_mulVec_le A (z x)) (hGbound (z x) hzx))
    _ ≤ MA * δ + K * δ ^ 2 := by gcongr

/-- **Sub-critical exponential decay** for a decaying `C²` solution of a superlinearly perturbed
positive-split `2 × 2` second-order hyperbolic system: for every `0 < ρ < √lam₁`, both `z` and `z'`
decay like `O(exp (-ρ * x))` on `[y₀, ∞)`. -/
theorem exists_exp_decay_of_isPosSplitFinTwo_perturbed
    {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ} {ξ₁ ξ₂ η₁ η₂ : Fin 2 → ℝ}
    {z z' : ℝ → Fin 2 → ℝ} {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ ρ : ℝ}
    (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < Real.sqrt lam₁)
    (hz : ∀ x ≥ y₀, HasDerivAt z (z' x) x)
    (hz' : ∀ x ≥ y₀, HasDerivAt z' (A.mulVec (z x) + G (z x)) x)
    (hz_lim : Tendsto z atTop (𝓝 0))
    (hG : ∃ δ > 0, ∃ K ≥ 0, ∀ u, ‖u‖ ≤ δ → ‖G u‖ ≤ K * ‖u‖ ^ 2) :
    ∃ C > 0, ∀ x ≥ y₀, ‖z x‖ + ‖z' x‖ ≤ C * Real.exp (-ρ * x) := by
  obtain ⟨δ, hδ, K, hK, hGbound⟩ := hG
  obtain ⟨_, _, c₂, hc₂, hnorm⟩ := hA.exists_norm_equiv
  have hρ_sq_lt : ρ ^ 2 < lam₁ := by
    have := Real.sq_sqrt hA.lam₁_pos.le; nlinarith [Real.sqrt_nonneg lam₁]
  let ε : ℝ := (lam₁ - ρ ^ 2) / 2
  let Cη : ℝ := max (|η₁ 0| + |η₁ 1|) (|η₂ 0| + |η₂ 1|) + 1
  let δ' : ℝ := min δ (ε / (2 * Cη * (K + 1) * c₂))
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨X, hX⟩ := Metric.tendsto_atTop.mp hz_lim δ' (lt_min hδ (by positivity))
  let Y := max y₀ X; have hy₀Y : y₀ ≤ Y := le_max_left y₀ X
  let w₁ : ℝ → ℝ := fun x ↦ dotProduct η₁ (z x); let w₂ : ℝ → ℝ := fun x ↦ dotProduct η₂ (z x)
  have hg_small : ∀ (η : Fin 2 → ℝ), |η 0| + |η 1| ≤ Cη →
      ∀ x ≥ Y, |dotProduct η (G (z x))| ≤ ε * max |w₁ x| |w₂ x| := fun η hη x hx ↦ by
    have hzx_lt : ‖z x‖ < δ' := by
      simpa [dist_zero_right] using hX x ((le_max_right y₀ X).trans hx)
    have hz_w : ‖z x‖ ≤ 2 * c₂ * max |w₁ x| |w₂ x| := by
      nlinarith [(hnorm (z x)).2, hc₂, le_max_left |w₁ x| |w₂ x|, le_max_right |w₁ x| |w₂ x|]
    have hprod : Cη * K * ‖z x‖ * (2 * c₂) ≤ ε := by
      have := (le_div_iff₀' (by positivity)).mp (hzx_lt.le.trans (min_le_right _ _))
      nlinarith [show 0 ≤ 2 * Cη * c₂ * ‖z x‖ by positivity]
    have hGz := hGbound (z x) (hzx_lt.le.trans (min_le_left _ _))
    have hdot := abs_dotProduct_le η (G (z x))
    have h1 : |dotProduct η (G (z x))| ≤ (Cη * K * ‖z x‖) * ‖z x‖ := by
      nlinarith [norm_nonneg (z x), norm_nonneg (G (z x)), show 0 ≤ Cη by positivity]
    nlinarith [show 0 ≤ Cη * K * ‖z x‖ by positivity, show 0 ≤ max |w₁ x| |w₂ x| by positivity]
  have hmax := coupled_max_principle_decay (w₁ := w₁) (w₁' := fun x ↦ dotProduct η₁ (z' x))
    (g₁ := fun x ↦ dotProduct η₁ (G (z x))) (w₂ := w₂) (w₂' := fun x ↦ dotProduct η₂ (z' x))
    (g₂ := fun x ↦ dotProduct η₂ (G (z x))) (lam₁ := lam₁) (lam₂ := lam₂) (ε := ε) (ρ := ρ) (Y := Y)
    hρ_pos (by dsimp [ε]; linarith) hA.lam₁_lt_lam₂.le
    (fun x hx ↦ hasDerivAt_dotProduct η₁ (hz x (hy₀Y.trans hx)))
    (fun x hx ↦ hasDerivAt_modal_second hA.dotProduct_mulVec_left₁ (hz' x (hy₀Y.trans hx)))
    (fun x hx ↦ hasDerivAt_dotProduct η₂ (hz x (hy₀Y.trans hx)))
    (fun x hx ↦ hasDerivAt_modal_second hA.dotProduct_mulVec_left₂ (hz' x (hy₀Y.trans hx)))
    (hg_small η₁ (by dsimp [Cη]; linarith [le_max_left (|η₁ 0| + |η₁ 1|) (|η₂ 0| + |η₂ 1|)]))
    (hg_small η₂ (by dsimp [Cη]; linarith [le_max_right (|η₁ 0| + |η₁ 1|) (|η₂ 0| + |η₂ 1|)]))
    (tendsto_dotProduct_zero η₁ hz_lim) (tendsto_dotProduct_zero η₂ hz_lim)
  let Cz : ℝ := 2 * c₂ * (max |w₁ Y| |w₂ Y| + 1) * Real.exp (ρ * Y)
  have hz_tail : ∀ x ≥ Y, ‖z x‖ ≤ Cz * Real.exp (-ρ * x) := fun x hx ↦ by
    have h3 : Real.exp (-ρ * (x - Y)) = Real.exp (ρ * Y) * Real.exp (-ρ * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 := hmax x hx; rw [h3] at h5; dsimp [Cz]
    nlinarith [(hnorm (z x)).2, hc₂, le_max_left |w₁ x| |w₂ x|, le_max_right |w₁ x| |w₂ x|,
      show 0 ≤ Real.exp (ρ * Y) * Real.exp (-ρ * x) by positivity]
  let MA := max (|A 0 0| + |A 0 1|) (|A 1 0| + |A 1 1|)
  have hz'_tail := exp_deriv_bound_of_exp_bound (f := z) (f' := z')
    (f'' := fun t ↦ A.mulVec (z t) + G (z t)) (y₀ := Y) (α := ρ) (Cf := Cz)
    (Cf'' := (MA + K * δ) * Cz) hρ_pos (by positivity) (by positivity)
    (fun t ht ↦ hz t (hy₀Y.trans ht)) (fun t ht ↦ hz' t (hy₀Y.trans ht)) hz_tail (fun t ht ↦ by
      have hzt_δ : ‖z t‖ ≤ δ := by
        have := hX t ((le_max_right y₀ X).trans ht)
        rw [dist_zero_right] at this; exact this.le.trans (min_le_left _ _)
      have := norm_linear_add_quad_le A hK hzt_δ hGbound
      nlinarith [hz_tail t ht, show 0 ≤ MA + K * δ by positivity])
  obtain ⟨Chead, hChead⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Continuous.continuousOn (f := fun x ↦ Real.exp (ρ * x)) (by fun_prop)).fun_mul
      ((show ContinuousOn z (Icc y₀ Y) from
          fun x hx ↦ (hz x hx.1).continuousAt.continuousWithinAt).norm.fun_add
        (show ContinuousOn z' (Icc y₀ Y) from
          fun x hx ↦ (hz' x hx.1).continuousAt.continuousWithinAt).norm))
  let C : ℝ := max (max Chead 0 + 1) (Cz + (2 * Cz + (MA + K * δ) * Cz))
  refine ⟨C, lt_max_of_lt_left (by positivity), fun x hx ↦ ?_⟩
  rcases le_or_gt x Y with hxY | hxY
  · have hb : Real.exp (ρ * x) * (‖z x‖ + ‖z' x‖) ≤ C := by
      have h1 := hChead x ⟨hx, hxY⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
      exact h1.trans ((by linarith [le_max_left Chead 0] : Chead ≤ max Chead 0 + 1).trans
        (le_max_left _ _))
    calc ‖z x‖ + ‖z' x‖ = Real.exp (-ρ * x) * (Real.exp (ρ * x) * (‖z x‖ + ‖z' x‖)) := by
          rw [← mul_assoc, mul_comm (Real.exp (-ρ * x)), exp_mul_exp_neg_mul, one_mul]
      _ ≤ C * Real.exp (-ρ * x) := by rw [mul_comm C]; gcongr
  · nlinarith [le_max_right (max Chead 0 + 1) (Cz + (2 * Cz + (MA + K * δ) * Cz)),
      hz_tail x hxY.le, hz'_tail x hxY.le, Real.exp_pos (-ρ * x)]

private lemma eq_zero_on_Icc_of_eq_zero_at_right
    {A : Matrix (Fin 2) (Fin 2) ℝ} {z z' : ℝ → Fin 2 → ℝ}
    {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ Y δ K : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hy₀Y : y₀ ≤ Y)
    (hz : ∀ x ≥ y₀, HasDerivAt z (z' x) x)
    (hz' : ∀ x ≥ y₀, HasDerivAt z' (A.mulVec (z x) + G (z x)) x)
    (hGbound : ∀ u, ‖u‖ ≤ δ → ‖G u‖ ≤ K * ‖u‖ ^ 2) (hY : z Y = 0 ∧ z' Y = 0) :
    ∀ x ∈ Icc y₀ Y, z x = 0 ∧ z' x = 0 := by
  let S : Set ℝ := {t ∈ Icc y₀ Y | ∀ s ∈ Icc t Y, z s = 0 ∧ z' s = 0}
  have hYS : Y ∈ S := ⟨⟨hy₀Y, le_rfl⟩, fun s hs ↦ le_antisymm hs.2 hs.1 ▸ hY⟩
  have hS_bdd : BddBelow S := ⟨y₀, fun t ht ↦ ht.1.1⟩
  let t₀ := sInf S
  have ht₀_ge : y₀ ≤ t₀ := le_csInf ⟨Y, hYS⟩ fun t ht ↦ ht.1.1
  have ht₀_le : t₀ ≤ Y := csInf_le hS_bdd hYS
  have ht₀_Ioc : ∀ s ∈ Ioc t₀ Y, z s = 0 ∧ z' s = 0 := fun s hs ↦ by
    obtain ⟨t, htS, hts⟩ := exists_lt_of_csInf_lt ⟨Y, hYS⟩ hs.1; exact htS.2 s ⟨hts.le, hs.2⟩
  have ht₀_zero : z t₀ = 0 ∧ z' t₀ = 0 := by
    rcases eq_or_lt_of_le ht₀_le with h | hlt
    · exact h ▸ hY
    · exact ⟨tendsto_nhds_unique ((hz t₀ ht₀_ge).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hlt] with s hs; exact (ht₀_Ioc s ⟨hs.1, hs.2.le⟩).1.symm)),
        tendsto_nhds_unique ((hz' t₀ ht₀_ge).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT hlt] with s hs; exact (ht₀_Ioc s ⟨hs.1, hs.2.le⟩).2.symm))⟩
  have ht₀_eq : t₀ = y₀ := by
    by_contra hne
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp (hz t₀ ht₀_ge).continuousAt δ hδ
    let a : ℝ := max y₀ (t₀ - r / 2)
    have ha_lt : a < t₀ := max_lt (lt_of_le_of_ne ht₀_ge (Ne.symm hne)) (by linarith)
    have ha_ge : y₀ ≤ a := le_max_left _ _
    let MA := max (|A 0 0| + |A 0 1|) (|A 1 0| + |A 1 1|)
    let L : ℝ := 1 + MA + K * δ
    have hvanish : ∀ s ∈ Icc a t₀, (z s, z' s) = (0, 0) :=
      TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (K := L)
        (f := fun s ↦ (z s, z' s)) (f' := fun s ↦ (z' s, A.mulVec (z s) + G (z s)))
        (a := a) (b := t₀) (c := t₀)
        (fun s hs ↦ ((hz s (ha_ge.trans hs.1)).prodMk (hz' s (ha_ge.trans hs.1))).hasDerivWithinAt)
        (fun s hs ↦ by
          have hzs_δ : ‖z s‖ ≤ δ := by
            have h := hr_ball (by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
              linarith [(le_max_right y₀ (t₀ - r / 2)).trans hs.1])
            rw [ht₀_zero.1, dist_zero_right] at h; exact h.le
          rw [Prod.norm_def, Prod.norm_def]
          have h1 := norm_linear_add_quad_le A hK hzs_δ hGbound
          refine max_le ?_ ?_ <;> dsimp [L] <;>
            nlinarith [le_max_left ‖z s‖ ‖z' s‖, le_max_right ‖z s‖ ‖z' s‖, norm_nonneg (z s),
              norm_nonneg (z' s), show 0 ≤ MA by positivity, mul_nonneg hK hδ.le])
        ⟨ha_lt.le, le_rfl⟩ (Prod.ext ht₀_zero.1 ht₀_zero.2)
    have haS : a ∈ S := ⟨⟨ha_ge, ha_lt.le.trans ht₀_le⟩, fun s hs ↦ by
      rcases le_or_gt s t₀ with hst₀ | hst₀
      · have h := hvanish s ⟨hs.1, hst₀⟩; exact ⟨congr_arg Prod.fst h, congr_arg Prod.snd h⟩
      · exact ht₀_Ioc s ⟨hst₀, hs.2⟩⟩
    exact absurd (csInf_le hS_bdd haS) (not_le_of_gt ha_lt)
  intro x hx; rcases eq_or_lt_of_le hx.1 with rfl | hlt
  · exact ht₀_eq ▸ ht₀_zero
  · exact ht₀_Ioc x ⟨by rwa [ht₀_eq], hx.2⟩

private lemma mode_exp_vanish_of_faster_decay {w w' g : ℝ → ℝ} {Y₀ lam β α Cw Bg : ℝ}
    (hlam : 0 < lam) (hα : 0 < α) (hβα : β < α) (hCw : 0 ≤ Cw) (hBg : 0 ≤ Bg)
    (hw : ∀ x ≥ Y₀, HasDerivAt w (w' x) x) (hw' : ∀ x ≥ Y₀, HasDerivAt w' (lam * w x + g x) x)
    (hwb : ∀ x ≥ Y₀, |w x| ≤ Cw * Real.exp (-α * x))
    (hgb : ∀ x ≥ Y₀, |g x| ≤ Bg * Real.exp (-α * x)) :
    Tendsto (fun x ↦ Real.exp (β * x) * w x) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ Real.exp (β * x) * w' x) atTop (𝓝 0) := by
  have hdec : Tendsto (fun x ↦ Real.exp ((β - α) * x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hβα) tendsto_id)
  have hw'_b := exp_deriv_bound_of_exp_bound (f := w) (f' := w')
    (f'' := fun t ↦ lam * w t + g t) (y₀ := Y₀) (α := α) (Cf := Cw) (Cf'' := lam * Cw + Bg)
    hα hCw (by positivity) hw hw' (fun x hx ↦ by rw [Real.norm_eq_abs]; exact hwb x hx)
    (fun x hx ↦ by
      rw [Real.norm_eq_abs]
      calc |lam * w x + g x| ≤ lam * |w x| + |g x| := by
            refine (abs_add_le _ _).trans_eq ?_; rw [abs_mul, abs_of_pos hlam]
        _ ≤ (lam * Cw + Bg) * Real.exp (-α * x) := by
            linarith [mul_le_mul_of_nonneg_left (hwb x hx) hlam.le, hgb x hx])
  have hsq : ∀ (f : ℝ → ℝ) (Cf : ℝ), (∀ x ≥ Y₀, |f x| ≤ Cf * Real.exp (-α * x)) →
      Tendsto (fun x ↦ Real.exp (β * x) * f x) atTop (𝓝 0) := fun f Cf hfb ↦ by
    refine squeeze_zero_norm' (a := fun x ↦ Cf * Real.exp ((β - α) * x)) ?_
      (by simpa using hdec.const_mul Cf)
    filter_upwards [eventually_ge_atTop Y₀] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact exp_mul_abs_le_exp_sub (hfb x hx)
  exact ⟨hsq w Cw hwb, hsq w' (2 * Cw + (lam * Cw + Bg))
    (fun x hx ↦ by rw [← Real.norm_eq_abs]; exact hw'_b x hx)⟩

private lemma tendsto_smul_of_modal_limits
    {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ} {ξ₁ ξ₂ η₁ η₂ : Fin 2 → ℝ}
    (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) {f : ℝ → Fin 2 → ℝ} {μ a₁ a₂ : ℝ}
    (h1 : Tendsto (fun x ↦ Real.exp (μ * x) * dotProduct η₁ (f x)) atTop (𝓝 a₁))
    (h2 : Tendsto (fun x ↦ Real.exp (μ * x) * dotProduct η₂ (f x)) atTop (𝓝 a₂)) :
    Tendsto (fun x ↦ Real.exp (μ * x) • f x) atTop (𝓝 (a₁ • ξ₁ + a₂ • ξ₂)) := by
  refine ((h1.smul_const ξ₁).add (h2.smul_const ξ₂)).congr fun x ↦ ?_
  conv_rhs => rw [hA.eq_smul_add_smul (f x)]
  rw [smul_add, smul_smul, smul_smul]

private lemma eq_zero_of_both_modal_limits_zero
    {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ} {ξ₁ ξ₂ η₁ η₂ : Fin 2 → ℝ}
    {z z' : ℝ → Fin 2 → ℝ} {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ Y₀ δ K c₂ : ℝ}
    (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hy₀Y₀ : y₀ ≤ Y₀) (hc₂ : 0 < c₂)
    (hnorm₂ : ∀ v, ‖v‖ ≤ c₂ * (|dotProduct η₁ v| + |dotProduct η₂ v|))
    (hz : ∀ x ≥ y₀, HasDerivAt z (z' x) x)
    (hz' : ∀ x ≥ y₀, HasDerivAt z' (A.mulVec (z x) + G (z x)) x)
    (hGz_cont : ContinuousOn (fun x ↦ G (z x)) (Ici y₀))
    (hz_lim : Tendsto z atTop (𝓝 0)) (hz'_lim : Tendsto z' atTop (𝓝 0))
    (hGbound : ∀ u, ‖u‖ ≤ δ → ‖G u‖ ≤ K * ‖u‖ ^ 2) (hz_small : ∀ t ≥ Y₀, ‖z t‖ ≤ δ)
    (hw₁_zero : Tendsto (fun x ↦ Real.exp (Real.sqrt lam₁ * x) * dotProduct η₁ (z x)) atTop (𝓝 0))
    (hw₁_fast : Tendsto (fun x ↦ Real.exp (Real.sqrt lam₂ * x) * dotProduct η₁ (z x)) atTop (𝓝 0))
    (hw₂_zero : Tendsto (fun x ↦ Real.exp (Real.sqrt lam₂ * x) * dotProduct η₂ (z x)) atTop (𝓝 0)) :
    ∀ x ≥ y₀, z x = 0 := by
  set μ₁ := Real.sqrt lam₁; set μ₂ := Real.sqrt lam₂
  have hμ₁_pos : 0 < μ₁ := Real.sqrt_pos.mpr hA.lam₁_pos
  have hμ₁_lt : μ₁ < μ₂ := Real.sqrt_lt_sqrt hA.lam₁_pos.le hA.lam₁_lt_lam₂
  have hμ₂_pos : 0 < μ₂ := hμ₁_pos.trans hμ₁_lt
  have hS_lim : Tendsto (fun x ↦ Real.exp (μ₂ * x) * ‖z x‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun x ↦ by
      calc Real.exp (μ₂ * x) * ‖z x‖
          ≤ Real.exp (μ₂ * x) * (c₂ * (|dotProduct η₁ (z x)| + |dotProduct η₂ (z x)|)) := by
            gcongr; exact hnorm₂ (z x)
        _ = c₂ * (|Real.exp (μ₂ * x) * dotProduct η₁ (z x)| +
              |Real.exp (μ₂ * x) * dotProduct η₂ (z x)|) := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]; ring)
      (by simpa using (hw₁_fast.abs.add hw₂_zero.abs).const_mul c₂)
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hS_lim 1 zero_lt_one
  let Y₁ := max Y₀ X₁
  let C_tail : ℝ := c₂ * ((2 * μ₂ / (μ₁ * ((2 * μ₂) ^ 2 - μ₁ ^ 2))) * (|η₁ 0| + |η₁ 1|) +
    (2 * μ₂ / (μ₂ * ((2 * μ₂) ^ 2 - μ₂ ^ 2))) * (|η₂ 0| + |η₂ 1|)) * K
  have hC_tail_nn : 0 ≤ C_tail := by
    have : 0 < (2 * μ₂) ^ 2 - μ₁ ^ 2 := by nlinarith
    have : 0 < (2 * μ₂) ^ 2 - μ₂ ^ 2 := by nlinarith
    positivity
  obtain ⟨Y₂, hY₂⟩ := Metric.tendsto_atTop.mp (by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ₂_pos) tendsto_id)).const_mul C_tail)
    1 zero_lt_one
  let Y := max Y₁ Y₂
  have hY₀Y : Y₀ ≤ Y := (le_max_left Y₀ X₁).trans (le_max_left Y₁ Y₂)
  have hy₀Y : y₀ ≤ Y := hy₀Y₀.trans hY₀Y
  have hcontr : C_tail * Real.exp (-μ₂ * Y) < 1 := by
    have := hY₂ Y (le_max_right Y₁ Y₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    simpa [neg_mul] using this
  have hzero_tail : ∀ x ≥ Y, z x = 0 := by
    by_contra hnot; push Not at hnot; obtain ⟨x₁, hx₁, hzx₁⟩ := hnot
    let S : ℝ → ℝ := fun t ↦ Real.exp (μ₂ * t) * ‖z t‖
    have hSx₁_pos : 0 < S x₁ := mul_pos (Real.exp_pos _) (norm_pos_iff.mpr hzx₁)
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hS_lim (S x₁) hSx₁_pos
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (hx₁.trans (le_max_left x₁ R)))
      ((Continuous.continuousOn (f := fun t ↦ Real.exp (μ₂ * t)) (by fun_prop)).fun_mul
        (show ContinuousOn z (Icc Y (max x₁ R)) from
          fun t ht ↦ (hz t (hy₀Y.trans ht.1)).continuousAt.continuousWithinAt).norm)
    set M := S x₀
    have hM_pos : 0 < M := hSx₁_pos.trans_le (hx₀_max ⟨hx₁, le_max_left x₁ R⟩)
    have hM_le_one : M ≤ 1 := by
      have := hX₁ x₀ ((le_max_right Y₀ X₁).trans ((le_max_left Y₁ Y₂).trans hx₀_mem.1))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this.le
    have hz_M : ∀ t ≥ Y, ‖z t‖ ≤ M * Real.exp (-μ₂ * t) := fun t ht ↦ by
      have hSt : S t ≤ M := by
        rcases le_or_gt t (max x₁ R) with htB | htB
        · exact hx₀_max ⟨ht, htB⟩
        · have := hR t ((le_max_right x₁ R).trans htB.le)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
          exact this.le.trans (hx₀_max ⟨hx₁, le_max_left x₁ R⟩)
      calc ‖z t‖ = Real.exp (-μ₂ * t) * S t := by
            dsimp [S]; rw [← mul_assoc, mul_comm (Real.exp (-μ₂ * t)), exp_mul_exp_neg_mul, one_mul]
        _ ≤ M * Real.exp (-μ₂ * t) := by rw [mul_comm M]; gcongr
    have hw₁_x₀ := abs_le_exp_of_zero_limit_of_exp_bound (y₀ := Y) hA.lam₁_pos
      (by linarith : μ₁ < 2 * μ₂) (fun t ht ↦ hasDerivAt_dotProduct η₁ (hz t (hy₀Y.trans ht)))
      (fun t ht ↦ hasDerivAt_modal_second hA.dotProduct_mulVec_left₁ (hz' t (hy₀Y.trans ht)))
      (continuousOn_dotProduct η₁ (hGz_cont.mono (Ici_subset_Ici.mpr hy₀Y)))
      (tendsto_dotProduct_zero η₁ hz_lim) (tendsto_dotProduct_zero η₁ hz'_lim)
      (quad_forcing_exp_bound hK η₁ hGbound (fun t ht ↦ hz_small t (hY₀Y.trans ht)) hz_M)
      hw₁_zero x₀ hx₀_mem.1
    have hw₂_x₀ := abs_le_exp_of_zero_limit_of_exp_bound (y₀ := Y) hA.lam₂_pos
      (by linarith : μ₂ < 2 * μ₂) (fun t ht ↦ hasDerivAt_dotProduct η₂ (hz t (hy₀Y.trans ht)))
      (fun t ht ↦ hasDerivAt_modal_second hA.dotProduct_mulVec_left₂ (hz' t (hy₀Y.trans ht)))
      (continuousOn_dotProduct η₂ (hGz_cont.mono (Ici_subset_Ici.mpr hy₀Y)))
      (tendsto_dotProduct_zero η₂ hz_lim) (tendsto_dotProduct_zero η₂ hz'_lim)
      (quad_forcing_exp_bound hK η₂ hGbound (fun t ht ↦ hz_small t (hY₀Y.trans ht)) hz_M)
      hw₂_zero x₀ hx₀_mem.1
    have hz_x₀ : ‖z x₀‖ ≤ C_tail * M ^ 2 * Real.exp (-(2 * μ₂) * x₀) := by
      have := add_le_add hw₁_x₀ hw₂_x₀; have := hnorm₂ (z x₀); dsimp [C_tail]; nlinarith [hc₂]
    have hM_le : M ≤ C_tail * Real.exp (-μ₂ * Y) * M := by
      calc M = Real.exp (μ₂ * x₀) * ‖z x₀‖ := rfl
        _ ≤ Real.exp (μ₂ * x₀) * (C_tail * M ^ 2 * Real.exp (-(2 * μ₂) * x₀)) := by gcongr
        _ = C_tail * M ^ 2 * Real.exp (-μ₂ * x₀) := by
            have he : Real.exp (μ₂ * x₀) * Real.exp (-(2 * μ₂) * x₀) = Real.exp (-μ₂ * x₀) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [← he]; ring
        _ ≤ C_tail * M ^ 2 * Real.exp (-μ₂ * Y) := by
            have := Real.exp_le_exp.mpr (by nlinarith [hx₀_mem.1, hμ₂_pos] : -μ₂ * x₀ ≤ -μ₂ * Y)
            gcongr
        _ ≤ C_tail * (1 * M) * Real.exp (-μ₂ * Y) := by
            gcongr; rw [sq]; exact mul_le_mul_of_nonneg_right hM_le_one hM_pos.le
        _ = C_tail * Real.exp (-μ₂ * Y) * M := by ring
    nlinarith
  have hz'Y : z' Y = 0 :=
    (((hz Y hy₀Y).hasDerivWithinAt (s := Ici Y)).derivWithin
        (uniqueDiffOn_Ici Y Y self_mem_Ici)).symm.trans
      (((hasDerivWithinAt_const Y (Ici Y) (0 : Fin 2 → ℝ)).congr
        (fun t ht ↦ hzero_tail t ht) (hzero_tail Y le_rfl)).derivWithin
          (uniqueDiffOn_Ici Y Y self_mem_Ici))
  have hhead := eq_zero_on_Icc_of_eq_zero_at_right hδ hK hy₀Y hz hz' hGbound
    ⟨hzero_tail Y le_rfl, hz'Y⟩
  intro x hx; rcases le_or_gt x Y with hxY | hxY
  · exact (hhead x ⟨hx, hxY⟩).1
  · exact hzero_tail x hxY.le

/-- **Exact zero / slow-mode / fast-mode exponential trichotomy** for decaying `C²` solutions of a
superlinearly perturbed positive-split `2 × 2` second-order hyperbolic system `z'' = A z + G(z)` on
`[y₀, ∞)`. Every decaying solution either vanishes identically on `[y₀, ∞)`, decays asymptotically
along the slow eigenvector `ξ₁` at rate `√lam₁`, or decays asymptotically along the fast
eigenvector `ξ₂` at rate `√lam₂` (with matching asymptotic velocity). -/
theorem second_order_isPosSplitFinTwo_trichotomy
    {A : Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ : ℝ} {ξ₁ ξ₂ η₁ η₂ : Fin 2 → ℝ}
    {z z' : ℝ → Fin 2 → ℝ} {G : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {y₀ : ℝ}
    (hA : IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂)
    (hz : ∀ x ≥ y₀, HasDerivAt z (z' x) x)
    (hz' : ∀ x ≥ y₀, HasDerivAt z' (A.mulVec (z x) + G (z x)) x)
    (hGz_cont : ContinuousOn (fun x ↦ G (z x)) (Ici y₀))
    (hz_lim : Tendsto z atTop (𝓝 0))
    (hG : ∃ δ > 0, ∃ K ≥ 0, ∀ u, ‖u‖ ≤ δ → ‖G u‖ ≤ K * ‖u‖ ^ 2) :
    (∀ x ≥ y₀, z x = 0) ∨
      (∃ c : ℝ, c ≠ 0 ∧
        Tendsto (fun x ↦ Real.exp (Real.sqrt lam₁ * x) • z x) atTop (𝓝 (c • ξ₁)) ∧
        Tendsto (fun x ↦ Real.exp (Real.sqrt lam₁ * x) • z' x) atTop
          (𝓝 ((-Real.sqrt lam₁ * c) • ξ₁))) ∨
      (∃ c : ℝ, c ≠ 0 ∧
        Tendsto (fun x ↦ Real.exp (Real.sqrt lam₂ * x) • z x) atTop (𝓝 (c • ξ₂)) ∧
        Tendsto (fun x ↦ Real.exp (Real.sqrt lam₂ * x) • z' x) atTop
          (𝓝 ((-Real.sqrt lam₂ * c) • ξ₂))) := by
  obtain ⟨δ, hδ, K, hK, hGbound⟩ := hG
  obtain ⟨_, _, c₂, hc₂, hnorm⟩ := hA.exists_norm_equiv
  set μ₁ := Real.sqrt lam₁; set μ₂ := Real.sqrt lam₂
  have hμ₁_pos : 0 < μ₁ := Real.sqrt_pos.mpr hA.lam₁_pos
  have hμ₁_lt_μ₂ : μ₁ < μ₂ := Real.sqrt_lt_sqrt hA.lam₁_pos.le hA.lam₁_lt_lam₂
  have hμ₂_pos : 0 < μ₂ := hμ₁_pos.trans hμ₁_lt_μ₂
  have hz'_lim := tendsto_deriv_zero_of_second_order_perturbed hz hz' hz_lim ⟨δ, hδ, K, hK, hGbound⟩
  obtain ⟨X₀, hX₀⟩ := Metric.tendsto_atTop.mp hz_lim δ hδ
  let Y₀ := max y₀ X₀; have hy₀Y₀ : y₀ ≤ Y₀ := le_max_left y₀ X₀
  have hz_small : ∀ t ≥ Y₀, ‖z t‖ ≤ δ := fun t ht ↦ by
    have := hX₀ t ((le_max_right y₀ X₀).trans ht); rw [dist_zero_right] at this; exact this.le
  let w₁ : ℝ → ℝ := fun x ↦ dotProduct η₁ (z x); let w₂ : ℝ → ℝ := fun x ↦ dotProduct η₂ (z x)
  let w₁' : ℝ → ℝ := fun x ↦ dotProduct η₁ (z' x); let w₂' : ℝ → ℝ := fun x ↦ dotProduct η₂ (z' x)
  let g₁ : ℝ → ℝ := fun x ↦ dotProduct η₁ (G (z x))
  let g₂ : ℝ → ℝ := fun x ↦ dotProduct η₂ (G (z x))
  have hw₁ : ∀ x ≥ Y₀, HasDerivAt w₁ (w₁' x) x := fun x hx ↦
    hasDerivAt_dotProduct η₁ (hz x (hy₀Y₀.trans hx))
  have hw₂ : ∀ x ≥ Y₀, HasDerivAt w₂ (w₂' x) x := fun x hx ↦
    hasDerivAt_dotProduct η₂ (hz x (hy₀Y₀.trans hx))
  have hw₁' : ∀ x ≥ Y₀, HasDerivAt w₁' (lam₁ * w₁ x + g₁ x) x := fun x hx ↦
    hasDerivAt_modal_second hA.dotProduct_mulVec_left₁ (hz' x (hy₀Y₀.trans hx))
  have hw₂' : ∀ x ≥ Y₀, HasDerivAt w₂' (lam₂ * w₂ x + g₂ x) x := fun x hx ↦
    hasDerivAt_modal_second hA.dotProduct_mulVec_left₂ (hz' x (hy₀Y₀.trans hx))
  have hg₁_cont := continuousOn_dotProduct η₁ (hGz_cont.mono (Ici_subset_Ici.mpr hy₀Y₀))
  have hg₂_cont := continuousOn_dotProduct η₂ (hGz_cont.mono (Ici_subset_Ici.mpr hy₀Y₀))
  have hw₁_lim := tendsto_dotProduct_zero η₁ hz_lim
  have hw₂_lim := tendsto_dotProduct_zero η₂ hz_lim
  have hw₁'_lim := tendsto_dotProduct_zero η₁ hz'_lim
  have hw₂'_lim := tendsto_dotProduct_zero η₂ hz'_lim
  obtain ⟨C₀, hC₀_pos, hdec₀⟩ := exists_exp_decay_of_isPosSplitFinTwo_perturbed hA
    (ρ := (3 / 4) * μ₁) (by positivity) (by linarith) hz hz' hz_lim ⟨δ, hδ, K, hK, hGbound⟩
  have hz_r₀ : ∀ t ≥ Y₀, ‖z t‖ ≤ C₀ * Real.exp (-((3 / 4) * μ₁) * t) := fun t ht ↦ by
    linarith [hdec₀ t (hy₀Y₀.trans ht), norm_nonneg (z' t)]
  have hg₁_r₀ := quad_forcing_exp_bound hK η₁ hGbound hz_small hz_r₀
  have hg₂_r₀ := quad_forcing_exp_bound hK η₂ hGbound hz_small hz_r₀
  have hasymp₁ := tendsto_exp_mul_of_second_order_scalar_perturbation hA.lam₁_pos hw₁ hw₁' hg₁_cont
    hw₁_lim hw₁'_lim (integrableOn_exp_mul_abs_of_exp_bound hg₁_cont (α := 2 * ((3 / 4) * μ₁))
      (by linarith) hg₁_r₀)
  set c₁_star := -(2 * μ₁)⁻¹ * (Real.exp (μ₁ * Y₀) * (w₁' Y₀ - μ₁ * w₁ Y₀) +
    ∫ t in Ioi Y₀, Real.exp (μ₁ * t) * g₁ t)
  by_cases hc₁_ne : c₁_star ≠ 0
  · let α₂ : ℝ := min (2 * ((3 / 4) * μ₁)) ((μ₁ + μ₂) / 2)
    have hα₂_gt : μ₁ < α₂ := lt_min (by linarith) (by linarith)
    have hα₂_lt : α₂ < μ₂ := (min_le_right _ _).trans_lt (by linarith)
    have hg₂_α₂ := exp_bound_downgrade (α₂ := α₂) (min_le_left _ _) (by positivity) hg₂_r₀
    obtain ⟨Cw₂, hCw₂_pos, hw₂_α₂⟩ := exists_abs_le_exp_of_exp_bound_lt hA.lam₂_pos
      (hμ₁_pos.trans hα₂_gt) hα₂_lt (by positivity) hw₂ hw₂' hg₂_cont hw₂_lim hw₂'_lim hg₂_α₂
    have hw₂_van := mode_exp_vanish_of_faster_decay hA.lam₂_pos (hμ₁_pos.trans hα₂_gt) hα₂_gt
      hCw₂_pos.le (by positivity) hw₂ hw₂' hw₂_α₂ hg₂_α₂
    exact Or.inr <| Or.inl ⟨c₁_star, hc₁_ne,
      by simpa only [zero_smul, add_zero] using tendsto_smul_of_modal_limits hA hasymp₁.1 hw₂_van.1,
      by simpa only [zero_smul, add_zero] using tendsto_smul_of_modal_limits hA hasymp₁.2 hw₂_van.2⟩
  · push Not at hc₁_ne
    have hw₁_zero : Tendsto (fun x ↦ Real.exp (μ₁ * x) * w₁ x) atTop (𝓝 0) := hc₁_ne ▸ hasymp₁.1
    have hboot : ∀ n : ℕ, ∃ r > 0,
        min ((3 / 4) * μ₂) ((3 / 2 : ℝ) ^ n * ((3 / 4) * μ₁)) ≤ r ∧
        ∃ C > 0, ∀ x ≥ Y₀, ‖z x‖ ≤ C * Real.exp (-r * x) := by
      intro n; induction n with
      | zero => exact ⟨(3 / 4) * μ₁, by positivity, by simp, C₀, hC₀_pos, hz_r₀⟩
      | succ n ih =>
        obtain ⟨r, hr_pos, hr_ge, Cr, hCr_pos, hzr⟩ := ih
        by_cases hdone : (3 / 4) * μ₂ ≤ r
        · exact ⟨r, hr_pos, (min_le_left _ _).trans hdone, Cr, hCr_pos, hzr⟩
        · push Not at hdone
          let r' : ℝ := min ((3 / 4) * μ₂) ((3 / 2) * r)
          have hr'_pos : 0 < r' := lt_min (by positivity) (by positivity)
          have hr'_lt_μ₂ : r' < μ₂ := (min_le_left _ _).trans_lt (by linarith)
          have hr'_lt_2r : r' < 2 * r := (min_le_right _ _).trans_lt (by linarith)
          have h2r_gt_μ₁ : μ₁ < 2 * r := by
            have : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
            linarith [le_min (by linarith : (3 / 4) * μ₁ ≤ (3 / 4) * μ₂)
              (by nlinarith : (3 / 4) * μ₁ ≤ (3 / 2 : ℝ) ^ n * ((3 / 4) * μ₁))]
          have hden : 0 < (2 * r) ^ 2 - μ₁ ^ 2 := by nlinarith
          have hw₁_r' := exp_bound_downgrade (α₂ := r') hr'_lt_2r.le (by positivity)
            (abs_le_exp_of_zero_limit_of_exp_bound hA.lam₁_pos h2r_gt_μ₁ hw₁ hw₁' hg₁_cont
              hw₁_lim hw₁'_lim (quad_forcing_exp_bound hK η₁ hGbound hz_small hzr) hw₁_zero)
          have hg₂_r' := exp_bound_downgrade (α₂ := r') hr'_lt_2r.le (by positivity)
            (quad_forcing_exp_bound hK η₂ hGbound hz_small hzr)
          obtain ⟨Cw₂, hCw₂_pos, hw₂_r'⟩ := exists_abs_le_exp_of_exp_bound_lt hA.lam₂_pos
            hr'_pos hr'_lt_μ₂ (by positivity) hw₂ hw₂' hg₂_cont hw₂_lim hw₂'_lim hg₂_r'
          refine ⟨r', hr'_pos, le_min (min_le_left _ _) ?_,
            c₂ * ((2 * r / (μ₁ * ((2 * r) ^ 2 - μ₁ ^ 2)) * ((|η₁ 0| + |η₁ 1|) * K * Cr ^ 2) *
              Real.exp (-(2 * r - r') * Y₀)) + Cw₂), by positivity, fun x hx ↦ ?_⟩
          · rcases le_or_gt ((3 / 4) * μ₂) ((3 / 2 : ℝ) ^ n * ((3 / 4) * μ₁)) with hle | hgt
            · rw [min_eq_left hle] at hr_ge; linarith
            · rw [min_eq_right hgt.le] at hr_ge
              exact (min_le_right _ _).trans (by rw [pow_succ']; nlinarith)
          · have := add_le_add (hw₁_r' x hx) (hw₂_r' x hx); have := (hnorm (z x)).2; nlinarith [hc₂]
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).atTop_mul_const
        (by positivity : 0 < (3 / 4) * μ₁)) ((3 / 4) * μ₂)).exists
    obtain ⟨r₁, hr₁_pos, hr₁_ge, Cr₁, hCr₁_pos, hzr₁⟩ := hboot N
    have h2r₁_gt_μ₂ : μ₂ < 2 * r₁ := by rw [min_eq_left hN] at hr₁_ge; linarith
    have hg₁_fast := quad_forcing_exp_bound hK η₁ hGbound hz_small hzr₁
    have hg₂_fast := quad_forcing_exp_bound hK η₂ hGbound hz_small hzr₁
    have hasymp₂ := tendsto_exp_mul_of_second_order_scalar_perturbation hA.lam₂_pos hw₂ hw₂'
      hg₂_cont hw₂_lim hw₂'_lim (integrableOn_exp_mul_abs_of_exp_bound hg₂_cont h2r₁_gt_μ₂ hg₂_fast)
    set c₂_star := -(2 * μ₂)⁻¹ * (Real.exp (μ₂ * Y₀) * (w₂' Y₀ - μ₂ * w₂ Y₀) +
      ∫ t in Ioi Y₀, Real.exp (μ₂ * t) * g₂ t)
    have hden₁ : 0 < (2 * r₁) ^ 2 - μ₁ ^ 2 := by nlinarith
    have hw₁_van := mode_exp_vanish_of_faster_decay hA.lam₁_pos (by positivity) h2r₁_gt_μ₂
      (by positivity) (by positivity) hw₁ hw₁'
      (abs_le_exp_of_zero_limit_of_exp_bound hA.lam₁_pos (hμ₁_lt_μ₂.trans h2r₁_gt_μ₂)
        hw₁ hw₁' hg₁_cont hw₁_lim hw₁'_lim hg₁_fast hw₁_zero) hg₁_fast
    by_cases hc₂_ne : c₂_star ≠ 0
    · exact Or.inr <| Or.inr ⟨c₂_star, hc₂_ne,
        by simpa only [zero_smul, zero_add] using
          tendsto_smul_of_modal_limits hA hw₁_van.1 hasymp₂.1,
        by simpa only [zero_smul, zero_add] using
          tendsto_smul_of_modal_limits hA hw₁_van.2 hasymp₂.2⟩
    · push Not at hc₂_ne
      exact Or.inl <| eq_zero_of_both_modal_limits_zero hA hδ hK hy₀Y₀ hc₂ (fun v ↦ (hnorm v).2)
        hz hz' hGz_cont hz_lim hz'_lim hGbound hz_small hw₁_zero hw₁_van.1 (hc₂_ne ▸ hasymp₂.1)

end PerturbedSystem

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Diagonal matrix `diag(1, 4)` is positive-split with eigenvalues `1 < 4` and standard basis
eigenvectors. -/
theorem isPosSplitFinTwo_diag_one_four :
    IsPosSplitFinTwo
      (Matrix.of fun (i j : Fin 2) ↦
        match i, j with | 0, 0 => (1 : ℝ) | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 4)
      1 4 (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ if i = 0 then 0 else 1)
      (fun i ↦ if i = 0 then 1 else 0) (fun i ↦ if i = 0 then 0 else 1) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    by simp [dotProduct], by simp [dotProduct], by simp [dotProduct], by simp [dotProduct]⟩
  all_goals ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- The `2 × 2` identity matrix is not positive-split (its eigenvalues are not distinct). -/
theorem not_isPosSplitFinTwo_one :
    ¬ ∃ lam₁ lam₂ ξ₁ ξ₂ η₁ η₂,
      IsPosSplitFinTwo (1 : Matrix (Fin 2) (Fin 2) ℝ) lam₁ lam₂ ξ₁ ξ₂ η₁ η₂ := by
  rintro ⟨lam₁, lam₂, ξ₁, ξ₂, η₁, η₂, hA⟩
  have h1 := hA.dotProduct_mulVec_left₁ ξ₁
  have h2 := hA.dotProduct_mulVec_left₂ ξ₂
  simp only [one_mulVec, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2.2, mul_one] at h1 h2
  linarith [hA.lam₁_lt_lam₂]

/-- Non-vacuity and separation witness for `ODE.IsPosSplitFinTwo` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem exists_isPosSplitFinTwo_and_not :
    (∃ A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂, IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) ∧
      (∃ A : Matrix (Fin 2) (Fin 2) ℝ,
        ¬ ∃ lam₁ lam₂ ξ₁ ξ₂ η₁ η₂, IsPosSplitFinTwo A lam₁ lam₂ ξ₁ ξ₂ η₁ η₂) :=
  ⟨⟨_, _, _, _, _, _, _, isPosSplitFinTwo_diag_one_four⟩, ⟨1, not_isPosSplitFinTwo_one⟩⟩

/-- Concrete `[Nontrivial]` witness realizing both the slow-mode (`exp (-x) • e₁`) and fast-mode
(`exp (-2 * x) • e₂`) branches of `ODE.second_order_isPosSplitFinTwo_trichotomy` for
`A = diag(1, 4)` and `G = 0`. -/
theorem exists_second_order_trichotomy_witnesses :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun (i j : Fin 2) ↦
      match i, j with | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 4
    let e₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let e₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    IsPosSplitFinTwo A 1 4 e₁ e₂ e₁ e₂ ∧
      (∃ z z' : ℝ → Fin 2 → ℝ, (∀ x ≥ (0 : ℝ), HasDerivAt z (z' x) x) ∧
        (∀ x ≥ (0 : ℝ), HasDerivAt z' (A.mulVec (z x)) x) ∧ Tendsto z atTop (𝓝 0) ∧
        Tendsto (fun x ↦ Real.exp (Real.sqrt 1 * x) • z x) atTop (𝓝 ((1 : ℝ) • e₁))) ∧
      (∃ z z' : ℝ → Fin 2 → ℝ, (∀ x ≥ (0 : ℝ), HasDerivAt z (z' x) x) ∧
        (∀ x ≥ (0 : ℝ), HasDerivAt z' (A.mulVec (z x)) x) ∧ Tendsto z atTop (𝓝 0) ∧
        Tendsto (fun x ↦ Real.exp (Real.sqrt 4 * x) • z x) atTop (𝓝 ((1 : ℝ) • e₂))) := by
  intro A e₁ e₂
  have hmode : ∀ (lam μ : ℝ) (e : Fin 2 → ℝ), 0 < μ → Real.sqrt lam = μ → A.mulVec e = lam • e →
      lam = μ ^ 2 → ∃ z z' : ℝ → Fin 2 → ℝ, (∀ x ≥ (0 : ℝ), HasDerivAt z (z' x) x) ∧
        (∀ x ≥ (0 : ℝ), HasDerivAt z' (A.mulVec (z x)) x) ∧ Tendsto z atTop (𝓝 0) ∧
        Tendsto (fun x ↦ Real.exp (Real.sqrt lam * x) • z x) atTop (𝓝 ((1 : ℝ) • e)) := by
    intro lam μ e hμ hsq he hlam
    have hd : ∀ x, HasDerivAt (fun t ↦ Real.exp (-μ * t)) (-μ * Real.exp (-μ * x)) x := fun x ↦ by
      simpa [mul_comm] using (((hasDerivAt_id x).const_mul (-μ)).exp)
    refine ⟨fun x ↦ Real.exp (-μ * x) • e, fun x ↦ (-μ * Real.exp (-μ * x)) • e,
      fun x _ ↦ (hd x).smul_const e, fun x _ ↦ ?_, by simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ) tendsto_id)).smul_const e, ?_⟩
    · convert ((hd x).const_mul (-μ)).smul_const e using 1
      rw [mulVec_smul, he, smul_smul, hlam]; congr 1; ring
    · have hcongr : (fun x ↦ Real.exp (Real.sqrt lam * x) • (Real.exp (-μ * x) • e)) =
          fun _ ↦ (1 : ℝ) • e := by
        ext x i; simp only [hsq, Pi.smul_apply, smul_eq_mul]
        rw [← mul_assoc, exp_mul_exp_neg_mul, one_mul]
      rw [hcongr]; exact tendsto_const_nhds
  exact ⟨isPosSplitFinTwo_diag_one_four,
    hmode 1 1 e₁ zero_lt_one Real.sqrt_one isPosSplitFinTwo_diag_one_four.2.2.1 (by norm_num),
    hmode 4 2 e₂ zero_lt_two (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
      isPosSplitFinTwo_diag_one_four.2.2.2.1 (by norm_num)⟩

end Witnesses

end ODE
