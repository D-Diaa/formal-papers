module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regulus Quadric of Three Skew Lines

This module defines the determinantal regulus quadric `regulusQuadric p₁ d₁ p₂ d₂ p₃ d₃` passing
through three pairwise skew lines `p_k + ℝ d_k` in `ℝ³`, and proves unconditionally under standard
Lean axioms:
1. `totalDegree_regulusQuadric_le`: the cubic terms cancel identically so its total degree is `≤ 2`.
2. `regulusQuadric_ne_zero`: when the three lines are pairwise skew, the regulus quadric is nonzero.
3. `eval_regulusQuadric_eq_zero_of_meet`: every point on any transversal line meeting all three
   lines lies in `{x | eval x (regulusQuadric ...) = 0}`.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

open Finset

private noncomputable def cross3L (d : Fin 3 → ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![MvPolynomial.C (d 2) * MvPolynomial.X 1 - MvPolynomial.C (d 1) * MvPolynomial.X 2,
    MvPolynomial.C (d 0) * MvPolynomial.X 2 - MvPolynomial.C (d 2) * MvPolynomial.X 0,
    MvPolynomial.C (d 1) * MvPolynomial.X 0 - MvPolynomial.C (d 0) * MvPolynomial.X 1]

private noncomputable def cross3C (p d : Fin 3 → ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  fun i ↦ MvPolynomial.C (crossProduct p d i)

private noncomputable def matDet3 {R : Type*} [CommRing R] (r₀ r₁ r₂ : Fin 3 → R) : R :=
  (Matrix.of ![r₀, r₁, r₂]).det

/-- Regulus quadric polynomial of three lines `p₁ + ℝ d₁`, `p₂ + ℝ d₂`, `p₃ + ℝ d₃`, defined by
dropping the identically vanishing cubic term `det [X × d₁, X × d₂, X × d₃]` from
`det [(X - p₁) × d₁, (X - p₂) × d₂, (X - p₃) × d₃]`. -/
noncomputable def regulusQuadric (p₁ d₁ p₂ d₂ p₃ d₃ : Fin 3 → ℝ) :
    MvPolynomial (Fin 3) ℝ :=
  -matDet3 (cross3C p₁ d₁) (cross3L d₂) (cross3L d₃) -
   matDet3 (cross3L d₁) (cross3C p₂ d₂) (cross3L d₃) -
   matDet3 (cross3L d₁) (cross3L d₂) (cross3C p₃ d₃) +
   matDet3 (cross3C p₁ d₁) (cross3C p₂ d₂) (cross3L d₃) +
   matDet3 (cross3C p₁ d₁) (cross3L d₂) (cross3C p₃ d₃) +
   matDet3 (cross3L d₁) (cross3C p₂ d₂) (cross3C p₃ d₃) -
   matDet3 (cross3C p₁ d₁) (cross3C p₂ d₂) (cross3C p₃ d₃)

/-- Pointwise evaluation of `regulusQuadric` equals `det [(x - p₁) × d₁, (x - p₂) × d₂,
(x - p₃) × d₃]`. -/
@[simp, grind =]
theorem eval_regulusQuadric (p₁ d₁ p₂ d₂ p₃ d₃ x : Fin 3 → ℝ) :
    MvPolynomial.eval x (regulusQuadric p₁ d₁ p₂ d₂ p₃ d₃) =
      (Matrix.of ![crossProduct (x - p₁) d₁, crossProduct (x - p₂) d₂,
        crossProduct (x - p₃) d₃]).det := by
  simp [regulusQuadric, matDet3, Matrix.det_fin_three, cross3C, cross3L, cross_apply]
  ring

/-- The regulus quadric has total degree at most `2`. -/
theorem totalDegree_regulusQuadric_le (p₁ d₁ p₂ d₂ p₃ d₃ : Fin 3 → ℝ) :
    (regulusQuadric p₁ d₁ p₂ d₂ p₃ d₃).totalDegree ≤ 2 := by
  have hL (d : Fin 3 → ℝ) (i : Fin 3) : (cross3L d i).totalDegree ≤ 1 := by
    fin_cases i <;>
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
  have hC (p d : Fin 3 → ℝ) (i : Fin 3) : (cross3C p d i).totalDegree ≤ 0 := by simp [cross3C]
  have hdet_le (r₀ r₁ r₂ : Fin 3 → MvPolynomial (Fin 3) ℝ) (a b c : ℕ)
      (h₀ : ∀ i, (r₀ i).totalDegree ≤ a) (h₁ : ∀ i, (r₁ i).totalDegree ≤ b)
      (h₂ : ∀ i, (r₂ i).totalDegree ≤ c) :
      (matDet3 r₀ r₁ r₂).totalDegree ≤ a + b + c := by
    dsimp [matDet3]; rw [Matrix.det_fin_three]
    have hprod (i j k : Fin 3) : (r₀ i * r₁ j * r₂ k).totalDegree ≤ a + b + c :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        have := (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (h₀ i) (h₁ j))
        have := h₂ k; omega)
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    repeat (first
      | refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      | refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      | refine hprod _ _ _)
  dsimp [regulusQuadric]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
          · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
            · rw [MvPolynomial.totalDegree_neg]
              exact (hdet_le _ _ _ 0 1 1 (hC p₁ d₁) (hL d₂) (hL d₃)).trans (by norm_num)
            · exact (hdet_le _ _ _ 1 0 1 (hL d₁) (hC p₂ d₂) (hL d₃)).trans (by omega)
          · exact (hdet_le _ _ _ 1 1 0 (hL d₁) (hL d₂) (hC p₃ d₃)).trans (by omega)
        · exact (hdet_le _ _ _ 0 0 1 (hC p₁ d₁) (hC p₂ d₂) (hL d₃)).trans (by omega)
      · exact (hdet_le _ _ _ 0 1 0 (hC p₁ d₁) (hL d₂) (hC p₃ d₃)).trans (by omega)
    · exact (hdet_le _ _ _ 1 0 0 (hL d₁) (hC p₂ d₂) (hC p₃ d₃)).trans (by omega)
  · exact (hdet_le _ _ _ 0 0 0 (hC p₁ d₁) (hC p₂ d₂) (hC p₃ d₃)).trans (by omega)

private lemma det_eq_zero_of_orth {v r₀ r₁ r₂ : Fin 3 → ℝ} (hv : v ≠ 0)
    (h0 : dotProduct v r₀ = 0) (h1 : dotProduct v r₁ = 0) (h2 : dotProduct v r₂ = 0) :
    (Matrix.of ![r₀, r₁, r₂]).det = 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  simp only [dotProduct, Fin.sum_univ_three] at h0 h1 h2
  have hmk : v k * (Matrix.of ![r₀, r₁, r₂]).det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    fin_cases k
    · calc _
          = (r₁ 1 * r₂ 2 - r₁ 2 * r₂ 1) * (v 0 * r₀ 0 + v 1 * r₀ 1 + v 2 * r₀ 2) +
              (r₀ 2 * r₂ 1 - r₀ 1 * r₂ 2) * (v 0 * r₁ 0 + v 1 * r₁ 1 + v 2 * r₁ 2) +
              (r₀ 1 * r₁ 2 - r₀ 2 * r₁ 1) * (v 0 * r₂ 0 + v 1 * r₂ 1 + v 2 * r₂ 2) := by
            dsimp; ring
        _ = 0 := by rw [h0, h1, h2]; ring
    · calc _
          = (r₁ 2 * r₂ 0 - r₁ 0 * r₂ 2) * (v 0 * r₀ 0 + v 1 * r₀ 1 + v 2 * r₀ 2) +
              (r₀ 0 * r₂ 2 - r₀ 2 * r₂ 0) * (v 0 * r₁ 0 + v 1 * r₁ 1 + v 2 * r₁ 2) +
              (r₀ 2 * r₁ 0 - r₀ 0 * r₁ 2) * (v 0 * r₂ 0 + v 1 * r₂ 1 + v 2 * r₂ 2) := by
            dsimp; ring
        _ = 0 := by rw [h0, h1, h2]; ring
    · calc _
          = (r₁ 0 * r₂ 1 - r₁ 1 * r₂ 0) * (v 0 * r₀ 0 + v 1 * r₀ 1 + v 2 * r₀ 2) +
              (r₀ 1 * r₂ 0 - r₀ 0 * r₂ 1) * (v 0 * r₁ 0 + v 1 * r₁ 1 + v 2 * r₁ 2) +
              (r₀ 0 * r₁ 1 - r₀ 1 * r₁ 0) * (v 0 * r₂ 0 + v 1 * r₂ 1 + v 2 * r₂ 2) := by
            dsimp; ring
        _ = 0 := by rw [h0, h1, h2]; ring
  exact (mul_eq_zero.mp hmk).resolve_left hk

/-- If three lines `p_k + ℝ d_k` are pairwise skew (`det [p_j - p_i, d_i, d_j] ≠ 0`), then
`regulusQuadric p₁ d₁ p₂ d₂ p₃ d₃ ≠ 0`. -/
theorem regulusQuadric_ne_zero {p₁ d₁ p₂ d₂ p₃ d₃ : Fin 3 → ℝ}
    (h12 : (Matrix.of ![p₂ - p₁, d₁, d₂]).det ≠ 0)
    (h13 : (Matrix.of ![p₃ - p₁, d₁, d₃]).det ≠ 0)
    (h23 : (Matrix.of ![p₃ - p₂, d₂, d₃]).det ≠ 0) :
    regulusQuadric p₁ d₁ p₂ d₂ p₃ d₃ ≠ 0 := by
  intro h0
  let n₂ := crossProduct (p₁ - p₂) d₂
  let n₃ := crossProduct (p₁ - p₃) d₃
  have hn2_d1 : dotProduct n₂ d₁ ≠ 0 := fun hz ↦ h12 <| by
    have : dotProduct n₂ d₁ = (Matrix.of ![p₂ - p₁, d₁, d₂]).det := by
      simp [dotProduct, Fin.sum_univ_three, n₂, cross_apply, Matrix.det_fin_three]; ring
    rw [this] at hz; exact hz
  have hn2_ne : n₂ ≠ 0 := fun h ↦ hn2_d1 (by simp [h])
  have hn2_n3 : crossProduct n₂ n₃ ≠ 0 := fun hc ↦ by
    have hn3_ne : n₃ ≠ 0 := fun h ↦ h13 <| by
      have : dotProduct n₃ d₁ = (Matrix.of ![p₃ - p₁, d₁, d₃]).det := by
        simp [dotProduct, Fin.sum_univ_three, n₃, cross_apply, Matrix.det_fin_three]; ring
      rw [h] at this; simp at this; exact this.symm
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hn2_ne
    have hratio : n₃ = (n₃ k / n₂ k) • n₂ := by
      ext j
      have hc0 := congrFun hc 0; have hc1 := congrFun hc 1; have hc2 := congrFun hc 2
      simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.zero_apply] at hc0 hc1 hc2
      rw [Pi.smul_apply, smul_eq_mul]
      fin_cases k <;> fin_cases j <;> dsimp at hk ⊢ <;>
        exact (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff hk).mpr (by linarith)) |>.symm
    have h_n2_d2 : dotProduct n₂ d₂ = 0 := by
      simp [dotProduct, Fin.sum_univ_three, n₂, cross_apply]; ring
    have h_n2_p12 : dotProduct n₂ (p₁ - p₂) = 0 := by
      simp [dotProduct, Fin.sum_univ_three, n₂, cross_apply]; ring
    have h_n3_d3 : dotProduct n₃ d₃ = 0 := by
      simp [dotProduct, Fin.sum_univ_three, n₃, cross_apply]; ring
    have h_n3_p13 : dotProduct n₃ (p₁ - p₃) = 0 := by
      simp [dotProduct, Fin.sum_univ_three, n₃, cross_apply]; ring
    have hr0 : n₃ k / n₂ k ≠ 0 := fun hr ↦ hn3_ne (by rw [hr, zero_smul] at hratio; exact hratio)
    have h_n2_d3 : dotProduct n₂ d₃ = 0 := by
      rw [hratio, smul_dotProduct, smul_eq_mul] at h_n3_d3
      exact (mul_eq_zero.mp h_n3_d3).resolve_left hr0
    have h_n2_p13 : dotProduct n₂ (p₁ - p₃) = 0 := by
      rw [hratio, smul_dotProduct, smul_eq_mul] at h_n3_p13
      exact (mul_eq_zero.mp h_n3_p13).resolve_left hr0
    have h_n2_p32 : dotProduct n₂ (p₃ - p₂) = 0 := by
      have hsub : p₃ - p₂ = (p₁ - p₂) - (p₁ - p₃) := by ext i; simp
      rw [hsub, dotProduct_sub, h_n2_p12, h_n2_p13, sub_zero]
    exact h23 (det_eq_zero_of_orth hn2_ne h_n2_p32 h_n2_d2 h_n2_d3)
  let u₀ := crossProduct n₂ n₃
  let w := crossProduct d₁ u₀
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hn2_n3
    have hd_par : d₁ = (d₁ k / u₀ k) • u₀ := by
      ext j
      have hc0 := congrFun hw0 0; have hc1 := congrFun hw0 1; have hc2 := congrFun hw0 2
      simp only [w, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.zero_apply] at hc0 hc1 hc2
      rw [Pi.smul_apply, smul_eq_mul]
      fin_cases k <;> fin_cases j <;> dsimp at hk ⊢ <;>
        exact (div_mul_eq_mul_div _ _ _).trans ((div_eq_iff hk).mpr (by linarith)) |>.symm
    have h_u0_n2 : dotProduct u₀ n₂ = 0 := by
      simp [dotProduct, Fin.sum_univ_three, u₀, cross_apply]; ring
    exact hn2_d1 (by
      rw [dotProduct_comm, hd_par, smul_dotProduct, smul_eq_mul, h_u0_n2, mul_zero])
  have hev_t (t : ℝ) :
      t * (Matrix.of ![crossProduct w d₁, n₂, n₃]).det +
      t ^ 2 * ((Matrix.of ![crossProduct w d₁, crossProduct w d₂, n₃]).det +
        (Matrix.of ![crossProduct w d₁, n₂, crossProduct w d₃]).det) +
      t ^ 3 * (Matrix.of ![crossProduct w d₁, crossProduct w d₂, crossProduct w d₃]).det = 0 := by
    have hz := congrArg (MvPolynomial.eval (p₁ + t • w)) h0
    rw [map_zero, eval_regulusQuadric] at hz
    have hid : MvPolynomial.eval (p₁ + t • w) (regulusQuadric p₁ d₁ p₂ d₂ p₃ d₃) =
        t * (Matrix.of ![crossProduct w d₁, n₂, n₃]).det +
        t ^ 2 * ((Matrix.of ![crossProduct w d₁, crossProduct w d₂, n₃]).det +
          (Matrix.of ![crossProduct w d₁, n₂, crossProduct w d₃]).det) +
        t ^ 3 * (Matrix.of ![crossProduct w d₁, crossProduct w d₂, crossProduct w d₃]).det := by
      rw [eval_regulusQuadric]
      simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, cross_apply, n₂, n₃, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [eval_regulusQuadric] at hid
    linarith
  have h1 := hev_t 1
  have hm1 := hev_t (-1)
  have h2 := hev_t 2
  have hdet0 : (Matrix.of ![crossProduct w d₁, n₂, n₃]).det = 0 := by linarith
  have heq_det : (Matrix.of ![crossProduct w d₁, n₂, n₃]).det = dotProduct w w := by
    simp [Matrix.det_fin_three, dotProduct, Fin.sum_univ_three, w, u₀, cross_apply]; ring
  rw [heq_det] at hdet0
  exact hw_ne (funext fun i ↦ by
    have h0' : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three, sq] using hdet0
    fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)])

/-- Every point `x` on a line `x + ℝ v` (`v ≠ 0`) that intersects all three lines
`p₁ + ℝ d₁`, `p₂ + ℝ d₂`, `p₃ + ℝ d₃` satisfies `eval x (regulusQuadric p₁ d₁ p₂ d₂ p₃ d₃) = 0`. -/
theorem eval_regulusQuadric_eq_zero_of_meet {p₁ d₁ p₂ d₂ p₃ d₃ x : Fin 3 → ℝ}
    {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (hm₁ : ∃ s t : ℝ, x + s • v = p₁ + t • d₁)
    (hm₂ : ∃ s t : ℝ, x + s • v = p₂ + t • d₂)
    (hm₃ : ∃ s t : ℝ, x + s • v = p₃ + t • d₃) :
    MvPolynomial.eval x (regulusQuadric p₁ d₁ p₂ d₂ p₃ d₃) = 0 := by
  rw [eval_regulusQuadric]
  have horth (p d : Fin 3 → ℝ) (hm : ∃ s t : ℝ, x + s • v = p + t • d) :
      dotProduct v (crossProduct (x - p) d) = 0 := by
    obtain ⟨s, t, hst⟩ := hm
    have hxp : x - p = t • d - s • v := by
      ext i; have := congrFun hst i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    rw [hxp]
    simp [dotProduct, Fin.sum_univ_three, cross_apply]; ring
  exact det_eq_zero_of_orth hv (horth p₁ d₁ hm₁) (horth p₂ d₂ hm₂) (horth p₃ d₃ hm₃)

end PaperLib.PlanarIncidence.PolynomialPartitionCore
