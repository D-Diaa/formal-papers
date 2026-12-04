/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.VertexModel.SixVertexAlgebra
public import PaperLib.Combinatorics.SymmetricFunction.SixVertexRational
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Uniform Column-Tower Tail Bounds and Strip-Potential Decay

This module develops the single-column tower norm bounds, diagonal exponential contraction bounds,
and finite-width column-strip transfer weights (`Combinatorics.colStripWeight`) used to establish
absolute summability of infinite-volume six-vertex Cauchy series under tail geometric decay of
`Combinatorics.sixVertexCauchyConvAt`.

All declarations depend only on standard Lean axioms.

## Main declarations

* `Combinatorics.sixVertexCauchyConvAt`, `Combinatorics.sixVertexCauchyConvAt_def`,
  `Combinatorics.sixVertexCauchyConvAt_eq_convFactor`: the single-vertex Cauchy convergence factor
  and its identification with `VertexModel.sixVertexConvFactor`.
* `Combinatorics.exists_split_colTower_bound_of_tail`, `Combinatorics.split_diagonal_tower_norm_le`:
  uniform column-tower bounds and exponential diagonal contraction on balanced four-block cuts.
* `Combinatorics.colStripWeight`, `Combinatorics.colStripWeight_def`,
  `Combinatorics.multiRowFinOp_add_split`, `Combinatorics.colStripWeight_congr`,
  `Combinatorics.colStripWeight_conserving`: finite-width column-strip transfer weights and their
  splitting, congruence, and weight-conservation properties.
* `Combinatorics.strFn`, `Combinatorics.strFn_def`,
  `Combinatorics.strFn_eq_zero_of_supportBound_le`: sequence view of `1`-bounded strings.
-/

public section

open scoped BigOperators

namespace Combinatorics

open VertexModel

/-! ### 1. Cauchy convergence factor -/

section ConvergenceFactor

variable {K : Type*} [Field K]

/-- Single-vertex Cauchy convergence factor
`((1 - q * y * z) / (1 - y * z)) * ((x - z) / (x - q * z))`. -/
def sixVertexCauchyConvAt (q x y z : K) : K :=
  ((1 - q * y * z) / (1 - y * z)) * ((x - z) / (x - q * z))

/-- Definitional unfolding of `sixVertexCauchyConvAt`. -/
theorem sixVertexCauchyConvAt_def (q x y z : K) :
    sixVertexCauchyConvAt q x y z =
      ((1 - q * y * z) / (1 - y * z)) * ((x - z) / (x - q * z)) := by
  rfl

/-- Identification of `sixVertexCauchyConvAt q x y z` with `sixVertexConvFactor q y⁻¹ x z` for
`y ≠ 0`. -/
theorem sixVertexCauchyConvAt_eq_convFactor {q x y z : K} (hy : y ≠ 0) :
    sixVertexCauchyConvAt q x y z = sixVertexConvFactor q y⁻¹ x z := by
  rw [sixVertexCauchyConvAt_def, sixVertexConvFactor_def]
  by_cases hyz : 1 - y * z = 0
  · have hinv : y⁻¹ - z = 0 := by
      calc
        y⁻¹ - z = y⁻¹ * (1 - y * z) := by field_simp
        _ = 0 := by rw [hyz, mul_zero]
    simp [hyz, hinv]
  · have hinv : y⁻¹ - z ≠ 0 := by
      intro h0
      apply hyz
      calc
        1 - y * z = y * (y⁻¹ - z) := by field_simp
        _ = 0 := by rw [h0, mul_zero]
    congr 1
    field_simp

end ConvergenceFactor

/-! ### 2. Uniform column-tower tail bounds and strip-potential decay -/

section StripDecay

/-- Dichotomy for elements of `Fin 2`. -/
theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private theorem sixVertexWeights_norm_le (q x z₀ : ℂ) :
    ∀ i j k l : Fin 2,
      ‖(sixVertexWeights q).weight x z₀ i j k l‖ ≤
        1 + (1 + ‖q‖) * ‖(x - z₀) / (x - q * z₀)‖ := by
  by_cases hxz : x - q * z₀ = 0
  · intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, sixVertexWeights_0000, sixVertexWeights_1010,
        sixVertexWeights_1001, sixVertexWeights_0110, sixVertexWeights_0101,
        sixVertexWeights_1111, hxz, div_zero, norm_zero, norm_one]
    all_goals
      first
      | (rw [sixVertexWeights_eq_zero_of_ne q x z₀ (by decide)]
         simp only [norm_zero, mul_zero, add_zero, zero_le_one])
      | linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖q‖)
          (norm_nonneg ((x - z₀) / (0 : ℂ)))]
  · set β : ℂ := (x - z₀) / (x - q * z₀)
    have h1001 : (1 - q) * x / (x - q * z₀) = 1 - q * β := by
      dsimp [β]; field_simp; ring
    have h0110 : (1 - q) * z₀ / (x - q * z₀) = 1 - β := by
      dsimp [β]; field_simp; ring
    have h1010 : q * (x - z₀) / (x - q * z₀) = q * β := by
      dsimp [β]; ring
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, sixVertexWeights_0000, sixVertexWeights_1010,
        sixVertexWeights_1001, sixVertexWeights_0110, sixVertexWeights_0101,
        sixVertexWeights_1111, h1001, h0110, h1010]
    all_goals
      first
      | (rw [sixVertexWeights_eq_zero_of_ne q x z₀ (by decide)]
         simp only [norm_zero]; positivity)
      | (norm_num; positivity)
      | (rw [norm_mul]; nlinarith [norm_nonneg q, norm_nonneg β])
      | (exact le_trans (norm_sub_le 1 (q * β))
          (by simp only [norm_one, norm_mul]; nlinarith [norm_nonneg β]))
      | (exact le_trans (norm_sub_le 1 β)
          (by simp only [norm_one]; nlinarith [norm_nonneg q, norm_nonneg β]))
      | (nlinarith [norm_nonneg q, norm_nonneg β])

private theorem sixVertexDotWeights_norm_le {q y z₀ : ℂ} (hy : y ≠ 0) (hyz : 1 - y * z₀ ≠ 0) :
    ∀ i j k l : Fin 2,
      ‖(sixVertexDotWeights q).weight y⁻¹ z₀ i j k l‖ ≤
        1 + ‖q‖ + ‖(1 - q * y * z₀) / (1 - y * z₀)‖ := by
  set α : ℂ := (1 - q * y * z₀) / (1 - y * z₀)
  have hyz' : 1 - z₀ * y ≠ 0 := by rwa [mul_comm]
  have hinv : y⁻¹ - z₀ ≠ 0 := fun h0 ↦
    hyz (by
      calc
        1 - y * z₀ = y * (y⁻¹ - z₀) := by field_simp
        _ = 0 := by rw [h0, mul_zero])
  have h0000 : (y⁻¹ - q * z₀) / (y⁻¹ - z₀) = α := by
    dsimp [α]; field_simp [hy, hinv, hyz, hyz']
  have h1001 : (1 - q) * y⁻¹ / (y⁻¹ - z₀) = α - q := by
    dsimp [α]; field_simp [hy, hinv, hyz, hyz']; ring
  have h0110 : (1 - q) * z₀ / (y⁻¹ - z₀) = α - 1 := by
    dsimp [α]; field_simp [hy, hinv, hyz, hyz']; ring
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Fin.zero_eta, Fin.mk_one, sixVertexDotWeights_0000, sixVertexDotWeights_1010,
      sixVertexDotWeights_1001, sixVertexDotWeights_0110, sixVertexDotWeights_0101,
      sixVertexDotWeights_1111, h0000, h1001, h0110, norm_one]
  all_goals
    first
    | (rw [sixVertexDotWeights_eq_zero_of_ne q y⁻¹ z₀ (by decide)]
       simp only [norm_zero]; positivity)
    | (linarith [norm_nonneg q, norm_nonneg α, (by simpa using norm_sub_le α 1),
        norm_sub_le α q])

private theorem exists_alpha_beta_bound_of_ne_zero {q x y : ℂ} {z : ℕ → ℂ} {K₀ : ℕ} {ε : ℝ}
    (hq : q ≠ 0) (hxy : 1 - x * y ≠ 0)
    (hyz : ∀ k : ℕ, 1 - y * z k ≠ 0) (hqxz : ∀ k : ℕ, x - q * z k ≠ 0)
    (hε1 : ε < 1) (hε : ∀ k : ℕ, K₀ ≤ k → ‖sixVertexCauchyConvAt q x y (z k)‖ < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, K₀ ≤ k →
      ‖(1 - q * y * z k) / (1 - y * z k)‖ ≤ B ∧ ‖(x - z k) / (x - q * z k)‖ ≤ B := by
  by_cases hx0 : x = 0
  · subst hx0
    refine ⟨1 + ‖q‖ + ‖q‖⁻¹, by positivity, fun k hk ↦ ?_⟩
    have hzk : z k ≠ 0 := fun hz0 ↦ hqxz k (by rw [hz0, mul_zero, sub_zero])
    have hβ : (0 - z k) / (0 - q * z k) = q⁻¹ := by field_simp; ring
    have hconv_lt : ‖(1 - q * y * z k) / (1 - y * z k)‖ * ‖q‖⁻¹ < 1 := by
      simpa only [sixVertexCauchyConvAt_def, ← norm_inv, ← norm_mul, ← hβ] using
        lt_trans (hε k hk) hε1
    have hconv : ‖(1 - q * y * z k) / (1 - y * z k)‖ * ‖q‖⁻¹ ≤ 1 := le_of_lt hconv_lt
    have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
    have hα : ‖(1 - q * y * z k) / (1 - y * z k)‖ ≤ ‖q‖ := by
      have := mul_le_mul_of_nonneg_right hconv hqn.le
      rw [mul_assoc, inv_mul_cancel₀ hqn.ne', mul_one, one_mul] at this
      exact this
    exact ⟨by linarith [inv_nonneg.mpr (norm_nonneg q)],
      by rw [hβ, norm_inv]; linarith [norm_nonneg q]⟩
  · set C : ℝ := (‖1 - q * x * y‖ + ‖q - x * y‖) / ‖1 - x * y‖
    have hC0 : 0 ≤ C := div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    refine ⟨max (C + ‖q‖ + 1) ((C + 1) / ‖q‖ + 1), by positivity, fun k hk ↦ ?_⟩
    set α : ℂ := (1 - q * y * z k) / (1 - y * z k)
    set β : ℂ := (x - z k) / (x - q * z k)
    have hαβ1 : ‖α * β‖ ≤ 1 := by
      simpa [sixVertexCauchyConvAt_def, α, β] using le_of_lt (lt_trans (hε k hk) hε1)
    have hlin : α + q * β = ((1 - q * x * y) + (q - x * y) * (α * β)) / (1 - x * y) := by
      apply eq_div_of_mul_eq hxy
      dsimp [α, β]
      have h1 := hyz k
      have h2 := hqxz k
      field_simp
      ring
    have hsum : ‖α + q * β‖ ≤ C := by
      rw [hlin, norm_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      have h1 := norm_add_le (1 - q * x * y) ((q - x * y) * (α * β))
      rw [norm_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left hαβ1 (norm_nonneg (q - x * y))
      linarith
    have hα_sq : ‖α‖ * ‖α‖ ≤ ‖α‖ * C + ‖q‖ := by
      have h1 : α * α = α * (α + q * β) - q * (α * β) := by ring
      have h2 := norm_sub_le (α * (α + q * β)) (q * (α * β))
      rw [← h1, norm_mul, norm_mul, norm_mul] at h2
      nlinarith [norm_nonneg α, norm_nonneg q]
    have hα_le : ‖α‖ ≤ C + ‖q‖ + 1 := by
      by_contra hlt
      push Not at hlt
      have : 1 < ‖α‖ := by linarith [norm_nonneg q]
      nlinarith [norm_nonneg q]
    have hβ_sq : ‖q‖ * (‖β‖ * ‖β‖) ≤ ‖β‖ * C + 1 := by
      have h1 : q * (β * β) = β * (α + q * β) - α * β := by ring
      have h2 := norm_sub_le (β * (α + q * β)) (α * β)
      rw [← h1, norm_mul, norm_mul, norm_mul] at h2
      nlinarith [norm_nonneg β]
    have hβ_le : ‖β‖ ≤ (C + 1) / ‖q‖ + 1 := by
      by_contra hlt
      push Not at hlt
      have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
      have h1 : 1 < ‖β‖ := by linarith [div_nonneg (by linarith : 0 ≤ C + 1) hqn.le]
      have hqβ : C + 1 < ‖q‖ * ‖β‖ := (div_lt_iff₀' hqn).mp (by linarith)
      nlinarith
    exact ⟨le_trans hα_le (le_max_left _ _), le_trans hβ_le (le_max_right _ _)⟩

private theorem colTowerWeight_norm_le_of_entry_bound {d N : ℕ} {w : VertexWeights d ℂ}
    {x : Fin N → ℂ} {z₀ : ℂ} {B : ℝ} (hB0 : 0 ≤ B)
    (hw : ∀ r : Fin N, ∀ i j k l : Fin d, ‖w.weight (x r) z₀ i j k l‖ ≤ B)
    (a b : Fin N → Fin d) (i k : Fin d) :
    ‖colTowerWeight w a b x z₀ i k‖ ≤ (d : ℝ) ^ N * B ^ N := by
  induction N generalizing i with
  | zero =>
    rw [colTowerWeight_zero]
    simp only [pow_zero, mul_one]
    split_ifs <;> simp
  | succ N ih =>
    rw [colTowerWeight_succ]
    refine le_trans (norm_sum_le _ _) ?_
    calc
      ∑ u : Fin d, ‖w.weight (x 0) z₀ i (a 0) u (b 0) *
          colTowerWeight w (a ∘ Fin.succ) (b ∘ Fin.succ) (x ∘ Fin.succ) z₀ u k‖
        ≤ ∑ _u : Fin d, B * ((d : ℝ) ^ N * B ^ N) := Finset.sum_le_sum fun u _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (hw 0 i (a 0) u (b 0)) (ih (fun r ↦ hw r.succ) _ _ u)
            (norm_nonneg _) hB0
      _ = (d : ℝ) ^ (N + 1) * B ^ (N + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

private theorem colTowerWeight_zero_q_undotted_le {N : ℕ} {x : Fin N → ℂ} {z₀ : ℂ} {E : ℝ}
    (hE : 1 ≤ E) (hx : ∀ r : Fin N, 1 + ‖x r‖⁻¹ ≤ E) (a b : Fin N → Fin 2) (i k : Fin 2) :
    ‖colTowerWeight (sixVertexWeights 0) a b x z₀ i k‖ ≤
      2 ^ N * E ^ N * (1 + ‖z₀‖) ^ (∑ r : Fin N, (a r : ℕ)) := by
  induction N generalizing i with
  | zero =>
    rw [colTowerWeight_zero]
    simp only [pow_zero, mul_one, Finset.univ_eq_empty, Finset.sum_empty]
    split_ifs <;> simp
  | succ N ih =>
    have hE0 : 0 ≤ E := le_trans zero_le_one hE
    have hZ0 : 0 ≤ 1 + ‖z₀‖ := by linarith [norm_nonneg z₀]
    have hstep : ∀ u : Fin 2, ‖(sixVertexWeights 0).weight (x 0) z₀ i (a 0) u (b 0)‖ ≤
        E * (1 + ‖z₀‖) ^ (a 0 : ℕ) := by
      intro u
      have ha0 : 1 + ‖x 0‖⁻¹ ≤ E := hx 0
      rcases fin2_eq_zero_or_one (a 0) with ha0eq | ha0eq <;>
        rcases fin2_eq_zero_or_one (b 0) with hb0eq | hb0eq <;>
        rw [ha0eq, hb0eq] <;> fin_cases i <;> fin_cases u <;>
        simp only [Fin.zero_eta, Fin.mk_one, sixVertexWeights_0000, sixVertexWeights_1010,
          sixVertexWeights_1001, sixVertexWeights_0110, sixVertexWeights_0101,
          sixVertexWeights_1111, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
          sub_zero, one_mul, zero_mul, zero_div, norm_one, norm_zero]
      all_goals
        first
        | (rw [sixVertexWeights_eq_zero_of_ne 0 (x 0) z₀ (by decide)]
           simp only [norm_zero]; positivity)
        | exact hE
        | nlinarith [norm_nonneg z₀]
        | (rw [norm_div, div_eq_mul_inv, mul_comm ‖z₀‖ ‖x 0‖⁻¹]
           nlinarith [norm_nonneg z₀])
        | (by_cases hx0 : x 0 = 0
           · simp [hx0]; nlinarith [norm_nonneg z₀]
           · rw [show (x 0 - z₀) / x 0 = 1 - (x 0)⁻¹ * z₀ from by field_simp]
             have hns := norm_sub_le (1 : ℂ) ((x 0)⁻¹ * z₀)
             simp only [norm_one, norm_mul, norm_inv] at hns
             nlinarith [norm_nonneg z₀])
        | (by_cases hx0 : x 0 = 0 <;> [simp [hx0]; rw [div_self hx0, norm_one]] <;> linarith)
    rw [colTowerWeight_succ]
    refine le_trans (norm_sum_le _ _) ?_
    calc
      ∑ u : Fin 2, ‖(sixVertexWeights 0).weight (x 0) z₀ i (a 0) u (b 0) *
          colTowerWeight (sixVertexWeights 0) (a ∘ Fin.succ) (b ∘ Fin.succ)
            (x ∘ Fin.succ) z₀ u k‖
        ≤ ∑ _u : Fin 2, (E * (1 + ‖z₀‖) ^ (a 0 : ℕ)) *
            (2 ^ N * E ^ N * (1 + ‖z₀‖) ^ (∑ r : Fin N, ((a ∘ Fin.succ) r : ℕ))) :=
          Finset.sum_le_sum fun u _ ↦ by
            rw [norm_mul]
            exact mul_le_mul (hstep u) (ih (fun r ↦ hx r.succ) _ _ u) (norm_nonneg _)
              (mul_nonneg hE0 (pow_nonneg hZ0 _))
      _ = 2 ^ (N + 1) * E ^ (N + 1) *
            (1 + ‖z₀‖) ^ ((a 0 : ℕ) + ∑ r : Fin N, ((a ∘ Fin.succ) r : ℕ)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat, pow_succ, pow_add]
          ring
      _ = _ := by rw [Fin.sum_univ_succ]; rfl

private theorem colTowerWeight_zero_q_dotted_le {M : ℕ} {y' : Fin M → ℂ} {z₀ : ℂ} {A D : ℝ}
    (hA : 1 ≤ A) (hD : 1 ≤ D)
    (hyA : ∀ s : Fin M, ‖(1 - (y' s)⁻¹ * z₀)⁻¹‖ + 1 ≤ A)
    (hyD : ∀ s : Fin M, (1 + ‖z₀‖) * ‖(1 - (y' s)⁻¹ * z₀)⁻¹‖ ≤ D)
    (hy0 : ∀ s : Fin M, y' s ≠ 0) (hyz0 : ∀ s : Fin M, y' s - z₀ ≠ 0)
    (a b : Fin M → Fin 2) (i k : Fin 2) :
    ‖colTowerWeight (sixVertexDotWeights 0) a b y' z₀ i k‖ ≤
      2 ^ M * A ^ M * D ^ M * (1 + ‖z₀‖)⁻¹ ^ (∑ s : Fin M, (1 - (a s : ℕ))) := by
  induction M generalizing i with
  | zero =>
    rw [colTowerWeight_zero]
    simp only [pow_zero, mul_one, Finset.univ_eq_empty, Finset.sum_empty]
    split_ifs <;> simp
  | succ M ih =>
    have hA0 : 0 ≤ A := le_trans zero_le_one hA
    have hD0 : 0 ≤ D := le_trans zero_le_one hD
    have hZpos : 0 < 1 + ‖z₀‖ := by linarith [norm_nonneg z₀]
    have hstep : ∀ u : Fin 2, ‖(sixVertexDotWeights 0).weight (y' 0) z₀ i (a 0) u (b 0)‖ ≤
        A * D * (1 + ‖z₀‖)⁻¹ ^ (1 - (a 0 : ℕ)) := by
      intro u
      have h0_eq : y' 0 / (y' 0 - z₀) = (1 - (y' 0)⁻¹ * z₀)⁻¹ := by
        have h1 := hy0 0
        have h2 := hyz0 0
        field_simp
      have hy0_leA : ‖y' 0 / (y' 0 - z₀)‖ ≤ A := by
        rw [h0_eq]
        linarith [hyA 0]
      have hyz_leA : ‖z₀ / (y' 0 - z₀)‖ ≤ A := by
        have h1 := hy0 0
        have h2 := hyz0 0
        rw [show z₀ / (y' 0 - z₀) = (1 - (y' 0)⁻¹ * z₀)⁻¹ - 1 from by field_simp; ring]
        have hns := norm_sub_le (1 - (y' 0)⁻¹ * z₀)⁻¹ (1 : ℂ)
        simp only [norm_one] at hns
        linarith [hyA 0]
      have hleD : ‖y' 0 / (y' 0 - z₀)‖ ≤ D * (1 + ‖z₀‖)⁻¹ := by
        rw [← div_eq_mul_inv, h0_eq]
        exact (le_div_iff₀' hZpos).mpr (hyD 0)
      rcases fin2_eq_zero_or_one (a 0) with ha0eq | ha0eq <;>
        rcases fin2_eq_zero_or_one (b 0) with hb0eq | hb0eq <;>
        rw [ha0eq, hb0eq] <;> fin_cases i <;> fin_cases u <;>
        simp only [Fin.zero_eta, Fin.mk_one, sixVertexDotWeights_0000, sixVertexDotWeights_1010,
          sixVertexDotWeights_1001, sixVertexDotWeights_0110, sixVertexDotWeights_0101,
          sixVertexDotWeights_1111, Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self,
          pow_zero, pow_one, mul_one, zero_mul, sub_zero, one_mul, norm_one, norm_zero]
      all_goals
        first
        | (rw [sixVertexDotWeights_eq_zero_of_ne 0 (y' 0) z₀ (by decide)]
           simp only [norm_zero]; positivity)
        | positivity
        | exact le_trans hA (le_mul_of_one_le_right hA0 hD)
        | exact le_trans hleD (by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hA)
        | exact le_trans hyz_leA (le_mul_of_one_le_right hA0 hD)
        | exact le_trans hy0_leA (le_mul_of_one_le_right hA0 hD)
    rw [colTowerWeight_succ]
    refine le_trans (norm_sum_le _ _) ?_
    calc
      ∑ u : Fin 2, ‖(sixVertexDotWeights 0).weight (y' 0) z₀ i (a 0) u (b 0) *
          colTowerWeight (sixVertexDotWeights 0) (a ∘ Fin.succ) (b ∘ Fin.succ)
            (y' ∘ Fin.succ) z₀ u k‖
        ≤ ∑ _u : Fin 2, (A * D * (1 + ‖z₀‖)⁻¹ ^ (1 - (a 0 : ℕ))) *
            (2 ^ M * A ^ M * D ^ M *
              (1 + ‖z₀‖)⁻¹ ^ (∑ s : Fin M, (1 - ((a ∘ Fin.succ) s : ℕ)))) :=
          Finset.sum_le_sum fun u _ ↦ by
            rw [norm_mul]
            exact mul_le_mul (hstep u)
              (ih (fun s ↦ hyA s.succ) (fun s ↦ hyD s.succ) (fun s ↦ hy0 s.succ)
                (fun s ↦ hyz0 s.succ) _ _ u)
              (norm_nonneg _) (mul_nonneg (mul_nonneg hA0 hD0) (pow_nonneg (by positivity) _))
      _ = 2 ^ (M + 1) * A ^ (M + 1) * D ^ (M + 1) *
            (1 + ‖z₀‖)⁻¹ ^ ((1 - (a 0 : ℕ)) + ∑ s : Fin M, (1 - ((a ∘ Fin.succ) s : ℕ))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat, pow_succ, pow_add]
          ring
      _ = _ := by rw [Fin.sum_univ_succ]; rfl

private theorem prod4_le_prod4 {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (ha1 : 0 ≤ a₁) (hb1 : a₁ ≤ b₁) (ha2 : 0 ≤ a₂) (hb2 : a₂ ≤ b₂)
    (ha3 : 0 ≤ a₃) (hb3 : a₃ ≤ b₃) (ha4 : 0 ≤ a₄) (hb4 : a₄ ≤ b₄) :
    a₁ * a₂ * a₃ * a₄ ≤ b₁ * b₂ * b₃ * b₄ :=
  mul_le_mul (mul_le_mul (mul_le_mul hb1 hb2 ha2 (le_trans ha1 hb1))
      hb3 ha3 (mul_nonneg (le_trans ha1 hb1) (le_trans ha2 hb2)))
    hb4 ha4 (mul_nonneg (mul_nonneg (le_trans ha1 hb1) (le_trans ha2 hb2)) (le_trans ha3 hb3))

/-- Uniform column-tower norm bound across a four-block horizontal cut under tail geometric decay
of `sixVertexCauchyConvAt`. -/
theorem exists_split_colTower_bound_of_tail {N₁ N₂ M₁ M₂ : ℕ} (q : ℂ)
    (x₁ : Fin N₁ → ℂ) (x₂ : Fin N₂ → ℂ) (y₁ : Fin M₁ → ℂ) (y₂ : Fin M₂ → ℂ) (z : ℕ → ℂ)
    (hx₁_ne : ∀ r k, x₁ r - q * z k ≠ 0) (hx₂_ne : ∀ r k, x₂ r - q * z k ≠ 0)
    (hy₁ : ∀ s, y₁ s ≠ 0) (hy₂ : ∀ s, y₂ s ≠ 0)
    (hy₁z : ∀ s k, 1 - y₁ s * z k ≠ 0) (hy₂z : ∀ s k, 1 - y₂ s * z k ≠ 0)
    (hxy₁₁ : ∀ r s, 1 - x₁ r * y₁ s ≠ 0) (hxy₁₂ : ∀ r s, 1 - x₁ r * y₂ s ≠ 0)
    (hxy₂₁ : ∀ r s, 1 - x₂ r * y₁ s ≠ 0) (hxy₂₂ : ∀ r s, 1 - x₂ r * y₂ s ≠ 0)
    (K₀ : ℕ) (ε : ℝ) (hε1 : ε < 1)
    (hε₁₁ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₁ r) (y₁ s) (z k)‖ < ε)
    (hε₁₂ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₁ r) (y₂ s) (z k)‖ < ε)
    (hε₂₁ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₂ r) (y₁ s) (z k)‖ < ε)
    (hε₂₂ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₂ r) (y₂ s) (z k)‖ < ε)
    (hNpos : 0 < N₁ + N₂) (hMpos : 0 < M₁ + M₂) :
    ∃ Kcol : ℝ, 0 ≤ Kcol ∧ ∀ (k : ℕ), K₀ ≤ k →
      ∀ (u₁ u₁' : Fin N₁ → Fin 2) (u₂ u₂' : Fin N₂ → Fin 2)
        (v₁ v₁' : Fin M₁ → Fin 2) (v₂ v₂' : Fin M₂ → Fin 2) (b₁ u₀ s₀ v₀ t₂ : Fin 2),
        (∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ)) =
          (∑ s, (1 - (v₁ s : ℕ))) + (∑ s, (1 - (v₂ s : ℕ))) →
        ‖colTowerWeight (sixVertexWeights q) u₁ u₁' x₁ (z k) b₁ u₀‖ *
          ‖colTowerWeight (sixVertexWeights q) u₂ u₂' x₂ (z k) u₀ s₀‖ *
          ‖colTowerWeight (sixVertexDotWeights q) v₁ v₁' (fun s ↦ (y₁ s)⁻¹) (z k) s₀ v₀‖ *
          ‖colTowerWeight (sixVertexDotWeights q) v₂ v₂' (fun s ↦ (y₂ s)⁻¹) (z k) v₀ t₂‖ ≤
            Kcol := by
  let x : Fin (N₁ + N₂) → ℂ := Fin.append x₁ x₂
  let y : Fin (M₁ + M₂) → ℂ := Fin.append y₁ y₂
  have hx_ne : ∀ r k, x r - q * z k ≠ 0 := fun r k ↦
    Fin.addCases (fun r₁ ↦ by simpa [x] using hx₁_ne r₁ k)
      (fun r₂ ↦ by simpa [x] using hx₂_ne r₂ k) r
  have hy_ne : ∀ s, y s ≠ 0 := fun s ↦
    Fin.addCases (fun s₁ ↦ by simpa [y] using hy₁ s₁) (fun s₂ ↦ by simpa [y] using hy₂ s₂) s
  have hyz_ne : ∀ s k, 1 - y s * z k ≠ 0 := fun s k ↦
    Fin.addCases (fun s₁ ↦ by simpa [y] using hy₁z s₁ k)
      (fun s₂ ↦ by simpa [y] using hy₂z s₂ k) s
  have hxy_ne : ∀ r s, 1 - x r * y s ≠ 0 := fun r s ↦ Fin.addCases
    (fun r₁ ↦ Fin.addCases (fun s₁ ↦ by simpa [x, y] using hxy₁₁ r₁ s₁)
      (fun s₂ ↦ by simpa [x, y] using hxy₁₂ r₁ s₂) s)
    (fun r₂ ↦ Fin.addCases (fun s₁ ↦ by simpa [x, y] using hxy₂₁ r₂ s₁)
      (fun s₂ ↦ by simpa [x, y] using hxy₂₂ r₂ s₂) s) r
  have hε_all : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x r) (y s) (z k)‖ < ε :=
    fun r s k hk ↦ Fin.addCases
      (fun r₁ ↦ Fin.addCases (fun s₁ ↦ by simpa [x, y] using hε₁₁ r₁ s₁ k hk)
        (fun s₂ ↦ by simpa [x, y] using hε₁₂ r₁ s₂ k hk) s)
      (fun r₂ ↦ Fin.addCases (fun s₁ ↦ by simpa [x, y] using hε₂₁ r₂ s₁ k hk)
        (fun s₂ ↦ by simpa [x, y] using hε₂₂ r₂ s₂ k hk) s) r
  let r₀ : Fin (N₁ + N₂) := ⟨0, hNpos⟩
  let s₀_idx : Fin (M₁ + M₂) := ⟨0, hMpos⟩
  by_cases hq : q = 0
  · subst hq
    let A_fn : Fin (M₁ + M₂) → ℝ := fun s ↦ (1 + ‖x r₀ * y s‖) / ‖1 - x r₀ * y s‖
    let A : ℝ := 1 + ∑ s, (A_fn s + 1)
    let D : ℝ := 1 + ∑ s, (A_fn s + ‖y s‖⁻¹ * (A_fn s + 1))
    let E : ℝ := 2 + ∑ r, ‖x r‖⁻¹
    have hA1 : 1 ≤ A :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ by positivity)
    have hD1 : 1 ≤ D :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ by positivity)
    have hE1 : 1 ≤ E := by
      have hsum : (0 : ℝ) ≤ ∑ r, ‖x r‖⁻¹ := Finset.sum_nonneg fun r _ ↦ by positivity
      exact le_trans (by norm_num) (le_add_of_nonneg_right hsum)
    have hA_bound : ∀ s k, K₀ ≤ k → ‖(1 - y s * z k)⁻¹‖ ≤ A_fn s := fun s k hk ↦ by
      have hyz := hyz_ne s k
      have hyz' : 1 - z k * y s ≠ 0 := by rwa [mul_comm]
      have hid : (1 - x r₀ * y s) * (1 - y s * z k)⁻¹ =
          1 - x r₀ * y s * sixVertexCauchyConvAt 0 (x r₀) (y s) (z k) := by
        have hx0 : x r₀ ≠ 0 := by simpa using hx_ne r₀ k
        rw [sixVertexCauchyConvAt_def]
        field_simp [hx0, hyz, hyz']
        ring
      have hid' : (1 - y s * z k)⁻¹ =
          (1 - x r₀ * y s * sixVertexCauchyConvAt 0 (x r₀) (y s) (z k)) / (1 - x r₀ * y s) :=
        eq_div_of_mul_eq (hxy_ne r₀ s) (by rw [mul_comm, hid])
      rw [hid', norm_div]
      refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
      have hlt := le_of_lt (lt_trans (hε_all r₀ s k hk) hε1)
      have hns := norm_sub_le (1 : ℂ) (x r₀ * y s * sixVertexCauchyConvAt 0 (x r₀) (y s) (z k))
      rw [norm_one, norm_mul] at hns
      nlinarith [norm_nonneg (x r₀ * y s)]
    have hA_sum : ∀ s k, K₀ ≤ k → ‖(1 - y s * z k)⁻¹‖ + 1 ≤ A := fun s k hk ↦ by
      have := Finset.single_le_sum (f := fun s' ↦ A_fn s' + 1) (fun _ _ ↦ by positivity)
        (Finset.mem_univ s)
      dsimp [A]; linarith [hA_bound s k hk]
    have hD_sum : ∀ s k, K₀ ≤ k → (1 + ‖z k‖) * ‖(1 - y s * z k)⁻¹‖ ≤ D := fun s k hk ↦ by
      have hyz := hyz_ne s k
      have hys := hy_ne s
      have hyz' : 1 - z k * y s ≠ 0 := by rwa [mul_comm]
      have hzk : z k * (1 - y s * z k)⁻¹ = (y s)⁻¹ * ((1 - y s * z k)⁻¹ - 1) := by
        field_simp [hys, hyz, hyz']; ring
      have hns := norm_sub_le (1 - y s * z k)⁻¹ (1 : ℂ)
      rw [norm_one] at hns
      have h1 : ‖z k‖ * ‖(1 - y s * z k)⁻¹‖ ≤ ‖y s‖⁻¹ * (A_fn s + 1) := by
        rw [← norm_mul, hzk, norm_mul, norm_inv]
        exact mul_le_mul_of_nonneg_left (by linarith [hA_bound s k hk]) (by positivity)
      have := Finset.single_le_sum (f := fun s' ↦ A_fn s' + ‖y s'‖⁻¹ * (A_fn s' + 1))
        (fun _ _ ↦ by positivity) (Finset.mem_univ s)
      rw [add_mul, one_mul]; dsimp [D]; linarith [hA_bound s k hk]
    have hE_sum : ∀ r, 1 + ‖x r‖⁻¹ ≤ E := fun r ↦ by
      have := Finset.single_le_sum (f := fun r' ↦ ‖x r'‖⁻¹) (fun _ _ ↦ by positivity)
        (Finset.mem_univ r)
      dsimp [E]; linarith
    refine ⟨2 ^ (N₁ + N₂ + M₁ + M₂) * E ^ (N₁ + N₂) * A ^ (M₁ + M₂) * D ^ (M₁ + M₂),
      by positivity, fun k hk u₁ u₁' u₂ u₂' v₁ v₁' v₂ v₂' b₁ u₀ s₀ v₀ t₂ hbal ↦ ?_⟩
    have hu₁ := colTowerWeight_zero_q_undotted_le (x := x₁) (z₀ := z k) hE1
      (fun r ↦ by simpa [x] using hE_sum (Fin.castAdd N₂ r)) u₁ u₁' b₁ u₀
    have hu₂ := colTowerWeight_zero_q_undotted_le (x := x₂) (z₀ := z k) hE1
      (fun r ↦ by simpa [x] using hE_sum (Fin.natAdd N₁ r)) u₂ u₂' u₀ s₀
    have hyinv : ∀ s, 1 - y s * z k ≠ 0 → (y s)⁻¹ - z k ≠ 0 := fun s h h0 ↦ h (by
      have := hy_ne s
      calc
        1 - y s * z k = y s * ((y s)⁻¹ - z k) := by field_simp
        _ = 0 := by rw [h0, mul_zero])
    have hv₁ := colTowerWeight_zero_q_dotted_le (y' := fun s ↦ (y₁ s)⁻¹) (z₀ := z k) hA1 hD1
      (fun s ↦ by simpa [y] using hA_sum (Fin.castAdd M₂ s) k hk)
      (fun s ↦ by simpa [y] using hD_sum (Fin.castAdd M₂ s) k hk) (fun s ↦ inv_ne_zero (hy₁ s))
      (fun s ↦ by simpa [y] using hyinv (Fin.castAdd M₂ s) (by simpa [y] using hy₁z s k))
      v₁ v₁' s₀ v₀
    have hv₂ := colTowerWeight_zero_q_dotted_le (y' := fun s ↦ (y₂ s)⁻¹) (z₀ := z k) hA1 hD1
      (fun s ↦ by simpa [y] using hA_sum (Fin.natAdd M₁ s) k hk)
      (fun s ↦ by simpa [y] using hD_sum (Fin.natAdd M₁ s) k hk) (fun s ↦ inv_ne_zero (hy₂ s))
      (fun s ↦ by simpa [y] using hyinv (Fin.natAdd M₁ s) (by simpa [y] using hy₂z s k))
      v₂ v₂' v₀ t₂
    have hZpos : (1 + ‖z k‖) ≠ 0 := ne_of_gt (by linarith [norm_nonneg (z k)])
    have hmul : (1 + ‖z k‖) ^ (∑ r, (u₁ r : ℕ)) * (1 + ‖z k‖) ^ (∑ r, (u₂ r : ℕ)) *
        ((1 + ‖z k‖)⁻¹ ^ (∑ s, (1 - (v₁ s : ℕ))) *
          (1 + ‖z k‖)⁻¹ ^ (∑ s, (1 - (v₂ s : ℕ)))) = 1 := by
      rw [← pow_add, ← pow_add, hbal, ← mul_pow, mul_inv_cancel₀ hZpos, one_pow]
    calc
      _ ≤ (2 ^ N₁ * E ^ N₁ * (1 + ‖z k‖) ^ (∑ r, (u₁ r : ℕ))) *
            (2 ^ N₂ * E ^ N₂ * (1 + ‖z k‖) ^ (∑ r, (u₂ r : ℕ))) *
            (2 ^ M₁ * A ^ M₁ * D ^ M₁ * (1 + ‖z k‖)⁻¹ ^ (∑ s, (1 - (v₁ s : ℕ)))) *
            (2 ^ M₂ * A ^ M₂ * D ^ M₂ * (1 + ‖z k‖)⁻¹ ^ (∑ s, (1 - (v₂ s : ℕ)))) :=
          prod4_le_prod4 (norm_nonneg _) hu₁ (norm_nonneg _) hu₂
            (norm_nonneg _) hv₁ (norm_nonneg _) hv₂
      _ = 2 ^ (N₁ + N₂ + M₁ + M₂) * E ^ (N₁ + N₂) * A ^ (M₁ + M₂) * D ^ (M₁ + M₂) *
            ((1 + ‖z k‖) ^ (∑ r, (u₁ r : ℕ)) * (1 + ‖z k‖) ^ (∑ r, (u₂ r : ℕ)) *
              ((1 + ‖z k‖)⁻¹ ^ (∑ s, (1 - (v₁ s : ℕ))) *
                (1 + ‖z k‖)⁻¹ ^ (∑ s, (1 - (v₂ s : ℕ))))) := by
          simp only [pow_add]; ring
      _ = _ := by rw [hmul, mul_one]
  · have hx_bd : ∀ r, ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≥ K₀, ‖(x r - z k) / (x r - q * z k)‖ ≤ B :=
      fun r ↦
        let ⟨B, hB0, hB⟩ := exists_alpha_beta_bound_of_ne_zero hq (hxy_ne r s₀_idx)
          (hyz_ne s₀_idx) (hx_ne r) hε1 (fun k hk ↦ hε_all r s₀_idx k hk)
        ⟨B, hB0, fun k hk ↦ (hB k hk).2⟩
    have hy_bd :
        ∀ s, ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≥ K₀, ‖(1 - q * y s * z k) / (1 - y s * z k)‖ ≤ B :=
      fun s ↦
        let ⟨B, hB0, hB⟩ := exists_alpha_beta_bound_of_ne_zero hq (hxy_ne r₀ s)
          (hyz_ne s) (hx_ne r₀) hε1 (fun k hk ↦ hε_all r₀ s k hk)
        ⟨B, hB0, fun k hk ↦ (hB k hk).1⟩
    choose Bx hBx0 hBx using hx_bd
    choose By hBy0 hBy using hy_bd
    let Bmax : ℝ := 1 + ‖q‖ + (1 + ‖q‖) * (∑ r, Bx r) + ∑ s, By s
    have hBmax0 : 0 ≤ Bmax := by
      have h1 : (0 : ℝ) ≤ ∑ r, Bx r := Finset.sum_nonneg fun r _ ↦ hBx0 r
      have h2 : (0 : ℝ) ≤ ∑ s, By s := Finset.sum_nonneg fun s _ ↦ hBy0 s
      have h3 : (0 : ℝ) ≤ (1 + ‖q‖) * ∑ r, Bx r := mul_nonneg (by positivity) h1
      exact add_nonneg (add_nonneg (by positivity) h3) h2
    refine ⟨(2 : ℝ) ^ (N₁ + N₂ + M₁ + M₂) * Bmax ^ (N₁ + N₂ + M₁ + M₂),
      by positivity, fun k hk u₁ u₁' u₂ u₂' v₁ v₁' v₂ v₂' b₁ u₀ s₀ v₀ t₂ _ ↦ ?_⟩
    have hw_x : ∀ r i j l m, ‖(sixVertexWeights q).weight (x r) (z k) i j l m‖ ≤ Bmax :=
      fun r i j l m ↦ by
        have h1 := sixVertexWeights_norm_le q (x r) (z k) i j l m
        have h2 : (1 + ‖q‖) * ‖(x r - z k) / (x r - q * z k)‖ ≤ (1 + ‖q‖) * ∑ r', Bx r' :=
          mul_le_mul_of_nonneg_left
            (le_trans (hBx r k hk) (Finset.single_le_sum (fun r' _ ↦ hBx0 r') (Finset.mem_univ r)))
            (by positivity)
        have h3 : (0 : ℝ) ≤ ∑ s, By s := Finset.sum_nonneg fun s _ ↦ hBy0 s
        calc
          ‖(sixVertexWeights q).weight (x r) (z k) i j l m‖
              ≤ 1 + (1 + ‖q‖) * ‖(x r - z k) / (x r - q * z k)‖ := h1
          _ ≤ 1 + (1 + ‖q‖) * ∑ r', Bx r' := add_le_add_right h2 1
          _ ≤ 1 + ‖q‖ + (1 + ‖q‖) * ∑ r', Bx r' := by linarith [norm_nonneg q]
          _ ≤ Bmax := le_add_of_nonneg_right h3
    have hw_y : ∀ s i j l m,
        ‖(sixVertexDotWeights q).weight (y s)⁻¹ (z k) i j l m‖ ≤ Bmax :=
      fun s i j l m ↦ by
        have h1 := sixVertexDotWeights_norm_le (q := q) (hy_ne s) (hyz_ne s k) i j l m
        have h2 : ‖(1 - q * y s * z k) / (1 - y s * z k)‖ ≤ ∑ s', By s' :=
          le_trans (hBy s k hk) (Finset.single_le_sum (fun s' _ ↦ hBy0 s') (Finset.mem_univ s))
        have h3 : (0 : ℝ) ≤ (1 + ‖q‖) * ∑ r, Bx r :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ hBx0 r)
        calc
          ‖(sixVertexDotWeights q).weight (y s)⁻¹ (z k) i j l m‖
              ≤ 1 + ‖q‖ + ‖(1 - q * y s * z k) / (1 - y s * z k)‖ := h1
          _ ≤ 1 + ‖q‖ + ∑ s', By s' := add_le_add_right h2 (1 + ‖q‖)
          _ ≤ Bmax := by
              rw [show Bmax = (1 + ‖q‖ + ∑ s', By s') + (1 + ‖q‖) * ∑ r, Bx r from by
                dsimp [Bmax]; ring]
              exact le_add_of_nonneg_right h3
    have hu₁ := colTowerWeight_norm_le_of_entry_bound (x := x₁) hBmax0
      (fun r i j l m ↦ by simpa [x] using hw_x (Fin.castAdd N₂ r) i j l m) u₁ u₁' b₁ u₀
    have hu₂ := colTowerWeight_norm_le_of_entry_bound (x := x₂) hBmax0
      (fun r i j l m ↦ by simpa [x] using hw_x (Fin.natAdd N₁ r) i j l m) u₂ u₂' u₀ s₀
    have hv₁ := colTowerWeight_norm_le_of_entry_bound (x := fun s ↦ (y₁ s)⁻¹) hBmax0
      (fun s i j l m ↦ by simpa [y] using hw_y (Fin.castAdd M₂ s) i j l m) v₁ v₁' s₀ v₀
    have hv₂ := colTowerWeight_norm_le_of_entry_bound (x := fun s ↦ (y₂ s)⁻¹) hBmax0
      (fun s i j l m ↦ by simpa [y] using hw_y (Fin.natAdd M₁ s) i j l m) v₂ v₂' v₀ t₂
    calc
      _ ≤ ((2 : ℝ) ^ N₁ * Bmax ^ N₁) * ((2 : ℝ) ^ N₂ * Bmax ^ N₂) *
            ((2 : ℝ) ^ M₁ * Bmax ^ M₁) * ((2 : ℝ) ^ M₂ * Bmax ^ M₂) :=
          prod4_le_prod4 (norm_nonneg _) hu₁ (norm_nonneg _) hu₂
            (norm_nonneg _) hv₁ (norm_nonneg _) hv₂
      _ = (2 : ℝ) ^ (N₁ + N₂ + M₁ + M₂) * Bmax ^ (N₁ + N₂ + M₁ + M₂) := by
          simp only [pow_add]; ring

/-- Diagonal column-tower weight with `0` bottom and top states in a conserving vertex model. -/
theorem colTowerWeight_diag_bot_top_zero {n N : ℕ} {w : VertexWeights (n + 1) ℂ}
    (hc : w.IsConserving) (a : Fin N → Fin (n + 1)) (x : Fin N → ℂ) (z₀ : ℂ) :
    colTowerWeight w a a x z₀ 0 0 = ∏ r : Fin N, w.weight (x r) z₀ 0 (a r) 0 (a r) := by
  induction N with
  | zero => rw [colTowerWeight_zero]; simp
  | succ N ih =>
    rw [colTowerWeight_succ, Fin.prod_univ_succ, Finset.sum_eq_single (0 : Fin (n + 1))]
    · rw [ih]; rfl
    · intro u _ hu0
      have hne : ((0 : Fin (n + 1)) : ℕ) + (a 0 : ℕ) ≠ (u : ℕ) + (a 0 : ℕ) := by
        have h : (u : ℕ) ≠ 0 := fun h0 ↦ hu0 (Fin.ext h0)
        simp only [Fin.val_zero]; omega
      rw [hc.eq_zero_of_ne hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ (0 : Fin (n + 1))) h

/-- Exponential contraction of the four-block diagonal column-tower product under tail geometric
decay of `sixVertexCauchyConvAt`. -/
theorem split_diagonal_tower_norm_le {N₁ N₂ M₁ M₂ : ℕ} {q : ℂ}
    {x₁ : Fin N₁ → ℂ} {x₂ : Fin N₂ → ℂ} {y₁ : Fin M₁ → ℂ} {y₂ : Fin M₂ → ℂ} {z : ℕ → ℂ}
    {K₀ : ℕ} {ε : ℝ}
    (hε₁₁ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₁ r) (y₁ s) (z k)‖ < ε)
    (hε₁₂ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₁ r) (y₂ s) (z k)‖ < ε)
    (hε₂₁ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₂ r) (y₁ s) (z k)‖ < ε)
    (hε₂₂ : ∀ r s k, K₀ ≤ k → ‖sixVertexCauchyConvAt q (x₂ r) (y₂ s) (z k)‖ < ε)
    (hy₁ : ∀ s, y₁ s ≠ 0) (hy₂ : ∀ s, y₂ s ≠ 0)
    (hy₁z : ∀ s k, 1 - y₁ s * z k ≠ 0) (hy₂z : ∀ s k, 1 - y₂ s * z k ≠ 0)
    {k : ℕ} (hk : K₀ ≤ k)
    (u₁ : Fin N₁ → Fin 2) (u₂ : Fin N₂ → Fin 2) (v₁ : Fin M₁ → Fin 2) (v₂ : Fin M₂ → Fin 2)
    (hbal : (∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ)) =
      (∑ s, (1 - (v₁ s : ℕ))) + (∑ s, (1 - (v₂ s : ℕ)))) :
    ‖colTowerWeight (sixVertexWeights q) u₁ u₁ x₁ (z k) 0 0 *
      colTowerWeight (sixVertexWeights q) u₂ u₂ x₂ (z k) 0 0 *
      colTowerWeight (sixVertexDotWeights q) v₁ v₁ (fun s ↦ (y₁ s)⁻¹) (z k) 0 0 *
      colTowerWeight (sixVertexDotWeights q) v₂ v₂ (fun s ↦ (y₂ s)⁻¹) (z k) 0 0‖ ≤
      ε ^ ((∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ))) := by
  rw [colTowerWeight_diag_bot_top_zero (n := 1) (sixVertexWeights_isConserving q),
    colTowerWeight_diag_bot_top_zero (n := 1) (sixVertexWeights_isConserving q),
    colTowerWeight_diag_bot_top_zero (n := 1) (sixVertexDotWeights_isConserving q),
    colTowerWeight_diag_bot_top_zero (n := 1) (sixVertexDotWeights_isConserving q)]
  set sU : ℕ := (∑ r, (u₁ r : ℕ)) + (∑ r, (u₂ r : ℕ))
  by_cases hs0 : sU = 0
  · have hu₁ : ∀ r, u₁ r = 0 := fun r ↦ Fin.ext
      (Finset.sum_eq_zero_iff.mp (by omega : ∑ r, (u₁ r : ℕ) = 0) r (Finset.mem_univ r))
    have hu₂ : ∀ r, u₂ r = 0 := fun r ↦ Fin.ext
      (Finset.sum_eq_zero_iff.mp (by omega : ∑ r, (u₂ r : ℕ) = 0) r (Finset.mem_univ r))
    have hv₁ : ∀ s, v₁ s = 1 := fun s ↦ Fin.ext (by
      have := Finset.sum_eq_zero_iff.mp (by omega : ∑ s, (1 - (v₁ s : ℕ)) = 0)
        s (Finset.mem_univ s)
      have := (v₁ s).2; omega)
    have hv₂ : ∀ s, v₂ s = 1 := fun s ↦ Fin.ext (by
      have := Finset.sum_eq_zero_iff.mp (by omega : ∑ s, (1 - (v₂ s : ℕ)) = 0)
        s (Finset.mem_univ s)
      have := (v₂ s).2; omega)
    simp [hu₁, hu₂, hv₁, hv₂, hs0]
  · let β : Fin N₁ ⊕ Fin N₂ → ℂ := Sum.elim (fun r ↦ (x₁ r - z k) / (x₁ r - q * z k))
      (fun r ↦ (x₂ r - z k) / (x₂ r - q * z k))
    let α : Fin M₁ ⊕ Fin M₂ → ℂ := Sum.elim (fun s ↦ (1 - q * y₁ s * z k) / (1 - y₁ s * z k))
      (fun s ↦ (1 - q * y₂ s * z k) / (1 - y₂ s * z k))
    let U : Finset (Fin N₁ ⊕ Fin N₂) := Finset.univ.filter fun r ↦ Sum.elim u₁ u₂ r = 1
    let V : Finset (Fin M₁ ⊕ Fin M₂) := Finset.univ.filter fun s ↦ Sum.elim v₁ v₂ s = 0
    have hU : U.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hE
      have hm : ∀ r, Sum.elim u₁ u₂ r ≠ 1 := fun r hr ↦
        hE ▸ Finset.notMem_empty r <| Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
      have h1 : ∀ r, (u₁ r : ℕ) = 0 := fun r ↦ by
        have := (u₁ r).2; have : (u₁ r : ℕ) ≠ 1 := fun h ↦ hm (Sum.inl r) (Fin.ext h); omega
      have h2 : ∀ r, (u₂ r : ℕ) = 0 := fun r ↦ by
        have := (u₂ r).2; have : (u₂ r : ℕ) ≠ 1 := fun h ↦ hm (Sum.inr r) (Fin.ext h); omega
      exact hs0 (by simp [sU, h1, h2])
    have hV : V.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hE
      have hm : ∀ s, Sum.elim v₁ v₂ s ≠ 0 := fun s hs ↦
        hE ▸ Finset.notMem_empty s <| Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩
      have h1 : ∀ s, 1 - (v₁ s : ℕ) = 0 := fun s ↦ by
        have := (v₁ s).2; have : (v₁ s : ℕ) ≠ 0 := fun h ↦ hm (Sum.inl s) (Fin.ext h); omega
      have h2 : ∀ s, 1 - (v₂ s : ℕ) = 0 := fun s ↦ by
        have := (v₂ s).2; have : (v₂ s : ℕ) ≠ 0 := fun h ↦ hm (Sum.inr s) (Fin.ext h); omega
      exact hs0 (by simp [sU, hbal, h1, h2])
    obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image U (fun r ↦ ‖β r‖) hU
    obtain ⟨s₀, _, hs₀_max⟩ := Finset.exists_max_image V (fun s ↦ ‖α s‖) hV
    have hdot_eq : ∀ y : ℂ, y ≠ 0 → 1 - y * z k ≠ 0 →
        (y⁻¹ - q * z k) / (y⁻¹ - z k) = (1 - q * y * z k) / (1 - y * z k) := fun y hy hyz ↦ by
      have hyz' : 1 - z k * y ≠ 0 := by rwa [mul_comm]
      have hinv : y⁻¹ - z k ≠ 0 := fun h0 ↦
        hyz (by
          calc
            1 - y * z k = y * (y⁻¹ - z k) := by field_simp
            _ = 0 := by rw [h0, mul_zero])
      field_simp [hy, hinv, hyz, hyz']
    have hu_bd : ∀ {K' : ℕ} (x' : Fin K' → ℂ) (u' : Fin K' → Fin 2),
        (∀ r, u' r = 1 → ‖(x' r - z k) / (x' r - q * z k)‖ ≤ ‖β r₀‖) →
        ‖∏ r, (sixVertexWeights q).weight (x' r) (z k) 0 (u' r) 0 (u' r)‖ ≤
          ‖β r₀‖ ^ (∑ r, (u' r : ℕ)) := fun {K'} x' u' hin ↦ by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ ?_
      rcases fin2_eq_zero_or_one (u' r) with hr | hr <;> rw [hr]
      · simp
      · simp only [sixVertexWeights_0101, Fin.val_one, pow_one]; exact hin r hr
    have hv_bd : ∀ {K' : ℕ} (y' : Fin K' → ℂ) (v' : Fin K' → Fin 2),
        (∀ s, y' s ≠ 0) → (∀ s, 1 - y' s * z k ≠ 0) →
        (∀ s, v' s = 0 → ‖(1 - q * y' s * z k) / (1 - y' s * z k)‖ ≤ ‖α s₀‖) →
        ‖∏ s, (sixVertexDotWeights q).weight (y' s)⁻¹ (z k) 0 (v' s) 0 (v' s)‖ ≤
          ‖α s₀‖ ^ (∑ s, (1 - (v' s : ℕ))) := fun {K'} y' v' hy' hyz' hin ↦ by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ ?_
      rcases fin2_eq_zero_or_one (v' s) with hs | hs <;> rw [hs]
      · simp only [sixVertexDotWeights_0000, Fin.val_zero, Nat.sub_zero, pow_one,
          hdot_eq (y' s) (hy' s) (hyz' s)]; exact hin s hs
      · simp
    have hp1 := hu_bd x₁ u₁ fun r hr ↦
      hr₀_max (Sum.inl r) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hr]⟩)
    have hp2 := hu_bd x₂ u₂ fun r hr ↦
      hr₀_max (Sum.inr r) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hr]⟩)
    have hq1 := hv_bd y₁ v₁ hy₁ (fun s ↦ hy₁z s k) fun s hs ↦
      hs₀_max (Sum.inl s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs]⟩)
    have hq2 := hv_bd y₂ v₂ hy₂ (fun s ↦ hy₂z s k) fun s hs ↦
      hs₀_max (Sum.inr s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hs]⟩)
    have hαβ : ‖α s₀‖ * ‖β r₀‖ ≤ ε := by
      rw [← norm_mul]
      rcases r₀ with r₁ | r₂ <;> rcases s₀ with s₁ | s₂
      · exact le_of_lt (by simpa [sixVertexCauchyConvAt_def, α, β] using hε₁₁ r₁ s₁ k hk)
      · exact le_of_lt (by simpa [sixVertexCauchyConvAt_def, α, β] using hε₁₂ r₁ s₂ k hk)
      · exact le_of_lt (by simpa [sixVertexCauchyConvAt_def, α, β] using hε₂₁ r₂ s₁ k hk)
      · exact le_of_lt (by simpa [sixVertexCauchyConvAt_def, α, β] using hε₂₂ r₂ s₂ k hk)
    calc
      ‖_‖ = ‖∏ r, (sixVertexWeights q).weight (x₁ r) (z k) 0 (u₁ r) 0 (u₁ r)‖ *
            ‖∏ r, (sixVertexWeights q).weight (x₂ r) (z k) 0 (u₂ r) 0 (u₂ r)‖ *
            (‖∏ s, (sixVertexDotWeights q).weight (y₁ s)⁻¹ (z k) 0 (v₁ s) 0 (v₁ s)‖ *
              ‖∏ s, (sixVertexDotWeights q).weight (y₂ s)⁻¹ (z k) 0 (v₂ s) 0 (v₂ s)‖) := by
          simp only [norm_mul, mul_assoc]
      _ ≤ (‖β r₀‖ ^ (∑ r, (u₁ r : ℕ)) * ‖β r₀‖ ^ (∑ r, (u₂ r : ℕ))) *
            (‖α s₀‖ ^ (∑ s, (1 - (v₁ s : ℕ))) * ‖α s₀‖ ^ (∑ s, (1 - (v₂ s : ℕ)))) :=
          mul_le_mul (mul_le_mul hp1 hp2 (norm_nonneg _) (by positivity))
            (mul_le_mul hq1 hq2 (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = (‖α s₀‖ * ‖β r₀‖) ^ sU := by
          rw [← pow_add, ← pow_add, ← hbal, mul_comm ‖α s₀‖ ‖β r₀‖, mul_pow]
      _ ≤ ε ^ sU := pow_le_pow_left₀ (by positivity) hαβ sU

/-- Partition function of an `L`-column strip starting at column `m` with left state `a`, right
state `u`, row parameters `x`, column parameters `z`, and bottom/top boundary sequences `bot`
and `top`. -/
def colStripWeight {d : ℕ} {K : Type*} [Semiring K] (w : VertexWeights d K)
    {M : ℕ} : ℕ → ℕ → (Fin M → Fin d) → (Fin M → Fin d) → (Fin M → K) → (ℕ → K) →
      (ℕ → Fin d) → (ℕ → Fin d) → K
  | 0, _, a, u, _, _, _, _ => if a = u then 1 else 0
  | L + 1, m, a, u, x, z, bot, top =>
    ∑ c : Fin M → Fin d,
      colTowerWeight w a c x (z m) (bot m) (top m) *
        colStripWeight w L (m + 1) c u x z bot top

/-- Definitional unfolding of `colStripWeight`. -/
theorem colStripWeight_def {d : ℕ} {K : Type*} [Semiring K] (w : VertexWeights d K) {M : ℕ} :
    colStripWeight (M := M) w =
      fun L m a u x z bot top ↦
        match L with
        | 0 => if a = u then 1 else 0
        | L + 1 =>
          ∑ c : Fin M → Fin d,
            colTowerWeight w a c x (z m) (bot m) (top m) *
              colStripWeight w L (m + 1) c u x z bot top := by
  funext L
  cases L <;> rfl

/-- Zero-width evaluation of `colStripWeight`. -/
@[simp]
theorem colStripWeight_zero {d : ℕ} {K : Type*} [Semiring K] (w : VertexWeights d K)
    {M : ℕ} (m : ℕ) (a u : Fin M → Fin d) (x : Fin M → K) (z : ℕ → K)
    (bot top : ℕ → Fin d) :
    colStripWeight w 0 m a u x z bot top = if a = u then 1 else 0 := by
  rfl

/-- Column-by-column recurrence for `colStripWeight`. -/
@[simp]
theorem colStripWeight_succ {d : ℕ} {K : Type*} [Semiring K] (w : VertexWeights d K)
    {M : ℕ} (L m : ℕ) (a u : Fin M → Fin d) (x : Fin M → K) (z : ℕ → K)
    (bot top : ℕ → Fin d) :
    colStripWeight w (L + 1) m a u x z bot top =
      ∑ c : Fin M → Fin d,
        colTowerWeight w a c x (z m) (bot m) (top m) *
          colStripWeight w L (m + 1) c u x z bot top := by
  rfl

private theorem multiRowFinOp_zero_eq {d M : ℕ} {K : Type*} [CommSemiring K]
    (w : VertexWeights d K) (b : Fin d) (a : Fin M → Fin d) (x : Fin M → K)
    (z : Fin 0 → K) (bot top : Fin 0 → Fin d) :
    w.multiRowFinOp 0 b a x z bot top = if a = fun _ ↦ b then 1 else 0 := by
  induction M with
  | zero =>
    rw [VertexWeights.multiRowFinOp_zero, Matrix.one_apply]
    simp [Subsingleton.elim bot top, Subsingleton.elim a (fun _ ↦ b)]
  | succ M ih =>
    have hbot : bot = default := Subsingleton.elim _ _
    rw [hbot] at ih ⊢
    rw [VertexWeights.multiRowFinOp_succ, Matrix.mul_apply, Fintype.sum_unique,
      VertexWeights.rowOp_apply, VertexWeights.rowWeight_zero, ih (a ∘ Fin.succ)]
    by_cases h1 : a 0 = b <;> by_cases h2 : a ∘ Fin.succ = fun _ ↦ b
    · have ha : a = fun _ ↦ b := funext (Fin.cases h1 fun r ↦ congr_fun h2 r)
      rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
        ite_eq_left_iff.mpr fun h ↦ (h ha).elim, mul_one]
    · have ha : a ≠ fun _ ↦ b := fun h ↦ h2 (funext fun r ↦ congr_fun h r.succ)
      rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (ha h).elim, mul_zero]
    · have ha : a ≠ fun _ ↦ b := fun h ↦ h1 (congr_fun h 0)
      rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_left_iff.mpr fun h ↦ (h h2).elim,
        ite_eq_right_iff.mpr fun h ↦ (ha h).elim, zero_mul]
    · have ha : a ≠ fun _ ↦ b := fun h ↦ h1 (congr_fun h 0)
      rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (ha h).elim, zero_mul]

private theorem multiRowFinOp_eq_colStripWeight {d : ℕ} {K : Type*} [CommSemiring K]
    (w : VertexWeights d K) {M : ℕ} (L m : ℕ) (b : Fin d) (a : Fin M → Fin d)
    (x : Fin M → K) (z : ℕ → K) (bot top : ℕ → Fin d) :
    w.multiRowFinOp L b a x (fun k ↦ z (m + k.1)) (fun k ↦ bot (m + k.1))
        (fun k ↦ top (m + k.1)) =
      colStripWeight w L m a (fun _ ↦ b) x z bot top := by
  induction L generalizing m a with
  | zero => rw [multiRowFinOp_zero_eq, colStripWeight_zero]
  | succ L ih =>
    rw [multiRowFinOp_col_succ, colStripWeight_succ]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hz : ((fun k : Fin (L + 1) ↦ z (m + k.1)) ∘ Fin.succ) = fun k ↦ z (m + 1 + k.1) :=
      funext fun k ↦ congrArg z (by simp only [Fin.val_succ]; omega)
    have hb : ((fun k : Fin (L + 1) ↦ bot (m + k.1)) ∘ Fin.succ) =
        fun k ↦ bot (m + 1 + k.1) :=
      funext fun k ↦ congrArg bot (by simp only [Fin.val_succ]; omega)
    have ht : ((fun k : Fin (L + 1) ↦ top (m + k.1)) ∘ Fin.succ) =
        fun k ↦ top (m + 1 + k.1) :=
      funext fun k ↦ congrArg top (by simp only [Fin.val_succ]; omega)
    simp only [Fin.val_zero, add_zero]
    rw [hz, hb, ht, ih (m + 1) c]

private theorem colStripWeight_add {d : ℕ} {K : Type*} [CommSemiring K]
    (w : VertexWeights d K) {M : ℕ} (L₁ L₂ m : ℕ) (a u : Fin M → Fin d)
    (x : Fin M → K) (z : ℕ → K) (bot top : ℕ → Fin d) :
    colStripWeight w (L₁ + L₂) m a u x z bot top =
      ∑ c : Fin M → Fin d,
        colStripWeight w L₁ m a c x z bot top *
          colStripWeight w L₂ (m + L₁) c u x z bot top := by
  induction L₁ generalizing m a with
  | zero =>
    rw [Nat.zero_add, Nat.add_zero]
    simp only [colStripWeight_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  | succ L₁ ih =>
    rw [Nat.succ_add, colStripWeight_succ]
    simp_rw [colStripWeight_succ]
    simp_rw [ih (m + 1), Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [show m + 1 + L₁ = m + (L₁ + 1) from by omega, mul_assoc]

/-- Decomposition of an `(m + d')`-column finite multi-row transfer operator entry into a prefix
column strip of width `m` followed by a `d'`-column transfer operator entry. -/
theorem multiRowFinOp_add_split {d : ℕ} {K : Type*} [CommSemiring K]
    (w : VertexWeights d K) {M : ℕ} (m d' : ℕ) (b : Fin d) (I : Fin M → Fin d)
    (x : Fin M → K) (z : ℕ → K) (bot top : ℕ → Fin d) :
    w.multiRowFinOp (m + d') b I x (fun k ↦ z k.1) (fun k ↦ bot k.1) (fun k ↦ top k.1) =
      ∑ u : Fin M → Fin d,
        colStripWeight w m 0 I u x z bot top *
          w.multiRowFinOp d' b u x (fun k ↦ z (m + k.1)) (fun k ↦ bot (m + k.1))
            (fun k ↦ top (m + k.1)) := by
  rw [show (fun k : Fin (m + d') ↦ z k.1) = fun k ↦ z (0 + k.1) from by simp,
    show (fun k : Fin (m + d') ↦ bot k.1) = fun k ↦ bot (0 + k.1) from by simp,
    show (fun k : Fin (m + d') ↦ top k.1) = fun k ↦ top (0 + k.1) from by simp,
    multiRowFinOp_eq_colStripWeight, colStripWeight_add, zero_add]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [multiRowFinOp_eq_colStripWeight]

/-- Congruence of `colStripWeight w L m` in boundary sequences agreeing on `[m, m + L)`. -/
theorem colStripWeight_congr {d : ℕ} {K : Type*} [Semiring K]
    (w : VertexWeights d K) {M : ℕ} :
    ∀ (L m : ℕ) (a u : Fin M → Fin d) (x : Fin M → K) (z : ℕ → K)
      {bot₁ bot₂ top₁ top₂ : ℕ → Fin d},
      (∀ j < L, bot₁ (m + j) = bot₂ (m + j) ∧ top₁ (m + j) = top₂ (m + j)) →
      colStripWeight w L m a u x z bot₁ top₁ = colStripWeight w L m a u x z bot₂ top₂ := by
  intro L
  induction L with
  | zero => intros; rfl
  | succ L ih =>
    intro m a u x z bot₁ bot₂ top₁ top₂ h
    rw [colStripWeight_succ, colStripWeight_succ]
    have h0 := h 0 (Nat.zero_lt_succ L)
    simp only [add_zero] at h0
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [h0.1, h0.2]
    congr 1
    exact ih (m + 1) c u x z fun j hj ↦ by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (Nat.succ_lt_succ hj)

/-- Weight conservation across a column strip of width `L` starting at column `m`. -/
theorem colStripWeight_conserving {d : ℕ} {K : Type*} [Semiring K]
    {w : VertexWeights d K} (hc : w.IsConserving) {M : ℕ} :
    ∀ (L m : ℕ) (a u : Fin M → Fin d) (x : Fin M → K) (z : ℕ → K)
      (bot top : ℕ → Fin d),
      colStripWeight w L m a u x z bot top ≠ 0 →
      (∑ r, (a r : ℕ)) + (∑ k ∈ Finset.range L, (bot (m + k) : ℕ)) =
        (∑ r, (u r : ℕ)) + (∑ k ∈ Finset.range L, (top (m + k) : ℕ)) := by
  intro L
  induction L with
  | zero =>
    intro m a u x z bot top hne
    rw [colStripWeight_zero] at hne
    have hau : a = u := by
      by_contra h
      exact hne (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)
    subst hau
    simp
  | succ L ih =>
    intro m a u x z bot top hne
    rw [colStripWeight_succ] at hne
    obtain ⟨c, _, hc0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : (bot m : ℕ) + ∑ r, (a r : ℕ) = (top m : ℕ) + ∑ r, (c r : ℕ) := by
      by_contra h
      exact left_ne_zero_of_mul hc0 (colTowerWeight_eq_zero_of_ne hc a c x (z m) h)
    have h2 := ih (m + 1) c u x z bot top (right_ne_zero_of_mul hc0)
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hb : ∑ k ∈ Finset.range L, (bot (m + (k + 1)) : ℕ) =
        ∑ k ∈ Finset.range L, (bot (m + 1 + k) : ℕ) :=
      Finset.sum_congr rfl fun k _ ↦ congrArg (fun n ↦ (bot n : ℕ)) (by omega)
    have ht : ∑ k ∈ Finset.range L, (top (m + (k + 1)) : ℕ) =
        ∑ k ∈ Finset.range L, (top (m + 1 + k) : ℕ) :=
      Finset.sum_congr rfl fun k _ ↦ congrArg (fun n ↦ (top n : ℕ)) (by omega)
    rw [hb, ht]
    simp only [add_zero] at *
    omega

/-- View a `1`-bounded string as an infinite sequence `ℕ → Fin 2`. -/
def strFn (S : BoundedString 1) (k : ℕ) : Fin 2 :=
  ⟨S k, Nat.lt_succ_of_le (S.apply_le k)⟩

/-- Definitional unfolding of `strFn`. -/
theorem strFn_def (S : BoundedString 1) (k : ℕ) :
    strFn S k = ⟨S k, Nat.lt_succ_of_le (S.apply_le k)⟩ := by
  rfl

/-- Evaluation of `strFn` on the zero string. -/
@[simp]
theorem strFn_zero (k : ℕ) : strFn 0 k = 0 := by
  rfl

/-- Every entry of `strFn S` at or beyond `S.supportBound` vanishes. -/
theorem strFn_eq_zero_of_supportBound_le {S : BoundedString 1} {m : ℕ}
    (hm : S.supportBound ≤ m) (k : ℕ) : strFn S (m + k) = 0 :=
  Fin.ext (BoundedString.apply_eq_zero_of_supportBound_le (le_trans hm (Nat.le_add_right m k)))

end StripDecay

end Combinatorics
