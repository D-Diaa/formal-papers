/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rank-One Semidefinite Relaxation Exactness on the Unit Sphere

For real symmetric matrices `A₁, A₂ : Matrix n n ℝ`, this module establishes two-quadratic joint
domination on the Euclidean unit sphere via a planar Bloch-circle ray-intersection reduction,
spectral convex-combination domination for trace-one positive-semidefinite matrices, feasibility
equivalence, attainment, zero relaxation gap, and rank-one solution recovery for trace-one
semidefinite programs with a single homogeneous quadratic inequality constraint.

## Main declarations

- **Two-quadratic joint domination (`Matrix`)**:
  `Matrix.exists_unit_quad_ge_of_convex_comb`,
  `Matrix.exists_unit_quad_ge_of_finset_convex_comb`,
  `Matrix.PosSemidef.exists_unit_quad_ge_of_trace_one`.
- **Feasibility, attainment, exactness & rank-one recovery (`Matrix`)**:
  `Matrix.rankOneSDP_nonempty_iff`,
  `Matrix.exists_isGreatest_rankOneSDP`,
  `Matrix.rankOneSDP_sSup_eq`,
  `Matrix.PosSemidef.exists_unit_isGreatest_of_isGreatest_rankOneSDP`.
- **Concrete `Fin 2` non-commuting witness (`Matrix`)**:
  `Matrix.rankOneSDP_fin_two_witness`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Matrix

/-! ### 1. Two-Quadratic Joint Domination and Trace-One PSD Spectral Reduction -/

section TwoFormDomination

private lemma inner_toEuclideanLin_symm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ n) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := by
  rw [real_inner_comm,
    (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hA)) y x]

private lemma inner_toEuclideanLin_eq_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, toEuclideanLin, toLpLin_apply, RCLike.inner_apply,
    conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma trace_mul_vecMulVec_self {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    (A * vecMulVec x.ofLp x.ofLp).trace = ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_vecMulVec_self {n : Type*} [Fintype n] (x : EuclideanSpace ℝ n) :
    (vecMulVec x.ofLp x.ofLp).trace = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Real.norm_eq_abs, ← sq, sq_abs]

private lemma exists_dir_dot_nonneg_pair (v₁ v₂ : ℝ × ℝ) :
    ∃ d : ℝ × ℝ, 0 < d.1 ^ 2 + d.2 ^ 2 ∧
      0 ≤ v₁.1 * d.1 + v₁.2 * d.2 ∧ 0 ≤ v₂.1 * d.1 + v₂.2 * d.2 := by
  by_cases hv₁ : v₁.1 = 0 ∧ v₁.2 = 0
  · by_cases hv₂ : v₂.1 = 0 ∧ v₂.2 = 0
    · exact ⟨(1, 0), by norm_num, by simp [hv₁.1, hv₁.2], by simp [hv₂.1, hv₂.2]⟩
    · refine ⟨v₂, ?_, by simp [hv₁.1, hv₁.2],
        by nlinarith [mul_self_nonneg v₂.1, mul_self_nonneg v₂.2]⟩
      rcases not_and_or.mp hv₂ with h | h
      · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr h)
  · have hpos : 0 < (-v₁.2) ^ 2 + v₁.1 ^ 2 := by
      rcases not_and_or.mp hv₁ with h | h
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.mpr h)
      · exact add_pos_of_pos_of_nonneg (sq_pos_iff.mpr (neg_ne_zero.mpr h)) (sq_nonneg _)
    by_cases hdot : 0 ≤ v₂.1 * (-v₁.2) + v₂.2 * v₁.1
    · exact ⟨(-v₁.2, v₁.1), hpos, by ring_nf; exact le_rfl, hdot⟩
    · refine ⟨(v₁.2, -v₁.1), by linarith, by ring_nf; exact le_rfl, ?_⟩
      linarith

private lemma exists_nonneg_step_unit_circle {p d : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 ≤ 1) (hd : 0 < d.1 ^ 2 + d.2 ^ 2) :
    ∃ t : ℝ, 0 ≤ t ∧ (p.1 + t * d.1) ^ 2 + (p.2 + t * d.2) ^ 2 = 1 := by
  set a : ℝ := d.1 ^ 2 + d.2 ^ 2
  set b : ℝ := p.1 * d.1 + p.2 * d.2
  set c : ℝ := 1 - (p.1 ^ 2 + p.2 ^ 2)
  have hc : 0 ≤ c := sub_nonneg.mpr hp
  have hdisc_ge : b ^ 2 ≤ b ^ 2 + a * c := le_add_of_nonneg_right (mul_nonneg hd.le hc)
  have hdisc_nn : 0 ≤ b ^ 2 + a * c := (sq_nonneg b).trans hdisc_ge
  have hb_le : b ≤ Real.sqrt (b ^ 2 + a * c) := by
    calc b ≤ |b| := le_abs_self b
      _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
      _ ≤ Real.sqrt (b ^ 2 + a * c) := Real.sqrt_le_sqrt hdisc_ge
  set t : ℝ := (Real.sqrt (b ^ 2 + a * c) - b) / a
  have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.mpr hb_le) hd.le
  have hat : a * t + b = Real.sqrt (b ^ 2 + a * c) := by
    rw [mul_div_cancel₀ _ hd.ne', sub_add_cancel]
  have hsq : (a * t + b) ^ 2 = b ^ 2 + a * c := by
    rw [hat, Real.sq_sqrt hdisc_nn]
  have hmul : a * ((p.1 + t * d.1) ^ 2 + (p.2 + t * d.2) ^ 2 - 1) = 0 := by
    have hid : a * ((p.1 + t * d.1) ^ 2 + (p.2 + t * d.2) ^ 2 - 1) =
        (a * t + b) ^ 2 - (b ^ 2 + a * c) := by
      dsimp [a, b, c]; ring
    rw [hid, hsq, sub_self]
  exact ⟨t, ht_nonneg, sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd.ne')⟩

private lemma exists_bloch_lift (q : ℝ × ℝ) (hq : q.1 ^ 2 + q.2 ^ 2 = 1) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ c ^ 2 - s ^ 2 = q.1 ∧ 2 * c * s = q.2 := by
  have hq1_sq : q.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg q.2]
  have hq1_ge : -1 ≤ q.1 := by nlinarith
  have hq1_le : q.1 ≤ 1 := by nlinarith
  set c : ℝ := Real.sqrt ((1 + q.1) / 2)
  set σ : ℝ := if 0 ≤ q.2 then 1 else -1
  set s : ℝ := σ * Real.sqrt ((1 - q.1) / 2)
  have hσ_sq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hc2 : c ^ 2 = (1 + q.1) / 2 := Real.sq_sqrt (by linarith)
  have hs2 : s ^ 2 = (1 - q.1) / 2 := by
    rw [mul_pow, hσ_sq, one_mul, Real.sq_sqrt (by linarith)]
  refine ⟨c, s, by linarith, by linarith, ?_⟩
  have hprod : ((1 + q.1) / 2) * ((1 - q.1) / 2) = (q.2 / 2) ^ 2 := by
    linear_combination (-1 / 4 : ℝ) * hq
  have h2cs : 2 * c * s = σ * |q.2| := by
    calc 2 * c * s
        = σ * (2 * (Real.sqrt ((1 + q.1) / 2) * Real.sqrt ((1 - q.1) / 2))) := by
          dsimp [c, s]; ring
      _ = σ * (2 * Real.sqrt (((1 + q.1) / 2) * ((1 - q.1) / 2))) := by
          rw [← Real.sqrt_mul (by linarith)]
      _ = σ * (2 * Real.sqrt ((q.2 / 2) ^ 2)) := by rw [hprod]
      _ = σ * (2 * |q.2 / 2|) := by rw [Real.sqrt_sq_eq_abs]
      _ = σ * |q.2| := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ (by norm_num)]
  rw [h2cs]
  dsimp [σ]
  split_ifs with hq2
  · rw [one_mul, abs_of_nonneg hq2]
  · rw [abs_of_neg (lt_of_not_ge hq2)]; ring

private lemma inner_ortho_pair {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (e₁ e₂ : EuclideanSpace ℝ n)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ⟪c • e₁ + s • e₂, A.toEuclideanLin (c • e₁ + s • e₂)⟫_ℝ =
      (⟪e₁, A.toEuclideanLin e₁⟫_ℝ + ⟪e₂, A.toEuclideanLin e₂⟫_ℝ) / 2 +
        ((⟪e₁, A.toEuclideanLin e₁⟫_ℝ - ⟪e₂, A.toEuclideanLin e₂⟫_ℝ) / 2 * (c ^ 2 - s ^ 2) +
          ⟪e₁, A.toEuclideanLin e₂⟫_ℝ * (2 * c * s)) := by
  rw [map_add, map_smul, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
  simp only [conj_trivial, inner_toEuclideanLin_symm hA e₂ e₁]
  linear_combination ((⟪e₁, A.toEuclideanLin e₁⟫_ℝ + ⟪e₂, A.toEuclideanLin e₂⟫_ℝ) / 2) * hcs

private lemma norm_ortho_pair_eq_one {n : Type*} [Fintype n]
    {e₁ e₂ : EuclideanSpace ℝ n} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hortho : ⟪e₁, e₂⟫_ℝ = 0) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ‖c • e₁ + s • e₂‖ = 1 := by
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, hortho]
  have hsq : ‖c • e₁ + s • e₂‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
    simp only [conj_trivial, real_inner_self_eq_norm_sq, he₁, he₂, hortho, h21]
    linear_combination hcs
  nlinarith [norm_nonneg (c • e₁ + s • e₂)]

/-- **Two-quadratic joint domination (Brickman-type 2-form reduction)**: for any two real symmetric
matrices `A₁, A₂`, unit vectors `u₁, u₂`, and `α ∈ [0, 1]`, there exists a unit vector `w`
simultaneously dominating `α ⟪u₁, Aₖ u₁⟫ + (1 - α) ⟪u₂, Aₖ u₂⟫` for `k = 1, 2`. -/
theorem exists_unit_quad_ge_of_convex_comb {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {u₁ u₂ : EuclideanSpace ℝ n} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ∃ w : EuclideanSpace ℝ n, ‖w‖ = 1 ∧
      α * ⟪u₁, A₁.toEuclideanLin u₁⟫_ℝ + (1 - α) * ⟪u₂, A₁.toEuclideanLin u₂⟫_ℝ ≤
        ⟪w, A₁.toEuclideanLin w⟫_ℝ ∧
      α * ⟪u₁, A₂.toEuclideanLin u₁⟫_ℝ + (1 - α) * ⟪u₂, A₂.toEuclideanLin u₂⟫_ℝ ≤
        ⟪w, A₂.toEuclideanLin w⟫_ℝ := by
  set r : ℝ := ⟪u₁, u₂⟫_ℝ
  have hr : ⟪u₁, u₂⟫_ℝ = r := rfl
  have h21 : ⟪u₂, u₁⟫_ℝ = r := by rw [real_inner_comm, hr]
  set z : EuclideanSpace ℝ n := u₂ - r • u₁
  have hz_norm_sq : ‖z‖ ^ 2 = 1 - r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
    simp only [conj_trivial, real_inner_self_eq_norm_sq, hu₁, hu₂, h21]
    ring
  by_cases hz : z = 0
  · have hr_sq : r ^ 2 = 1 := by
      have h0 : ‖z‖ ^ 2 = 0 := by rw [hz, norm_zero, zero_pow two_ne_zero]
      linarith
    have hu₂_eq : u₂ = r • u₁ := sub_eq_zero.mp hz
    have hquad_eq (A : Matrix n n ℝ) :
        ⟪u₂, A.toEuclideanLin u₂⟫_ℝ = ⟪u₁, A.toEuclideanLin u₁⟫_ℝ := by
      rw [hu₂_eq, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      calc r * (r * ⟪u₁, A.toEuclideanLin u₁⟫_ℝ)
          = r ^ 2 * ⟪u₁, A.toEuclideanLin u₁⟫_ℝ := by ring
        _ = ⟪u₁, A.toEuclideanLin u₁⟫_ℝ := by rw [hr_sq, one_mul]
    refine ⟨u₁, hu₁, ?_, ?_⟩
    · rw [hquad_eq A₁]; exact le_of_eq (by ring)
    · rw [hquad_eq A₂]; exact le_of_eq (by ring)
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    set e₁ : EuclideanSpace ℝ n := u₁
    set e₂ : EuclideanSpace ℝ n := ‖z‖⁻¹ • z
    have he₁ : ‖e₁‖ = 1 := hu₁
    have he₂ : ‖e₂‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hz_pos.le, inv_mul_cancel₀ hz_pos.ne']
    have hortho : ⟪e₁, e₂⟫_ℝ = 0 := by
      rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₁]
      change ‖z‖⁻¹ * (⟪u₁, u₂⟫_ℝ - r * 1 ^ 2) = 0
      rw [hr]
      ring
    have hu₁_rep : (1 : ℝ) • e₁ + (0 : ℝ) • e₂ = u₁ := by simp [e₁]
    have hu₂_rep : r • e₁ + ‖z‖ • e₂ = u₂ := by
      dsimp [e₁, e₂]
      rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul, add_sub_cancel]
    have hcs1 : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
    have hcs2 : r ^ 2 + ‖z‖ ^ 2 = 1 := by linarith
    set p₁ : ℝ × ℝ := (1 ^ 2 - 0 ^ 2, 2 * 1 * 0)
    set p₂ : ℝ × ℝ := (r ^ 2 - ‖z‖ ^ 2, 2 * r * ‖z‖)
    set p₀ : ℝ × ℝ := (α * p₁.1 + (1 - α) * p₂.1, α * p₁.2 + (1 - α) * p₂.2)
    have hp₁ : p₁.1 ^ 2 + p₁.2 ^ 2 = 1 := by dsimp [p₁]; norm_num
    have hp₂ : p₂.1 ^ 2 + p₂.2 ^ 2 = 1 := by
      have hid : p₂.1 ^ 2 + p₂.2 ^ 2 = (r ^ 2 + ‖z‖ ^ 2) ^ 2 := by dsimp [p₂]; ring
      rw [hid, hcs2, one_pow]
    have hp₀ : p₀.1 ^ 2 + p₀.2 ^ 2 ≤ 1 := by
      have hid : p₀.1 ^ 2 + p₀.2 ^ 2 =
          α * (p₁.1 ^ 2 + p₁.2 ^ 2) + (1 - α) * (p₂.1 ^ 2 + p₂.2 ^ 2) -
            α * (1 - α) * ((p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2) := by
        dsimp [p₀]; ring
      rw [hid, hp₁, hp₂]
      have hnonneg : 0 ≤ α * (1 - α) * ((p₁.1 - p₂.1) ^ 2 + (p₁.2 - p₂.2) ^ 2) := by
        have h1 : 0 ≤ α := hα.1
        have h2 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
        positivity
      linarith
    set v₁ : ℝ × ℝ :=
      ((⟪e₁, A₁.toEuclideanLin e₁⟫_ℝ - ⟪e₂, A₁.toEuclideanLin e₂⟫_ℝ) / 2,
        ⟪e₁, A₁.toEuclideanLin e₂⟫_ℝ)
    set v₂ : ℝ × ℝ :=
      ((⟪e₁, A₂.toEuclideanLin e₁⟫_ℝ - ⟪e₂, A₂.toEuclideanLin e₂⟫_ℝ) / 2,
        ⟪e₁, A₂.toEuclideanLin e₂⟫_ℝ)
    obtain ⟨d, hd_pos, hdv₁, hdv₂⟩ := exists_dir_dot_nonneg_pair v₁ v₂
    obtain ⟨t, ht_nn, hq⟩ := exists_nonneg_step_unit_circle hp₀ hd_pos
    set q : ℝ × ℝ := (p₀.1 + t * d.1, p₀.2 + t * d.2)
    obtain ⟨c, s, hcs, hq1_eq, hq2_eq⟩ := exists_bloch_lift q hq
    refine ⟨c • e₁ + s • e₂, norm_ortho_pair_eq_one he₁ he₂ hortho hcs, ?_, ?_⟩
    · have h_u1 : ⟪u₁, A₁.toEuclideanLin u₁⟫_ℝ =
          (⟪e₁, A₁.toEuclideanLin e₁⟫_ℝ + ⟪e₂, A₁.toEuclideanLin e₂⟫_ℝ) / 2 +
            (v₁.1 * p₁.1 + v₁.2 * p₁.2) := by
        rw [← hu₁_rep]; exact inner_ortho_pair hA₁ e₁ e₂ hcs1
      have h_u2 : ⟪u₂, A₁.toEuclideanLin u₂⟫_ℝ =
          (⟪e₁, A₁.toEuclideanLin e₁⟫_ℝ + ⟪e₂, A₁.toEuclideanLin e₂⟫_ℝ) / 2 +
            (v₁.1 * p₂.1 + v₁.2 * p₂.2) := by
        rw [← hu₂_rep]; exact inner_ortho_pair hA₁ e₁ e₂ hcs2
      have h_w : ⟪c • e₁ + s • e₂, A₁.toEuclideanLin (c • e₁ + s • e₂)⟫_ℝ =
          (⟪e₁, A₁.toEuclideanLin e₁⟫_ℝ + ⟪e₂, A₁.toEuclideanLin e₂⟫_ℝ) / 2 +
            (v₁.1 * q.1 + v₁.2 * q.2) := by
        rw [← hq1_eq, ← hq2_eq]; exact inner_ortho_pair hA₁ e₁ e₂ hcs
      rw [h_u1, h_u2, h_w]
      have hstep : 0 ≤ t * (v₁.1 * d.1 + v₁.2 * d.2) := mul_nonneg ht_nn hdv₁
      dsimp [p₀, q] at hstep ⊢
      linarith
    · have h_u1 : ⟪u₁, A₂.toEuclideanLin u₁⟫_ℝ =
          (⟪e₁, A₂.toEuclideanLin e₁⟫_ℝ + ⟪e₂, A₂.toEuclideanLin e₂⟫_ℝ) / 2 +
            (v₂.1 * p₁.1 + v₂.2 * p₁.2) := by
        rw [← hu₁_rep]; exact inner_ortho_pair hA₂ e₁ e₂ hcs1
      have h_u2 : ⟪u₂, A₂.toEuclideanLin u₂⟫_ℝ =
          (⟪e₁, A₂.toEuclideanLin e₁⟫_ℝ + ⟪e₂, A₂.toEuclideanLin e₂⟫_ℝ) / 2 +
            (v₂.1 * p₂.1 + v₂.2 * p₂.2) := by
        rw [← hu₂_rep]; exact inner_ortho_pair hA₂ e₁ e₂ hcs2
      have h_w : ⟪c • e₁ + s • e₂, A₂.toEuclideanLin (c • e₁ + s • e₂)⟫_ℝ =
          (⟪e₁, A₂.toEuclideanLin e₁⟫_ℝ + ⟪e₂, A₂.toEuclideanLin e₂⟫_ℝ) / 2 +
            (v₂.1 * q.1 + v₂.2 * q.2) := by
        rw [← hq1_eq, ← hq2_eq]; exact inner_ortho_pair hA₂ e₁ e₂ hcs
      rw [h_u1, h_u2, h_w]
      have hstep : 0 ≤ t * (v₂.1 * d.1 + v₂.2 * d.2) := mul_nonneg ht_nn hdv₂
      dsimp [p₀, q] at hstep ⊢
      linarith

/-- **Finite convex combination domination for two symmetric quadratic forms**: for any finite
convex combination `∑ i ∈ s, α i = 1` (`0 ≤ α i`) of unit vectors `u i`, there exists a single
unit vector `w` dominating both weighted quadratic sums. -/
theorem exists_unit_quad_ge_of_finset_convex_comb
    {n ι : Type*} [Fintype n] [DecidableEq n]
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (s : Finset ι) (α : ι → ℝ) (u : ι → EuclideanSpace ℝ n)
    (hα : ∀ i ∈ s, 0 ≤ α i) (hsum : ∑ i ∈ s, α i = 1)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) :
    ∃ w : EuclideanSpace ℝ n, ‖w‖ = 1 ∧
      ∑ i ∈ s, α i * ⟪u i, A₁.toEuclideanLin (u i)⟫_ℝ ≤ ⟪w, A₁.toEuclideanLin w⟫_ℝ ∧
      ∑ i ∈ s, α i * ⟪u i, A₂.toEuclideanLin (u i)⟫_ℝ ≤ ⟪w, A₂.toEuclideanLin w⟫_ℝ := by
  classical
  induction s using Finset.induction_on generalizing α with
  | empty =>
    simp at hsum
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    have ha_nn : 0 ≤ α a := hα a (Finset.mem_insert_self a s)
    have hs_nn : ∀ i ∈ s, 0 ≤ α i := fun i hi ↦ hα i (Finset.mem_insert_of_mem hi)
    have hu_s : ∀ i ∈ s, ‖u i‖ = 1 := fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    set S : ℝ := ∑ i ∈ s, α i
    have hS_nn : 0 ≤ S := Finset.sum_nonneg hs_nn
    by_cases hS0 : S = 0
    · have hzero : ∀ i ∈ s, α i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hs_nn).mp hS0
      have ha1 : α a = 1 := by linarith
      refine ⟨u a, hu a (Finset.mem_insert_self a s), ?_, ?_⟩
      · rw [Finset.sum_insert ha, ha1, one_mul,
          Finset.sum_eq_zero (fun i hi ↦ by rw [hzero i hi, zero_mul]), add_zero]
      · rw [Finset.sum_insert ha, ha1, one_mul,
          Finset.sum_eq_zero (fun i hi ↦ by rw [hzero i hi, zero_mul]), add_zero]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      set β : ι → ℝ := fun i ↦ α i / S
      have hβ_nn : ∀ i ∈ s, 0 ≤ β i := fun i hi ↦ div_nonneg (hs_nn i hi) hS_pos.le
      have hβ_sum : ∑ i ∈ s, β i = 1 := by
        rw [← Finset.sum_div, div_self hS_pos.ne']
      obtain ⟨w₀, hw₀_norm, hw₀_1, hw₀_2⟩ := ih β hβ_nn hβ_sum hu_s
      have hS_eq : S = 1 - α a := by linarith
      have hscale (A : Matrix n n ℝ)
          (hw : ∑ i ∈ s, β i * ⟪u i, A.toEuclideanLin (u i)⟫_ℝ ≤ ⟪w₀, A.toEuclideanLin w₀⟫_ℝ) :
          ∑ i ∈ s, α i * ⟪u i, A.toEuclideanLin (u i)⟫_ℝ ≤
            (1 - α a) * ⟪w₀, A.toEuclideanLin w₀⟫_ℝ := by
        have hsum_eq : ∑ i ∈ s, α i * ⟪u i, A.toEuclideanLin (u i)⟫_ℝ =
            S * ∑ i ∈ s, β i * ⟪u i, A.toEuclideanLin (u i)⟫_ℝ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [β]
          rw [← mul_assoc, mul_div_cancel₀ _ hS_pos.ne']
        rw [hsum_eq, ← hS_eq]
        exact mul_le_mul_of_nonneg_left hw hS_nn
      have hα_mem : α a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha_nn, by linarith⟩
      obtain ⟨w, hw_norm, hw_1, hw_2⟩ :=
        exists_unit_quad_ge_of_convex_comb hA₁ hA₂ (hu a (Finset.mem_insert_self a s))
          hw₀_norm hα_mem
      refine ⟨w, hw_norm, ?_, ?_⟩
      · rw [Finset.sum_insert ha]
        exact (add_le_add_right (hscale A₁ hw₀_1) _).trans hw_1
      · rw [Finset.sum_insert ha]
        exact (add_le_add_right (hscale A₂ hw₀_2) _).trans hw_2

private lemma trace_mul_eq_sum_eigenvalues_inner {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) (A : Matrix n n ℝ) :
    (A * X).trace = ∑ j : n, hX.isHermitian.eigenvalues j *
      ⟪hX.isHermitian.eigenvectorBasis j,
        A.toEuclideanLin (hX.isHermitian.eigenvectorBasis j)⟫_ℝ := by
  have hspec := hX.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  let U : Matrix n n ℝ := (hX.isHermitian.eigenvectorUnitary : Matrix n n ℝ)
  let μ : n → ℝ := hX.isHermitian.eigenvalues
  let u : n → EuclideanSpace ℝ n := fun j ↦ hX.isHermitian.eigenvectorBasis j
  have hX_eq : X = U * diagonal μ * Uᵀ := by
    simpa [U, μ, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hspec
  have htr_eq : (A * X).trace = (A * (U * diagonal μ * Uᵀ)).trace :=
    congrArg (fun M ↦ (A * M).trace) hX_eq
  have hinner : ∀ j : n, ⟪u j, A.toEuclideanLin (u j)⟫_ℝ =
      ∑ i : n, ∑ k : n, U i j * A i k * U k j := fun j ↦ by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simp only [dotProduct, mulVec, u, U, IsHermitian.eigenvectorUnitary_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have h_rhs : (∑ j : n, μ j * ⟪u j, A.toEuclideanLin (u j)⟫_ℝ) =
      ∑ j : n, ∑ i : n, ∑ k : n, μ j * (U i j * A i k * U k j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hinner j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  change (A * X).trace = ∑ j : n, μ j * ⟪u j, A.toEuclideanLin (u j)⟫_ℝ
  rw [htr_eq, h_rhs]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagonal_apply, transpose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Trace-one PSD matrix domination by a rank-one unit vector**: for any positive-semidefinite
matrix `X` with `X.trace = 1` and `0 ≤ (A₁ * X).trace`, there exists a unit vector `w` with
`0 ≤ ⟪w, A₁ w⟫` and `(A₂ * X).trace ≤ ⟪w, A₂ w⟫`. -/
theorem PosSemidef.exists_unit_quad_ge_of_trace_one
    {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef)
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (htr : X.trace = 1) (hA₁X : 0 ≤ (A₁ * X).trace) :
    ∃ w : EuclideanSpace ℝ n, ‖w‖ = 1 ∧
      0 ≤ ⟪w, A₁.toEuclideanLin w⟫_ℝ ∧ (A₂ * X).trace ≤ ⟪w, A₂.toEuclideanLin w⟫_ℝ := by
  set μ : n → ℝ := hX.isHermitian.eigenvalues
  set u : n → EuclideanSpace ℝ n := fun j ↦ hX.isHermitian.eigenvectorBasis j
  have hμ_nn : ∀ j ∈ Finset.univ, 0 ≤ μ j := fun j _ ↦ hX.eigenvalues_nonneg j
  have hμ_sum : ∑ j ∈ Finset.univ, μ j = 1 := by
    have h := hX.isHermitian.trace_eq_sum_eigenvalues
    simpa [μ, htr] using h.symm
  have hu_norm : ∀ j ∈ Finset.univ, ‖u j‖ = 1 :=
    fun j _ ↦ hX.isHermitian.eigenvectorBasis.orthonormal.1 j
  obtain ⟨w, hw_norm, hw_1, hw_2⟩ :=
    exists_unit_quad_ge_of_finset_convex_comb hA₁ hA₂ Finset.univ μ u hμ_nn hμ_sum hu_norm
  rw [← trace_mul_eq_sum_eigenvalues_inner hX A₁] at hw_1
  rw [← trace_mul_eq_sum_eigenvalues_inner hX A₂] at hw_2
  exact ⟨w, hw_norm, hA₁X.trans hw_1, hw_2⟩

/-! ### 2. Feasibility Equivalence, Attainment, and Rank-One SDP Exactness -/

/-- **Feasibility equivalence for rank-one semidefinite relaxation**: for symmetric `A₁`, the
trace-one positive-semidefinite feasible set `{X | X.PosSemidef ∧ X.trace = 1 ∧ 0 ≤ (A₁ * X).trace}`
is nonempty if and only if the spherical quadratic feasible set `{x | ‖x‖ = 1 ∧ 0 ≤ ⟪x, A₁ x⟫}`
is nonempty. -/
theorem rankOneSDP_nonempty_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) :
    {X : Matrix n n ℝ | X.PosSemidef ∧ X.trace = 1 ∧ 0 ≤ (A₁ * X).trace}.Nonempty ↔
      {x : EuclideanSpace ℝ n | ‖x‖ = 1 ∧ 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ}.Nonempty := by
  constructor
  · rintro ⟨X, hX, htr, hA₁X⟩
    obtain ⟨w, hw_norm, hw_1, -⟩ :=
      hX.exists_unit_quad_ge_of_trace_one hA₁ Matrix.isSymm_zero htr hA₁X
    exact ⟨w, hw_norm, hw_1⟩
  · rintro ⟨x, hx_norm, hx_feas⟩
    refine ⟨vecMulVec x.ofLp x.ofLp, ?_, ?_, ?_⟩
    · simpa only [star_trivial] using posSemidef_vecMulVec_self_star x.ofLp
    · rw [trace_vecMulVec_self, hx_norm, one_pow]
    · rwa [trace_mul_vecMulVec_self]

private lemma continuous_inner_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    Continuous (fun x : EuclideanSpace ℝ n ↦ ⟪x, A.toEuclideanLin x⟫_ℝ) :=
  continuous_id.inner A.toEuclideanLin.continuous_of_finiteDimensional

private lemma isCompact_sphere_quad_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ : Matrix n n ℝ) :
    IsCompact {x : EuclideanSpace ℝ n | ‖x‖ = 1 ∧ 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ} := by
  have heq : {x : EuclideanSpace ℝ n | ‖x‖ = 1 ∧ 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ} =
      Metric.sphere (0 : EuclideanSpace ℝ n) 1 ∩
        {x : EuclideanSpace ℝ n | 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ} := by
    ext x
    simp
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).inter_right
    (isClosed_le continuous_const (continuous_inner_toEuclideanLin A₁))

/-- **Attainment and rank-one recovery for trace-one semidefinite relaxation**: when the spherical
feasible set `{x | ‖x‖ = 1 ∧ 0 ≤ ⟪x, A₁ x⟫}` is nonempty for symmetric `A₁, A₂`, there exists a
feasible unit vector `xStar` attaining the spherical maximum, and its rank-one outer product
`vecMulVec xStar.ofLp xStar.ofLp` is SDP-feasible and attains the trace-one SDP maximum with the
same optimal value. -/
theorem exists_isGreatest_rankOneSDP {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hfeas : {x : EuclideanSpace ℝ n | ‖x‖ = 1 ∧ 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ}.Nonempty) :
    ∃ xStar : EuclideanSpace ℝ n,
      ‖xStar‖ = 1 ∧
      0 ≤ ⟪xStar, A₁.toEuclideanLin xStar⟫_ℝ ∧
      IsGreatest
        {⟪x, A₂.toEuclideanLin x⟫_ℝ | (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)
          (_ : 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ)}
        ⟪xStar, A₂.toEuclideanLin xStar⟫_ℝ ∧
      (vecMulVec xStar.ofLp xStar.ofLp).PosSemidef ∧
      (vecMulVec xStar.ofLp xStar.ofLp).trace = 1 ∧
      0 ≤ (A₁ * vecMulVec xStar.ofLp xStar.ofLp).trace ∧
      (A₂ * vecMulVec xStar.ofLp xStar.ofLp).trace = ⟪xStar, A₂.toEuclideanLin xStar⟫_ℝ ∧
      IsGreatest
        {(A₂ * X).trace | (X : Matrix n n ℝ) (_ : X.PosSemidef) (_ : X.trace = 1)
          (_ : 0 ≤ (A₁ * X).trace)}
        ⟪xStar, A₂.toEuclideanLin xStar⟫_ℝ := by
  obtain ⟨xStar, ⟨hx_norm, hx_feas⟩, hx_max⟩ :=
    (isCompact_sphere_quad_nonneg A₁).exists_isMaxOn hfeas
      (continuous_inner_toEuclideanLin A₂).continuousOn
  have hmax_sph : ∀ x : EuclideanSpace ℝ n,
      ‖x‖ = 1 → 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ →
        ⟪x, A₂.toEuclideanLin x⟫_ℝ ≤ ⟪xStar, A₂.toEuclideanLin xStar⟫_ℝ :=
    fun x h1 h2 ↦ isMaxOn_iff.mp hx_max x ⟨h1, h2⟩
  have hX_psd : (vecMulVec xStar.ofLp xStar.ofLp).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star xStar.ofLp
  have hX_tr : (vecMulVec xStar.ofLp xStar.ofLp).trace = 1 := by
    rw [trace_vecMulVec_self, hx_norm, one_pow]
  have hX_feas : 0 ≤ (A₁ * vecMulVec xStar.ofLp xStar.ofLp).trace := by
    rwa [trace_mul_vecMulVec_self]
  have hX_val :
      (A₂ * vecMulVec xStar.ofLp xStar.ofLp).trace = ⟪xStar, A₂.toEuclideanLin xStar⟫_ℝ :=
    trace_mul_vecMulVec_self A₂ xStar
  refine ⟨xStar, hx_norm, hx_feas, ?_, hX_psd, hX_tr, hX_feas, hX_val, ?_⟩
  · refine ⟨⟨xStar, hx_norm, hx_feas, rfl⟩, ?_⟩
    rintro y ⟨x, hx1, hx2, rfl⟩
    exact hmax_sph x hx1 hx2
  · refine ⟨⟨vecMulVec xStar.ofLp xStar.ofLp, hX_psd, hX_tr, hX_feas, hX_val⟩, ?_⟩
    rintro y ⟨X, hX, htr, hA₁X, rfl⟩
    obtain ⟨w, hw_norm, hw_1, hw_2⟩ := hX.exists_unit_quad_ge_of_trace_one hA₁ hA₂ htr hA₁X
    exact hw_2.trans (hmax_sph w hw_norm hw_1)

/-- **Rank-one semidefinite relaxation exactness**: for symmetric real matrices `A₁, A₂`, whenever
the unit-sphere quadratic constraint `{x | ‖x‖ = 1 ∧ 0 ≤ ⟪x, A₁ x⟫}` is nonempty, the trace-one
SDP supremum equals the spherical quadratic supremum. -/
theorem rankOneSDP_sSup_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hfeas : {x : EuclideanSpace ℝ n | ‖x‖ = 1 ∧ 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ}.Nonempty) :
    sSup {(A₂ * X).trace | (X : Matrix n n ℝ) (_ : X.PosSemidef) (_ : X.trace = 1)
        (_ : 0 ≤ (A₁ * X).trace)} =
      sSup {⟪x, A₂.toEuclideanLin x⟫_ℝ | (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)
        (_ : 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ)} := by
  obtain ⟨xStar, -, -, h_sph, -, -, -, -, h_sdp⟩ := exists_isGreatest_rankOneSDP hA₁ hA₂ hfeas
  rw [h_sdp.csSup_eq, h_sph.csSup_eq]

/-- **Rank-one optimal recovery from any optimal SDP matrix**: if `X` is a feasible solution of the
trace-one semidefinite relaxation attaining the SDP maximum, then there exists a feasible unit
vector `w` attaining the spherical maximum with `⟪w, A₂ w⟫ = (A₂ * X).trace`, whose rank-one lift
`vecMulVec w.ofLp w.ofLp` also attains the SDP maximum. -/
theorem PosSemidef.exists_unit_isGreatest_of_isGreatest_rankOneSDP
    {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef)
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (htr : X.trace = 1) (hA₁X : 0 ≤ (A₁ * X).trace)
    (hopt : IsGreatest
      {(A₂ * Y).trace | (Y : Matrix n n ℝ) (_ : Y.PosSemidef) (_ : Y.trace = 1)
        (_ : 0 ≤ (A₁ * Y).trace)}
      (A₂ * X).trace) :
    ∃ w : EuclideanSpace ℝ n,
      ‖w‖ = 1 ∧
      0 ≤ ⟪w, A₁.toEuclideanLin w⟫_ℝ ∧
      ⟪w, A₂.toEuclideanLin w⟫_ℝ = (A₂ * X).trace ∧
      IsGreatest
        {⟪x, A₂.toEuclideanLin x⟫_ℝ | (x : EuclideanSpace ℝ n) (_ : ‖x‖ = 1)
          (_ : 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ)}
        ⟪w, A₂.toEuclideanLin w⟫_ℝ ∧
      IsGreatest
        {(A₂ * Y).trace | (Y : Matrix n n ℝ) (_ : Y.PosSemidef) (_ : Y.trace = 1)
          (_ : 0 ≤ (A₁ * Y).trace)}
        (A₂ * vecMulVec w.ofLp w.ofLp).trace := by
  obtain ⟨w, hw_norm, hw_1, hw_2⟩ := hX.exists_unit_quad_ge_of_trace_one hA₁ hA₂ htr hA₁X
  have hlift : ∀ x : EuclideanSpace ℝ n, ‖x‖ = 1 → 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ →
      ⟪x, A₂.toEuclideanLin x⟫_ℝ ≤ (A₂ * X).trace := by
    intro x hx1 hx2
    refine hopt.2 ⟨vecMulVec x.ofLp x.ofLp, ?_, ?_, ?_, trace_mul_vecMulVec_self A₂ x⟩
    · simpa only [star_trivial] using posSemidef_vecMulVec_self_star x.ofLp
    · rw [trace_vecMulVec_self, hx1, one_pow]
    · rwa [trace_mul_vecMulVec_self]
  have hw_eq : ⟪w, A₂.toEuclideanLin w⟫_ℝ = (A₂ * X).trace :=
    le_antisymm (hlift w hw_norm hw_1) hw_2
  refine ⟨w, hw_norm, hw_1, hw_eq, ?_, ?_⟩
  · refine ⟨⟨w, hw_norm, hw_1, rfl⟩, ?_⟩
    rintro y ⟨x, hx1, hx2, rfl⟩
    exact hw_eq ▸ hlift x hx1 hx2
  · rwa [trace_mul_vecMulVec_self, hw_eq]

end TwoFormDomination

/-! ### 3. Concrete `Fin 2` Non-Commuting Witness -/

section Witnesses

private lemma norm_toLp_fin_two_eq {a b : ℝ} :
    ‖WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_fin_two_of_norm_eq_one {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) :
    x 0 ^ 2 + x 1 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq x
  rw [hx, one_pow, Fin.sum_univ_two] at h
  simpa [Real.norm_eq_abs, sq_abs] using h.symm

private lemma inner_diagonal_fin_two (d : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (Matrix.diagonal d).toEuclideanLin x⟫_ℝ = d 0 * x 0 ^ 2 + d 1 * x 1 ^ 2 := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec_diagonal, Fin.sum_univ_two]
  ring

private lemma inner_swap_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).toEuclideanLin x⟫_ℝ = 2 * x 0 * x 1 := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
    conj_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- **Concrete `Fin 2` rank-one SDP exactness witness**: for the non-commuting symmetric matrices
`A₁ = diagonal ![1, -1]` and `A₂ = Matrix.of ![![0, 1], ![1, 0]]`, the rank-2 trace-one PSD matrix
`X_mix = diagonal ![3/4, 1/4]` is SDP-feasible, `xStar = (1/√2, 1/√2)` is active-feasible, and
both the trace-one SDP supremum and the spherical quadratic supremum equal `1`. -/
theorem rankOneSDP_fin_two_witness :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), -1]
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let X_mix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(3 / 4 : ℝ), 1 / 4]
    let xStar : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (![1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 2 → ℝ)
    A₁.IsSymm ∧ A₂.IsSymm ∧ A₁ * A₂ ≠ A₂ * A₁ ∧
      X_mix.PosSemidef ∧ X_mix.trace = 1 ∧ 0 ≤ (A₁ * X_mix).trace ∧
      ‖xStar‖ = 1 ∧ ⟪xStar, A₁.toEuclideanLin xStar⟫_ℝ = 0 ∧
      ⟪xStar, A₂.toEuclideanLin xStar⟫_ℝ = 1 ∧
      sSup { (A₂ * X).trace | (X : Matrix (Fin 2) (Fin 2) ℝ) (_ : X.PosSemidef)
        (_ : X.trace = 1) (_ : 0 ≤ (A₁ * X).trace) } = 1 ∧
      sSup { ⟪x, A₂.toEuclideanLin x⟫_ℝ | (x : EuclideanSpace ℝ (Fin 2))
        (_ : ‖x‖ = 1) (_ : 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ) } = 1 := by
  dsimp only
  set A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 : ℝ), -1]
  set A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  set X_mix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(3 / 4 : ℝ), 1 / 4]
  set xStar : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (![1 / Real.sqrt 2, 1 / Real.sqrt 2] : Fin 2 → ℝ)
  have hA₁ : A₁.IsSymm := Matrix.isSymm_diagonal _
  have hA₂ : A₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  have hnoncomm : A₁ * A₂ ≠ A₂ * A₁ := by
    intro h
    have h01 := congr_fun₂ h 0 1
    simp [A₁, A₂, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hX_psd : X_mix.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hX_tr : X_mix.trace = 1 := by
    simp [X_mix, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  have hX_feas : 0 ≤ (A₁ * X_mix).trace := by
    simp [A₁, X_mix, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx_norm_sq : ‖xStar‖ ^ 2 = 1 := by
    rw [norm_toLp_fin_two_eq, div_pow, one_pow, hs2_sq]; norm_num
  have hx_norm : ‖xStar‖ = 1 := by
    calc ‖xStar‖ = Real.sqrt (‖xStar‖ ^ 2) := (Real.sqrt_sq (norm_nonneg xStar)).symm
      _ = 1 := by rw [hx_norm_sq, Real.sqrt_one]
  have hx_A₁ : ⟪xStar, A₁.toEuclideanLin xStar⟫_ℝ = 0 := by
    rw [show A₁ = Matrix.diagonal ![(1 : ℝ), -1] from rfl, inner_diagonal_fin_two]
    have hx0 : xStar 0 = 1 / Real.sqrt 2 := rfl
    have hx1 : xStar 1 = 1 / Real.sqrt 2 := rfl
    simp [hx0, hx1]
  have hx_A₂ : ⟪xStar, A₂.toEuclideanLin xStar⟫_ℝ = 1 := by
    rw [show A₂ = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] from rfl, inner_swap_fin_two]
    have hx0 : xStar 0 = 1 / Real.sqrt 2 := rfl
    have hx1 : xStar 1 = 1 / Real.sqrt 2 := rfl
    rw [hx0, hx1, show 2 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 2 / (Real.sqrt 2) ^ 2 by ring,
      hs2_sq, div_self (by norm_num)]
  have hub_sph : ∀ y ∈ { ⟪x, A₂.toEuclideanLin x⟫_ℝ | (x : EuclideanSpace ℝ (Fin 2))
      (_ : ‖x‖ = 1) (_ : 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ) }, y ≤ 1 := by
    rintro y ⟨x, hx_n, -, rfl⟩
    have hsq := norm_sq_fin_two_of_norm_eq_one hx_n
    rw [show A₂ = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] from rfl, inner_swap_fin_two]
    nlinarith [sq_nonneg (x 0 - x 1)]
  have hS_sph_eq : sSup { ⟪x, A₂.toEuclideanLin x⟫_ℝ | (x : EuclideanSpace ℝ (Fin 2))
      (_ : ‖x‖ = 1) (_ : 0 ≤ ⟪x, A₁.toEuclideanLin x⟫_ℝ) } = 1 :=
    le_antisymm
      (csSup_le ⟨1, xStar, hx_norm, le_of_eq hx_A₁.symm, hx_A₂⟩ hub_sph)
      (le_csSup ⟨1, hub_sph⟩ ⟨xStar, hx_norm, le_of_eq hx_A₁.symm, hx_A₂⟩)
  have hS_SDP_eq : sSup { (A₂ * X).trace | (X : Matrix (Fin 2) (Fin 2) ℝ) (_ : X.PosSemidef)
      (_ : X.trace = 1) (_ : 0 ≤ (A₁ * X).trace) } = 1 := by
    rw [rankOneSDP_sSup_eq hA₁ hA₂ ⟨xStar, hx_norm, le_of_eq hx_A₁.symm⟩, hS_sph_eq]
  exact ⟨hA₁, hA₂, hnoncomm, hX_psd, hX_tr, hX_feas, hx_norm, hx_A₁, hx_A₂, hS_SDP_eq, hS_sph_eq⟩

end Witnesses

end Matrix

end

end
