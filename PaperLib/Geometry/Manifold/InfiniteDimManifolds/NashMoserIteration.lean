/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.InfiniteDimManifolds.TameFrechetSpaces
public import PaperLib.Analysis.Calculus.BastianiCalculus

import PaperLib.Geometry.Manifold.InfiniteDimManifolds.NashMoserEstimates

/-!
# Discrete Nash–Moser Modified Newton Iteration on $\Sigma(B)$

Formalization under standard Lean axioms of the discrete Nash–Moser modified Newton iteration
$x_{k+1} = x_k + S_{\theta_k} V(x_k, y - P(x_k))$ on Hamilton's exponentially weighted sequence
space $\Sigma(B)$, establishing Step A (low-norm superexponential convergence), Step B (uniform
tame high-order convergence), Fréchet limit existence, continuity by smoothing interpolation, and
Michal–Bastiani directional differentiability of the local inverse.

## Main results

- `PaperLib.TameFrechet.nashMoser_sigmaSpace_local_inverse`: existence, local injectivity, tame
  regularity, and directional differentiability of a local inverse for a smooth tame map on
  `SigmaSpace B` with tame smooth linearized inverse.

## References

- R. S. Hamilton, *The Inverse Function Theorem of Nash and Moser*, Bull. Amer. Math. Soc. (N.S.)
  **7** (1982), no. 1, 65–222, Part III §1,
  DOI `10.1090/S0273-0979-1982-15004-2`.
-/

public section

open Filter Set Topology
open scoped BigOperators Topology

namespace PaperLib.TameFrechet

open _root_.TameFrechet

universe u

section NashMoserIterationCore

/-! ### 1. Modified Newton sequence and Step A low-norm induction -/

private noncomputable def nmSeq {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (P : SigmaSpace B → SigmaSpace B) (V : SigmaSpace B → SigmaSpace B → SigmaSpace B)
    (T : ℝ) (y : SigmaSpace B) : ℕ → SigmaSpace B
  | 0 => 0
  | k + 1 =>
    let x := nmSeq P V T y k
    x + sigmaSmoothing B (nmTheta T k) (V x (y - P x))

private lemma nmSeq_zero {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (P : SigmaSpace B → SigmaSpace B) (V : SigmaSpace B → SigmaSpace B → SigmaSpace B)
    (T : ℝ) (y : SigmaSpace B) : nmSeq P V T y 0 = 0 := rfl

private lemma nmSeq_succ {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (P : SigmaSpace B → SigmaSpace B) (V : SigmaSpace B → SigmaSpace B → SigmaSpace B)
    (T : ℝ) (y : SigmaSpace B) (k : ℕ) :
    nmSeq P V T y (k + 1) =
      nmSeq P V T y k +
        sigmaSmoothing B (nmTheta T k) (V (nmSeq P V T y k) (y - P (nmSeq P V T y k))) := rfl

private lemma residual_succ_eq {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {U : Set (SigmaSpace B)} {P : SigmaSpace B → SigmaSpace B}
    {dP : SigmaSpace B → SigmaSpace B →L[ℝ] SigmaSpace B}
    {V : SigmaSpace B → SigmaSpace B → SigmaSpace B}
    (hV_right : ∀ x ∈ U, ∀ h, dP x (V x h) = h)
    {T : ℝ} {y : SigmaSpace B} {k : ℕ}
    (hxU : nmSeq P V T y k ∈ U) :
    let x := nmSeq P V T y k
    let e := y - P x
    let u := V x e
    let v := sigmaSmoothing B (nmTheta T k) u
    y - P (nmSeq P V T y (k + 1)) =
      dP x (u - v) - (P (x + v) - P x - dP x v) := by
  intro x e u v
  have h1 : dP x u = e := hV_right x hxU e
  have h2 : dP x (u - v) = e - dP x v := by rw [map_sub, h1]
  rw [h2, nmSeq_succ]
  change y - P (x + v) = (y - P x - dP x v) - (P (x + v) - P x - dP x v)
  abel

private lemma stepA_bounds
    {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {U : Set (SigmaSpace B)} {P : SigmaSpace B → SigmaSpace B} (hP0 : P 0 = 0)
    {dP : SigmaSpace B → SigmaSpace B →L[ℝ] SigmaSpace B}
    {V : SigmaSpace B → SigmaSpace B → SigmaSpace B}
    (hV_right : ∀ x ∈ U, ∀ h, dP x (V x h) = h)
    (td : SigmaTameBounds B U P dP V)
    {δ₁ T : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_le_half : δ₁ ≤ td.δ / 2) (hδ₁_le_one : δ₁ ≤ 1)
    (hT_ge4 : 4 ≤ T)
    (hT_sum : 6 * td.C 0 * (T ^ (5 * td.d))⁻¹ < δ₁ / 2)
    (hT_growth : 1 + td.C (27 * td.d) * (2 + td.C (28 * td.d)) ≤ T ^ td.d)
    (hT_resid : 3 * td.C td.d * (td.C (27 * td.d) * (2 + td.C (28 * td.d)) +
      (3 * td.C 0) ^ 2) ≤ T ^ td.d)
    {y : SigmaSpace B} (hy_one : grade (29 * td.d) y ≤ 1)
    (hy_small : grade (29 * td.d) y ≤ (T ^ (8 * td.d))⁻¹) (k : ℕ) :
    let x := nmSeq P V T y k
    let e := y - P x
    grade td.d e ≤ ((nmTheta T k) ^ (8 * td.d))⁻¹ ∧
      1 + grade (29 * td.d) x ≤ (nmTheta T k) ^ (6 * td.d) ∧
      grade (3 * td.d) x ≤
        3 * td.C 0 * ∑ j ∈ Finset.range k, ((nmTheta T j) ^ (5 * td.d))⁻¹ := by
  have hd := td.hd_pos
  let C4 : ℝ := 3 * td.C 0
  let C5 : ℝ := td.C (27 * td.d) * (2 + td.C (28 * td.d))
  have hC0 : 1 ≤ td.C 0 := td.hC_one 0
  have hCd : 1 ≤ td.C td.d := td.hC_one td.d
  have hC27 : 1 ≤ td.C (27 * td.d) := td.hC_one (27 * td.d)
  have hC28 : 1 ≤ td.C (28 * td.d) := td.hC_one (28 * td.d)
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · simp only [nmSeq_zero, hP0, sub_zero, nmTheta_zero]
      exact (grade_mono (by omega : td.d ≤ 29 * td.d) y).trans hy_small
    · simp only [nmSeq_zero, grade_zero, add_zero, nmTheta_zero]
      exact one_le_pow₀ (by linarith)
    · simp [nmSeq_zero]
  | succ k ih =>
    obtain ⟨he_k, hx29_k, hx3_k⟩ := ih
    let x := nmSeq P V T y k
    let e := y - P x
    let u := V x e
    let v := sigmaSmoothing B (nmTheta T k) u
    have hθ_geT : T ≤ nmTheta T k := nmTheta_ge_self (by linarith) k
    have hθ_ge1 : 1 ≤ nmTheta T k := by linarith
    have hθ_pos : 0 < nmTheta T k := by linarith
    have hsum_k : ∑ j ∈ Finset.range k, ((nmTheta T j) ^ (5 * td.d))⁻¹ ≤
        2 * (T ^ (5 * td.d))⁻¹ := nmTheta_inv_pow_sum_range_le hT_ge4 (by omega) k
    have hx3_lt : grade (3 * td.d) x < δ₁ / 2 := by
      have hle : 3 * td.C 0 * ∑ j ∈ Finset.range k, ((nmTheta T j) ^ (5 * td.d))⁻¹ ≤
          6 * td.C 0 * (T ^ (5 * td.d))⁻¹ := by
        have := mul_le_mul_of_nonneg_left hsum_k (by linarith : 0 ≤ 3 * td.C 0)
        linarith
      exact (hx3_k.trans hle).trans_lt hT_sum
    have hx_d_lt : grade td.d x < td.δ :=
      (grade_mono (by omega : td.d ≤ 3 * td.d) x).trans_lt (hx3_lt.trans_le (by linarith))
    have hx_2d_le : grade (2 * td.d) x ≤ 1 :=
      (grade_mono (by omega : 2 * td.d ≤ 3 * td.d) x).trans (hx3_lt.le.trans (by linarith))
    have hx_d_le : grade td.d x ≤ 1 :=
      (grade_mono (by omega : td.d ≤ 2 * td.d) x).trans hx_2d_le
    have he_d_le1 : grade td.d e ≤ 1 :=
      he_k.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hθ_ge1))
    have hu_0 : grade 0 u ≤ C4 * ((nmTheta T k) ^ (8 * td.d))⁻¹ := by
      have hV0 := td.hV_est 0 x e hx_d_lt
      rw [zero_add] at hV0
      have h1 : grade td.d e + (1 + grade td.d x) * grade td.d e ≤ 3 * grade td.d e := by
        nlinarith [grade_nonneg td.d e]
      calc grade 0 u ≤ td.C 0 * (3 * grade td.d e) := hV0.trans (mul_le_mul_of_nonneg_left h1
              (by linarith))
        _ = C4 * grade td.d e := by dsimp only [C4]; ring
        _ ≤ C4 * ((nmTheta T k) ^ (8 * td.d))⁻¹ := mul_le_mul_of_nonneg_left he_k (by positivity)
    have hv_gain : ∀ m : ℕ, m ≤ 3 →
        grade (m * td.d) v ≤ C4 * ((nmTheta T k) ^ ((8 - m) * td.d))⁻¹ := fun m hm ↦ by
      have hg := sigmaSmoothing_grade_gain (Nat.zero_le (m * td.d)) hθ_ge1 u
      rw [Nat.sub_zero] at hg
      have hpow : (nmTheta T k) ^ (m * td.d) * ((nmTheta T k) ^ (8 * td.d))⁻¹ =
          ((nmTheta T k) ^ ((8 - m) * td.d))⁻¹ := by
        have hsp : 8 * td.d = m * td.d + (8 - m) * td.d := by
          have : m + (8 - m) = 8 := by omega
          calc 8 * td.d = (m + (8 - m)) * td.d := by rw [this]
            _ = m * td.d + (8 - m) * td.d := add_mul _ _ _
        rw [hsp, pow_add, mul_inv]; field_simp [hθ_pos.ne']
      calc grade (m * td.d) v
          ≤ (nmTheta T k) ^ (m * td.d) * (C4 * ((nmTheta T k) ^ (8 * td.d))⁻¹) :=
            hg.trans (mul_le_mul_of_nonneg_left hu_0 (pow_nonneg hθ_pos.le _))
        _ = C4 * ((nmTheta T k) ^ (m * td.d) * ((nmTheta T k) ^ (8 * td.d))⁻¹) := by ring
        _ = C4 * ((nmTheta T k) ^ ((8 - m) * td.d))⁻¹ := by rw [hpow]
    have hv_d : grade td.d v ≤ C4 * ((nmTheta T k) ^ (7 * td.d))⁻¹ := by
      simpa using hv_gain 1 (by omega)
    have hv_2d : grade (2 * td.d) v ≤ C4 * ((nmTheta T k) ^ (6 * td.d))⁻¹ := hv_gain 2 (by omega)
    have hv_3d : grade (3 * td.d) v ≤ C4 * ((nmTheta T k) ^ (5 * td.d))⁻¹ := hv_gain 3 (by omega)
    have hx3_succ : grade (3 * td.d) (nmSeq P V T y (k + 1)) ≤
        C4 * ∑ j ∈ Finset.range (k + 1), ((nmTheta T j) ^ (5 * td.d))⁻¹ := by
      rw [Finset.sum_range_succ, mul_add, nmSeq_succ]
      exact (grade_add_le _ _ _).trans (add_le_add hx3_k hv_3d)
    have hxv_d_lt : grade td.d (x + v) < td.δ := by
      have hsum_succ : ∑ j ∈ Finset.range (k + 1), ((nmTheta T j) ^ (5 * td.d))⁻¹ ≤
          2 * (T ^ (5 * td.d))⁻¹ := nmTheta_inv_pow_sum_range_le hT_ge4 (by omega) (k + 1)
      have h3lt : grade (3 * td.d) (x + v) < δ₁ / 2 := by
        have hle : C4 * ∑ j ∈ Finset.range (k + 1), ((nmTheta T j) ^ (5 * td.d))⁻¹ ≤
            6 * td.C 0 * (T ^ (5 * td.d))⁻¹ := by
          have := mul_le_mul_of_nonneg_left hsum_succ (by positivity : 0 ≤ C4)
          dsimp only [C4] at this ⊢; linarith
        exact (hx3_succ.trans hle).trans_lt hT_sum
      exact (grade_mono (by omega : td.d ≤ 3 * td.d) (x + v)).trans_lt
        (h3lt.trans_le (by linarith))
    have he_28d : grade (28 * td.d) e ≤
        (1 + td.C (28 * td.d)) * (nmTheta T k) ^ (6 * td.d) := by
      have hP28 := td.hP_est (28 * td.d) x hx_d_lt
      have heq29 : 28 * td.d + td.d = 29 * td.d := by omega
      rw [heq29] at hP28
      have hy28 : grade (28 * td.d) y ≤ (nmTheta T k) ^ (6 * td.d) :=
        ((grade_mono (by omega : 28 * td.d ≤ 29 * td.d) y).trans hy_one).trans
          (one_le_pow₀ hθ_ge1)
      have htri := grade_sub_le (28 * td.d) y (P x)
      calc grade (28 * td.d) e ≤ grade (28 * td.d) y + grade (28 * td.d) (P x) := htri
        _ ≤ (nmTheta T k) ^ (6 * td.d) + td.C (28 * td.d) * (1 + grade (29 * td.d) x) :=
            add_le_add hy28 hP28
        _ ≤ (nmTheta T k) ^ (6 * td.d) + td.C (28 * td.d) * (nmTheta T k) ^ (6 * td.d) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hx29_k (by linarith))
        _ = (1 + td.C (28 * td.d)) * (nmTheta T k) ^ (6 * td.d) := by ring
    have hu_27d : grade (27 * td.d) u ≤ C5 * (nmTheta T k) ^ (6 * td.d) := by
      have hV27 := td.hV_est (27 * td.d) x e hx_d_lt
      have heq28 : 27 * td.d + td.d = 28 * td.d := by omega
      rw [heq28] at hV27
      have hx28 : 1 + grade (28 * td.d) x ≤ (nmTheta T k) ^ (6 * td.d) := by
        have := grade_mono (by omega : 28 * td.d ≤ 29 * td.d) x; linarith
      have hprod : (1 + grade (28 * td.d) x) * grade td.d e ≤ (nmTheta T k) ^ (6 * td.d) := by
        calc (1 + grade (28 * td.d) x) * grade td.d e
            ≤ (1 + grade (28 * td.d) x) * 1 :=
              mul_le_mul_of_nonneg_left he_d_le1 (by linarith [grade_nonneg (28 * td.d) x])
          _ ≤ (nmTheta T k) ^ (6 * td.d) := by linarith
      calc grade (27 * td.d) u
          ≤ td.C (27 * td.d) * ((1 + td.C (28 * td.d)) * (nmTheta T k) ^ (6 * td.d) +
              (nmTheta T k) ^ (6 * td.d)) :=
            hV27.trans (mul_le_mul_of_nonneg_left (add_le_add he_28d hprod) (by linarith))
        _ = C5 * (nmTheta T k) ^ (6 * td.d) := by dsimp only [C5]; ring
    have hx29_succ : 1 + grade (29 * td.d) (nmSeq P V T y (k + 1)) ≤
        (nmTheta T (k + 1)) ^ (6 * td.d) := by
      have hv_29d : grade (29 * td.d) v ≤ C5 * (nmTheta T k) ^ (8 * td.d) := by
        have hg := sigmaSmoothing_grade_gain (by omega : 27 * td.d ≤ 29 * td.d) hθ_ge1 u
        have hsub : 29 * td.d - 27 * td.d = 2 * td.d := by omega
        rw [hsub] at hg
        have hpow : (nmTheta T k) ^ (2 * td.d) * (nmTheta T k) ^ (6 * td.d) =
            (nmTheta T k) ^ (8 * td.d) := by rw [← pow_add]; congr 1; omega
        calc grade (29 * td.d) v
            ≤ (nmTheta T k) ^ (2 * td.d) * (C5 * (nmTheta T k) ^ (6 * td.d)) :=
              hg.trans (mul_le_mul_of_nonneg_left hu_27d (pow_nonneg hθ_pos.le _))
          _ = C5 * ((nmTheta T k) ^ (2 * td.d) * (nmTheta T k) ^ (6 * td.d)) := by ring
          _ = C5 * (nmTheta T k) ^ (8 * td.d) := by rw [hpow]
      have h6le8 : (nmTheta T k) ^ (6 * td.d) ≤ (nmTheta T k) ^ (8 * td.d) :=
        pow_le_pow_right₀ hθ_ge1 (by omega)
      have hTd : 1 + C5 ≤ (nmTheta T k) ^ td.d :=
        hT_growth.trans (pow_le_pow_left₀ (by linarith) hθ_geT td.d)
      have hnext : (nmTheta T (k + 1)) ^ (6 * td.d) = (nmTheta T k) ^ (9 * td.d) := by
        have h6 : 6 * td.d = 2 * (3 * td.d) := by omega
        have h9 : 3 * (3 * td.d) = 9 * td.d := by omega
        rw [h6, nmTheta_succ_pow_two_mul (by linarith), h9]
      rw [hnext, nmSeq_succ]
      have hpow9 : (nmTheta T k) ^ td.d * (nmTheta T k) ^ (8 * td.d) =
          (nmTheta T k) ^ (9 * td.d) := by
        rw [← pow_add]; congr 1; omega
      calc 1 + grade (29 * td.d) (x + v)
          ≤ 1 + grade (29 * td.d) x + grade (29 * td.d) v := by
            linarith [grade_add_le (29 * td.d) x v]
        _ ≤ (nmTheta T k) ^ (6 * td.d) + C5 * (nmTheta T k) ^ (8 * td.d) := add_le_add hx29_k hv_29d
        _ ≤ (1 + C5) * (nmTheta T k) ^ (8 * td.d) := by linarith
        _ ≤ (nmTheta T k) ^ td.d * (nmTheta T k) ^ (8 * td.d) :=
            mul_le_mul_of_nonneg_right hTd (pow_nonneg hθ_pos.le _)
        _ = (nmTheta T k) ^ (9 * td.d) := hpow9
    have he_succ : grade td.d (y - P (nmSeq P V T y (k + 1))) ≤
        ((nmTheta T (k + 1)) ^ (8 * td.d))⁻¹ := by
      rw [residual_succ_eq hV_right (td.hball_sub x hx_d_lt)]
      have hrem2d : grade (2 * td.d) (u - v) ≤ C5 * ((nmTheta T k) ^ (19 * td.d))⁻¹ := by
        have hr := sigmaSmoothing_grade_rem (by omega : 2 * td.d ≤ 27 * td.d) hθ_ge1 u
        have hsub : 27 * td.d - 2 * td.d = 25 * td.d := by omega
        rw [hsub] at hr
        have hpow : ((nmTheta T k) ^ (25 * td.d))⁻¹ * (nmTheta T k) ^ (6 * td.d) =
            ((nmTheta T k) ^ (19 * td.d))⁻¹ := by
          have hsp : 25 * td.d = 19 * td.d + 6 * td.d := by omega
          rw [hsp, pow_add, mul_inv]; field_simp [hθ_pos.ne']
        calc grade (2 * td.d) (u - v)
            ≤ ((nmTheta T k) ^ (25 * td.d))⁻¹ * (C5 * (nmTheta T k) ^ (6 * td.d)) :=
              hr.trans (mul_le_mul_of_nonneg_left hu_27d (by positivity))
          _ = C5 * (((nmTheta T k) ^ (25 * td.d))⁻¹ * (nmTheta T k) ^ (6 * td.d)) := by ring
          _ = C5 * ((nmTheta T k) ^ (19 * td.d))⁻¹ := by rw [hpow]
      have hterm1 : grade td.d (dP x (u - v)) ≤
          3 * td.C td.d * C5 * ((nmTheta T k) ^ (13 * td.d))⁻¹ := by
        have hdPe := td.hdP_est td.d x (u - v) hx_d_lt
        have heq2 : td.d + td.d = 2 * td.d := by omega
        rw [heq2] at hdPe
        have hrem_d : grade td.d (u - v) ≤ grade (2 * td.d) (u - v) :=
          grade_mono (by omega) _
        have h13 : ((nmTheta T k) ^ (19 * td.d))⁻¹ ≤ ((nmTheta T k) ^ (13 * td.d))⁻¹ :=
          inv_anti₀ (pow_pos hθ_pos _) (pow_le_pow_right₀ hθ_ge1 (by omega))
        have hsum : grade (2 * td.d) (u - v) + (1 + grade (2 * td.d) x) * grade td.d (u - v) ≤
            3 * grade (2 * td.d) (u - v) := by
          have h1 : (1 + grade (2 * td.d) x) * grade td.d (u - v) ≤
              2 * grade (2 * td.d) (u - v) := by
            calc (1 + grade (2 * td.d) x) * grade td.d (u - v)
                ≤ 2 * grade td.d (u - v) :=
                  mul_le_mul_of_nonneg_right (by linarith) (grade_nonneg td.d _)
              _ ≤ 2 * grade (2 * td.d) (u - v) := mul_le_mul_of_nonneg_left hrem_d (by norm_num)
          linarith
        calc grade td.d (dP x (u - v))
            ≤ td.C td.d * (3 * grade (2 * td.d) (u - v)) :=
              hdPe.trans (mul_le_mul_of_nonneg_left hsum (by linarith))
          _ ≤ td.C td.d * (3 * (C5 * ((nmTheta T k) ^ (19 * td.d))⁻¹)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrem2d (by norm_num))
                (by linarith)
          _ ≤ td.C td.d * (3 * (C5 * ((nmTheta T k) ^ (13 * td.d))⁻¹)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left h13 (by positivity)) (by norm_num)) (by linarith)
          _ = 3 * td.C td.d * C5 * ((nmTheta T k) ^ (13 * td.d))⁻¹ := by ring
      have hterm2 : grade td.d (P (x + v) - P x - dP x v) ≤
          3 * td.C td.d * C4 ^ 2 * ((nmTheta T k) ^ (13 * td.d))⁻¹ := by
        have hRe := td.hR_est td.d x v hx_d_lt hxv_d_lt
        have heq2 : td.d + td.d = 2 * td.d := by omega
        rw [heq2] at hRe
        have hp1 : grade (2 * td.d) v * grade td.d v ≤
            C4 ^ 2 * ((nmTheta T k) ^ (13 * td.d))⁻¹ := by
          have hmul := mul_le_mul hv_2d hv_d (grade_nonneg _ v) (by positivity)
          have hpow : ((nmTheta T k) ^ (6 * td.d))⁻¹ * ((nmTheta T k) ^ (7 * td.d))⁻¹ =
              ((nmTheta T k) ^ (13 * td.d))⁻¹ := by
            rw [← mul_inv, ← pow_add]; congr 2; omega
          calc grade (2 * td.d) v * grade td.d v
              ≤ C4 * ((nmTheta T k) ^ (6 * td.d))⁻¹ * (C4 * ((nmTheta T k) ^ (7 * td.d))⁻¹) := hmul
            _ = C4 ^ 2 * (((nmTheta T k) ^ (6 * td.d))⁻¹ * ((nmTheta T k) ^ (7 * td.d))⁻¹) := by
                ring
            _ = C4 ^ 2 * ((nmTheta T k) ^ (13 * td.d))⁻¹ := by rw [hpow]
        have hp2 : (grade td.d v) ^ 2 ≤ C4 ^ 2 * ((nmTheta T k) ^ (13 * td.d))⁻¹ := by
          have hsq := pow_le_pow_left₀ (grade_nonneg td.d v) hv_d 2
          rw [mul_pow, inv_pow, ← pow_mul] at hsq
          have h14 : ((nmTheta T k) ^ (7 * td.d * 2))⁻¹ ≤ ((nmTheta T k) ^ (13 * td.d))⁻¹ :=
            inv_anti₀ (pow_pos hθ_pos _) (pow_le_pow_right₀ hθ_ge1 (by omega))
          exact hsq.trans (mul_le_mul_of_nonneg_left h14 (sq_nonneg C4))
        have hsum : grade (2 * td.d) v * grade td.d v +
            (1 + grade (2 * td.d) x) * (grade td.d v) ^ 2 ≤
            3 * (C4 ^ 2 * ((nmTheta T k) ^ (13 * td.d))⁻¹) := by
          have h2p : (1 + grade (2 * td.d) x) * (grade td.d v) ^ 2 ≤
              2 * (C4 ^ 2 * ((nmTheta T k) ^ (13 * td.d))⁻¹) :=
            (mul_le_mul_of_nonneg_right (by linarith : 1 + grade (2 * td.d) x ≤ 2)
              (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hp2 (by norm_num))
          linarith
        calc grade td.d (P (x + v) - P x - dP x v)
            ≤ td.C td.d * (3 * (C4 ^ 2 * ((nmTheta T k) ^ (13 * td.d))⁻¹)) :=
              hRe.trans (mul_le_mul_of_nonneg_left hsum (by linarith))
          _ = 3 * td.C td.d * C4 ^ 2 * ((nmTheta T k) ^ (13 * td.d))⁻¹ := by ring
      have hTd : 3 * td.C td.d * (C5 + C4 ^ 2) ≤ (nmTheta T k) ^ td.d :=
        hT_resid.trans (pow_le_pow_left₀ (by linarith) hθ_geT td.d)
      have hnext : ((nmTheta T (k + 1)) ^ (8 * td.d))⁻¹ = ((nmTheta T k) ^ (12 * td.d))⁻¹ := by
        have h8 : 8 * td.d = 2 * (4 * td.d) := by omega
        have h12 : 3 * (4 * td.d) = 12 * td.d := by omega
        rw [h8, nmTheta_succ_pow_two_mul (by linarith), h12]
      rw [hnext]
      have hpow12 : (nmTheta T k) ^ td.d * ((nmTheta T k) ^ (13 * td.d))⁻¹ =
          ((nmTheta T k) ^ (12 * td.d))⁻¹ := by
        have hsp : 13 * td.d = td.d + 12 * td.d := by omega
        rw [hsp, pow_add, mul_inv]; field_simp [hθ_pos.ne']
      calc grade td.d (dP x (u - v) - (P (x + v) - P x - dP x v))
          ≤ grade td.d (dP x (u - v)) + grade td.d (P (x + v) - P x - dP x v) :=
            grade_sub_le td.d _ _
        _ ≤ 3 * td.C td.d * (C5 + C4 ^ 2) * ((nmTheta T k) ^ (13 * td.d))⁻¹ := by linarith
        _ ≤ (nmTheta T k) ^ td.d * ((nmTheta T k) ^ (13 * td.d))⁻¹ :=
            mul_le_mul_of_nonneg_right hTd (by positivity)
        _ = ((nmTheta T k) ^ (12 * td.d))⁻¹ := hpow12
    exact ⟨he_succ, hx29_succ, hx3_succ⟩

private lemma stepA_auxiliary_bounds
    {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {U : Set (SigmaSpace B)} {P : SigmaSpace B → SigmaSpace B}
    {dP : SigmaSpace B → SigmaSpace B →L[ℝ] SigmaSpace B}
    {V : SigmaSpace B → SigmaSpace B → SigmaSpace B}
    (td : SigmaTameBounds B U P dP V)
    {δ₁ T : ℝ} (hδ₁_le_half : δ₁ ≤ td.δ / 2) (hδ₁_le_one : δ₁ ≤ 1)
    (hT_ge4 : 4 ≤ T)
    (hT_sum : 6 * td.C 0 * (T ^ (5 * td.d))⁻¹ < δ₁ / 2)
    {y : SigmaSpace B} (hy_one : grade (29 * td.d) y ≤ 1) (k : ℕ)
    (he_k : grade td.d (y - P (nmSeq P V T y k)) ≤ ((nmTheta T k) ^ (8 * td.d))⁻¹)
    (hx29_k : 1 + grade (29 * td.d) (nmSeq P V T y k) ≤ (nmTheta T k) ^ (6 * td.d))
    (hx3_k : grade (3 * td.d) (nmSeq P V T y k) ≤
      3 * td.C 0 * ∑ j ∈ Finset.range k, ((nmTheta T j) ^ (5 * td.d))⁻¹) :
    let x := nmSeq P V T y k
    let e := y - P x
    let u := V x e
    let v := sigmaSmoothing B (nmTheta T k) u
    grade (3 * td.d) x < δ₁ / 2 ∧
      grade td.d x < td.δ ∧
      grade td.d v ≤ (3 * td.C 0) * ((nmTheta T k) ^ (7 * td.d))⁻¹ ∧
      grade td.d (u - v) ≤
        (td.C (27 * td.d) * (2 + td.C (28 * td.d))) * ((nmTheta T k) ^ (19 * td.d))⁻¹ := by
  have hd := td.hd_pos
  have hθ_ge1 : 1 ≤ nmTheta T k := nmTheta_ge_one (by linarith) k
  have hθ_pos : 0 < nmTheta T k := by linarith
  have hC0 : 1 ≤ td.C 0 := td.hC_one 0
  have hC27 : 1 ≤ td.C (27 * td.d) := td.hC_one (27 * td.d)
  have hC28 : 1 ≤ td.C (28 * td.d) := td.hC_one (28 * td.d)
  let x := nmSeq P V T y k
  let e := y - P x
  let u := V x e
  let v := sigmaSmoothing B (nmTheta T k) u
  have hx3_lt : grade (3 * td.d) x < δ₁ / 2 := by
    have hsum := nmTheta_inv_pow_sum_range_le hT_ge4 (by omega : 1 ≤ 5 * td.d) k
    have hle : 3 * td.C 0 * ∑ j ∈ Finset.range k, ((nmTheta T j) ^ (5 * td.d))⁻¹ ≤
        6 * td.C 0 * (T ^ (5 * td.d))⁻¹ := by
      have := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ 3 * td.C 0)
      linarith
    exact (hx3_k.trans hle).trans_lt hT_sum
  have hx_d_lt : grade td.d x < td.δ :=
    (grade_mono (by omega : td.d ≤ 3 * td.d) x).trans_lt
      (hx3_lt.trans_le (by linarith [td.hδ_pos]))
  have hx_d_le : grade td.d x ≤ 1 :=
    (grade_mono (by omega : td.d ≤ 3 * td.d) x).trans (hx3_lt.le.trans (by linarith))
  have he_d_le1 : grade td.d e ≤ 1 :=
    he_k.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hθ_ge1))
  have hu_0 : grade 0 u ≤ (3 * td.C 0) * ((nmTheta T k) ^ (8 * td.d))⁻¹ := by
    have hV0 := td.hV_est 0 x e hx_d_lt
    rw [zero_add] at hV0
    have h1 : grade td.d e + (1 + grade td.d x) * grade td.d e ≤ 3 * grade td.d e := by
      nlinarith [grade_nonneg td.d e]
    calc grade 0 u ≤ td.C 0 * (3 * grade td.d e) :=
          hV0.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
      _ = (3 * td.C 0) * grade td.d e := by ring
      _ ≤ (3 * td.C 0) * ((nmTheta T k) ^ (8 * td.d))⁻¹ :=
          mul_le_mul_of_nonneg_left he_k (by positivity)
  have hv_d : grade td.d v ≤ (3 * td.C 0) * ((nmTheta T k) ^ (7 * td.d))⁻¹ := by
    have hg := sigmaSmoothing_grade_gain (Nat.zero_le td.d) hθ_ge1 u
    rw [Nat.sub_zero] at hg
    have hpow : (nmTheta T k) ^ td.d * ((nmTheta T k) ^ (8 * td.d))⁻¹ =
        ((nmTheta T k) ^ (7 * td.d))⁻¹ := by
      have hsp : 8 * td.d = td.d + 7 * td.d := by omega
      rw [hsp, pow_add, mul_inv]; field_simp [hθ_pos.ne']
    calc grade td.d v ≤ (nmTheta T k) ^ td.d * ((3 * td.C 0) * ((nmTheta T k) ^ (8 * td.d))⁻¹) :=
          hg.trans (mul_le_mul_of_nonneg_left hu_0 (pow_nonneg hθ_pos.le _))
      _ = (3 * td.C 0) * ((nmTheta T k) ^ td.d * ((nmTheta T k) ^ (8 * td.d))⁻¹) := by ring
      _ = (3 * td.C 0) * ((nmTheta T k) ^ (7 * td.d))⁻¹ := by rw [hpow]
  have he_28d : grade (28 * td.d) e ≤ (1 + td.C (28 * td.d)) * (nmTheta T k) ^ (6 * td.d) := by
    have hP28 := td.hP_est (28 * td.d) x hx_d_lt
    have heq29 : 28 * td.d + td.d = 29 * td.d := by omega
    rw [heq29] at hP28
    have hy28 : grade (28 * td.d) y ≤ (nmTheta T k) ^ (6 * td.d) :=
      ((grade_mono (by omega : 28 * td.d ≤ 29 * td.d) y).trans hy_one).trans (one_le_pow₀ hθ_ge1)
    calc grade (28 * td.d) e ≤ grade (28 * td.d) y + grade (28 * td.d) (P x) := grade_sub_le _ _ _
      _ ≤ (nmTheta T k) ^ (6 * td.d) + td.C (28 * td.d) * (1 + grade (29 * td.d) x) :=
          add_le_add hy28 hP28
      _ ≤ (nmTheta T k) ^ (6 * td.d) + td.C (28 * td.d) * (nmTheta T k) ^ (6 * td.d) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hx29_k (by linarith))
      _ = (1 + td.C (28 * td.d)) * (nmTheta T k) ^ (6 * td.d) := by ring
  have hu_27d : grade (27 * td.d) u ≤
      (td.C (27 * td.d) * (2 + td.C (28 * td.d))) * (nmTheta T k) ^ (6 * td.d) := by
    have hV27 := td.hV_est (27 * td.d) x e hx_d_lt
    have heq28 : 27 * td.d + td.d = 28 * td.d := by omega
    rw [heq28] at hV27
    have hx28 : 1 + grade (28 * td.d) x ≤ (nmTheta T k) ^ (6 * td.d) := by
      have := grade_mono (by omega : 28 * td.d ≤ 29 * td.d) x; linarith
    have hprod : (1 + grade (28 * td.d) x) * grade td.d e ≤ (nmTheta T k) ^ (6 * td.d) :=
      (mul_le_mul_of_nonneg_left he_d_le1 (by linarith [grade_nonneg (28 * td.d) x])).trans
        (by linarith)
    calc grade (27 * td.d) u
        ≤ td.C (27 * td.d) * ((1 + td.C (28 * td.d)) * (nmTheta T k) ^ (6 * td.d) +
            (nmTheta T k) ^ (6 * td.d)) :=
          hV27.trans (mul_le_mul_of_nonneg_left (add_le_add he_28d hprod) (by linarith))
      _ = (td.C (27 * td.d) * (2 + td.C (28 * td.d))) * (nmTheta T k) ^ (6 * td.d) := by ring
  have hrem_d : grade td.d (u - v) ≤
      (td.C (27 * td.d) * (2 + td.C (28 * td.d))) * ((nmTheta T k) ^ (19 * td.d))⁻¹ := by
    have hr := sigmaSmoothing_grade_rem (by omega : 2 * td.d ≤ 27 * td.d) hθ_ge1 u
    have hsub : 27 * td.d - 2 * td.d = 25 * td.d := by omega
    rw [hsub] at hr
    have hpow : ((nmTheta T k) ^ (25 * td.d))⁻¹ * (nmTheta T k) ^ (6 * td.d) =
        ((nmTheta T k) ^ (19 * td.d))⁻¹ := by
      have hsp : 25 * td.d = 19 * td.d + 6 * td.d := by omega
      rw [hsp, pow_add, mul_inv]; field_simp [hθ_pos.ne']
    calc grade td.d (u - v) ≤ grade (2 * td.d) (u - v) := grade_mono (by omega) _
      _ ≤ ((nmTheta T k) ^ (25 * td.d))⁻¹ *
            ((td.C (27 * td.d) * (2 + td.C (28 * td.d))) * (nmTheta T k) ^ (6 * td.d)) :=
          hr.trans (mul_le_mul_of_nonneg_left hu_27d (by positivity))
      _ = (td.C (27 * td.d) * (2 + td.C (28 * td.d))) *
            (((nmTheta T k) ^ (25 * td.d))⁻¹ * (nmTheta T k) ^ (6 * td.d)) := by ring
      _ = (td.C (27 * td.d) * (2 + td.C (28 * td.d))) * ((nmTheta T k) ^ (19 * td.d))⁻¹ := by
          rw [hpow]
  exact ⟨hx3_lt, hx_d_lt, hv_d, hrem_d⟩

/-! ### 2. Step B: Finite-step tame bound and uniform high-order convergence -/

private lemma stepB_finite_bound
    {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {U : Set (SigmaSpace B)} {P : SigmaSpace B → SigmaSpace B}
    {dP : SigmaSpace B → SigmaSpace B →L[ℝ] SigmaSpace B}
    {V : SigmaSpace B → SigmaSpace B → SigmaSpace B}
    (td : SigmaTameBounds B U P dP V)
    {T : ℝ} (hT_ge4 : 4 ≤ T)
    (W₀ : Set (SigmaSpace B))
    (hA_ball : ∀ y ∈ W₀, ∀ k : ℕ, grade td.d (nmSeq P V T y k) < td.δ)
    (hA_ed : ∀ y ∈ W₀, ∀ k : ℕ, grade td.d (y - P (nmSeq P V T y k)) ≤ 1)
    (n : ℕ) (k : ℕ) :
    ∃ F : ℝ, 1 ≤ F ∧ ∀ y ∈ W₀,
      1 + grade (n + 20 * td.d) (nmSeq P V T y k) ≤ F * (1 + grade (n + 20 * td.d) y) := by
  have hd := td.hd_pos
  induction k with
  | zero =>
    refine ⟨1, le_rfl, fun y _ ↦ ?_⟩
    simp only [nmSeq_zero, grade_zero, add_zero, one_mul]
    linarith [grade_nonneg (n + 20 * td.d) y]
  | succ k ih =>
    obtain ⟨F, hF1, hF⟩ := ih
    let CP := td.C (n + 19 * td.d)
    let CV := td.C (n + 18 * td.d)
    have hCP1 : 1 ≤ CP := td.hC_one _
    have hCV1 : 1 ≤ CV := td.hC_one _
    let F' : ℝ := F + (nmTheta T k) ^ (2 * td.d) * CV * (1 + CP * F + F)
    have hθ_ge1 : 1 ≤ nmTheta T k := nmTheta_ge_one (by linarith) k
    have hF'1 : 1 ≤ F' := by
      have hterm : 0 ≤ (nmTheta T k) ^ (2 * td.d) * CV * (1 + CP * F + F) := by
        have : 0 ≤ nmTheta T k := by linarith
        positivity
      dsimp only [F']; linarith
    refine ⟨F', hF'1, fun y hy ↦ ?_⟩
    let x := nmSeq P V T y k
    let e := y - P x
    let u := V x e
    let v := sigmaSmoothing B (nmTheta T k) u
    let Y := 1 + grade (n + 20 * td.d) y
    have hx_d := hA_ball y hy k
    have he_d := hA_ed y hy k
    have hx20 := hF y hy
    have he19 : grade (n + 19 * td.d) e ≤ (1 + CP * F) * Y := by
      have hP19 := td.hP_est (n + 19 * td.d) x hx_d
      have hidx : n + 19 * td.d + td.d = n + 20 * td.d := by omega
      rw [hidx] at hP19
      have hy19 : grade (n + 19 * td.d) y ≤ Y := by
        have := grade_mono (by omega : n + 19 * td.d ≤ n + 20 * td.d) y; linarith
      calc grade (n + 19 * td.d) e
          ≤ grade (n + 19 * td.d) y + grade (n + 19 * td.d) (P x) := grade_sub_le _ _ _
        _ ≤ Y + CP * (F * Y) := add_le_add hy19 (hP19.trans (mul_le_mul_of_nonneg_left hx20
              (by linarith)))
        _ = (1 + CP * F) * Y := by ring
    have hu18 : grade (n + 18 * td.d) u ≤ CV * (1 + CP * F + F) * Y := by
      have hV18 := td.hV_est (n + 18 * td.d) x e hx_d
      have hidx : n + 18 * td.d + td.d = n + 19 * td.d := by omega
      rw [hidx] at hV18
      have hx19 : 1 + grade (n + 19 * td.d) x ≤ F * Y := by
        have := grade_mono (by omega : n + 19 * td.d ≤ n + 20 * td.d) x; linarith
      have hprod : (1 + grade (n + 19 * td.d) x) * grade td.d e ≤ F * Y :=
        (mul_le_mul_of_nonneg_left he_d (by linarith [grade_nonneg (n + 19 * td.d) x])).trans
          (by linarith)
      calc grade (n + 18 * td.d) u
          ≤ CV * ((1 + CP * F) * Y + F * Y) :=
            hV18.trans (mul_le_mul_of_nonneg_left (add_le_add he19 hprod) (by linarith))
        _ = CV * (1 + CP * F + F) * Y := by ring
    have hv20 : grade (n + 20 * td.d) v ≤
        (nmTheta T k) ^ (2 * td.d) * (CV * (1 + CP * F + F) * Y) := by
      have hg := sigmaSmoothing_grade_gain (by omega : n + 18 * td.d ≤ n + 20 * td.d) hθ_ge1 u
      have hsub : n + 20 * td.d - (n + 18 * td.d) = 2 * td.d := by omega
      rw [hsub] at hg
      exact hg.trans (mul_le_mul_of_nonneg_left hu18 (pow_nonneg (by linarith) _))
    rw [nmSeq_succ]
    calc 1 + grade (n + 20 * td.d) (x + v)
        ≤ 1 + grade (n + 20 * td.d) x + grade (n + 20 * td.d) v := by
          linarith [grade_add_le (n + 20 * td.d) x v]
      _ ≤ F * Y + (nmTheta T k) ^ (2 * td.d) * (CV * (1 + CP * F + F) * Y) :=
          add_le_add hx20 hv20
      _ = F' * Y := by dsimp only [F']; ring

private lemma stepB_tail_bounds
    {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {U : Set (SigmaSpace B)} {P : SigmaSpace B → SigmaSpace B}
    {dP : SigmaSpace B → SigmaSpace B →L[ℝ] SigmaSpace B}
    {V : SigmaSpace B → SigmaSpace B → SigmaSpace B}
    (hV_right : ∀ x ∈ U, ∀ h, dP x (V x h) = h)
    (td : SigmaTameBounds B U P dP V)
    {T : ℝ} (hT_ge4 : 4 ≤ T)
    (W₀ : Set (SigmaSpace B))
    (hA_ball : ∀ y ∈ W₀, ∀ k : ℕ, grade td.d (nmSeq P V T y k) < td.δ)
    (hA_ed : ∀ y ∈ W₀, ∀ k : ℕ,
      grade td.d (y - P (nmSeq P V T y k)) ≤ ((nmTheta T k) ^ (8 * td.d))⁻¹)
    (hA_vd : ∀ y ∈ W₀, ∀ k : ℕ,
      grade td.d (sigmaSmoothing B (nmTheta T k)
        (V (nmSeq P V T y k) (y - P (nmSeq P V T y k)))) ≤
        (3 * td.C 0) * ((nmTheta T k) ^ (7 * td.d))⁻¹)
    (hA_remd : ∀ y ∈ W₀, ∀ k : ℕ,
      grade td.d (V (nmSeq P V T y k) (y - P (nmSeq P V T y k)) -
        sigmaSmoothing B (nmTheta T k) (V (nmSeq P V T y k) (y - P (nmSeq P V T y k)))) ≤
        (td.C (27 * td.d) * (2 + td.C (28 * td.d))) * ((nmTheta T k) ^ (19 * td.d))⁻¹)
    (n : ℕ) :
    ∃ (k₀ : ℕ) (M : ℝ), 1 ≤ M ∧ ∀ y ∈ W₀, ∀ k ≥ k₀,
      let x := nmSeq P V T y k
      let e := y - P x
      let v := sigmaSmoothing B (nmTheta T k) (V x e)
      let Y := 1 + grade (n + 20 * td.d) y
      grade (n + 2 * td.d) e ≤ M * ((nmTheta T k) ^ (4 * td.d))⁻¹ * Y ∧
        1 + grade (n + 2 * td.d) x ≤ M * Y ∧
        grade (n + 2 * td.d) v ≤ 2 * td.C (n + td.d) * M * ((nmTheta T k) ^ (3 * td.d))⁻¹ * Y := by
  have hd := td.hd_pos
  let C4 : ℝ := 3 * td.C 0
  let C5 : ℝ := td.C (27 * td.d) * (2 + td.C (28 * td.d))
  let CP19 : ℝ := td.C (n + 19 * td.d)
  let CV18 : ℝ := td.C (n + 18 * td.d)
  let CV1 : ℝ := td.C (n + td.d)
  let C2 : ℝ := td.C (n + 2 * td.d)
  let CB : ℝ := CV18 * (2 + CP19)
  have hC4_pos : 1 ≤ C4 := by linarith [td.hC_one 0]
  have hC5_pos : 1 ≤ C5 := by
    have h1 := td.hC_one (27 * td.d); have h2 := td.hC_one (28 * td.d); nlinarith
  have hCP19 : 1 ≤ CP19 := td.hC_one _
  have hCV18 : 1 ≤ CV18 := td.hC_one _
  have hCV1 : 1 ≤ CV1 := td.hC_one _
  have hC2 : 1 ≤ C2 := td.hC_one _
  have hCB_pos : 1 ≤ CB := by nlinarith
  let R₀ : ℝ := max (1 + CB) (max (8 * CV1) (C2 * (CB + C5 + 2 * CV1 * C4 + C4 ^ 2)))
  obtain ⟨k₀, hk₀⟩ := exists_nmTheta_ge hT_ge4 R₀
  have hθ0_ge1 : 1 ≤ nmTheta T k₀ := nmTheta_ge_one (by linarith) k₀
  have hθ0_pos : 0 < nmTheta T k₀ := by linarith
  have hk₀_grow : 1 + CB ≤ (nmTheta T k₀) ^ td.d :=
    ((le_max_left _ _).trans hk₀).trans (le_self_pow₀ hθ0_ge1 (by omega))
  have hk₀_sum : 4 * CV1 * ((nmTheta T k₀) ^ (3 * td.d))⁻¹ ≤ 1 / 2 := by
    have h8 : 8 * CV1 ≤ (nmTheta T k₀) ^ (3 * td.d) :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans hk₀).trans
        (le_self_pow₀ hθ0_ge1 (by omega))
    have hp : 0 < (nmTheta T k₀) ^ (3 * td.d) := pow_pos hθ0_pos _
    rw [mul_inv_le_iff₀ hp]; linarith
  have hk₀_res : C2 * (CB + C5 + 2 * CV1 * C4 + C4 ^ 2) ≤ (nmTheta T k₀) ^ (2 * td.d) :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans hk₀).trans
      (le_self_pow₀ hθ0_ge1 (by omega))
  have hA_ed1 : ∀ y ∈ W₀, ∀ k : ℕ, grade td.d (y - P (nmSeq P V T y k)) ≤ 1 := fun y hy k ↦
    (hA_ed y hy k).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (nmTheta_ge_one (by linarith) k)))
  obtain ⟨F₀, hF₀1, hF₀⟩ := stepB_finite_bound td hT_ge4 W₀ hA_ball hA_ed1 n k₀
  let F_e : ℝ := 1 + C2 * F₀
  let M : ℝ := max (2 * F₀) (F_e * (nmTheta T k₀) ^ (4 * td.d))
  have hM1 : 1 ≤ M := by linarith [le_max_left (2 * F₀) (F_e * (nmTheta T k₀) ^ (4 * td.d))]
  refine ⟨k₀, M, hM1, fun y hy k hk ↦ ?_⟩
  let Y : ℝ := 1 + grade (n + 20 * td.d) y
  have hY_pos : 0 < Y := by linarith [grade_nonneg (n + 20 * td.d) y]
  suffices hmain : ∀ m : ℕ,
      let j := k₀ + m
      grade (n + 2 * td.d) (y - P (nmSeq P V T y j)) ≤ M * ((nmTheta T j) ^ (4 * td.d))⁻¹ * Y ∧
        1 + grade (n + 20 * td.d) (nmSeq P V T y j) ≤ M * (nmTheta T j) ^ (6 * td.d) * Y ∧
        1 + grade (n + 2 * td.d) (nmSeq P V T y j) ≤
          (M / 2 + 2 * CV1 * M * ∑ i ∈ Finset.Ico k₀ j, ((nmTheta T i) ^ (3 * td.d))⁻¹) * Y by
    have hm := hmain (k - k₀)
    have hkj : k₀ + (k - k₀) = k := Nat.add_sub_cancel' hk
    rw [hkj] at hm
    obtain ⟨h1, _, h3⟩ := hm
    have hsum_le : ∑ i ∈ Finset.Ico k₀ k, ((nmTheta T i) ^ (3 * td.d))⁻¹ ≤
        2 * ((nmTheta T k₀) ^ (3 * td.d))⁻¹ := nmTheta_inv_pow_sum_Ico_le hT_ge4 (by omega) k₀ k
    have h4 : 1 + grade (n + 2 * td.d) (nmSeq P V T y k) ≤ M * Y := by
      have hcoeff : M / 2 + 2 * CV1 * M *
          ∑ i ∈ Finset.Ico k₀ k, ((nmTheta T i) ^ (3 * td.d))⁻¹ ≤ M := by
        have hstep : 2 * CV1 * M * ∑ i ∈ Finset.Ico k₀ k, ((nmTheta T i) ^ (3 * td.d))⁻¹ ≤
            4 * CV1 * ((nmTheta T k₀) ^ (3 * td.d))⁻¹ * M := by
          have := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * CV1 * M)
          linarith
        have hstep2 : 4 * CV1 * ((nmTheta T k₀) ^ (3 * td.d))⁻¹ * M ≤ (1 / 2) * M :=
          mul_le_mul_of_nonneg_right hk₀_sum (by linarith)
        linarith
      exact h3.trans (mul_le_mul_of_nonneg_right hcoeff hY_pos.le)
    have hθk_ge1 : 1 ≤ nmTheta T k := nmTheta_ge_one (by linarith) k
    have hθk_pos : 0 < nmTheta T k := by linarith
    have hv_bound : grade (n + 2 * td.d) (sigmaSmoothing B (nmTheta T k)
        (V (nmSeq P V T y k) (y - P (nmSeq P V T y k)))) ≤
        2 * CV1 * M * ((nmTheta T k) ^ (3 * td.d))⁻¹ * Y := by
      have hV1 := td.hV_est (n + td.d) (nmSeq P V T y k) (y - P (nmSeq P V T y k)) (hA_ball y hy k)
      have hidx : n + td.d + td.d = n + 2 * td.d := by omega
      rw [hidx] at hV1
      have h8le4 : ((nmTheta T k) ^ (8 * td.d))⁻¹ ≤ ((nmTheta T k) ^ (4 * td.d))⁻¹ :=
        inv_anti₀ (pow_pos hθk_pos _) (pow_le_pow_right₀ hθk_ge1 (by omega))
      have hprod : (1 + grade (n + 2 * td.d) (nmSeq P V T y k)) *
          grade td.d (y - P (nmSeq P V T y k)) ≤ M * ((nmTheta T k) ^ (4 * td.d))⁻¹ * Y := by
        calc (1 + grade (n + 2 * td.d) (nmSeq P V T y k)) *
              grade td.d (y - P (nmSeq P V T y k))
            ≤ (M * Y) * ((nmTheta T k) ^ (8 * td.d))⁻¹ :=
              mul_le_mul h4 (hA_ed y hy k) (grade_nonneg td.d _) (by positivity)
          _ ≤ (M * Y) * ((nmTheta T k) ^ (4 * td.d))⁻¹ :=
              mul_le_mul_of_nonneg_left h8le4 (by positivity)
          _ = M * ((nmTheta T k) ^ (4 * td.d))⁻¹ * Y := by ring
      have hu1 : grade (n + td.d) (V (nmSeq P V T y k) (y - P (nmSeq P V T y k))) ≤
          2 * CV1 * M * ((nmTheta T k) ^ (4 * td.d))⁻¹ * Y := by
        calc grade (n + td.d) (V (nmSeq P V T y k) (y - P (nmSeq P V T y k)))
            ≤ CV1 * (M * ((nmTheta T k) ^ (4 * td.d))⁻¹ * Y +
                M * ((nmTheta T k) ^ (4 * td.d))⁻¹ * Y) :=
              hV1.trans (mul_le_mul_of_nonneg_left (add_le_add h1 hprod) (by linarith))
          _ = 2 * CV1 * M * ((nmTheta T k) ^ (4 * td.d))⁻¹ * Y := by ring
      have hg := sigmaSmoothing_grade_gain (by omega : n + td.d ≤ n + 2 * td.d) hθk_ge1
        (V (nmSeq P V T y k) (y - P (nmSeq P V T y k)))
      have hsub : n + 2 * td.d - (n + td.d) = td.d := by omega
      rw [hsub] at hg
      have hpow : (nmTheta T k) ^ td.d * ((nmTheta T k) ^ (4 * td.d))⁻¹ =
          ((nmTheta T k) ^ (3 * td.d))⁻¹ := by
        have hsp : 4 * td.d = td.d + 3 * td.d := by omega
        rw [hsp, pow_add, mul_inv]; field_simp [hθk_pos.ne']
      calc grade (n + 2 * td.d) (sigmaSmoothing B (nmTheta T k)
              (V (nmSeq P V T y k) (y - P (nmSeq P V T y k))))
          ≤ (nmTheta T k) ^ td.d * (2 * CV1 * M * ((nmTheta T k) ^ (4 * td.d))⁻¹ * Y) :=
            hg.trans (mul_le_mul_of_nonneg_left hu1 (pow_nonneg hθk_pos.le _))
        _ = 2 * CV1 * M * ((nmTheta T k) ^ td.d * ((nmTheta T k) ^ (4 * td.d))⁻¹) * Y := by ring
        _ = 2 * CV1 * M * ((nmTheta T k) ^ (3 * td.d))⁻¹ * Y := by rw [hpow]
    exact ⟨h1, h4, hv_bound⟩
  intro m
  induction m with
  | zero =>
    simp only [Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    have hx20 := hF₀ y hy
    have hx2 : 1 + grade (n + 2 * td.d) (nmSeq P V T y k₀) ≤ F₀ * Y := by
      have := grade_mono (by omega : n + 2 * td.d ≤ n + 20 * td.d) (nmSeq P V T y k₀); linarith
    refine ⟨?_, ?_, ?_⟩
    · have hP2 := td.hP_est (n + 2 * td.d) (nmSeq P V T y k₀) (hA_ball y hy k₀)
      have hx3 : 1 + grade (n + 2 * td.d + td.d) (nmSeq P V T y k₀) ≤ F₀ * Y := by
        have := grade_mono (by omega : n + 2 * td.d + td.d ≤ n + 20 * td.d) (nmSeq P V T y k₀)
        linarith
      have hy2 : grade (n + 2 * td.d) y ≤ Y := by
        have := grade_mono (by omega : n + 2 * td.d ≤ n + 20 * td.d) y; linarith
      have he_le : grade (n + 2 * td.d) (y - P (nmSeq P V T y k₀)) ≤ F_e * Y := by
        calc grade (n + 2 * td.d) (y - P (nmSeq P V T y k₀))
            ≤ grade (n + 2 * td.d) y + grade (n + 2 * td.d) (P (nmSeq P V T y k₀)) :=
              grade_sub_le _ _ _
          _ ≤ Y + C2 * (F₀ * Y) := add_le_add hy2 (hP2.trans (mul_le_mul_of_nonneg_left hx3
                (by linarith)))
          _ = F_e * Y := by dsimp only [F_e, C2]; ring
      have hFe_le : F_e ≤ M * ((nmTheta T k₀) ^ (4 * td.d))⁻¹ := by
        rw [le_mul_inv_iff₀ (pow_pos hθ0_pos _)]
        exact le_max_right _ _
      exact he_le.trans (mul_le_mul_of_nonneg_right hFe_le hY_pos.le)
    · have hM20 : F₀ ≤ M * (nmTheta T k₀) ^ (6 * td.d) := by
        have h1 : F₀ ≤ M := by linarith [le_max_left (2 * F₀) (F_e * (nmTheta T k₀) ^ (4 * td.d))]
        exact h1.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hθ0_ge1))
      exact hx20.trans (mul_le_mul_of_nonneg_right hM20 hY_pos.le)
    · have hMhalf : F₀ ≤ M / 2 := by
        linarith [le_max_left (2 * F₀) (F_e * (nmTheta T k₀) ^ (4 * td.d))]
      exact hx2.trans (mul_le_mul_of_nonneg_right hMhalf hY_pos.le)
  | succ m ih =>
    obtain ⟨he_j, hx20_j, hx2_j⟩ := ih
    let j := k₀ + m
    have hj_ge : k₀ ≤ j := Nat.le_add_right k₀ m
    have hθj_ge0 : nmTheta T k₀ ≤ nmTheta T j := by
      have h1 := nmTheta_add_ge_two_pow_mul hT_ge4 k₀ m
      have h2 : nmTheta T k₀ ≤ (2 : ℝ) ^ m * nmTheta T k₀ :=
        le_mul_of_one_le_left hθ0_pos.le (one_le_pow₀ (by norm_num))
      exact h2.trans h1
    have hθj_ge1 : 1 ≤ nmTheta T j := hθ0_ge1.trans hθj_ge0
    have hθj_pos : 0 < nmTheta T j := by linarith
    let x := nmSeq P V T y j
    let e := y - P x
    let u := V x e
    let v := sigmaSmoothing B (nmTheta T j) u
    have hx_d := hA_ball y hy j
    have hx_next_d := hA_ball y hy (j + 1)
    have he_d := hA_ed y hy j
    have hv_d := hA_vd y hy j
    have hrem_d := hA_remd y hy j
    have hsum_j : ∑ i ∈ Finset.Ico k₀ j, ((nmTheta T i) ^ (3 * td.d))⁻¹ ≤
        2 * ((nmTheta T k₀) ^ (3 * td.d))⁻¹ := nmTheta_inv_pow_sum_Ico_le hT_ge4 (by omega) k₀ j
    have hx2_MY : 1 + grade (n + 2 * td.d) x ≤ M * Y := by
      have hstep : 2 * CV1 * M * ∑ i ∈ Finset.Ico k₀ j, ((nmTheta T i) ^ (3 * td.d))⁻¹ ≤
          4 * CV1 * ((nmTheta T k₀) ^ (3 * td.d))⁻¹ * M := by
        have := mul_le_mul_of_nonneg_left hsum_j (by positivity : 0 ≤ 2 * CV1 * M)
        linarith
      have hstep2 : 4 * CV1 * ((nmTheta T k₀) ^ (3 * td.d))⁻¹ * M ≤ (1 / 2) * M :=
        mul_le_mul_of_nonneg_right hk₀_sum (by linarith)
      exact hx2_j.trans (mul_le_mul_of_nonneg_right (by linarith) hY_pos.le)
    have hu_1 : grade (n + td.d) u ≤ 2 * CV1 * M * ((nmTheta T j) ^ (4 * td.d))⁻¹ * Y := by
      have hV1 := td.hV_est (n + td.d) x e hx_d
      have hidx : n + td.d + td.d = n + 2 * td.d := by omega
      rw [hidx] at hV1
      have h8le4 : ((nmTheta T j) ^ (8 * td.d))⁻¹ ≤ ((nmTheta T j) ^ (4 * td.d))⁻¹ :=
        inv_anti₀ (pow_pos hθj_pos _) (pow_le_pow_right₀ hθj_ge1 (by omega))
      have hprod : (1 + grade (n + 2 * td.d) x) * grade td.d e ≤
          M * ((nmTheta T j) ^ (4 * td.d))⁻¹ * Y := by
        calc (1 + grade (n + 2 * td.d) x) * grade td.d e
            ≤ (M * Y) * ((nmTheta T j) ^ (8 * td.d))⁻¹ :=
              mul_le_mul hx2_MY he_d (grade_nonneg td.d e) (by positivity)
          _ ≤ (M * Y) * ((nmTheta T j) ^ (4 * td.d))⁻¹ :=
              mul_le_mul_of_nonneg_left h8le4 (by positivity)
          _ = M * ((nmTheta T j) ^ (4 * td.d))⁻¹ * Y := by ring
      calc grade (n + td.d) u
          ≤ CV1 * (M * ((nmTheta T j) ^ (4 * td.d))⁻¹ * Y +
              M * ((nmTheta T j) ^ (4 * td.d))⁻¹ * Y) :=
            hV1.trans (mul_le_mul_of_nonneg_left (add_le_add he_j hprod) (by linarith))
        _ = 2 * CV1 * M * ((nmTheta T j) ^ (4 * td.d))⁻¹ * Y := by ring
    have hv_gainB : ∀ r : ℕ, r ≤ 2 → grade (n + (r + 1) * td.d) v ≤
        2 * CV1 * M * ((nmTheta T j) ^ ((4 - r) * td.d))⁻¹ * Y := fun r hr ↦ by
      have hg := sigmaSmoothing_grade_gain
        (Nat.add_le_add_left (Nat.le_mul_of_pos_left td.d (Nat.succ_pos r)) n) hθj_ge1 u
      have hsub : n + (r + 1) * td.d - (n + td.d) = r * td.d := by
        rw [add_mul, one_mul]; omega
      rw [hsub] at hg
      have hpow : (nmTheta T j) ^ (r * td.d) * ((nmTheta T j) ^ (4 * td.d))⁻¹ =
          ((nmTheta T j) ^ ((4 - r) * td.d))⁻¹ := by
        have hsp : 4 * td.d = r * td.d + (4 - r) * td.d := by
          have : r + (4 - r) = 4 := by omega
          calc 4 * td.d = (r + (4 - r)) * td.d := by rw [this]
            _ = r * td.d + (4 - r) * td.d := add_mul _ _ _
        rw [hsp, pow_add, mul_inv]; field_simp [hθj_pos.ne']
      calc grade (n + (r + 1) * td.d) v
          ≤ (nmTheta T j) ^ (r * td.d) * (2 * CV1 * M * ((nmTheta T j) ^ (4 * td.d))⁻¹ * Y) :=
            hg.trans (mul_le_mul_of_nonneg_left hu_1 (pow_nonneg hθj_pos.le _))
        _ = 2 * CV1 * M * ((nmTheta T j) ^ (r * td.d) * ((nmTheta T j) ^ (4 * td.d))⁻¹) * Y := by
            ring
        _ = 2 * CV1 * M * ((nmTheta T j) ^ ((4 - r) * td.d))⁻¹ * Y := by rw [hpow]
    have hv_2 : grade (n + 2 * td.d) v ≤ 2 * CV1 * M * ((nmTheta T j) ^ (3 * td.d))⁻¹ * Y :=
      hv_gainB 1 (by omega)
    have hv_3 : grade (n + 3 * td.d) v ≤ 2 * CV1 * M * ((nmTheta T j) ^ (2 * td.d))⁻¹ * Y :=
      hv_gainB 2 (by omega)
    have hx2_succ : 1 + grade (n + 2 * td.d) (nmSeq P V T y (k₀ + (m + 1))) ≤
        (M / 2 + 2 * CV1 * M *
          ∑ i ∈ Finset.Ico k₀ (k₀ + (m + 1)), ((nmTheta T i) ^ (3 * td.d))⁻¹) * Y := by
      have heqj : k₀ + (m + 1) = j + 1 := by omega
      rw [heqj, Finset.sum_Ico_succ_top hj_ge, nmSeq_succ]
      have hadd := grade_add_le (n + 2 * td.d) x v
      linarith
    have hu_18 : grade (n + 18 * td.d) u ≤ CB * M * (nmTheta T j) ^ (6 * td.d) * Y := by
      have hP19 := td.hP_est (n + 19 * td.d) x hx_d
      have hidx20 : n + 19 * td.d + td.d = n + 20 * td.d := by omega
      rw [hidx20] at hP19
      have hy19 : grade (n + 19 * td.d) y ≤ M * (nmTheta T j) ^ (6 * td.d) * Y := by
        have h1 : grade (n + 19 * td.d) y ≤ Y := by
          have := grade_mono (by omega : n + 19 * td.d ≤ n + 20 * td.d) y; linarith
        have h2 : 1 ≤ M * (nmTheta T j) ^ (6 * td.d) :=
          one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hθj_ge1)
        exact h1.trans (le_mul_of_one_le_left hY_pos.le h2)
      have he19 : grade (n + 19 * td.d) e ≤ (1 + CP19) * M * (nmTheta T j) ^ (6 * td.d) * Y := by
        calc grade (n + 19 * td.d) e
            ≤ grade (n + 19 * td.d) y + grade (n + 19 * td.d) (P x) := grade_sub_le _ _ _
          _ ≤ M * (nmTheta T j) ^ (6 * td.d) * Y + CP19 * (M * (nmTheta T j) ^ (6 * td.d) * Y) :=
              add_le_add hy19 (hP19.trans (mul_le_mul_of_nonneg_left hx20_j (by linarith)))
          _ = (1 + CP19) * M * (nmTheta T j) ^ (6 * td.d) * Y := by ring
      have hV18 := td.hV_est (n + 18 * td.d) x e hx_d
      have hidx19 : n + 18 * td.d + td.d = n + 19 * td.d := by omega
      rw [hidx19] at hV18
      have hx19 : 1 + grade (n + 19 * td.d) x ≤ M * (nmTheta T j) ^ (6 * td.d) * Y := by
        have := grade_mono (by omega : n + 19 * td.d ≤ n + 20 * td.d) x; linarith
      have he_d1 : grade td.d e ≤ 1 := hA_ed1 y hy j
      have hprod : (1 + grade (n + 19 * td.d) x) * grade td.d e ≤
          M * (nmTheta T j) ^ (6 * td.d) * Y :=
        (mul_le_mul_of_nonneg_left he_d1 (by linarith [grade_nonneg (n + 19 * td.d) x])).trans
          (by linarith)
      calc grade (n + 18 * td.d) u
          ≤ CV18 * ((1 + CP19) * M * (nmTheta T j) ^ (6 * td.d) * Y +
              M * (nmTheta T j) ^ (6 * td.d) * Y) :=
            hV18.trans (mul_le_mul_of_nonneg_left (add_le_add he19 hprod) (by linarith))
        _ = CB * M * (nmTheta T j) ^ (6 * td.d) * Y := by dsimp only [CB]; ring
    have hx20_succ : 1 + grade (n + 20 * td.d) (nmSeq P V T y (k₀ + (m + 1))) ≤
        M * (nmTheta T (k₀ + (m + 1))) ^ (6 * td.d) * Y := by
      have heqj : k₀ + (m + 1) = j + 1 := by omega
      rw [heqj, nmSeq_succ]
      have hv20 : grade (n + 20 * td.d) v ≤ CB * M * (nmTheta T j) ^ (8 * td.d) * Y := by
        have hg := sigmaSmoothing_grade_gain (by omega : n + 18 * td.d ≤ n + 20 * td.d) hθj_ge1 u
        have hsub : n + 20 * td.d - (n + 18 * td.d) = 2 * td.d := by omega
        rw [hsub] at hg
        have hpow : (nmTheta T j) ^ (2 * td.d) * (nmTheta T j) ^ (6 * td.d) =
            (nmTheta T j) ^ (8 * td.d) := by rw [← pow_add]; congr 1; omega
        calc grade (n + 20 * td.d) v
            ≤ (nmTheta T j) ^ (2 * td.d) * (CB * M * (nmTheta T j) ^ (6 * td.d) * Y) :=
              hg.trans (mul_le_mul_of_nonneg_left hu_18 (pow_nonneg hθj_pos.le _))
          _ = CB * M * ((nmTheta T j) ^ (2 * td.d) * (nmTheta T j) ^ (6 * td.d)) * Y := by ring
          _ = CB * M * (nmTheta T j) ^ (8 * td.d) * Y := by rw [hpow]
      have h6le8 : (nmTheta T j) ^ (6 * td.d) ≤ (nmTheta T j) ^ (8 * td.d) :=
        pow_le_pow_right₀ hθj_ge1 (by omega)
      have hgrow : 1 + CB ≤ (nmTheta T j) ^ td.d :=
        hk₀_grow.trans (pow_le_pow_left₀ hθ0_pos.le hθj_ge0 td.d)
      have hnext : (nmTheta T (j + 1)) ^ (6 * td.d) = (nmTheta T j) ^ (9 * td.d) := by
        have h6 : 6 * td.d = 2 * (3 * td.d) := by omega
        have h9 : 3 * (3 * td.d) = 9 * td.d := by omega
        rw [h6, nmTheta_succ_pow_two_mul (by linarith), h9]
      rw [hnext]
      have hpow9 : (nmTheta T j) ^ td.d * (nmTheta T j) ^ (8 * td.d) =
          (nmTheta T j) ^ (9 * td.d) := by
        rw [← pow_add]; congr 1; omega
      calc 1 + grade (n + 20 * td.d) (x + v)
          ≤ 1 + grade (n + 20 * td.d) x + grade (n + 20 * td.d) v := by
            linarith [grade_add_le (n + 20 * td.d) x v]
        _ ≤ M * (nmTheta T j) ^ (6 * td.d) * Y + CB * M * (nmTheta T j) ^ (8 * td.d) * Y :=
            add_le_add hx20_j hv20
        _ ≤ (1 + CB) * (M * (nmTheta T j) ^ (8 * td.d) * Y) := by
            have := mul_le_mul_of_nonneg_left h6le8 (by positivity : 0 ≤ M)
            have := mul_le_mul_of_nonneg_right this hY_pos.le
            linarith
        _ ≤ (nmTheta T j) ^ td.d * (M * (nmTheta T j) ^ (8 * td.d) * Y) :=
            mul_le_mul_of_nonneg_right hgrow (by positivity)
        _ = M * ((nmTheta T j) ^ td.d * (nmTheta T j) ^ (8 * td.d)) * Y := by ring
        _ = M * (nmTheta T j) ^ (9 * td.d) * Y := by rw [hpow9]
    have he_succ : grade (n + 2 * td.d) (y - P (nmSeq P V T y (k₀ + (m + 1)))) ≤
        M * ((nmTheta T (k₀ + (m + 1))) ^ (4 * td.d))⁻¹ * Y := by
      have heqj : k₀ + (m + 1) = j + 1 := by omega
      rw [heqj, residual_succ_eq hV_right (td.hball_sub x hx_d)]
      have hx3_20 : 1 + grade (n + 3 * td.d) x ≤ M * (nmTheta T j) ^ (6 * td.d) * Y := by
        have := grade_mono (by omega : n + 3 * td.d ≤ n + 20 * td.d) x; linarith
      have hrem3 : grade (n + 3 * td.d) (u - v) ≤
          CB * M * ((nmTheta T j) ^ (9 * td.d))⁻¹ * Y := by
        have hr := sigmaSmoothing_grade_rem (by omega : n + 3 * td.d ≤ n + 18 * td.d) hθj_ge1 u
        have hsub : n + 18 * td.d - (n + 3 * td.d) = 15 * td.d := by omega
        rw [hsub] at hr
        have hpow : ((nmTheta T j) ^ (15 * td.d))⁻¹ * (nmTheta T j) ^ (6 * td.d) =
            ((nmTheta T j) ^ (9 * td.d))⁻¹ := by
          have hsp : 15 * td.d = 9 * td.d + 6 * td.d := by omega
          rw [hsp, pow_add, mul_inv]; field_simp [hθj_pos.ne']
        calc grade (n + 3 * td.d) (u - v)
            ≤ ((nmTheta T j) ^ (15 * td.d))⁻¹ * (CB * M * (nmTheta T j) ^ (6 * td.d) * Y) :=
              hr.trans (mul_le_mul_of_nonneg_left hu_18 (by positivity))
          _ = CB * M * (((nmTheta T j) ^ (15 * td.d))⁻¹ * (nmTheta T j) ^ (6 * td.d)) * Y := by
              ring
          _ = CB * M * ((nmTheta T j) ^ (9 * td.d))⁻¹ * Y := by rw [hpow]
      have h9le8 : ((nmTheta T j) ^ (9 * td.d))⁻¹ ≤ ((nmTheta T j) ^ (8 * td.d))⁻¹ :=
        inv_anti₀ (pow_pos hθj_pos _) (pow_le_pow_right₀ hθj_ge1 (by omega))
      have h13le8 : ((nmTheta T j) ^ (13 * td.d))⁻¹ ≤ ((nmTheta T j) ^ (8 * td.d))⁻¹ :=
        inv_anti₀ (pow_pos hθj_pos _) (pow_le_pow_right₀ hθj_ge1 (by omega))
      have hterm1 : grade (n + 2 * td.d) (dP x (u - v)) ≤
          C2 * (CB + C5) * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y := by
        have hdPe := td.hdP_est (n + 2 * td.d) x (u - v) hx_d
        have hidx3 : n + 2 * td.d + td.d = n + 3 * td.d := by omega
        rw [hidx3] at hdPe
        have hprod : (1 + grade (n + 3 * td.d) x) * grade td.d (u - v) ≤
            C5 * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y := by
          have hpow : (nmTheta T j) ^ (6 * td.d) * ((nmTheta T j) ^ (19 * td.d))⁻¹ =
              ((nmTheta T j) ^ (13 * td.d))⁻¹ := by
            have hsp : 19 * td.d = 6 * td.d + 13 * td.d := by omega
            rw [hsp, pow_add, mul_inv]; field_simp [hθj_pos.ne']
          calc (1 + grade (n + 3 * td.d) x) * grade td.d (u - v)
              ≤ (M * (nmTheta T j) ^ (6 * td.d) * Y) * (C5 * ((nmTheta T j) ^ (19 * td.d))⁻¹) :=
                mul_le_mul hx3_20 hrem_d (grade_nonneg td.d _) (by positivity)
            _ = C5 * M * ((nmTheta T j) ^ (6 * td.d) * ((nmTheta T j) ^ (19 * td.d))⁻¹) * Y := by
                ring
            _ = C5 * M * ((nmTheta T j) ^ (13 * td.d))⁻¹ * Y := by rw [hpow]
            _ ≤ C5 * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y := by
                have := mul_le_mul_of_nonneg_left h13le8 (by positivity : 0 ≤ C5 * M)
                exact mul_le_mul_of_nonneg_right this hY_pos.le
        have hrem3' : grade (n + 3 * td.d) (u - v) ≤
            CB * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y :=
          hrem3.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h9le8 (by positivity)) hY_pos.le)
        calc grade (n + 2 * td.d) (dP x (u - v))
            ≤ C2 * (CB * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y +
                C5 * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y) :=
              hdPe.trans (mul_le_mul_of_nonneg_left (add_le_add hrem3' hprod) (by linarith))
          _ = C2 * (CB + C5) * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y := by ring
      have hterm2 : grade (n + 2 * td.d) (P (x + v) - P x - dP x v) ≤
          C2 * (2 * CV1 * C4 + C4 ^ 2) * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y := by
        have hRe := td.hR_est (n + 2 * td.d) x v hx_d (by simpa [x, v, nmSeq_succ] using hx_next_d)
        have hidx3 : n + 2 * td.d + td.d = n + 3 * td.d := by omega
        rw [hidx3] at hRe
        have hp1 : grade (n + 3 * td.d) v * grade td.d v ≤
            2 * CV1 * C4 * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y := by
          have hpow : ((nmTheta T j) ^ (2 * td.d))⁻¹ * ((nmTheta T j) ^ (7 * td.d))⁻¹ =
              ((nmTheta T j) ^ (9 * td.d))⁻¹ := by
            rw [← mul_inv, ← pow_add]; congr 2; omega
          calc grade (n + 3 * td.d) v * grade td.d v
              ≤ (2 * CV1 * M * ((nmTheta T j) ^ (2 * td.d))⁻¹ * Y) *
                  (C4 * ((nmTheta T j) ^ (7 * td.d))⁻¹) :=
                mul_le_mul hv_3 hv_d (grade_nonneg td.d v) (by positivity)
            _ = 2 * CV1 * C4 * M *
                  (((nmTheta T j) ^ (2 * td.d))⁻¹ * ((nmTheta T j) ^ (7 * td.d))⁻¹) * Y := by ring
            _ = 2 * CV1 * C4 * M * ((nmTheta T j) ^ (9 * td.d))⁻¹ * Y := by rw [hpow]
            _ ≤ 2 * CV1 * C4 * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h9le8 (by positivity)) hY_pos.le
        have hp2 : (1 + grade (n + 3 * td.d) x) * (grade td.d v) ^ 2 ≤
            C4 ^ 2 * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y := by
          have hsq : (grade td.d v) ^ 2 ≤ C4 ^ 2 * ((nmTheta T j) ^ (14 * td.d))⁻¹ := by
            have h1 := pow_le_pow_left₀ (grade_nonneg td.d v) hv_d 2
            rw [mul_pow, inv_pow, ← pow_mul] at h1
            have h14 : 7 * td.d * 2 = 14 * td.d := by omega
            rwa [h14] at h1
          have hpow : (nmTheta T j) ^ (6 * td.d) * ((nmTheta T j) ^ (14 * td.d))⁻¹ =
              ((nmTheta T j) ^ (8 * td.d))⁻¹ := by
            have hsp : 14 * td.d = 6 * td.d + 8 * td.d := by omega
            rw [hsp, pow_add, mul_inv]; field_simp [hθj_pos.ne']
          calc (1 + grade (n + 3 * td.d) x) * (grade td.d v) ^ 2
              ≤ (M * (nmTheta T j) ^ (6 * td.d) * Y) *
                  (C4 ^ 2 * ((nmTheta T j) ^ (14 * td.d))⁻¹) :=
                mul_le_mul hx3_20 hsq (sq_nonneg _) (by positivity)
            _ = C4 ^ 2 * M * ((nmTheta T j) ^ (6 * td.d) *
                  ((nmTheta T j) ^ (14 * td.d))⁻¹) * Y := by ring
            _ = C4 ^ 2 * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y := by rw [hpow]
        calc grade (n + 2 * td.d) (P (x + v) - P x - dP x v)
            ≤ C2 * (2 * CV1 * C4 * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y +
                C4 ^ 2 * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y) :=
              hRe.trans (mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (by linarith))
          _ = C2 * (2 * CV1 * C4 + C4 ^ 2) * M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y := by ring
      have hres : C2 * (CB + C5 + 2 * CV1 * C4 + C4 ^ 2) ≤ (nmTheta T j) ^ (2 * td.d) :=
        hk₀_res.trans (pow_le_pow_left₀ hθ0_pos.le hθj_ge0 (2 * td.d))
      have hnext : ((nmTheta T (j + 1)) ^ (4 * td.d))⁻¹ = ((nmTheta T j) ^ (6 * td.d))⁻¹ := by
        have h4 : 4 * td.d = 2 * (2 * td.d) := by omega
        have h6 : 3 * (2 * td.d) = 6 * td.d := by omega
        rw [h4, nmTheta_succ_pow_two_mul (by linarith), h6]
      rw [hnext]
      have hpow6 : (nmTheta T j) ^ (2 * td.d) * ((nmTheta T j) ^ (8 * td.d))⁻¹ =
          ((nmTheta T j) ^ (6 * td.d))⁻¹ := by
        have hsp : 8 * td.d = 2 * td.d + 6 * td.d := by omega
        rw [hsp, pow_add, mul_inv]; field_simp [hθj_pos.ne']
      calc grade (n + 2 * td.d) (dP x (u - v) - (P (x + v) - P x - dP x v))
          ≤ grade (n + 2 * td.d) (dP x (u - v)) +
              grade (n + 2 * td.d) (P (x + v) - P x - dP x v) := grade_sub_le _ _ _
        _ ≤ C2 * (CB + C5 + 2 * CV1 * C4 + C4 ^ 2) *
              (M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y) := by linarith
        _ ≤ (nmTheta T j) ^ (2 * td.d) * (M * ((nmTheta T j) ^ (8 * td.d))⁻¹ * Y) :=
            mul_le_mul_of_nonneg_right hres (by positivity)
        _ = M * ((nmTheta T j) ^ (2 * td.d) * ((nmTheta T j) ^ (8 * td.d))⁻¹) * Y := by ring
        _ = M * ((nmTheta T j) ^ (6 * td.d))⁻¹ * Y := by rw [hpow6]
    exact ⟨he_succ, hx20_succ, hx2_succ⟩

/-! ### 3. Fréchet convergence, continuity, and directional differentiability -/

private lemma nmSeq_sub_le_sum {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (P : SigmaSpace B → SigmaSpace B)
    (V : SigmaSpace B → SigmaSpace B → SigmaSpace B) (T : ℝ) (y : SigmaSpace B)
    (n : ℕ) {p q : ℕ} (hpq : p ≤ q) :
    grade n (nmSeq P V T y q - nmSeq P V T y p) ≤
      ∑ j ∈ Finset.Ico p q,
        grade n (sigmaSmoothing B (nmTheta T j)
          (V (nmSeq P V T y j) (y - P (nmSeq P V T y j)))) := by
  induction q, hpq using Nat.le_induction with
  | base => simp
  | succ q hpq ih =>
    rw [Finset.sum_Ico_succ_top hpq]
    have hsplit : nmSeq P V T y (q + 1) - nmSeq P V T y p =
        (nmSeq P V T y q - nmSeq P V T y p) +
          sigmaSmoothing B (nmTheta T q) (V (nmSeq P V T y q) (y - P (nmSeq P V T y q))) := by
      rw [nmSeq_succ]; abel
    rw [hsplit]
    exact (grade_add_le n _ _).trans (add_le_add ih le_rfl)

private lemma cauchySeq_of_forall_grade_cauchy {B : Type u} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {f : ℕ → SigmaSpace B}
    (hf : ∀ (n : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, grade n (f q - f p) < ε) :
    CauchySeq f := by
  rw [cauchySeq_iff]
  intro s hs
  rw [uniformity_eq_comap_nhds_zero] at hs
  obtain ⟨W, hW, hWs⟩ := Filter.mem_comap.mp hs
  obtain ⟨n, ε, hε, hBall⟩ := exists_grade_ball_subset hW
  obtain ⟨N, hN⟩ := hf n ε hε
  refine ⟨N, fun p hp q hq ↦ hWs (hBall ?_)⟩
  exact hN p hp q hq

private lemma tendsto_sigmaSpace_of_forall_grade {B : Type u} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] {α : Type*} {l : Filter α}
    {f : α → SigmaSpace B} {a : SigmaSpace B}
    (hf : ∀ n : ℕ, Tendsto (fun t ↦ grade n (f t - a)) l (𝓝 0)) :
    Tendsto f l (𝓝 a) := by
  have _ : IsUniformAddGroup (SigmaSpace B) :=
    IsFrechetSpace.isUniformAddGroup ℝ (E := SigmaSpace B)
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  have hs0 : (fun z : SigmaSpace B ↦ z + a) ⁻¹' s ∈ 𝓝 (0 : SigmaSpace B) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨n, ε, hε, hBall⟩ := exists_grade_ball_subset hs0
  have hev := (hf n).eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
  filter_upwards [hev] with t ht
  have hlt : grade n (f t - a) < ε := by
    have h1 : |grade n (f t - a)| < ε := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    rwa [abs_of_nonneg (grade_nonneg n _)] at h1
  have hmem : f t - a + a ∈ s := hBall hlt
  simpa only [sub_add_cancel] using hmem

/-- **Local Nash–Moser Inversion on `SigmaSpace B`**: if `P : U ⊆ SigmaSpace B → SigmaSpace B`
is tame smooth near `0 ∈ U` with `P 0 = 0` and admits a tame smooth two-sided linearized inverse
`V` on `U ×ˢ Set.univ`, then there exist open neighborhoods `U₀ ⊆ U` of `0` and `W₀` of `0`
together with a tame map `Q : SigmaSpace B → SigmaSpace B` on `W₀` that is a two-sided local
inverse of `P` between `U₀` and `W₀` and has Michal–Bastiani directional derivative `V (Q y)` at
every `y ∈ W₀`. -/
theorem nashMoser_sigmaSpace_local_inverse
    {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {U : Set (SigmaSpace B)} (hU : IsOpen U) (h0U : (0 : SigmaSpace B) ∈ U)
    {P : SigmaSpace B → SigmaSpace B} (hP0 : P 0 = 0) (hP : IsTameSmoothOn P U)
    {dP : SigmaSpace B → SigmaSpace B →L[ℝ] SigmaSpace B}
    (hdP : ∀ x ∈ U, BastianiDiff.HasDirectionalDerivAt P (dP x) x)
    {V : SigmaSpace B → SigmaSpace B → SigmaSpace B}
    (hV_right : ∀ x ∈ U, ∀ h, dP x (V x h) = h)
    (hV_left : ∀ x ∈ U, ∀ v, V x (dP x v) = v)
    (hV_tame : IsTameSmoothOn (fun p : SigmaSpace B × SigmaSpace B ↦ V p.1 p.2) (U ×ˢ Set.univ)) :
    ∃ (U₀ W₀ : Set (SigmaSpace B)) (Q : SigmaSpace B → SigmaSpace B),
      IsOpen U₀ ∧ (0 : SigmaSpace B) ∈ U₀ ∧ U₀ ⊆ U ∧
      IsOpen W₀ ∧ (0 : SigmaSpace B) ∈ W₀ ∧
      IsTameMapOn Q W₀ ∧
      MapsTo P U₀ W₀ ∧ MapsTo Q W₀ U₀ ∧
      (∀ x ∈ U₀, Q (P x) = x) ∧ (∀ y ∈ W₀, P (Q y) = y) ∧
      (∀ y ∈ W₀, ∃ dQ : SigmaSpace B →L[ℝ] SigmaSpace B,
        (∀ h : SigmaSpace B, dQ h = V (Q y) h) ∧
        BastianiDiff.HasDirectionalDerivAt Q dQ y) := by
  have _ : IsUniformAddGroup (SigmaSpace B) :=
    IsFrechetSpace.isUniformAddGroup ℝ (E := SigmaSpace B)
  have _ := (withSeminorms_grade (E := SigmaSpace B)).continuousSMul
  obtain ⟨td⟩ := exists_sigmaTameBounds hU h0U hP hdP hV_right hV_left hV_tame
  have hd := td.hd_pos
  have hC0 : 1 ≤ td.C 0 := td.hC_one 0
  have hCd : 1 ≤ td.C td.d := td.hC_one td.d
  have hC2d : 1 ≤ td.C (2 * td.d) := td.hC_one (2 * td.d)
  -- Local injectivity radius δ₁
  let δ₁ : ℝ := min (td.δ / 2) (min 1 (1 / (36 * td.C td.d * td.C (2 * td.d))))
  have hδ₁_pos : 0 < δ₁ := by
    have := td.hδ_pos
    positivity
  have hδ₁_le_half : δ₁ ≤ td.δ / 2 := min_le_left _ _
  have hδ₁_le_one : δ₁ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_small : 18 * td.C td.d * td.C (2 * td.d) * δ₁ ≤ 1 / 2 := by
    have h1 : δ₁ ≤ 1 / (36 * td.C td.d * td.C (2 * td.d)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hden : 0 < 36 * td.C td.d * td.C (2 * td.d) := by positivity
    calc 18 * td.C td.d * td.C (2 * td.d) * δ₁
        ≤ 18 * td.C td.d * td.C (2 * td.d) * (1 / (36 * td.C td.d * td.C (2 * td.d))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by field_simp; ring
  -- Smoothing base T ≥ 4 dominating all Step A constants
  let C4 : ℝ := 3 * td.C 0
  let C5 : ℝ := td.C (27 * td.d) * (2 + td.C (28 * td.d))
  let T : ℝ := max 4 (max (12 * td.C 0 / δ₁ + 1)
    (max (1 + C5) (3 * td.C td.d * (C5 + C4 ^ 2))))
  have hT_ge4 : 4 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  have hT_sum : 6 * td.C 0 * (T ^ (5 * td.d))⁻¹ < δ₁ / 2 := by
    have hT_gt : 12 * td.C 0 / δ₁ < T := by
      have hle : 12 * td.C 0 / δ₁ + 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have hT_pow : T ≤ T ^ (5 * td.d) := le_self_pow₀ (by linarith) (by omega)
    have hpow_pos : 0 < T ^ (5 * td.d) := pow_pos hT_pos _
    rw [mul_inv_lt_iff₀ hpow_pos]
    have hmul : 12 * td.C 0 < T * δ₁ := (div_lt_iff₀ hδ₁_pos).mp hT_gt
    have hmul2 : T * δ₁ ≤ T ^ (5 * td.d) * δ₁ := mul_le_mul_of_nonneg_right hT_pow hδ₁_pos.le
    linarith
  have hT_growth : 1 + C5 ≤ T ^ td.d :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_self_pow₀ (by linarith) (by omega))
  have hT_resid : 3 * td.C td.d * (C5 + C4 ^ 2) ≤ T ^ td.d :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_self_pow₀ (by linarith) (by omega))
  -- Target neighborhood W₀
  let ε : ℝ := min 1 ((T ^ (8 * td.d))⁻¹)
  have hε_pos : 0 < ε := by positivity
  let W₀ : Set (SigmaSpace B) := { y : SigmaSpace B | grade (29 * td.d) y < ε }
  have hW₀_open : IsOpen W₀ := isOpen_lt (continuous_grade (29 * td.d)) continuous_const
  have h0W₀ : (0 : SigmaSpace B) ∈ W₀ := by simp [W₀, hε_pos]
  -- Step A and Step B bounds on W₀
  have hStepA := fun (y : SigmaSpace B) (hy : y ∈ W₀) (k : ℕ) ↦
    stepA_bounds hP0 hV_right td hδ₁_pos hδ₁_le_half hδ₁_le_one hT_ge4
      hT_sum hT_growth hT_resid (hy.le.trans (min_le_left _ _))
      (hy.le.trans (min_le_right _ _)) k
  have hStepA_aux := fun (y : SigmaSpace B) (hy : y ∈ W₀) (k : ℕ) ↦
    stepA_auxiliary_bounds td hδ₁_le_half hδ₁_le_one hT_ge4 hT_sum
      (hy.le.trans (min_le_left _ _)) k (hStepA y hy k).1 (hStepA y hy k).2.1 (hStepA y hy k).2.2
  have hStepB := stepB_tail_bounds hV_right td hT_ge4 W₀
    (fun y hy k ↦ (hStepA_aux y hy k).2.1) (fun y hy k ↦ (hStepA y hy k).1)
    (fun y hy k ↦ (hStepA_aux y hy k).2.2.1) (fun y hy k ↦ (hStepA_aux y hy k).2.2.2)
  -- Cauchy convergence and limit Q y for every y ∈ W₀
  have hCauchy : ∀ y ∈ W₀, CauchySeq (nmSeq P V T y) := by
    intro y hy
    refine cauchySeq_of_forall_grade_cauchy fun n η hη ↦ ?_
    obtain ⟨k₀, M, hM1, hB⟩ := hStepB n
    let Y : ℝ := 1 + grade (n + 20 * td.d) y
    have hY_pos : 0 < Y := by linarith [grade_nonneg (n + 20 * td.d) y]
    have hC1 : 1 ≤ td.C (n + td.d) := td.hC_one _
    let Bconst : ℝ := 4 * td.C (n + td.d) * M * Y
    obtain ⟨k₁, hk₁⟩ := exists_nmTheta_ge hT_ge4 (Bconst / η + 1)
    let N : ℕ := max k₀ k₁
    refine ⟨N, fun p hp q hq ↦ ?_⟩
    have hbound : ∀ {a b : ℕ}, N ≤ a → a ≤ b →
        grade n (nmSeq P V T y b - nmSeq P V T y a) < η := by
      intro a b ha hab
      have hle_sum : grade n (nmSeq P V T y b - nmSeq P V T y a) ≤
          ∑ j ∈ Finset.Ico a b,
            grade (n + 2 * td.d) (sigmaSmoothing B (nmTheta T j)
              (V (nmSeq P V T y j) (y - P (nmSeq P V T y j)))) := by
        refine (nmSeq_sub_le_sum P V T y n hab).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        exact grade_mono (Nat.le_add_right n (2 * td.d)) _
      have hterm : ∀ j ∈ Finset.Ico a b,
          grade (n + 2 * td.d) (sigmaSmoothing B (nmTheta T j)
            (V (nmSeq P V T y j) (y - P (nmSeq P V T y j)))) ≤
          (2 * td.C (n + td.d) * M * Y) * ((nmTheta T j) ^ (3 * td.d))⁻¹ := by
        intro j hj
        have hjk₀ : k₀ ≤ j := (le_max_left k₀ k₁).trans (ha.trans (Finset.mem_Ico.mp hj).1)
        have hv := (hB y hy j hjk₀).2.2
        linarith
      have hsum : ∑ j ∈ Finset.Ico a b, ((nmTheta T j) ^ (3 * td.d))⁻¹ ≤
          2 * ((nmTheta T a) ^ (3 * td.d))⁻¹ := nmTheta_inv_pow_sum_Ico_le hT_ge4 (by omega) a b
      have hθa_ge1 : 1 ≤ nmTheta T a := nmTheta_ge_one (by linarith) a
      have hθa_ge_k1 : nmTheta T k₁ ≤ nmTheta T a := by
        have hk1a : k₁ ≤ a := (le_max_right k₀ k₁).trans ha
        have h1 := nmTheta_add_ge_two_pow_mul hT_ge4 k₁ (a - k₁)
        rw [Nat.add_sub_cancel' hk1a] at h1
        have h2 : nmTheta T k₁ ≤ (2 : ℝ) ^ (a - k₁) * nmTheta T k₁ :=
          le_mul_of_one_le_left (nmTheta_pos hT_pos k₁).le (one_le_pow₀ (by norm_num))
        exact h2.trans h1
      have hθa_gt : Bconst / η < (nmTheta T a) ^ (3 * td.d) := by
        have h1 : Bconst / η < nmTheta T a := by linarith
        exact h1.trans_le (le_self_pow₀ hθa_ge1 (by omega))
      have hdiv_lt : Bconst * ((nmTheta T a) ^ (3 * td.d))⁻¹ < η := by
        rw [mul_inv_lt_iff₀ (pow_pos (by linarith : 0 < nmTheta T a) _)]
        have := (div_lt_iff₀ hη).mp hθa_gt
        linarith
      calc grade n (nmSeq P V T y b - nmSeq P V T y a)
          ≤ ∑ j ∈ Finset.Ico a b,
              (2 * td.C (n + td.d) * M * Y) * ((nmTheta T j) ^ (3 * td.d))⁻¹ :=
            hle_sum.trans (Finset.sum_le_sum hterm)
        _ = (2 * td.C (n + td.d) * M * Y) *
              ∑ j ∈ Finset.Ico a b, ((nmTheta T j) ^ (3 * td.d))⁻¹ := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * td.C (n + td.d) * M * Y) * (2 * ((nmTheta T a) ^ (3 * td.d))⁻¹) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = Bconst * ((nmTheta T a) ^ (3 * td.d))⁻¹ := by dsimp only [Bconst]; ring
        _ < η := hdiv_lt
    rcases le_total p q with hpq | hqp
    · exact hbound hp hpq
    · have hneg : nmSeq P V T y q - nmSeq P V T y p = -(nmSeq P V T y p - nmSeq P V T y q) := by
        abel
      rw [hneg, grade_neg]
      exact hbound hq hqp
  have hLim_ex : ∀ y ∈ W₀, ∃ x : SigmaSpace B, Tendsto (nmSeq P V T y) atTop (𝓝 x) :=
    fun y hy ↦ cauchySeq_tendsto_of_complete (hCauchy y hy)
  classical
  let Q : SigmaSpace B → SigmaSpace B := fun y ↦
    if hy : y ∈ W₀ then Classical.choose (hLim_ex y hy) else 0
  have hQ_tendsto : ∀ y ∈ W₀, Tendsto (nmSeq P V T y) atTop (𝓝 (Q y)) := fun y hy ↦ by
    simp only [Q, hy, ↓reduceDIte]
    exact Classical.choose_spec (hLim_ex y hy)
  -- Q y lies in the injectivity ball { x | grade (3 * td.d) x < δ₁ } ⊆ U
  have hQ_ball3 : ∀ y ∈ W₀, grade (3 * td.d) (Q y) ≤ δ₁ / 2 := fun y hy ↦
    le_of_tendsto ((continuous_grade (3 * td.d)).continuousAt.tendsto.comp (hQ_tendsto y hy))
      (Eventually.of_forall fun k ↦ (hStepA_aux y hy k).1.le)
  have hQ_ball3_lt : ∀ y ∈ W₀, grade (3 * td.d) (Q y) < δ₁ := fun y hy ↦
    (hQ_ball3 y hy).trans_lt (half_lt_self hδ₁_pos)
  have hQ_balld : ∀ y ∈ W₀, grade td.d (Q y) < td.δ := fun y hy ↦
    (grade_mono (by omega : td.d ≤ 3 * td.d) (Q y)).trans_lt
      ((hQ_ball3_lt y hy).trans_le (by linarith [td.hδ_pos]))
  have hQ_memU : ∀ y ∈ W₀, Q y ∈ U := fun y hy ↦ td.hball_sub (Q y) (hQ_balld y hy)
  -- Right inverse: P (Q y) = y on W₀
  have hPQ : ∀ y ∈ W₀, P (Q y) = y := by
    intro y hy
    have hP_cont : ContinuousAt P (Q y) :=
      (isTameMapOn_iff.mp (isTameSmoothNatOn_zero.mp (isTameSmoothOn_iff.mp hP 0))).1.continuousAt
        (hU.mem_nhds (hQ_memU y hy))
    have hres_lim : Tendsto (fun k ↦ grade td.d (y - P (nmSeq P V T y k))) atTop
        (𝓝 (grade td.d (y - P (Q y)))) := by
      have hsub : Tendsto (fun k ↦ y - P (nmSeq P V T y k)) atTop (𝓝 (y - P (Q y))) :=
        tendsto_const_nhds.sub (hP_cont.tendsto.comp (hQ_tendsto y hy))
      exact (continuous_grade td.d).continuousAt.tendsto.comp hsub
    have hres_zero : grade td.d (y - P (Q y)) ≤ 0 := by
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      rw [zero_add]
      obtain ⟨k₁, hk₁⟩ := exists_nmTheta_ge hT_ge4 (η⁻¹ + 1)
      refine le_of_tendsto hres_lim (eventually_atTop.mpr ⟨k₁, fun k hk ↦ ?_⟩)
      have hθk_ge1 : 1 ≤ nmTheta T k := nmTheta_ge_one (by linarith) k
      have hθk_ge_k1 : nmTheta T k₁ ≤ nmTheta T k := by
        have h1 := nmTheta_add_ge_two_pow_mul hT_ge4 k₁ (k - k₁)
        rw [Nat.add_sub_cancel' hk] at h1
        have h2 : nmTheta T k₁ ≤ (2 : ℝ) ^ (k - k₁) * nmTheta T k₁ :=
          le_mul_of_one_le_left (nmTheta_pos hT_pos k₁).le (one_le_pow₀ (by norm_num))
        exact h2.trans h1
      have hθk_pow : η⁻¹ ≤ (nmTheta T k) ^ (8 * td.d) :=
        (by linarith : η⁻¹ ≤ nmTheta T k).trans (le_self_pow₀ hθk_ge1 (by omega))
      have hinv : ((nmTheta T k) ^ (8 * td.d))⁻¹ ≤ η := by
        have := inv_anti₀ (inv_pos.mpr hη) hθk_pow
        rwa [inv_inv] at this
      exact (hStepA y hy k).1.trans hinv
    have hzero : grade td.d (y - P (Q y)) = 0 := le_antisymm hres_zero (grade_nonneg _ _)
    exact (sub_eq_zero.mp (sigmaSpace_eq_zero_of_grade_eq_zero hzero)).symm
  -- Global tame estimate for Q on W₀ (degree 20 * td.d, base 0)
  have hQ_est : IsTameEstimateOn (20 * td.d) 0 Q W₀ := by
    refine isTameEstimateOn_iff.mpr fun n _ ↦ ?_
    obtain ⟨k₀, M, hM1, hB⟩ := hStepB n
    refine ⟨M, by linarith, fun y hy ↦ ?_⟩
    have hlim : Tendsto (fun k ↦ grade n (nmSeq P V T y k)) atTop (𝓝 (grade n (Q y))) :=
      (continuous_grade n).continuousAt.tendsto.comp (hQ_tendsto y hy)
    refine le_of_tendsto hlim (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
    have h1 := (hB y hy k hk).2.1
    have h2 : grade n (nmSeq P V T y k) ≤ grade (n + 2 * td.d) (nmSeq P V T y k) :=
      grade_mono (Nat.le_add_right n (2 * td.d)) _
    linarith
  -- Continuity of Q on W₀ via smoothing interpolation
  have hQ_cont : ContinuousOn Q W₀ := by
    intro y₀ hy₀
    refine ContinuousAt.continuousWithinAt ?_
    refine tendsto_sigmaSpace_of_forall_grade fun n ↦ ?_
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨C_n1, hC_n1, hEst_n1⟩ := isTameEstimateOn_iff.mp hQ_est (n + 1) (Nat.zero_le _)
    let Bnd : ℝ := max 1 (C_n1 * (2 + grade (n + 1 + 20 * td.d) y₀) + grade (n + 1) (Q y₀))
    have hBnd_pos : 0 < Bnd := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let θ : ℝ := max 1 (2 * Bnd / η + 1)
    have hθ_ge1 : 1 ≤ θ := le_max_left _ _
    have hθ_pos : 0 < θ := by linarith
    have hrem_lt : θ⁻¹ * Bnd < η / 2 := by
      have hgt : 2 * Bnd / η < θ := by linarith [le_max_right (1 : ℝ) (2 * Bnd / η + 1)]
      rw [inv_mul_lt_iff₀ hθ_pos]
      have := (div_lt_iff₀ hη).mp hgt
      linarith
    let δ_y : ℝ := η / (2 * θ ^ n * (6 * td.C td.d))
    have hδy_pos : 0 < δ_y := by positivity
    let K : ℕ := max (n + 1 + 20 * td.d) (2 * td.d)
    have hnhds1 : { y : SigmaSpace B | grade K (y - y₀) < min 1 δ_y } ∈ 𝓝 y₀ := by
      have hopen : IsOpen { y : SigmaSpace B | grade K (y - y₀) < min 1 δ_y } :=
        isOpen_lt ((continuous_grade K).comp (continuous_id.sub continuous_const)) continuous_const
      refine hopen.mem_nhds ?_
      simp [hδy_pos]
    filter_upwards [hW₀_open.mem_nhds hy₀, hnhds1] with y hyW hyB
    have hy1 : grade (n + 1 + 20 * td.d) (y - y₀) < 1 :=
      (grade_mono (le_max_left _ _) (y - y₀)).trans_lt (hyB.trans_le (min_le_left _ _))
    have hy2 : grade (2 * td.d) (y - y₀) < δ_y :=
      (grade_mono (le_max_right _ _) (y - y₀)).trans_lt (hyB.trans_le (min_le_right _ _))
    have hBnd_z : grade (n + 1) (Q y - Q y₀) ≤ Bnd := by
      have hQy : grade (n + 1) (Q y) ≤ C_n1 * (1 + grade (n + 1 + 20 * td.d) y) := hEst_n1 y hyW
      have hy_tri : grade (n + 1 + 20 * td.d) y ≤ grade (n + 1 + 20 * td.d) y₀ + 1 := by
        have h := grade_add_le (n + 1 + 20 * td.d) (y - y₀) y₀
        rw [sub_add_cancel] at h
        linarith
      have hle : C_n1 * (1 + grade (n + 1 + 20 * td.d) y) ≤
          C_n1 * (2 + grade (n + 1 + 20 * td.d) y₀) :=
        mul_le_mul_of_nonneg_left (by linarith) hC_n1
      have htri := grade_sub_le (n + 1) (Q y) (Q y₀)
      have hmax : C_n1 * (2 + grade (n + 1 + 20 * td.d) y₀) + grade (n + 1) (Q y₀) ≤ Bnd :=
        le_max_right _ _
      linarith
    have hlip : grade td.d (Q y - Q y₀) ≤ 6 * td.C td.d * grade (2 * td.d) (y - y₀) := by
      have h := sigmaSpace_local_lipschitz_estimate hV_right hV_left td hδ₁_le_half hδ₁_le_one
        hδ₁_small (hQ_ball3_lt y₀ hy₀) (hQ_ball3_lt y hyW)
      rwa [hPQ y hyW, hPQ y₀ hy₀] at h
    let z := Q y - Q y₀
    have hsplit : z = sigmaSmoothing B θ z + (z - sigmaSmoothing B θ z) := by abel
    have hgain : grade n (sigmaSmoothing B θ z) < η / 2 := by
      have hg := sigmaSmoothing_grade_gain (Nat.zero_le n) hθ_ge1 z
      rw [Nat.sub_zero] at hg
      have h0d : grade 0 z ≤ grade td.d z := grade_mono (Nat.zero_le td.d) z
      have hprod_lt : θ ^ n * (6 * td.C td.d * grade (2 * td.d) (y - y₀)) < η / 2 := by
        have hpos_c : 0 < θ ^ n * (6 * td.C td.d) := by positivity
        have h1 := mul_lt_mul_of_pos_left hy2 hpos_c
        have heq : θ ^ n * (6 * td.C td.d) * δ_y = η / 2 := by
          dsimp only [δ_y]; field_simp
        linarith
      calc grade n (sigmaSmoothing B θ z)
          ≤ θ ^ n * grade 0 z := hg
        _ ≤ θ ^ n * grade td.d z := mul_le_mul_of_nonneg_left h0d (pow_nonneg hθ_pos.le _)
        _ ≤ θ ^ n * (6 * td.C td.d * grade (2 * td.d) (y - y₀)) :=
            mul_le_mul_of_nonneg_left hlip (pow_nonneg hθ_pos.le _)
        _ < η / 2 := hprod_lt
    have hrem : grade n (z - sigmaSmoothing B θ z) < η / 2 := by
      have hr := sigmaSmoothing_grade_rem (by omega : n ≤ n + 1) hθ_ge1 z
      have h1 : n + 1 - n = 1 := by omega
      rw [h1, pow_one] at hr
      calc grade n (z - sigmaSmoothing B θ z)
          ≤ θ⁻¹ * grade (n + 1) z := hr
        _ ≤ θ⁻¹ * Bnd := mul_le_mul_of_nonneg_left hBnd_z (inv_nonneg.mpr hθ_pos.le)
        _ < η / 2 := hrem_lt
    have hgn_lt : grade n z < η := by
      have htri : grade n z ≤ grade n (sigmaSmoothing B θ z) + grade n (z - sigmaSmoothing B θ z) :=
        calc grade n z = grade n (sigmaSmoothing B θ z + (z - sigmaSmoothing B θ z)) := by
              rw [← hsplit]
          _ ≤ grade n (sigmaSmoothing B θ z) + grade n (z - sigmaSmoothing B θ z) :=
              grade_add_le n _ _
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (grade_nonneg n z)]
    exact hgn_lt
  have hQ_tameMap : IsTameMapOn Q W₀ :=
    isTameMapOn_iff.mpr
      ⟨hQ_cont, fun y₀ hy₀ ↦ ⟨W₀, Subset.rfl, hW₀_open, hy₀, 20 * td.d, 0, hQ_est⟩⟩
  -- Directional differentiability of Q at every y₀ ∈ W₀ with derivative V (Q y₀)
  have hQ_deriv : ∀ y₀ ∈ W₀, ∃ dQ : SigmaSpace B →L[ℝ] SigmaSpace B,
      (∀ h : SigmaSpace B, dQ h = V (Q y₀) h) ∧
      BastianiDiff.HasDirectionalDerivAt Q dQ y₀ := by
    intro y₀ hy₀
    let x₀ := Q y₀
    have hx₀U : x₀ ∈ U := hQ_memU y₀ hy₀
    have hx₀_d : grade td.d x₀ < td.δ := hQ_balld y₀ hy₀
    have hV_add : ∀ h₁ h₂ : SigmaSpace B, V x₀ (h₁ + h₂) = V x₀ h₁ + V x₀ h₂ := fun h₁ h₂ ↦ by
      calc V x₀ (h₁ + h₂) = V x₀ (dP x₀ (V x₀ h₁) + dP x₀ (V x₀ h₂)) := by
            rw [hV_right x₀ hx₀U h₁, hV_right x₀ hx₀U h₂]
        _ = V x₀ (dP x₀ (V x₀ h₁ + V x₀ h₂)) := by rw [map_add]
        _ = V x₀ h₁ + V x₀ h₂ := hV_left x₀ hx₀U _
    have hV_smul : ∀ (c : ℝ) (h : SigmaSpace B), V x₀ (c • h) = c • V x₀ h := fun c h ↦ by
      calc V x₀ (c • h) = V x₀ (c • dP x₀ (V x₀ h)) := by rw [hV_right x₀ hx₀U h]
        _ = V x₀ (dP x₀ (c • V x₀ h)) := by rw [map_smul]
        _ = c • V x₀ h := hV_left x₀ hx₀U _
    have hV_sub : ∀ h₁ h₂ : SigmaSpace B, V x₀ (h₁ - h₂) = V x₀ h₁ - V x₀ h₂ := fun h₁ h₂ ↦ by
      rw [sub_eq_add_neg, hV_add, ← neg_one_smul ℝ h₂, hV_smul, neg_one_smul, ← sub_eq_add_neg]
    have hV_cont : Continuous (fun h : SigmaSpace B ↦ V x₀ h) := by
      have hVc : ContinuousOn (fun p : SigmaSpace B × SigmaSpace B ↦ V p.1 p.2) (U ×ˢ Set.univ) :=
        (isTameMapOn_iff.mp (isTameSmoothNatOn_zero.mp (isTameSmoothOn_iff.mp hV_tame 0))).1
      exact hVc.comp_continuous (continuous_const.prodMk continuous_id) fun h ↦ ⟨hx₀U, trivial⟩
    let dQ : SigmaSpace B →L[ℝ] SigmaSpace B :=
      ⟨⟨⟨fun h ↦ V x₀ h, hV_add⟩, hV_smul⟩, hV_cont⟩
    refine ⟨dQ, fun _ ↦ rfl, BastianiDiff.hasDirectionalDerivAt_iff_tendsto.mpr fun h ↦ ?_⟩
    refine tendsto_sigmaSpace_of_forall_grade fun n ↦ ?_
    have hline : Continuous (fun t : ℝ ↦ y₀ + t • h) := by fun_prop
    have hW_ev : ∀ᶠ t : ℝ in 𝓝[≠] 0, y₀ + t • h ∈ W₀ :=
      ((hline.tendsto' 0 y₀ (by simp)).eventually (hW₀_open.mem_nhds hy₀)).filter_mono
        nhdsWithin_le_nhds
    let K : ℝ := 6 * td.C td.d * grade (2 * td.d) h
    have hK_nn : 0 ≤ K := by positivity [grade_nonneg (2 * td.d) h]
    let A : ℝ := td.C n * (2 + grade (n + td.d) x₀) * td.C (n + td.d) * K
    have hA_nn : 0 ≤ A := by
      have hCn := td.hC_one n
      have hCnd := td.hC_one (n + td.d)
      positivity [grade_nonneg (n + td.d) x₀]
    have hQ_at : Tendsto (fun t : ℝ ↦ Q (y₀ + t • h) - x₀) (𝓝[≠] 0) (𝓝 0) := by
      have hQt : Tendsto (fun t : ℝ ↦ Q (y₀ + t • h)) (𝓝[≠] 0) (𝓝 x₀) :=
        ((hQ_cont.continuousAt (hW₀_open.mem_nhds hy₀)).tendsto.comp
          (hline.tendsto' 0 y₀ (by simp))).mono_left nhdsWithin_le_nhds
      simpa only [sub_self] using hQt.sub (tendsto_const_nhds (x := x₀))
    have hup_zero : Tendsto (fun t : ℝ ↦
        A * (grade (n + 2 * td.d) (Q (y₀ + t • h) - x₀) +
          (1 + grade (n + 2 * td.d) x₀) * grade td.d (Q (y₀ + t • h) - x₀)))
        (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ grade (n + 2 * td.d) (Q (y₀ + t • h) - x₀))
          (𝓝[≠] 0) (𝓝 0) := by
        simpa only [Function.comp_def, grade_zero] using
          (continuous_grade (n + 2 * td.d)).continuousAt.tendsto.comp hQ_at
      have h2 : Tendsto (fun t : ℝ ↦ grade td.d (Q (y₀ + t • h) - x₀)) (𝓝[≠] 0) (𝓝 0) := by
        simpa only [Function.comp_def, grade_zero] using
          (continuous_grade td.d).continuousAt.tendsto.comp hQ_at
      simpa only [mul_zero, add_zero] using (h1.add (tendsto_const_nhds.mul h2)).const_mul A
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ grade_nonneg n _) ?_ hup_zero
    filter_upwards [self_mem_nhdsWithin, hW_ev] with t (ht0 : t ≠ 0) hytW
    let w : SigmaSpace B := Q (y₀ + t • h) - x₀
    have hx₀w : x₀ + w = Q (y₀ + t • h) := add_sub_cancel x₀ _
    have hx₀w_d : grade td.d (x₀ + w) < td.δ := hx₀w ▸ hQ_balld _ hytW
    let R : SigmaSpace B := P (x₀ + w) - P x₀ - dP x₀ w
    have hPdiff : P (x₀ + w) - P x₀ = t • h := by
      rw [hx₀w, hPQ _ hytW, hPQ y₀ hy₀]; abel
    have hw_eq : w = t • V x₀ h - V x₀ R := by
      have hdiff : dP x₀ w = t • h - R := by dsimp only [R]; rw [hPdiff]; abel
      calc w = V x₀ (dP x₀ w) := (hV_left x₀ hx₀U w).symm
        _ = V x₀ (t • h - R) := by rw [hdiff]
        _ = t • V x₀ h - V x₀ R := by rw [hV_sub, hV_smul]
    have hquot : t⁻¹ • w - dQ h = -(t⁻¹ • V x₀ R) := by
      change t⁻¹ • w - V x₀ h = -(t⁻¹ • V x₀ R)
      rw [hw_eq, smul_sub, inv_smul_smul₀ ht0]; abel
    have hgrade_eq : grade n (t⁻¹ • w - dQ h) = |t|⁻¹ * grade n (V x₀ R) := by
      rw [hquot, grade_neg, grade_smul, abs_inv]
    rw [show Q (y₀ + t • h) - Q y₀ = w from rfl, hgrade_eq]
    have hVR : grade n (V x₀ R) ≤
        td.C n * (2 + grade (n + td.d) x₀) * grade (n + td.d) R := by
      have hVe := td.hV_est n x₀ R hx₀_d
      have hRd : grade td.d R ≤ grade (n + td.d) R := grade_mono (Nat.le_add_left td.d n) R
      have hnn : 0 ≤ 1 + grade (n + td.d) x₀ := by linarith [grade_nonneg (n + td.d) x₀]
      have h1 := mul_le_mul_of_nonneg_left hRd hnn
      have hsum : grade (n + td.d) R + (1 + grade (n + td.d) x₀) * grade td.d R ≤
          (2 + grade (n + td.d) x₀) * grade (n + td.d) R := by linarith
      calc grade n (V x₀ R)
          ≤ td.C n * ((2 + grade (n + td.d) x₀) * grade (n + td.d) R) :=
            hVe.trans (mul_le_mul_of_nonneg_left hsum (by linarith [td.hC_one n]))
        _ = td.C n * (2 + grade (n + td.d) x₀) * grade (n + td.d) R := by ring
    have hRest : grade (n + td.d) R ≤
        td.C (n + td.d) * (grade (n + 2 * td.d) w * grade td.d w +
          (1 + grade (n + 2 * td.d) x₀) * (grade td.d w) ^ 2) := by
      have h := td.hR_est (n + td.d) x₀ w hx₀_d hx₀w_d
      have hidx : n + td.d + td.d = n + 2 * td.d := by omega
      rwa [hidx] at h
    have hwd : grade td.d w ≤ |t| * K := by
      have hlip := sigmaSpace_local_lipschitz_estimate hV_right hV_left td hδ₁_le_half hδ₁_le_one
        hδ₁_small (hQ_ball3_lt y₀ hy₀) (hQ_ball3_lt _ hytW)
      rw [hPQ _ hytW, hPQ y₀ hy₀, add_sub_cancel_left, grade_smul] at hlip
      dsimp only [K]; linarith
    have hwd_div : |t|⁻¹ * grade td.d w ≤ K := by
      have ht_pos : 0 < |t| := abs_pos.mpr ht0
      rw [inv_mul_le_iff₀ ht_pos]; linarith
    have hprod_bound : |t|⁻¹ * (grade (n + 2 * td.d) w * grade td.d w +
        (1 + grade (n + 2 * td.d) x₀) * (grade td.d w) ^ 2) ≤
        K * (grade (n + 2 * td.d) w + (1 + grade (n + 2 * td.d) x₀) * grade td.d w) := by
      have hfac : |t|⁻¹ * (grade (n + 2 * td.d) w * grade td.d w +
          (1 + grade (n + 2 * td.d) x₀) * (grade td.d w) ^ 2) =
          (|t|⁻¹ * grade td.d w) *
            (grade (n + 2 * td.d) w + (1 + grade (n + 2 * td.d) x₀) * grade td.d w) := by
        rw [sq]; ring
      rw [hfac]
      exact mul_le_mul_of_nonneg_right hwd_div
        (by positivity [grade_nonneg (n + 2 * td.d) w, grade_nonneg (n + 2 * td.d) x₀,
          grade_nonneg td.d w])
    have hC_nn : 0 ≤ td.C n * (2 + grade (n + td.d) x₀) * td.C (n + td.d) := by
      have := td.hC_one n; have := td.hC_one (n + td.d); positivity [grade_nonneg (n + td.d) x₀]
    calc |t|⁻¹ * grade n (V x₀ R)
        ≤ |t|⁻¹ * (td.C n * (2 + grade (n + td.d) x₀) * grade (n + td.d) R) :=
          mul_le_mul_of_nonneg_left hVR (inv_nonneg.mpr (abs_nonneg t))
      _ ≤ |t|⁻¹ * (td.C n * (2 + grade (n + td.d) x₀) *
            (td.C (n + td.d) * (grade (n + 2 * td.d) w * grade td.d w +
              (1 + grade (n + 2 * td.d) x₀) * (grade td.d w) ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hRest (by
              have := td.hC_one n; positivity [grade_nonneg (n + td.d) x₀]))
            (inv_nonneg.mpr (abs_nonneg t))
      _ = (td.C n * (2 + grade (n + td.d) x₀) * td.C (n + td.d)) *
            (|t|⁻¹ * (grade (n + 2 * td.d) w * grade td.d w +
              (1 + grade (n + 2 * td.d) x₀) * (grade td.d w) ^ 2)) := by ring
      _ ≤ (td.C n * (2 + grade (n + td.d) x₀) * td.C (n + td.d)) *
            (K * (grade (n + 2 * td.d) w + (1 + grade (n + 2 * td.d) x₀) * grade td.d w)) :=
          mul_le_mul_of_nonneg_left hprod_bound hC_nn
      _ = A * (grade (n + 2 * td.d) w + (1 + grade (n + 2 * td.d) x₀) * grade td.d w) := by
          dsimp only [A]; ring
  -- Domain neighborhood U₀ = { x | grade (3 * td.d) x < δ₁ } ∩ P ⁻¹' W₀
  let U_inj : Set (SigmaSpace B) := { x : SigmaSpace B | grade (3 * td.d) x < δ₁ }
  have hU_inj_open : IsOpen U_inj := isOpen_lt (continuous_grade (3 * td.d)) continuous_const
  have hU_inj_sub : U_inj ⊆ U := fun x hx ↦
    td.hball_sub x ((grade_mono (by omega : td.d ≤ 3 * td.d) x).trans_lt
      (hx.trans_le (by linarith [td.hδ_pos])))
  let U₀ : Set (SigmaSpace B) := U_inj ∩ P ⁻¹' W₀
  have hP_cont : ContinuousOn P U :=
    (isTameMapOn_iff.mp (isTameSmoothNatOn_zero.mp (isTameSmoothOn_iff.mp hP 0))).1
  have hU₀_open : IsOpen U₀ := (hP_cont.mono hU_inj_sub).isOpen_inter_preimage hU_inj_open hW₀_open
  have h0U₀ : (0 : SigmaSpace B) ∈ U₀ := ⟨by simp [U_inj, hδ₁_pos], by simp [hP0, h0W₀]⟩
  have hU₀_sub : U₀ ⊆ U := inter_subset_left.trans hU_inj_sub
  have hMapsP : MapsTo P U₀ W₀ := fun _ hx ↦ hx.2
  have hMapsQ : MapsTo Q W₀ U₀ := fun y hy ↦
    ⟨hQ_ball3_lt y hy, by rw [Set.mem_preimage, hPQ y hy]; exact hy⟩
  have hQP : ∀ x ∈ U₀, Q (P x) = x := by
    intro x hx
    have hlip := sigmaSpace_local_lipschitz_estimate hV_right hV_left td hδ₁_le_half hδ₁_le_one
      hδ₁_small hx.1 (hQ_ball3_lt (P x) hx.2)
    rw [hPQ (P x) hx.2, sub_self, grade_zero, mul_zero] at hlip
    exact sub_eq_zero.mp (sigmaSpace_eq_zero_of_grade_eq_zero
      (le_antisymm hlip (grade_nonneg td.d _)))
  exact ⟨U₀, W₀, Q, hU₀_open, h0U₀, hU₀_sub, hW₀_open, h0W₀, hQ_tameMap,
    hMapsP, hMapsQ, hQP, hPQ, hQ_deriv⟩

end NashMoserIterationCore

end PaperLib.TameFrechet
