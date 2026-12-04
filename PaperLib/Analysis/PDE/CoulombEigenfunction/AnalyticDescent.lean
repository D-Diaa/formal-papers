/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.KustaanheimoStiefel
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Analytic.InfiniteSum
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# $S^1$-Invariant Real-Analytic Descent for the Kustaanheimo–Stiefel Map

This module proves $S^1$-invariant real-analytic descent through the 4D Kustaanheimo–Stiefel map
`ksMap`: any jointly real-analytic function $g(z, y)$ near $(0, y_0) \in \mathbb{R}^4 \times Y$ that
is invariant under the $S^1$ fiber rotation `ksRot` descends to real-analytic functions
$\xi, \eta$ near $(0, y_0) \in \mathbb{R}^3 \times Y$ satisfying
$g(z, y) = \xi(\mathrm{KS}(z), y) + \|z\|^2 \eta(\mathrm{KS}(z), y)$.

## Main declarations

* `exists_analyticAt_ksMap_descent`: $S^1$-invariant real-analytic descent
  $g(z, y) = \xi(\mathrm{KS}(z), y) + \|z\|^2 \eta(\mathrm{KS}(z), y)$ near $(0, y_0)$.
-/

public section
noncomputable section
namespace CoulombEigenfunction

open Filter InnerProductSpace MeasureTheory Metric Topology
open scoped ENNReal NNReal RealInnerProductSpace

section S1Descent

private lemma norm_sq_euc4 (z : EuclideanSpace ℝ (Fin 4)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp only [Real.norm_eq_abs, sq_abs]

private lemma fin_castAdd_ne_natAdd {k l : ℕ} (a : Fin k) (b : Fin l) :
    Fin.castAdd l a ≠ Fin.natAdd k b := Fin.ne_of_val_ne (by simp; omega)

private def cmmMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℂ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin (k + l) ↦ E) ℂ :=
  have hL1 : ∀ [DecidableEq (Fin (k + l))] (v : Fin (k + l) → E) (a : Fin k) (z : E),
      (fun j : Fin k ↦ Function.update v (Fin.castAdd l a) z (Fin.castAdd l j)) =
        Function.update (fun j ↦ v (Fin.castAdd l j)) a z := by
    intro _ v a z; funext j; simp [Function.update_apply]
  have hL2 : ∀ [DecidableEq (Fin (k + l))] (v : Fin (k + l) → E) (a : Fin k) (z : E),
      (fun j : Fin l ↦ Function.update v (Fin.castAdd l a) z (Fin.natAdd k j)) =
        fun j ↦ v (Fin.natAdd k j) := by
    intro _ v a z; funext j; simp [(fin_castAdd_ne_natAdd a j).symm]
  have hR1 : ∀ [DecidableEq (Fin (k + l))] (v : Fin (k + l) → E) (b : Fin l) (z : E),
      (fun j : Fin k ↦ Function.update v (Fin.natAdd k b) z (Fin.castAdd l j)) =
        (fun j ↦ v (Fin.castAdd l j)) := by
    intro _ v b z; funext j; simp [fin_castAdd_ne_natAdd j b]
  have hR2 : ∀ [DecidableEq (Fin (k + l))] (v : Fin (k + l) → E) (b : Fin l) (z : E),
      (fun j : Fin l ↦ Function.update v (Fin.natAdd k b) z (Fin.natAdd k j)) =
        Function.update (fun j ↦ v (Fin.natAdd k j)) b z := by
    intro _ v b z; funext j; simp [Function.update_apply]
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ A (fun i ↦ v (Fin.castAdd l i)) * B (fun j ↦ v (Fin.natAdd k j))
      map_update_add' := fun v i x y ↦ by
        induction i using Fin.addCases with
        | left a => simp only [hL1, hL2, ContinuousMultilinearMap.map_update_add, add_mul]
        | right b => simp only [hR1, hR2, ContinuousMultilinearMap.map_update_add, mul_add]
      map_update_smul' := fun v i c x ↦ by
        induction i using Fin.addCases with
        | left a =>
          simp only [hL1, hL2, ContinuousMultilinearMap.map_update_smul, RingHom.id_apply,
            smul_mul_assoc]
        | right b =>
          simp only [hR1, hR2, ContinuousMultilinearMap.map_update_smul, RingHom.id_apply,
            mul_smul_comm] }
    (‖A‖ * ‖B‖) fun v ↦ by
      calc ‖A (fun i ↦ v (Fin.castAdd l i)) * B (fun j ↦ v (Fin.natAdd k j))‖
          = ‖A (fun i ↦ v (Fin.castAdd l i))‖ * ‖B (fun j ↦ v (Fin.natAdd k j))‖ := norm_mul _ _
        _ ≤ (‖A‖ * ∏ i : Fin k, ‖v (Fin.castAdd l i)‖) *
              (‖B‖ * ∏ j : Fin l, ‖v (Fin.natAdd k j)‖) :=
            mul_le_mul (A.le_opNorm _) (B.le_opNorm _) (norm_nonneg _) (by positivity)
        _ = ‖A‖ * ‖B‖ * ∏ i : Fin (k + l), ‖v i‖ := by rw [Fin.prod_univ_add]; ring

private lemma norm_cmmMul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k l : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) ℂ)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) ℂ) :
    ‖cmmMul A B‖ ≤ ‖A‖ * ‖B‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (norm_nonneg A) (norm_nonneg B)) fun v ↦
    calc ‖cmmMul A B v‖
        = ‖A (fun i ↦ v (Fin.castAdd l i))‖ * ‖B (fun j ↦ v (Fin.natAdd k j))‖ := norm_mul _ _
      _ ≤ (‖A‖ * ∏ i : Fin k, ‖v (Fin.castAdd l i)‖) *
            (‖B‖ * ∏ j : Fin l, ‖v (Fin.natAdd k j)‖) :=
          mul_le_mul (A.le_opNorm _) (B.le_opNorm _) (norm_nonneg _) (by positivity)
      _ = ‖A‖ * ‖B‖ * ∏ i : Fin (k + l), ‖v i‖ := by rw [Fin.prod_univ_add]; ring

private def cmmConst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ E) ℂ :=
  ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 ↦ E) c

private def cmmPow1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) : (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ E) ℂ
  | 0 => cmmConst 1
  | n + 1 => cmmMul (cmmPow1 L n) (ContinuousMultilinearMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) L)

private lemma cmmPow1_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (n : ℕ) (x : E) : cmmPow1 L n (fun _ ↦ x) = (L x) ^ n := by
  induction n with
  | zero => simp [cmmPow1, cmmConst]
  | succ n ih => change cmmPow1 L n (fun _ ↦ x) * L x = _; rw [ih, pow_succ]

private lemma norm_cmmPow1_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℂ) (n : ℕ) : ‖cmmPow1 L n‖ ≤ ‖L‖ ^ n := by
  induction n with
  | zero => simp [cmmPow1, cmmConst]
  | succ n ih =>
    refine (norm_cmmMul_le _ _).trans ?_
    have h1 : ‖ContinuousMultilinearMap.ofSubsingleton ℝ E ℂ (0 : Fin 1) L‖ ≤ ‖L‖ := by simp
    calc _ ≤ ‖L‖ ^ n * ‖L‖ := mul_le_mul ih h1 (norm_nonneg _) (by positivity)
      _ = ‖L‖ ^ (n + 1) := (pow_succ _ _).symm

private def rSqCMM : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 3)) ℂ :=
  MultilinearMap.mkContinuous
    { toFun := fun v ↦ (⟪v 0, v 1⟫_ℝ : ℂ)
      map_update_add' := fun v i x y ↦ by fin_cases i <;> simp [inner_add_left, inner_add_right]
      map_update_smul' := fun v i c x ↦ by
        fin_cases i <;> simp [inner_smul_left, inner_smul_right, Complex.real_smul] }
    1 fun v ↦ by
      change ‖(⟪v 0, v 1⟫_ℝ : ℂ)‖ ≤ 1 * ∏ i : Fin 2, ‖v i‖
      rw [one_mul, Fin.prod_univ_two, Complex.norm_real, Real.norm_eq_abs]
      exact abs_real_inner_le_norm (v 0) (v 1)

private def rSqPow :
    (t : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin (2 * t) ↦ EuclideanSpace ℝ (Fin 3)) ℂ
  | 0 => cmmConst 1
  | t + 1 => cmmMul (rSqPow t) rSqCMM

private lemma rSqPow_diag (t : ℕ) (r : EuclideanSpace ℝ (Fin 3)) :
    rSqPow t (fun _ ↦ r) = ((‖r‖ ^ 2 : ℝ) : ℂ) ^ t := by
  induction t with
  | zero => simp [rSqPow, cmmConst]
  | succ t ih =>
    change rSqPow t (fun _ ↦ r) * (⟪r, r⟫_ℝ : ℂ) = _
    rw [ih, real_inner_self_eq_norm_sq, ← pow_succ]

private lemma norm_rSqPow_le (t : ℕ) : ‖rSqPow t‖ ≤ 1 := by
  induction t with
  | zero => simp [rSqPow, cmmConst]
  | succ t ih =>
    have h2 : ‖rSqCMM‖ ≤ 1 := MultilinearMap.mkContinuous_norm_le _ zero_le_one _
    change ‖cmmMul (rSqPow t) rSqCMM‖ ≤ 1
    exact (norm_cmmMul_le _ _).trans
      ((mul_le_mul ih h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

private def ksW (j : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
  let p : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
    fun i ↦ Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 ↦ ℝ) i)
  match j with
  | 0 => p 0 + Complex.I • p 1 | 1 => p 0 - Complex.I • p 1
  | 2 => p 2 + Complex.I • p 3 | 3 => p 2 - Complex.I • p 3

private def ksCharge (j : Fin 4) : ℤ := if j = 0 ∨ j = 2 then 1 else -1

private lemma ksW_ksRot (j : Fin 4) (θ : ℝ) (z : EuclideanSpace ℝ (Fin 4)) :
    ksW j (ksRot θ z) = Complex.exp ((ksCharge j : ℂ) * θ * Complex.I) * ksW j z := by
  fin_cases j <;> dsimp only
  · apply Complex.ext <;>
      simp [ksW, ksCharge, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · rw [show (ksCharge _ : ℂ) * θ * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by simp [ksCharge],
      Complex.exp_mul_I]
    apply Complex.ext <;> simp [ksW, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · apply Complex.ext <;>
      simp [ksW, ksCharge, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  · rw [show (ksCharge _ : ℂ) * θ * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by simp [ksCharge],
      Complex.exp_mul_I]
    apply Complex.ext <;> simp [ksW, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private def ksCoeff : Fin 4 → Fin 4 → ℂ
  | 0, 0 => 1 / 2 | 0, 1 => 1 / 2 | 0, _ => 0
  | 1, 0 => -Complex.I / 2 | 1, 1 => Complex.I / 2 | 1, _ => 0
  | 2, 2 => 1 / 2 | 2, 3 => 1 / 2 | 2, _ => 0
  | 3, 2 => -Complex.I / 2 | 3, 3 => Complex.I / 2 | 3, _ => 0

private lemma coord_eq_sum_ksW (i : Fin 4) (z : EuclideanSpace ℝ (Fin 4)) :
    (z i : ℂ) = ∑ j : Fin 4, ksCoeff i j * ksW j z := by
  rw [Fin.sum_univ_four]; fin_cases i <;> (apply Complex.ext <;> simp [ksCoeff, ksW] <;> ring)

private lemma sum_norm_ksCoeff_le (j : Fin 4) : ∑ i : Fin 4, ‖ksCoeff i j‖ ≤ 1 := by
  rw [Fin.sum_univ_four]; fin_cases j <;> simp [ksCoeff] <;> norm_num

private lemma integral_exp_int_mul_I (k : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((k : ℂ) * θ * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have hki : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ ((k : ℂ) * Complex.I)⁻¹ * Complex.exp ((k : ℂ) * θ * Complex.I)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Complex.exp ((k : ℂ) * θ * Complex.I)) θ := fun θ _ ↦ by
      have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := by
        simpa using (hasDerivAt_id θ).ofReal_comp
      have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * (t : ℂ) * Complex.I)
          ((k : ℂ) * Complex.I) θ := by
        simpa [mul_one] using (hof.const_mul (k : ℂ)).mul_const Complex.I
      convert hlin.cexp.const_mul ((k : ℂ) * Complex.I)⁻¹ using 1
      rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hki, one_mul]
    have hcont : Continuous fun θ : ℝ ↦ Complex.exp ((k : ℂ) * θ * Complex.I) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable 0 (2 * Real.pi))]
    have h2pi : Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I k using 2; ring
    simp [F, h2pi]

private lemma exists_ksMonomial_even_odd_aux {p q s m : ℕ} (hpqs : p + q + s = m)
    (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (hL : ‖L‖ ≤ 2) :
    ∃ (P : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ)
      (Q : ContinuousMultilinearMap ℝ (fun _ : Fin (m - 1) ↦ EuclideanSpace ℝ (Fin 3)) ℂ),
      ‖P‖ ≤ (2 : ℝ) ^ m ∧ ‖Q‖ ≤ (2 : ℝ) ^ m ∧
      ∀ z : EuclideanSpace ℝ (Fin 4),
        (((‖z‖ ^ 2 : ℂ) + (ksMap z 2 : ℂ)) / 2) ^ p *
          (((‖z‖ ^ 2 : ℂ) - (ksMap z 2 : ℂ)) / 2) ^ q * (L (ksMap z) / 2) ^ s =
          P (fun _ ↦ ksMap z) +
            (‖z‖ ^ 2 : ℂ) * (if m = 0 then 0 else Q (fun _ ↦ ksMap z)) := by
  let r2L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2)
  have hr2_norm : ‖r2L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by
    simpa [r2L, Complex.norm_real] using PiLp.norm_apply_le r (2 : Fin 3)
  let mkPiece (t r : ℕ) := cmmMul (cmmMul (rSqPow t) (cmmPow1 r2L r)) (cmmPow1 L s)
  let sc (u v : ℕ) : ℂ :=
    (2⁻¹ : ℂ) ^ m * (p.choose u : ℂ) * (q.choose v : ℂ) * (-1 : ℂ) ^ (q - v)
  have hsc_bound : ∀ (u v t r : ℕ), ‖sc u v • mkPiece t r‖ ≤ (p.choose u : ℝ) * (q.choose v : ℝ) :=
    fun u v t r ↦ by
      rw [norm_smul]
      have hsc : ‖sc u v‖ = (2 : ℝ)⁻¹ ^ m * (p.choose u : ℝ) * (q.choose v : ℝ) := by
        simp [sc, norm_pow]
      have hmk : ‖mkPiece t r‖ ≤ (2 : ℝ) ^ s := by
        refine (norm_cmmMul_le _ _).trans ?_
        have h1 : ‖cmmMul (rSqPow t) (cmmPow1 r2L r)‖ ≤ 1 := (norm_cmmMul_le _ _).trans <| by
          simpa using mul_le_mul (norm_rSqPow_le t)
            ((norm_cmmPow1_le _ _).trans (pow_le_one₀ (norm_nonneg _) hr2_norm))
            (norm_nonneg _) zero_le_one
        simpa using mul_le_mul h1
          ((norm_cmmPow1_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hL s))
          (norm_nonneg _) zero_le_one
      have hpow : (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ s ≤ 1 := by
        rw [inv_pow]
        have : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        calc ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ s ≤ ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m := by gcongr
          _ = 1 := inv_mul_cancel₀ (by positivity)
      rw [hsc]
      calc _ ≤ (2 : ℝ)⁻¹ ^ m * (p.choose u : ℝ) * (q.choose v : ℝ) * (2 : ℝ) ^ s := by gcongr
        _ = ((2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ s) * ((p.choose u : ℝ) * (q.choose v : ℝ)) := by ring
        _ ≤ 1 * ((p.choose u : ℝ) * (q.choose v : ℝ)) := by gcongr
        _ = (p.choose u : ℝ) * (q.choose v : ℝ) := one_mul _
  let evenTerm (u v : ℕ) (h : u ≤ p ∧ v ≤ q ∧ Even (u + v)) :
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ :=
    have hdeg : 2 * ((u + v) / 2) + (p + q - (u + v)) + s = m := by
      have := Nat.mul_div_cancel' (even_iff_two_dvd.mp h.2.2); omega
    (sc u v • mkPiece ((u + v) / 2) (p + q - (u + v))).domDomCongr (finCongr hdeg)
  let oddTerm (u v : ℕ) (h : u ≤ p ∧ v ≤ q ∧ Odd (u + v)) :
      ContinuousMultilinearMap ℝ (fun _ : Fin (m - 1) ↦ EuclideanSpace ℝ (Fin 3)) ℂ :=
    have hdeg : 2 * ((u + v - 1) / 2) + (p + q - (u + v)) + s = m - 1 := by
      obtain ⟨k, hk⟩ := h.2.2; omega
    (sc u v • mkPiece ((u + v - 1) / 2) (p + q - (u + v))).domDomCongr (finCongr hdeg)
  let P := ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
    if h : u ≤ p ∧ v ≤ q ∧ Even (u + v) then evenTerm u v h else 0
  let Q := ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
    if h : u ≤ p ∧ v ≤ q ∧ Odd (u + v) then oddTerm u v h else 0
  have hsum_choose : ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
      (p.choose u : ℝ) * (q.choose v : ℝ) ≤ (2 : ℝ) ^ m := by
    rw [show ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
        (p.choose u : ℝ) * (q.choose v : ℝ) =
        (∑ u ∈ Finset.range (p + 1), (p.choose u : ℝ)) *
          (∑ v ∈ Finset.range (q + 1), (q.choose v : ℝ)) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm,
      show ∑ u ∈ Finset.range (p + 1), (p.choose u : ℝ) = (2 : ℝ) ^ p by
        exact_mod_cast Nat.sum_range_choose p,
      show ∑ v ∈ Finset.range (q + 1), (q.choose v : ℝ) = (2 : ℝ) ^ q by
        exact_mod_cast Nat.sum_range_choose q, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨P, Q, ?_, ?_, fun z ↦ ?_⟩
  · refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun u _ ↦ (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun v _ ↦ ?_).trans hsum_choose
    split_ifs with h
    · dsimp only [evenTerm]; rw [ContinuousMultilinearMap.norm_domDomCongr]; exact hsc_bound ..
    · rw [norm_zero]; positivity
  · refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun u _ ↦ (norm_sum_le _ _).trans <|
      Finset.sum_le_sum fun v _ ↦ ?_).trans hsum_choose
    split_ifs with h
    · dsimp only [oddTerm]; rw [ContinuousMultilinearMap.norm_domDomCongr]; exact hsc_bound ..
    · rw [norm_zero]; positivity
  · set r := ksMap z; set ρ : ℂ := (‖z‖ ^ 2 : ℂ)
    have hρ2 : ρ ^ 2 = ((‖r‖ ^ 2 : ℝ) : ℂ) := by simp only [ρ, r, norm_ksMap]; push_cast; ring
    have hbin1 : (ρ + (r 2 : ℂ)) ^ p =
        ∑ u ∈ Finset.range (p + 1), (p.choose u : ℂ) * ρ ^ u * (r 2 : ℂ) ^ (p - u) := by
      rw [add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hbin2 : (ρ - (r 2 : ℂ)) ^ q =
        ∑ v ∈ Finset.range (q + 1),
          (q.choose v : ℂ) * (-1 : ℂ) ^ (q - v) * ρ ^ v * (r 2 : ℂ) ^ (q - v) := by
      rw [sub_eq_add_neg, add_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [show -(r 2 : ℂ) = (-1 : ℂ) * (r 2 : ℂ) by ring, mul_pow]; ring
    have hlhs : ((ρ + (r 2 : ℂ)) / 2) ^ p * ((ρ - (r 2 : ℂ)) / 2) ^ q * (L r / 2) ^ s =
        ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
          sc u v * ρ ^ (u + v) * (r 2 : ℂ) ^ (p + q - (u + v)) * (L r) ^ s := by
      dsimp only [sc]
      rw [div_pow, div_pow, div_pow, ← hpqs, pow_add, pow_add, hbin1, hbin2]
      simp_rw [div_eq_mul_inv]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
      have hup : u ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hvq : v ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      rw [show p + q - (u + v) = (p - u) + (q - v) by omega, pow_add, pow_add,
        ← inv_pow, ← inv_pow, ← inv_pow]; ring
    have hQif : (if m = 0 then (0 : ℂ) else Q (fun _ ↦ r)) =
        ∑ u ∈ Finset.range (p + 1), ∑ v ∈ Finset.range (q + 1),
          if m = 0 then 0 else
            (if h : u ≤ p ∧ v ≤ q ∧ Odd (u + v) then oddTerm u v h else 0) (fun _ ↦ r) := by
      split_ifs <;> simp [Q, sum_apply]
    rw [hlhs, hQif]; simp only [P, sum_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hup : u ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    have hvq : v ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    rcases Nat.even_or_odd (u + v) with hev | hodd
    · have hno : ¬ Odd (u + v) := Nat.not_odd_iff_even.mpr hev
      simp only [hup, hvq, hev, hno, and_self, and_false, ↓reduceDIte, zero_apply,
        ite_self, mul_zero, add_zero]
      dsimp only [evenTerm]
      rw [ContinuousMultilinearMap.domDomCongr_apply, smul_apply, smul_eq_mul]
      change _ = sc u v * ((rSqPow ((u + v) / 2) (fun _ ↦ r) *
        cmmPow1 r2L (p + q - (u + v)) (fun _ ↦ r)) * cmmPow1 L s (fun _ ↦ r))
      rw [rSqPow_diag, cmmPow1_diag, cmmPow1_diag, ← hρ2]
      conv_rhs => rw [← pow_mul, Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)]
      simp only [r2L, ContinuousLinearMap.comp_apply, PiLp.proj_apply, Complex.ofRealCLM_apply]
      ring
    · have hne : ¬ Even (u + v) := Nat.not_even_iff_odd.mpr hodd
      have hm0 : m ≠ 0 := by obtain ⟨k, hk⟩ := hodd; omega
      simp only [hup, hvq, hodd, hne, hm0, and_self, and_false, ↓reduceDIte, ↓reduceIte,
        zero_apply, zero_add]
      dsimp only [oddTerm]
      rw [ContinuousMultilinearMap.domDomCongr_apply, smul_apply, smul_eq_mul]
      change _ = ρ * (sc u v * ((rSqPow ((u + v - 1) / 2) (fun _ ↦ r) *
        cmmPow1 r2L (p + q - (u + v)) (fun _ ↦ r)) * cmmPow1 L s (fun _ ↦ r)))
      rw [rSqPow_diag, cmmPow1_diag, cmmPow1_diag, ← hρ2]
      conv_rhs => rw [← pow_mul]
      have h2t : 2 * ((u + v - 1) / 2) + 1 = u + v := by obtain ⟨k, hk⟩ := hodd; omega
      rw [show ρ ^ (u + v) = ρ * ρ ^ (2 * ((u + v - 1) / 2)) by rw [← pow_succ', h2t]]
      simp only [r2L, ContinuousLinearMap.comp_apply, PiLp.proj_apply, Complex.ofRealCLM_apply]
      ring

private lemma exists_ksMonomial_even_odd {a b c d m : ℕ} (h1 : a + c = m) (h2 : b + d = m) :
    ∃ (P : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ)
      (Q : ContinuousMultilinearMap ℝ (fun _ : Fin (m - 1) ↦ EuclideanSpace ℝ (Fin 3)) ℂ),
      ‖P‖ ≤ (2 : ℝ) ^ m ∧ ‖Q‖ ≤ (2 : ℝ) ^ m ∧
      ∀ z : EuclideanSpace ℝ (Fin 4),
        ksW 0 z ^ a * ksW 1 z ^ b * ksW 2 z ^ c * ksW 3 z ^ d =
          P (fun _ ↦ ksMap z) +
            (‖z‖ ^ 2 : ℂ) * (if m = 0 then 0 else Q (fun _ ↦ ksMap z)) := by
  let p3 : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
    fun i ↦ Complex.ofRealCLM.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i)
  let rPL := p3 0 + Complex.I • p3 1; let rML := p3 0 - Complex.I • p3 1
  have hrP : ‖rPL‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun r ↦ by
    calc ‖rPL r‖ ≤ ‖(r 0 : ℂ)‖ + ‖Complex.I * (r 1 : ℂ)‖ := norm_add_le _ _
      _ = ‖r 0‖ + ‖r 1‖ := by simp [Complex.norm_real]
      _ ≤ ‖r‖ + ‖r‖ := add_le_add (PiLp.norm_apply_le r 0) (PiLp.norm_apply_le r 1)
      _ = 2 * ‖r‖ := by ring
  have hrM : ‖rML‖ ≤ 2 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun r ↦ by
    calc ‖rML r‖ ≤ ‖(r 0 : ℂ)‖ + ‖Complex.I * (r 1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖r 0‖ + ‖r 1‖ := by simp [Complex.norm_real]
      _ ≤ ‖r‖ + ‖r‖ := add_le_add (PiLp.norm_apply_le r 0) (PiLp.norm_apply_le r 1)
      _ = 2 * ‖r‖ := by ring
  have hq01 : ∀ z, ksW 0 z * ksW 1 z = ((‖z‖ ^ 2 : ℂ) + (ksMap z 2 : ℂ)) / 2 := fun z ↦ by
    rw [← Complex.ofReal_pow, norm_sq_euc4, ksMap_apply_two]; push_cast
    apply Complex.ext <;> (simp [ksW, ← Complex.ofReal_pow]; ring)
  have hq23 : ∀ z, ksW 2 z * ksW 3 z = ((‖z‖ ^ 2 : ℂ) - (ksMap z 2 : ℂ)) / 2 := fun z ↦ by
    rw [← Complex.ofReal_pow, norm_sq_euc4, ksMap_apply_two]; push_cast
    apply Complex.ext <;> (simp [ksW, ← Complex.ofReal_pow]; ring)
  have hq03 : ∀ z, ksW 0 z * ksW 3 z = rPL (ksMap z) / 2 := fun z ↦ by
    apply Complex.ext <;> simp [ksW, rPL, p3, ksMap_apply_zero, ksMap_apply_one]
    ring
  have hq12 : ∀ z, ksW 1 z * ksW 2 z = rML (ksMap z) / 2 := fun z ↦ by
    apply Complex.ext <;> simp [ksW, rML, p3, ksMap_apply_zero, ksMap_apply_one]
    ring
  by_cases hab : b ≤ a
  · obtain ⟨P, Q, hP, hQ, heq⟩ := exists_ksMonomial_even_odd_aux (p := b) (q := c) (s := a - b)
      (m := m) (by omega) rPL hrP
    refine ⟨P, Q, hP, hQ, fun z ↦ ?_⟩
    rw [← heq z, ← hq01, ← hq23, ← hq03]
    conv_lhs => rw [show a = b + (a - b) by omega, show d = c + (a - b) by omega]
    rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring
  · obtain ⟨P, Q, hP, hQ, heq⟩ := exists_ksMonomial_even_odd_aux (p := a) (q := d) (s := b - a)
      (m := m) (by omega) rML hrM
    refine ⟨P, Q, hP, hQ, fun z ↦ ?_⟩
    rw [← heq z, ← hq01, ← hq23, ← hq12]
    conv_lhs => rw [show b = a + (b - a) by omega, show c = d + (b - a) by omega]
    rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring

private lemma hasFPowerSeriesOnBall_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ E) ℂ) (x₀ : E) {r : ℝ≥0} (hr : 0 < r) :
    HasFPowerSeriesOnBall (fun x ↦ A (fun _ ↦ x - x₀))
      (fun k ↦ if h : k = d then h ▸ A else 0) x₀ r := by
  refine ⟨FormalMultilinearSeries.le_radius_of_summable_nnNorm _
      (summable_of_ne_finset_zero (s := {d}) fun k hk ↦ by simp [Finset.notMem_singleton.mp hk]),
    ENNReal.coe_pos.mpr hr, fun {y} _ ↦ ?_⟩
  convert hasSum_ite_eq d (A (fun _ ↦ y)) using 1
  · funext k; split_ifs with h
    · subst h; simp
    · simp
  · simp

private lemma exists_ksSliceY {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n : ℕ} (P : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 4) × Y) ℂ) :
    let countY : (Fin n → Option (Fin 4)) → ℕ :=
      fun α ↦ (Finset.univ.filter fun k : Fin n ↦ α k = none).card
    ∃ T : ∀ α : Fin n → Option (Fin 4), ContinuousMultilinearMap ℝ (fun _ : Fin (countY α) ↦ Y) ℂ,
      (∀ α, ‖T α‖ ≤ ‖P‖) ∧
      (∀ (z : EuclideanSpace ℝ (Fin 4)) (h : Y),
        P (fun _ ↦ (z, h)) = ∑ α : Fin n → Option (Fin 4),
          (∏ k : {k : Fin n // (α k).isSome}, ksW ((α k.1).get k.2) z) * T α (fun _ ↦ h)) := by
  classical
  dsimp only
  let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let inZ := ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 4)) Y
  let inY := ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 4)) Y
  let countY (α : Fin n → Option (Fin 4)) : ℕ :=
    (Finset.univ.filter fun k : Fin n ↦ α k = none).card
  let eY (α : Fin n → Option (Fin 4)) : {k : Fin n // α k = none} ≃ Fin (countY α) :=
    Fintype.equivFinOfCardEq (by simp [countY, Fintype.card_subtype])
  let slice (α : Fin n → Option (Fin 4)) (β : {k : Fin n // (α k).isSome} → Fin 4) :
      ContinuousMultilinearMap ℝ (fun _ : Fin (countY α) ↦ Y) ℂ :=
    have hupd : ∀ [DecidableEq (Fin (countY α))] (v : Fin (countY α) → Y)
        (j : Fin (countY α)) (w : Y),
        (fun k : Fin n ↦ if h : α k = none then inY (Function.update v j w (eY α ⟨k, h⟩))
          else inZ (b4 (β ⟨k, Option.isSome_iff_ne_none.mpr h⟩))) =
        Function.update (fun k ↦ if h : α k = none then inY (v (eY α ⟨k, h⟩))
          else inZ (b4 (β ⟨k, Option.isSome_iff_ne_none.mpr h⟩))) ((eY α).symm j).1 (inY w) := by
      intro _ v j w; funext k
      by_cases hk : k = ((eY α).symm j).1
      · subst hk; simp [((eY α).symm j).2]
      · simp only [Function.update_of_ne hk]
        split_ifs with h
        · have hne : eY α ⟨k, h⟩ ≠ j := fun h' ↦ hk <| by
            have := congrArg (fun t ↦ ((eY α).symm t).1) h'; simpa using this
          simp [Function.update_of_ne hne]
        · rfl
    MultilinearMap.mkContinuous
      { toFun := fun v ↦ P fun k ↦ if h : α k = none then inY (v (eY α ⟨k, h⟩))
          else inZ (b4 (β ⟨k, Option.isSome_iff_ne_none.mpr h⟩))
        map_update_add' := fun v j x y ↦ by
          rw [hupd, hupd, hupd, map_add, ContinuousMultilinearMap.map_update_add]
        map_update_smul' := fun v j c x ↦ by
          rw [hupd, hupd, map_smul, ContinuousMultilinearMap.map_update_smul, RingHom.id_apply] }
      ‖P‖ fun v ↦ by
        refine (P.le_opNorm _).trans_eq ?_; congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n ↦ α k = none)]
        have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ α k = none),
            ‖if h : α k = none then inY (v (eY α ⟨k, h⟩))
              else inZ (b4 (β ⟨k, Option.isSome_iff_ne_none.mpr h⟩))‖ = 1 :=
          Finset.prod_eq_one fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2, inZ, b4]
        rw [h1, mul_one, ← Finset.prod_coe_sort]
        have h2 : (∏ k : ↥(Finset.univ.filter fun k : Fin n ↦ α k = none),
            ‖if h : α k.1 = none then inY (v (eY α ⟨k.1, h⟩))
              else inZ (b4 (β ⟨k.1, Option.isSome_iff_ne_none.mpr h⟩))‖) =
            ∏ k : {k : Fin n // α k = none}, ‖v (eY α k)‖ :=
          Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun k ↦ by
            simp [(Finset.mem_filter.mp k.2).2, inY]; rfl
        rw [h2]
        exact Fintype.prod_equiv (eY α) _ (fun j ↦ ‖v j‖) fun _ ↦ rfl
  let T (α : Fin n → Option (Fin 4)) :
      ContinuousMultilinearMap ℝ (fun _ : Fin (countY α) ↦ Y) ℂ :=
    ∑ β : {k : Fin n // (α k).isSome} → Fin 4,
      (∏ k : {k : Fin n // (α k).isSome}, ksCoeff (β k) ((α k.1).get k.2)) • slice α β
  refine ⟨T, fun α ↦ ?_, fun z h ↦ ?_⟩
  · refine (norm_sum_le _ _).trans ?_
    calc ∑ β : {k : Fin n // (α k).isSome} → Fin 4,
          ‖(∏ k, ksCoeff (β k) ((α k.1).get k.2)) • slice α β‖
        ≤ ∑ β : {k : Fin n // (α k).isSome} → Fin 4,
            (∏ k, ‖ksCoeff (β k) ((α k.1).get k.2)‖) * ‖P‖ := by
          refine Finset.sum_le_sum fun β _ ↦ ?_
          rw [norm_smul, norm_prod]
          exact mul_le_mul_of_nonneg_left
            (MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) (by positivity)
      _ = (∏ k : {k : Fin n // (α k).isSome},
            ∑ i : Fin 4, ‖ksCoeff i ((α k.1).get k.2)‖) * ‖P‖ := by
          rw [← Finset.sum_mul, Fintype.prod_sum]
      _ ≤ 1 * ‖P‖ := by
          gcongr
          exact Finset.prod_le_one₀ (fun _ _ ↦ by positivity) fun k _ ↦ sum_norm_ksCoeff_le _
      _ = ‖P‖ := one_mul _
  · have hvec : (z, h) = ∑ o : Option (Fin 4),
        match o with | none => inY h | some i => z i • inZ (b4 i) := by
      refine Prod.ext ?_ ?_
      · simp only [Fintype.sum_option, inY, inZ, Prod.fst_add, ContinuousLinearMap.inr_apply,
          Prod.fst_sum, Prod.smul_fst, ContinuousLinearMap.inl_apply, zero_add]
        ext j; rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp [b4, EuclideanSpace.basisFun_apply]
      · simp [Fintype.sum_option, inY, inZ, Prod.snd_sum]
    conv_lhs => rw [show (fun _ : Fin n ↦ (z, h)) =
      fun _ ↦ ∑ o : Option (Fin 4), match o with | none => inY h | some i => z i • inZ (b4 i)
      from funext fun _ ↦ hvec]
    rw [ContinuousMultilinearMap.map_sum_finset]
    have hsplit : ∀ γ : Fin n → Option (Fin 4),
        P (fun k ↦ match γ k with | none => inY h | some i => z i • inZ (b4 i)) =
          (∏ k : {k : Fin n // (γ k).isSome}, (z ((γ k.1).get k.2) : ℂ)) *
            P (fun k ↦ match γ k with | none => inY h | some i => inZ (b4 i)) := fun γ ↦ by
      have hsmul : (fun k ↦ match γ k with | none => inY h | some i => z i • inZ (b4 i)) =
          fun k ↦ (if hγ : (γ k).isSome then z ((γ k).get hγ) else (1 : ℝ)) •
            match γ k with | none => inY h | some i => inZ (b4 i) :=
        funext fun k ↦ by cases hγ : γ k <;> simp
      rw [hsmul, ContinuousMultilinearMap.map_smul_univ, Complex.real_smul]; congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n ↦ (γ k).isSome)]
      have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (γ k).isSome),
          (if hγ : (γ k).isSome then z ((γ k).get hγ) else (1 : ℝ)) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
      rw [h1, mul_one, Complex.ofReal_prod, ← Finset.prod_coe_sort]
      exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun k ↦ by
        simp [(Finset.mem_filter.mp k.2).2]
    simp_rw [hsplit]
    have hrew : ∀ γ : Fin n → Option (Fin 4),
        (∏ k : {k : Fin n // (γ k).isSome}, (z ((γ k.1).get k.2) : ℂ)) =
          ∑ α : {k : Fin n // (γ k).isSome} → Fin 4,
            ∏ k : {k : Fin n // (γ k).isSome}, ksCoeff ((γ k.1).get k.2) (α k) * ksW (α k) z :=
      fun γ ↦ by simp_rw [coord_eq_sum_ksW]; exact Fintype.prod_sum _
    simp_rw [hrew, Finset.sum_mul]; rw [Finset.sum_sigma']
    let fwd : (Σ γ : Fin n → Option (Fin 4), {k : Fin n // (γ k).isSome} → Fin 4) →
        (Σ α : Fin n → Option (Fin 4), {k : Fin n // (α k).isSome} → Fin 4) := fun ⟨γ, f⟩ ↦
      ⟨fun k ↦ if hγ : (γ k).isSome then some (f ⟨k, hγ⟩) else none,
       fun ⟨k, hk⟩ ↦ (γ k).get (by by_contra h'; simp [h'] at hk)⟩
    have hinv_fwd : Function.Involutive fwd := fun ⟨γ, f⟩ ↦ by
      have h1 : (fwd (fwd ⟨γ, f⟩)).1 = γ := funext fun k ↦ by cases hγ : γ k <;> simp [fwd, hγ]
      refine Sigma.ext h1 (Function.hfunext (by rw [h1]) fun a b hab ↦ ?_)
      have hsub_val : ∀ {α₁ α₂ : Fin n → Option (Fin 4)} (_ : α₁ = α₂)
          (x : {k : Fin n // (α₁ k).isSome}) (y : {k : Fin n // (α₂ k).isSome}),
          HEq x y → x.1 = y.1 := by rintro _ _ rfl _ _ rfl; rfl
      have hk : a.1 = b.1 := hsub_val h1 a b hab
      have hb2 : (γ a.1).isSome := hk ▸ b.2
      have hsub : b = ⟨a.1, hb2⟩ := Subtype.ext hk.symm
      subst hsub; simp [fwd, hb2]
    let eFwd : (Σ γ : Fin n → Option (Fin 4), {k : Fin n // (γ k).isSome} → Fin 4) ≃
        (Σ α : Fin n → Option (Fin 4), {k : Fin n // (α k).isSome} → Fin 4) :=
      ⟨fwd, fwd, hinv_fwd, hinv_fwd⟩
    simp only [T, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_sigma']
    refine Fintype.sum_equiv eFwd _ _ fun ⟨γ, f⟩ ↦ ?_
    change _ = _ * (_ * slice (fwd ⟨γ, f⟩).1 (fwd ⟨γ, f⟩).2 (fun _ ↦ h))
    have hsupp : ∀ k : Fin n, ((fwd ⟨γ, f⟩).1 k).isSome ↔ (γ k).isSome := fun k ↦ by
      dsimp only [fwd]; split_ifs <;> simp [*]
    have hprod_eq : (∏ k : {k : Fin n // (γ k).isSome},
          ksCoeff ((γ k.1).get k.2) (f k) * ksW (f k) z) =
        (∏ k : {k : Fin n // ((fwd ⟨γ, f⟩).1 k).isSome}, ksW (((fwd ⟨γ, f⟩).1 k.1).get k.2) z) *
        (∏ k : {k : Fin n // ((fwd ⟨γ, f⟩).1 k).isSome},
          ksCoeff ((fwd ⟨γ, f⟩).2 k) (((fwd ⟨γ, f⟩).1 k.1).get k.2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun k ↦ (hsupp k).symm) _ _ fun k ↦ ?_
      rcases k with ⟨k, hk⟩
      simp only [Equiv.subtypeEquivRight_apply, fwd, hk, ↓reduceDIte, Option.get_some]
      exact mul_comm _ _
    rw [hprod_eq, mul_assoc]; congr 2
    change P _ = P _; congr 1; funext k; cases hγ : γ k <;> simp [fwd, hγ]

/-- **$S^1$-invariant real-analytic descent through the Kustaanheimo–Stiefel map**:
any jointly real-analytic function $g(z, y)$ near $(0, y_0) \in \mathbb{R}^4 \times Y$ that is
$S^1$-invariant in $z$ (`g (ksRot θ z, y) = g (z, y)`) descends to real-analytic functions
$\xi, \eta$ near $(0, y_0) \in \mathbb{R}^3 \times Y$ satisfying
$$g(z, y) = \xi(\mathrm{KS}(z), y) + \|z\|^2 \eta(\mathrm{KS}(z), y).$$ -/
theorem exists_analyticAt_ksMap_descent {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : EuclideanSpace ℝ (Fin 4) × Y → ℂ} {y₀ : Y}
    (hg : AnalyticAt ℝ g (0, y₀))
    (hinv : ∀ᶠ p in 𝓝 (0, y₀), ∀ θ : ℝ, g (ksRot θ p.1, p.2) = g p) :
    ∃ (ξ η : EuclideanSpace ℝ (Fin 3) × Y → ℂ),
      AnalyticAt ℝ ξ (0, y₀) ∧ AnalyticAt ℝ η (0, y₀) ∧
      ∀ᶠ p in 𝓝 (0, y₀),
        g p = ξ (ksMap p.1, p.2) + (‖p.1‖ ^ 2 : ℂ) * η (ksMap p.1, p.2) := by
  classical
  obtain ⟨p, r₀, hp⟩ := hg
  obtain ⟨ρ₁, hρ₁, hinv_ball⟩ := Metric.eventually_nhds_iff.mp hinv
  obtain ⟨r_nn, hr_pos, hr_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp
    (lt_min hp.r_pos (ENNReal.ofReal_pos.mpr hρ₁))
  have hr_lt_r₀ : (r_nn : ℝ≥0∞) < r₀ := hr_lt.trans_le (min_le_left _ _)
  have hr_lt_ρ₁ : (r_nn : ℝ) < ρ₁ := (ENNReal.ofReal_lt_ofReal_iff hρ₁).mp <| by
    simpa using hr_lt.trans_le (min_le_right _ _)
  have hrR : 0 < (r_nn : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr_pos)
  obtain ⟨M, hM_pos, hMp⟩ :=
    p.norm_le_div_pow_of_pos_of_lt_radius hrR (hr_lt_r₀.trans_le hp.r_le)
  choose mkT hmkT_norm hp_expand using fun n ↦ exists_ksSliceY (p n)
  let countY {n : ℕ} (α : Fin n → Option (Fin 4)) : ℕ :=
    (Finset.univ.filter fun k : Fin n ↦ α k = none).card
  let charge {n : ℕ} (α : Fin n → Option (Fin 4)) : ℤ :=
    ∑ k : {k : Fin n // (α k).isSome}, ksCharge ((α k.1).get k.2)
  let cnt {n : ℕ} (α : Fin n → Option (Fin 4)) (j : Fin 4) : ℕ :=
    (Finset.univ.filter fun k : Fin n ↦ α k = some j).card
  let dP (idx : Σ n : ℕ, Fin n → Option (Fin 4)) : ℕ := idx.1 - (cnt idx.2 0 + cnt idx.2 2)
  let dQ (idx : Σ n : ℕ, Fin n → Option (Fin 4)) : ℕ := dP idx - 1
  have hbal : ∀ {n : ℕ} (α : Fin n → Option (Fin 4)), charge α = 0 →
      cnt α 0 + cnt α 2 = cnt α 1 + cnt α 3 ∧
      2 * (cnt α 0 + cnt α 2) + countY α = n := fun {n} α hch ↦ by
    have hch_eq : charge α =
        ((cnt α 0 + cnt α 2 : ℕ) : ℤ) - ((cnt α 1 + cnt α 3 : ℕ) : ℤ) := by
      have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (α k).isSome),
          ((if α k = some 0 then (1 : ℤ) else 0) + (if α k = some 2 then 1 else 0) -
            ((if α k = some 1 then 1 else 0) + (if α k = some 3 then 1 else 0))) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp [Option.not_isSome_iff_eq_none.mp (Finset.mem_filter.mp hk).2]
      calc charge α = ∑ k : Fin n, ((if α k = some 0 then (1 : ℤ) else 0) +
              (if α k = some 2 then 1 else 0) -
              ((if α k = some 1 then 1 else 0) + (if α k = some 3 then 1 else 0))) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ (α k).isSome),
              h0, add_zero, ← Finset.sum_coe_sort]
            refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun k ↦ ?_
            rcases k with ⟨k, hk⟩
            obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hk
            dsimp only [Equiv.subtypeEquivRight_apply]
            simp only [hj, Option.get_some]
            fin_cases j <;> simp [ksCharge]
        _ = ((cnt α 0 + cnt α 2 : ℕ) : ℤ) - ((cnt α 1 + cnt α 3 : ℕ) : ℤ) := by
            simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole, cnt]
            push_cast; ring
    have htot : cnt α 0 + cnt α 1 + cnt α 2 + cnt α 3 + countY α = n := by
      have h1 : ∀ k : Fin n, (1 : ℕ) =
          (if α k = some 0 then 1 else 0) + (if α k = some 1 then 1 else 0) +
          (if α k = some 2 then 1 else 0) + (if α k = some 3 then 1 else 0) +
          (if α k = none then 1 else 0) := fun k ↦ by
        cases hα : α k with | none => simp | some j => fin_cases j <;> simp
      have hsum : ∑ k : Fin n, (1 : ℕ) = cnt α 0 + cnt α 1 + cnt α 2 + cnt α 3 + countY α := by
        rw [Finset.sum_congr rfl fun k _ ↦ h1 k]
        simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, cnt, countY]
      simpa using hsum.symm
    exact ⟨by omega, by omega⟩
  let fstR := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) Y
  let sndY := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) Y
  have hfstR : ‖fstR‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    simpa [fstR] using norm_fst_le p
  have hsndY : ‖sndY‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
    simpa [sndY] using norm_snd_le p
  have hterm_ex : ∀ (idx : Σ n : ℕ, Fin n → Option (Fin 4)),
      ∃ (A : ContinuousMultilinearMap ℝ (fun _ : Fin (dP idx) ↦ EuclideanSpace ℝ (Fin 3) × Y) ℂ)
        (B : ContinuousMultilinearMap ℝ (fun _ : Fin (dQ idx) ↦ EuclideanSpace ℝ (Fin 3) × Y) ℂ),
        ‖A‖ ≤ (2 : ℝ) ^ (cnt idx.2 0 + cnt idx.2 2) * ‖p idx.1‖ ∧
        ‖B‖ ≤ (2 : ℝ) ^ (cnt idx.2 0 + cnt idx.2 2) * ‖p idx.1‖ ∧
        (charge idx.2 ≠ 0 → A = 0 ∧ B = 0) ∧
        (charge idx.2 = 0 → ∀ (z : EuclideanSpace ℝ (Fin 4)) (h : Y),
          (∏ k : {k : Fin idx.1 // (idx.2 k).isSome}, ksW ((idx.2 k.1).get k.2) z) *
            mkT idx.1 idx.2 (fun _ ↦ h) =
          A (fun _ ↦ (ksMap z, h)) + (‖z‖ ^ 2 : ℂ) * B (fun _ ↦ (ksMap z, h))) := by
    rintro ⟨n, α⟩
    by_cases hch : charge α = 0
    · obtain ⟨h1, h2⟩ := hbal α hch
      set m := cnt α 0 + cnt α 2
      obtain ⟨P, Q, hP, hQ, hPQ⟩ := exists_ksMonomial_even_odd (m := m) rfl h1.symm
      let P' := P.compContinuousLinearMap (fun _ ↦ fstR)
      let T' := (mkT n α).compContinuousLinearMap (fun _ ↦ sndY)
      let Q' := Q.compContinuousLinearMap (fun _ ↦ fstR)
      let A : ContinuousMultilinearMap ℝ
          (fun _ : Fin (dP ⟨n, α⟩) ↦ EuclideanSpace ℝ (Fin 3) × Y) ℂ :=
        (cmmMul P' T').domDomCongr (finCongr (show m + countY α = dP ⟨n, α⟩ by dsimp [dP]; omega))
      let B : ContinuousMultilinearMap ℝ
          (fun _ : Fin (dQ ⟨n, α⟩) ↦ EuclideanSpace ℝ (Fin 3) × Y) ℂ :=
        if hm : m = 0 then 0
        else (cmmMul Q' T').domDomCongr
          (finCongr (show (m - 1) + countY α = dQ ⟨n, α⟩ by dsimp [dQ, dP]; omega))
      have hP' : ‖P'‖ ≤ (2 : ℝ) ^ m := (P.norm_compContinuousLinearMap_le _).trans <| by
        have h1' : ∏ _ : Fin m, ‖fstR‖ ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hfstR
        simpa using mul_le_mul hP h1' (by positivity) (by positivity)
      have hT' : ‖T'‖ ≤ ‖p n‖ := ((mkT n α).norm_compContinuousLinearMap_le _).trans <| by
        have h1' : ∏ _ : Fin (countY α), ‖sndY‖ ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hsndY
        simpa using mul_le_mul (hmkT_norm n α) h1' (by positivity) (norm_nonneg _)
      have hQ' : ‖Q'‖ ≤ (2 : ℝ) ^ m := (Q.norm_compContinuousLinearMap_le _).trans <| by
        have h1' : ∏ _ : Fin (m - 1), ‖fstR‖ ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun _ _ ↦ hfstR
        simpa using mul_le_mul hQ h1' (by positivity) (by positivity)
      refine ⟨A, B, ?_, ?_, fun hne ↦ absurd hch hne, fun _ z h ↦ ?_⟩
      · dsimp only [A]; rw [ContinuousMultilinearMap.norm_domDomCongr]
        exact (norm_cmmMul_le _ _).trans (mul_le_mul hP' hT' (norm_nonneg _) (by positivity))
      · dsimp only [B]; split_ifs
        · rw [norm_zero]; positivity
        · rw [ContinuousMultilinearMap.norm_domDomCongr]
          exact (norm_cmmMul_le _ _).trans (mul_le_mul hQ' hT' (norm_nonneg _) (by positivity))
      · have hprod_pow : (∏ k : {k : Fin n // (α k).isSome}, ksW ((α k.1).get k.2) z) =
            ksW 0 z ^ cnt α 0 * ksW 1 z ^ cnt α 1 * ksW 2 z ^ cnt α 2 * ksW 3 z ^ cnt α 3 := by
          have h4 : ∀ j : Fin 4,
              ∏ k ∈ Finset.univ.filter (fun k : {k : Fin n // (α k).isSome} ↦
                  (α k.1).get k.2 = j), ksW ((α k.1).get k.2) z = ksW j z ^ cnt α j := fun j ↦ by
            rw [Finset.prod_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2],
              Finset.prod_const]
            congr 1
            refine Finset.card_bij (fun k _ ↦ k.1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun k hk ↦ ?_)
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              rcases k with ⟨k, hk2⟩
              cases hα : α k with
              | none => exfalso; simp [hα] at hk2
              | some j' => simp only [hα, Option.get_some] at hk; rw [hk]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact ⟨⟨k, by simp [hk]⟩, by simp [hk], rfl⟩
          rw [← h4 0, ← h4 1, ← h4 2, ← h4 3]
          conv_lhs => rw [show (Finset.univ : Finset {k : Fin n // (α k).isSome}) =
            Finset.biUnion Finset.univ (fun j : Fin 4 ↦
              Finset.univ.filter fun k : {k : Fin n // (α k).isSome} ↦ (α k.1).get k.2 = j) by
            ext k; simp]
          rw [Finset.prod_biUnion (fun i _ j _ hij ↦ Finset.disjoint_filter.mpr fun _ _ hi hj ↦
            hij (hi.symm.trans hj)), Fin.prod_univ_four]
        rw [hprod_pow, hPQ z, add_mul]
        refine congrArg₂ (· + ·) rfl ?_
        rw [mul_assoc]; congr 1
        dsimp only [B]; split_ifs with hm0
        · simp
        · rfl
    · exact ⟨0, 0, by rw [norm_zero]; positivity, by rw [norm_zero]; positivity,
        fun _ ↦ ⟨rfl, rfl⟩, fun h0 ↦ absurd h0 hch⟩
  choose A B hAnorm hBnorm hzero hval using hterm_ex
  let δ_real : ℝ := min (1 / 2) ((r_nn : ℝ) / 25) ^ 2
  have hδ_pos : 0 < δ_real := by positivity
  have hδ_le_one : δ_real ≤ 1 := by
    have : min (1 / 2 : ℝ) ((r_nn : ℝ) / 25) ≤ 1 / 2 := min_le_left _ _
    nlinarith [this, (by positivity : 0 ≤ min (1 / 2 : ℝ) ((r_nn : ℝ) / 25))]
  have hsqrt_δ : Real.sqrt δ_real ≤ (r_nn : ℝ) / 25 := by
    dsimp only [δ_real]; rw [Real.sqrt_sq (by positivity)]; exact min_le_right _ _
  let δ : ℝ≥0 := ⟨δ_real, hδ_pos.le⟩
  have hδ_nn_pos : 0 < δ := NNReal.coe_pos.mp hδ_pos
  have hpow_bound : ∀ (idx : Σ n : ℕ, Fin n → Option (Fin 4)),
      ‖A idx‖ * δ_real ^ (dP idx) ≤ M * ((2 / 5 : ℝ) * (1 / 5 : ℝ)) ^ idx.1 ∧
      ‖B idx‖ * δ_real ^ (dQ idx) ≤ M * δ_real⁻¹ * ((2 / 5 : ℝ) * (1 / 5 : ℝ)) ^ idx.1 :=
    fun ⟨n, α⟩ ↦ by
    by_cases hch : charge α = 0
    · obtain ⟨_, h2⟩ := hbal α hch
      set m := cnt α 0 + cnt α 2
      have hδP : δ_real ^ (n - m) ≤ ((r_nn : ℝ) / 25) ^ n := by
        calc δ_real ^ (n - m) = (Real.sqrt δ_real ^ 2) ^ (n - m) := by rw [Real.sq_sqrt hδ_pos.le]
          _ = Real.sqrt δ_real ^ (2 * (n - m)) := (pow_mul _ _ _).symm
          _ ≤ Real.sqrt δ_real ^ n :=
              pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hδ_le_one) (by omega)
          _ ≤ ((r_nn : ℝ) / 25) ^ n := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_δ n
      have hδQ : δ_real ^ (n - m - 1) ≤ δ_real⁻¹ * ((r_nn : ℝ) / 25) ^ n := by
        by_cases hnm : n - m = 0
        · rw [hnm]; simp only [Nat.zero_sub, pow_zero]
          have hn0 : n = 0 := by omega
          subst hn0; simp only [pow_zero, mul_one]; exact one_le_inv_iff₀.mpr ⟨hδ_pos, hδ_le_one⟩
        · rw [show δ_real ^ (n - m - 1) = δ_real⁻¹ * δ_real ^ (n - m) by
            have : n - m = (n - m - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ', ← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]]
          gcongr
      have h2m_le : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpn := hMp n
      have hcomb : (2 : ℝ) ^ m * ‖p n‖ * ((r_nn : ℝ) / 25) ^ n ≤
          M * ((2 / 5 : ℝ) * (1 / 5 : ℝ)) ^ n := by
        calc _ ≤ (2 : ℝ) ^ n * (M / (r_nn : ℝ) ^ n) * ((r_nn : ℝ) / 25) ^ n := by gcongr
          _ = M * ((2 / 5 : ℝ) * (1 / 5 : ℝ)) ^ n := by
              rw [show (2 / 5 : ℝ) * (1 / 5 : ℝ) = 2 / 25 by norm_num, div_pow, div_pow]
              field_simp [hrR.ne']
      exact ⟨(mul_le_mul_of_nonneg_right (hAnorm ⟨n, α⟩) (pow_nonneg hδ_pos.le _)).trans <|
          (mul_le_mul_of_nonneg_left hδP
            (mul_nonneg (pow_nonneg zero_le_two _) (norm_nonneg _))).trans hcomb,
        (mul_le_mul_of_nonneg_right (hBnorm ⟨n, α⟩) (pow_nonneg hδ_pos.le _)).trans <|
          (mul_le_mul_of_nonneg_left hδQ
            (mul_nonneg (pow_nonneg zero_le_two _) (norm_nonneg _))).trans <| by
            calc _ = δ_real⁻¹ * ((2 : ℝ) ^ m * ‖p n‖ * ((r_nn : ℝ) / 25) ^ n) := by ring
              _ ≤ δ_real⁻¹ * (M * ((2 / 5 : ℝ) * (1 / 5 : ℝ)) ^ n) :=
                  mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hδ_pos.le)
              _ = M * δ_real⁻¹ * ((2 / 5 : ℝ) * (1 / 5 : ℝ)) ^ n := by ring⟩
    · obtain ⟨hA0, hB0⟩ := hzero ⟨n, α⟩ hch
      simp only [hA0, hB0, norm_zero, zero_mul]
      exact ⟨by positivity, by positivity⟩
  have hsum_dom : ∀ c : ℝ, 0 ≤ c →
      Summable fun idx : Σ n : ℕ, Fin n → Option (Fin 4) ↦
        c * ((2 / 5 : ℝ) * (1 / 5 : ℝ)) ^ idx.1 := fun c hc ↦ by
    refine (summable_sigma_of_nonneg fun _ ↦ by positivity).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have htsum : ∀ n : ℕ, (∑' _ : Fin n → Option (Fin 4),
        c * ((2 / 5 : ℝ) * (1 / 5 : ℝ)) ^ n) = c * (2 / 5 : ℝ) ^ n := fun n ↦ by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_option,
        Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add,
        Nat.cast_ofNat, Nat.cast_one, mul_pow]
      have : (5 : ℝ) ^ n * (1 / 5 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      calc _ = c * (2 / 5 : ℝ) ^ n * ((5 : ℝ) ^ n * (1 / 5 : ℝ) ^ n) := by ring
        _ = c * (2 / 5 : ℝ) ^ n := by rw [this, mul_one]
    simp_rw [htsum]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left c
  have hsum_A_idx : Summable fun idx : Σ n : ℕ, Fin n → Option (Fin 4) ↦
      ‖A idx‖ * δ_real ^ (dP idx) :=
    (hsum_dom M hM_pos.le).of_nonneg_of_le (fun _ ↦ by positivity) fun idx ↦ (hpow_bound idx).1
  have hsum_B_idx : Summable fun idx : Σ n : ℕ, Fin n → Option (Fin 4) ↦
      ‖B idx‖ * δ_real ^ (dQ idx) :=
    (hsum_dom (M * δ_real⁻¹) (by positivity)).of_nonneg_of_le (fun _ ↦ by positivity)
      fun idx ↦ (hpow_bound idx).2
  have hsum_prod : ∀ (d : (Σ n : ℕ, Fin n → Option (Fin 4)) → ℕ)
      (C : ∀ idx, ContinuousMultilinearMap ℝ
        (fun _ : Fin (d idx) ↦ EuclideanSpace ℝ (Fin 3) × Y) ℂ),
      Summable (fun idx ↦ ‖C idx‖ * δ_real ^ (d idx)) →
      Summable fun ki : ℕ × (Σ n : ℕ, Fin n → Option (Fin 4)) ↦
        ‖(if h : ki.1 = d ki.2 then h ▸ C ki.2 else (0 : ContinuousMultilinearMap ℝ
          (fun _ : Fin ki.1 ↦ EuclideanSpace ℝ (Fin 3) × Y) ℂ))‖ * (δ : ℝ) ^ ki.1 := fun d C hC ↦ by
    let j : (Σ n : ℕ, Fin n → Option (Fin 4)) → ℕ × (Σ n : ℕ, Fin n → Option (Fin 4)) :=
      fun idx ↦ (d idx, idx)
    have hj : Function.Injective j := fun _ _ h ↦ (Prod.mk.inj h).2
    refine (hj.summable_iff fun ki hki ↦ ?_).mp ?_
    · have hne : ki.1 ≠ d ki.2 := fun h ↦ hki ⟨ki.2, Prod.ext h.symm rfl⟩; simp [hne]
    · have hδ_coe : (δ : ℝ) = δ_real := rfl
      simpa only [Function.comp_def, j, ↓reduceDIte, hδ_coe] using hC
  let ξ : EuclideanSpace ℝ (Fin 3) × Y → ℂ :=
    fun q ↦ ∑' idx : Σ n : ℕ, Fin n → Option (Fin 4), A idx (fun _ ↦ q - (0, y₀))
  let η : EuclideanSpace ℝ (Fin 3) × Y → ℂ :=
    fun q ↦ ∑' idx : Σ n : ℕ, Fin n → Option (Fin 4), B idx (fun _ ↦ q - (0, y₀))
  have hξ_fps := TauCeti.hasFPowerSeriesOnBall_tsum hδ_nn_pos
    (fun idx ↦ hasFPowerSeriesOnBall_single (A idx) (0, y₀) hδ_nn_pos) (hsum_prod dP A hsum_A_idx)
  have hη_fps := TauCeti.hasFPowerSeriesOnBall_tsum hδ_nn_pos
    (fun idx ↦ hasFPowerSeriesOnBall_single (B idx) (0, y₀) hδ_nn_pos) (hsum_prod dQ B hsum_B_idx)
  refine ⟨ξ, η, hξ_fps.analyticAt, hη_fps.analyticAt, ?_⟩
  let ε : ℝ := min (r_nn : ℝ) (min (Real.sqrt δ_real) δ_real)
  refine Metric.eventually_nhds_iff.mpr ⟨ε, by positivity, fun q hq ↦ ?_⟩
  have hq_norm : ‖q - (0, y₀)‖ < ε := by simpa [dist_eq_norm] using hq
  have hq1 : ‖q.1‖ < ε := by simpa using (norm_fst_le (q - (0, y₀))).trans_lt hq_norm
  have hq2 : ‖q.2 - y₀‖ < ε := by simpa using (norm_snd_le (q - (0, y₀))).trans_lt hq_norm
  have hq1_r : ‖q.1‖ < (r_nn : ℝ) := hq1.trans_le (min_le_left _ _)
  have hq2_r : ‖q.2 - y₀‖ < (r_nn : ℝ) := hq2.trans_le (min_le_left _ _)
  have hq1_sq : ‖q.1‖ ^ 2 < δ_real := by
    have h1 := hq1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    calc ‖q.1‖ ^ 2 < (Real.sqrt δ_real) ^ 2 := by
          nlinarith [norm_nonneg q.1, Real.sqrt_nonneg δ_real]
      _ = δ_real := Real.sq_sqrt hδ_pos.le
  have hq2_δ : ‖q.2 - y₀‖ < δ_real := hq2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hrot_inv : ∀ θ : ℝ, g (ksRot θ q.1, q.2) = g q := fun θ ↦
    hinv_ball (by rw [dist_eq_norm]; exact (hq_norm.trans_le (min_le_left _ _)).trans hr_lt_ρ₁) θ
  have hrot_sum : ∀ θ : ℝ,
      g (ksRot θ q.1, q.2) = ∑' n : ℕ, p n (fun _ ↦ (ksRot θ q.1, q.2 - y₀)) := fun θ ↦ by
    have hnorm : ‖(ksRot θ q.1, q.2 - y₀)‖ < (r_nn : ℝ) := by
      rw [Prod.norm_def, norm_ksRot]; exact max_lt hq1_r hq2_r
    have hmem : (ksRot θ q.1, q.2 - y₀) ∈ Metric.eball (0 : EuclideanSpace ℝ (Fin 4) × Y) r₀ := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact ((ENNReal.ofReal_lt_ofReal_iff hrR).mpr hnorm).trans_le (by
        simpa [ENNReal.ofReal_coe_nnreal] using hr_lt_r₀.le)
    simpa [Prod.mk_add_mk, zero_add, add_sub_cancel] using (hp.hasSum hmem).tsum_eq.symm
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have hμ : μ.real Set.univ = 2 * Real.pi := by
    simp [μ, Measure.real, Real.volume_Ioc, Real.pi_pos.le]
  have hF_int : ∀ n : ℕ, Integrable (fun θ : ℝ ↦ p n (fun _ ↦ (ksRot θ q.1, q.2 - y₀))) μ :=
    fun n ↦ ((p n).cont.comp <| continuous_pi fun _ ↦
      (continuous_ksRot_left q.1).prodMk continuous_const).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  set ρq : ℝ := max ‖q.1‖ ‖q.2 - y₀‖
  have hF_sum : Summable fun n : ℕ ↦ ∫ θ, ‖p n (fun _ ↦ (ksRot θ q.1, q.2 - y₀))‖ ∂μ := by
    have hgeom : Summable fun n : ℕ ↦ (2 * Real.pi) * (M * (ρq / (r_nn : ℝ)) ^ n) :=
      ((summable_geometric_of_lt_one (by positivity)
        ((div_lt_one hrR).mpr (max_lt hq1_r hq2_r))).mul_left ((2 * Real.pi) * M)).congr
        fun _ ↦ by ring
    refine hgeom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc ∫ θ, ‖p n (fun _ ↦ (ksRot θ q.1, q.2 - y₀))‖ ∂μ
        ≤ ∫ _θ, (M * (ρq / (r_nn : ℝ)) ^ n) ∂μ :=
          integral_mono (hF_int n).norm (integrable_const _) fun θ ↦ by
            refine ((p n).le_opNorm _).trans ?_
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              show ‖(ksRot θ q.1, q.2 - y₀)‖ = ρq by simp [Prod.norm_def, ρq]]
            calc _ ≤ (M / (r_nn : ℝ) ^ n) * ρq ^ n :=
                  mul_le_mul_of_nonneg_right (hMp n) (by positivity)
              _ = M * (ρq / (r_nn : ℝ)) ^ n := by rw [div_pow]; ring
      _ = (2 * Real.pi) * (M * (ρq / (r_nn : ℝ)) ^ n) := by
          rw [integral_const, hμ, smul_eq_mul]
  have havg : (2 * Real.pi : ℂ) * g q =
      ∑' n : ℕ, ∫ θ, p n (fun _ ↦ (ksRot θ q.1, q.2 - y₀)) ∂μ := by
    have hlhs : ∫ _θ, g q ∂μ = (2 * Real.pi : ℂ) * g q := by
      rw [integral_const, hμ, Complex.real_smul]; push_cast; rfl
    rw [← hlhs, integral_tsum_of_summable_integral_norm hF_int hF_sum]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by dsimp only; rw [← hrot_sum θ, hrot_inv θ])
  have hterm_int : ∀ n : ℕ,
      ∫ θ, p n (fun _ ↦ (ksRot θ q.1, q.2 - y₀)) ∂μ =
        (2 * Real.pi : ℂ) * ∑ α : Fin n → Option (Fin 4),
          (A ⟨n, α⟩ (fun _ ↦ (ksMap q.1, q.2 - y₀)) +
            (‖q.1‖ ^ 2 : ℂ) * B ⟨n, α⟩ (fun _ ↦ (ksMap q.1, q.2 - y₀))) := fun n ↦ by
    simp_rw [hp_expand n _ (q.2 - y₀)]
    have h_int : ∀ α : Fin n → Option (Fin 4), Integrable (fun θ : ℝ ↦
        (∏ k : {k : Fin n // (α k).isSome}, ksW ((α k.1).get k.2) (ksRot θ q.1)) *
          mkT n α (fun _ ↦ q.2 - y₀)) μ := fun α ↦ by
      have hcont_α : Continuous fun θ : ℝ ↦
          (∏ k : {k : Fin n // (α k).isSome}, ksW ((α k.1).get k.2) (ksRot θ q.1)) *
            mkT n α (fun _ ↦ q.2 - y₀) := by
        have := continuous_ksRot_left q.1
        fun_prop
      exact hcont_α.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [integral_finsetSum _ fun α _ ↦ h_int α, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hphase : ∀ θ : ℝ,
        (∏ k : {k : Fin n // (α k).isSome}, ksW ((α k.1).get k.2) (ksRot θ q.1)) *
            mkT n α (fun _ ↦ q.2 - y₀) =
          Complex.exp ((charge α : ℂ) * θ * Complex.I) *
            ((∏ k : {k : Fin n // (α k).isSome}, ksW ((α k.1).get k.2) q.1) *
              mkT n α (fun _ ↦ q.2 - y₀)) := fun θ ↦ by
      simp_rw [ksW_ksRot, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_mul]
      push_cast [charge]; ring
    simp_rw [hphase]; rw [integral_mul_const]
    have hint_eq : ∫ θ, Complex.exp ((charge α : ℂ) * θ * Complex.I) ∂μ =
        if charge α = 0 then (2 * Real.pi : ℂ) else 0 := by
      rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact integral_exp_int_mul_I (charge α)
    rw [hint_eq]
    by_cases hch : charge α = 0
    · simp only [hch, ↓reduceIte, hval ⟨n, α⟩ hch]
    · obtain ⟨hA0, hB0⟩ := hzero ⟨n, α⟩ hch; simp [hch, hA0, hB0]
  simp_rw [hterm_int, tsum_mul_left] at havg
  have hgq := mul_left_cancel₀
    (show (2 * Real.pi : ℂ) ≠ 0 by exact_mod_cast (mul_pos (by norm_num) Real.pi_pos).ne') havg
  have hqR_norm : ‖(ksMap q.1, q.2 - y₀)‖ ≤ δ_real := by
    rw [Prod.norm_def, norm_ksMap]; exact max_le hq1_sq.le hq2_δ.le
  have hsum_A_pt : Summable fun idx : Σ n : ℕ, Fin n → Option (Fin 4) ↦
      A idx (fun _ ↦ (ksMap q.1, q.2 - y₀)) :=
    Summable.of_norm (hsum_A_idx.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun idx ↦
      ((A idx).le_opNorm _).trans <| by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqR_norm _)
          (norm_nonneg _))
  have hsum_B_pt : Summable fun idx : Σ n : ℕ, Fin n → Option (Fin 4) ↦
      B idx (fun _ ↦ (ksMap q.1, q.2 - y₀)) :=
    Summable.of_norm (hsum_B_idx.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun idx ↦
      ((B idx).le_opNorm _).trans <| by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqR_norm _)
          (norm_nonneg _))
  rw [hgq, show ∑' n : ℕ, ∑ α : Fin n → Option (Fin 4),
        (A ⟨n, α⟩ (fun _ ↦ (ksMap q.1, q.2 - y₀)) +
          (‖q.1‖ ^ 2 : ℂ) * B ⟨n, α⟩ (fun _ ↦ (ksMap q.1, q.2 - y₀))) =
      ∑' idx : Σ n : ℕ, Fin n → Option (Fin 4),
        (A idx (fun _ ↦ (ksMap q.1, q.2 - y₀)) +
          (‖q.1‖ ^ 2 : ℂ) * B idx (fun _ ↦ (ksMap q.1, q.2 - y₀))) by
    rw [(hsum_A_pt.add (hsum_B_pt.mul_left _)).tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    congr 1; funext n; exact (tsum_fintype _).symm,
    hsum_A_pt.tsum_add (hsum_B_pt.mul_left _), tsum_mul_left]
  simp only [ξ, η, Prod.mk_sub_mk, sub_zero]

end S1Descent

end CoulombEigenfunction
