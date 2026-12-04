/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.GelfandCasimirOsborne
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euler Integration by Parts and Bernstein Multi-Variable Mellin Meromorphic Continuation

1. **One-variable Euler integration by parts on `(0, ∞)`**: for `B`-Euler–Mellin admissible test
   functions `f : ℝ → ℂ` and `B < z.re`, `∫_{(0, ∞)} (P(θ) f)(y) y^{z - 1} dy = P(-z) ∫_{(0, ∞)}
   f(y) y^{z - 1} dy`.
2. **Coordinate-matched Bernstein shift continuation (`∀ m : ℕ`)**: for any coordinate-matched
   Bernstein shift subspace `E` on `(0, ∞)^m` (including subspaces arising from `𝔤𝔩`-Cartan
   intertwiners via `GelfandCasimirOsborne`), every Mellin slice `mellinSlice α β f` (`f ∈ E`)
   admits `K`-step polynomial denominators `Q_K ≠ 0` independent of `f` and holomorphic numerators
   `N_K(f, ·)` on `{M₀ - K / max_j α_j < s.re}`, continuing meromorphically to all of `ℂ`.

## Main declarations

- `eulerOp`, `eulerOp_apply`, `eulerPolyOp`, `eulerPolyOp_apply`, `posOrthant`, `posOrthant_def`,
  `eulerPartialOp`, `eulerPartialOp_apply`, `eulerPartialPolyOp`, `eulerPartialPolyOp_apply`,
  `orthantMellin`, `orthantMellin_apply`, `mellinSlice`, `mellinSlice_apply`,
  `exists_bernstein_mellin_numerator`, `exists_meromorphic_mellinSlice_continuation`.
-/

public section

namespace PaperLib


namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CapelliMellin

open Filter MeasureTheory Set
open scoped Topology

/-! ### Section 1: One-Variable Euler Operator and Mellin Integration by Parts -/

section OneVariableEulerMellin

/-- The one-variable Euler differential operator `θ f(y) = y f'(y)` on `ℝ → ℂ`. -/
@[expose] noncomputable def eulerOp (f : ℝ → ℂ) (y : ℝ) : ℂ := (y : ℂ) * deriv f y

@[simp] theorem eulerOp_apply (f : ℝ → ℂ) (y : ℝ) : eulerOp f y = (y : ℂ) * deriv f y := rfl

/-- Polynomial differential operator `P(θ) f(y) = ∑_{k=0}^{\deg P} P_k (θ^{[k]} f)(y)`. -/
@[expose] noncomputable def eulerPolyOp (P : Polynomial ℂ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (eulerOp^[k] f) y

/-- Pointwise evaluation formula for `eulerPolyOp`. -/
theorem eulerPolyOp_apply (P : Polynomial ℂ) (f : ℝ → ℂ) (y : ℝ) :
    eulerPolyOp P f y = ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (eulerOp^[k] f) y := rfl

/-- Moderate growth at `0⁺`, rapid decay at `+∞`, and `C¹` regularity on `(0, ∞)`. -/
@[expose] def IsEulerMellinAdmissible (B : ℝ) (f : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 1 f (Ioi 0) ∧
  (∃ C : ℝ, ∀ y ∈ Ioc (0 : ℝ) 1, ‖f y‖ ≤ C * y ^ (-B) ∧ ‖deriv f y‖ ≤ C * y ^ (-B - 1)) ∧
  (∀ M : ℕ, ∃ C_M : ℝ, ∀ y : ℝ, 1 ≤ y →
    ‖f y‖ ≤ C_M * y ^ (-(M : ℝ)) ∧ ‖deriv f y‖ ≤ C_M * y ^ (-(M : ℝ)))

private theorem integrableOn_Ioi_of_rpow_bounds {B₀ C₀ : ℝ} {g : ℝ → ℂ}
    (hg_cont : ContinuousOn g (Ioi 0)) (hg_zero : ∀ y ∈ Ioc (0 : ℝ) 1, ‖g y‖ ≤ C₀ * y ^ (-B₀))
    (hg_top : ∀ M : ℕ, ∃ C_M : ℝ, ∀ y : ℝ, 1 ≤ y → ‖g y‖ ≤ C_M * y ^ (-(M : ℝ)))
    {w : ℂ} (hw : B₀ < w.re + 1) : IntegrableOn (fun y : ℝ ↦ g y * (y : ℂ) ^ w) (Ioi 0) := by
  let M : ℕ := Nat.floor (max (w.re + 1) 0) + 2
  obtain ⟨C₁, hC₁⟩ := hg_top M
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    integrableOn_union]
  have hmeas : ContinuousOn (fun y : ℝ ↦ g y * (y : ℂ) ^ w) (Ioi 0) :=
    hg_cont.mul (continuousOn_of_forall_continuousAt fun y hy ↦
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hy)))
  refine ⟨Integrable.mono' (g := fun y : ℝ ↦ max C₀ 0 * y ^ (w.re - B₀)) ?_
    ((hmeas.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_,
    Integrable.mono' (g := fun y : ℝ ↦ max C₁ 0 * y ^ (w.re - (M : ℝ))) ?_
    ((hmeas.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_⟩
  · rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ ?_
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy.1, sub_eq_add_neg, Real.rpow_add hy.1,
      mul_comm (y ^ w.re), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hg_zero y hy).trans (mul_le_mul_of_nonneg_right
      (le_max_left C₀ 0) (Real.rpow_nonneg hy.1.le _))) (Real.rpow_nonneg hy.1.le _)
  · have hfl := (le_max_left (w.re + 1) 0).trans_lt (Nat.lt_floor_add_one _)
    exact (integrableOn_Ioi_rpow_of_lt (by
      push_cast [M]
      linarith) zero_lt_one).const_mul _
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun y hy ↦ ?_
    have hy_pos : 0 < y := zero_lt_one.trans hy
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, sub_eq_add_neg, Real.rpow_add hy_pos,
      mul_comm (y ^ w.re), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hC₁ y hy.le).trans (mul_le_mul_of_nonneg_right
      (le_max_left C₁ 0) (Real.rpow_nonneg hy_pos.le _))) (Real.rpow_nonneg hy_pos.le _)

/-- **One-Variable Euler Integration-by-Parts Identity on `(0, ∞)`.** -/
theorem integral_Ioi_eulerOp_mul_cpow {B C : ℝ} {f : ℝ → ℂ} (hf_diff : ContDiffOn ℝ 1 f (Ioi 0))
    (hf_zero : ∀ y ∈ Ioc (0 : ℝ) 1, ‖f y‖ ≤ C * y ^ (-B) ∧ ‖deriv f y‖ ≤ C * y ^ (-B - 1))
    (hf_top : ∀ M : ℕ, ∃ C_M : ℝ, ∀ y : ℝ, 1 ≤ y →
      ‖f y‖ ≤ C_M * y ^ (-(M : ℝ)) ∧ ‖deriv f y‖ ≤ C_M * y ^ (-(M : ℝ)))
    {z : ℂ} (hz : B < z.re) :
    ∫ y : ℝ in Ioi 0, ((y : ℂ) * deriv f y) * (y : ℂ) ^ (z - 1) =
      (-z) * ∫ y : ℝ in Ioi 0, f y * (y : ℂ) ^ (z - 1) := by
  let u : ℝ → ℂ := fun y ↦ (y : ℂ) ^ z
  let u' : ℝ → ℂ := fun y ↦ z * (y : ℂ) ^ (z - 1)
  have hu : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt u (u' y) y := fun y hy ↦ by
    simpa [u, u', mul_comm] using (HasDerivAt.cpow_const (c := z) (hasDerivAt_id (y : ℂ))
      (Complex.ofReal_mem_slitPlane.mpr hy)).comp_ofReal
  have hv : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt f (deriv f y) y := fun y hy ↦
    ((hf_diff.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hy)).hasDerivAt
  have hf_top1 := fun M ↦ Exists.imp (fun _ hM y hy ↦ (hM y hy).1) (hf_top M)
  have huv' := (integrableOn_congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi).mp
    (integrableOn_Ioi_of_rpow_bounds (B₀ := B + 1)
      (hf_diff.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl)
      (fun y hy ↦ by simpa [sub_eq_add_neg, add_comm, neg_add_rev] using (hf_zero y hy).2)
      (fun M ↦ Exists.imp (fun _ hM y hy ↦ (hM y hy).2) (hf_top M)) (w := z) (by linarith))
  have hre_z1 : B < (z - 1).re + 1 := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hu'v : IntegrableOn (fun y ↦ u' y * f y) (Ioi 0) :=
    (integrableOn_congr_fun (fun _ _ ↦ by
      dsimp [u']
      ring) measurableSet_Ioi).mp
      ((integrableOn_Ioi_of_rpow_bounds hf_diff.continuousOn (fun y hy ↦ (hf_zero y hy).1)
        hf_top1 hre_z1).const_mul z)
  have h_zero : Tendsto (u * f) (𝓝[>] 0) (𝓝 0) := by
    have hc0 := (Real.continuousAt_rpow_const 0 (z.re - B) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at hc0
    refine squeeze_zero_norm' ?_
      (by simpa [mul_zero] using (hc0.mono_left nhdsWithin_le_nhds).const_mul (max C 0))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with y hy
    simp only [Pi.mul_apply, u, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy.1]
    rw [sub_eq_add_neg, Real.rpow_add hy.1, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hf_zero y hy).1.trans (mul_le_mul_of_nonneg_right
      (le_max_left C 0) (Real.rpow_nonneg hy.1.le _))) (Real.rpow_nonneg hy.1.le _)
  have h_infty : Tendsto (u * f) atTop (𝓝 0) := by
    let M : ℕ := Nat.floor (max z.re 0) + 1
    obtain ⟨C_M, hC_M⟩ := hf_top1 M
    have hexp_pos : 0 < (M : ℝ) - z.re := by
      have hfl := (le_max_left z.re 0).trans_lt (Nat.lt_floor_add_one _)
      push_cast [M]
      linarith
    refine squeeze_zero_norm' ?_
      (by simpa [mul_zero] using (tendsto_rpow_neg_atTop hexp_pos).const_mul (max C_M 0))
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy
    simp only [Pi.mul_apply, u, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
    rw [sub_eq_add_neg, Real.rpow_add hy_pos, ← mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((hC_M y hy).trans (mul_le_mul_of_nonneg_right
      (le_max_left C_M 0) (Real.rpow_nonneg hy_pos.le _))) (Real.rpow_nonneg hy_pos.le _)
  have hlhs : (∫ y : ℝ in Ioi 0, ((y : ℂ) * deriv f y) * (y : ℂ) ^ (z - 1)) =
      ∫ y : ℝ in Ioi 0, u y * deriv f y :=
    setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      have hpow : (y : ℂ) ^ (1 : ℂ) * (y : ℂ) ^ (z - 1) = (y : ℂ) ^ z := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt hy))]
        congr 1
        ring
      rw [Complex.cpow_one] at hpow
      dsimp [u]
      rw [mul_right_comm, hpow]
  have hrhs : (∫ y : ℝ in Ioi 0, u' y * f y) = z * ∫ y : ℝ in Ioi 0, f y * (y : ℂ) ^ (z - 1) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hlhs, integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty, sub_zero,
    zero_sub, hrhs, neg_mul]

/-- **Polynomial Euler Operator Mellin Identity on `(0, ∞)`.** -/
theorem integral_Ioi_eulerPolyOp_mul_cpow {B : ℝ} {f : ℝ → ℂ} (P : Polynomial ℂ)
    (hf : ∀ k : ℕ, k ≤ P.natDegree → IsEulerMellinAdmissible B (eulerOp^[k] f))
    {z : ℂ} (hz : B < z.re) :
    ∫ y : ℝ in Ioi 0, eulerPolyOp P f y * (y : ℂ) ^ (z - 1) =
      P.eval (-z) * ∫ y : ℝ in Ioi 0, f y * (y : ℂ) ^ (z - 1) := by
  have hiter : ∀ k : ℕ, k ≤ P.natDegree → ∫ y : ℝ in Ioi 0, (eulerOp^[k] f) y * (y : ℂ) ^ (z - 1) =
      (-z) ^ k * ∫ y : ℝ in Ioi 0, f y * (y : ℂ) ^ (z - 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ihk =>
        intro hk
        simp_rw [Function.iterate_succ_apply', eulerOp_apply]
        rcases hf k (Nat.le_of_succ_le hk) with ⟨hd, ⟨C₀, hC₀⟩, htop⟩
        rw [integral_Ioi_eulerOp_mul_cpow hd hC₀ htop hz, ihk (Nat.le_of_succ_le hk),
          pow_succ', mul_assoc]
  have hre_z1 : B < (z - 1).re + 1 := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  have hint_k : ∀ k ∈ Finset.range (P.natDegree + 1),
      Integrable (fun y : ℝ ↦ P.coeff k * ((eulerOp^[k] f) y * (y : ℂ) ^ (z - 1)))
        (volume.restrict (Ioi 0)) := fun k hk ↦ by
    rcases hf k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with ⟨hd, ⟨C₀, hC₀⟩, htop⟩
    exact (integrableOn_Ioi_of_rpow_bounds hd.continuousOn (fun y hy ↦ (hC₀ y hy).1)
      (fun M ↦ Exists.imp (fun _ hM y hy ↦ (hM y hy).1) (htop M)) hre_z1).const_mul (P.coeff k)
  rw [show (fun y : ℝ ↦ eulerPolyOp P f y * (y : ℂ) ^ (z - 1)) = fun y : ℝ ↦
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ((eulerOp^[k] f) y * (y : ℂ) ^ (z - 1))
      from funext fun y ↦ by
        rw [eulerPolyOp, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _,
    integral_finsetSum (Finset.range (P.natDegree + 1)) hint_k]
  simp_rw [integral_const_mul]
  rw [show ∑ k ∈ Finset.range (P.natDegree + 1),
      P.coeff k * ∫ y : ℝ in Ioi 0, (eulerOp^[k] f) y * (y : ℂ) ^ (z - 1) =
    ∑ k ∈ Finset.range (P.natDegree + 1),
      (P.coeff k * (-z) ^ k) * ∫ y : ℝ in Ioi 0, f y * (y : ℂ) ^ (z - 1) from
      Finset.sum_congr rfl fun k hk ↦ by
        rw [hiter k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), ← mul_assoc],
    ← Finset.sum_mul, Polynomial.eval_eq_sum_range]

end OneVariableEulerMellin

/-! ### Section 2: Bernstein Multi-Variable Mellin Shift and Global Meromorphic Continuation -/

section BernsteinMultiVariableMellin

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The open positive orthant `(0, ∞)^m = {y : Fin m → ℝ | ∀ j, 0 < y j}`. -/
@[expose] def posOrthant (m : ℕ) : Set (Fin m → ℝ) := {y : Fin m → ℝ | ∀ j : Fin m, 0 < y j}

/-- Definitional set formula for `posOrthant m`. -/
theorem posOrthant_def (m : ℕ) :
    posOrthant m = {y : Fin m → ℝ | ∀ j : Fin m, 0 < y j} := rfl

theorem posOrthant_eq_univ_pi (m : ℕ) :
    posOrthant m = univ.pi fun _ : Fin m ↦ Ioi (0 : ℝ) := Set.ext fun _ ↦ by simp [posOrthant]

/-- Partial Euler operator `θ_j f(y) = y_j ∂_{y_j} f(y)` along coordinate `j : Fin m`. -/
@[expose] noncomputable def eulerPartialOp {m : ℕ} (j : Fin m) (f : (Fin m → ℝ) → ℂ)
    (y : Fin m → ℝ) : ℂ := eulerOp (fun t : ℝ ↦ f (Function.update y j t)) (y j)

/-- Pointwise evaluation formula for `eulerPartialOp`. -/
theorem eulerPartialOp_apply {m : ℕ} (j : Fin m) (f : (Fin m → ℝ) → ℂ) (y : Fin m → ℝ) :
    eulerPartialOp j f y = eulerOp (fun t : ℝ ↦ f (Function.update y j t)) (y j) := rfl

/-- Polynomial partial Euler operator `P(θ_j) f(y)` along coordinate `j : Fin m`. -/
@[expose] noncomputable def eulerPartialPolyOp {m : ℕ} (j : Fin m) (P : Polynomial ℂ)
    (f : (Fin m → ℝ) → ℂ) (y : Fin m → ℝ) : ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ((eulerPartialOp j)^[k] f) y

/-- Pointwise evaluation formula for `eulerPartialPolyOp`. -/
theorem eulerPartialPolyOp_apply {m : ℕ} (j : Fin m) (P : Polynomial ℂ)
    (f : (Fin m → ℝ) → ℂ) (y : Fin m → ℝ) :
    eulerPartialPolyOp j P f y =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ((eulerPartialOp j)^[k] f) y := rfl

theorem eulerPartialOp_iter_update {m : ℕ} (j : Fin m) (f : (Fin m → ℝ) → ℂ)
    (y : Fin m → ℝ) : ∀ (k : ℕ) (t : ℝ), ((eulerPartialOp j)^[k] f) (Function.update y j t) =
      (eulerOp^[k] fun s : ℝ ↦ f (Function.update y j s)) t
  | 0, _ => rfl
  | k + 1, t => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eulerPartialOp,
        Function.update_self]
      exact congrArg (fun g ↦ eulerOp g t) (funext fun s ↦ by
        rw [Function.update_idem, eulerPartialOp_iter_update j f y k s])

/-- Multi-variable smooth moderate-growth rapid-decay regularity on `(0, ∞)^m` with exponent `B`. -/
@[expose] def IsOrthantMellinSmooth {m : ℕ} (B : ℝ) (f : (Fin m → ℝ) → ℂ) : Prop :=
  ContinuousOn f (posOrthant m) ∧
  (∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ posOrthant m,
    ‖f y‖ ≤ C * ∏ i : Fin m, (y i) ^ (-B) * (1 + y i) ^ (-(M : ℝ))) ∧
  (∀ (j : Fin m) (k : ℕ), ContinuousOn ((eulerPartialOp j)^[k] f) (posOrthant m)) ∧
  (∀ (j : Fin m) (k : ℕ), ∀ y ∈ posOrthant m,
    ContDiffOn ℝ 1 (fun t : ℝ ↦ ((eulerPartialOp j)^[k] f) (Function.update y j t)) (Ioi 0)) ∧
  (∀ (j : Fin m) (k : ℕ) (M : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ posOrthant m,
    ‖((eulerPartialOp j)^[k] f) y‖ ≤ C * ∏ i : Fin m, (y i) ^ (-B) * (1 + y i) ^ (-(M : ℝ)))

/-- Coordinate-matched Bernstein shift subspace predicate on `(0, ∞)^m`. -/
@[expose] def IsBernsteinShiftSubspace {m : ℕ} (B : ℝ) (P : Fin m → Polynomial ℂ)
    (E : Submodule ℂ ((Fin m → ℝ) → ℂ)) : Prop :=
  (∀ j : Fin m, (P j).Monic) ∧ (∀ f ∈ E, IsOrthantMellinSmooth B f) ∧
  (∀ r : Fin m, ∀ f ∈ E, (fun y : Fin m → ℝ ↦ (y r : ℂ) * f y) ∈ E) ∧
  (∀ f ∈ E, ∀ j : Fin m, ∃ g ∈ E, ∀ y ∈ posOrthant m,
    eulerPartialPolyOp j (P j) f y = (y j : ℂ) * g y)

theorem isBernsteinShiftSubspace_of_finset_sum {m : ℕ} {B : ℝ} {P : Fin m → Polynomial ℂ}
    {E : Submodule ℂ ((Fin m → ℝ) → ℂ)} (hmonic : ∀ j : Fin m, (P j).Monic)
    (hsmooth : ∀ f ∈ E, IsOrthantMellinSmooth B f)
    (hmul : ∀ r : Fin m, ∀ f ∈ E, (fun y : Fin m → ℝ ↦ (y r : ℂ) * f y) ∈ E) {ι : Type*}
    (hsum : ∀ f ∈ E, ∀ j : Fin m, ∃ (s : Finset ι) (g : ι → (Fin m → ℝ) → ℂ),
      (∀ i ∈ s, g i ∈ E) ∧
      ∀ y ∈ posOrthant m, eulerPartialPolyOp j (P j) f y = ∑ i ∈ s, (y j : ℂ) * g i y) :
    IsBernsteinShiftSubspace B P E :=
  ⟨hmonic, hsmooth, hmul, fun f hf j ↦
    let ⟨s, g, hg_mem, hg_eq⟩ := hsum f hf j
    ⟨∑ i ∈ s, g i, E.sum_mem hg_mem, fun y hy ↦ by
      rw [hg_eq y hy, Finset.sum_apply, Finset.mul_sum]⟩⟩

/-- **Capelli–Cartan Intertwiner Criterion for Coordinate-Matched Bernstein Shift Subspaces.** -/
theorem exists_bernsteinShiftSubspace_of_cartan_intertwiners {m : ℕ} {B : ℝ}
    {E : Submodule ℂ ((Fin m → ℝ) → ℂ)}
    (hsmooth : ∀ f ∈ E, IsOrthantMellinSmooth B f)
    (hmul : ∀ r : Fin m, ∀ f ∈ E, (fun y : Fin m → ℝ ↦ (y r : ℂ) * f y) ∈ E)
    {rk : Fin m → ℕ} {W : Fin m → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    [∀ j, Module (UniversalEnvelopingAlgebra ℂ (Matrix (Fin (rk j)) (Fin (rk j)) ℂ)) (W j)]
    [∀ j, IsScalarTower ℂ
      (UniversalEnvelopingAlgebra ℂ (Matrix (Fin (rk j)) (Fin (rk j)) ℂ)) (W j)]
    {χ : Fin m → ℕ → ℂ}
    (hcas : ∀ (j : Fin m) (k : ℕ), 1 ≤ k → k ≤ rk j → ∀ w : W j,
      gelfandCasimir (rk j) k • w = χ j k • w)
    (V₀ : ∀ j : Fin m, Submodule ℂ (W j)) [∀ j, FiniteDimensional ℂ (V₀ j)]
    (hK : ∀ (j : Fin m), ∀ K ∈ glOrthogCompact (rk j), ∀ v ∈ V₀ j,
      UniversalEnvelopingAlgebra.ι ℂ K • v ∈ V₀ j)
    {D : ∀ j : Fin m, Matrix (Fin (rk j)) (Fin (rk j)) ℂ}
    (hD : ∀ j : Fin m, D j ∈ glDiagCartan (rk j))
    (Φ : ∀ j : Fin m, W j →ₗ[ℂ] ((Fin m → ℝ) → ℂ))
    (hsurj : ∀ f ∈ E, ∀ j : Fin m, ∃ v ∈ cartanBoxSubspace (rk j) (V₀ j), Φ j v = f)
    (hintertwine : ∀ (j : Fin m) (w : W j),
      Φ j (UniversalEnvelopingAlgebra.ι ℂ (D j) • w) = eulerPartialOp j (Φ j w))
    (hnil : ∀ (j : Fin m), ∀ u ∈ glUpperNilImage (rk j) (W j), ∃ g ∈ E,
      ∀ y ∈ posOrthant m, Φ j u y = (y j : ℂ) * g y) :
    ∃ P : Fin m → Polynomial ℂ,
      (∀ j : Fin m, (P j).natDegree = Module.finrank ℂ (cartanBoxSubspace (rk j) (V₀ j))) ∧
      IsBernsteinShiftSubspace B P E := by
  classical
  choose P hP_monic hP_deg hP_ann using fun j : Fin m ↦
    exists_monic_cartan_aeval_mem_glUpperNilImage (hcas j) (V₀ j) (hK j) (hD j)
  refine ⟨P, hP_deg, hP_monic, hsmooth, hmul, fun f hf j ↦ ?_⟩
  obtain ⟨v, hv, rfl⟩ := hsurj f hf j
  let D_op : Module.End ℂ (W j) := Algebra.lsmul ℂ ℂ (W j)
    (UniversalEnvelopingAlgebra.ι ℂ (D j) :
      UniversalEnvelopingAlgebra ℂ (Matrix (Fin (rk j)) (Fin (rk j)) ℂ))
  have hpow : ∀ (k : ℕ) (w : W j), Φ j ((D_op ^ k) w) = (eulerPartialOp j)^[k] (Φ j w) := by
    intro k
    induction k with
    | zero => exact fun _ ↦ rfl
    | succ k ihk =>
        intro w
        rw [pow_succ', Function.iterate_succ_apply']
        exact (hintertwine j ((D_op ^ k) w)).trans (congrArg (eulerPartialOp j) (ihk w))
  have hpoly : ∀ y : Fin m → ℝ,
      Φ j ((Polynomial.aeval D_op (P j)) v) y = eulerPartialPolyOp j (P j) (Φ j v) y := fun y ↦ by
    conv_lhs => rw [(P j).as_sum_range_C_mul_X_pow]
    simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.sum_apply,
      LinearMap.smul_apply, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hpow]
    rfl
  obtain ⟨g, hg_mem, hg_eq⟩ := hnil j _ (hP_ann j v hv)
  exact ⟨g, hg_mem, fun y hy ↦ (hpoly y).symm.trans (hg_eq y hy)⟩

/-- Multi-variable Mellin integral `∫_{y ∈ (0, ∞)^m} f(y) ∏ j, y_j^{w_j - 1} dy`. -/
@[expose] noncomputable def orthantMellin {m : ℕ} (f : (Fin m → ℝ) → ℂ) (w : Fin m → ℂ) : ℂ :=
  ∫ y in posOrthant m, f y * ∏ j : Fin m, (y j : ℂ) ^ (w j - 1)

/-- Definitional integral formula for `orthantMellin`. -/
theorem orthantMellin_apply {m : ℕ} (f : (Fin m → ℝ) → ℂ) (w : Fin m → ℂ) :
    orthantMellin f w = ∫ y in posOrthant m, f y * ∏ j : Fin m, (y j : ℂ) ^ (w j - 1) := rfl

/-- One-parameter Mellin slice `M(f, s) = ∫_{y ∈ (0, ∞)^m} f(y) ∏ j, y_j^{α_j s + β_j - 1} dy`. -/
@[expose] noncomputable def mellinSlice {m : ℕ} (α : Fin m → ℝ) (β : Fin m → ℂ)
    (f : (Fin m → ℝ) → ℂ) (s : ℂ) : ℂ := orthantMellin f fun j ↦ (α j : ℂ) * s + β j

/-- Definitional evaluation formula for `mellinSlice`. -/
theorem mellinSlice_apply {m : ℕ} (α : Fin m → ℝ) (β : Fin m → ℂ)
    (f : (Fin m → ℝ) → ℂ) (s : ℂ) :
    mellinSlice α β f s = orthantMellin f fun j ↦ (α j : ℂ) * s + β j := rfl

/-- Initial half-plane abscissa `M₀ = max_j ((B - (β j).re) / α j)` (`B` when `m = 0`). -/
@[expose] noncomputable def mellinThreshold {m : ℕ} (B : ℝ) (α : Fin m → ℝ)
    (β : Fin m → ℂ) : ℝ := by
  classical
  exact if h : Nonempty (Fin m) then
    Finset.univ.sup' Finset.univ_nonempty fun j ↦ (B - (β j).re) / α j
  else B

/-- Maximum weight `max_j α_j` across `Fin m` (`1` when `m = 0`). -/
@[expose] noncomputable def maxPosWeight {m : ℕ} (α : Fin m → ℝ) : ℝ := by
  classical
  exact if h : Nonempty (Fin m) then Finset.univ.sup' Finset.univ_nonempty α else 1

/-- `K`-step Bernstein polynomial denominator `Q_K(s) = ∏_j ∏_{k < K} P_j(-(α_j s + β_j + k))`. -/
@[expose] noncomputable def bernsteinShiftDenom {m : ℕ} (P : Fin m → Polynomial ℂ)
    (α : Fin m → ℝ) (β : Fin m → ℂ) (K : ℕ) : Polynomial ℂ :=
  ∏ j : Fin m, ∏ k ∈ Finset.range K,
    (P j).comp (-(Polynomial.C (α j : ℂ) * Polynomial.X + Polynomial.C (β j + (k : ℂ))))

@[simp] theorem eval_bernsteinShiftDenom {m : ℕ} (P : Fin m → Polynomial ℂ)
    (α : Fin m → ℝ) (β : Fin m → ℂ) (K : ℕ) (s : ℂ) :
    (bernsteinShiftDenom P α β K).eval s =
      ∏ j : Fin m, ∏ k ∈ Finset.range K, (P j).eval (-((α j : ℂ) * s + β j + (k : ℂ))) := by
  simp only [bernsteinShiftDenom, Polynomial.eval_prod, Polynomial.eval_comp, Polynomial.eval_neg,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, add_assoc]

theorem bernsteinShiftDenom_ne_zero {m : ℕ} {P : Fin m → Polynomial ℂ}
    (hmonic : ∀ j : Fin m, (P j).Monic) {α : Fin m → ℝ} (hα : ∀ j : Fin m, 0 < α j)
    (β : Fin m → ℂ) (K : ℕ) : bernsteinShiftDenom P α β K ≠ 0 := by
  rw [bernsteinShiftDenom]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k _ hzero ↦ ?_
  have hα_ne : (α j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hα j))
  refine (hmonic j).ne_zero (Polynomial.funext fun w ↦ ?_)
  have hev := congrArg (Polynomial.eval ((-w - β j - (k : ℂ)) / (α j : ℂ))) hzero
  simp only [Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, mul_div_cancel₀ _ hα_ne] at hev
  rw [Polynomial.eval_zero, show w = -((-w - β j - (k : ℂ)) + (β j + (k : ℂ))) by ring]
  exact hev

theorem maxPosWeight_pos {m : ℕ} {α : Fin m → ℝ} (hα : ∀ j : Fin m, 0 < α j) :
    0 < maxPosWeight α := by
  classical
  rw [maxPosWeight]
  split_ifs with hne
  · exact let ⟨j₀⟩ := hne
      (hα j₀).trans_le (Finset.le_sup' α (Finset.mem_univ j₀))
  · exact zero_lt_one

theorem coord_re_gt_of_shifted_halfplane {m : ℕ} {B : ℝ} {α : Fin m → ℝ}
    (hα : ∀ j : Fin m, 0 < α j) {β : Fin m → ℂ} {K : ℕ} {s : ℂ}
    (hs : mellinThreshold B α β - (K : ℝ) / maxPosWeight α < s.re) (j : Fin m) :
    B < ((α j : ℂ) * s + β j + (K : ℂ)).re := by
  classical
  have hne : Nonempty (Fin m) := ⟨j⟩
  have hM₀ : (B - (β j).re) / α j ≤ mellinThreshold B α β := by
    simp only [mellinThreshold, hne, ↓reduceDIte]
    exact Finset.le_sup' (fun i ↦ (B - (β i).re) / α i) (Finset.mem_univ j)
  have hmax : α j ≤ maxPosWeight α := by
    simp only [maxPosWeight, hne, ↓reduceDIte]
    exact Finset.le_sup' α (Finset.mem_univ j)
  have hdiv_le := div_le_div_of_nonneg_left (Nat.cast_nonneg K) (hα j) hmax
  have hmul := (div_lt_iff₀ (hα j)).mp (show (B - (β j).re - (K : ℝ)) / α j < s.re by
    rw [sub_div]
    linarith)
  have hre : ((α j : ℂ) * s + β j + (K : ℂ)).re = α j * s.re + (β j).re + (K : ℝ) := by
    simp [Complex.add_re, Complex.mul_re]
  linarith

theorem integrableOn_one_var_weight {δ : ℝ} (hδ : 0 < δ) {M : ℕ} (hM : δ < (M : ℝ)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (δ - 1) * (1 + t) ^ (-(M : ℝ))) (Ioi 0) := by
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    integrableOn_union]
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (δ - 1) * (1 + t) ^ (-(M : ℝ))) (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
      (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun _ (ht : 0 < _) ↦
        Or.inl (by linarith))
  have hnegM : -(M : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg M)
  refine ⟨Integrable.mono' (g := fun t : ℝ ↦ t ^ (δ - 1)) ?_
    ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_,
    Integrable.mono' (g := fun t : ℝ ↦ t ^ (δ - 1 - (M : ℝ)))
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
    ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_⟩
  · rw [← IntegrableOn, ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_nonneg (by linarith [ht.1]) _))]
    exact mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) hnegM)
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ ?_
    have ht_pos : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _)
      (Real.rpow_nonneg (by linarith) _)), sub_eq_add_neg (δ - 1), Real.rpow_add ht_pos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) hnegM)
      (Real.rpow_nonneg ht_pos.le _)

theorem integrableOn_one_var_log_weight {δ : ℝ} (hδ : 0 < δ) {M : ℕ}
    (hM : 3 * δ / 2 < (M : ℝ)) :
    IntegrableOn (fun t : ℝ ↦ |Real.log t| * (t ^ (δ - 1) * (1 + t) ^ (-(M : ℝ)))) (Ioi 0) := by
  let η : ℝ := δ / 2
  have hη : 0 < η := half_pos hδ
  have hdom : IntegrableOn (fun t : ℝ ↦ η⁻¹ * (t ^ (δ / 2 - 1) * (1 + t) ^ (-(M : ℝ)) +
      t ^ (3 * δ / 2 - 1) * (1 + t) ^ (-(M : ℝ)))) (Ioi 0) :=
    ((integrableOn_one_var_weight hη (by
      dsimp [η]
      linarith)).add
      (integrableOn_one_var_weight (by linarith) hM)).const_mul η⁻¹
  have hcont : ContinuousOn (fun t : ℝ ↦ |Real.log t| * (t ^ (δ - 1) * (1 + t) ^ (-(M : ℝ))))
      (Ioi 0) :=
    (continuous_abs.comp_continuousOn
      (Real.continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi))).mul
      ((ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (ne_of_gt ht)).mul
        (ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) fun _ (ht : 0 < _) ↦
          Or.inl (by linarith)))
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_)
  have hlog_le : |Real.log t| ≤ η⁻¹ * (t ^ (-η) + t ^ η) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht η)
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-η))
    rw [Real.log_rpow ht] at h1 h2
    have hp1 : 0 ≤ t ^ (-η) := Real.rpow_nonneg ht.le _
    have hp2 : 0 ≤ t ^ η := Real.rpow_nonneg ht.le _
    rw [le_inv_mul_iff₀ hη,
      show η * |Real.log t| = |η * Real.log t| by rw [abs_mul, abs_of_pos hη]]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _)
    (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (by linarith) _))),
    show η⁻¹ * (t ^ (δ / 2 - 1) * (1 + t) ^ (-(M : ℝ)) +
      t ^ (3 * δ / 2 - 1) * (1 + t) ^ (-(M : ℝ))) =
      (η⁻¹ * (t ^ (-η) + t ^ η)) * (t ^ (δ - 1) * (1 + t) ^ (-(M : ℝ))) by
      trans η⁻¹ * ((t ^ (-η) * t ^ (δ - 1)) * (1 + t) ^ (-(M : ℝ)) +
        (t ^ η * t ^ (δ - 1)) * (1 + t) ^ (-(M : ℝ)))
      · rw [← Real.rpow_add ht, ← Real.rpow_add ht]
        dsimp [η]
        ring_nf
      · ring]
  exact mul_le_mul_of_nonneg_right hlog_le
    (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg (by linarith) _))

theorem measurableSet_posOrthant (m : ℕ) : MeasurableSet (posOrthant m) := by
  rw [posOrthant_eq_univ_pi]
  exact (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi).measurableSet

theorem continuousOn_coord_cpow {m : ℕ} (j : Fin m) (c : ℂ) :
    ContinuousOn (fun y : Fin m → ℝ ↦ (y j : ℂ) ^ c) (posOrthant m) :=
  (continuousOn_of_forall_continuousAt (s := Ioi (0 : ℝ)) fun t (ht : 0 < t) ↦
    Complex.continuousAt_ofReal_cpow_const t c (Or.inr ht.ne')).comp
    (continuous_apply j).continuousOn fun y hy ↦ (hy j : y j ∈ Ioi (0 : ℝ))

theorem integrableOn_of_orthant_bound {m : ℕ} {B : ℝ} {g : (Fin m → ℝ) → ℂ}
    (hg_cont : ContinuousOn g (posOrthant m))
    (hg_bound : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ posOrthant m,
      ‖g y‖ ≤ C * ∏ i : Fin m, (y i) ^ (-B) * (1 + y i) ^ (-(M : ℝ)))
    {w : Fin m → ℂ} (hw : ∀ j : Fin m, B < (w j).re) :
    IntegrableOn (fun y : Fin m → ℝ ↦ g y * ∏ j : Fin m, (y j : ℂ) ^ (w j - 1)) (posOrthant m) := by
  classical
  let S_sup : ℕ := Finset.univ.sup fun j : Fin m ↦ Nat.floor (max ((w j).re - B) 0)
  let M : ℕ := S_sup + 2
  obtain ⟨C, _, hC⟩ := hg_bound M
  let g_coord : Fin m → ℝ → ℝ := fun j t ↦ t ^ ((w j).re - B - 1) * (1 + t) ^ (-(M : ℝ))
  have hg_int : ∀ j : Fin m, Integrable (g_coord j) (volume.restrict (Ioi 0)) := fun j ↦ by
    have hle_r : (Nat.floor (max ((w j).re - B) 0) : ℝ) ≤ (S_sup : ℝ) := Nat.cast_le.mpr
      (Finset.le_sup (f := fun i : Fin m ↦ Nat.floor (max ((w i).re - B) 0)) (Finset.mem_univ j))
    have hfl := (le_max_left ((w j).re - B) 0).trans_lt (Nat.lt_floor_add_one _)
    exact integrableOn_one_var_weight (sub_pos.mpr (hw j)) (by
      push_cast [M]
      linarith)
  have hprod_int : Integrable (fun y : Fin m → ℝ ↦ C * ∏ j : Fin m, g_coord j (y j))
      (volume.restrict (posOrthant m)) := by
    rw [posOrthant_eq_univ_pi, volume_pi, Measure.restrict_pi_pi]
    exact (Integrable.fin_nat_prod hg_int).const_mul C
  refine hprod_int.mono' ((hg_cont.mul (continuousOn_finsetProd Finset.univ fun j _ ↦
    continuousOn_coord_cpow j (w j - 1))).aestronglyMeasurable (measurableSet_posOrthant m))
    ((ae_restrict_mem (measurableSet_posOrthant m)).mono fun y hy ↦ ?_)
  rw [norm_mul, norm_prod, show ∏ j : Fin m, ‖(y j : ℂ) ^ (w j - 1)‖ =
    ∏ j : Fin m, (y j) ^ ((w j).re - 1) from Finset.prod_congr rfl fun j _ ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hy j), Complex.sub_re, Complex.one_re],
    show C * ∏ j : Fin m, g_coord j (y j) =
      (C * ∏ i : Fin m, (y i) ^ (-B) * (1 + y i) ^ (-(M : ℝ))) *
        ∏ j : Fin m, (y j) ^ ((w j).re - 1) by
      dsimp [g_coord]
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      refine congrArg (C * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
      trans ((y j) ^ (-B) * (y j) ^ ((w j).re - 1)) * (1 + y j) ^ (-(M : ℝ))
      · rw [← Real.rpow_add (hy j)]
        ring_nf
      · ring]
  exact mul_le_mul_of_nonneg_right (hC y hy)
    (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hy j).le _)

theorem analyticOnNhd_shifted_orthantMellin {m : ℕ} {B : ℝ} {f : (Fin m → ℝ) → ℂ}
    (hf : IsOrthantMellinSmooth B f) {α : Fin m → ℝ} (hα : ∀ j : Fin m, 0 < α j)
    (β : Fin m → ℂ) (K : ℕ) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ orthantMellin f fun j ↦ (α j : ℂ) * s + β j + (K : ℂ))
      {s : ℂ | mellinThreshold B α β - (K : ℝ) / maxPosWeight α < s.re} := by
  classical
  refine DifferentiableOn.analyticOnNhd (fun s₀ hs₀ ↦ DifferentiableAt.differentiableWithinAt ?_)
    (isOpen_lt continuous_const Complex.continuous_re)
  let σ₀ := mellinThreshold B α β - (K : ℝ) / maxPosWeight α
  let v : ℝ := (s₀.re - σ₀) / 2
  have hs₀_lt : σ₀ < s₀.re := hs₀
  have hv_pos : 0 < v := half_pos (sub_pos.mpr hs₀_lt)
  let δ : Fin m → ℝ := fun j ↦ α j * (s₀.re - v) + (β j).re + (K : ℝ) - B
  let Δ : Fin m → ℝ := fun j ↦ α j * (s₀.re + v) + (β j).re + (K : ℝ) - B
  have hball_sub : ∀ z ∈ Metric.ball s₀ v, ∀ j : Fin m,
      0 < δ j ∧ δ j ≤ α j * z.re + (β j).re + (K : ℝ) - B ∧
        α j * z.re + (β j).re + (K : ℝ) - B ≤ Δ j := fun z hz j ↦ by
    have hmid : mellinThreshold B α β - (K : ℝ) / maxPosWeight α < (((s₀.re - v : ℝ) : ℂ)).re := by
      rw [Complex.ofReal_re]
      dsimp [v, σ₀] at hs₀_lt ⊢
      linarith
    have hgt := coord_re_gt_of_shifted_halfplane hα hmid j
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.natCast_re] at hgt
    have hre_abs : |z.re - s₀.re| < v := by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm (z - s₀)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    rcases abs_lt.mp hre_abs with ⟨_, _⟩
    exact ⟨by linarith, by nlinarith [hα j], by nlinarith [hα j]⟩
  let S_sup : ℕ := Finset.univ.sup fun j : Fin m ↦ Nat.floor (max (Δ j) 0)
  let M : ℕ := 2 * S_sup + 3
  obtain ⟨C_M, hCM_nonneg, hCM⟩ := hf.2.1 M
  let w_exp : ℂ → Fin m → ℂ := fun z j ↦ (α j : ℂ) * z + β j + (K : ℂ) - 1
  let F : ℂ → (Fin m → ℝ) → ℂ := fun z y ↦ f y * ∏ j : Fin m, (y j : ℂ) ^ w_exp z j
  let F' : ℂ → (Fin m → ℝ) → ℂ := fun z y ↦
    (∑ j₀ : Fin m, (α j₀ : ℂ) * (Real.log (y j₀) : ℂ)) * F z y
  let φ : Fin m → ℝ → ℝ := fun j t ↦ (t ^ (δ j - 1) + t ^ (Δ j - 1)) * (1 + t) ^ (-(M : ℝ))
  let bound : (Fin m → ℝ) → ℝ := fun y ↦ ∑ j₀ : Fin m, (C_M * α j₀) *
    ∏ j : Fin m, if j = j₀ then |Real.log (y j)| * φ j (y j) else φ j (y j)
  have hF_cont : ∀ z : ℂ, ContinuousOn (F z) (posOrthant m) := fun z ↦
    hf.1.mul (continuousOn_finsetProd Finset.univ fun j _ ↦
      continuousOn_coord_cpow j (w_exp z j))
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (posOrthant m)) :=
    ((continuousOn_finsetSum Finset.univ fun j₀ _ ↦
      (continuousOn_const (c := (α j₀ : ℂ))).mul ((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi))).comp
        ((continuous_apply j₀).continuousOn (s := posOrthant m))
        fun y hy ↦ (hy j₀ : y j₀ ∈ Ioi (0 : ℝ)))).mul
      (hF_cont s₀)).aestronglyMeasurable (measurableSet_posOrthant m)
  have hF'_le : ∀ᵐ y ∂volume.restrict (posOrthant m),
      ∀ z ∈ Metric.ball s₀ v, ‖F' z y‖ ≤ bound y :=
    (ae_restrict_mem (measurableSet_posOrthant m)).mono fun y hy z hz ↦ by
      have hfac_nn : ∀ j : Fin m,
          0 ≤ (y j) ^ (-B) * (1 + y j) ^ (-(M : ℝ)) * ‖(y j : ℂ) ^ w_exp z j‖ := fun j ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (hy j).le _)
          (Real.rpow_nonneg (by linarith [hy j]) _)) (norm_nonneg _)
      have hfactor_le : ∀ j : Fin m,
          (y j) ^ (-B) * (1 + y j) ^ (-(M : ℝ)) * ‖(y j : ℂ) ^ w_exp z j‖ ≤ φ j (y j) := fun j ↦ by
        obtain ⟨_, hlo, hhi⟩ := hball_sub z hz j
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hy j),
          show (w_exp z j).re = α j * z.re + (β j).re + (K : ℝ) - 1 by
            simp [w_exp, Complex.add_re, Complex.mul_re],
          show (y j) ^ (-B) * (1 + y j) ^ (-(M : ℝ)) *
            (y j) ^ (α j * z.re + (β j).re + (K : ℝ) - 1) =
            (y j) ^ (α j * z.re + (β j).re + (K : ℝ) - B - 1) * (1 + y j) ^ (-(M : ℝ)) by
          trans ((y j) ^ (-B) * (y j) ^ (α j * z.re + (β j).re + (K : ℝ) - 1)) *
            (1 + y j) ^ (-(M : ℝ))
          · ring
          · rw [← Real.rpow_add (hy j)]
            ring_nf]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith [hy j]) _)
        rcases le_or_gt 1 (y j) with h1 | h1
        · exact le_add_of_nonneg_of_le (Real.rpow_nonneg (hy j).le _)
            (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
        · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge (hy j) h1.le
            (by linarith)) (Real.rpow_nonneg (hy j).le _)
      have hFz_le : ‖F z y‖ ≤ C_M * ∏ j : Fin m, φ j (y j) := by
        dsimp [F]
        rw [norm_mul, norm_prod]
        refine (mul_le_mul_of_nonneg_right (hCM y hy)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans ?_
        rw [mul_assoc, ← Finset.prod_mul_distrib]
        exact mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun j _ ↦ hfac_nn j) fun j _ ↦ hfactor_le j) hCM_nonneg
      have hlog_le : ‖∑ j₀ : Fin m, (α j₀ : ℂ) * (Real.log (y j₀) : ℂ)‖ ≤
          ∑ j₀ : Fin m, α j₀ * |Real.log (y j₀)| :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j₀ _ ↦ by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hα j₀).le,
            Real.norm_eq_abs])
      have hbound_eq : (∑ j₀ : Fin m, α j₀ * |Real.log (y j₀)|) * (C_M * ∏ j : Fin m, φ j (y j)) =
          bound y := by
        dsimp [bound]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
        rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ φ j (y j)) (Finset.mem_univ j₀),
          ← Finset.mul_prod_erase Finset.univ
            (fun j ↦ if j = j₀ then |Real.log (y j)| * φ j (y j) else φ j (y j))
            (Finset.mem_univ j₀)]
        simp only [↓reduceIte]
        rw [Finset.prod_congr rfl fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1]
        ring
      dsimp [F']
      rw [norm_mul, ← hbound_eq]
      exact mul_le_mul hlog_le hFz_le (norm_nonneg _)
        (Finset.sum_nonneg fun j₀ _ ↦ mul_nonneg (hα j₀).le (abs_nonneg _))
  have hbound_int : Integrable bound (volume.restrict (posOrthant m)) := by
    rw [posOrthant_eq_univ_pi, volume_pi, Measure.restrict_pi_pi]
    refine integrable_finsetSum Finset.univ fun j₀ _ ↦
      (Integrable.fin_nat_prod
        (f := fun j t ↦ if j = j₀ then |Real.log t| * φ j t else φ j t) fun j ↦ ?_).const_mul _
    have hδ_pos : 0 < δ j := (hball_sub s₀ (Metric.mem_ball_self hv_pos) j).1
    have hδ_le_Δ : δ j ≤ Δ j := by nlinarith [hα j, hv_pos]
    have hΔ_pos : 0 < Δ j := hδ_pos.trans_le hδ_le_Δ
    have hle_r : (Nat.floor (max (Δ j) 0) : ℝ) ≤ (S_sup : ℝ) := Nat.cast_le.mpr
      (Finset.le_sup (f := fun i : Fin m ↦ Nat.floor (max (Δ i) 0)) (Finset.mem_univ j))
    have hfl := (le_max_left (Δ j) 0).trans_lt (Nat.lt_floor_add_one _)
    have hM_gt : 3 * Δ j / 2 < (M : ℝ) := by
      push_cast [M]
      linarith
    rcases eq_or_ne j j₀ with rfl | hjj₀
    · simp only [↓reduceIte, φ, add_mul, mul_add]
      exact (integrableOn_one_var_log_weight hδ_pos (by linarith)).add
        (integrableOn_one_var_log_weight hΔ_pos hM_gt)
    · simp only [hjj₀, ↓reduceIte, φ, add_mul]
      exact (integrableOn_one_var_weight hδ_pos (by linarith)).add
        (integrableOn_one_var_weight hΔ_pos (by linarith))
  have hderiv : ∀ᵐ y ∂volume.restrict (posOrthant m),
      ∀ z ∈ Metric.ball s₀ v, HasDerivAt (fun w ↦ F w y) (F' z y) z :=
    (ae_restrict_mem (measurableSet_posOrthant m)).mono fun y hy z _ ↦ by
      let g_fac : Fin m → ℂ → ℂ := fun j w ↦ (y j : ℂ) ^ w_exp w j
      have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := g_fac)
        (f' := fun j ↦ (α j : ℂ) * (Real.log (y j) : ℂ) * g_fac j z) fun j _ ↦ by
          have hlin : HasDerivAt (fun w : ℂ ↦ w_exp w j) (α j : ℂ) z := by
            simpa [w_exp] using (((hasDerivAt_id z).const_mul (α j : ℂ)).add_const
              (β j)).add_const (K : ℂ) |>.sub_const (1 : ℂ)
          convert hlin.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt (hy j)))) using 1
          rw [Complex.ofReal_log (hy j).le]
          ring
      have hsum_eq : ∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, g_fac j z) *
            ((α i : ℂ) * (Real.log (y i) : ℂ) * g_fac i z) =
          ∑ i : Fin m, ((α i : ℂ) * (Real.log (y i) : ℂ)) * ∏ j : Fin m, g_fac j z :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ g_fac j z) (Finset.mem_univ i)]
          ring
      refine (hprod.const_mul (f y)).congr_deriv ?_
      change f y * ∑ i : Fin m, (∏ j ∈ Finset.univ.erase i, g_fac j z) *
          ((α i : ℂ) * (Real.log (y i) : ℂ) * g_fac i z) =
        (∑ j₀ : Fin m, (α j₀ : ℂ) * (Real.log (y j₀) : ℂ)) * (f y * ∏ j : Fin m, g_fac j z)
      rw [hsum_eq, ← Finset.sum_mul]
      ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hv_pos)
    (Eventually.of_forall fun z ↦ (hF_cont z).aestronglyMeasurable (measurableSet_posOrthant m))
    (integrableOn_of_orthant_bound hf.1 hf.2.1 (coord_re_gt_of_shifted_halfplane hα hs₀))
    hF'_meas hF'_le hbound_int hderiv).2.differentiableAt

private theorem slice_isEulerMellinAdmissible {m : ℕ} {B : ℝ} {f : (Fin m → ℝ) → ℂ}
    (hf : IsOrthantMellinSmooth B f) (j : Fin m) {y : Fin m → ℝ} (hy : y ∈ posOrthant m)
    (k : ℕ) : IsEulerMellinAdmissible B (eulerOp^[k] fun t : ℝ ↦ f (Function.update y j t)) := by
  have heq_fn : (eulerOp^[k] fun t : ℝ ↦ f (Function.update y j t)) =
      fun t : ℝ ↦ ((eulerPartialOp j)^[k] f) (Function.update y j t) :=
    funext fun t ↦ (eulerPartialOp_iter_update j f y k t).symm
  rw [heq_fn]
  have hderiv_eq : ∀ t : ℝ, 0 < t →
      deriv (fun s : ℝ ↦ ((eulerPartialOp j)^[k] f) (Function.update y j s)) t =
        (t : ℂ)⁻¹ * ((eulerPartialOp j)^[k + 1] f) (Function.update y j t) := fun t ht ↦ by
    have h1 := eulerPartialOp_iter_update j f y (k + 1) t
    rw [Function.iterate_succ_apply' eulerOp, eulerOp_apply, heq_fn] at h1
    rw [h1, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht))]
  have hslice_bound : ∀ (r N : ℕ), ∃ D_r : ℝ, 0 ≤ D_r ∧ ∀ t : ℝ, 0 < t →
      ‖((eulerPartialOp j)^[r] f) (Function.update y j t)‖ ≤
        D_r * (t ^ (-B) * (1 + t) ^ (-(N : ℝ))) := fun r N ↦ by
    obtain ⟨C_r, hCr_nonneg, hCr⟩ := hf.2.2.2.2 j r N
    let K_other : ℝ := ∏ i ∈ Finset.univ.erase j, (y i) ^ (-B) * (1 + y i) ^ (-(N : ℝ))
    refine ⟨C_r * K_other, mul_nonneg hCr_nonneg (Finset.prod_nonneg fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (hy i).le _) (Real.rpow_nonneg (by linarith [hy i]) _)),
      fun t ht ↦ ?_⟩
    have hb := hCr (Function.update y j t) fun i ↦
      if hij : i = j then by
        subst hij
        simpa using ht
      else by simpa [hij] using hy i
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i ↦ (Function.update y j t i) ^ (-B) * (1 + Function.update y j t i) ^ (-(N : ℝ)))
      (Finset.mem_univ j), Function.update_self,
      show ∏ i ∈ Finset.univ.erase j,
        (Function.update y j t i) ^ (-B) * (1 + Function.update y j t i) ^ (-(N : ℝ)) = K_other from
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1 t y]] at hb
    linarith
  obtain ⟨D₀, _, hD₀⟩ := hslice_bound k 0
  obtain ⟨D₁, _, hD₁⟩ := hslice_bound (k + 1) 0
  refine ⟨hf.2.2.2.1 j k y hy, ⟨max D₀ D₁, fun t ht ↦ ⟨?_, ?_⟩⟩, fun M ↦ ?_⟩
  · have h := hD₀ t ht.1
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left D₀ D₁) (Real.rpow_nonneg ht.1.le _))
  · rw [hderiv_eq t ht.1, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
      sub_eq_add_neg (-B), Real.rpow_add ht.1, Real.rpow_neg_one,
      show max D₀ D₁ * (t ^ (-B) * t⁻¹) = t⁻¹ * (max D₀ D₁ * t ^ (-B)) by ring]
    have h := hD₁ t ht.1
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] at h
    exact mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right (le_max_right D₀ D₁) (Real.rpow_nonneg ht.1.le _)))
      (inv_nonneg.mpr ht.1.le)
  · let N : ℕ := M + Nat.ceil (max (-B) 0)
    obtain ⟨E₀, hE₀_nonneg, hE₀⟩ := hslice_bound k N
    obtain ⟨E₁, hE₁_nonneg, hE₁⟩ := hslice_bound (k + 1) N
    refine ⟨max E₀ E₁, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hdecay : t ^ (-B) * (1 + t) ^ (-(N : ℝ)) ≤ t ^ (-(M : ℝ)) := by
      have hceil : -B ≤ (Nat.ceil (max (-B) 0) : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
      refine (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ht_pos (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg N)))
        (Real.rpow_nonneg ht_pos.le _)).trans ?_
      rw [← Real.rpow_add ht_pos]
      exact Real.rpow_le_rpow_of_exponent_le ht (by
        push_cast [N]
        linarith)
    refine ⟨(hE₀ t ht_pos).trans ((mul_le_mul_of_nonneg_left hdecay hE₀_nonneg).trans
      (mul_le_mul_of_nonneg_right (le_max_left E₀ E₁) (Real.rpow_nonneg ht_pos.le _))), ?_⟩
    rw [hderiv_eq t ht_pos, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    simpa only [one_mul] using mul_le_mul (inv_le_one_of_one_le₀ ht)
      ((hE₁ t ht_pos).trans ((mul_le_mul_of_nonneg_left hdecay hE₁_nonneg).trans
        (mul_le_mul_of_nonneg_right (le_max_right E₀ E₁) (Real.rpow_nonneg ht_pos.le _))))
      (norm_nonneg _) zero_le_one

theorem orthantMellin_eulerPartialPolyOp {m : ℕ} {B : ℝ} {f : (Fin m → ℝ) → ℂ}
    (hf : IsOrthantMellinSmooth B f) (j : Fin m) (P : Polynomial ℂ)
    {w : Fin m → ℂ} (hw : ∀ i : Fin m, B < (w i).re) :
    orthantMellin (eulerPartialPolyOp j P f) w = P.eval (-(w j)) * orthantMellin f w := by
  rcases Nat.exists_eq_succ_of_ne_zero (Fin.pos j).ne' with ⟨m', rfl⟩
  let μ₀ : Measure ℝ := volume.restrict (Ioi 0)
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m' + 1) ↦ μ₀) j).symm
  have hpi_eq : volume.restrict (posOrthant (m' + 1)) = Measure.pi fun _ : Fin (m' + 1) ↦ μ₀ := by
    rw [posOrthant_eq_univ_pi, volume_pi, Measure.restrict_pi_pi]
  have hf_int : Integrable (fun y ↦ f y * ∏ i : Fin (m' + 1), (y i : ℂ) ^ (w i - 1))
      (Measure.pi fun _ : Fin (m' + 1) ↦ μ₀) := hpi_eq ▸
    (integrableOn_of_orthant_bound hf.1 hf.2.1 hw : Integrable _ (volume.restrict _))
  have hP_bound : ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ posOrthant (m' + 1),
      ‖eulerPartialPolyOp j P f y‖ ≤
        C * ∏ i : Fin (m' + 1), (y i) ^ (-B) * (1 + y i) ^ (-(M : ℝ)) := fun M ↦ by
    choose C hC_nonneg hC using fun k : ℕ ↦ hf.2.2.2.2 j k M
    refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), ‖P.coeff k‖ * C k,
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (norm_nonneg _) (hC_nonneg k), fun y hy ↦ ?_⟩
    rw [eulerPartialPolyOp, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC k y hy) (norm_nonneg _))
  have hPf_int : Integrable
      (fun y ↦ eulerPartialPolyOp j P f y * ∏ i : Fin (m' + 1), (y i : ℂ) ^ (w i - 1))
      (Measure.pi fun _ : Fin (m' + 1) ↦ μ₀) := hpi_eq ▸ (integrableOn_of_orthant_bound
    (continuousOn_finsetSum _ fun k _ ↦ continuousOn_const.mul (hf.2.2.1 j k)) hP_bound hw :
    Integrable _ (volume.restrict _))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℝ) j).symm
  let ins : ℝ → (Fin m' → ℝ) → Fin (m' + 1) → ℝ := fun t y' ↦ j.insertNth (α := fun _ ↦ ℝ) t y'
  have hfub : ∀ (g : (Fin (m' + 1) → ℝ) → ℂ),
      Integrable (fun y ↦ g y * ∏ i : Fin (m' + 1), (y i : ℂ) ^ (w i - 1))
        (Measure.pi fun _ : Fin (m' + 1) ↦ μ₀) →
      orthantMellin g w = ∫ y' : Fin m' → ℝ, (∫ t : ℝ in Ioi 0, g (ins t y') *
        ∏ i : Fin (m' + 1), (ins t y' i : ℂ) ^ (w i - 1)) ∂(Measure.pi fun _ : Fin m' ↦ μ₀) :=
    fun g hg_int ↦ by
      dsimp [orthantMellin, ins]
      rw [hpi_eq, ← hmp.integral_comp']
      simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using integral_prod_symm
        (fun p : ℝ × (Fin m' → ℝ) ↦ g (e p) * ∏ i : Fin (m' + 1), (e p i : ℂ) ^ (w i - 1))
        ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hg_int)
  rw [hfub _ hPf_int, hfub f hf_int, ← integral_const_mul,
    show (Measure.pi fun _ : Fin m' ↦ μ₀) = volume.restrict (posOrthant m') by
      rw [posOrthant_eq_univ_pi, volume_pi, Measure.restrict_pi_pi]]
  refine setIntegral_congr_fun (measurableSet_posOrthant m') fun y' hy' ↦ ?_
  let y₀ : Fin (m' + 1) → ℝ := ins 1 y'
  have hy₀ : y₀ ∈ posOrthant (m' + 1) :=
    (Fin.forall_iff_succAbove j).mpr ⟨by simp [y₀, ins], fun i ↦ by simpa [y₀, ins] using hy' i⟩
  have hupd : ∀ t : ℝ, ins t y' = Function.update y₀ j t := fun t ↦
    funext (Fin.succAboveCases j (by simp [y₀, ins]) fun s ↦ by simp [y₀, ins, Fin.succAbove_ne])
  let C_rest : ℂ := ∏ i : Fin m', (y' i : ℂ) ^ (w (j.succAbove i) - 1)
  simp_rw [show ∀ t : ℝ, (∏ i : Fin (m' + 1), (ins t y' i : ℂ) ^ (w i - 1)) =
    (t : ℂ) ^ (w j - 1) * C_rest from fun t ↦ by
      rw [Fin.prod_univ_succAbove _ j]
      simp [C_rest, ins], hupd,
    show ∀ t : ℝ, eulerPartialPolyOp j P f (Function.update y₀ j t) =
      eulerPolyOp P (fun s : ℝ ↦ f (Function.update y₀ j s)) t from fun _ ↦ by
      simp only [eulerPartialPolyOp, eulerPolyOp, eulerPartialOp_iter_update],
    ← mul_assoc, integral_mul_const]
  rw [integral_Ioi_eulerPolyOp_mul_cpow P
    (fun k _ ↦ slice_isEulerMellinAdmissible hf j hy₀ k) (hw j)]
  ring

private noncomputable def bernsteinCoordShift {m : ℕ} {B : ℝ} {P : Fin m → Polynomial ℂ}
    {E : Submodule ℂ ((Fin m → ℝ) → ℂ)} (hE : IsBernsteinShiftSubspace B P E)
    (j : Fin m) (f : (Fin m → ℝ) → ℂ) : (Fin m → ℝ) → ℂ := by
  classical
  exact if hf : f ∈ E then Classical.choose (hE.2.2.2 f hf j) else 0

private theorem bernsteinCoordShift_mem {m : ℕ} {B : ℝ} {P : Fin m → Polynomial ℂ}
    {E : Submodule ℂ ((Fin m → ℝ) → ℂ)} (hE : IsBernsteinShiftSubspace B P E)
    (j : Fin m) {f : (Fin m → ℝ) → ℂ} (hf : f ∈ E) : bernsteinCoordShift hE j f ∈ E := by
  classical
  simp only [bernsteinCoordShift, hf, ↓reduceDIte]
  exact (Classical.choose_spec (hE.2.2.2 f hf j)).1

private theorem bernsteinCoordShift_spec {m : ℕ} {B : ℝ} {P : Fin m → Polynomial ℂ}
    {E : Submodule ℂ ((Fin m → ℝ) → ℂ)} (hE : IsBernsteinShiftSubspace B P E)
    (j : Fin m) {f : (Fin m → ℝ) → ℂ} (hf : f ∈ E) {y : Fin m → ℝ} (hy : y ∈ posOrthant m) :
    eulerPartialPolyOp j (P j) f y = (y j : ℂ) * bernsteinCoordShift hE j f y := by
  classical
  simp only [bernsteinCoordShift, hf, ↓reduceDIte]
  exact (Classical.choose_spec (hE.2.2.2 f hf j)).2 y hy

private noncomputable def bernsteinFullShift {m : ℕ} {B : ℝ} {P : Fin m → Polynomial ℂ}
    {E : Submodule ℂ ((Fin m → ℝ) → ℂ)} (hE : IsBernsteinShiftSubspace B P E)
    (f : (Fin m → ℝ) → ℂ) : (Fin m → ℝ) → ℂ :=
  (List.finRange m).foldl (fun g j ↦ bernsteinCoordShift hE j g) f

private theorem bernsteinFullShift_iter_mem {m : ℕ} {B : ℝ} {P : Fin m → Polynomial ℂ}
    {E : Submodule ℂ ((Fin m → ℝ) → ℂ)} (hE : IsBernsteinShiftSubspace B P E) :
    ∀ (K : ℕ) {f : (Fin m → ℝ) → ℂ}, f ∈ E → (bernsteinFullShift hE)^[K] f ∈ E
  | 0, _, hf => hf
  | K + 1, _, hf => by
      rw [Function.iterate_succ_apply']
      have hlist : ∀ (l : List (Fin m)) {g : (Fin m → ℝ) → ℂ}, g ∈ E →
          l.foldl (fun h j ↦ bernsteinCoordShift hE j h) g ∈ E := fun l ↦ by
        induction l with
        | nil => exact id
        | cons j _ ihtl => exact fun hg ↦ ihtl (bernsteinCoordShift_mem hE j hg)
      exact hlist (List.finRange m) (bernsteinFullShift_iter_mem hE K hf)

private theorem bernsteinFullShift_mellin_eq {m : ℕ} {B : ℝ} {P : Fin m → Polynomial ℂ}
    {E : Submodule ℂ ((Fin m → ℝ) → ℂ)} (hE : IsBernsteinShiftSubspace B P E)
    {f : (Fin m → ℝ) → ℂ} (hf : f ∈ E) {w : Fin m → ℂ} (hw : ∀ i : Fin m, B < (w i).re) :
    (∏ j : Fin m, (P j).eval (-(w j))) * orthantMellin f w =
      orthantMellin (bernsteinFullShift hE f) fun j ↦ w j + 1 := by
  classical
  have hstep : ∀ (j : Fin m) (g : (Fin m → ℝ) → ℂ), g ∈ E →
      ∀ (u : Fin m → ℂ), (∀ i : Fin m, B < (u i).re) →
      (P j).eval (-(u j)) * orthantMellin g u =
        orthantMellin (bernsteinCoordShift hE j g) (Function.update u j (u j + 1)) :=
    fun j g hg u hu ↦ by
      rw [← orthantMellin_eulerPartialPolyOp (hE.2.1 g hg) j (P j) hu]
      refine setIntegral_congr_fun (measurableSet_posOrthant m) fun y hy ↦ ?_
      rw [bernsteinCoordShift_spec hE j hg hy, mul_comm (y j : ℂ), mul_assoc]
      congr 1
      have hprod_eq : (∏ i ∈ Finset.univ.erase j,
          (y i : ℂ) ^ (Function.update u j (u j + 1) i - 1)) =
          ∏ i ∈ Finset.univ.erase j, (y i : ℂ) ^ (u i - 1) :=
        Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (y i : ℂ) ^ (u i - 1)) (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ (y i : ℂ) ^ (Function.update u j (u j + 1) i - 1)) (Finset.mem_univ j),
        hprod_eq, Function.update_self, ← mul_assoc]
      have hpow : (y j : ℂ) ^ (1 : ℂ) * (y j : ℂ) ^ (u j - 1) = (y j : ℂ) ^ (u j + 1 - 1) := by
        rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hy j)))]
        congr 1
        ring
      rw [Complex.cpow_one] at hpow
      rw [hpow]
  have hfold : ∀ (l : List (Fin m)), l.Nodup →
      ∀ (g : (Fin m → ℝ) → ℂ), g ∈ E → ∀ (u : Fin m → ℂ), (∀ i : Fin m, B < (u i).re) →
      (l.map fun j ↦ (P j).eval (-(u j))).prod * orthantMellin g u =
        orthantMellin (l.foldl (fun h j ↦ bernsteinCoordShift hE j h) g)
          (fun i ↦ if i ∈ l then u i + 1 else u i) := fun l ↦ by
    induction l with
    | nil => exact fun _ _ _ _ _ ↦ by simp
    | cons j tl ihtl =>
        intro hnd g hg u hu
        obtain ⟨hj_notMem, hnd_tl⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.prod_cons, List.foldl_cons]
        rw [mul_comm ((P j).eval (-(u j))), mul_assoc, hstep j g hg u hu]
        have hu' : ∀ i : Fin m, B < (Function.update u j (u j + 1) i).re := fun i ↦
          if hij : i = j then by
            subst hij
            simp only [Function.update_self, Complex.add_re, Complex.one_re]
            linarith [hu i]
          else by simpa [hij] using hu i
        rw [← show (tl.map fun i ↦ (P i).eval (-(Function.update u j (u j + 1) i))) =
          tl.map fun i ↦ (P i).eval (-(u i)) from List.map_congr_left fun i hi ↦ by
            rw [Function.update_of_ne (fun h : i = j ↦ hj_notMem (h ▸ hi))],
          ihtl hnd_tl _ (bernsteinCoordShift_mem hE j hg) _ hu']
        exact congrArg (orthantMellin _) (funext fun i ↦
          if hij : i = j then by simp [hij, hj_notMem] else by simp [hij])
  have hall := hfold (List.finRange m) (List.nodup_finRange m) f hf w hw
  rw [← show ((List.finRange m).map fun j ↦ (P j).eval (-(w j))).prod =
    ∏ j : Fin m, (P j).eval (-(w j)) by rw [← List.ofFn_eq_map, Fin.prod_ofFn], hall,
    show (fun i : Fin m ↦ if i ∈ List.finRange m then w i + 1 else w i) =
      fun j ↦ w j + 1 from funext fun i ↦ by simp [List.mem_finRange]]
  rfl

/-- The `K`-step Bernstein Mellin numerator `N_K(f, s)`. -/
noncomputable def bernsteinShiftNumerator {m : ℕ} {B : ℝ} {P : Fin m → Polynomial ℂ}
    {E : Submodule ℂ ((Fin m → ℝ) → ℂ)} (hE : IsBernsteinShiftSubspace B P E)
    (α : Fin m → ℝ) (β : Fin m → ℂ) (K : ℕ) (f : (Fin m → ℝ) → ℂ) (s : ℂ) : ℂ :=
  orthantMellin ((bernsteinFullShift hE)^[K] f) fun j ↦ (α j : ℂ) * s + β j + (K : ℂ)

theorem eqOn_halfplane_of_eq_gt {σ M₀ : ℝ} (hσ : σ ≤ M₀) {G₁ G₂ : ℂ → ℂ}
    (hG₁ : AnalyticOnNhd ℂ G₁ {z : ℂ | σ < z.re}) (hG₂ : AnalyticOnNhd ℂ G₂ {z : ℂ | σ < z.re})
    (heq : ∀ z : ℂ, M₀ < z.re → G₁ z = G₂ z) {s : ℂ} (hs : σ < s.re) : G₁ s = G₂ s := by
  let z₀ : ℂ := ((M₀ + 1 : ℝ) : ℂ)
  have hz₀_M₀ : M₀ < z₀.re := by simp [z₀]
  have hz₀_U : z₀ ∈ {z : ℂ | σ < z.re} := by
    change σ < z₀.re
    linarith
  have hev : ∀ᶠ z in 𝓝[≠] z₀, G₁ z = G₂ z := by
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀_M₀)] with z hz
    exact heq z hz
  exact hG₁.eqOn_of_preconnected_of_frequently_eq hG₂
    (((convex_Ioi σ).linear_preimage Complex.reCLM.toLinearMap).isPreconnected)
    hz₀_U hev.frequently hs

private theorem bernsteinShiftDenom_mul_mellinSlice {m : ℕ} {B : ℝ} {P : Fin m → Polynomial ℂ}
    {E : Submodule ℂ ((Fin m → ℝ) → ℂ)} (hE : IsBernsteinShiftSubspace B P E)
    {α : Fin m → ℝ} (hα : ∀ j : Fin m, 0 < α j) (β : Fin m → ℂ) :
    ∀ (K : ℕ) {f : (Fin m → ℝ) → ℂ}, f ∈ E → ∀ {s : ℂ}, mellinThreshold B α β < s.re →
      (bernsteinShiftDenom P α β K).eval s * mellinSlice α β f s =
        bernsteinShiftNumerator hE α β K f s
  | 0, _, _, _, _ => by simp [eval_bernsteinShiftDenom, bernsteinShiftNumerator, mellinSlice]
  | k + 1, f, hf, s, hs => by
      have hprod_succ : (bernsteinShiftDenom P α β (k + 1)).eval s =
          (∏ j : Fin m, (P j).eval (-((α j : ℂ) * s + β j + (k : ℂ)))) *
            (bernsteinShiftDenom P α β k).eval s := by
        simp only [eval_bernsteinShiftDenom, Finset.prod_range_succ, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ mul_comm _ _
      have hwk : ∀ j : Fin m, B < ((α j : ℂ) * s + β j + (k : ℂ)).re :=
        coord_re_gt_of_shifted_halfplane hα
          ((sub_le_self _ (div_nonneg (Nat.cast_nonneg k) (maxPosWeight_pos hα).le)).trans_lt hs)
      rw [hprod_succ, mul_assoc, bernsteinShiftDenom_mul_mellinSlice hE hα β k hf hs]
      unfold bernsteinShiftNumerator
      rw [Function.iterate_succ_apply',
        bernsteinFullShift_mellin_eq hE (bernsteinFullShift_iter_mem hE k hf) hwk]
      refine congrArg (orthantMellin _) (funext fun j ↦ ?_)
      push_cast
      ring

/-- **Bernstein Multi-Variable Mellin Shift Theorem (`∀ m : ℕ`).** -/
theorem exists_bernstein_mellin_numerator {m : ℕ} {B : ℝ} {P : Fin m → Polynomial ℂ}
    {E : Submodule ℂ ((Fin m → ℝ) → ℂ)} (hE : IsBernsteinShiftSubspace B P E)
    {α : Fin m → ℝ} (hα : ∀ j : Fin m, 0 < α j) (β : Fin m → ℂ) (K : ℕ) :
    ∃ (Q_K : Polynomial ℂ) (N_K : ((Fin m → ℝ) → ℂ) → ℂ → ℂ),
      Q_K = bernsteinShiftDenom P α β K ∧ Q_K ≠ 0 ∧
      (∀ f ∈ E, AnalyticOnNhd ℂ (N_K f)
        {s : ℂ | mellinThreshold B α β - (K : ℝ) / maxPosWeight α < s.re}) ∧
      (∀ {f₁ f₂ : (Fin m → ℝ) → ℂ}, f₁ ∈ E → f₂ ∈ E → ∀ (c s : ℂ),
        mellinThreshold B α β - (K : ℝ) / maxPosWeight α < s.re →
        N_K (c • f₁ + f₂) s = c * N_K f₁ s + N_K f₂ s) ∧
      (∀ f ∈ E, ∃ g_K ∈ E, ∀ s : ℂ,
        N_K f s = orthantMellin g_K fun j ↦ (α j : ℂ) * s + β j + (K : ℂ)) ∧
      (∀ f ∈ E, ∀ s : ℂ, mellinThreshold B α β < s.re →
        Q_K.eval s * mellinSlice α β f s = N_K f s) := by
  have han : ∀ f ∈ E, AnalyticOnNhd ℂ (bernsteinShiftNumerator hE α β K f)
      {s : ℂ | mellinThreshold B α β - (K : ℝ) / maxPosWeight α < s.re} := fun f hf ↦
    analyticOnNhd_shifted_orthantMellin (hE.2.1 _ (bernsteinFullShift_iter_mem hE K hf)) hα β K
  refine ⟨bernsteinShiftDenom P α β K, bernsteinShiftNumerator hE α β K, rfl,
    bernsteinShiftDenom_ne_zero hE.1 hα β K, han, ?_,
    fun f hf ↦ ⟨(bernsteinFullShift hE)^[K] f, bernsteinFullShift_iter_mem hE K hf, fun _ ↦ rfl⟩,
    fun f hf s hs ↦ bernsteinShiftDenom_mul_mellinSlice hE hα β K hf hs⟩
  intro f₁ f₂ hf₁ hf₂ c s hs
  have hc_an : AnalyticOnNhd ℂ (fun _ : ℂ ↦ c)
      {z : ℂ | mellinThreshold B α β - (K : ℝ) / maxPosWeight α < z.re} :=
    DifferentiableOn.analyticOnNhd (differentiableOn_const c)
      (isOpen_lt continuous_const Complex.continuous_re)
  refine eqOn_halfplane_of_eq_gt
    (G₂ := fun z ↦ c * bernsteinShiftNumerator hE α β K f₁ z +
      bernsteinShiftNumerator hE α β K f₂ z)
    (sub_le_self _ (div_nonneg (Nat.cast_nonneg K) (maxPosWeight_pos hα).le))
    (han _ (E.add_mem (E.smul_mem c hf₁) hf₂))
    ((hc_an.mul (han f₁ hf₁)).add (han f₂ hf₂)) (fun z hz ↦ ?_) hs
  have hw' : ∀ j : Fin m, B < ((α j : ℂ) * z + β j).re := fun j ↦ by
    simpa using coord_re_gt_of_shifted_halfplane hα (K := 0) (by simpa using hz) j
  have hi₁ := integrableOn_of_orthant_bound (hE.2.1 f₁ hf₁).1 (hE.2.1 f₁ hf₁).2.1 hw'
  have hi₂ := integrableOn_of_orthant_bound (hE.2.1 f₂ hf₂).1 (hE.2.1 f₂ hf₂).2.1 hw'
  have hm_lin : mellinSlice α β (c • f₁ + f₂) z =
      c * mellinSlice α β f₁ z + mellinSlice α β f₂ z := by
    unfold mellinSlice orthantMellin
    have hcongr : (∫ y in posOrthant m,
        (c • f₁ + f₂) y * ∏ j : Fin m, (y j : ℂ) ^ ((α j : ℂ) * z + β j - 1)) =
      ∫ y in posOrthant m,
        (c * (f₁ y * ∏ j : Fin m, (y j : ℂ) ^ ((α j : ℂ) * z + β j - 1)) +
          f₂ y * ∏ j : Fin m, (y j : ℂ) ^ ((α j : ℂ) * z + β j - 1)) :=
      setIntegral_congr_fun (measurableSet_posOrthant m) fun y _ ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    rw [hcongr, integral_add (hi₁.const_mul c) hi₂, integral_const_mul]
  rw [← bernsteinShiftDenom_mul_mellinSlice hE hα β K (E.add_mem (E.smul_mem c hf₁) hf₂) hz,
    ← bernsteinShiftDenom_mul_mellinSlice hE hα β K hf₁ hz,
    ← bernsteinShiftDenom_mul_mellinSlice hE hα β K hf₂ hz, hm_lin]
  ring

/-- **Global Meromorphic Continuation of Multi-Variable Mellin Slices (`∀ m : ℕ`).** -/
theorem exists_meromorphic_mellinSlice_continuation {m : ℕ} {B : ℝ}
    {P : Fin m → Polynomial ℂ} {E : Submodule ℂ ((Fin m → ℝ) → ℂ)}
    (hE : IsBernsteinShiftSubspace B P E) {α : Fin m → ℝ} (hα : ∀ j : Fin m, 0 < α j)
    (β : Fin m → ℂ) {f : (Fin m → ℝ) → ℂ} (hf : f ∈ E) :
    ∃ F : ℂ → ℂ, Meromorphic F ∧
      (∀ s : ℂ, mellinThreshold B α β < s.re → F s = mellinSlice α β f s) ∧
      (∀ (K : ℕ) (s : ℂ), mellinThreshold B α β - (K : ℝ) / maxPosWeight α < s.re →
        s ∉ (bernsteinShiftDenom P α β K).roots.toFinset →
        F s = bernsteinShiftNumerator hE α β K f s / (bernsteinShiftDenom P α β K).eval s) := by
  classical
  let M₀ := mellinThreshold B α β
  let α_max := maxPosWeight α
  have hα_max : 0 < α_max := maxPosWeight_pos hα
  let Q : ℕ → Polynomial ℂ := bernsteinShiftDenom P α β
  let N : ℕ → ℂ → ℂ := fun K s ↦ bernsteinShiftNumerator hE α β K f s
  have hQ_ne : ∀ K : ℕ, Q K ≠ 0 := fun K ↦ bernsteinShiftDenom_ne_zero hE.1 hα β K
  have hN_an : ∀ K : ℕ, AnalyticOnNhd ℂ (N K) {s : ℂ | M₀ - (K : ℝ) / α_max < s.re} := fun K ↦
    analyticOnNhd_shifted_orthantMellin (hE.2.1 _ (bernsteinFullShift_iter_mem hE K hf)) hα β K
  have hQ_an : ∀ K : ℕ, AnalyticOnNhd ℂ (fun s : ℂ ↦ (Q K).eval s) univ := fun K ↦
    DifferentiableOn.analyticOnNhd (Q K).differentiableOn isOpen_univ
  have hcompat : ∀ (K₁ K₂ : ℕ) {s : ℂ}, M₀ - min (K₁ : ℝ) (K₂ : ℝ) / α_max < s.re →
      (Q K₂).eval s * N K₁ s = (Q K₁).eval s * N K₂ s := fun K₁ K₂ s hs ↦ by
    let U := {z : ℂ | M₀ - min (K₁ : ℝ) (K₂ : ℝ) / α_max < z.re}
    have hsub₁ : U ⊆ {z : ℂ | M₀ - (K₁ : ℝ) / α_max < z.re} := fun z hz ↦
      (sub_le_sub_left (div_le_div_of_nonneg_right (min_le_left _ _) hα_max.le) M₀).trans_lt hz
    have hsub₂ : U ⊆ {z : ℂ | M₀ - (K₂ : ℝ) / α_max < z.re} := fun z hz ↦
      (sub_le_sub_left (div_le_div_of_nonneg_right (min_le_right _ _) hα_max.le) M₀).trans_lt hz
    refine eqOn_halfplane_of_eq_gt
      (sub_le_self M₀ (div_nonneg (le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hα_max.le))
      (((hQ_an K₂).mono (subset_univ U)).mul ((hN_an K₁).mono hsub₁))
      (((hQ_an K₁).mono (subset_univ U)).mul ((hN_an K₂).mono hsub₂)) (fun z hz ↦ ?_) hs
    dsimp [Q, N]
    rw [← bernsteinShiftDenom_mul_mellinSlice hE hα β K₁ hf hz,
      ← bernsteinShiftDenom_mul_mellinSlice hE hα β K₂ hf hz]
    ring
  let F : ℂ → ℂ := fun s ↦
    if h : ∃ K : ℕ, M₀ - (K : ℝ) / α_max < s.re ∧ (Q K).eval s ≠ 0 then
      N (Classical.choose h) s / (Q (Classical.choose h)).eval s
    else 0
  have hF_eq : ∀ (K : ℕ) (s : ℂ),
      M₀ - (K : ℝ) / α_max < s.re → (Q K).eval s ≠ 0 → F s = N K s / (Q K).eval s :=
    fun K s hs hQs ↦ by
      have hex : ∃ K' : ℕ, M₀ - (K' : ℝ) / α_max < s.re ∧ (Q K').eval s ≠ 0 := ⟨K, hs, hQs⟩
      dsimp [F]
      simp only [hex, ↓reduceDIte]
      obtain ⟨hs', hQs'⟩ := Classical.choose_spec hex
      have hmin : M₀ - min ((Classical.choose hex : ℕ) : ℝ) (K : ℝ) / α_max < s.re := by
        rcases min_cases ((Classical.choose hex : ℕ) : ℝ) (K : ℝ) with ⟨h1, _⟩ | ⟨h1, _⟩
        · rwa [h1]
        · rwa [h1]
      exact (div_eq_div_iff hQs' hQs).mpr
        (by linear_combination hcompat (Classical.choose hex) K hmin)
  refine ⟨F, fun z₀ ↦ ?_, fun s hs ↦ ?_, fun K s hs hnotRoot ↦
    hF_eq K s hs fun h0 ↦ hnotRoot (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hQ_ne K)).mpr h0))⟩
  · let K₀ : ℕ := Nat.floor (max ((M₀ - z₀.re) * α_max) 0) + 1
    have hz₀_in : M₀ - (K₀ : ℝ) / α_max < z₀.re := by
      have hfl : (M₀ - z₀.re) * α_max < (K₀ : ℝ) := by
        have h1 := (le_max_left ((M₀ - z₀.re) * α_max) 0).trans_lt (Nat.lt_floor_add_one _)
        push_cast [K₀]
        linarith
      linarith [(lt_div_iff₀ hα_max).mpr hfl]
    refine ((hN_an K₀ z₀ hz₀_in).meromorphicAt.div
      ((hQ_an K₀ z₀ (mem_univ z₀)).meromorphicAt)).congr ?_
    have hQ_isolated : ∀ᶠ z in 𝓝[≠] z₀, (Q K₀).eval z ≠ 0 := by
      rcases (hQ_an K₀ z₀ (mem_univ z₀)).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
      · exfalso
        have hall0 := (hQ_an K₀).eqOn_of_preconnected_of_frequently_eq
          (DifferentiableOn.analyticOnNhd (differentiableOn_const 0) isOpen_univ)
          isPreconnected_univ (mem_univ z₀) ((hzero.filter_mono nhdsWithin_le_nhds).frequently)
        exact hQ_ne K₀ (Polynomial.funext fun z ↦ by
          rw [Polynomial.eval_zero]
          exact hall0 (mem_univ z))
      · exact hne
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀_in), hQ_isolated]
      with z hz hQz
    exact (hF_eq K₀ z hz hQz).symm
  · have hQ0 : (Q 0).eval s = 1 := by simp [Q, eval_bernsteinShiftDenom]
    rw [hF_eq 0 s (by simpa using hs) (hQ0 ▸ one_ne_zero), hQ0, div_one]
    simp [N, bernsteinShiftNumerator, mellinSlice]

end BernsteinMultiVariableMellin

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.CapelliMellin

end PaperLib
