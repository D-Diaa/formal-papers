/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialRosenbrock.Defs

import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Stiff Convergence Theory for Exponential Rosenbrock Methods and `epi3` Order Reduction

Banach-space stiff local and global convergence analysis for explicit exponential Rosenbrock
methods (`ExpRosenbrockTableau`), together with the classical order-3 error analysis and strict
stiff order-reduction counterexample for the two-step exponential multistep scheme `epi3`.

## Main declarations

- `NumericalAnalysis.norm_trajectory_sub_le_of_local_and_stability`,
  `NumericalAnalysis.ExpRosenbrockTableau.norm_trajectory_sub_le`: discrete Grönwall global error
  bounds from $O(h^{p+1})$ local error and $(1 + L h)$-stability.
- `NumericalAnalysis.rosenbrockEuler_exact_sub_step`,
  `NumericalAnalysis.norm_rosenbrockEuler_step_sub_exact_le`,
  `NumericalAnalysis.norm_rosenbrockEuler_trajectory_sub_le`: exact Duhamel error identity,
  stiffness-independent $O(h^3)$ local bound, and $O(h^2)$ global convergence for `EPI2`.
- `NumericalAnalysis.duhamel_order4_sub_le`: fourth-order Duhamel expansion with $O(h^5)$ error.
- `NumericalAnalysis.norm_pexprb43_step_sub_exact_le`,
  `NumericalAnalysis.norm_pexprb43_trajectory_sub_le`,
  `NumericalAnalysis.exprb42_weak_cond2_factorization`,
  `NumericalAnalysis.norm_exprb42_step_sub_exact_le`,
  `NumericalAnalysis.norm_exprb42_trajectory_sub_le`: stiff $O(h^5)$ local and $O(h^4)$ global
  convergence for `pexprb43` (strong order 4) and `exprb42` (superconvergent weak order 4).
- `NumericalAnalysis.epi3_defect_factorization`, `NumericalAnalysis.norm_epi3_step_sub_exact_le`,
  `NumericalAnalysis.stiffClockField`, `NumericalAnalysis.stiffClockSol`,
  `NumericalAnalysis.hasDerivAt_stiffClockSol`,
  `NumericalAnalysis.rosenbrockRemainder_stiffClockField_sol`,
  `NumericalAnalysis.norm_exp_rosenbrockJacobian_stiffClockField_le`,
  `NumericalAnalysis.epi3Step_stiffClockField_sub_fst`,
  `NumericalAnalysis.epi3_fails_uniform_stiff_order_three`: classical $O(h^4)$ local error and
  exact polynomial stiff-clock counterexample proving uniform stiff order reduction of `epi3`.
-/

@[expose] public section

open MeasureTheory NormedSpace
open scoped BigOperators

namespace NumericalAnalysis

/-! ### 1. General Discrete Grönwall Global Error Bounds -/

section DiscreteGronwallGlobal

/-- **General normed-space discrete Grönwall global error theorem**: for any one-step map
`Φ : E → E`, iterates `y` (`y 0 = u₀`, `y (n + 1) = Φ (y n)` for `n < N`), and exact curve
`u : ℝ → E`, $O(h^{p+1})$ local error and `(1 + L * h)`-stability yield
`‖y n - u (n * h)‖ ≤ exp (L * (n * h)) * (‖u₀ - u 0‖ + (n * h) * C_loc * h ^ p)` for `n ≤ N`. -/
theorem norm_trajectory_sub_le_of_local_and_stability {E : Type*} [NormedAddCommGroup E]
    {Φ : E → E} {u : ℝ → E} {y : ℕ → E} {u₀ : E} {h L C_loc : ℝ} {p N : ℕ}
    (hh : 0 ≤ h) (hL : 0 ≤ L) (hC : 0 ≤ C_loc) (hy0 : y 0 = u₀)
    (hy_step : ∀ n < N, y (n + 1) = Φ (y n))
    (hloc : ∀ n < N, ‖Φ (u ((n : ℝ) * h)) - u (((n : ℝ) + 1) * h)‖ ≤ C_loc * h ^ (p + 1))
    (hstab : ∀ n < N,
      ‖Φ (y n) - Φ (u ((n : ℝ) * h))‖ ≤ (1 + L * h) * ‖y n - u ((n : ℝ) * h)‖)
    {n : ℕ} (hn : n ≤ N) :
    ‖y n - u ((n : ℝ) * h)‖ ≤
      Real.exp (L * ((n : ℝ) * h)) * (‖u₀ - u 0‖ + ((n : ℝ) * h) * C_loc * h ^ p) := by
  let e : ℕ → ℝ := fun k ↦ ‖y k - u ((k : ℝ) * h)‖
  have hstep : ∀ k < N, e (k + 1) ≤ (1 + L * h) * e k + C_loc * h ^ (p + 1) := fun k hk ↦ by
    dsimp only [e]; rw [hy_step k hk, Nat.cast_succ,
      show Φ (y k) - u (((k : ℝ) + 1) * h) = (Φ (y k) - Φ (u ((k : ℝ) * h))) +
        (Φ (u ((k : ℝ) * h)) - u (((k : ℝ) + 1) * h)) by abel]
    exact (norm_add_le _ _).trans (add_le_add (hstab k hk) (hloc k hk))
  have hgron := discrete_gronwall_step_affine_exp (E := e) (a := L * h) (b := C_loc * h ^ (p + 1))
    (M := N) (norm_nonneg _) (mul_nonneg hL hh) (mul_nonneg hC (pow_nonneg hh _)) hstep n hn
  rw [show e 0 = ‖u₀ - u 0‖ by simp [e, hy0]] at hgron
  refine hgron.trans_eq ?_
  rw [show (n : ℝ) * (L * h) = L * ((n : ℝ) * h) by ring,
    show (n : ℝ) * (C_loc * h ^ (p + 1)) = ((n : ℝ) * h) * C_loc * h ^ p by rw [pow_succ]; ring]

/-- Global discrete Grönwall error bound specialized to any $s$-stage exponential Rosenbrock
tableau `T : ExpRosenbrockTableau s` and its discrete trajectory `T.trajectory F h u₀`. -/
theorem ExpRosenbrockTableau.norm_trajectory_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℕ} (T : ExpRosenbrockTableau s) {F : E → E} {u : ℝ → E} {u₀ : E}
    {h L C_loc : ℝ} {p N : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hC : 0 ≤ C_loc)
    (hloc : ∀ n < N, ‖T.step F h (u ((n : ℝ) * h)) - u (((n : ℝ) + 1) * h)‖ ≤ C_loc * h ^ (p + 1))
    (hstab : ∀ n < N,
      ‖T.step F h (T.trajectory F h u₀ n) - T.step F h (u ((n : ℝ) * h))‖ ≤
        (1 + L * h) * ‖T.trajectory F h u₀ n - u ((n : ℝ) * h)‖)
    {n : ℕ} (hn : n ≤ N) :
    ‖T.trajectory F h u₀ n - u ((n : ℝ) * h)‖ ≤
      Real.exp (L * ((n : ℝ) * h)) * (‖u₀ - u 0‖ + ((n : ℝ) * h) * C_loc * h ^ p) :=
  norm_trajectory_sub_le_of_local_and_stability (Φ := T.step F h) (y := T.trajectory F h u₀)
    hh hL hC rfl (fun _ _ ↦ rfl) hloc hstab hn

end DiscreteGronwallGlobal

/-! ### 2. Duhamel Helpers and Exponential Rosenbrock–Euler (`EPI2`) Convergence -/

section StiffConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem continuous_rosenbrockRemainder_comp {F : E → E} {u : ℝ → E} (tₙ : ℝ)
    (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t) (hFcont : Continuous fun t ↦ F (u t)) :
    Continuous fun t ↦ ODE.rosenbrockRemainder F (u tₙ) (u t) := by
  simp only [ODE.rosenbrockRemainder_def]
  exact hFcont.sub ((ODE.rosenbrockJacobian F (u tₙ)).continuous.comp
    (Differentiable.continuous fun t ↦ (hu_ode t).differentiableAt))

omit [CompleteSpace E] in
private theorem deriv_zero_of_rosenbrockRemainder_chain {F : E → E} {u : ℝ → E} {r : ℕ → ℝ → E}
    {tₙ : ℝ} (hFdiff : DifferentiableAt ℝ F (u tₙ)) (hu_diff : DifferentiableAt ℝ u tₙ)
    (hr0 : ∀ s, r 0 s = ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + s)))
    (hderiv0 : HasDerivAt (r 0) (r 1 0) 0) : r 1 0 = 0 := by
  have h0' := ODE.hasDerivAt_rosenbrockRemainder_comp_zero hFdiff hu_diff
  rw [show (fun τ ↦ ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + τ))) = r 0 from
    funext fun s ↦ (hr0 s).symm] at h0'
  exact hderiv0.unique h0'

private theorem duhamel_rosenbrock_eq {F : E → E} {u : ℝ → E} (tₙ h : ℝ)
    (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t) (hFcont : Continuous fun t ↦ F (u t)) :
    u (tₙ + h) = NormedSpace.exp (h • ODE.rosenbrockJacobian F (u tₙ)) (u tₙ) +
      ∫ s in (0 : ℝ)..h, NormedSpace.exp ((h - s) • ODE.rosenbrockJacobian F (u tₙ))
        (ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + s))) :=
  duhamel_eq_of_hasDerivAt (continuous_rosenbrockRemainder_comp tₙ hu_ode hFcont)
    (fun t ↦ by simpa only [← ODE.rosenbrock_split F (u tₙ) (u t)] using hu_ode t) tₙ h

omit [CompleteSpace E] in
private theorem norm_duhamel_integral_le_of_pow {A : E →L[ℝ] E} {f : ℝ → E} {h M ω C : ℝ}
    {k : ℕ} (hh : 0 ≤ h) (hM : 0 ≤ M)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖NormedSpace.exp (s • A)‖ ≤ M * Real.exp (ω * s))
    (hf : ∀ s ∈ Set.Ioc (0 : ℝ) h, ‖f s‖ ≤ C * s ^ k) :
    ‖∫ s in (0 : ℝ)..h, NormedSpace.exp ((h - s) • A) (f s)‖ ≤
      M * Real.exp (max ω 0 * h) * C / ((k + 1 : ℕ) : ℝ) * h ^ (k + 1) := by
  set B : ℝ := M * Real.exp (max ω 0 * h) * C
  have hle : ∀ s ∈ Set.Ioc (0 : ℝ) h,
      ‖NormedSpace.exp ((h - s) • A) (f s)‖ ≤ B * s ^ k := fun s hs ↦ by
    have hhs : h - s ∈ Set.Icc (0 : ℝ) h := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    have hexp_s : ‖NormedSpace.exp ((h - s) • A)‖ ≤ M * Real.exp (max ω 0 * h) :=
      (hexp (h - s) hhs).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        ((mul_le_mul_of_nonneg_right (le_max_left ω 0) hhs.1).trans
          (mul_le_mul_of_nonneg_left hhs.2 (le_max_right ω 0)))) hM)
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hexp_s (hf s hs) (norm_nonneg _)
      (mul_nonneg hM (Real.exp_nonneg _)))).trans_eq (by dsimp only [B]; ring)
  refine (intervalIntegral.norm_integral_le_of_norm_le hh (Filter.Eventually.of_forall hle)
    ((continuous_const.mul (continuous_pow k)).intervalIntegrable 0 h)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
    Nat.cast_add, Nat.cast_one]; dsimp only [B]; ring

private theorem duhamel_taylor_sub_le {F : E → E} {u : ℝ → E} {r : ℕ → ℝ → E} {tₙ h M ω M_m : ℝ}
    {m : ℕ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t)
    (hFcont : Continuous fun t ↦ F (u t))
    (hr0 : ∀ s, r 0 s = ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + s)))
    (hderiv : ∀ j < m + 1, ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (r j) (r (j + 1) s) s)
    (hcont : ContinuousOn (r (m + 1)) (Set.Icc (0 : ℝ) h))
    (hMm : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r (m + 1) s‖ ≤ M_m)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u tₙ))‖ ≤ M * Real.exp (ω * s)) :
    let J := ODE.rosenbrockJacobian F (u tₙ)
    ‖u (tₙ + h) - (NormedSpace.exp (h • J) (u tₙ) +
        ∑ j ∈ Finset.range (m + 1), (h ^ (j + 1)) • phiSeries (j + 1) (h • J) (r j 0))‖ ≤
      M * Real.exp (max ω 0 * h) * M_m / (((m + 2).factorial : ℝ)) * h ^ (m + 2) := by
  dsimp only; set J := ODE.rosenbrockJacobian F (u tₙ)
  let poly : ℝ → E := fun s ↦ ∑ j ∈ Finset.range (m + 1), (s ^ j / (j.factorial : ℝ)) • r j 0
  have hpoly_int : ∫ s in (0 : ℝ)..h, NormedSpace.exp ((h - s) • J) (poly s) =
      ∑ j ∈ Finset.range (m + 1), (h ^ (j + 1)) • phiSeries (j + 1) (h • J) (r j 0) := by
    have hfin := banach_duhamelPolyForcing_eq J (m + 1) h (fun j : Fin (m + 1) ↦ r j 0)
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (h ^ (j + 1)) • phiSeries (j + 1) (h • J) (r j 0))]
      at hfin
    exact (intervalIntegral.integral_congr fun s _ ↦ congrArg _
      (Fin.sum_univ_eq_sum_range (fun j ↦ (s ^ j / (j.factorial : ℝ)) • r j 0) (m + 1)).symm).trans
      hfin
  have hcont_r0 : Continuous fun s : ℝ ↦ r 0 s :=
    ((continuous_rosenbrockRemainder_comp tₙ hu_ode hFcont).comp
      (show Continuous fun s : ℝ ↦ tₙ + s from continuous_const.add continuous_id)).congr
      fun s ↦ (hr0 s).symm
  have hcont_poly : Continuous poly :=
    continuous_finsetSum _ fun j _ ↦ ((continuous_pow j).div_const _).smul continuous_const
  have hexp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((h - s) • J) :=
    (differentiable_exp_smul_const ℝ J).continuous.comp (continuous_const.sub continuous_id)
  rw [show u (tₙ + h) - (NormedSpace.exp (h • J) (u tₙ) +
        ∑ j ∈ Finset.range (m + 1), (h ^ (j + 1)) • phiSeries (j + 1) (h • J) (r j 0)) =
      ∫ s in (0 : ℝ)..h, NormedSpace.exp ((h - s) • J) (r 0 s - poly s) by
    rw [duhamel_rosenbrock_eq tₙ h hu_ode hFcont, ← hpoly_int]
    simp_rw [← hr0]; rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      ((hexp_cont.clm_apply hcont_r0).intervalIntegrable 0 h)
      ((hexp_cont.clm_apply hcont_poly).intervalIntegrable 0 h)]
    exact intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm]
  have hrest : ∀ s ∈ Set.Ioc (0 : ℝ) h,
      ‖r 0 s - poly s‖ ≤ (M_m / ((m + 1).factorial : ℝ)) * s ^ (m + 1) := fun s hs ↦ by
    have hsub : Set.uIcc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) h := by
      rw [Set.uIcc_of_le hs.1.le]; exact Set.Icc_subset_Icc_right hs.2
    have htay := ODE.norm_sub_taylorSum_le_of_hasDerivAt (γ := r) (m := m) (τ := s) (M := M_m)
      (fun j hj t ht ↦ hderiv j hj t (hsub ht)) (hcont.mono hsub) (fun t ht ↦ hMm t (hsub ht))
    rw [abs_of_nonneg hs.1.le] at htay; exact htay.trans_eq (by ring)
  refine (norm_duhamel_integral_le_of_pow hh hM hexp hrest).trans_eq ?_
  rw [Nat.factorial_succ (m + 1), Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _),
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)]

private theorem norm_smul_phiSeries_sub_le {A : E →L[ℝ] E} {h M ω c : ℝ} {j : ℕ}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hc : 0 ≤ c)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖NormedSpace.exp (s • A)‖ ≤ M * Real.exp (ω * s)) :
    ‖c • phiSeries j (h • A) - phiSeries (j + 1) (h • A)‖ ≤
      M * Real.exp (max ω 0 * h) * (c / (j.factorial : ℝ) + 1 / ((j + 1).factorial : ℝ)) := by
  have hj := norm_phiSeries_smul_le_of_norm_exp_le hM hh hexp j
  have hj1 := norm_phiSeries_smul_le_of_norm_exp_le hM hh hexp (j + 1)
  exact ((norm_sub_le _ _).trans (by
    simpa [norm_smul, Real.norm_of_nonneg hc] using
      add_le_add (mul_le_mul_of_nonneg_left hj hc) hj1)).trans_eq (by ring)

private theorem smul_phiSeries_sub_comm_mul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {c₁ c₂ : ℝ} {j₁ j₂ : ℕ} (Z : 𝔸) :
    Z * (c₁ • phiSeries j₁ Z - c₂ • phiSeries j₂ Z) =
      (c₁ • phiSeries j₁ Z - c₂ • phiSeries j₂ Z) * Z := by
  rw [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    Algebra.smul_mul_assoc, (commute_phiSeries_self j₁ Z).symm.eq,
    (commute_phiSeries_self j₂ Z).symm.eq]

omit [CompleteSpace E] in
private theorem norm_sub_le_of_split {x y a b₁ b₂ b₃ : ℝ} {vx vy va vd₁ vd₂ : E}
    (h1 : vx - va = x • vd₁ + y • vd₂) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb1 : ‖vd₁‖ ≤ b₁) (hb2 : ‖vd₂‖ ≤ b₂) (hduh : ‖vy - va‖ ≤ b₃)
    (hsum : x * b₁ + y * b₂ + b₃ = a) : ‖vx - vy‖ ≤ a := by
  rw [show vx - vy = (vx - va) - (vy - va) by abel]
  refine ((norm_sub_le _ _).trans (add_le_add ?_ hduh)).trans_eq hsum
  rw [h1]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hx, Real.norm_of_nonneg hy]
  exact add_le_add (mul_le_mul_of_nonneg_left hb1 hx) (mul_le_mul_of_nonneg_left hb2 hy)

/-- **Exact Duhamel local error identity for exponential Rosenbrock–Euler (`EPI2`)**:
$u(t_n + h) - \Phi_{\mathrm{EPI2}, F, h}(u(t_n)) =
  \int_0^h \exp((h - s) J_n)\bigl(N_n(u(t_n + s)) - N_n(u(t_n))\bigr)\,ds$. -/
theorem rosenbrockEuler_exact_sub_step {F : E → E} {u : ℝ → E} (tₙ h : ℝ)
    (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t) (hFcont : Continuous fun t ↦ F (u t)) :
    u (tₙ + h) - rosenbrockEulerTableau.step F h (u tₙ) =
      ∫ s in (0 : ℝ)..h, NormedSpace.exp ((h - s) • ODE.rosenbrockJacobian F (u tₙ))
        (ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + s)) -
          ODE.rosenbrockRemainder F (u tₙ) (u tₙ)) := by
  set J := ODE.rosenbrockJacobian F (u tₙ); set N := ODE.rosenbrockRemainder F (u tₙ)
  have hstep : rosenbrockEulerTableau.step F h (u tₙ) = NormedSpace.exp (h • J) (u tₙ) +
      ∫ s in (0 : ℝ)..h, NormedSpace.exp ((h - s) • J) (N (u tₙ)) := by
    rw [rosenbrockEulerTableau_step, rosenbrock_euler_quadrature_eq]
    exact congrArg _ (by simpa using (banach_duhamelMonomialIntegral_eq J 0 h (N (u tₙ))).symm)
  have hexp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((h - s) • J) :=
    (differentiable_exp_smul_const ℝ J).continuous.comp (continuous_const.sub continuous_id)
  have hN_cont : Continuous fun s : ℝ ↦ N (u (tₙ + s)) :=
    (continuous_rosenbrockRemainder_comp tₙ hu_ode hFcont).comp
      (show Continuous fun s : ℝ ↦ tₙ + s from continuous_const.add continuous_id)
  rw [duhamel_rosenbrock_eq tₙ h hu_ode hFcont, hstep, add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub ((hexp_cont.clm_apply hN_cont).intervalIntegrable 0 h)
      ((hexp_cont.clm_apply continuous_const).intervalIntegrable 0 h)]
  exact intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm

/-- **Stiffness-independent $O(h^3)$ local truncation error for `EPI2` (`rosenbrockEulerTableau`)**:
under `‖exp (s • J_n)‖ ≤ M * exp (ω * s)` and `‖g₂ s‖ ≤ M₂` on `[0, h]`,
`‖rosenbrockEulerTableau.step F h (u tₙ) - u (tₙ + h)‖ ≤ M * exp (max ω 0 * h) * M₂ / 6 * h ^ 3`,
completely independent of `‖J_n‖`. -/
theorem norm_rosenbrockEuler_step_sub_exact_le {F : E → E} {u g₁ g₂ : ℝ → E}
    {tₙ h M ω M₂ : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hFdiff : DifferentiableAt ℝ F (u tₙ))
    (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t) (hFcont : Continuous fun t ↦ F (u t))
    (hderiv₁ : ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt (fun r ↦ ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + r))) (g₁ s) s)
    (hderiv₂ : ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt g₁ (g₂ s) s)
    (hcont₂ : ContinuousOn g₂ (Set.Icc (0 : ℝ) h)) (hM₂ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖g₂ s‖ ≤ M₂)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u tₙ))‖ ≤ M * Real.exp (ω * s)) :
    ‖rosenbrockEulerTableau.step F h (u tₙ) - u (tₙ + h)‖ ≤
      M * Real.exp (max ω 0 * h) * M₂ / 6 * h ^ 3 := by
  rw [norm_sub_rev, rosenbrockEuler_exact_sub_step tₙ h hu_ode hFcont]
  have hrem : ∀ s ∈ Set.Ioc (0 : ℝ) h,
      ‖ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + s)) -
          ODE.rosenbrockRemainder F (u tₙ) (u tₙ)‖ ≤ (M₂ / 2) * s ^ 2 := fun s hs ↦ by
    have hsub : Set.uIcc (0 : ℝ) s ⊆ Set.Icc (0 : ℝ) h := by
      rw [Set.uIcc_of_le hs.1.le]; exact Set.Icc_subset_Icc_right hs.2
    have hq := ODE.norm_rosenbrockRemainder_comp_sub_le hFdiff (hu_ode tₙ).differentiableAt
      (fun r hr ↦ hderiv₁ r (hsub hr)) (fun r hr ↦ hderiv₂ r (hsub hr))
      (hcont₂.mono hsub) (fun r hr ↦ hM₂ r (hsub hr))
    rw [abs_of_nonneg hs.1.le] at hq; exact hq.trans_eq (by ring)
  refine (norm_duhamel_integral_le_of_pow hh hM hexp hrem).trans_eq ?_; push_cast; ring

/-- **Stiff global $O(h^2)$ convergence theorem for `EPI2` (`rosenbrockEulerTableau`)**: combining
the stiffness-independent $O(h^3)$ local error bound with `(1 + L * h)`-stability yields global
second-order convergence with error constant independent of `‖J_n‖`. -/
theorem norm_rosenbrockEuler_trajectory_sub_le {F : E → E} {u : ℝ → E} {g₁ g₂ : ℕ → ℝ → E}
    {u₀ : E} {h L M ω M₂ : ℝ} {N : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hM : 0 ≤ M) (hM₂_nonneg : 0 ≤ M₂)
    (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t) (hFcont : Continuous fun t ↦ F (u t))
    (hFdiff : ∀ n < N, DifferentiableAt ℝ F (u ((n : ℝ) * h)))
    (hderiv₁ : ∀ n < N, ∀ s ∈ Set.Icc (0 : ℝ) h,
      HasDerivAt (fun r ↦ ODE.rosenbrockRemainder F (u ((n : ℝ) * h)) (u ((n : ℝ) * h + r)))
        (g₁ n s) s)
    (hderiv₂ : ∀ n < N, ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (g₁ n) (g₂ n s) s)
    (hcont₂ : ∀ n < N, ContinuousOn (g₂ n) (Set.Icc (0 : ℝ) h))
    (hM₂ : ∀ n < N, ∀ s ∈ Set.Icc (0 : ℝ) h, ‖g₂ n s‖ ≤ M₂)
    (hexp : ∀ n < N, ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u ((n : ℝ) * h)))‖ ≤ M * Real.exp (ω * s))
    (hstab : ∀ n < N,
      ‖rosenbrockEulerTableau.step F h (rosenbrockEulerTableau.trajectory F h u₀ n) -
          rosenbrockEulerTableau.step F h (u ((n : ℝ) * h))‖ ≤
        (1 + L * h) * ‖rosenbrockEulerTableau.trajectory F h u₀ n - u ((n : ℝ) * h)‖)
    {n : ℕ} (hn : n ≤ N) :
    ‖rosenbrockEulerTableau.trajectory F h u₀ n - u ((n : ℝ) * h)‖ ≤
      Real.exp (L * ((n : ℝ) * h)) *
        (‖u₀ - u 0‖ + ((n : ℝ) * h) * (M * Real.exp (max ω 0 * h) * M₂ / 6) * h ^ 2) :=
  rosenbrockEulerTableau.norm_trajectory_sub_le (p := 2) hh hL (by positivity)
    (fun k hk ↦ by
      rw [show ((k : ℝ) + 1) * h = (k : ℝ) * h + h by ring]
      exact norm_rosenbrockEuler_step_sub_exact_le hh hM (hFdiff k hk) hu_ode hFcont
        (hderiv₁ k hk) (hderiv₂ k hk) (hcont₂ k hk) (hM₂ k hk) (hexp k hk)) hstab hn

/-! ### 3. Order-4 Duhamel Expansion and Stiff Convergence of `pexprb43` and `exprb42` -/

/-- **Fourth-order Banach-space Duhamel expansion** along an exact ODE solution `u` with dynamic
Rosenbrock remainder curve `r 0 s = N_n(u(t_n + s))`: because `r 1 0 = 0`, the $O(h^2)$ term
vanishes identically and the remaining Bochner error is bounded by
`M * exp (max ω 0 * h) * M₄ / 120 * h ^ 5`, independent of `‖J_n‖`. -/
theorem duhamel_order4_sub_le {F : E → E} {u : ℝ → E} {r : ℕ → ℝ → E} {tₙ h M ω M₄ : ℝ}
    (hh : 0 ≤ h) (hM : 0 ≤ M) (hFdiff : DifferentiableAt ℝ F (u tₙ))
    (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t) (hFcont : Continuous fun t ↦ F (u t))
    (hr0 : ∀ s, r 0 s = ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + s)))
    (hderiv : ∀ j < 4, ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (r j) (r (j + 1) s) s)
    (hcont4 : ContinuousOn (r 4) (Set.Icc (0 : ℝ) h)) (hM₄ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r 4 s‖ ≤ M₄)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u tₙ))‖ ≤ M * Real.exp (ω * s)) :
    let J := ODE.rosenbrockJacobian F (u tₙ)
    ‖u (tₙ + h) - (NormedSpace.exp (h • J) (u tₙ) + h • phiSeries 1 (h • J) (r 0 0) +
        (h ^ 3) • phiSeries 3 (h • J) (r 2 0) + (h ^ 4) • phiSeries 4 (h • J) (r 3 0))‖ ≤
      M * Real.exp (max ω 0 * h) * M₄ / 120 * h ^ 5 := by
  dsimp only
  have hr10 := deriv_zero_of_rosenbrockRemainder_chain hFdiff (hu_ode tₙ).differentiableAt hr0
    (hderiv 0 (by omega) 0 ⟨le_rfl, hh⟩)
  simpa [Finset.sum_range_succ, hr10, Nat.factorial, add_assoc] using
    duhamel_taylor_sub_le (m := 3) hh hM hu_ode hFcont hr0 hderiv hcont4 hM₄ hexp

private theorem norm_rosenbrockEuler_stageDefect_sub_taylor3_le {F : E → E} {u : ℝ → E}
    {r : ℕ → ℝ → E} {tₙ h c M ω L₂ R M₂ M₄ : ℝ} (hh : 0 ≤ h) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hM : 0 ≤ M) (hL₂_nonneg : 0 ≤ L₂) (hR : 0 ≤ R) (hFdiff : DifferentiableAt ℝ F (u tₙ))
    (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t) (hFcont : Continuous fun t ↦ F (u t))
    (hr0 : ∀ s, r 0 s = ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + s)))
    (hderiv : ∀ j < 4, ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (r j) (r (j + 1) s) s)
    (hcont4 : ContinuousOn (r 4) (Set.Icc (0 : ℝ) h))
    (hM₂ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r 2 s‖ ≤ M₂) (hM₄ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r 4 s‖ ≤ M₄)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u tₙ))‖ ≤ M * Real.exp (ω * s))
    (hdiff_ball : ∀ z ∈ Metric.closedBall (u tₙ) (R * h), DifferentiableAt ℝ F z)
    (hL₂ : ∀ z ∈ Metric.closedBall (u tₙ) (R * h),
      ‖fderiv ℝ F z - fderiv ℝ F (u tₙ)‖ ≤ L₂ * ‖z - u tₙ‖)
    (hu_ball : u (tₙ + c * h) ∈ Metric.closedBall (u tₙ) (R * h))
    (hU_ball : rosenbrockEulerTableau.step F (c * h) (u tₙ) ∈ Metric.closedBall (u tₙ) (R * h)) :
    let U := rosenbrockEulerTableau.step F (c * h) (u tₙ)
    ‖(ODE.rosenbrockRemainder F (u tₙ) U - ODE.rosenbrockRemainder F (u tₙ) (u tₙ)) -
        (((c * h) ^ 2 / 2) • r 2 0 + ((c * h) ^ 3 / 6) • r 3 0)‖ ≤
      (L₂ * R * (M * Real.exp (max ω 0 * h)) * M₂ / 6 * c ^ 3 + M₄ / 24 * c ^ 4) * h ^ 4 := by
  dsimp only; set U := rosenbrockEulerTableau.step F (c * h) (u tₙ)
  set N := ODE.rosenbrockRemainder F (u tₙ)
  have hch0 : 0 ≤ c * h := mul_nonneg hc0 hh; have hch_le : c * h ≤ h := by nlinarith
  have hsub : Set.Icc (0 : ℝ) (c * h) ⊆ Set.Icc (0 : ℝ) h := Set.Icc_subset_Icc_right hch_le
  have hM₂_nonneg : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ 0 ⟨le_rfl, hh⟩)
  have hr10 := deriv_zero_of_rosenbrockRemainder_chain hFdiff (hu_ode tₙ).differentiableAt hr0
    (hderiv 0 (by omega) 0 ⟨le_rfl, hh⟩)
  have hU_err : ‖U - u (tₙ + c * h)‖ ≤ M * Real.exp (max ω 0 * h) * M₂ / 6 * (c * h) ^ 3 :=
    (norm_rosenbrockEuler_step_sub_exact_le hch0 hM hFdiff hu_ode hFcont
      (fun s hs ↦ by
        have := hderiv 0 (by omega) s (hsub hs)
        rwa [show r 0 = fun τ ↦ N (u (tₙ + τ)) from funext hr0] at this)
      (fun s hs ↦ hderiv 1 (by omega) s (hsub hs))
      (fun s hs ↦ (hderiv 2 (by omega) s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hM₂ s (hsub hs)) (fun s hs ↦ hexp s (hsub hs))).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hch_le
          (le_max_right ω 0))) hM) hM₂_nonneg) (by norm_num)) (pow_nonneg hch0 3))
  have hLip : ‖N U - N (u (tₙ + c * h))‖ ≤
      L₂ * R * (M * Real.exp (max ω 0 * h)) * M₂ / 6 * c ^ 3 * h ^ 4 :=
    (ODE.norm_rosenbrockRemainder_sub_le hdiff_ball hL₂ hU_ball hu_ball).trans
      ((mul_le_mul_of_nonneg_left hU_err (by positivity)).trans_eq (by ring))
  have hTay : ‖(N (u (tₙ + c * h)) - N (u tₙ)) -
        (((c * h) ^ 2 / 2) • r 2 0 + ((c * h) ^ 3 / 6) • r 3 0)‖ ≤ M₄ / 24 * c ^ 4 * h ^ 4 := by
    have hsub_u : Set.uIcc (0 : ℝ) (c * h) ⊆ Set.Icc (0 : ℝ) h := by
      rw [Set.uIcc_of_le hch0]; exact hsub
    have h1 := ODE.norm_sub_taylorSum_le_of_hasDerivAt (γ := r) (m := 3) (τ := c * h) (M := M₄)
      (fun j hj s hs ↦ hderiv j hj s (hsub_u hs)) (hcont4.mono hsub_u)
      (fun s hs ↦ hM₄ s (hsub_u hs))
    rw [abs_of_nonneg hch0] at h1
    have hsum : (∑ j ∈ Finset.range 4, ((c * h) ^ j / (j.factorial : ℝ)) • r j 0) =
        N (u tₙ) + (((c * h) ^ 2 / 2) • r 2 0 + ((c * h) ^ 3 / 6) • r 3 0) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial, Nat.cast_one, div_one, one_smul, hr10, smul_zero, add_zero, hr0]
      norm_num [Nat.succ_eq_add_one]; abel
    rw [hr0, hsum, ← sub_sub] at h1; refine h1.trans_eq ?_; norm_num [Nat.factorial]; ring
  calc ‖(N U - N (u tₙ)) - (((c * h) ^ 2 / 2) • r 2 0 + ((c * h) ^ 3 / 6) • r 3 0)‖
      = ‖(N U - N (u (tₙ + c * h))) + ((N (u (tₙ + c * h)) - N (u tₙ)) -
          (((c * h) ^ 2 / 2) • r 2 0 + ((c * h) ^ 3 / 6) • r 3 0))‖ := by abel_nf
    _ ≤ _ := ((norm_add_le _ _).trans (add_le_add hLip hTay)).trans_eq (by ring)

private theorem norm_phiWeight_eval_le_of_scale_one (w : PhiWeight) (hw : w.HasNonnegScales)
    {A : E →L[ℝ] E} {M ω h C : ℝ} (hM : 0 ≤ M) (hh : 0 ≤ h)
    (hmax : w.maxScale = 1) (hcb : w.coeffBound = C)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖NormedSpace.exp (s • A)‖ ≤ M * Real.exp (ω * s)) :
    ‖w.eval (h • A)‖ ≤ M * Real.exp (max ω 0 * h) * C := by
  simpa only [hmax, one_mul, hcb] using
    PhiWeight.norm_eval_smul_le_of_norm_exp_le w hw hM hh (by simpa only [hmax, one_mul] using hexp)

omit [CompleteSpace E] in
private theorem pexprb43_weight_order_conds (Z : E →L[ℝ] E) :
    ((1 / 2 : ℝ) ^ 2) • (pexprb43Tableau.b 1).eval Z +
        (1 : ℝ) ^ 2 • (pexprb43Tableau.b 2).eval Z = (2 : ℝ) • phiSeries 3 Z ∧
      ((1 / 2 : ℝ) ^ 3) • (pexprb43Tableau.b 1).eval Z +
        (1 : ℝ) ^ 3 • (pexprb43Tableau.b 2).eval Z = (6 : ℝ) • phiSeries 4 Z := by
  simp only [pexprb43Tableau_b_one, pexprb43Tableau_b_two, PhiWeight.eval_add, PhiWeight.eval_phi,
    one_smul, smul_add, smul_smul]; constructor <;> module

/-- **Strong stiff $O(h^5)$ local truncation error for `pexprb43` (`pexprb43Tableau`)**: strong
order-4 conditions cancel both $O(h^3)$ and $O(h^4)$ remainder terms identically in operator norm,
yielding a local error bound completely independent of `‖J_n‖`. -/
theorem norm_pexprb43_step_sub_exact_le {F : E → E} {u : ℝ → E} {r : ℕ → ℝ → E}
    {tₙ h M ω L₂ R M₂ M₄ : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hL₂_nonneg : 0 ≤ L₂) (hR : 0 ≤ R)
    (hFdiff : DifferentiableAt ℝ F (u tₙ)) (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t)
    (hFcont : Continuous fun t ↦ F (u t))
    (hr0 : ∀ s, r 0 s = ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + s)))
    (hderiv : ∀ j < 4, ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (r j) (r (j + 1) s) s)
    (hcont4 : ContinuousOn (r 4) (Set.Icc (0 : ℝ) h))
    (hM₂ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r 2 s‖ ≤ M₂) (hM₄ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r 4 s‖ ≤ M₄)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u tₙ))‖ ≤ M * Real.exp (ω * s))
    (hdiff_ball : ∀ z ∈ Metric.closedBall (u tₙ) (R * h), DifferentiableAt ℝ F z)
    (hL₂ : ∀ z ∈ Metric.closedBall (u tₙ) (R * h),
      ‖fderiv ℝ F z - fderiv ℝ F (u tₙ)‖ ≤ L₂ * ‖z - u tₙ‖)
    (hu1_ball : u (tₙ + (1 / 2 : ℝ) * h) ∈ Metric.closedBall (u tₙ) (R * h))
    (hu2_ball : u (tₙ + h) ∈ Metric.closedBall (u tₙ) (R * h))
    (hU1_ball : pexprb43Tableau.stage F h (u tₙ) 1 ∈ Metric.closedBall (u tₙ) (R * h))
    (hU2_ball : pexprb43Tableau.stage F h (u tₙ) 2 ∈ Metric.closedBall (u tₙ) (R * h)) :
    let Eω := M * Real.exp (max ω 0 * h)
    ‖pexprb43Tableau.step F h (u tₙ) - u (tₙ + h)‖ ≤
      Eω * (17 / 72 * L₂ * R * Eω * M₂ + 53 / 960 * M₄) * h ^ 5 := by
  dsimp only; set J := ODE.rosenbrockJacobian F (u tₙ); set Eω := M * Real.exp (max ω 0 * h)
  set D₁ := pexprb43Tableau.stageDefect F h (u tₙ) 1
  set D₂ := pexprb43Tableau.stageDefect F h (u tₙ) 2
  set T₁ : E := (((1 / 2 : ℝ) * h) ^ 2 / 2) • r 2 0 + (((1 / 2 : ℝ) * h) ^ 3 / 6) • r 3 0
  set T₂ : E := (h ^ 2 / 2) • r 2 0 + (h ^ 3 / 6) • r 3 0
  set δ₁ : E := D₁ - T₁; set δ₂ : E := D₂ - T₂
  have hEω_nonneg : 0 ≤ Eω := mul_nonneg hM (Real.exp_nonneg _)
  have hst1 : pexprb43Tableau.stage F h (u tₙ) 1 =
      rosenbrockEulerTableau.step F ((1 / 2 : ℝ) * h) (u tₙ) := by
    rw [pexprb43Tableau_stage_one, rosenbrockEulerTableau_step]
  have hst2 : pexprb43Tableau.stage F h (u tₙ) 2 = rosenbrockEulerTableau.step F h (u tₙ) := by
    rw [pexprb43Tableau_stage_two, rosenbrockEulerTableau_step]
  have hδ₁ : ‖δ₁‖ ≤
      (L₂ * R * Eω * M₂ / 6 * (1 / 2 : ℝ) ^ 3 + M₄ / 24 * (1 / 2 : ℝ) ^ 4) * h ^ 4 := by
    simpa only [δ₁, D₁, T₁, ExpRosenbrockTableau.stageDefect_def, hst1] using
      norm_rosenbrockEuler_stageDefect_sub_taylor3_le (c := 1 / 2) hh (by norm_num) (by norm_num)
        hM hL₂_nonneg hR hFdiff hu_ode hFcont hr0 hderiv hcont4 hM₂ hM₄ hexp hdiff_ball hL₂
        hu1_ball (hst1 ▸ hU1_ball)
  have hδ₂ : ‖δ₂‖ ≤ (L₂ * R * Eω * M₂ / 6 * (1 : ℝ) ^ 3 + M₄ / 24 * (1 : ℝ) ^ 4) * h ^ 4 := by
    simpa only [δ₂, D₂, T₂, ExpRosenbrockTableau.stageDefect_def, hst2, one_mul] using
      norm_rosenbrockEuler_stageDefect_sub_taylor3_le (c := 1) hh zero_le_one le_rfl
        hM hL₂_nonneg hR hFdiff hu_ode hFcont hr0 hderiv hcont4 hM₂ hM₄ hexp hdiff_ball hL₂
        (by simpa only [one_mul] using hu2_ball) (by simpa only [one_mul] using (hst2 ▸ hU2_ball))
  have hb1 := norm_phiWeight_eval_le_of_scale_one (pexprb43Tableau.b 1)
    (pexprb43Tableau_hasNonnegScales.2 1) hM hh (C := 14 / 3)
    (by rw [pexprb43Tableau_b_one, PhiWeight.maxScale_def]; norm_num)
    (by rw [pexprb43Tableau_b_one, PhiWeight.coeffBound_def]; norm_num [Nat.factorial]) hexp
  have hb2 := norm_phiWeight_eval_le_of_scale_one (pexprb43Tableau.b 2)
    (pexprb43Tableau_hasNonnegScales.2 2) hM hh (C := 5 / 6)
    (by rw [pexprb43Tableau_b_two, PhiWeight.maxScale_def]; norm_num)
    (by rw [pexprb43Tableau_b_two, PhiWeight.coeffBound_def]; norm_num [Nat.factorial]) hexp
  obtain ⟨hcond1, hcond2⟩ := pexprb43_weight_order_conds (h • J)
  set approx : E := NormedSpace.exp (h • J) (u tₙ) + h • phiSeries 1 (h • J) (r 0 0) +
    (h ^ 3) • phiSeries 3 (h • J) (r 2 0) + (h ^ 4) • phiSeries 4 (h • J) (r 3 0)
  have hstep_decomp : pexprb43Tableau.step F h (u tₙ) - approx =
      h • ((pexprb43Tableau.b 1).eval (h • J) δ₁) +
        h • ((pexprb43Tableau.b 2).eval (h • J) δ₂) := by
    have hstep_eq : pexprb43Tableau.step F h (u tₙ) =
        NormedSpace.exp (h • J) (u tₙ) + h • phiSeries 1 (h • J) (r 0 0) +
          h • ((pexprb43Tableau.b 1).eval (h • J) D₁ + (pexprb43Tableau.b 2).eval (h • J) D₂) := by
      rw [ExpRosenbrockTableau.step_def, Fin.sum_univ_three, rosenbrock_euler_quadrature_eq,
        show r 0 0 = ODE.rosenbrockRemainder F (u tₙ) (u tₙ) by simpa using hr0 0]; simp [D₁, D₂, J]
    have hr2 : h • ((pexprb43Tableau.b 1).eval (h • J) ((((1 / 2 : ℝ) * h) ^ 2 / 2) • r 2 0) +
          (pexprb43Tableau.b 2).eval (h • J) ((h ^ 2 / 2) • r 2 0)) =
        (h ^ 3) • phiSeries 3 (h • J) (r 2 0) := by
      have hc := congrArg (fun T : E →L[ℝ] E ↦ (h ^ 3 / 2) • T (r 2 0)) hcond1
      simp only [add_apply, smul_apply, smul_add, smul_smul] at hc
      rw [map_smul, map_smul, smul_add, smul_smul, smul_smul]; convert hc using 2 <;> ring_nf
    have hr3 : h • ((pexprb43Tableau.b 1).eval (h • J) ((((1 / 2 : ℝ) * h) ^ 3 / 6) • r 3 0) +
          (pexprb43Tableau.b 2).eval (h • J) ((h ^ 3 / 6) • r 3 0)) =
        (h ^ 4) • phiSeries 4 (h • J) (r 3 0) := by
      have hc := congrArg (fun T : E →L[ℝ] E ↦ (h ^ 4 / 6) • T (r 3 0)) hcond2
      simp only [add_apply, smul_apply, smul_add, smul_smul] at hc
      rw [map_smul, map_smul, smul_add, smul_smul, smul_smul]; convert hc using 2 <;> ring_nf
    rw [hstep_eq, show D₁ = T₁ + δ₁ by simp [δ₁], show D₂ = T₂ + δ₂ by simp [δ₂]]
    simp only [T₁, T₂, map_add, smul_add]; rw [smul_add] at hr2 hr3
    dsimp only [approx]; rw [← hr2, ← hr3]; abel
  exact norm_sub_le_of_split hstep_decomp hh hh
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hb1 hδ₁ (norm_nonneg _) (by positivity)))
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hb2 hδ₂ (norm_nonneg _) (by positivity)))
    (duhamel_order4_sub_le hh hM hFdiff hu_ode hFcont hr0 hderiv hcont4 hM₄ hexp) (by ring)

/-- **Stiff global $O(h^4)$ convergence theorem for `pexprb43` (`pexprb43Tableau`)**: combining
strong stiff $O(h^5)$ local truncation error with `(1 + L * h)`-stability yields global fourth-order
convergence independent of `‖J_n‖`. -/
theorem norm_pexprb43_trajectory_sub_le {F : E → E} {u : ℝ → E} {r : ℕ → ℕ → ℝ → E}
    {u₀ : E} {h L M ω L₂ R M₂ M₄ : ℝ} {N : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hL₂_nonneg : 0 ≤ L₂) (hR : 0 ≤ R) (hM₂_nonneg : 0 ≤ M₂) (hM₄_nonneg : 0 ≤ M₄)
    (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t) (hFcont : Continuous fun t ↦ F (u t))
    (hFdiff : ∀ n < N, DifferentiableAt ℝ F (u ((n : ℝ) * h)))
    (hr0 : ∀ n < N, ∀ s,
      r n 0 s = ODE.rosenbrockRemainder F (u ((n : ℝ) * h)) (u ((n : ℝ) * h + s)))
    (hderiv : ∀ n < N, ∀ j < 4, ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (r n j) (r n (j + 1) s) s)
    (hcont4 : ∀ n < N, ContinuousOn (r n 4) (Set.Icc (0 : ℝ) h))
    (hM₂ : ∀ n < N, ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r n 2 s‖ ≤ M₂)
    (hM₄ : ∀ n < N, ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r n 4 s‖ ≤ M₄)
    (hexp : ∀ n < N, ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u ((n : ℝ) * h)))‖ ≤ M * Real.exp (ω * s))
    (hdiff_ball : ∀ n < N, ∀ z ∈ Metric.closedBall (u ((n : ℝ) * h)) (R * h),
      DifferentiableAt ℝ F z)
    (hL₂ : ∀ n < N, ∀ z ∈ Metric.closedBall (u ((n : ℝ) * h)) (R * h),
      ‖fderiv ℝ F z - fderiv ℝ F (u ((n : ℝ) * h))‖ ≤ L₂ * ‖z - u ((n : ℝ) * h)‖)
    (hu1_ball : ∀ n < N,
      u ((n : ℝ) * h + (1 / 2 : ℝ) * h) ∈ Metric.closedBall (u ((n : ℝ) * h)) (R * h))
    (hu2_ball : ∀ n < N, u ((n : ℝ) * h + h) ∈ Metric.closedBall (u ((n : ℝ) * h)) (R * h))
    (hU1_ball : ∀ n < N,
      pexprb43Tableau.stage F h (u ((n : ℝ) * h)) 1 ∈ Metric.closedBall (u ((n : ℝ) * h)) (R * h))
    (hU2_ball : ∀ n < N,
      pexprb43Tableau.stage F h (u ((n : ℝ) * h)) 2 ∈ Metric.closedBall (u ((n : ℝ) * h)) (R * h))
    (hstab : ∀ n < N,
      ‖pexprb43Tableau.step F h (pexprb43Tableau.trajectory F h u₀ n) -
          pexprb43Tableau.step F h (u ((n : ℝ) * h))‖ ≤
        (1 + L * h) * ‖pexprb43Tableau.trajectory F h u₀ n - u ((n : ℝ) * h)‖)
    {n : ℕ} (hn : n ≤ N) :
    let Eω := M * Real.exp (max ω 0 * h)
    ‖pexprb43Tableau.trajectory F h u₀ n - u ((n : ℝ) * h)‖ ≤
      Real.exp (L * ((n : ℝ) * h)) * (‖u₀ - u 0‖ +
        ((n : ℝ) * h) * (Eω * (17 / 72 * L₂ * R * Eω * M₂ + 53 / 960 * M₄)) * h ^ 4) :=
  pexprb43Tableau.norm_trajectory_sub_le (p := 4) hh hL (by positivity) (fun k hk ↦ by
    rw [show ((k : ℝ) + 1) * h = (k : ℝ) * h + h by ring]
    exact norm_pexprb43_step_sub_exact_le hh hM hL₂_nonneg hR (hFdiff k hk) hu_ode hFcont (hr0 k hk)
      (hderiv k hk) (hcont4 k hk) (hM₂ k hk) (hM₄ k hk) (hexp k hk) (hdiff_ball k hk) (hL₂ k hk)
      (hu1_ball k hk) (hu2_ball k hk) (hU1_ball k hk) (hU2_ball k hk)) hstab hn

/-- **Exact Banach-algebra factorization of the weakened stiff order-4 defect for `exprb42`**:
$(\frac{3}{4})^3 b_1(Z) - 6 \varphi_4(Z) = Z \bigl(\frac{3}{2} \varphi_4(Z) - 6 \varphi_5(Z)\bigr)$
in every real Banach algebra $\mathbb{A}$. -/
theorem exprb42_weak_cond2_factorization {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (Z : 𝔸) :
    ((3 / 4 : ℝ) ^ 3) • (exprb42Tableau.b 1).eval Z - (6 : ℝ) • phiSeries 4 Z =
      Z * ((3 / 2 : ℝ) • phiSeries 4 Z - (6 : ℝ) • phiSeries 5 Z) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have h4 := mul_phiSeries_succ 3 Z; have h5 := mul_phiSeries_succ 4 Z
  rw [← inv_natCast_smul_eq ℝ ℚ (Nat.factorial 3) (1 : 𝔸)] at h4
  rw [← inv_natCast_smul_eq ℝ ℚ (Nat.factorial 4) (1 : 𝔸)] at h5
  rw [exprb42Tableau_b_one, PhiWeight.eval_phi, one_smul, smul_smul, mul_sub,
    Algebra.mul_smul_comm, Algebra.mul_smul_comm, h4, h5, smul_sub, smul_sub, smul_smul, smul_smul]
  norm_num [Nat.factorial]

/-- **Superconvergent stiff $O(h^5)$ local truncation error for `exprb42` (`exprb42Tableau`)**:
under `‖J_n (r 3 0)‖ ≤ M_J3`, `exprb42_weak_cond2_factorization` turns the weakened order-4 defect
into an extra factor of $h$, yielding an $O(h^5)$ local bound completely independent of `‖J_n‖`. -/
theorem norm_exprb42_step_sub_exact_le {F : E → E} {u : ℝ → E} {r : ℕ → ℝ → E}
    {tₙ h M ω L₂ R M₂ M₄ M_J3 : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hL₂_nonneg : 0 ≤ L₂) (hR : 0 ≤ R)
    (hFdiff : DifferentiableAt ℝ F (u tₙ)) (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t)
    (hFcont : Continuous fun t ↦ F (u t))
    (hr0 : ∀ s, r 0 s = ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + s)))
    (hderiv : ∀ j < 4, ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (r j) (r (j + 1) s) s)
    (hcont4 : ContinuousOn (r 4) (Set.Icc (0 : ℝ) h))
    (hM₂ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r 2 s‖ ≤ M₂) (hM₄ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r 4 s‖ ≤ M₄)
    (hMJ3 : ‖ODE.rosenbrockJacobian F (u tₙ) (r 3 0)‖ ≤ M_J3)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u tₙ))‖ ≤ M * Real.exp (ω * s))
    (hdiff_ball : ∀ z ∈ Metric.closedBall (u tₙ) (R * h), DifferentiableAt ℝ F z)
    (hL₂ : ∀ z ∈ Metric.closedBall (u tₙ) (R * h),
      ‖fderiv ℝ F z - fderiv ℝ F (u tₙ)‖ ≤ L₂ * ‖z - u tₙ‖)
    (hu1_ball : u (tₙ + (3 / 4 : ℝ) * h) ∈ Metric.closedBall (u tₙ) (R * h))
    (hU1_ball : exprb42Tableau.stage F h (u tₙ) 1 ∈ Metric.closedBall (u tₙ) (R * h)) :
    let Eω := M * Real.exp (max ω 0 * h)
    ‖exprb42Tableau.step F h (u tₙ) - u (tₙ + h)‖ ≤
      Eω * (L₂ * R * Eω * M₂ / 24 + 31 / 1920 * M₄ + 3 / 160 * M_J3) * h ^ 5 := by
  dsimp only; set J := ODE.rosenbrockJacobian F (u tₙ); set Z : E →L[ℝ] E := h • J
  set Eω := M * Real.exp (max ω 0 * h); set D₁ := exprb42Tableau.stageDefect F h (u tₙ) 1
  set T₁ : E := (((3 / 4 : ℝ) * h) ^ 2 / 2) • r 2 0 + (((3 / 4 : ℝ) * h) ^ 3 / 6) • r 3 0
  set δ₁ : E := D₁ - T₁; have hEω_nonneg : 0 ≤ Eω := mul_nonneg hM (Real.exp_nonneg _)
  have hst1 : exprb42Tableau.stage F h (u tₙ) 1 =
      rosenbrockEulerTableau.step F ((3 / 4 : ℝ) * h) (u tₙ) := by
    rw [exprb42Tableau_stage_one, rosenbrockEulerTableau_step]
  have hδ₁ : ‖δ₁‖ ≤
      (L₂ * R * Eω * M₂ / 6 * (3 / 4 : ℝ) ^ 3 + M₄ / 24 * (3 / 4 : ℝ) ^ 4) * h ^ 4 := by
    simpa only [δ₁, D₁, T₁, ExpRosenbrockTableau.stageDefect_def, hst1] using
      norm_rosenbrockEuler_stageDefect_sub_taylor3_le (c := 3 / 4) hh (by norm_num) (by norm_num)
        hM hL₂_nonneg hR hFdiff hu_ode hFcont hr0 hderiv hcont4 hM₂ hM₄ hexp hdiff_ball hL₂
        hu1_ball (hst1 ▸ hU1_ball)
  have hb1 := norm_phiWeight_eval_le_of_scale_one (exprb42Tableau.b 1)
    (exprb42Tableau_hasNonnegScales.2 1) hM hh (C := 16 / 27)
    (by rw [exprb42Tableau_b_one, PhiWeight.maxScale_def]; norm_num)
    (by rw [exprb42Tableau_b_one, PhiWeight.coeffBound_def]; norm_num [Nat.factorial]) hexp
  set approx : E := NormedSpace.exp Z (u tₙ) + h • phiSeries 1 Z (r 0 0) +
    (h ^ 3) • phiSeries 3 Z (r 2 0) + (h ^ 4) • phiSeries 4 Z (r 3 0)
  have hstep_decomp : exprb42Tableau.step F h (u tₙ) - approx =
      h • ((exprb42Tableau.b 1).eval Z δ₁) +
        (h ^ 5) • (((1 / 4 : ℝ) • phiSeries 4 Z - phiSeries 5 Z) (J (r 3 0))) := by
    have hstep_eq : exprb42Tableau.step F h (u tₙ) = NormedSpace.exp Z (u tₙ) +
        h • phiSeries 1 Z (r 0 0) + h • ((exprb42Tableau.b 1).eval Z D₁) := by
      rw [ExpRosenbrockTableau.step_def, Fin.sum_univ_two, rosenbrock_euler_quadrature_eq,
        show r 0 0 = ODE.rosenbrockRemainder F (u tₙ) (u tₙ) by simpa using hr0 0]; simp [D₁, Z, J]
    have hr2 : h • (exprb42Tableau.b 1).eval Z ((((3 / 4 : ℝ) * h) ^ 2 / 2) • r 2 0) =
        (h ^ 3) • phiSeries 3 Z (r 2 0) := by
      have hc := congrArg (fun T : E →L[ℝ] E ↦ (h ^ 3 / 2) • T (r 2 0)) (show
        ((3 / 4 : ℝ) ^ 2) • (exprb42Tableau.b 1).eval Z = (2 : ℝ) • phiSeries 3 Z by
          rw [exprb42Tableau_b_one, PhiWeight.eval_phi, one_smul, smul_smul]; norm_num)
      simp only [smul_apply, smul_smul] at hc; rw [map_smul, smul_smul]
      convert hc using 1 <;> ring_nf
    have hr3 : h • (exprb42Tableau.b 1).eval Z ((((3 / 4 : ℝ) * h) ^ 3 / 6) • r 3 0) -
          (h ^ 4) • phiSeries 4 Z (r 3 0) =
        (h ^ 5) • (((1 / 4 : ℝ) • phiSeries 4 Z - phiSeries 5 Z) (J (r 3 0))) := by
      have hfr := congrArg (fun T : E →L[ℝ] E ↦ (h ^ 4 / 6) • T (r 3 0))
        ((exprb42_weak_cond2_factorization Z).trans (smul_phiSeries_sub_comm_mul Z))
      simp only [sub_apply, smul_apply, mul_apply_eq_comp, Z, map_smul, smul_sub, smul_smul] at hfr
      rw [show h • (exprb42Tableau.b 1).eval Z ((((3 / 4 : ℝ) * h) ^ 3 / 6) • r 3 0) -
            (h ^ 4) • phiSeries 4 Z (r 3 0) =
          (h ^ 4 / 6 * (3 / 4 : ℝ) ^ 3) • (exprb42Tableau.b 1).eval Z (r 3 0) -
            (h ^ 4 / 6 * 6) • phiSeries 4 Z (r 3 0) by
        rw [map_smul, smul_smul]; congr 2 <;> ring, hfr]
      simp only [sub_apply, smul_apply, smul_sub, smul_smul]; congr 2 <;> ring
    rw [hstep_eq, show D₁ = T₁ + δ₁ by simp [δ₁]]; simp only [T₁, map_add, smul_add]; rw [hr2]
    rw [show NormedSpace.exp Z (u tₙ) + h • phiSeries 1 Z (r 0 0) +
          ((h ^ 3) • phiSeries 3 Z (r 2 0) +
            h • (exprb42Tableau.b 1).eval Z ((((3 / 4 : ℝ) * h) ^ 3 / 6) • r 3 0) +
            h • (exprb42Tableau.b 1).eval Z δ₁) - approx =
        h • (exprb42Tableau.b 1).eval Z δ₁ +
          (h • (exprb42Tableau.b 1).eval Z ((((3 / 4 : ℝ) * h) ^ 3 / 6) • r 3 0) -
            (h ^ 4) • phiSeries 4 Z (r 3 0)) by dsimp only [approx]; abel, hr3]
  have hphi_diff : ‖(1 / 4 : ℝ) • phiSeries 4 Z - phiSeries 5 Z‖ ≤ Eω * (3 / 160) :=
    (norm_smul_phiSeries_sub_le (j := 4) hh hM (by norm_num) hexp).trans_eq
      (by norm_num [Nat.factorial]; ring)
  exact norm_sub_le_of_split hstep_decomp hh (pow_nonneg hh 5)
    ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hb1 hδ₁ (norm_nonneg _) (by positivity)))
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hphi_diff hMJ3 (norm_nonneg _) (by positivity)))
    (duhamel_order4_sub_le hh hM hFdiff hu_ode hFcont hr0 hderiv hcont4 hM₄ hexp) (by ring)

/-- **Stiff global $O(h^4)$ convergence theorem for `exprb42` (`exprb42Tableau`)**: combining
superconvergent weak stiff $O(h^5)$ local error with `(1 + L * h)`-stability yields global
fourth-order convergence independent of `‖J_n‖`. -/
theorem norm_exprb42_trajectory_sub_le {F : E → E} {u : ℝ → E} {r : ℕ → ℕ → ℝ → E}
    {u₀ : E} {h L M ω L₂ R M₂ M₄ M_J3 : ℝ} {N : ℕ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hL₂_nonneg : 0 ≤ L₂) (hR : 0 ≤ R) (hM₂_nonneg : 0 ≤ M₂) (hM₄_nonneg : 0 ≤ M₄)
    (hMJ3_nonneg : 0 ≤ M_J3) (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t)
    (hFcont : Continuous fun t ↦ F (u t))
    (hFdiff : ∀ n < N, DifferentiableAt ℝ F (u ((n : ℝ) * h)))
    (hr0 : ∀ n < N, ∀ s,
      r n 0 s = ODE.rosenbrockRemainder F (u ((n : ℝ) * h)) (u ((n : ℝ) * h + s)))
    (hderiv : ∀ n < N, ∀ j < 4, ∀ s ∈ Set.Icc (0 : ℝ) h, HasDerivAt (r n j) (r n (j + 1) s) s)
    (hcont4 : ∀ n < N, ContinuousOn (r n 4) (Set.Icc (0 : ℝ) h))
    (hM₂ : ∀ n < N, ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r n 2 s‖ ≤ M₂)
    (hM₄ : ∀ n < N, ∀ s ∈ Set.Icc (0 : ℝ) h, ‖r n 4 s‖ ≤ M₄)
    (hMJ3 : ∀ n < N, ‖ODE.rosenbrockJacobian F (u ((n : ℝ) * h)) (r n 3 0)‖ ≤ M_J3)
    (hexp : ∀ n < N, ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u ((n : ℝ) * h)))‖ ≤ M * Real.exp (ω * s))
    (hdiff_ball : ∀ n < N, ∀ z ∈ Metric.closedBall (u ((n : ℝ) * h)) (R * h),
      DifferentiableAt ℝ F z)
    (hL₂ : ∀ n < N, ∀ z ∈ Metric.closedBall (u ((n : ℝ) * h)) (R * h),
      ‖fderiv ℝ F z - fderiv ℝ F (u ((n : ℝ) * h))‖ ≤ L₂ * ‖z - u ((n : ℝ) * h)‖)
    (hu1_ball : ∀ n < N,
      u ((n : ℝ) * h + (3 / 4 : ℝ) * h) ∈ Metric.closedBall (u ((n : ℝ) * h)) (R * h))
    (hU1_ball : ∀ n < N,
      exprb42Tableau.stage F h (u ((n : ℝ) * h)) 1 ∈ Metric.closedBall (u ((n : ℝ) * h)) (R * h))
    (hstab : ∀ n < N,
      ‖exprb42Tableau.step F h (exprb42Tableau.trajectory F h u₀ n) -
          exprb42Tableau.step F h (u ((n : ℝ) * h))‖ ≤
        (1 + L * h) * ‖exprb42Tableau.trajectory F h u₀ n - u ((n : ℝ) * h)‖)
    {n : ℕ} (hn : n ≤ N) :
    let Eω := M * Real.exp (max ω 0 * h)
    ‖exprb42Tableau.trajectory F h u₀ n - u ((n : ℝ) * h)‖ ≤
      Real.exp (L * ((n : ℝ) * h)) * (‖u₀ - u 0‖ + ((n : ℝ) * h) *
        (Eω * (L₂ * R * Eω * M₂ / 24 + 31 / 1920 * M₄ + 3 / 160 * M_J3)) * h ^ 4) :=
  exprb42Tableau.norm_trajectory_sub_le (p := 4) hh hL (by positivity) (fun k hk ↦ by
    rw [show ((k : ℝ) + 1) * h = (k : ℝ) * h + h by ring]
    exact norm_exprb42_step_sub_exact_le hh hM hL₂_nonneg hR (hFdiff k hk) hu_ode hFcont (hr0 k hk)
      (hderiv k hk) (hcont4 k hk) (hM₂ k hk) (hM₄ k hk) (hMJ3 k hk) (hexp k hk) (hdiff_ball k hk)
      (hL₂ k hk) (hu1_ball k hk) (hU1_ball k hk)) hstab hn

/-! ### 4. Two-Step `epi3`: Classical Order-3 Local Error vs. Stiff Order Reduction -/

/-- **Exact Banach-algebra factorization of the leading `epi3` local defect**:
$\frac{1}{3} \varphi_2(Z) - \varphi_3(Z) = Z\bigl(\frac{1}{3} \varphi_3(Z) - \varphi_4(Z)\bigr)$
in every real Banach algebra $\mathbb{A}$. -/
theorem epi3_defect_factorization {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (Z : 𝔸) :
    (1 / 3 : ℝ) • phiSeries 2 Z - phiSeries 3 Z =
      Z * ((1 / 3 : ℝ) • phiSeries 3 Z - phiSeries 4 Z) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have h3 := mul_phiSeries_succ 2 Z; have h4 := mul_phiSeries_succ 3 Z
  rw [← inv_natCast_smul_eq ℝ ℚ (Nat.factorial 2) (1 : 𝔸)] at h3
  rw [← inv_natCast_smul_eq ℝ ℚ (Nat.factorial 3) (1 : 𝔸)] at h4
  rw [mul_sub, Algebra.mul_smul_comm, h3, h4, smul_sub, smul_smul]; norm_num [Nat.factorial]

/-- **Classical (nonstiff) $O(h^4)$ local truncation error for `epi3`**: when `‖J_n (r 2 0)‖ ≤ M_J2`
and the shifted remainder curve has third derivative bounded by `M₃` on `[-h, h]`,
`‖epi3Step F h (u tₙ) (u (tₙ - h)) - u (tₙ + h)‖` is bounded by
`M * exp (max ω 0 * h) * (7 / 72) * (M_J2 + M₃) * h ^ 4`. -/
theorem norm_epi3_step_sub_exact_le {F : E → E} {u : ℝ → E} {r : ℕ → ℝ → E}
    {tₙ h M ω M₃ M_J2 : ℝ} (hh : 0 ≤ h) (hM : 0 ≤ M) (hFdiff : DifferentiableAt ℝ F (u tₙ))
    (hu_ode : ∀ t : ℝ, HasDerivAt u (F (u t)) t) (hFcont : Continuous fun t ↦ F (u t))
    (hr0 : ∀ s, r 0 s = ODE.rosenbrockRemainder F (u tₙ) (u (tₙ + s)))
    (hderiv : ∀ j < 3, ∀ s ∈ Set.Icc (-h) h, HasDerivAt (r j) (r (j + 1) s) s)
    (hcont3 : ContinuousOn (r 3) (Set.Icc (-h) h)) (hM₃ : ∀ s ∈ Set.Icc (-h) h, ‖r 3 s‖ ≤ M₃)
    (hMJ2 : ‖ODE.rosenbrockJacobian F (u tₙ) (r 2 0)‖ ≤ M_J2)
    (hexp : ∀ s ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (s • ODE.rosenbrockJacobian F (u tₙ))‖ ≤ M * Real.exp (ω * s)) :
    ‖epi3Step F h (u tₙ) (u (tₙ - h)) - u (tₙ + h)‖ ≤
      M * Real.exp (max ω 0 * h) * (7 / 72) * (M_J2 + M₃) * h ^ 4 := by
  set J := ODE.rosenbrockJacobian F (u tₙ); set Z : E →L[ℝ] E := h • J
  set Eω := M * Real.exp (max ω 0 * h)
  have hEω_nonneg : 0 ≤ Eω := mul_nonneg hM (Real.exp_nonneg _)
  have hsub_pos : Set.Icc (0 : ℝ) h ⊆ Set.Icc (-h) h := Set.Icc_subset_Icc_left (by linarith)
  have hsub_neg : Set.uIcc (0 : ℝ) (-h) ⊆ Set.Icc (-h) h := by
    rw [Set.uIcc_of_ge (by linarith)]; exact Set.Icc_subset_Icc_right hh
  have hr10 := deriv_zero_of_rosenbrockRemainder_chain hFdiff (hu_ode tₙ).differentiableAt hr0
    (hderiv 0 (by omega) 0 ⟨by linarith, hh⟩)
  set approx : E := NormedSpace.exp Z (u tₙ) + h • phiSeries 1 Z (r 0 0) +
    (h ^ 3) • phiSeries 3 Z (r 2 0)
  have hduh : ‖u (tₙ + h) - approx‖ ≤ Eω * M₃ / 24 * h ^ 4 := by
    simpa [approx, Finset.sum_range_succ, hr10, Nat.factorial, add_assoc, Z] using
      duhamel_taylor_sub_le (m := 2) hh hM hu_ode hFcont hr0
        (fun j hj s hs ↦ hderiv j hj s (hsub_pos hs)) (hcont3.mono hsub_pos)
        (fun s hs ↦ hM₃ s (hsub_pos hs)) hexp
  set rest_neg : E := epi3Remainder F (u tₙ) (u (tₙ - h)) - (h ^ 2 / 2) • r 2 0
  have hrest_neg : ‖rest_neg‖ ≤ M₃ / 6 * h ^ 3 := by
    have htay := ODE.norm_sub_taylorSum_le_of_hasDerivAt (γ := r) (m := 2) (τ := -h) (M := M₃)
      (fun j hj s hs ↦ hderiv j hj s (hsub_neg hs)) (hcont3.mono hsub_neg)
      (fun s hs ↦ hM₃ s (hsub_neg hs))
    rw [abs_neg, abs_of_nonneg hh] at htay
    have hsum : (∑ j ∈ Finset.range 3, ((-h) ^ j / (j.factorial : ℝ)) • r j 0) =
        r 0 0 + (h ^ 2 / 2) • r 2 0 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial, Nat.cast_one, div_one, one_smul, hr10, smul_zero, add_zero, even_two,
        Even.neg_pow]; norm_num [Nat.succ_eq_add_one]
    have hrem_eq : r 0 (-h) - r 0 0 = epi3Remainder F (u tₙ) (u (tₙ - h)) := by
      rw [epi3Remainder_eq_rosenbrockRemainder_sub, hr0 (-h), hr0 0, add_zero, ← sub_eq_add_neg]
    rw [hsum, ← sub_sub, hrem_eq] at htay; refine htay.trans_eq ?_; norm_num [Nat.factorial]; ring
  have hstep_decomp : epi3Step F h (u tₙ) (u (tₙ - h)) - approx =
      (h ^ 4) • (((1 / 3 : ℝ) • phiSeries 3 Z - phiSeries 4 Z) (J (r 2 0))) +
        ((2 / 3 : ℝ) * h) • phiSeries 2 Z rest_neg := by
    have hcomm : Z * ((1 / 3 : ℝ) • phiSeries 3 Z - phiSeries 4 Z) =
        ((1 / 3 : ℝ) • phiSeries 3 Z - phiSeries 4 Z) * Z := by
      simpa only [one_smul] using
        smul_phiSeries_sub_comm_mul (c₁ := 1 / 3) (c₂ := 1) (j₁ := 3) (j₂ := 4) Z
    have hfr := congrArg (fun T : E →L[ℝ] E ↦ (h ^ 3) • T (r 2 0))
      ((epi3_defect_factorization Z).trans hcomm)
    simp only [sub_apply, smul_apply, mul_apply_eq_comp, Z, map_smul, smul_sub, smul_smul] at hfr
    have hlead : ((2 / 3 : ℝ) * h) • phiSeries 2 Z ((h ^ 2 / 2) • r 2 0) -
          (h ^ 3) • phiSeries 3 Z (r 2 0) =
        (h ^ 4) • (((1 / 3 : ℝ) • phiSeries 3 Z - phiSeries 4 Z) (J (r 2 0))) := by
      rw [show ((2 / 3 : ℝ) * h) • phiSeries 2 Z ((h ^ 2 / 2) • r 2 0) -
            (h ^ 3) • phiSeries 3 Z (r 2 0) =
          (h ^ 3 * (1 / 3 : ℝ)) • phiSeries 2 Z (r 2 0) - (h ^ 3) • phiSeries 3 Z (r 2 0) by
        rw [map_smul, smul_smul]; congr 2; ring, hfr]
      simp only [sub_apply, smul_apply, smul_sub, smul_smul]; congr 2; ring
    rw [epi3Step_def, rosenbrock_euler_quadrature_eq,
      show ODE.rosenbrockRemainder F (u tₙ) (u tₙ) = r 0 0 by simpa using (hr0 0).symm,
      show epi3Remainder F (u tₙ) (u (tₙ - h)) = (h ^ 2 / 2) • r 2 0 + rest_neg by simp [rest_neg],
      map_add, smul_add]
    rw [show NormedSpace.exp (h • J) (u tₙ) + h • phiSeries 1 (h • J) (r 0 0) +
          (((2 / 3 : ℝ) * h) • phiSeries 2 (h • J) ((h ^ 2 / 2) • r 2 0) +
            ((2 / 3 : ℝ) * h) • phiSeries 2 (h • J) rest_neg) - approx =
        (((2 / 3 : ℝ) * h) • phiSeries 2 Z ((h ^ 2 / 2) • r 2 0) -
          (h ^ 3) • phiSeries 3 Z (r 2 0)) + ((2 / 3 : ℝ) * h) • phiSeries 2 Z rest_neg by
      dsimp only [approx, Z]; abel, hlead]
  have hphi2 : ‖phiSeries 2 Z‖ ≤ Eω / 2 := by
    simpa [Nat.factorial, Z] using norm_phiSeries_smul_le_of_norm_exp_le hM hh hexp 2
  have hphi34 : ‖(1 / 3 : ℝ) • phiSeries 3 Z - phiSeries 4 Z‖ ≤ Eω * (7 / 72) :=
    (norm_smul_phiSeries_sub_le (j := 3) hh hM (by norm_num) hexp).trans_eq
      (by norm_num [Nat.factorial]; ring)
  exact norm_sub_le_of_split hstep_decomp (pow_nonneg hh 4) (by positivity)
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hphi34 hMJ2 (norm_nonneg _) (by positivity)))
    ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hphi2 hrest_neg (norm_nonneg _) (by positivity))) hduh (by ring)

end StiffConvergence

/-! ### 5. Exact Polynomial Stiff-Clock Counterexample: Uniform Order Reduction of `epi3` -/

section StiffOrderReduction

/-- Two-dimensional stiff-clock vector field $F_\lambda(x, y) = (-\lambda x + y^2, 1)$ on
$\mathbb{R} \times \mathbb{R}$, coupling a stiff dissipative linear mode $-\lambda x$ to a smooth
quadratic clock forcing $y^2$. -/
def stiffClockField (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (-lam * p.1 + p.2 ^ 2, 1)

/-- Definitional unfolding of `stiffClockField`. -/
theorem stiffClockField_def (lam : ℝ) (p : ℝ × ℝ) :
    stiffClockField lam p = (-lam * p.1 + p.2 ^ 2, 1) := rfl

/-- Exact polynomial trajectory
$u_\lambda(t) = (t^2 / \lambda - 2 t / \lambda^2 + 2 / \lambda^3, t)$ solving
$u_\lambda'(t) = F_\lambda(u_\lambda(t))$ for every $\lambda \ne 0$. -/
noncomputable def stiffClockSol (lam t : ℝ) : ℝ × ℝ :=
  (t ^ 2 / lam - 2 * t / lam ^ 2 + 2 / lam ^ 3, t)

/-- Definitional unfolding of `stiffClockSol`. -/
theorem stiffClockSol_def (lam t : ℝ) :
    stiffClockSol lam t = (t ^ 2 / lam - 2 * t / lam ^ 2 + 2 / lam ^ 3, t) := rfl

/-- For every $\lambda \ne 0$, `stiffClockSol lam` is an exact global classical solution of
$u'(t) = F_\lambda(u(t))$. -/
theorem hasDerivAt_stiffClockSol {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    HasDerivAt (stiffClockSol lam) (stiffClockField lam (stiffClockSol lam t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / lam - 2 * s / lam ^ 2 + 2 / lam ^ 3)
      (-lam * (t ^ 2 / lam - 2 * t / lam ^ 2 + 2 / lam ^ 3) + t ^ 2) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / lam) (2 * t / lam) t := by
      simpa using (hasDerivAt_pow 2 t).div_const lam
    have hd2 : HasDerivAt (fun s : ℝ ↦ 2 * s / lam ^ 2) (2 / lam ^ 2) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).div_const (lam ^ 2)
    convert (hd1.sub hd2).add_const (2 / lam ^ 3) using 1; field_simp [hlam]; ring
  exact h1.prodMk (hasDerivAt_id t)

private def projFstCLM : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ ℝ ℝ) 0

private theorem rosenbrockJacobian_stiffClockField_zero (lam : ℝ) :
    ODE.rosenbrockJacobian (stiffClockField lam) (stiffClockSol lam 0) = (-lam) • projFstCLM := by
  have hlin : HasFDerivAt (fun p : ℝ × ℝ ↦ -lam * p.1)
      ((-lam) • ContinuousLinearMap.fst ℝ ℝ ℝ) (stiffClockSol lam 0) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul (-lam)
  have hsq : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 ^ 2) (0 : (ℝ × ℝ) →L[ℝ] ℝ) (stiffClockSol lam 0) := by
    simpa [stiffClockSol_def] using
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := stiffClockSol lam 0)).pow 2
  have hprod := (show HasFDerivAt (fun p : ℝ × ℝ ↦ -lam * p.1 + p.2 ^ 2)
      ((-lam) • ContinuousLinearMap.fst ℝ ℝ ℝ) (stiffClockSol lam 0) by
    simpa only [add_zero] using hlin.fun_add hsq).prodMk
    (hasFDerivAt_const (1 : ℝ) (stiffClockSol lam 0))
  rw [show ((-lam) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (0 : (ℝ × ℝ) →L[ℝ] ℝ) =
    (-lam) • projFstCLM by ext <;> simp [projFstCLM]] at hprod
  exact ODE.rosenbrockJacobian_eq_of_hasFDerivAt hprod

/-- Along `stiffClockSol lam`, the dynamic Rosenbrock remainder at $t_n = 0$ is the strictly
$\lambda$-independent quadratic curve $(s^2, 1)$ (all derivatives of order $\ge 3$ vanish). -/
theorem rosenbrockRemainder_stiffClockField_sol (lam s : ℝ) :
    ODE.rosenbrockRemainder (stiffClockField lam) (stiffClockSol lam 0) (stiffClockSol lam s) =
      (s ^ 2, 1) := by
  rw [ODE.rosenbrockRemainder_def, rosenbrockJacobian_stiffClockField_zero, stiffClockField_def,
    stiffClockSol_def]; ext <;> simp [projFstCLM]

private theorem smul_projFstCLM_pow_apply (a : ℝ) (v : ℝ × ℝ) (n : ℕ) :
    ((a • projFstCLM) ^ n) v = (a ^ n * v.1, if n = 0 then v.2 else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]; ext <;> simp [projFstCLM, pow_succ', mul_assoc]

private theorem phiSeries_smul_projFstCLM_fst (k : ℕ) (a : ℝ) (v : ℝ × ℝ) :
    (phiSeries k (a • projFstCLM) v).1 = phiSeries k a * v.1 := by
  let _ : NormedAlgebra ℚ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
  let L : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v)
  refine (((hasSum_phiSeries k (a • projFstCLM)).map L.toAddMonoidHom L.continuous).congr_fun
    fun n ↦ Eq.symm ?_).unique ((hasSum_phiSeries k a).mul_right v.1)
  change (((((n + k).factorial : ℚ)⁻¹) • (a • projFstCLM) ^ n) v).1 = _
  rw [smul_apply, Prod.smul_fst, smul_projFstCLM_pow_apply, Rat.smul_def, Rat.smul_def, mul_assoc]

private theorem exp_smul_projFstCLM_apply (a : ℝ) (v : ℝ × ℝ) :
    NormedSpace.exp (a • projFstCLM) v = (Real.exp a * v.1, v.2) := by
  let _ : NormedAlgebra ℚ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :=
    NormedAlgebra.restrictScalars ℚ ℝ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
  ext
  · rw [← phiSeries_zero, phiSeries_smul_projFstCLM_fst, phiSeries_zero, Real.exp_eq_exp_ℝ]
  · let L₂ : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ (ℝ × ℝ) v)
    rw [← phiSeries_zero]
    refine (((hasSum_phiSeries 0 (a • projFstCLM)).map L₂.toAddMonoidHom L₂.continuous).congr_fun
      fun n ↦ Eq.symm ?_).unique (hasSum_ite_eq 0 v.2)
    change (((((n + 0).factorial : ℚ)⁻¹) • (a • projFstCLM) ^ n) v).2 = _
    rw [smul_apply, Prod.smul_snd, smul_projFstCLM_pow_apply]; cases n <;> simp

/-- For every $\lambda > 0$ and $s \ge 0$, the frozen Jacobian semigroup of `stiffClockField lam` at
$t_n = 0$ is contractive: $\|\exp(s J_\lambda)\| \le 1$. -/
theorem norm_exp_rosenbrockJacobian_stiffClockField_le {lam s : ℝ} (hlam : 0 < lam) (hs : 0 ≤ s) :
    ‖NormedSpace.exp (s • ODE.rosenbrockJacobian (stiffClockField lam) (stiffClockSol lam 0))‖ ≤
      1 := by
  rw [rosenbrockJacobian_stiffClockField_zero, smul_smul]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, exp_smul_projFstCLM_apply, Prod.norm_def, Prod.norm_def]
  refine max_le_max_right _ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- **Exact algebraic first-component local error of `epi3` on the stiff-clock ODE**: for every
$\lambda \ne 0$ and $h \in \mathbb{R}$,
$(\Phi_{\mathrm{epi3}, F_\lambda, h}(u_\lambda(0), u_\lambda(-h)) - u_\lambda(h))_1 =
  2 h^3 \bigl(\frac{1}{3} \varphi_2(-h \lambda) - \varphi_3(-h \lambda)\bigr)$. -/
theorem epi3Step_stiffClockField_sub_fst {lam : ℝ} (hlam : lam ≠ 0) (h : ℝ) :
    (epi3Step (stiffClockField lam) h (stiffClockSol lam 0) (stiffClockSol lam (-h)) -
        stiffClockSol lam h).1 =
      2 * h ^ 3 * ((1 / 3 : ℝ) * phiSeries 2 (-(h * lam)) - phiSeries 3 (-(h * lam))) := by
  set z : ℝ := -(h * lam)
  have hrem : epi3Remainder (stiffClockField lam) (stiffClockSol lam 0) (stiffClockSol lam (-h)) =
      (h ^ 2, 0) := by
    rw [epi3Remainder_eq_rosenbrockRemainder_sub, rosenbrockRemainder_stiffClockField_sol,
      rosenbrockRemainder_stiffClockField_sol]; ext <;> simp
  have hF0 : (stiffClockField lam (stiffClockSol lam 0)).1 = -(2 / lam ^ 2) := by
    rw [stiffClockField_def, stiffClockSol_def]; dsimp only; field_simp [hlam]; ring
  have hstep_fst :
      (epi3Step (stiffClockField lam) h (stiffClockSol lam 0) (stiffClockSol lam (-h))).1 =
        2 / lam ^ 3 + h * (phiSeries 1 z * (-(2 / lam ^ 2))) +
          ((2 / 3 : ℝ) * h) * (phiSeries 2 z * h ^ 2) := by
    rw [epi3Step_def, rosenbrockJacobian_stiffClockField_zero, smul_smul,
      show h * -lam = z by ring, hrem]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, phiSeries_smul_projFstCLM_fst, hF0]
    simp only [stiffClockSol_def]; ring
  have hrec2 : z * phiSeries 2 z = phiSeries 1 z - 1 := by
    simpa [Nat.factorial] using mul_phiSeries_succ (𝔸 := ℝ) 1 z
  have hrec3 : z * phiSeries 3 z = phiSeries 2 z - 1 / 2 := by
    simpa [Nat.factorial] using mul_phiSeries_succ (𝔸 := ℝ) 2 z
  rw [Prod.fst_sub, hstep_fst, stiffClockSol_def]; dsimp only
  rw [show phiSeries 1 z = 1 + z * phiSeries 2 z by linarith,
    show phiSeries 2 z = 1 / 2 + z * phiSeries 3 z by linarith, show z = -(h * lam) from rfl]
  field_simp [hlam]; ring

/-- **Uniform stiff order reduction of `epi3`**: no stiffness-independent $O(h^4)$ local truncation
bound holds for `epi3` — for every constant $C \in \mathbb{R}$ and threshold $h_0 > 0$, there exist
$h \in (0, h_0]$ and $\lambda > 0$ such that `stiffClockSol lam` solves `stiffClockField lam`, its
frozen Jacobian semigroup is contractive ($\|\exp(s J_\lambda)\| \le 1$ for all $s \ge 0$), its
Rosenbrock remainder along the solution is the $\lambda$-independent quadratic $(s^2, 1)$, and
$C h^4 < \|\Phi_{\mathrm{epi3}, F_\lambda, h}(u_\lambda(0), u_\lambda(-h)) - u_\lambda(h)\|$. -/
theorem epi3_fails_uniform_stiff_order_three (C : ℝ) {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ h > 0, h ≤ h₀ ∧ ∃ lam > 0,
      (∀ t : ℝ, HasDerivAt (stiffClockSol lam) (stiffClockField lam (stiffClockSol lam t)) t) ∧
      (∀ s ≥ (0 : ℝ),
        ‖NormedSpace.exp (s • ODE.rosenbrockJacobian (stiffClockField lam)
          (stiffClockSol lam 0))‖ ≤ 1) ∧
      (∀ s : ℝ, ODE.rosenbrockRemainder (stiffClockField lam) (stiffClockSol lam 0)
        (stiffClockSol lam s) = (s ^ 2, 1)) ∧
      C * h ^ 4 < ‖epi3Step (stiffClockField lam) h (stiffClockSol lam 0)
        (stiffClockSol lam (-h)) - stiffClockSol lam h‖ := by
  let h : ℝ := min h₀ (1 / (200 * max C 1))
  have hh_pos : 0 < h := lt_min hh₀ (one_div_pos.mpr (by positivity))
  let lam : ℝ := 1 / h; have hlam_pos : 0 < lam := one_div_pos.mpr hh_pos
  have hphi1 : phiSeries 1 (-1 : ℝ) = 1 - Real.exp (-1) := by
    have h1 := mul_phiSeries_succ (𝔸 := ℝ) 0 (-1 : ℝ)
    simp only [phiSeries_zero, ← Real.exp_eq_exp_ℝ, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_smul] at h1; linarith
  have hphi2 : phiSeries 2 (-1 : ℝ) = Real.exp (-1) := by
    have h2 := mul_phiSeries_succ (𝔸 := ℝ) 1 (-1 : ℝ)
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul] at h2; linarith
  have hphi3 : phiSeries 3 (-1 : ℝ) = 1 / 2 - Real.exp (-1) := by
    have h3 := mul_phiSeries_succ (𝔸 := ℝ) 2 (-1 : ℝ)
    simp only [Nat.factorial, Rat.smul_def, mul_one] at h3; norm_num at h3; linarith
  have hconst_lb : (1 / 100 : ℝ) ≤ 1 - (8 / 3 : ℝ) * Real.exp (-1) := by
    rw [Real.exp_neg, le_sub_iff_add_le, ← div_eq_mul_inv]
    have hdiv : (8 / 3 : ℝ) / Real.exp 1 ≤ 99 / 100 := by
      rw [div_le_iff₀ (Real.exp_pos 1)]; linarith [Real.exp_one_gt_d9]
    linarith
  have hfst := epi3Step_stiffClockField_sub_fst hlam_pos.ne' h
  rw [show -(h * lam) = -1 by dsimp only [lam]; field_simp [hh_pos.ne'], hphi2, hphi3] at hfst
  have hnorm_ge : (1 / 100 : ℝ) * h ^ 3 ≤
      ‖epi3Step (stiffClockField lam) h (stiffClockSol lam 0) (stiffClockSol lam (-h)) -
        stiffClockSol lam h‖ := by
    have hle := norm_fst_le (epi3Step (stiffClockField lam) h (stiffClockSol lam 0)
      (stiffClockSol lam (-h)) - stiffClockSol lam h)
    rw [hfst, Real.norm_eq_abs] at hle
    exact ((mul_le_mul_of_nonneg_right hconst_lb (pow_nonneg hh_pos.le 3)).trans_eq (by ring)).trans
      ((neg_le_abs _).trans hle)
  have hCh : C * h ≤ 1 / 200 := by
    have hne : max C 1 ≠ 0 := by positivity
    exact ((mul_le_mul_of_nonneg_right (le_max_left C 1) hh_pos.le).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))).trans_eq (by field_simp [hne])
  have hstrict : C * h ^ 4 < (1 / 100 : ℝ) * h ^ 3 := by
    rw [show C * h ^ 4 = (C * h) * h ^ 3 by ring]; nlinarith [pow_pos hh_pos 3]
  exact ⟨h, hh_pos, min_le_left _ _, lam, hlam_pos, hasDerivAt_stiffClockSol hlam_pos.ne',
    fun s hs ↦ norm_exp_rosenbrockJacobian_stiffClockField_le hlam_pos hs,
    rosenbrockRemainder_stiffClockField_sol lam, lt_of_lt_of_le hstrict hnorm_ge⟩

end StiffOrderReduction

end NumericalAnalysis
