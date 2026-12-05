/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.PlanarEquilibrium

import PaperLib.Analysis.ODE.LocalStability
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Lyapunov's First-Method Instability Theorem

Finite-dimensional **Lyapunov First-Method (Linearization) Instability Theorem** for autonomous
ODEs $\dot{x} = f(x)$, complementing `PaperLib.Analysis.ODE.LocalStability`.

## Main declarations

* `ODE.exists_shift_isSpectrallyHyperbolic`, `ODE.exists_unstable_vec_of_dichotomy`.
* `ODE.dichotomyStableBilin`, `ODE.dichotomyUnstableBilin`, `ODE.dichotomyLyapunovDiff`,
  `ODE.two_mul_dichotomyStableBilin_apply`, `ODE.two_mul_dichotomyUnstableBilin_apply`.
* `ODE.exists_ball_exit_of_hasFDerivAt_exists_pos_re_eigenvalue`,
  `ODE.exists_exit_of_hasFDerivAt_exists_pos_re_eigenvalue`,
  `ODE.not_isLyapunovStable_of_hasFDerivAt_exists_pos_re_eigenvalue`,
  `ODE.not_isLyapunovStable_of_contDiffAt_exists_pos_re_eigenvalue`.
* `ODE.not_isLyapunovStable_spiralSource_witness`, `ODE.isLyapunovStable_center_witness`.
-/

@[expose] public section

open Filter MeasureTheory Metric NormedSpace Polynomial Set Topology
open scoped InnerProductSpace NNReal

namespace ODE

/-! ### 1. Shifted Exponential Dichotomy and Unstable Vector -/

section ShiftedDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma aeval_charpoly_sub_smul (A : E →L[ℝ] E) (c : ℝ) (z : ℂ) :
    aeval z ((A - c • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly =
      aeval (z + (c : ℂ)) (A : E →ₗ[ℝ] E).charpoly := by
  rw [show ((A - c • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      (A : E →ₗ[ℝ] E) - c • (1 : Module.End ℝ E) by ext x; simp,
    LinearMap.charpoly_sub_smul, aeval_comp, map_add, aeval_X, aeval_C]; rfl

/-- Given `A : E →L[ℝ] E` and `b > 0`, some `c ∈ (0, b)` makes `A - c • id` spectrally
hyperbolic. -/
theorem exists_shift_isSpectrallyHyperbolic (A : E →L[ℝ] E) {b : ℝ} (hb : 0 < b) :
    ∃ c ∈ Set.Ioo (0 : ℝ) b, (A - c • ContinuousLinearMap.id ℝ E).IsSpectrallyHyperbolic := by
  let p : ℂ[X] := (A : E →ₗ[ℝ] E).charpoly.map (algebraMap ℝ ℂ)
  have hp_ne : p ≠ 0 := (LinearMap.charpoly_monic _).map (algebraMap ℝ ℂ) |>.ne_zero
  obtain ⟨c, hc_ioo, hc_notS⟩ :=
    ((Set.Ioo_infinite hb).sdiff ((p.roots.toFinset.finite_toSet).image Complex.re)).nonempty
  refine ⟨c, hc_ioo, fun z hz hzre ↦ hc_notS ⟨z + (c : ℂ), Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hp_ne).mpr ?_), by simp [hzre]⟩⟩
  rw [aeval_charpoly_sub_smul] at hz; rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]

/-- If `B : E →L[ℝ] E` has a complex eigenvalue with positive real part, no operator `P` enjoying
uniform forward exponential decay on `range P` can satisfy `P = id` (`∃ v₀, v₀ - P v₀ ≠ 0`). -/
theorem exists_unstable_vec_of_dichotomy (B P : E →L[ℝ] E) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hz : ∃ z : ℂ, aeval z (B : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ∃ v₀ : E, v₀ - P v₀ ≠ 0 := by
  have := FiniteDimensional.completeSpace ℝ E
  obtain ⟨z, hz0, ha⟩ := hz; set a : ℝ := z.re
  have hnot_hyp : ¬ (B - a • ContinuousLinearMap.id ℝ E).IsSpectrallyHyperbolic := fun hhyp ↦
    hhyp (z - (a : ℂ)) (by rw [aeval_charpoly_sub_smul, sub_add_cancel]; exact hz0) (by simp [a])
  rw [ContinuousLinearMap.isSpectrallyHyperbolic_iff_forall_rotating_pair_eq_zero] at hnot_hyp
  push Not at hnot_hyp; obtain ⟨ω, u, w, hu_eq, hw_eq, huw_ne⟩ := hnot_hyp
  have hBu : B u = a • u - ω • w := by
    simpa [sub_apply, sub_eq_add_neg, add_comm] using eq_add_of_sub_eq hu_eq
  have hBw : B w = ω • u + a • w := by simpa [sub_apply] using eq_add_of_sub_eq hw_eq
  let sol (p q : E) (t : ℝ) : E := Real.exp (a * t) • (Real.cos (ω * t) • p - Real.sin (ω * t) • q)
  have hsol (p q : E) (hp : B p = a • p - ω • q) (hq : B q = ω • p + a • q) (t : ℝ) :
      sol p q t = exp (t • B) p := by
    have hlin : IsLinearSol B 0 (sol p q) := isLinearSol_iff.mpr fun s ↦ by
      refine (((Real.hasDerivAt_exp _).comp s ((hasDerivAt_id s).const_mul a)).smul
        ((((Real.hasDerivAt_cos _).comp s ((hasDerivAt_id s).const_mul ω)).smul_const p).sub
          (((Real.hasDerivAt_sin _).comp s ((hasDerivAt_id s).const_mul ω)).smul_const q))
        ).congr_deriv ?_
      dsimp only [sol, Pi.zero_apply]; rw [add_zero, map_smul, map_sub, map_smul, map_smul, hp, hq]
      simp only [Function.comp_def, Pi.sub_apply, id_eq, mul_one, smul_sub, smul_add, smul_smul]
      module
    simpa [sol] using eq_exp_smul_of_isLinearSol_zero hlin t 0
  have huw_pos : 0 < ‖u‖ + ‖w‖ := by
    by_contra hle; push Not at hle
    exact huw_ne (norm_eq_zero.1 (by linarith [norm_nonneg u, norm_nonneg w]))
      (norm_eq_zero.1 (by linarith [norm_nonneg u, norm_nonneg w]))
  by_contra hno; push Not at hno
  have hpos : 0 < a + (α : ℝ) := by positivity
  set t : ℝ := (2 * (K : ℝ)) / (a + (α : ℝ)); have ht : 0 ≤ t := by positivity
  have hbound (p q : E) (hp : B p = a • p - ω • q) (hq : B q = ω • p + a • q) :
      Real.exp (a * t) * ‖p‖ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) * (‖p‖ + ‖q‖) := by
    have h1 : ‖sol p q t‖ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖p‖ := by
      simpa [hsol p q hp hq t, (sub_eq_zero.mp (hno p)).symm] using hs t ht p
    have h2 : ‖sol q (-p) t‖ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) * ‖q‖ := by
      simpa [hsol q (-p) (by rw [hq]; module) (by rw [map_neg, hp]; module) t,
        (sub_eq_zero.mp (hno q)).symm] using hs t ht q
    have hid : Real.cos (ω * t) • sol p q t + Real.sin (ω * t) • sol q (-p) t =
        Real.exp (a * t) • p := by
      simp only [sol, smul_comm _ (Real.exp (a * t)), ← smul_add]; congr 1
      calc _ = (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) • p := by module
        _ = p := by rw [Real.cos_sq_add_sin_sq, one_smul]
    have htri : Real.exp (a * t) * ‖p‖ ≤
        |Real.cos (ω * t)| * ‖sol p q t‖ + |Real.sin (ω * t)| * ‖sol q (-p) t‖ := by
      rw [← Real.norm_of_nonneg (Real.exp_pos (a * t)).le, ← norm_smul, ← hid]
      simpa only [norm_smul, Real.norm_eq_abs] using
        norm_add_le (Real.cos (ω * t) • sol p q t) (Real.sin (ω * t) • sol q (-p) t)
    nlinarith [Real.abs_cos_le_one (ω * t), Real.abs_sin_le_one (ω * t),
      norm_nonneg (sol p q t), norm_nonneg (sol q (-p) t)]
  have hnu := hbound u w hBu hBw
  have hnw : Real.exp (a * t) * ‖w‖ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) * (‖u‖ + ‖w‖) := by
    simpa [add_comm] using hbound w (-u) (by rw [hBw]; module) (by rw [map_neg, hBu]; module)
  have hmul := mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right (by linarith) huw_pos :
      Real.exp (a * t) ≤ 2 * (K : ℝ) * Real.exp (-(α : ℝ) * t)) (Real.exp_pos ((α : ℝ) * t)).le
  rw [← Real.exp_add, show a * t + (α : ℝ) * t = (a + (α : ℝ)) * t by ring,
    mul_div_cancel₀ _ hpos.ne', mul_assoc, ← Real.exp_add,
    show -(α : ℝ) * t + (α : ℝ) * t = 0 by ring, Real.exp_zero, mul_one] at hmul
  linarith [Real.add_one_le_exp (2 * (K : ℝ))]
end ShiftedDichotomy

/-! ### 2. Dichotomy Bilinear Forms and Chetaev Difference Functional -/

section DichotomyForms
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Stable dichotomy bilinear form `∫ s in Ioi 0, ⟪exp (s • B) (P u), exp (s • B) (P v)⟫`. -/
noncomputable def dichotomyStableBilin (B P : H →L[ℝ] H) (u v : H) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), ⟪exp (s • B) (P u), exp (s • B) (P v)⟫_ℝ

/-- Unstable dichotomy form `∫ s in Ioi 0, ⟪exp ((-s) • B) (u - P u), exp ((-s) • B) (v - P v)⟫`.
-/
noncomputable def dichotomyUnstableBilin (B P : H →L[ℝ] H) (u v : H) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), ⟪exp ((-s) • B) (u - P u), exp ((-s) • B) (v - P v)⟫_ℝ

/-- Chetaev dichotomy Lyapunov difference functional `Q_+(u) - Q_-(u)`. -/
noncomputable def dichotomyLyapunovDiff (B P : H →L[ℝ] H) (u : H) : ℝ :=
  dichotomyUnstableBilin B P u u - dichotomyStableBilin B P u u

section BasicAPI
variable (B P : H →L[ℝ] H)
theorem dichotomyStableBilin_def (u v : H) : dichotomyStableBilin B P u v =
    ∫ s in Set.Ioi (0 : ℝ), ⟪exp (s • B) (P u), exp (s • B) (P v)⟫_ℝ := rfl

theorem dichotomyUnstableBilin_def (u v : H) : dichotomyUnstableBilin B P u v =
    ∫ s in Set.Ioi (0 : ℝ), ⟪exp ((-s) • B) (u - P u), exp ((-s) • B) (v - P v)⟫_ℝ := rfl

theorem dichotomyLyapunovDiff_def (u : H) : dichotomyLyapunovDiff B P u =
    dichotomyUnstableBilin B P u u - dichotomyStableBilin B P u u := rfl

/-- The unstable dichotomy form for `(B, P)` equals the stable dichotomy form for `(-B, id - P)`. -/
theorem dichotomyUnstableBilin_eq_stable (u v : H) : dichotomyUnstableBilin B P u v =
    dichotomyStableBilin (-B) (ContinuousLinearMap.id ℝ H - P) u v := by
  simp only [dichotomyUnstableBilin_def, dichotomyStableBilin_def, smul_neg, ← neg_smul,
    sub_apply, ContinuousLinearMap.id_apply]

theorem dichotomyStableBilin_symm (u v : H) :
    dichotomyStableBilin B P u v = dichotomyStableBilin B P v u := by
  simp only [dichotomyStableBilin_def, real_inner_comm]

theorem dichotomyUnstableBilin_symm (u v : H) :
    dichotomyUnstableBilin B P u v = dichotomyUnstableBilin B P v u := by
  simp only [dichotomyUnstableBilin_eq_stable, dichotomyStableBilin_symm]

@[simp, grind =] theorem dichotomyStableBilin_zero_left (v : H) :
    dichotomyStableBilin B P 0 v = 0 := by simp [dichotomyStableBilin_def]

@[simp, grind =] theorem dichotomyStableBilin_zero_right (u : H) :
    dichotomyStableBilin B P u 0 = 0 := by simp [dichotomyStableBilin_def]

@[simp, grind =] theorem dichotomyUnstableBilin_zero_left (v : H) :
    dichotomyUnstableBilin B P 0 v = 0 := by rw [dichotomyUnstableBilin_eq_stable]; simp

@[simp, grind =] theorem dichotomyUnstableBilin_zero_right (u : H) :
    dichotomyUnstableBilin B P u 0 = 0 := by rw [dichotomyUnstableBilin_eq_stable]; simp

@[simp, grind =] theorem dichotomyLyapunovDiff_zero :
    dichotomyLyapunovDiff B P 0 = 0 := by simp [dichotomyLyapunovDiff_def]

@[simp, grind =] theorem dichotomyStableBilin_smul_left (a : ℝ) (u v : H) :
    dichotomyStableBilin B P (a • u) v = a * dichotomyStableBilin B P u v := by
  simp only [dichotomyStableBilin_def, map_smul, real_inner_smul_left, integral_const_mul]

@[simp, grind =] theorem dichotomyStableBilin_smul_right (a : ℝ) (u v : H) :
    dichotomyStableBilin B P u (a • v) = a * dichotomyStableBilin B P u v := by
  rw [dichotomyStableBilin_symm, dichotomyStableBilin_smul_left, dichotomyStableBilin_symm]

@[simp, grind =] theorem dichotomyUnstableBilin_smul_left (a : ℝ) (u v : H) :
    dichotomyUnstableBilin B P (a • u) v = a * dichotomyUnstableBilin B P u v := by
  simp only [dichotomyUnstableBilin_eq_stable, dichotomyStableBilin_smul_left]

@[simp, grind =] theorem dichotomyUnstableBilin_smul_right (a : ℝ) (u v : H) :
    dichotomyUnstableBilin B P u (a • v) = a * dichotomyUnstableBilin B P u v := by
  simp only [dichotomyUnstableBilin_eq_stable, dichotomyStableBilin_smul_right]

@[simp, grind =] theorem dichotomyLyapunovDiff_smul (a : ℝ) (u : H) :
    dichotomyLyapunovDiff B P (a • u) = a ^ 2 * dichotomyLyapunovDiff B P u := by
  simp [dichotomyLyapunovDiff_def]; ring

/-- Nonnegativity of `u ↦ dichotomyStableBilin B P u u`. -/
theorem dichotomyStableBilin_self_nonneg (u : H) : 0 ≤ dichotomyStableBilin B P u u := by
  simpa only [dichotomyStableBilin_def, real_inner_self_eq_norm_sq] using
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `u ↦ dichotomyUnstableBilin B P u u`. -/
theorem dichotomyUnstableBilin_self_nonneg (u : H) : 0 ≤ dichotomyUnstableBilin B P u u :=
  dichotomyUnstableBilin_eq_stable B P u u ▸ dichotomyStableBilin_self_nonneg _ _ u
end BasicAPI

private lemma unstable_decay_to_stable {B P : H →L[ℝ] H} {K α : ℝ≥0}
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : H, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    ∀ t : ℝ, 0 ≤ t → ∀ v : H, ‖exp (t • (-B)) ((ContinuousLinearMap.id ℝ H - P) v)‖ ≤
      K * Real.exp (-α * t) * ‖v‖ := fun t ht v ↦ by
  have h := hu (-t) (by linarith) v; rw [mul_neg, ← neg_mul] at h
  simpa only [smul_neg, ← neg_smul, sub_apply, ContinuousLinearMap.id_apply] using h

section StableProps
variable [CompleteSpace H] {B P : H →L[ℝ] H} {K α : ℝ≥0} (hα : 0 < α)
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : H, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
include hα hs

private lemma stable_integrableOn_and_bound (u v : H) :
    IntegrableOn (fun s : ℝ ↦ ⟪exp (s • B) (P u), exp (s • B) (P v)⟫_ℝ) (Set.Ioi 0) ∧
      |dichotomyStableBilin B P u v| ≤ ((K : ℝ) ^ 2 / (2 * (α : ℝ))) * ‖u‖ * ‖v‖ := by
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  have hpt (s : ℝ) (hs0 : 0 ≤ s) : ‖⟪exp (s • B) (P u), exp (s • B) (P v)⟫_ℝ‖ ≤
      ((K : ℝ) ^ 2 * ‖u‖ * ‖v‖) * Real.exp (-(2 * (α : ℝ)) * s) :=
    (norm_inner_le_norm _ _).trans <| (mul_le_mul (hs s hs0 u) (hs s hs0 v) (norm_nonneg _)
      (by positivity)).trans_eq <| by
        rw [show -(2 * (α : ℝ)) * s = -(α : ℝ) * s + -(α : ℝ) * s by ring, Real.exp_add]; ring
  have hdom := (integrableOn_exp_mul_Ioi (a := -(2 * (α : ℝ))) (by linarith) 0).const_mul
    ((K : ℝ) ^ 2 * ‖u‖ * ‖v‖)
  have hint := hdom.mono' (((differentiable_exp_smul_const ℝ B).continuous.clm_apply
    continuous_const).inner ((differentiable_exp_smul_const ℝ B).continuous.clm_apply
    continuous_const)).aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs0; exact hpt s hs0.le)
  refine ⟨hint, (Real.norm_eq_abs _).symm.trans_le <| (norm_integral_le_integral_norm _).trans <|
    (setIntegral_mono_on hint.norm hdom measurableSet_Ioi fun s hs0 ↦ hpt s hs0.le).trans_eq ?_⟩
  rw [integral_const_mul, integral_exp_mul_Ioi (a := -(2 * (α : ℝ))) (by linarith) 0,
    mul_zero, Real.exp_zero, neg_div_neg_eq]; ring

/-- Bilinear boundedness of `ODE.dichotomyStableBilin` under forward decay on `range P`. -/
theorem abs_dichotomyStableBilin_le (u v : H) :
    |dichotomyStableBilin B P u v| ≤ ((K : ℝ) ^ 2 / (2 * (α : ℝ))) * ‖u‖ * ‖v‖ :=
  (stable_integrableOn_and_bound hα hs u v).2

private lemma dichotomyStableBilin_add_right (u v₁ v₂ : H) : dichotomyStableBilin B P u (v₁ + v₂) =
    dichotomyStableBilin B P u v₁ + dichotomyStableBilin B P u v₂ := by
  simpa only [dichotomyStableBilin_def, map_add, inner_add_right] using integral_add
    (stable_integrableOn_and_bound hα hs u v₁).1 (stable_integrableOn_and_bound hα hs u v₂).1

private lemma le_dichotomyStableBilin_self (u : H) :
    (1 / (2 * (‖B‖ + 1))) * ‖P u‖ ^ 2 ≤ dichotomyStableBilin B P u u := by
  let M : ℝ := ‖B‖ + 1; have hM : 0 < M := by positivity
  have hpt : ∀ s ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(2 * M) * s) * ‖P u‖ ^ 2 ≤ ‖exp (s • B) (P u)‖ ^ 2 := fun s hs0 ↦ by
    have h1 : ‖P u‖ ≤ Real.exp (M * s) * ‖exp (s • B) (P u)‖ := calc
      ‖P u‖ = ‖exp ((-s) • B) (exp (s • B) (P u))‖ := by
        rw [← ContinuousLinearMap.exp_add_smul_apply, neg_add_cancel, zero_smul, exp_zero]; rfl
      _ ≤ ‖exp ((-s) • B)‖ * ‖exp (s • B) (P u)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.exp (M * s) * ‖exp (s • B) (P u)‖ := mul_le_mul_of_nonneg_right
        ((TauCeti.norm_exp_smul_le (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := H)) B (-s)).trans
          (Real.exp_le_exp.mpr (by rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hs0.out.le]
                                   dsimp [M]; nlinarith [hs0.out]))) (norm_nonneg _)
    have hle : Real.exp (-(M * s)) * ‖P u‖ ≤ ‖exp (s • B) (P u)‖ := by
      simpa only [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] using
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(M * s))).le
    exact (by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring :
      Real.exp (-(2 * M) * s) * ‖P u‖ ^ 2 = (Real.exp (-(M * s)) * ‖P u‖) ^ 2).trans_le
      (pow_le_pow_left₀ (by positivity) hle 2)
  have hint := setIntegral_mono_on
    ((integrableOn_exp_mul_Ioi (a := -(2 * M)) (by linarith) 0).mul_const (‖P u‖ ^ 2))
    (by simpa only [real_inner_self_eq_norm_sq] using (stable_integrableOn_and_bound hα hs u u).1)
    measurableSet_Ioi hpt
  rw [integral_mul_const, integral_exp_mul_Ioi (a := -(2 * M)) (by linarith) 0, mul_zero,
    Real.exp_zero, neg_div_neg_eq] at hint
  simpa only [dichotomyStableBilin_def, real_inner_self_eq_norm_sq] using hint

/-- **Stable dichotomy Lyapunov equation**: `2 * dichotomyStableBilin B P u (B u) = -‖P u‖ ^ 2`. -/
theorem two_mul_dichotomyStableBilin_apply (hBP : Commute B P) (u : H) :
    2 * dichotomyStableBilin B P u (B u) = -(‖P u‖ ^ 2) := by
  have hg_deriv (s : ℝ) : HasDerivAt (fun τ ↦ ‖exp (τ • B) (P u)‖ ^ 2)
      (2 * ⟪exp (s • B) (P u), exp (s • B) (P (B u))⟫_ℝ) s := by
    have horb : HasDerivAt (fun τ : ℝ ↦ exp (τ • B) (P u)) (exp (s • B) (P (B u))) s := by
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, show B (P u) = P (B u)
        by simpa [ContinuousLinearMap.mul_def] using DFunLike.congr_fun hBP.eq u] using
        (hasDerivAt_exp_smul_const B s).clm_apply (hasDerivAt_const s (P u))
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm (exp (s • B) (P (B u))),
      ← two_mul] using horb.inner ℝ horb
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun s _ ↦ hg_deriv s)
    ((stable_integrableOn_and_bound hα hs u (B u)).1.const_mul 2)
    (squeeze_zero' (g := fun s : ℝ ↦ ((K : ℝ) * Real.exp (-(α : ℝ) * s) * ‖u‖) ^ 2)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs0
          exact pow_le_pow_left₀ (norm_nonneg _) (hs s hs0 u) 2)
      (by simpa [mul_zero, zero_mul, zero_pow two_ne_zero] using
        (((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (neg_lt_zero.mpr (NNReal.coe_pos.2 hα)))).const_mul (K : ℝ)).mul_const ‖u‖).pow 2))
  rw [integral_const_mul, ← dichotomyStableBilin_def, zero_sub] at hftc; simpa using hftc

private lemma exists_hasFDerivAt_dichotomyStableBilin_self (u : H) :
    ∃ L : H →L[ℝ] ℝ, HasFDerivAt (fun v ↦ dichotomyStableBilin B P v v) L u ∧
      ∀ h : H, L h = 2 * dichotomyStableBilin B P u h := by
  let C : ℝ := (K : ℝ) ^ 2 / (2 * (α : ℝ)) + 1; have hC : 0 < C := by positivity
  have hbd (a b : H) : |dichotomyStableBilin B P a b| ≤ C * ‖a‖ * ‖b‖ :=
    (abs_dichotomyStableBilin_le hα hs a b).trans (by
      nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg b)])
  refine ⟨LinearMap.mkContinuous
      { toFun := fun h ↦ 2 * dichotomyStableBilin B P u h
        map_add' := fun _ _ ↦ by rw [dichotomyStableBilin_add_right hα hs]; ring
        map_smul' := fun _ _ ↦ by simp [dichotomyStableBilin_smul_right]; ring }
      (2 * C * ‖u‖) fun h ↦ by
        rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
        nlinarith [hbd u h], ?_, fun _ ↦ rfl⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : H) (div_pos hε hC)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hdiff : dichotomyStableBilin B P (u + h) (u + h) - dichotomyStableBilin B P u u -
      2 * dichotomyStableBilin B P u h = dichotomyStableBilin B P h h := by
    rw [dichotomyStableBilin_add_right hα hs, dichotomyStableBilin_symm B P (u + h) u,
      dichotomyStableBilin_add_right hα hs, dichotomyStableBilin_symm B P (u + h) h,
      dichotomyStableBilin_add_right hα hs, dichotomyStableBilin_symm B P h u]; ring
  change ‖dichotomyStableBilin B P (u + h) (u + h) - dichotomyStableBilin B P u u -
    2 * dichotomyStableBilin B P u h‖ ≤ _; rw [hdiff, Real.norm_eq_abs]
  exact (hbd h h).trans (by gcongr; exact (lt_div_iff₀' hC).mp hh |>.le)
end StableProps

section UnstableProps
variable [CompleteSpace H] {B P : H →L[ℝ] H} {K α : ℝ≥0} (hα : 0 < α)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : H, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
include hα hu

/-- Bilinear boundedness of `ODE.dichotomyUnstableBilin` under backward decay on `range (1 - P)`. -/
theorem abs_dichotomyUnstableBilin_le (u v : H) :
    |dichotomyUnstableBilin B P u v| ≤ ((K : ℝ) ^ 2 / (2 * (α : ℝ))) * ‖u‖ * ‖v‖ :=
  dichotomyUnstableBilin_eq_stable B P u v ▸
    abs_dichotomyStableBilin_le hα (unstable_decay_to_stable hu) u v

/-- Coercivity: `(1 / (2 * (‖B‖ + 1))) * ‖u - P u‖ ^ 2 ≤ dichotomyUnstableBilin B P u u`. -/
theorem le_dichotomyUnstableBilin_self (u : H) :
    (1 / (2 * (‖B‖ + 1))) * ‖u - P u‖ ^ 2 ≤ dichotomyUnstableBilin B P u u := by
  rw [dichotomyUnstableBilin_eq_stable]
  simpa only [norm_neg, sub_apply, ContinuousLinearMap.id_apply] using
    le_dichotomyStableBilin_self hα (unstable_decay_to_stable hu) u

/-- Strict positivity of `ODE.dichotomyLyapunovDiff B P` on any nonzero `v₀ - P v₀`. -/
theorem dichotomyLyapunovDiff_pos_of_sub_apply_ne_zero (hP : IsIdempotentElem P)
    {v₀ : H} (hv₀ : v₀ - P v₀ ≠ 0) : 0 < dichotomyLyapunovDiff B P (v₀ - P v₀) := by
  have hPu : P (v₀ - P v₀) = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa [ContinuousLinearMap.mul_def] using (DFunLike.congr_fun hP.eq v₀).symm
  have hcoerc := le_dichotomyUnstableBilin_self hα hu (v₀ - P v₀); rw [hPu, sub_zero] at hcoerc
  rw [dichotomyLyapunovDiff_def, show dichotomyStableBilin B P (v₀ - P v₀) (v₀ - P v₀) = 0 by
    simp [dichotomyStableBilin_def, hPu], sub_zero]
  exact lt_of_lt_of_le (by positivity) hcoerc

/-- Unstable Lyapunov equation: `2 * dichotomyUnstableBilin B P u (B u) = ‖u - P u‖ ^ 2`. -/
theorem two_mul_dichotomyUnstableBilin_apply (hBP : Commute B P) (u : H) :
    2 * dichotomyUnstableBilin B P u (B u) = ‖u - P u‖ ^ 2 := by
  have hcomm : Commute (-B) (ContinuousLinearMap.id ℝ H - P) := by
    rw [commute_iff_eq]; ext x; have h := DFunLike.congr_fun hBP.eq x
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, neg_apply, sub_apply,
      ContinuousLinearMap.id_apply, map_sub, map_neg] at h ⊢; rw [h]; abel
  have h := two_mul_dichotomyStableBilin_apply hα (unstable_decay_to_stable hu) hcomm u
  rw [← dichotomyUnstableBilin_eq_stable, neg_apply, show -B u = (-1 : ℝ) • B u by simp,
    dichotomyUnstableBilin_smul_right, sub_apply, ContinuousLinearMap.id_apply] at h; linarith

variable (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : H, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
include hs

/-- Fréchet differentiability of `ODE.dichotomyLyapunovDiff` under an exponential dichotomy. -/
theorem exists_hasFDerivAt_dichotomyLyapunovDiff (u : H) :
    ∃ L : H →L[ℝ] ℝ, HasFDerivAt (dichotomyLyapunovDiff B P) L u ∧
      ∀ h : H, L h = 2 * (dichotomyUnstableBilin B P u h - dichotomyStableBilin B P u h) := by
  obtain ⟨L₁, hL₁, hL₁_eq⟩ :=
    exists_hasFDerivAt_dichotomyStableBilin_self hα (unstable_decay_to_stable hu) u
  obtain ⟨L₂, hL₂, hL₂_eq⟩ := exists_hasFDerivAt_dichotomyStableBilin_self hα hs u
  refine ⟨L₁ - L₂, ?_, fun h ↦ by
    simp only [sub_apply, hL₁_eq, hL₂_eq, ← dichotomyUnstableBilin_eq_stable]; ring⟩
  simpa only [show (fun v ↦ dichotomyStableBilin (-B) (ContinuousLinearMap.id ℝ H - P) v v) -
      (fun v ↦ dichotomyStableBilin B P v v) = dichotomyLyapunovDiff B P from
    funext fun v ↦ by simp [dichotomyLyapunovDiff_def, dichotomyUnstableBilin_eq_stable]] using
    hL₁.sub hL₂

/-- Chain rule for `ODE.dichotomyLyapunovDiff` along a curve `y : ℝ → H` with derivative `y'`. -/
theorem hasDerivWithinAt_dichotomyLyapunovDiff_comp {y : ℝ → H} {y' : H} {s : Set ℝ} {t : ℝ}
    (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun τ ↦ dichotomyLyapunovDiff B P (y τ))
      (2 * (dichotomyUnstableBilin B P (y t) y' - dichotomyStableBilin B P (y t) y')) s t := by
  obtain ⟨L, hL, hL_eq⟩ := exists_hasFDerivAt_dichotomyLyapunovDiff hα hu hs (y t)
  simpa only [Function.comp_def, hL_eq] using hL.comp_hasDerivWithinAt t hy
end UnstableProps
end DichotomyForms

/-! ### 3. Lyapunov's First-Method Instability Theorem -/

section FirstMethodInstability

private lemma exists_ball_exit_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {x₀ : H} {A : H →L[ℝ] H} {r_max : ℝ} (hr_max : 0 < r_max)
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀)
    (hpos : ∃ z : ℂ, aeval z (A : H →ₗ[ℝ] H).charpoly = 0 ∧ 0 < z.re) :
    ∃ r ∈ Set.Ioo (0 : ℝ) r_max, ∀ δ > (0 : ℝ), ∃ y₀ : H, ‖y₀ - x₀‖ < δ ∧
      ∀ x : ℝ → H, ContinuousOn x (Set.Ici 0) → x 0 = y₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ∃ t ≥ (0 : ℝ), r ≤ ‖x t - x₀‖ := by
  have := FiniteDimensional.completeSpace ℝ H
  obtain ⟨z₀, hz₀, hz₀_re⟩ := hpos
  obtain ⟨c, ⟨hc_pos, hc_lt⟩, hB_hyp⟩ := exists_shift_isSpectrallyHyperbolic A hz₀_re
  let B : H →L[ℝ] H := A - c • ContinuousLinearMap.id ℝ H
  obtain ⟨P, hP, hBP, K, α, hK, hα, hs, hu⟩ := hB_hyp.exists_dichotomy
  obtain ⟨v₀, hv₀⟩ := exists_unstable_vec_of_dichotomy B P hα hs ⟨z₀ - (c : ℂ),
    by rw [aeval_charpoly_sub_smul, sub_add_cancel]; exact hz₀, by simp [sub_pos.mpr hc_lt]⟩
  let u₀ : H := v₀ - P v₀; have hu₀_norm : 0 < ‖u₀‖ := norm_pos_iff.mpr hv₀
  have hW_u₀ := dichotomyLyapunovDiff_pos_of_sub_apply_ne_zero hα hu hP hv₀
  let Cb : ℝ := (K : ℝ) ^ 2 / (2 * (α : ℝ))
  have hCb : 0 < Cb := by have := NNReal.coe_pos.2 hK; have := NNReal.coe_pos.2 hα; positivity
  obtain ⟨ρ, hρ, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (8 * Cb)))
  let r : ℝ := min (ρ / 2) (r_max / 2)
  refine ⟨r, ⟨lt_min (half_pos hρ) (half_pos hr_max),
    (min_le_right _ _).trans_lt (half_lt_self hr_max)⟩, fun δ hδ ↦ ?_⟩
  let s : ℝ := δ / (2 * ‖u₀‖); have hs_pos : 0 < s := by positivity
  refine ⟨x₀ + s • u₀, ?_, fun x hx_cont hx0 hx_deriv ↦ ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
    dsimp only [s]; field_simp [hu₀_norm.ne']; linarith
  · by_contra hstay; push Not at hstay
    let φ (t : ℝ) : ℝ := dichotomyLyapunovDiff B P (x t - x₀)
    let φ' (t : ℝ) : ℝ := 2 * (dichotomyUnstableBilin B P (x t - x₀) (f (x t)) -
      dichotomyStableBilin B P (x t - x₀) (f (x t)))
    have hφ_ineq : ∀ t ∈ Set.Ici (0 : ℝ), -φ' t ≤ -(-(2 * c)) * (-φ t) := fun t ht ↦ by
      set u : H := x t - x₀; set w : H := f (x t) - A u
      have hw_le : ‖w‖ ≤ (1 / (8 * Cb)) * ‖u‖ := by
        have hlt : dist (x t) x₀ < ρ := by
          rw [dist_eq_norm]; exact (hstay t ht).trans ((min_le_left _ _).trans_lt (half_lt_self hρ))
        simpa only [hf0, sub_zero, u, w] using hrem hlt
      have hφ'_eq : φ' t = ‖u - P u‖ ^ 2 + ‖P u‖ ^ 2 + 2 * c * φ t +
          2 * (dichotomyUnstableBilin B P u w - dichotomyStableBilin B P u w) := by
        dsimp only [φ', φ]
        rw [show f (x t) = (B u + c • u) + w by
            simp only [w, B, sub_apply, smul_apply, ContinuousLinearMap.id_apply]; abel,
          dichotomyUnstableBilin_eq_stable,
          dichotomyStableBilin_add_right hα (unstable_decay_to_stable hu),
          dichotomyStableBilin_add_right hα (unstable_decay_to_stable hu),
          ← dichotomyUnstableBilin_eq_stable, ← dichotomyUnstableBilin_eq_stable,
          ← dichotomyUnstableBilin_eq_stable, dichotomyStableBilin_add_right hα hs,
          dichotomyStableBilin_add_right hα hs, dichotomyUnstableBilin_smul_right,
          dichotomyStableBilin_smul_right, dichotomyLyapunovDiff_def]
        linarith [two_mul_dichotomyUnstableBilin_apply hα hu hBP u,
          two_mul_dichotomyStableBilin_apply hα hs hBP u]
      have h3 : |dichotomyUnstableBilin B P u w - dichotomyStableBilin B P u w| ≤
          (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        have h4 := (mul_le_mul_of_nonneg_left hw_le (by positivity : 0 ≤ 2 * Cb * ‖u‖)).trans_eq
          (by field_simp [hCb.ne']; ring : 2 * Cb * ‖u‖ * (1 / (8 * Cb) * ‖u‖) = (1 / 4) * ‖u‖ ^ 2)
        dsimp [Cb] at *; linarith [abs_sub (dichotomyUnstableBilin B P u w)
          (dichotomyStableBilin B P u w), abs_dichotomyUnstableBilin_le hα hu u w,
          abs_dichotomyStableBilin_le hα hs u w]
      have htri : ‖u‖ ≤ ‖u - P u‖ + ‖P u‖ := by simpa using norm_add_le (u - P u) (P u)
      nlinarith [pow_le_pow_left₀ (norm_nonneg u) htri 2, sq_nonneg (‖u - P u‖ - ‖P u‖),
        (abs_le.mp h3).1]
    have hφ0_pos : 0 < φ 0 := by
      simp only [φ, hx0, add_sub_cancel_left, dichotomyLyapunovDiff_smul]; positivity
    let T : ℝ := (Cb * r ^ 2 / φ 0) / (2 * c); have hT : 0 ≤ T := by positivity
    have hgron : -φ T ≤ -φ 0 * Real.exp (2 * c * T) := by
      simpa only [sub_zero, neg_neg] using le_mul_exp_of_hasDerivWithinAt_le_neg_mul
        (V := fun t ↦ -φ t) (V' := fun t ↦ -φ' t)
        (((continuous_iff_continuousAt.mpr fun u ↦ (exists_hasFDerivAt_dichotomyLyapunovDiff
          hα hu hs u).choose_spec.1.continuousAt).comp_continuousOn
          (hx_cont.sub continuousOn_const)).neg)
        (fun t ht ↦ (hasDerivWithinAt_dichotomyLyapunovDiff_comp hα hu hs
          (((hx_deriv t ht).mono (Set.Ici_subset_Ici.mpr ht)).sub_const x₀)).neg) hφ_ineq hT
    have hφT_le : φ T ≤ Cb * r ^ 2 := by
      have h2 := (le_abs_self _).trans (abs_dichotomyUnstableBilin_le hα hu (x T - x₀) (x T - x₀))
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (hstay T hT).le 2
      dsimp [φ, Cb] at *; rw [dichotomyLyapunovDiff_def]
      nlinarith [dichotomyStableBilin_self_nonneg B P (x T - x₀)]
    have hexp : φ 0 + Cb * r ^ 2 ≤ φ 0 * Real.exp (2 * c * T) :=
      (by dsimp only [T]; field_simp [hc_pos.ne', hφ0_pos.ne'] :
        φ 0 + Cb * r ^ 2 = φ 0 * (1 + 2 * c * T)).trans_le
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * c * T)]) hφ0_pos.le)
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E} {x₀ : E} {A : E →L[ℝ] E}

/-- **Lyapunov's first-method instability theorem (ball-exit form)**: if `f x₀ = 0`,
`HasFDerivAt f A x₀`, and `A` has an eigenvalue with `Re > 0`, some `r ∈ (0, r_max)` is exited. -/
theorem exists_ball_exit_of_hasFDerivAt_exists_pos_re_eigenvalue {r_max : ℝ} (hr_max : 0 < r_max)
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀)
    (hpos : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ∃ r ∈ Set.Ioo (0 : ℝ) r_max, ∀ δ > (0 : ℝ), ∃ y₀ : E, ‖y₀ - x₀‖ < δ ∧
      ∀ x : ℝ → E, ContinuousOn x (Set.Ici 0) → x 0 = y₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ∃ t ≥ (0 : ℝ), r ≤ ‖x t - x₀‖ := by
  have hnt : Nontrivial E := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h; obtain ⟨z, hz, _⟩ := hpos
    rw [Subsingleton.elim (A : E →ₗ[ℝ] E) 1, LinearMap.charpoly_one,
      Module.finrank_zero_of_subsingleton, pow_zero, map_one] at hz; exact one_ne_zero hz
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E ≃L[ℝ] H := ((Module.finBasis ℝ E).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv
  let AH : H →L[ℝ] H := (e : E →L[ℝ] H).comp (A.comp (e.symm : H →L[ℝ] E))
  let g (y : H) : H := e (f (e.symm y)); let z₀ : H := e x₀
  let C₁ : ℝ := ‖(e : E →L[ℝ] H)‖; let C₂ : ℝ := ‖(e.symm : H →L[ℝ] E)‖
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hC₁ : 0 < C₁ := norm_pos_iff.mpr fun h ↦ hv₀ (e.injective (by simpa using congr($h v₀)))
  have hC₂ : 0 < C₂ := norm_pos_iff.mpr fun h ↦ hv₀ (by simpa using congr($h (e v₀)))
  obtain ⟨rH, ⟨hrH_pos, hrH_lt⟩, hexitH⟩ := exists_ball_exit_innerProductSpace
    (r_max := r_max * C₁) (mul_pos hr_max hC₁) (by simp [z₀, hf0])
    ((e : E →L[ℝ] H).hasFDerivAt.comp z₀ ((show HasFDerivAt f A (e.symm z₀) by
      simpa [z₀] using hfderiv).comp z₀ (e.symm : H →L[ℝ] E).hasFDerivAt))
    (by simpa only [AH, ContinuousLinearMap.charpoly_conj] using hpos)
  refine ⟨rH / C₁, ⟨div_pos hrH_pos hC₁, (div_lt_iff₀ hC₁).mpr hrH_lt⟩, fun δ hδ ↦ ?_⟩
  obtain ⟨w₀, hw₀_lt, hw₀_exit⟩ := hexitH (δ / C₂) (div_pos hδ hC₂)
  refine ⟨e.symm w₀, ?_, fun x hx_cont hx0 hx_deriv ↦ ?_⟩
  · have hle : ‖e.symm w₀ - x₀‖ ≤ C₂ * ‖w₀ - z₀‖ := by
      simpa [z₀] using ContinuousLinearMap.le_opNorm (e.symm : H →L[ℝ] E) (w₀ - z₀)
    exact hle.trans_lt ((mul_lt_mul_of_pos_left hw₀_lt hC₂).trans_eq (mul_div_cancel₀ δ hC₂.ne'))
  · obtain ⟨t, ht, hrt⟩ := hw₀_exit (fun t ↦ e (x t)) (e.continuous.comp_continuousOn hx_cont)
      (by simp [hx0]) fun t ht ↦ by
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, g,
          ContinuousLinearEquiv.symm_apply_apply] using
          (e : E →L[ℝ] H).hasFDerivAt.comp_hasDerivWithinAt t (hx_deriv t ht)
    exact ⟨t, ht, (div_le_iff₀' hC₁).mpr (hrt.trans (by
      simpa [z₀] using ContinuousLinearMap.le_opNorm (e : E →L[ℝ] H) (x t - x₀)))⟩

/-- **Lyapunov's first-method instability theorem (exit form)**: an eigenvalue of `A` with
`Re > 0` yields `r > 0` exited by `[0, ∞)` solutions from arbitrarily close initial states. -/
theorem exists_exit_of_hasFDerivAt_exists_pos_re_eigenvalue
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀)
    (hpos : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ y₀ : E, ‖y₀ - x₀‖ < δ ∧
      ∀ x : ℝ → E, ContinuousOn x (Set.Ici 0) → x 0 = y₀ →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ∃ t ≥ (0 : ℝ), r ≤ ‖x t - x₀‖ :=
  let ⟨r, hr, hexit⟩ :=
    exists_ball_exit_of_hasFDerivAt_exists_pos_re_eigenvalue one_pos hf0 hfderiv hpos
  ⟨r, hr.1, hexit⟩

/-- **Lyapunov's first-method instability theorem (locally Lipschitz form)**: if `f x₀ = 0`,
`HasFDerivAt f A x₀`, `f` is locally Lipschitz near `x₀`, and `A` has an eigenvalue with `Re > 0`,
then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_hasFDerivAt_exists_pos_re_eigenvalue
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f A x₀)
    (hlip : ∃ U ∈ 𝓝 x₀, ∃ K : ℝ≥0, LipschitzOnWith K f U)
    (hpos : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ := by
  have := FiniteDimensional.completeSpace ℝ E
  intro hstab; obtain ⟨U, hU, K, hK⟩ := hlip; obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨r, ⟨hr_pos, hr_lt⟩, hexit⟩ :=
    exists_ball_exit_of_hasFDerivAt_exists_pos_re_eigenvalue hR hf0 hfderiv hpos
  obtain ⟨δ, hδ, hstab'⟩ := hstab.2 (r / 2) (half_pos hr_pos)
  obtain ⟨y₀, hy₀_lt, hy₀_exit⟩ := hexit (min δ (r / 2)) (lt_min hδ (half_pos hr_pos))
  have hy₀_mem : y₀ ∈ Metric.ball x₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hy₀_lt.trans_le (min_le_right _ _)).trans ((half_lt_self hr_pos).trans hr_lt)
  rcases exists_globalForwardODESol_or_compact_exit Metric.isOpen_ball
    (fun _ hz ↦ ⟨K, _, mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hz),
      hK.mono hR_sub⟩) hy₀_mem with ⟨x, hx, _⟩ | ⟨_, _, x, _, hx, _, hcomp_exit⟩
  · obtain ⟨t, ht, hrt⟩ := hy₀_exit x hx.continuousOn hx.apply_zero
      (fun _ hs ↦ hx.hasDerivWithinAt hs)
    linarith [hstab' t ht x (hx.apply_zero.symm ▸ (hx.restrict_Icc ht).mono_domain (subset_univ _))
      (hx.apply_zero.symm ▸ hy₀_lt.trans_le (min_le_left _ _)) t ⟨ht, le_rfl⟩]
  · obtain ⟨t₀, ht₀, hout⟩ := hcomp_exit (Metric.closedBall x₀ (r / 2)) (isCompact_closedBall _ _)
      (Metric.closedBall_subset_ball ((half_lt_self hr_pos).trans hr_lt))
    exact hout t₀ ⟨le_rfl, ht₀.2⟩ (by rw [Metric.mem_closedBall, dist_eq_norm]; exact
      (hstab' t₀ ht₀.1 x (hx.apply_zero.symm ▸ (hx.restrict_Icc ht₀.1 ht₀.2).mono_domain
        (subset_univ _)) (hx.apply_zero.symm ▸ hy₀_lt.trans_le (min_le_left _ _)) t₀
        ⟨ht₀.1, le_rfl⟩).le)

/-- **Lyapunov's first-method instability theorem (`C¹` form)**: if `f x₀ = 0`, `f` is `C¹` at
`x₀` with derivative `A`, and `A` has an eigenvalue with `Re > 0`, `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_contDiffAt_exists_pos_re_eigenvalue
    (hf0 : f x₀ = 0) (hf_c1 : ContDiffAt ℝ 1 f x₀) (hfderiv : HasFDerivAt f A x₀)
    (hpos : ∃ z : ℂ, aeval z (A : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re) :
    ¬ IsLyapunovStable f x₀ :=
  let ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  not_isLyapunovStable_of_hasFDerivAt_exists_pos_re_eigenvalue hf0 hfderiv ⟨U, hU, K, hK⟩ hpos
end FirstMethodInstability

/-! ### 4. Base-Case and Sharpness Witnesses -/

section Witnesses

/-- **Positive planar spiral-source witness**: `Matrix.of ![![1, -1], ![1, 1]]` has eigenvalue
`1 + i` (`Re = 1 > 0`), is not Lyapunov stable at `0`, and forces uniform ball exit. -/
theorem not_isLyapunovStable_spiralSource_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![1, 1]]
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) M
    (aeval (1 + Complex.I) (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly =
        0 ∧ 0 < (1 + Complex.I).re) ∧ ¬ IsLyapunovStable A 0 ∧
      (∃ r > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ y₀ : EuclideanSpace ℝ (Fin 2), ‖y₀ - 0‖ < δ ∧
        ∀ x : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousOn x (Set.Ici 0) → x 0 = y₀ →
          (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (A (x t)) (Set.Ici 0) t) →
          ∃ t ≥ (0 : ℝ), r ≤ ‖x t - 0‖) := by
  dsimp only; set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1], ![1, 1]]
  set A := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hchar : aeval (1 + Complex.I) A.toLinearMap.charpoly = 0 := by
    rw [Matrix.charpoly_toEuclideanCLM, Matrix.charpoly_fin_two]
    simp [M, Matrix.trace_fin_two, Matrix.det_fin_two]; ring_nf; simp [Complex.I_sq]
  have hpos : ∃ z : ℂ, aeval z A.toLinearMap.charpoly = 0 ∧ 0 < z.re := ⟨_, hchar, by norm_num⟩
  exact ⟨⟨hchar, by norm_num⟩,
    not_isLyapunovStable_of_hasFDerivAt_exists_pos_re_eigenvalue (map_zero A) A.hasFDerivAt
      ⟨Set.univ, Filter.univ_mem, ‖A‖₊, A.lipschitzWith.lipschitzOnWith⟩ hpos,
    exists_exit_of_hasFDerivAt_exists_pos_re_eigenvalue (map_zero A) A.hasFDerivAt hpos⟩

/-- **Sharpness witness (planar center)**: `Matrix.of ![![0, -1], ![1, 0]]` has purely imaginary
eigenvalues (`Re = 0`), preserves Euclidean norm along trajectories, and is Lyapunov stable. -/
theorem isLyapunovStable_center_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![1, 0]]
    let A := Matrix.toEuclideanCLM (𝕜 := ℝ) M
    (∀ z : ℂ, aeval z
        (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).charpoly = 0 → z.re = 0) ∧
      (∀ T ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
        IsLocalForwardODESol A Set.univ (x 0) T x → ∀ t ∈ Set.Icc 0 T, ‖x t‖ = ‖x 0‖) ∧
      IsLyapunovStable A 0 := by
  dsimp only; set M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), -1], ![1, 0]]
  set A := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have heig : ∀ z : ℂ, aeval z A.toLinearMap.charpoly = 0 → z.re = 0 := fun z hz ↦ by
    rw [Matrix.charpoly_toEuclideanCLM, Matrix.charpoly_fin_two] at hz
    have hz' : z ^ 2 + 1 = 0 := by simpa [M, Matrix.trace_fin_two, Matrix.det_fin_two] using hz
    rcases mul_eq_zero.mp (by linear_combination hz' - Complex.I_sq :
      (z - Complex.I) * (z + Complex.I) = 0) with h | h
    · rw [sub_eq_zero.mp h]; simp
    · rw [eq_neg_of_add_eq_zero_left h]; simp
  have hinner (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, A v⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [A, M, Matrix.vecHead, Matrix.vecTail]; ring
  have hnorm_const : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsLocalForwardODESol A Set.univ (x 0) T x → ∀ t ∈ Set.Icc 0 T, ‖x t‖ = ‖x 0‖ := by
    intro T _ x hx t ht
    have hcont : ContinuousOn (fun s ↦ ‖x s‖ ^ 2) (Set.Icc 0 T) := hx.continuousOn.norm.pow 2
    have hderiv (s : ℝ) (hs : s ∈ Set.Ico 0 T) :
        HasDerivWithinAt (fun τ ↦ ‖x τ‖ ^ 2) 0 (Set.Ici s) s := by
      simpa [hinner (x s)] using hasDerivWithinAt_norm_sq (hx.hasDerivWithinAt_Ici hs)
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hcont hderiv
      (fun _ _ ↦ by simp) ht
    have hge := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hcont.neg
      (fun s hs ↦ by simpa using (hderiv s hs).neg) (fun _ _ ↦ by simp) ht
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Pi.neg_apply] at hle hge
    nlinarith [le_antisymm hle (by linarith : ‖x 0‖ ^ 2 ≤ ‖x t‖ ^ 2),
      norm_nonneg (x t), norm_nonneg (x 0)]
  refine ⟨heig, hnorm_const, map_zero A, fun ε hε ↦ ⟨ε, hε, fun T hT x hx h0 t ht ↦ ?_⟩⟩
  simpa only [sub_zero, hnorm_const T hT x hx t ht] using h0
end Witnesses

end ODE
