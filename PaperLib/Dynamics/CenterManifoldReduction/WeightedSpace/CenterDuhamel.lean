module

public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Center Duhamel and Homogeneous Flow Operators on Exponentially Weighted Spaces

The center Duhamel integral (`Dynamics.centerDuhamelIntegral`), the homogeneous flow operator
(`Dynamics.centerHomogeneousCLM`), and the center Duhamel operator (`Dynamics.centerDuhamelCLM`)
on exponentially weighted Banach curve spaces `C_η(ℝ, E_c)` (`Dynamics.ExpWeightedMap`), together
with the sharp `K_c / (η - γ)` weighted operator norm bound, everywhere ODE differentiability
`u' = A_c u + f`, and the variation-of-constants characterization in `C_η(ℝ, E_c)` for `γ < η`.

## Main declarations

* `Dynamics.centerDuhamelIntegral`, `Dynamics.norm_centerDuhamelIntegral_le`,
  `Dynamics.exp_neg_mul_norm_centerDuhamelIntegral_le`,
  `Dynamics.hasDerivAt_centerDuhamelIntegral`, `Dynamics.continuous_centerDuhamelIntegral`:
  center Duhamel integral, sharp `K_c / (η - γ)` weighted estimate, ODE differentiability, and
  continuity.
* `Dynamics.centerHomogeneousCLM`, `Dynamics.norm_centerHomogeneousCLM_le`,
  `Dynamics.hasDerivAt_centerHomogeneousCLM`: homogeneous center evolution operator
  `E_c →L[ℝ] C_η(ℝ, E_c)` with norm bound `K_c` for `γ ≤ η`.
* `Dynamics.centerDuhamelCLM`, `Dynamics.norm_centerDuhamelCLM_le`,
  `Dynamics.hasDerivAt_centerDuhamelCLM`,
  `Dynamics.eq_centerHomogeneousCLM_add_centerDuhamelCLM_iff`: center Duhamel operator on
  `C_η(ℝ, E_c)` with operator norm bound `K_c / (η - γ)` and variation-of-constants
  characterization for `γ < η`.
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory

private theorem eq_exp_smul_apply_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {A : E →L[ℝ] E} {z : ℝ → E}
    (hz : ∀ t : ℝ, HasDerivAt z (A (z t)) t) (t : ℝ) :
    z t = NormedSpace.exp (t • A) (z 0) := by
  let φ : ℝ → E := fun u ↦ NormedSpace.exp (u • (-A)) (z u)
  have hφ (u : ℝ) : HasDerivAt φ 0 u :=
    ((hasDerivAt_exp_smul_const (-A) u).clm_apply (hz u)).congr_deriv (by simp)
  have hconst : φ t = φ 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hφ u).differentiableAt) (fun u ↦ (hφ u).deriv) t 0
  have ht : NormedSpace.exp (t • A) (φ t) = z t := by
    simp only [φ, smul_neg, ← neg_smul, ← ContinuousLinearMap.exp_add_smul_apply,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  rw [← ht, hconst]; simp [φ]

section CenterDuhamelDefsAndEstimates

variable {Ec : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec]

/-- The center Duhamel integral `∫₀ᵗ exp ((t - s) • Ac) (f s) ds`. -/
noncomputable def centerDuhamelIntegral (Ac : Ec →L[ℝ] Ec) (f : ℝ → Ec) (t : ℝ) : Ec :=
  ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Ac) (f s)

/-- Definitional expansion of `Dynamics.centerDuhamelIntegral`. -/
theorem centerDuhamelIntegral_def (Ac : Ec →L[ℝ] Ec) (f : ℝ → Ec) (t : ℝ) :
    centerDuhamelIntegral Ac f t = ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • Ac) (f s) := rfl

/-- The center Duhamel integral of the zero forcing curve vanishes identically. -/
@[simp, grind =]
theorem centerDuhamelIntegral_zero_left (Ac : Ec →L[ℝ] Ec) (t : ℝ) :
    centerDuhamelIntegral Ac 0 t = 0 := by simp [centerDuhamelIntegral]

/-- The center Duhamel integral vanishes at time `t = 0`. -/
@[simp, grind =]
theorem centerDuhamelIntegral_apply_zero (Ac : Ec →L[ℝ] Ec) (f : ℝ → Ec) :
    centerDuhamelIntegral Ac f 0 = 0 := by simp [centerDuhamelIntegral]

/-- Real scalar homogeneity of `Dynamics.centerDuhamelIntegral` in the forcing curve. -/
@[simp, grind =]
theorem centerDuhamelIntegral_smul (Ac : Ec →L[ℝ] Ec) (c : ℝ) (f : ℝ → Ec) (t : ℝ) :
    centerDuhamelIntegral Ac (c • f) t = c • centerDuhamelIntegral Ac f t := by
  simp only [centerDuhamelIntegral, Pi.smul_apply, map_smul, intervalIntegral.integral_smul]

/-- Negation symmetry of `Dynamics.centerDuhamelIntegral` in the forcing curve. -/
@[simp]
theorem centerDuhamelIntegral_neg (Ac : Ec →L[ℝ] Ec) (f : ℝ → Ec) (t : ℝ) :
    centerDuhamelIntegral Ac (-f) t = -centerDuhamelIntegral Ac f t := by
  simpa using centerDuhamelIntegral_smul Ac (-1) f t

/-- Sharp two-sided weighted estimate `‖centerDuhamelIntegral Ac f t‖ ≤ Kc M / (η - γ) * e^{η |t|}`
for `0 ≤ Kc` and `γ < η`. -/
theorem norm_centerDuhamelIntegral_le {Ac : Ec →L[ℝ] Ec} {Kc γ η M : ℝ} (hKc : 0 ≤ Kc)
    (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hγη : γ < η) {f : ℝ → Ec} (hfM : ∀ s : ℝ, ‖f s‖ ≤ M * Real.exp (η * |s|)) (t : ℝ) :
    ‖centerDuhamelIntegral Ac f t‖ ≤ Kc * M / (η - γ) * Real.exp (η * |t|) := by
  have hηγ : 0 < η - γ := sub_pos.2 hγη
  have hM : 0 ≤ M := by simpa using (norm_nonneg (f 0)).trans (hfM 0)
  rcases le_total 0 t with ht | ht
  · have hcont : Continuous fun s : ℝ ↦ Kc * M * Real.exp (γ * t) * Real.exp ((η - γ) * s) := by
      fun_prop
    calc ‖centerDuhamelIntegral Ac f t‖
        ≤ ∫ s in (0 : ℝ)..t, Kc * M * Real.exp (γ * t) * Real.exp ((η - γ) * s) := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs ↦ ?_)
            (hcont.intervalIntegrable 0 t)
          calc ‖NormedSpace.exp ((t - s) • Ac) (f s)‖
              ≤ ‖NormedSpace.exp ((t - s) • Ac)‖ * ‖f s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (Kc * Real.exp (γ * |t - s|)) * (M * Real.exp (η * |s|)) := by
                gcongr; exacts [hc (t - s), hfM s]
            _ = Kc * M * Real.exp (γ * t) * Real.exp ((η - γ) * s) := by
                rw [abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1.le]
                have hexp : Real.exp (γ * (t - s)) * Real.exp (η * s) =
                    Real.exp (γ * t) * Real.exp ((η - γ) * s) := by
                  rw [← Real.exp_add, ← Real.exp_add]; ring_nf
                linear_combination (Kc * M) * hexp
      _ = Kc * M / (η - γ) * (Real.exp (γ * t) * (Real.exp ((η - γ) * t) - 1)) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_mul_left (fun s ↦ Real.exp s) hηγ.ne', integral_exp,
            mul_zero, Real.exp_zero, smul_eq_mul]
          field_simp
      _ ≤ Kc * M / (η - γ) * Real.exp (η * |t|) := by
          have hexp : Real.exp (γ * t) * (Real.exp ((η - γ) * t) - 1) ≤ Real.exp (η * |t|) := by
            rw [abs_of_nonneg ht, mul_sub, ← Real.exp_add, mul_one,
              show γ * t + (η - γ) * t = η * t by ring]
            linarith [Real.exp_pos (γ * t)]
          gcongr
  · have hcont : Continuous fun s : ℝ ↦
        Kc * M * Real.exp (-γ * t) * Real.exp (-(η - γ) * s) := by fun_prop
    rw [centerDuhamelIntegral, intervalIntegral.integral_symm t 0, norm_neg]
    calc ‖∫ s in t..(0 : ℝ), NormedSpace.exp ((t - s) • Ac) (f s)‖
        ≤ ∫ s in t..(0 : ℝ), Kc * M * Real.exp (-γ * t) * Real.exp (-(η - γ) * s) := by
          refine intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs ↦ ?_)
            (hcont.intervalIntegrable t 0)
          calc ‖NormedSpace.exp ((t - s) • Ac) (f s)‖
              ≤ ‖NormedSpace.exp ((t - s) • Ac)‖ * ‖f s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (Kc * Real.exp (γ * |t - s|)) * (M * Real.exp (η * |s|)) := by
                gcongr; exacts [hc (t - s), hfM s]
            _ = Kc * M * Real.exp (-γ * t) * Real.exp (-(η - γ) * s) := by
                rw [abs_of_nonpos (sub_nonpos.2 hs.1.le), abs_of_nonpos hs.2]
                have hexp : Real.exp (γ * -(t - s)) * Real.exp (η * -s) =
                    Real.exp (-γ * t) * Real.exp (-(η - γ) * s) := by
                  rw [← Real.exp_add, ← Real.exp_add]; ring_nf
                linear_combination (Kc * M) * hexp
      _ = Kc * M / (η - γ) * (Real.exp (-γ * t) * (Real.exp (-(η - γ) * t) - 1)) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_mul_left (fun s ↦ Real.exp s) (neg_ne_zero.2 hηγ.ne'),
            integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
          field_simp; ring
      _ ≤ Kc * M / (η - γ) * Real.exp (η * |t|) := by
          have hexp : Real.exp (-γ * t) * (Real.exp (-(η - γ) * t) - 1) ≤ Real.exp (η * |t|) := by
            rw [abs_of_nonpos ht, mul_sub, ← Real.exp_add, mul_one,
              show -γ * t + -(η - γ) * t = η * -t by ring]
            linarith [Real.exp_pos (-γ * t)]
          gcongr

/-- Pointwise weighted bound on homogeneous center orbits `t ↦ exp (t • Ac) ξ` for `γ ≤ η`. -/
theorem exp_neg_mul_norm_centerHomogeneous_le {Ac : Ec →L[ℝ] Ec} {Kc γ η : ℝ}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hγη : γ ≤ η) (ξ : Ec) (t : ℝ) :
    Real.exp (-η * |t|) * ‖NormedSpace.exp (t • Ac) ξ‖ ≤ Kc * ‖ξ‖ := by
  calc Real.exp (-η * |t|) * ‖NormedSpace.exp (t • Ac) ξ‖
      ≤ Real.exp (-η * |t|) * (‖NormedSpace.exp (t • Ac)‖ * ‖ξ‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.exp (-η * |t|) * ((Kc * Real.exp (γ * |t|)) * ‖ξ‖) := by gcongr; exact hc t
    _ = Kc * Real.exp ((γ - η) * |t|) * ‖ξ‖ := by
        have hexp : Real.exp (-η * |t|) * Real.exp (γ * |t|) = Real.exp ((γ - η) * |t|) := by
          rw [← Real.exp_add]; ring_nf
        linear_combination (Kc * ‖ξ‖) * hexp
    _ ≤ Kc * 1 * ‖ξ‖ := by
        gcongr
        exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hγη)
          (abs_nonneg t))
    _ = Kc * ‖ξ‖ := by ring

/-- Pointwise weighted bound on `Dynamics.centerDuhamelIntegral` for `f : ExpWeightedMap η Ec`. -/
theorem exp_neg_mul_norm_centerDuhamelIntegral_le {Ac : Ec →L[ℝ] Ec} {Kc γ η : ℝ}
    (hKc : 0 ≤ Kc) (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|))
    (hγη : γ < η) (f : ExpWeightedMap η Ec) (t : ℝ) :
    Real.exp (-η * |t|) * ‖centerDuhamelIntegral Ac f t‖ ≤ Kc / (η - γ) * ‖f‖ := by
  have hfM (s : ℝ) : ‖f s‖ ≤ ‖f‖ * Real.exp (η * |s|) :=
    (f.norm_apply_le_exp_mul_norm s).trans_eq (mul_comm _ _)
  have h := mul_le_mul_of_nonneg_left
    (norm_centerDuhamelIntegral_le hKc hc hγη hfM t) (Real.exp_nonneg (-η * |t|))
  have h1 : Real.exp (-η * |t|) * Real.exp (η * |t|) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hexp : Real.exp (-η * |t|) * (Kc * ‖f‖ / (η - γ) * Real.exp (η * |t|)) =
      Kc / (η - γ) * ‖f‖ := by linear_combination (Kc * ‖f‖ / (η - γ)) * h1
  rwa [hexp] at h

end CenterDuhamelDefsAndEstimates

section CenterDuhamelBanach

variable {Ec : Type*} [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [CompleteSpace Ec]

/-- Additivity of `Dynamics.centerDuhamelIntegral` for continuous forcing curves. -/
theorem centerDuhamelIntegral_add (Ac : Ec →L[ℝ] Ec) {f₁ f₂ : ℝ → Ec}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (t : ℝ) :
    centerDuhamelIntegral Ac (f₁ + f₂) t =
      centerDuhamelIntegral Ac f₁ t + centerDuhamelIntegral Ac f₂ t := by
  have hcont (f : ℝ → Ec) (hf : Continuous f) :
      Continuous fun s ↦ NormedSpace.exp ((t - s) • Ac) (f s) :=
    ((differentiable_exp_smul_const ℝ Ac).continuous.comp
      (continuous_const.sub continuous_id)).clm_apply hf
  simp only [centerDuhamelIntegral, Pi.add_apply, map_add]
  exact intervalIntegral.integral_add ((hcont f₁ hf₁).intervalIntegrable 0 t)
    ((hcont f₂ hf₂).intervalIntegrable 0 t)

/-- Subtraction linearity of `Dynamics.centerDuhamelIntegral` for continuous forcing curves. -/
theorem centerDuhamelIntegral_sub (Ac : Ec →L[ℝ] Ec) {f₁ f₂ : ℝ → Ec}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (t : ℝ) :
    centerDuhamelIntegral Ac (f₁ - f₂) t =
      centerDuhamelIntegral Ac f₁ t - centerDuhamelIntegral Ac f₂ t := by
  rw [sub_eq_add_neg, centerDuhamelIntegral_add Ac hf₁ hf₂.neg t, centerDuhamelIntegral_neg,
    sub_eq_add_neg]

/-- Everywhere differentiability of `Dynamics.centerDuhamelIntegral`: for any continuous `f`,
`u = centerDuhamelIntegral Ac f` solves `u' t = Ac (u t) + f t` on `ℝ`. -/
theorem hasDerivAt_centerDuhamelIntegral (Ac : Ec →L[ℝ] Ec) {f : ℝ → Ec} (hf : Continuous f)
    (t : ℝ) :
    HasDerivAt (centerDuhamelIntegral Ac f)
      (Ac (centerDuhamelIntegral Ac f t) + f t) t := by
  set hp : ℝ → Ec := fun s ↦ NormedSpace.exp ((-s) • Ac) (f s) with hp_def
  have hp_cont : Continuous hp :=
    ((differentiable_exp_smul_const ℝ Ac).continuous.comp continuous_neg).clm_apply hf
  have hpull (u : ℝ) :
      centerDuhamelIntegral Ac f u = NormedSpace.exp (u • Ac) (∫ s in (0 : ℝ)..u, hp s) := by
    rw [centerDuhamelIntegral,
      ← (NormedSpace.exp (u • Ac)).intervalIntegral_comp_comm (hp_cont.intervalIntegrable 0 u)]
    simp only [hp_def, ← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]
  have hderiv := (hasDerivAt_exp_smul_const' Ac t).clm_apply
    (intervalIntegral.integral_hasDerivAt_right (hp_cont.intervalIntegrable 0 t)
      (hp_cont.stronglyMeasurableAtFilter _ _) hp_cont.continuousAt)
  have hpt : NormedSpace.exp (t • Ac) (hp t) = f t := by
    simp only [hp_def, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_apply_eq_self]
  rw [funext hpull]
  exact hderiv.congr_deriv (by simp only [mul_apply_eq_comp, hpt])

/-- Continuity of `Dynamics.centerDuhamelIntegral` for any continuous forcing curve `f : ℝ → Ec`. -/
theorem continuous_centerDuhamelIntegral (Ac : Ec →L[ℝ] Ec) {f : ℝ → Ec} (hf : Continuous f) :
    Continuous (centerDuhamelIntegral Ac f) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_centerDuhamelIntegral Ac hf t).continuousAt

section CenterHomogeneousCLM

variable (Ac : Ec →L[ℝ] Ec) {Kc γ η : ℝ} (hKc : 0 ≤ Kc)
  (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|)) (hγη : γ ≤ η)
include Ac hKc hc hγη

/-- Continuous linear operator `Ec →L[ℝ] C_η(ℝ, Ec)` sending `ξ` to `t ↦ exp (t • Ac) ξ` for
`0 ≤ Kc` and `γ ≤ η`. -/
noncomputable def centerHomogeneousCLM : Ec →L[ℝ] ExpWeightedMap η Ec :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ExpWeightedMap.mkOfBound (fun t ↦ NormedSpace.exp (t • Ac) ξ)
        (by exact (differentiable_exp_smul_const ℝ Ac).continuous.clm_apply continuous_const)
        (Kc * ‖ξ‖) (exp_neg_mul_norm_centerHomogeneous_le hKc hc hγη ξ)
      map_add' := fun _ _ ↦ by ext t; simp
      map_smul' := fun _ _ ↦ by ext t; simp }
    Kc fun ξ ↦ ExpWeightedMap.norm_mkOfBound_le _ _ _
      (exp_neg_mul_norm_centerHomogeneous_le hKc hc hγη ξ)

/-- Pointwise evaluation of `Dynamics.centerHomogeneousCLM`. -/
@[simp, grind =]
theorem centerHomogeneousCLM_apply (ξ : Ec) (t : ℝ) :
    centerHomogeneousCLM Ac hKc hc hγη ξ t = NormedSpace.exp (t • Ac) ξ := rfl

/-- At `t = 0`, `centerHomogeneousCLM` evaluates to `ξ`. -/
theorem centerHomogeneousCLM_apply_zero (ξ : Ec) :
    centerHomogeneousCLM Ac hKc hc hγη ξ 0 = ξ := by simp

/-- Operator norm bound `‖centerHomogeneousCLM ...‖ ≤ Kc`. -/
theorem norm_centerHomogeneousCLM_le : ‖centerHomogeneousCLM Ac hKc hc hγη‖ ≤ Kc :=
  LinearMap.mkContinuous_norm_le _ hKc _

/-- Everywhere differentiability of `centerHomogeneousCLM ... ξ`. -/
theorem hasDerivAt_centerHomogeneousCLM (ξ : Ec) (t : ℝ) :
    HasDerivAt (centerHomogeneousCLM Ac hKc hc hγη ξ)
      (Ac (centerHomogeneousCLM Ac hKc hc hγη ξ t)) t :=
  ((hasDerivAt_exp_smul_const' Ac t).clm_apply (hasDerivAt_const t ξ)).congr_deriv (by simp)

end CenterHomogeneousCLM

section CenterDuhamelCLM

variable (Ac : Ec →L[ℝ] Ec) {Kc γ η : ℝ} (hKc : 0 ≤ Kc)
  (hc : ∀ t : ℝ, ‖NormedSpace.exp (t • Ac)‖ ≤ Kc * Real.exp (γ * |t|)) (hγη : γ < η)
include Ac hKc hc hγη

/-- The center Duhamel operator packaged as a CLM on `C_η(ℝ, Ec)` for `γ < η`. -/
noncomputable def centerDuhamelCLM : ExpWeightedMap η Ec →L[ℝ] ExpWeightedMap η Ec :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ExpWeightedMap.mkOfBound (centerDuhamelIntegral Ac f)
        (continuous_centerDuhamelIntegral Ac (map_continuous f)) (Kc / (η - γ) * ‖f‖)
        (exp_neg_mul_norm_centerDuhamelIntegral_le hKc hc hγη f)
      map_add' := fun f₁ f₂ ↦ by
        ext t; exact centerDuhamelIntegral_add Ac (map_continuous f₁) (map_continuous f₂) t
      map_smul' := fun c f ↦ by ext t; exact centerDuhamelIntegral_smul Ac c f t }
    (Kc / (η - γ)) fun f ↦
      ExpWeightedMap.norm_mkOfBound_le _ _ _
        (exp_neg_mul_norm_centerDuhamelIntegral_le hKc hc hγη f)

/-- Pointwise evaluation of `Dynamics.centerDuhamelCLM`. -/
@[simp, grind =]
theorem centerDuhamelCLM_apply (f : ExpWeightedMap η Ec) (t : ℝ) :
    centerDuhamelCLM Ac hKc hc hγη f t = centerDuhamelIntegral Ac f t := rfl

/-- At `t = 0`, `centerDuhamelCLM ... f` vanishes. -/
theorem centerDuhamelCLM_apply_zero (f : ExpWeightedMap η Ec) :
    centerDuhamelCLM Ac hKc hc hγη f 0 = 0 := by simp

/-- Operator norm bound `‖centerDuhamelCLM ...‖ ≤ Kc / (η - γ)` on `C_η(ℝ, Ec)`. -/
theorem norm_centerDuhamelCLM_le : ‖centerDuhamelCLM Ac hKc hc hγη‖ ≤ Kc / (η - γ) :=
  LinearMap.mkContinuous_norm_le _ (div_nonneg hKc (sub_pos.2 hγη).le) _

/-- Everywhere differentiability of `centerDuhamelCLM ... f`, solving `u' t = Ac (u t) + f t`. -/
theorem hasDerivAt_centerDuhamelCLM (f : ExpWeightedMap η Ec) (t : ℝ) :
    HasDerivAt (centerDuhamelCLM Ac hKc hc hγη f)
      (Ac (centerDuhamelCLM Ac hKc hc hγη f t) + f t) t :=
  hasDerivAt_centerDuhamelIntegral Ac (map_continuous f) t

/-- Variation-of-constants characterization in `C_η(ℝ, Ec)` for `γ < η`. -/
theorem eq_centerHomogeneousCLM_add_centerDuhamelCLM_iff (f u : ExpWeightedMap η Ec) (ξ : Ec) :
    (u 0 = ξ ∧ ∀ t : ℝ, HasDerivAt u (Ac (u t) + f t) t) ↔
      u = centerHomogeneousCLM Ac hKc hc hγη.le ξ + centerDuhamelCLM Ac hKc hc hγη f := by
  set w := centerHomogeneousCLM Ac hKc hc hγη.le ξ + centerDuhamelCLM Ac hKc hc hγη f
  have hw0 : w 0 = ξ := by simp [w]
  have hw_deriv (t : ℝ) : HasDerivAt w (Ac (w t) + f t) t := by
    refine ((hasDerivAt_centerHomogeneousCLM Ac hKc hc hγη.le ξ t).add
      (hasDerivAt_centerDuhamelCLM Ac hKc hc hγη f t)).congr_deriv ?_
    simp only [w, ExpWeightedMap.add_apply, map_add]; abel
  constructor
  · rintro ⟨hu0, hu_deriv⟩
    have hz_deriv (t : ℝ) : HasDerivAt (fun s ↦ u s - w s) (Ac (u t - w t)) t := by
      refine ((hu_deriv t).sub (hw_deriv t)).congr_deriv ?_
      rw [map_sub]; abel
    ext t
    have hzt := eq_exp_smul_apply_of_hasDerivAt hz_deriv t
    rw [hu0, hw0, sub_self, map_zero] at hzt
    exact sub_eq_zero.1 hzt
  · rintro rfl
    exact ⟨hw0, hw_deriv⟩

end CenterDuhamelCLM

end CenterDuhamelBanach

end Dynamics
