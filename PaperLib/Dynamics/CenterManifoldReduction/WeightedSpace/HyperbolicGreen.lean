module

public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Two-Sided Hyperbolic Green's Operator on Exponentially Weighted Spaces

The two-sided hyperbolic Green's integral (`Dynamics.hyperbolicGreenIntegral`) and continuous
linear operator (`Dynamics.hyperbolicGreenCLM`) on exponentially weighted Banach curve spaces
`C_η(ℝ, E_h)` (`Dynamics.ExpWeightedMap`), together with stable/unstable Bochner integrability,
the sharp `2 K_h / (α - η)` weighted operator norm bound, everywhere ODE differentiability
`v' = A_h v + g`, and unique solvability in `C_η(ℝ, E_h)` for `0 ≤ η < α`.

## Main declarations

* `Dynamics.hyperbolicGreenIntegral`, `Dynamics.apply_hyperbolicGreenIntegral`: two-sided
  hyperbolic Green's integral and spectral projection identity under an idempotent commuting
  projection `Ps`.
* `Dynamics.integrableOn_hyperbolicGreen_stable`, `Dynamics.integrableOn_hyperbolicGreen_unstable`,
  `Dynamics.norm_setIntegral_hyperbolicGreen_stable_le`,
  `Dynamics.norm_setIntegral_hyperbolicGreen_unstable_le`,
  `Dynamics.norm_hyperbolicGreenIntegral_le`,
  `Dynamics.exp_neg_mul_norm_hyperbolicGreenIntegral_le`: stable and unstable Bochner integrability
  and sharp `2 K_h / (α - η)` weighted estimates for `0 ≤ η < α`.
* `Dynamics.hasDerivAt_hyperbolicGreenIntegral`, `Dynamics.continuous_hyperbolicGreenIntegral`:
  everywhere ODE differentiability and continuity of the Green's integral.
* `Dynamics.hyperbolicGreenCLM`, `Dynamics.norm_hyperbolicGreenCLM_le`,
  `Dynamics.hasDerivAt_hyperbolicGreenCLM`: continuous linear Green's operator on `C_η(ℝ, E_h)`
  with operator norm bound `2 K_h / (α - η)`.
* `Dynamics.eq_zero_of_exp_smul_mem_expWeighted`, `Dynamics.eq_hyperbolicGreenCLM_iff`: triviality
  of two-sided exponentially bounded homogeneous orbits and unique solvability of `v' = A_h v + g`
  in `C_η(ℝ, E_h)`.
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory Set Topology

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

section HyperbolicGreenDefsAndEstimates

variable {Eh : Type*} [NormedAddCommGroup Eh] [NormedSpace ℝ Eh]

/-- The two-sided hyperbolic Green's integral for `Ah Ps : Eh →L[ℝ] Eh`:
`∫_{s ≤ t} exp ((t - s) • Ah) (Ps (g s)) ds - ∫_{s > t} exp ((t - s) • Ah) (g s - Ps (g s)) ds`. -/
noncomputable def hyperbolicGreenIntegral (Ah Ps : Eh →L[ℝ] Eh) (g : ℝ → Eh) (t : ℝ) : Eh :=
  (∫ s in Iic t, NormedSpace.exp ((t - s) • Ah) (Ps (g s))) -
    ∫ s in Ioi t, NormedSpace.exp ((t - s) • Ah) (g s - Ps (g s))

/-- Definitional expansion of `Dynamics.hyperbolicGreenIntegral`. -/
theorem hyperbolicGreenIntegral_def (Ah Ps : Eh →L[ℝ] Eh) (g : ℝ → Eh) (t : ℝ) :
    hyperbolicGreenIntegral Ah Ps g t =
      (∫ s in Iic t, NormedSpace.exp ((t - s) • Ah) (Ps (g s))) -
        ∫ s in Ioi t, NormedSpace.exp ((t - s) • Ah) (g s - Ps (g s)) := rfl

/-- The hyperbolic Green's integral of the zero forcing curve vanishes identically. -/
@[simp, grind =]
theorem hyperbolicGreenIntegral_zero (Ah Ps : Eh →L[ℝ] Eh) (t : ℝ) :
    hyperbolicGreenIntegral Ah Ps 0 t = 0 := by simp [hyperbolicGreenIntegral]

/-- Real scalar homogeneity of `Dynamics.hyperbolicGreenIntegral` in the forcing curve. -/
@[simp, grind =]
theorem hyperbolicGreenIntegral_smul (Ah Ps : Eh →L[ℝ] Eh) (c : ℝ) (g : ℝ → Eh) (t : ℝ) :
    hyperbolicGreenIntegral Ah Ps (c • g) t = c • hyperbolicGreenIntegral Ah Ps g t := by
  simp only [hyperbolicGreenIntegral, Pi.smul_apply, map_smul, ← smul_sub, integral_smul]

/-- Negation symmetry of `Dynamics.hyperbolicGreenIntegral` in the forcing curve. -/
@[simp]
theorem hyperbolicGreenIntegral_neg (Ah Ps : Eh →L[ℝ] Eh) (g : ℝ → Eh) (t : ℝ) :
    hyperbolicGreenIntegral Ah Ps (-g) t = -hyperbolicGreenIntegral Ah Ps g t := by
  simpa using hyperbolicGreenIntegral_smul Ah Ps (-1) g t

/-- When `Ps` is idempotent and commutes with `Ah`, applying `Ps` to `hyperbolicGreenIntegral`
annihilates the backward integral and isolates the forward stable integral. -/
theorem apply_hyperbolicGreenIntegral {Ah Ps : Eh →L[ℝ] Eh} (hPs : IsIdempotentElem Ps)
    (hcomm : Commute Ah Ps) (g : ℝ → Eh) (t : ℝ) :
    Ps (hyperbolicGreenIntegral Ah Ps g t) =
      ∫ s in Iic t, NormedSpace.exp ((t - s) • Ah) (Ps (g s)) := by
  rw [hyperbolicGreenIntegral, map_sub]
  by_cases hE : CompleteSpace Eh
  · have hcomm_exp (s : ℝ) (w : Eh) :
        Ps (NormedSpace.exp ((t - s) • Ah) w) = NormedSpace.exp ((t - s) • Ah) (Ps w) := by
      rw [← mul_apply_eq_comp, ((hcomm.symm.smul_right (t - s)).exp_right).eq, mul_apply_eq_comp]
    have h₁ : Ps (∫ s in Iic t, NormedSpace.exp ((t - s) • Ah) (Ps (g s))) =
        ∫ s in Iic t, NormedSpace.exp ((t - s) • Ah) (Ps (g s)) := by
      by_cases hint₁ : IntegrableOn (fun s ↦ NormedSpace.exp ((t - s) • Ah) (Ps (g s))) (Iic t)
      · rw [← Ps.integral_comp_comm hint₁]
        exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
          rw [hcomm_exp, ← mul_apply_eq_comp Ps Ps, hPs.eq]
      · rw [integral_undef hint₁, map_zero]
    have h₂ : Ps (∫ s in Ioi t, NormedSpace.exp ((t - s) • Ah) (g s - Ps (g s))) = 0 := by
      by_cases hint₂ : IntegrableOn (fun s ↦ NormedSpace.exp ((t - s) • Ah) (g s - Ps (g s)))
          (Ioi t)
      · rw [← Ps.integral_comp_comm hint₂]
        refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ ?_)
        dsimp only [Pi.zero_apply]
        rw [hcomm_exp, map_sub, ← mul_apply_eq_comp Ps Ps, hPs.eq, sub_self, map_zero]
      · rw [integral_undef hint₂, map_zero]
    rw [h₁, h₂, sub_zero]
  · simp [integral_of_not_completeSpace hE]

private lemma abs_le_abs_add_sub_of_le {s t : ℝ} (hst : s ≤ t) : |s| ≤ |t| + t - s :=
  abs_le.2 ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩

private lemma abs_le_abs_sub_add_of_le {t s : ℝ} (hts : t ≤ s) : |s| ≤ |t| - t + s :=
  abs_le.2 ⟨by linarith [neg_le_abs t], by linarith [le_abs_self t]⟩

private lemma norm_hyperbolicGreen_stable_integrand_le
    {Ah Ps : Eh →L[ℝ] Eh} {Kh α η M : ℝ} (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hη : 0 ≤ η) {g : ℝ → Eh} (hgM : ∀ s : ℝ, ‖g s‖ ≤ M * Real.exp (η * |s|))
    {s t : ℝ} (hst : s ≤ t) :
    ‖NormedSpace.exp ((t - s) • Ah) (Ps (g s))‖ ≤
      Kh * M * Real.exp (η * |t| - (α - η) * t) * Real.exp ((α - η) * s) := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg (g 0)).trans (hgM 0)
  calc ‖NormedSpace.exp ((t - s) • Ah) (Ps (g s))‖
      ≤ Kh * Real.exp (-α * (t - s)) * ‖g s‖ := hs (t - s) (sub_nonneg.2 hst) (g s)
    _ ≤ Kh * Real.exp (-α * (t - s)) * (M * Real.exp (η * |s|)) := by gcongr; exact hgM s
    _ ≤ Kh * Real.exp (-α * (t - s)) * (M * Real.exp (η * (|t| + t - s))) := by
        gcongr; exact abs_le_abs_add_sub_of_le hst
    _ = Kh * M * Real.exp (η * |t| - (α - η) * t) * Real.exp ((α - η) * s) := by
        have hexp : Real.exp (-α * (t - s)) * Real.exp (η * (|t| + t - s)) =
            Real.exp (η * |t| - (α - η) * t) * Real.exp ((α - η) * s) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        linear_combination (Kh * M) * hexp

private lemma norm_hyperbolicGreen_unstable_integrand_le
    {Ah Ps : Eh →L[ℝ] Eh} {Kh α η M : ℝ} (hKh : 0 ≤ Kh)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hη : 0 ≤ η) {g : ℝ → Eh} (hgM : ∀ s : ℝ, ‖g s‖ ≤ M * Real.exp (η * |s|))
    {s t : ℝ} (hts : t ≤ s) :
    ‖NormedSpace.exp ((t - s) • Ah) (g s - Ps (g s))‖ ≤
      Kh * M * Real.exp (η * |t| + (α - η) * t) * Real.exp (-(α - η) * s) := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg (g 0)).trans (hgM 0)
  calc ‖NormedSpace.exp ((t - s) • Ah) (g s - Ps (g s))‖
      ≤ Kh * Real.exp (α * (t - s)) * ‖g s‖ := hu (t - s) (sub_nonpos.2 hts) (g s)
    _ ≤ Kh * Real.exp (α * (t - s)) * (M * Real.exp (η * |s|)) := by gcongr; exact hgM s
    _ ≤ Kh * Real.exp (α * (t - s)) * (M * Real.exp (η * (|t| - t + s))) := by
        gcongr; exact abs_le_abs_sub_add_of_le hts
    _ = Kh * M * Real.exp (η * |t| + (α - η) * t) * Real.exp (-(α - η) * s) := by
        have hexp : Real.exp (α * (t - s)) * Real.exp (η * (|t| - t + s)) =
            Real.exp (η * |t| + (α - η) * t) * Real.exp (-(α - η) * s) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        linear_combination (Kh * M) * hexp

/-- Sharp weighted bound on `∫_{s ≤ t} exp ((t - s) • Ah) (Ps (g s))` for `0 ≤ η < α`. -/
theorem norm_setIntegral_hyperbolicGreen_stable_le {Ah Ps : Eh →L[ℝ] Eh} {Kh α η M : ℝ}
    (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hη : 0 ≤ η) (hηα : η < α) {g : ℝ → Eh}
    (hgM : ∀ s : ℝ, ‖g s‖ ≤ M * Real.exp (η * |s|)) (t : ℝ) :
    ‖∫ s in Iic t, NormedSpace.exp ((t - s) • Ah) (Ps (g s))‖ ≤
      Kh * M / (α - η) * Real.exp (η * |t|) := by
  have hαη : 0 < α - η := sub_pos.2 hηα
  have hbound : IntegrableOn
      (fun s ↦ Kh * M * Real.exp (η * |t| - (α - η) * t) * Real.exp ((α - η) * s)) (Iic t) :=
    (integrableOn_exp_mul_Iic hαη t).const_mul _
  calc ‖∫ s in Iic t, NormedSpace.exp ((t - s) • Ah) (Ps (g s))‖
      ≤ ∫ s in Iic t, Kh * M * Real.exp (η * |t| - (α - η) * t) * Real.exp ((α - η) * s) :=
        norm_integral_le_of_norm_le hbound <| (ae_restrict_mem measurableSet_Iic).mono
          fun s hst ↦ norm_hyperbolicGreen_stable_integrand_le hKh hs hη hgM hst
    _ = Kh * M / (α - η) * Real.exp (η * |t|) := by
        have hsplit : Real.exp (η * |t| - (α - η) * t) * Real.exp ((α - η) * t) =
            Real.exp (η * |t|) := by rw [← Real.exp_add]; ring_nf
        rw [integral_const_mul, integral_exp_mul_Iic hαη t]
        linear_combination (Kh * M / (α - η)) * hsplit

/-- Sharp weighted bound on `∫_{s > t} exp ((t - s) • Ah) (g s - Ps (g s))` for `0 ≤ η < α`. -/
theorem norm_setIntegral_hyperbolicGreen_unstable_le {Ah Ps : Eh →L[ℝ] Eh} {Kh α η M : ℝ}
    (hKh : 0 ≤ Kh)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hη : 0 ≤ η) (hηα : η < α) {g : ℝ → Eh}
    (hgM : ∀ s : ℝ, ‖g s‖ ≤ M * Real.exp (η * |s|)) (t : ℝ) :
    ‖∫ s in Ioi t, NormedSpace.exp ((t - s) • Ah) (g s - Ps (g s))‖ ≤
      Kh * M / (α - η) * Real.exp (η * |t|) := by
  have hαη : 0 < α - η := sub_pos.2 hηα
  have hbound : IntegrableOn
      (fun s ↦ Kh * M * Real.exp (η * |t| + (α - η) * t) * Real.exp (-(α - η) * s)) (Ioi t) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hαη) t).const_mul _
  calc ‖∫ s in Ioi t, NormedSpace.exp ((t - s) • Ah) (g s - Ps (g s))‖
      ≤ ∫ s in Ioi t, Kh * M * Real.exp (η * |t| + (α - η) * t) * Real.exp (-(α - η) * s) :=
        norm_integral_le_of_norm_le hbound <| (ae_restrict_mem measurableSet_Ioi).mono
          fun s hts ↦ norm_hyperbolicGreen_unstable_integrand_le hKh hu hη hgM (le_of_lt hts)
    _ = Kh * M / (α - η) * Real.exp (η * |t|) := by
        have hsplit : Real.exp (η * |t| + (α - η) * t) * Real.exp (-(α - η) * t) =
            Real.exp (η * |t|) := by rw [← Real.exp_add]; ring_nf
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hαη) t, neg_div_neg_eq]
        linear_combination (Kh * M / (α - η)) * hsplit

/-- Sharp two-sided weighted estimate `‖hyperbolicGreenIntegral Ah Ps g t‖ ≤ 2 Kh M / (α - η) *
e^{η |t|}` for `0 ≤ η < α`. -/
theorem norm_hyperbolicGreenIntegral_le {Ah Ps : Eh →L[ℝ] Eh} {Kh α η M : ℝ} (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hη : 0 ≤ η) (hηα : η < α) {g : ℝ → Eh}
    (hgM : ∀ s : ℝ, ‖g s‖ ≤ M * Real.exp (η * |s|)) (t : ℝ) :
    ‖hyperbolicGreenIntegral Ah Ps g t‖ ≤ 2 * Kh * M / (α - η) * Real.exp (η * |t|) := by
  rw [hyperbolicGreenIntegral]
  calc ‖(∫ s in Iic t, NormedSpace.exp ((t - s) • Ah) (Ps (g s))) -
          ∫ s in Ioi t, NormedSpace.exp ((t - s) • Ah) (g s - Ps (g s))‖
      ≤ Kh * M / (α - η) * Real.exp (η * |t|) + Kh * M / (α - η) * Real.exp (η * |t|) :=
        (norm_sub_le _ _).trans (add_le_add
          (norm_setIntegral_hyperbolicGreen_stable_le hKh hs hη hηα hgM t)
          (norm_setIntegral_hyperbolicGreen_unstable_le hKh hu hη hηα hgM t))
    _ = 2 * Kh * M / (α - η) * Real.exp (η * |t|) := by ring

/-- Pointwise weighted bound on `Dynamics.hyperbolicGreenIntegral` for `g : ExpWeightedMap η Eh`. -/
theorem exp_neg_mul_norm_hyperbolicGreenIntegral_le {Ah Ps : Eh →L[ℝ] Eh} {Kh α η : ℝ}
    (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hη : 0 ≤ η) (hηα : η < α) (g : ExpWeightedMap η Eh) (t : ℝ) :
    Real.exp (-η * |t|) * ‖hyperbolicGreenIntegral Ah Ps g t‖ ≤ 2 * Kh / (α - η) * ‖g‖ := by
  have hgM (s : ℝ) : ‖g s‖ ≤ ‖g‖ * Real.exp (η * |s|) :=
    (g.norm_apply_le_exp_mul_norm s).trans_eq (mul_comm _ _)
  have h := mul_le_mul_of_nonneg_left
    (norm_hyperbolicGreenIntegral_le hKh hs hu hη hηα hgM t) (Real.exp_nonneg (-η * |t|))
  have h1 : Real.exp (-η * |t|) * Real.exp (η * |t|) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  have hexp : Real.exp (-η * |t|) * (2 * Kh * ‖g‖ / (α - η) * Real.exp (η * |t|)) =
      2 * Kh / (α - η) * ‖g‖ := by linear_combination (2 * Kh * ‖g‖ / (α - η)) * h1
  rwa [hexp] at h

end HyperbolicGreenDefsAndEstimates

section HyperbolicGreenBanach

variable {Eh : Type*} [NormedAddCommGroup Eh] [NormedSpace ℝ Eh] [CompleteSpace Eh]

/-- Integrability of the stable hyperbolic Green's integrand on `(-∞, t]` for `0 ≤ η < α`. -/
theorem integrableOn_hyperbolicGreen_stable {Ah Ps : Eh →L[ℝ] Eh} {Kh α η M : ℝ} (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hη : 0 ≤ η) (hηα : η < α) {g : ℝ → Eh} (hg : Continuous g)
    (hgM : ∀ s : ℝ, ‖g s‖ ≤ M * Real.exp (η * |s|)) (t : ℝ) :
    IntegrableOn (fun s ↦ NormedSpace.exp ((t - s) • Ah) (Ps (g s))) (Iic t) := by
  have hbound : IntegrableOn
      (fun s ↦ Kh * M * Real.exp (η * |t| - (α - η) * t) * Real.exp ((α - η) * s)) (Iic t) :=
    (integrableOn_exp_mul_Iic (sub_pos.2 hηα) t).const_mul _
  refine hbound.mono' ((((differentiable_exp_smul_const ℝ Ah).continuous.comp
    (continuous_const.sub continuous_id)).clm_apply
      (Ps.continuous.comp hg)).continuousOn.aestronglyMeasurable measurableSet_Iic) ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hst
  exact norm_hyperbolicGreen_stable_integrand_le hKh hs hη hgM hst

/-- Integrability of the unstable hyperbolic Green's integrand on `(t, ∞)` for `0 ≤ η < α`. -/
theorem integrableOn_hyperbolicGreen_unstable {Ah Ps : Eh →L[ℝ] Eh} {Kh α η M : ℝ} (hKh : 0 ≤ Kh)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hη : 0 ≤ η) (hηα : η < α) {g : ℝ → Eh} (hg : Continuous g)
    (hgM : ∀ s : ℝ, ‖g s‖ ≤ M * Real.exp (η * |s|)) (t : ℝ) :
    IntegrableOn (fun s ↦ NormedSpace.exp ((t - s) • Ah) (g s - Ps (g s))) (Ioi t) := by
  have hbound : IntegrableOn
      (fun s ↦ Kh * M * Real.exp (η * |t| + (α - η) * t) * Real.exp (-(α - η) * s)) (Ioi t) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (sub_pos.2 hηα)) t).const_mul _
  refine hbound.mono' ((((differentiable_exp_smul_const ℝ Ah).continuous.comp
    (continuous_const.sub continuous_id)).clm_apply
      (hg.sub (Ps.continuous.comp hg))).continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hts
  exact norm_hyperbolicGreen_unstable_integrand_le hKh hu hη hgM (le_of_lt hts)

section DichotomyForcing

variable {Ah Ps : Eh →L[ℝ] Eh} {Kh α η : ℝ} (hKh : 0 ≤ Kh)
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
  (hη : 0 ≤ η) (hηα : η < α)
include hKh hs hu hη hηα

/-- Additivity of `Dynamics.hyperbolicGreenIntegral` on exponentially bounded continuous forcing. -/
theorem hyperbolicGreenIntegral_add {M₁ M₂ : ℝ} {g₁ g₂ : ℝ → Eh}
    (hg₁ : Continuous g₁) (hg₁M : ∀ s : ℝ, ‖g₁ s‖ ≤ M₁ * Real.exp (η * |s|))
    (hg₂ : Continuous g₂) (hg₂M : ∀ s : ℝ, ‖g₂ s‖ ≤ M₂ * Real.exp (η * |s|)) (t : ℝ) :
    hyperbolicGreenIntegral Ah Ps (g₁ + g₂) t =
      hyperbolicGreenIntegral Ah Ps g₁ t + hyperbolicGreenIntegral Ah Ps g₂ t := by
  have hstable (s : ℝ) : NormedSpace.exp ((t - s) • Ah) (Ps ((g₁ + g₂) s)) =
      NormedSpace.exp ((t - s) • Ah) (Ps (g₁ s)) +
        NormedSpace.exp ((t - s) • Ah) (Ps (g₂ s)) := by simp only [Pi.add_apply, map_add]
  have hunstable (s : ℝ) :
      NormedSpace.exp ((t - s) • Ah) ((g₁ + g₂) s - Ps ((g₁ + g₂) s)) =
        NormedSpace.exp ((t - s) • Ah) (g₁ s - Ps (g₁ s)) +
          NormedSpace.exp ((t - s) • Ah) (g₂ s - Ps (g₂ s)) := by
    simp only [Pi.add_apply, map_add, map_sub]; abel
  simp only [hyperbolicGreenIntegral, hstable, hunstable]
  rw [integral_add (integrableOn_hyperbolicGreen_stable hKh hs hη hηα hg₁ hg₁M t)
      (integrableOn_hyperbolicGreen_stable hKh hs hη hηα hg₂ hg₂M t),
    integral_add (integrableOn_hyperbolicGreen_unstable hKh hu hη hηα hg₁ hg₁M t)
      (integrableOn_hyperbolicGreen_unstable hKh hu hη hηα hg₂ hg₂M t)]
  abel

/-- Subtraction linearity of `Dynamics.hyperbolicGreenIntegral` on weighted continuous forcing. -/
theorem hyperbolicGreenIntegral_sub {M₁ M₂ : ℝ} {g₁ g₂ : ℝ → Eh}
    (hg₁ : Continuous g₁) (hg₁M : ∀ s : ℝ, ‖g₁ s‖ ≤ M₁ * Real.exp (η * |s|))
    (hg₂ : Continuous g₂) (hg₂M : ∀ s : ℝ, ‖g₂ s‖ ≤ M₂ * Real.exp (η * |s|)) (t : ℝ) :
    hyperbolicGreenIntegral Ah Ps (g₁ - g₂) t =
      hyperbolicGreenIntegral Ah Ps g₁ t - hyperbolicGreenIntegral Ah Ps g₂ t := by
  have hg₂_neg : ∀ s : ℝ, ‖(-g₂) s‖ ≤ M₂ * Real.exp (η * |s|) := fun s ↦ by simpa using hg₂M s
  rw [sub_eq_add_neg, hyperbolicGreenIntegral_add hKh hs hu hη hηα hg₁ hg₁M hg₂.neg hg₂_neg t,
    hyperbolicGreenIntegral_neg, sub_eq_add_neg]

/-- Everywhere differentiability of `Dynamics.hyperbolicGreenIntegral`: under dichotomy bounds with
`0 ≤ η < α`, `v = hyperbolicGreenIntegral Ah Ps g` solves `v' t = Ah (v t) + g t` on `ℝ`. -/
theorem hasDerivAt_hyperbolicGreenIntegral {M : ℝ} {g : ℝ → Eh} (hg : Continuous g)
    (hgM : ∀ s : ℝ, ‖g s‖ ≤ M * Real.exp (η * |s|)) (t : ℝ) :
    HasDerivAt (hyperbolicGreenIntegral Ah Ps g)
      (Ah (hyperbolicGreenIntegral Ah Ps g t) + g t) t := by
  set hp : ℝ → Eh := fun s ↦ NormedSpace.exp ((-s) • Ah) (Ps (g s)) with hp_def
  set hq : ℝ → Eh := fun s ↦ NormedSpace.exp ((-s) • Ah) (g s - Ps (g s)) with hq_def
  have hp_cont : Continuous hp :=
    ((differentiable_exp_smul_const ℝ Ah).continuous.comp continuous_neg).clm_apply
      (Ps.continuous.comp hg)
  have hq_cont : Continuous hq :=
    ((differentiable_exp_smul_const ℝ Ah).continuous.comp continuous_neg).clm_apply
      (hg.sub (Ps.continuous.comp hg))
  have hp_int (u : ℝ) : IntegrableOn hp (Iic u) := by
    refine ((NormedSpace.exp ((-u) • Ah)).integrable_comp
      (integrableOn_hyperbolicGreen_stable hKh hs hη hηα hg hgM u)).congr (ae_of_all _ fun s ↦ ?_)
    simp only [hp_def, ← ContinuousLinearMap.exp_add_smul_apply]; congr 3; ring
  have hq_int (u : ℝ) : IntegrableOn hq (Ioi u) := by
    refine ((NormedSpace.exp ((-u) • Ah)).integrable_comp
      (integrableOn_hyperbolicGreen_unstable hKh hu hη hηα hg hgM u)).congr (ae_of_all _ fun s ↦ ?_)
    simp only [hq_def, ← ContinuousLinearMap.exp_add_smul_apply]; congr 3; ring
  have hstable (u : ℝ) :
      (∫ s in Iic u, NormedSpace.exp ((u - s) • Ah) (Ps (g s))) =
        NormedSpace.exp (u • Ah) ((∫ s in Iic 0, hp s) + ∫ s in (0 : ℝ)..u, hp s) := by
    rw [← intervalIntegral.integral_Iic_sub_Iic (hp_int 0) (hp_int u), add_sub_cancel,
      ← (NormedSpace.exp (u • Ah)).integral_comp_comm (hp_int u)]
    simp only [hp_def, ← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]
  have hunstable (u : ℝ) :
      (∫ s in Ioi u, NormedSpace.exp ((u - s) • Ah) (g s - Ps (g s))) =
        NormedSpace.exp (u • Ah) ((∫ s in Ioi 0, hq s) - ∫ s in (0 : ℝ)..u, hq s) := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hq_int 0) (hq_int u), sub_sub_cancel,
      ← (NormedSpace.exp (u • Ah)).integral_comp_comm (hq_int u)]
    simp only [hq_def, ← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]
  have hfun : hyperbolicGreenIntegral Ah Ps g = fun u ↦
      NormedSpace.exp (u • Ah) ((∫ s in Iic 0, hp s) + ∫ s in (0 : ℝ)..u, hp s) -
        NormedSpace.exp (u • Ah) ((∫ s in Ioi 0, hq s) - ∫ s in (0 : ℝ)..u, hq s) :=
    funext fun u ↦ by rw [hyperbolicGreenIntegral, hstable, hunstable]
  have hexp := hasDerivAt_exp_smul_const' Ah t
  have hP := hexp.clm_apply ((hasDerivAt_const t (∫ s in Iic 0, hp s)).add
    (intervalIntegral.integral_hasDerivAt_right (hp_cont.intervalIntegrable 0 t)
      (hp_cont.stronglyMeasurableAtFilter _ _) hp_cont.continuousAt))
  have hQ := hexp.clm_apply ((hasDerivAt_const t (∫ s in Ioi 0, hq s)).sub
    (intervalIntegral.integral_hasDerivAt_right (hq_cont.intervalIntegrable 0 t)
      (hq_cont.stronglyMeasurableAtFilter _ _) hq_cont.continuousAt))
  have hpt : NormedSpace.exp (t • Ah) (hp t) = Ps (g t) := by
    simp only [hp_def, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_apply_eq_self]
  have hqt : NormedSpace.exp (t • Ah) (hq t) = g t - Ps (g t) := by
    simp only [hq_def, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_apply_eq_self]
  rw [hfun]
  refine (hP.sub hQ).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, mul_apply_eq_comp, zero_add, zero_sub, map_neg, hpt, hqt,
    map_sub]
  abel

/-- Continuity of `Dynamics.hyperbolicGreenIntegral` on `ℝ` for weighted continuous forcing `g`. -/
theorem continuous_hyperbolicGreenIntegral {M : ℝ} {g : ℝ → Eh} (hg : Continuous g)
    (hgM : ∀ s : ℝ, ‖g s‖ ≤ M * Real.exp (η * |s|)) :
    Continuous (hyperbolicGreenIntegral Ah Ps g) :=
  continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_hyperbolicGreenIntegral hKh hs hu hη hηα hg hgM t).continuousAt

end DichotomyForcing

section HyperbolicGreenCLM

variable (Ah Ps : Eh →L[ℝ] Eh) {Kh α η : ℝ} (hKh : 0 ≤ Kh)
  (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
  (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
    ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
  (hη : 0 ≤ η) (hηα : η < α)
include Ah Ps hKh hs hu hη hηα

/-- The two-sided hyperbolic Green's operator packaged as a CLM on `C_η(ℝ, Eh)` for `0 ≤ η < α`. -/
noncomputable def hyperbolicGreenCLM : ExpWeightedMap η Eh →L[ℝ] ExpWeightedMap η Eh :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ExpWeightedMap.mkOfBound (hyperbolicGreenIntegral Ah Ps g)
        (continuous_hyperbolicGreenIntegral hKh hs hu hη hηα (map_continuous g) fun s ↦
          (g.norm_apply_le_exp_mul_norm s).trans_eq (mul_comm _ _))
        (2 * Kh / (α - η) * ‖g‖)
        (exp_neg_mul_norm_hyperbolicGreenIntegral_le hKh hs hu hη hηα g)
      map_add' := fun g₁ g₂ ↦ by
        ext t
        exact hyperbolicGreenIntegral_add hKh hs hu hη hηα (map_continuous g₁)
          (fun s ↦ (g₁.norm_apply_le_exp_mul_norm s).trans_eq (mul_comm _ _))
          (map_continuous g₂)
          (fun s ↦ (g₂.norm_apply_le_exp_mul_norm s).trans_eq (mul_comm _ _)) t
      map_smul' := fun c g ↦ by ext t; exact hyperbolicGreenIntegral_smul Ah Ps c g t }
    (2 * Kh / (α - η)) fun g ↦
      ExpWeightedMap.norm_mkOfBound_le _ _ _
        (exp_neg_mul_norm_hyperbolicGreenIntegral_le hKh hs hu hη hηα g)

/-- Pointwise evaluation of `Dynamics.hyperbolicGreenCLM`. -/
@[simp, grind =]
theorem hyperbolicGreenCLM_apply (g : ExpWeightedMap η Eh) (t : ℝ) :
    hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα g t = hyperbolicGreenIntegral Ah Ps g t := rfl

/-- Operator norm bound `‖hyperbolicGreenCLM ...‖ ≤ 2 Kh / (α - η)` on `C_η(ℝ, Eh)`. -/
theorem norm_hyperbolicGreenCLM_le :
    ‖hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα‖ ≤ 2 * Kh / (α - η) :=
  LinearMap.mkContinuous_norm_le _ (div_nonneg (by linarith) (sub_pos.2 hηα).le) _

/-- Every curve `v = hyperbolicGreenCLM ... g` solves `v' t = Ah (v t) + g t` on all of `ℝ`. -/
theorem hasDerivAt_hyperbolicGreenCLM (g : ExpWeightedMap η Eh) (t : ℝ) :
    HasDerivAt (hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα g)
      (Ah (hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα g t) + g t) t :=
  hasDerivAt_hyperbolicGreenIntegral hKh hs hu hη hηα (map_continuous g)
    (fun s ↦ (g.norm_apply_le_exp_mul_norm s).trans_eq (mul_comm _ _)) t

end HyperbolicGreenCLM

/-- Triviality of two-sided exponentially bounded homogeneous orbits under dichotomy bounds: when
`Ps` commutes with `Ah` and `η < α`, any `v₀` with `‖exp (t • Ah) v₀‖ ≤ C e^{η |t|}` vanishes. -/
theorem eq_zero_of_exp_smul_mem_expWeighted {Ah Ps : Eh →L[ℝ] Eh} {Kh α η : ℝ}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hcomm : Commute Ah Ps) (hηα : η < α) {v₀ : Eh}
    (hv₀ : ∃ C : ℝ, ∀ t : ℝ, ‖NormedSpace.exp (t • Ah) v₀‖ ≤ C * Real.exp (η * |t|)) :
    v₀ = 0 := by
  by_contra hv_ne
  have hKh : 0 ≤ Kh := by
    have h0 := (norm_nonneg _).trans (hs 0 le_rfl v₀)
    rw [mul_zero, Real.exp_zero, mul_one] at h0
    exact nonneg_of_mul_nonneg_left h0 (norm_pos_iff.2 hv_ne)
  obtain ⟨C, hC⟩ := hv₀
  have hlim : Tendsto (fun t : ℝ ↦ Kh * C * Real.exp (-((α - η) * t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (sub_pos.2 hηα))).const_mul (Kh * C)
  have hcomm_exp (t : ℝ) (w : Eh) :
      Ps (NormedSpace.exp (t • Ah) w) = NormedSpace.exp (t • Ah) (Ps w) := by
    rw [← mul_apply_eq_comp, ((hcomm.symm.smul_right t).exp_right).eq, mul_apply_eq_comp]
  have hPs_zero : Ps v₀ = 0 := by
    refine norm_le_zero_iff.1 <| ge_of_tendsto hlim <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_
    have hid : NormedSpace.exp (t • Ah) (Ps (NormedSpace.exp ((-t) • Ah) v₀)) = Ps v₀ := by
      rw [hcomm_exp, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero, one_apply_eq_self]
    calc ‖Ps v₀‖
        = ‖NormedSpace.exp (t • Ah) (Ps (NormedSpace.exp ((-t) • Ah) v₀))‖ := by rw [hid]
      _ ≤ Kh * Real.exp (-α * t) * ‖NormedSpace.exp ((-t) • Ah) v₀‖ := hs t ht _
      _ ≤ Kh * Real.exp (-α * t) * (C * Real.exp (η * |-t|)) := by gcongr; exact hC (-t)
      _ = Kh * C * Real.exp (-((α - η) * t)) := by
          rw [abs_neg, abs_of_nonneg ht]
          have hexp : Real.exp (-α * t) * Real.exp (η * t) = Real.exp (-((α - η) * t)) := by
            rw [← Real.exp_add]; ring_nf
          linear_combination (Kh * C) * hexp
  have hu_zero : v₀ - Ps v₀ = 0 := by
    refine norm_le_zero_iff.1 <| ge_of_tendsto hlim <|
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_
    let w := NormedSpace.exp (t • Ah) v₀
    have hid : NormedSpace.exp ((-t) • Ah) (w - Ps w) = v₀ - Ps v₀ := by
      dsimp only [w]
      rw [hcomm_exp, ← map_sub, ← ContinuousLinearMap.exp_add_smul_apply, neg_add_cancel,
        zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    calc ‖v₀ - Ps v₀‖ = ‖NormedSpace.exp ((-t) • Ah) (w - Ps w)‖ := by rw [hid]
      _ ≤ Kh * Real.exp (α * (-t)) * ‖w‖ := hu (-t) (neg_nonpos.2 ht) w
      _ ≤ Kh * Real.exp (α * (-t)) * (C * Real.exp (η * |t|)) := by gcongr; exact hC t
      _ = Kh * C * Real.exp (-((α - η) * t)) := by
          rw [abs_of_nonneg ht]
          have hexp : Real.exp (α * (-t)) * Real.exp (η * t) = Real.exp (-((α - η) * t)) := by
            rw [← Real.exp_add]; ring_nf
          linear_combination (Kh * C) * hexp
  have hv_eq : v₀ = (v₀ - Ps v₀) + Ps v₀ := (sub_add_cancel v₀ (Ps v₀)).symm
  rw [hu_zero, hPs_zero, add_zero] at hv_eq; exact hv_ne hv_eq

/-- Unique solvability of `v' = Ah v + g` in `C_η(ℝ, Eh)` when `Ps` commutes with `Ah` and
`0 ≤ η < α`. -/
theorem eq_hyperbolicGreenCLM_iff (Ah Ps : Eh →L[ℝ] Eh) {Kh α η : ℝ} (hKh : 0 ≤ Kh)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (Ps w)‖ ≤ Kh * Real.exp (-α * t) * ‖w‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ w : Eh,
      ‖NormedSpace.exp (t • Ah) (w - Ps w)‖ ≤ Kh * Real.exp (α * t) * ‖w‖)
    (hcomm : Commute Ah Ps) (hη : 0 ≤ η) (hηα : η < α) (g v : ExpWeightedMap η Eh) :
    (∀ t : ℝ, HasDerivAt v (Ah (v t) + g t) t) ↔
      v = hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα g := by
  constructor
  · intro hv
    let z : ExpWeightedMap η Eh := v - hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα g
    have hz_deriv (t : ℝ) : HasDerivAt z (Ah (z t)) t := by
      refine ((hv t).sub (hasDerivAt_hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα g t)).congr_deriv ?_
      simp only [z, ExpWeightedMap.sub_apply, map_sub]; abel
    have hz_exp (t : ℝ) : z t = NormedSpace.exp (t • Ah) (z 0) :=
      eq_exp_smul_apply_of_hasDerivAt hz_deriv t
    have hz0 : z 0 = 0 := by
      refine eq_zero_of_exp_smul_mem_expWeighted hs hu hcomm hηα ⟨‖z‖, fun t ↦ ?_⟩
      rw [← hz_exp t, mul_comm]; exact z.norm_apply_le_exp_mul_norm t
    ext t
    have hzt : z t = 0 := by rw [hz_exp t, hz0, map_zero]
    exact sub_eq_zero.1 hzt
  · rintro rfl t
    exact hasDerivAt_hyperbolicGreenCLM Ah Ps hKh hs hu hη hηα g t

end HyperbolicGreenBanach

end Dynamics
