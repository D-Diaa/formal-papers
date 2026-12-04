/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import PaperLib.Combinatorics.Digraph.Acyclic
public import TauCeti.Analysis.Matrix.Normed

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Linear ODE Averaging via Bounded Primitives and Acyclic-Digraph Hurwitz Stability

This module develops quantitative averaging and exponential stability transfer for linear
nonautonomous ODEs `x'(t) = (A + ε⁻¹ • V (t / ε)) (x t)` via kinematic transformation `Ψ(s)` and
approximate or exact bounded fluctuation primitives `B'(s) = Ψ⁻¹(s) A Ψ(s) - Abar - D(s)`, together
with uniform zero Cesàro mean helpers, trigonometric averaging lemmas, and a topological-ordering
Hurwitz criterion for acyclic interconnection digraphs:

1. **Bounded primitives, uniform zero Cesàro mean, and trigonometric averages**:
   `ODE.HasBoundedPrimitive`, `ODE.HasUniformZeroMean`, closure under addition, scaling, and finite
   sums, explicit bounded primitives for `cos (ω s)`, `cos (ω₁ s) * cos (ω₂ s)` (`ω₁ ≠ ω₂`), and
   `cos (ω s) ^ 2 - 1 / 2`, and Cesàro time-average convergence
   (`ODE.HasBoundedPrimitive.tendsto_cesaroAverage`,
   `ODE.HasUniformZeroMean.tendsto_cesaroAverage`).
2. **Linear ODE averaging and stability transfer**: finite-horizon approximation with residual
   forcing `ODE.exists_norm_inv_apply_sub_le_with_residual` and `O(ε)` corollary
   `ODE.exists_norm_inv_apply_sub_le_mul_eps`, slow-timescale exponential stability transfer
   `ODE.exists_eps_expDecay_of_isHurwitzStable_with_residual` and
   `ODE.exists_eps_expDecay_of_isHurwitzStable`, original-timescale rescaling
   `ODE.exists_eps_expDecay_rescaled_of_slow_decay` and
   `ODE.exists_eps_expDecay_rescaled_of_isHurwitzStable`, plus finite-matrix specializations
   (`Matrix.toMulVecCLM`, `Matrix.exists_norm_inv_mulVec_sub_le_mul_eps`,
   `Matrix.exists_eps_expDecay_rescaled_of_isHurwitzStable`).
3. **Triangular and acyclic-digraph Hurwitz stability**:
   `Matrix.isHurwitzStable_of_isUpperTriangular`, `Matrix.isHurwitzStable_of_isLowerTriangular`,
   and `Digraph.isHurwitzStable_of_isAcyclic_of_diag_neg`.
4. **Nontrivial vibrational stabilization and coordinate witnesses**:
   `ODE.exists_fin_two_vibrational_stabilization_witness` and
   `ODE.exists_fin_two_coordinate_transform_necessity_witness`.

## Main declarations

* `ODE.HasBoundedPrimitive`, `ODE.HasUniformZeroMean`,
  `ODE.HasBoundedPrimitive.hasUniformZeroMean`, `ODE.HasUniformZeroMean.tendsto_cesaroAverage`,
  `ODE.hasBoundedPrimitive_cos`, `ODE.hasBoundedPrimitive_cos_mul_cos`,
  `ODE.hasBoundedPrimitive_cos_sq_sub_half`, `ODE.HasBoundedPrimitive.tendsto_cesaroAverage`.
* `ODE.exists_norm_inv_apply_sub_le_with_residual`, `ODE.exists_norm_inv_apply_sub_le_mul_eps`,
  `ODE.exists_eps_expDecay_of_isHurwitzStable_with_residual`,
  `ODE.exists_eps_expDecay_of_isHurwitzStable`, `ODE.exists_eps_expDecay_rescaled_of_slow_decay`,
  `ODE.exists_eps_expDecay_rescaled_of_isHurwitzStable`,
  `Matrix.exists_norm_inv_mulVec_sub_le_mul_eps`,
  `Matrix.exists_eps_expDecay_rescaled_of_isHurwitzStable`.
* `Matrix.isHurwitzStable_of_isUpperTriangular`, `Matrix.isHurwitzStable_of_isLowerTriangular`,
  `Digraph.isHurwitzStable_of_isAcyclic_of_diag_neg`.
* `ODE.exists_fin_two_vibrational_stabilization_witness`,
  `ODE.exists_fin_two_coordinate_transform_necessity_witness`.
-/

@[expose] public section

open Filter MeasureTheory NormedSpace Polynomial Set Topology
open scoped Matrix Matrix.Norms.Operator intervalIntegral

/-! ### 1. Bounded Primitives and Trigonometric Cesàro Averages -/

namespace ODE

section BoundedPrimitive

/-- A real function `f : ℝ → ℝ` **admits a bounded primitive** if it is the global derivative of a
uniformly bounded function `F : ℝ → ℝ`. -/
def HasBoundedPrimitive (f : ℝ → ℝ) : Prop :=
  ∃ (F : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ s : ℝ, HasDerivAt F (f s) s) ∧ ∀ s : ℝ, |F s| ≤ C

/-- Definitional unfolding of `ODE.HasBoundedPrimitive`. -/
theorem hasBoundedPrimitive_def (f : ℝ → ℝ) :
    HasBoundedPrimitive f =
      (∃ (F : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ s : ℝ, HasDerivAt F (f s) s) ∧
        ∀ s : ℝ, |F s| ≤ C) := by
  rfl

/-- Characterization of `ODE.HasBoundedPrimitive`. -/
@[grind =]
theorem hasBoundedPrimitive_iff {f : ℝ → ℝ} :
    HasBoundedPrimitive f ↔
      ∃ (F : ℝ → ℝ) (C : ℝ), 0 ≤ C ∧ (∀ s : ℝ, HasDerivAt F (f s) s) ∧
        ∀ s : ℝ, |F s| ≤ C := by
  rfl

/-- The identically zero function admits a bounded primitive. -/
@[simp]
theorem hasBoundedPrimitive_zero : HasBoundedPrimitive (fun _ : ℝ ↦ (0 : ℝ)) :=
  ⟨fun _ ↦ 0, 0, le_rfl, fun s ↦ hasDerivAt_const s 0, fun _ ↦ by simp⟩

/-- Scaling preserves existence of a bounded primitive. -/
theorem HasBoundedPrimitive.const_mul {f : ℝ → ℝ} (hf : HasBoundedPrimitive f) (c : ℝ) :
    HasBoundedPrimitive (fun s ↦ c * f s) := by
  obtain ⟨F, C, hC, hF, hFb⟩ := hf
  refine ⟨fun s ↦ c * F s, |c| * C, mul_nonneg (abs_nonneg c) hC,
    fun s ↦ (hF s).const_mul c, fun s ↦ ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hFb s) (abs_nonneg c)

/-- Addition preserves existence of a bounded primitive. -/
theorem HasBoundedPrimitive.add {f g : ℝ → ℝ} (hf : HasBoundedPrimitive f)
    (hg : HasBoundedPrimitive g) : HasBoundedPrimitive (fun s ↦ f s + g s) := by
  obtain ⟨F, CF, hCF, hFd, hFb⟩ := hf
  obtain ⟨G, CG, hCG, hGd, hGb⟩ := hg
  exact ⟨fun s ↦ F s + G s, CF + CG, add_nonneg hCF hCG,
    fun s ↦ (hFd s).add (hGd s), fun s ↦ (abs_add_le _ _).trans (add_le_add (hFb s) (hGb s))⟩

/-- Negation preserves existence of a bounded primitive. -/
theorem HasBoundedPrimitive.neg {f : ℝ → ℝ} (hf : HasBoundedPrimitive f) :
    HasBoundedPrimitive (fun s ↦ -f s) := by
  simpa using hf.const_mul (-1)

/-- Subtraction preserves existence of a bounded primitive. -/
theorem HasBoundedPrimitive.sub {f g : ℝ → ℝ} (hf : HasBoundedPrimitive f)
    (hg : HasBoundedPrimitive g) : HasBoundedPrimitive (fun s ↦ f s - g s) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Finite sums preserve existence of a bounded primitive. -/
theorem hasBoundedPrimitive_sum {κ : Type*} (s : Finset κ) (f : κ → ℝ → ℝ)
    (hf : ∀ k ∈ s, HasBoundedPrimitive (f k)) :
    HasBoundedPrimitive (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- For any `ω ≠ 0`, `s ↦ Real.cos (ω * s)` admits a bounded primitive. -/
theorem hasBoundedPrimitive_cos {ω : ℝ} (hω : ω ≠ 0) :
    HasBoundedPrimitive (fun s ↦ Real.cos (ω * s)) := by
  refine ⟨fun s ↦ ω⁻¹ * Real.sin (ω * s), |ω|⁻¹, inv_nonneg.mpr (abs_nonneg ω),
    fun s ↦ ?_, fun s ↦ ?_⟩
  · have hmul : HasDerivAt (fun r : ℝ ↦ ω * r) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (ω * r)) (Real.cos (ω * s) * ω) s :=
      (Real.hasDerivAt_sin (ω * s)).comp s hmul
    refine (hsin.const_mul ω⁻¹).congr_deriv ?_
    field_simp [hω]
  · rw [abs_mul, abs_inv]
    calc |ω|⁻¹ * |Real.sin (ω * s)| ≤ |ω|⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (inv_nonneg.mpr (abs_nonneg ω))
      _ = |ω|⁻¹ := mul_one _

/-- For distinct positive frequencies `ω₁ ≠ ω₂`, `s ↦ Real.cos (ω₁ * s) * Real.cos (ω₂ * s)`
admits a bounded primitive. -/
theorem hasBoundedPrimitive_cos_mul_cos {ω₁ ω₂ : ℝ} (h₁ : 0 < ω₁) (h₂ : 0 < ω₂) (hne : ω₁ ≠ ω₂) :
    HasBoundedPrimitive (fun s ↦ Real.cos (ω₁ * s) * Real.cos (ω₂ * s)) := by
  have hsum_ne : ω₁ + ω₂ ≠ 0 := by linarith
  have hdiff_ne : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hne
  have hcomb : HasBoundedPrimitive
      (fun s ↦ (1 / 2 : ℝ) * Real.cos ((ω₁ + ω₂) * s) + (1 / 2 : ℝ) * Real.cos ((ω₁ - ω₂) * s)) :=
    ((hasBoundedPrimitive_cos hsum_ne).const_mul (1 / 2)).add
      ((hasBoundedPrimitive_cos hdiff_ne).const_mul (1 / 2))
  convert hcomb using 1
  ext s
  have hadd := Real.cos_add (ω₁ * s) (ω₂ * s)
  have hsub := Real.cos_sub (ω₁ * s) (ω₂ * s)
  rw [show (ω₁ + ω₂) * s = ω₁ * s + ω₂ * s by ring,
    show (ω₁ - ω₂) * s = ω₁ * s - ω₂ * s by ring, hadd, hsub]
  ring

/-- For `ω ≠ 0`, `s ↦ Real.cos (ω * s) ^ 2 - 1 / 2` admits a bounded primitive. -/
theorem hasBoundedPrimitive_cos_sq_sub_half {ω : ℝ} (hω : ω ≠ 0) :
    HasBoundedPrimitive (fun s ↦ Real.cos (ω * s) ^ 2 - 1 / 2) := by
  have h2 : 2 * ω ≠ 0 := mul_ne_zero two_ne_zero hω
  have hcomb := (hasBoundedPrimitive_cos h2).const_mul (1 / 2 : ℝ)
  convert hcomb using 1
  ext s
  rw [show (2 * ω) * s = 2 * (ω * s) by ring, Real.cos_two_mul]
  ring

/-- If `f` is continuous and `s ↦ f s - c` admits a bounded primitive, then its Cesàro time average
`T⁻¹ * ∫ s in 0..T, f s` converges to `c` as `T → +∞`. -/
theorem HasBoundedPrimitive.tendsto_cesaroAverage {f : ℝ → ℝ} {c : ℝ} (hf_cont : Continuous f)
    (hf : HasBoundedPrimitive (fun s ↦ f s - c)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, f s) atTop (𝓝 c) := by
  obtain ⟨F, C, hC, hF, hFb⟩ := hf
  have hdiff_cont : Continuous (fun s ↦ f s - c) := hf_cont.sub continuous_const
  have hbound : ∀ T > (0 : ℝ), |T⁻¹ * (∫ s in (0 : ℝ)..T, f s) - c| ≤ (2 * C) / T := by
    intro T hT
    have hint_f : IntervalIntegrable f volume 0 T := hf_cont.intervalIntegrable 0 T
    have hint_c : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 T :=
      continuous_const.intervalIntegrable 0 T
    have hftc : ∫ s in (0 : ℝ)..T, (f s - c) = F T - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
        (hdiff_cont.intervalIntegrable 0 T)
    have hsplit : ∫ s in (0 : ℝ)..T, (f s - c) = (∫ s in (0 : ℝ)..T, f s) - T * c := by
      rw [intervalIntegral.integral_sub hint_f hint_c, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
    have havg : T⁻¹ * (∫ s in (0 : ℝ)..T, f s) - c = T⁻¹ * (F T - F 0) := by
      have h1 : ∫ s in (0 : ℝ)..T, f s = (F T - F 0) + T * c := by linarith
      rw [h1]
      field_simp [hT.ne']
      ring
    rw [havg, abs_mul, abs_inv, abs_of_pos hT, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT.le)
    calc |F T - F 0| ≤ |F T| + |F 0| := abs_sub _ _
      _ ≤ C + C := add_le_add (hFb T) (hFb 0)
      _ = 2 * C := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 ((2 * C + 1) / ε), fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hTeps : (2 * C + 1) / ε ≤ T := (le_max_right _ _).trans hT
  have h2C : (2 * C) / T < ε := by
    rw [div_lt_iff₀ hT0]
    have hmul : 2 * C + 1 ≤ ε * T := by rwa [div_le_iff₀' hε] at hTeps
    linarith
  rw [Real.dist_eq]
  exact (hbound T hT0).trans_lt h2C

/-- A real function `f : ℝ → ℝ` has **uniform zero Cesàro mean** on `[0, ∞)` if its sliding
window averages `L⁻¹ * ∫ s in s₀..(s₀ + L), f s` converge to `0` as `L → +∞` uniformly over all
`s₀ ≥ 0` (the averaging hypothesis of Bogoliubov and Khalil Theorem 10.4). -/
def HasUniformZeroMean (f : ℝ → ℝ) : Prop :=
  ∀ η > (0 : ℝ), ∃ L₀ > (0 : ℝ), ∀ L ≥ L₀, ∀ s₀ ≥ (0 : ℝ),
    |L⁻¹ * ∫ s in s₀..(s₀ + L), f s| ≤ η

/-- Definitional unfolding of `ODE.HasUniformZeroMean`. -/
theorem hasUniformZeroMean_def (f : ℝ → ℝ) :
    HasUniformZeroMean f =
      (∀ η > (0 : ℝ), ∃ L₀ > (0 : ℝ), ∀ L ≥ L₀, ∀ s₀ ≥ (0 : ℝ),
        |L⁻¹ * ∫ s in s₀..(s₀ + L), f s| ≤ η) := rfl

/-- Characterization of `ODE.HasUniformZeroMean`. -/
@[grind =]
theorem hasUniformZeroMean_iff {f : ℝ → ℝ} :
    HasUniformZeroMean f ↔
      ∀ η > (0 : ℝ), ∃ L₀ > (0 : ℝ), ∀ L ≥ L₀, ∀ s₀ ≥ (0 : ℝ),
        |L⁻¹ * ∫ s in s₀..(s₀ + L), f s| ≤ η := Iff.rfl

/-- Every function continuous on `[0, ∞)` with a bounded primitive on `ℝ` has uniform zero Cesàro
mean on `[0, ∞)`. -/
theorem HasBoundedPrimitive.hasUniformZeroMean {f : ℝ → ℝ} (hf : HasBoundedPrimitive f)
    (hfc : ContinuousOn f (Ici 0)) : HasUniformZeroMean f := by
  obtain ⟨F, C, hC, hFd, hFb⟩ := hf
  intro η hη
  refine ⟨(2 * C + 1) / η, div_pos (by positivity) hη, fun L hL s₀ hs₀ ↦ ?_⟩
  have hLpos : 0 < L := lt_of_lt_of_le (div_pos (by positivity) hη) hL
  have hint : IntervalIntegrable f volume s₀ (s₀ + L) := by
    refine (hfc.mono ?_).intervalIntegrable
    rw [uIcc_of_le (by linarith)]
    exact fun x hx ↦ hs₀.trans hx.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hFd x) hint,
    abs_mul, abs_of_pos (inv_pos.mpr hLpos)]
  have hdiff : |F (s₀ + L) - F s₀| ≤ 2 * C := by
    calc |F (s₀ + L) - F s₀| ≤ |F (s₀ + L)| + |F s₀| := abs_sub _ _
      _ ≤ C + C := add_le_add (hFb (s₀ + L)) (hFb s₀)
      _ = 2 * C := by ring
  have h2C_le : 2 * C ≤ L * η := by
    have := (div_le_iff₀ hη).mp hL
    linarith
  calc L⁻¹ * |F (s₀ + L) - F s₀| ≤ L⁻¹ * (L * η) :=
        mul_le_mul_of_nonneg_left (hdiff.trans h2C_le) (inv_pos.mpr hLpos).le
    _ = η := inv_mul_cancel_left₀ hLpos.ne' η

/-- If `s ↦ f s - c` has uniform zero Cesàro mean on `[0, ∞)` and `f` is continuous on `[0, ∞)`,
then the Cesàro time average `T⁻¹ * ∫ s in 0..T, f s` converges to `c` as `T → +∞`. -/
theorem HasUniformZeroMean.tendsto_cesaroAverage {f : ℝ → ℝ} {c : ℝ}
    (hfc : ContinuousOn f (Ici 0)) (hf : HasUniformZeroMean (fun s ↦ f s - c)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ s in (0 : ℝ)..T, f s) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L₀, hL₀, hL⟩ := hf (ε / 2) (half_pos hε)
  refine ⟨L₀, fun T hT ↦ ?_⟩
  have hTpos : 0 < T := hL₀.trans_le hT
  have hint_f : IntervalIntegrable f volume 0 T :=
    (hfc.mono (by rw [uIcc_of_le hTpos.le]; exact fun x hx ↦ hx.1)).intervalIntegrable
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ c) volume 0 T :=
    continuous_const.intervalIntegrable 0 T
  have hsplit : T⁻¹ * (∫ s in (0 : ℝ)..T, f s) - c =
      T⁻¹ * ∫ s in (0 : ℝ)..(0 + T), (f s - c) := by
    rw [zero_add, intervalIntegral.integral_sub hint_f hint_c, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hTpos.ne']
  rw [Real.dist_eq, hsplit]
  exact (hL T hT 0 le_rfl).trans_lt (half_lt_self hε)

end BoundedPrimitive

/-! ### 2. Linear ODE Averaging via Bounded Primitives -/

section LinearAveraging

private lemma hasDerivWithinAt_inv_of_mul_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {V Ψ Ψinv : ℝ → E →L[ℝ] E} {a s : ℝ}
    (hΨinv_cont : ContinuousWithinAt Ψinv (Ici a) s)
    (hΨ_deriv : HasDerivWithinAt Ψ (V s * Ψ s) (Ici a) s)
    (hΨ_mul : ∀ t ∈ Ici a, Ψ t * Ψinv t = 1)
    (hΨinv_mul : ∀ t ∈ Ici a, Ψinv t * Ψ t = 1) (hs : s ∈ Ici a) :
    HasDerivWithinAt Ψinv (-(Ψinv s * V s)) (Ici a) s := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hid : ∀ t ∈ Ici a,
      slope Ψinv s t = -(Ψinv t * (slope Ψ s t * Ψinv s)) := fun t ht ↦ by
    simp only [slope_def_module]
    have hdiff : Ψinv t - Ψinv s = -(Ψinv t * ((Ψ t - Ψ s) * Ψinv s)) := by
      have h1 : Ψinv t * (Ψ s * Ψinv s) = Ψinv t := by rw [hΨ_mul s hs, mul_one]
      have h2 : (Ψinv t * Ψ t) * Ψinv s = Ψinv s := by rw [hΨinv_mul t ht, one_mul]
      calc Ψinv t - Ψinv s
          = Ψinv t * (Ψ s * Ψinv s) - (Ψinv t * Ψ t) * Ψinv s := by rw [h1, h2]
        _ = -(Ψinv t * ((Ψ t - Ψ s) * Ψinv s)) := by simp [mul_sub, sub_mul, mul_assoc]
    rw [hdiff, smul_neg, smul_mul_assoc, mul_smul_comm]
  have hlim_Ψ : Tendsto (slope Ψ s) (𝓝[Ici a \ {s}] s) (𝓝 (V s * Ψ s)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hΨ_deriv
  have hlim_inv : Tendsto Ψinv (𝓝[Ici a \ {s}] s) (𝓝 (Ψinv s)) :=
    hΨinv_cont.tendsto.mono_left (nhdsWithin_mono s sdiff_subset)
  have hlim : Tendsto (fun t ↦ -(Ψinv t * (slope Ψ s t * Ψinv s)))
      (𝓝[Ici a \ {s}] s) (𝓝 (-(Ψinv s * ((V s * Ψ s) * Ψinv s)))) :=
    (hlim_inv.mul (hlim_Ψ.mul tendsto_const_nhds)).neg
  have htarget : -(Ψinv s * ((V s * Ψ s) * Ψinv s)) = -(Ψinv s * V s) := by
    rw [mul_assoc (V s), hΨ_mul s hs, mul_one]
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hid t ht.1).symm

private lemma hasDerivWithinAt_transformed_sol {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E →L[ℝ] E} {V Ψ Ψinv : ℝ → E →L[ℝ] E} {x : ℝ → E}
    {ε a s : ℝ} (hΨinv_cont : ContinuousWithinAt Ψinv (Ici a) s)
    (hΨ_deriv : HasDerivWithinAt Ψ (V s * Ψ s) (Ici a) s)
    (hΨ_mul : ∀ t ∈ Ici a, Ψ t * Ψinv t = 1)
    (hΨinv_mul : ∀ t ∈ Ici a, Ψinv t * Ψ t = 1)
    (hx_deriv : HasDerivWithinAt x ((ε • A + V s) (x s)) (Ici a) s) (hs : s ∈ Ici a) :
    HasDerivWithinAt (fun t ↦ Ψinv t (x t))
      ((ε • (Ψinv s * A * Ψ s)) (Ψinv s (x s))) (Ici a) s := by
  have hinv_d := hasDerivWithinAt_inv_of_mul_eq_one hΨinv_cont hΨ_deriv hΨ_mul hΨinv_mul hs
  refine (hinv_d.clm_apply hx_deriv).congr_deriv ?_
  have hre : Ψ s (Ψinv s (x s)) = x s := by
    change (Ψ s * Ψinv s) (x s) = x s
    rw [hΨ_mul s hs, one_apply_eq_self]
  simp only [neg_apply, add_apply, smul_apply, mul_apply_eq_comp, map_add, map_smul, hre]
  abel

private lemma hasDerivWithinAt_pert_sol_with_residual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A Abar : E →L[ℝ] E} {V Ψ Ψinv B D : ℝ → E →L[ℝ] E} {x : ℝ → E}
    {ε a s : ℝ} (hΨinv_cont : ContinuousWithinAt Ψinv (Ici a) s)
    (hΨ_deriv : HasDerivWithinAt Ψ (V s * Ψ s) (Ici a) s)
    (hΨ_mul : ∀ t ∈ Ici a, Ψ t * Ψinv t = 1)
    (hΨinv_mul : ∀ t ∈ Ici a, Ψinv t * Ψ t = 1)
    (hB_deriv : HasDerivWithinAt B (Ψinv s * A * Ψ s - Abar - D s) (Ici a) s)
    (hx_deriv : HasDerivWithinAt x ((ε • A + V s) (x s)) (Ici a) s) (hs : s ∈ Ici a) :
    HasDerivWithinAt (fun t ↦ Ψinv t (x t) - ε • B t (Ψinv t (x t)))
      (ε • Abar (Ψinv s (x s) - ε • B s (Ψinv s (x s))) +
        ε • D s (Ψinv s (x s)) +
        (ε ^ 2) • ((Abar * B s - B s * (Ψinv s * A * Ψ s)) (Ψinv s (x s)))) (Ici a) s := by
  have hz_d := hasDerivWithinAt_transformed_sol hΨinv_cont hΨ_deriv hΨ_mul hΨinv_mul hx_deriv hs
  have hBz_d := (hB_deriv.clm_apply hz_d).const_smul ε
  refine (hz_d.sub hBz_d).congr_deriv ?_
  set z : E := Ψinv s (x s)
  set M : E →L[ℝ] E := Ψinv s * A * Ψ s
  change (ε • M) z - ε • ((M - Abar - D s) z + B s ((ε • M) z)) =
    ε • Abar (z - ε • B s z) + ε • D s z + (ε ^ 2) • ((Abar * B s - B s * M) z)
  simp only [sub_apply, smul_apply, mul_apply_eq_comp, map_sub,
    map_smul, smul_sub, smul_add, smul_smul, ← sq]
  abel_nf

/-- **Linear ODE averaging with residual forcing (finite-horizon estimate)**:
Under uniform bounds on `Ψ`, `Ψinv`, approximate primitive `B`, and residual `D` satisfying
`B'(s) = Ψinv s * A * Ψ s - Abar - D s` and `‖D s‖ ≤ η` on `[0, ∞)`, for every `T ≥ 0` there are
explicit constants `C_η, C_ε` (with `C_η` independent of `B` and `η`) such that
`‖Ψinv s (x s) - xbar s‖ ≤ (C_η * η + C_ε * ε) * ‖xbar 0‖` for all `ε > 0` and `s ∈ [0, T / ε]`. -/
theorem exists_norm_inv_apply_sub_le_with_residual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A Abar : E →L[ℝ] E} {V Ψ Ψinv B D : ℝ → E →L[ℝ] E} {MΨ MΨinv MB η : ℝ}
    (hΨinv_cont : ContinuousOn Ψinv (Ici 0))
    (hΨ_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Ψ (V s * Ψ s) (Ici 0) s)
    (hΨ_mul : ∀ s ∈ Ici (0 : ℝ), Ψ s * Ψinv s = 1)
    (hΨinv_mul : ∀ s ∈ Ici (0 : ℝ), Ψinv s * Ψ s = 1)
    (hΨ_bdd : ∀ s ∈ Ici (0 : ℝ), ‖Ψ s‖ ≤ MΨ)
    (hΨinv_bdd : ∀ s ∈ Ici (0 : ℝ), ‖Ψinv s‖ ≤ MΨinv)
    (hB_cont : ContinuousOn B (Ici 0))
    (hB_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt B (Ψinv s * A * Ψ s - Abar - D s) (Ici 0) s)
    (hB_bdd : ∀ s ∈ Ici (0 : ℝ), ‖B s‖ ≤ MB)
    (hD_bdd : ∀ s ∈ Ici (0 : ℝ), ‖D s‖ ≤ η) (hη : 0 ≤ η) {T : ℝ} (hT : 0 ≤ T) :
    let CM : ℝ := max MΨinv 0 * ‖A‖ * max MΨ 0
    let CR : ℝ := ‖Abar‖ * max MB 0 + max MB 0 * CM
    let C_η : ℝ := Real.exp (CM * T) * T * Real.exp (‖Abar‖ * T)
    let C_ε : ℝ := (max MB 0 + CR * Real.exp (CM * T) * T) * Real.exp (‖Abar‖ * T) +
      max MB 0 * Real.exp (CM * T)
    ∀ ε > (0 : ℝ), ∀ x xbar : ℝ → E,
      ContinuousOn x (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt x ((ε • A + V s) (x s)) (Ici 0) s) →
      ContinuousOn xbar (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt xbar ((ε • Abar) (xbar s)) (Ici 0) s) →
      Ψinv 0 (x 0) = xbar 0 →
      ∀ s ∈ Icc (0 : ℝ) (T / ε),
        ‖Ψinv s (x s) - xbar s‖ ≤ (C_η * η + C_ε * ε) * ‖xbar 0‖ := by
  dsimp only
  have hMΨ0 : 0 ≤ max MΨ 0 := le_max_right _ _
  have hMΨinv0 : 0 ≤ max MΨinv 0 := le_max_right _ _
  have hMB0 : 0 ≤ max MB 0 := le_max_right _ _
  set CM : ℝ := max MΨinv 0 * ‖A‖ * max MΨ 0
  have hCM0 : 0 ≤ CM := by positivity
  set CR : ℝ := ‖Abar‖ * max MB 0 + max MB 0 * CM
  have hCR0 : 0 ≤ CR := by positivity
  intro ε hε x xbar hx_cont hx_deriv hxbar_cont hxbar_deriv hinit s hs
  let z : ℝ → E := fun t ↦ Ψinv t (x t)
  let e : ℝ → E := fun t ↦ (z t - ε • B t (z t)) - xbar t
  have hz_cont : ContinuousOn z (Ici 0) := hΨinv_cont.clm_apply hx_cont
  have hz_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt z ((ε • (Ψinv t * A * Ψ t)) (z t)) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_transformed_sol (hΨinv_cont t ht) (hΨ_deriv t ht)
      hΨ_mul hΨinv_mul (hx_deriv t ht) ht
  have hM_bdd : ∀ t ∈ Ici (0 : ℝ), ‖Ψinv t * A * Ψ t‖ ≤ CM := fun t ht ↦ by
    calc ‖Ψinv t * A * Ψ t‖ ≤ ‖Ψinv t * A‖ * ‖Ψ t‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖Ψinv t‖ * ‖A‖) * ‖Ψ t‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ max MΨinv 0 * ‖A‖ * max MΨ 0 := by
          gcongr
          · exact (hΨinv_bdd t ht).trans (le_max_left _ _)
          · exact (hΨ_bdd t ht).trans (le_max_left _ _)
  have hz_norm : ∀ t ∈ Icc (0 : ℝ) (T / ε),
      ‖z t‖ ≤ Real.exp (CM * T) * ‖xbar 0‖ := fun t ht ↦ by
    have hz0 : ‖z 0‖ ≤ ‖xbar 0‖ := by simp [z, hinit]
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (hz_cont.mono Icc_subset_Ici_self)
      (fun r hr ↦ (hz_deriv r hr.1).mono (Ici_subset_Ici.mpr hr.1))
      hz0 (K := ε * CM) (ε := 0) (fun r hr ↦ by
        calc ‖(ε • (Ψinv r * A * Ψ r)) (z r)‖
            ≤ ‖ε • (Ψinv r * A * Ψ r)‖ * ‖z r‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (ε * ‖Ψinv r * A * Ψ r‖) * ‖z r‖ := by
              rw [norm_smul, Real.norm_of_nonneg hε.le]
          _ ≤ (ε * CM) * ‖z r‖ + 0 := by
              rw [add_zero]; gcongr; exact hM_bdd r hr.1) t ht
    rw [sub_zero, gronwallBound_ε0] at hgr
    have hmul : ε * t ≤ T := by
      have := mul_le_mul_of_nonneg_left ht.2 hε.le
      rwa [mul_div_cancel₀ T hε.ne'] at this
    have hexp : Real.exp ((ε * CM) * t) ≤ Real.exp (CM * T) :=
      Real.exp_le_exp.mpr (by calc (ε * CM) * t = CM * (ε * t) := by ring
        _ ≤ CM * T := mul_le_mul_of_nonneg_left hmul hCM0)
    calc ‖z t‖ ≤ ‖xbar 0‖ * Real.exp (ε * CM * t) := hgr
      _ ≤ ‖xbar 0‖ * Real.exp (CM * T) := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = Real.exp (CM * T) * ‖xbar 0‖ := mul_comm _ _
  have he_cont : ContinuousOn e (Ici 0) :=
    (hz_cont.sub (continuousOn_const.smul (hB_cont.clm_apply hz_cont))).sub hxbar_cont
  have he_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt e
      (ε • Abar (e t) + (ε • D t (z t) +
        (ε ^ 2) • ((Abar * B t - B t * (Ψinv t * A * Ψ t)) (z t)))) (Ici 0) t := fun t ht ↦ by
    have h1 := hasDerivWithinAt_pert_sol_with_residual (hΨinv_cont t ht) (hΨ_deriv t ht) hΨ_mul
      hΨinv_mul (hB_deriv t ht) (hx_deriv t ht) ht
    refine (h1.sub (hxbar_deriv t ht)).congr_deriv ?_
    change ε • Abar (z t - ε • B t (z t)) + ε • D t (z t) +
        (ε ^ 2) • ((Abar * B t - B t * (Ψinv t * A * Ψ t)) (z t)) - (ε • Abar) (xbar t) =
      ε • Abar ((z t - ε • B t (z t)) - xbar t) + (ε • D t (z t) +
        (ε ^ 2) • ((Abar * B t - B t * (Ψinv t * A * Ψ t)) (z t)))
    simp only [smul_apply, map_sub, smul_sub]
    abel
  have he0 : ‖e 0‖ ≤ ε * max MB 0 * ‖xbar 0‖ := by
    have h0eq : e 0 = -(ε • B 0 (xbar 0)) := by simp [e, z, hinit]
    rw [h0eq, norm_neg, norm_smul, Real.norm_of_nonneg hε.le]
    calc ε * ‖B 0 (xbar 0)‖ ≤ ε * (‖B 0‖ * ‖xbar 0‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hε.le
      _ ≤ ε * (max MB 0 * ‖xbar 0‖) := by
          gcongr; exact (hB_bdd 0 le_rfl).trans (le_max_left _ _)
      _ = ε * max MB 0 * ‖xbar 0‖ := by ring
  let forc : ℝ := (ε * η + ε ^ 2 * CR) * Real.exp (CM * T) * ‖xbar 0‖
  have hforc0 : 0 ≤ forc := by positivity
  have he_bound : ∀ t ∈ Ico (0 : ℝ) (T / ε),
      ‖ε • Abar (e t) + (ε • D t (z t) +
        (ε ^ 2) • ((Abar * B t - B t * (Ψinv t * A * Ψ t)) (z t)))‖ ≤
        (ε * ‖Abar‖) * ‖e t‖ + forc := fun t ht ↦ by
    have hR : ‖Abar * B t - B t * (Ψinv t * A * Ψ t)‖ ≤ CR := by
      calc ‖Abar * B t - B t * (Ψinv t * A * Ψ t)‖
          ≤ ‖Abar * B t‖ + ‖B t * (Ψinv t * A * Ψ t)‖ := norm_sub_le _ _
        _ ≤ ‖Abar‖ * ‖B t‖ + ‖B t‖ * ‖Ψinv t * A * Ψ t‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ ‖Abar‖ * max MB 0 + max MB 0 * CM := by
            gcongr
            · exact (hB_bdd t ht.1).trans (le_max_left _ _)
            · exact (hB_bdd t ht.1).trans (le_max_left _ _)
            · exact hM_bdd t ht.1
    have hzt := hz_norm t (Ico_subset_Icc_self ht)
    have h1 : ‖ε • Abar (e t)‖ ≤ (ε * ‖Abar‖) * ‖e t‖ := by
      rw [norm_smul, Real.norm_of_nonneg hε.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hε.le
    have h2 : ‖ε • D t (z t)‖ ≤ ε * η * (Real.exp (CM * T) * ‖xbar 0‖) := by
      rw [norm_smul, Real.norm_of_nonneg hε.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hD_bdd t ht.1) hzt (norm_nonneg _) hη)) hε.le
    have h3 : ‖(ε ^ 2) • ((Abar * B t - B t * (Ψinv t * A * Ψ t)) (z t))‖ ≤
        ε ^ 2 * CR * (Real.exp (CM * T) * ‖xbar 0‖) := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε), mul_assoc (ε ^ 2)]
      exact mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hR hzt (norm_nonneg _) hCR0)) (sq_nonneg ε)
    calc ‖ε • Abar (e t) + (ε • D t (z t) +
            (ε ^ 2) • ((Abar * B t - B t * (Ψinv t * A * Ψ t)) (z t)))‖
        ≤ ‖ε • Abar (e t)‖ + ‖ε • D t (z t) +
            (ε ^ 2) • ((Abar * B t - B t * (Ψinv t * A * Ψ t)) (z t))‖ := norm_add_le _ _
      _ ≤ ‖ε • Abar (e t)‖ + (‖ε • D t (z t)‖ +
            ‖(ε ^ 2) • ((Abar * B t - B t * (Ψinv t * A * Ψ t)) (z t))‖) :=
          add_le_add_right (norm_add_le _ _) _
      _ ≤ (ε * ‖Abar‖) * ‖e t‖ + (ε * η * (Real.exp (CM * T) * ‖xbar 0‖) +
            ε ^ 2 * CR * (Real.exp (CM * T) * ‖xbar 0‖)) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = (ε * ‖Abar‖) * ‖e t‖ + forc := by dsimp [forc]; ring
  have he_gron := norm_le_gronwallBound_of_norm_deriv_right_le
    (he_cont.mono Icc_subset_Ici_self)
    (fun t ht ↦ (he_deriv t ht.1).mono (Ici_subset_Ici.mpr ht.1)) he0 he_bound s hs
  rw [sub_zero] at he_gron
  have hgb : gronwallBound (ε * max MB 0 * ‖xbar 0‖) (ε * ‖Abar‖) forc s ≤
      (ε * max MB 0 * ‖xbar 0‖ + forc * s) * Real.exp ((ε * ‖Abar‖) * s) := by
    by_cases hA0 : ‖Abar‖ = 0
    · have hK0 : ε * ‖Abar‖ = 0 := by rw [hA0, mul_zero]
      rw [hK0, gronwallBound_K0]; dsimp only; rw [zero_mul, Real.exp_zero, mul_one]
    · have hK_ne : ε * ‖Abar‖ ≠ 0 := mul_ne_zero hε.ne' hA0
      have hK_pos : 0 < ε * ‖Abar‖ := mul_pos hε (norm_pos_iff.mpr (by simpa using hA0))
      rw [gronwallBound_of_K_ne_0 hK_ne]
      have h1 : Real.exp ((ε * ‖Abar‖) * s) - 1 ≤
          (ε * ‖Abar‖) * s * Real.exp ((ε * ‖Abar‖) * s) := by
        have hexp_le : 1 - ((ε * ‖Abar‖) * s) ≤ Real.exp (-((ε * ‖Abar‖) * s)) := by
          linarith [Real.add_one_le_exp (-((ε * ‖Abar‖) * s))]
        have hexp_pos : 0 < Real.exp ((ε * ‖Abar‖) * s) := Real.exp_pos _
        have hmul := mul_le_mul_of_nonneg_right (show 1 - Real.exp (-((ε * ‖Abar‖) * s)) ≤
          (ε * ‖Abar‖) * s by linarith) hexp_pos.le
        rw [sub_mul, one_mul, Real.exp_neg, inv_mul_cancel₀ hexp_pos.ne'] at hmul
        linarith
      have h2 : forc / (ε * ‖Abar‖) * (Real.exp ((ε * ‖Abar‖) * s) - 1) ≤
          forc * s * Real.exp ((ε * ‖Abar‖) * s) := by
        calc forc / (ε * ‖Abar‖) * (Real.exp ((ε * ‖Abar‖) * s) - 1)
            ≤ forc / (ε * ‖Abar‖) * ((ε * ‖Abar‖) * s * Real.exp ((ε * ‖Abar‖) * s)) :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg hforc0 hK_pos.le)
          _ = forc * s * Real.exp ((ε * ‖Abar‖) * s) := by field_simp [hε.ne', hA0]
      linarith [show 0 ≤ (ε * max MB 0 * ‖xbar 0‖) * Real.exp ((ε * ‖Abar‖) * s) by positivity]
  have hmul_s : ε * s ≤ T := by
    have := mul_le_mul_of_nonneg_left hs.2 hε.le
    rwa [mul_div_cancel₀ T hε.ne'] at this
  have hlin : ε * max MB 0 * ‖xbar 0‖ + forc * s ≤
      (η * Real.exp (CM * T) * T + ε * (max MB 0 + CR * Real.exp (CM * T) * T)) * ‖xbar 0‖ := by
    have hterm : forc * s = (η + ε * CR) * Real.exp (CM * T) * (ε * s) * ‖xbar 0‖ := by
      dsimp [forc]; ring
    rw [hterm]
    have hle : (η + ε * CR) * Real.exp (CM * T) * (ε * s) ≤
        (η + ε * CR) * Real.exp (CM * T) * T :=
      mul_le_mul_of_nonneg_left hmul_s (by positivity)
    calc ε * max MB 0 * ‖xbar 0‖ + (η + ε * CR) * Real.exp (CM * T) * (ε * s) * ‖xbar 0‖
        ≤ ε * max MB 0 * ‖xbar 0‖ + (η + ε * CR) * Real.exp (CM * T) * T * ‖xbar 0‖ := by gcongr
      _ = (η * Real.exp (CM * T) * T +
            ε * (max MB 0 + CR * Real.exp (CM * T) * T)) * ‖xbar 0‖ := by ring
  have hexp_A : Real.exp ((ε * ‖Abar‖) * s) ≤ Real.exp (‖Abar‖ * T) :=
    Real.exp_le_exp.mpr (by calc (ε * ‖Abar‖) * s = ‖Abar‖ * (ε * s) := by ring
      _ ≤ ‖Abar‖ * T := mul_le_mul_of_nonneg_left hmul_s (norm_nonneg _))
  have he_le : ‖e s‖ ≤ (η * Real.exp (CM * T) * T +
      ε * (max MB 0 + CR * Real.exp (CM * T) * T)) * Real.exp (‖Abar‖ * T) * ‖xbar 0‖ := by
    calc ‖e s‖ ≤ (ε * max MB 0 * ‖xbar 0‖ + forc * s) * Real.exp ((ε * ‖Abar‖) * s) :=
          he_gron.trans hgb
      _ ≤ ((η * Real.exp (CM * T) * T +
            ε * (max MB 0 + CR * Real.exp (CM * T) * T)) * ‖xbar 0‖) * Real.exp (‖Abar‖ * T) :=
          mul_le_mul hlin hexp_A (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  have hBz : ‖ε • B s (z s)‖ ≤ max MB 0 * Real.exp (CM * T) * ε * ‖xbar 0‖ := by
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    calc ε * ‖B s (z s)‖ ≤ ε * (‖B s‖ * ‖z s‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hε.le
      _ ≤ ε * (max MB 0 * (Real.exp (CM * T) * ‖xbar 0‖)) := by
          gcongr
          · exact (hB_bdd s hs.1).trans (le_max_left _ _)
          · exact hz_norm s hs
      _ = max MB 0 * Real.exp (CM * T) * ε * ‖xbar 0‖ := by ring
  calc ‖z s - xbar s‖ = ‖e s + ε • B s (z s)‖ := by dsimp [e]; abel_nf
    _ ≤ ‖e s‖ + ‖ε • B s (z s)‖ := norm_add_le _ _
    _ ≤ (η * Real.exp (CM * T) * T +
          ε * (max MB 0 + CR * Real.exp (CM * T) * T)) * Real.exp (‖Abar‖ * T) * ‖xbar 0‖ +
          max MB 0 * Real.exp (CM * T) * ε * ‖xbar 0‖ := add_le_add he_le hBz
    _ = _ := by ring

/-- **Linear ODE averaging (finite-horizon `O(ε)` approximation)**:
Under uniform bounds on `Ψ`, `Ψinv`, and the fluctuation primitive `B` with
`B'(s) = Ψinv s * A * Ψ s - Abar` on `[0, ∞)`, for every `T ≥ 0` there is `C ≥ 0` such that
`‖Ψinv s (x s) - xbar s‖ ≤ C * ε * ‖xbar 0‖` for all `ε > 0` and `s ∈ [0, T / ε]` whenever
`x'(s) = (ε A + V s) (x s)`, `xbar'(s) = ε Abar (xbar s)`, and `Ψinv 0 (x 0) = xbar 0`. -/
theorem exists_norm_inv_apply_sub_le_mul_eps {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A Abar : E →L[ℝ] E} {V Ψ Ψinv B : ℝ → E →L[ℝ] E} {MΨ MΨinv MB : ℝ}
    (hΨinv_cont : ContinuousOn Ψinv (Ici 0))
    (hΨ_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Ψ (V s * Ψ s) (Ici 0) s)
    (hΨ_mul : ∀ s ∈ Ici (0 : ℝ), Ψ s * Ψinv s = 1)
    (hΨinv_mul : ∀ s ∈ Ici (0 : ℝ), Ψinv s * Ψ s = 1)
    (hΨ_bdd : ∀ s ∈ Ici (0 : ℝ), ‖Ψ s‖ ≤ MΨ)
    (hΨinv_bdd : ∀ s ∈ Ici (0 : ℝ), ‖Ψinv s‖ ≤ MΨinv)
    (hB_cont : ContinuousOn B (Ici 0))
    (hB_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt B (Ψinv s * A * Ψ s - Abar) (Ici 0) s)
    (hB_bdd : ∀ s ∈ Ici (0 : ℝ), ‖B s‖ ≤ MB)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ x xbar : ℝ → E,
      ContinuousOn x (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt x ((ε • A + V s) (x s)) (Ici 0) s) →
      ContinuousOn xbar (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt xbar ((ε • Abar) (xbar s)) (Ici 0) s) →
      Ψinv 0 (x 0) = xbar 0 →
      ∀ s ∈ Icc (0 : ℝ) (T / ε), ‖Ψinv s (x s) - xbar s‖ ≤ C * ε * ‖xbar 0‖ := by
  have hMΨ0 : 0 ≤ max MΨ 0 := le_max_right _ _
  have hMΨinv0 : 0 ≤ max MΨinv 0 := le_max_right _ _
  have hMB0 : 0 ≤ max MB 0 := le_max_right _ _
  let CM : ℝ := max MΨinv 0 * ‖A‖ * max MΨ 0
  let CR : ℝ := ‖Abar‖ * max MB 0 + max MB 0 * CM
  let C : ℝ := (max MB 0 + CR * Real.exp (CM * T) * T) * Real.exp (‖Abar‖ * T) +
    max MB 0 * Real.exp (CM * T)
  refine ⟨C, by positivity, fun ε hε x xbar hx_cont hx_deriv hxbar_cont hxbar_deriv hinit s hs ↦ ?_⟩
  have h := exists_norm_inv_apply_sub_le_with_residual (D := fun _ ↦ 0) (η := 0)
    hΨinv_cont hΨ_deriv hΨ_mul hΨinv_mul hΨ_bdd hΨinv_bdd hB_cont
    (fun r hr ↦ by simpa only [sub_zero] using hB_deriv r hr) hB_bdd
    (fun _ _ ↦ by simp) le_rfl hT ε hε x xbar hx_cont hx_deriv hxbar_cont hxbar_deriv hinit s hs
  simpa only [mul_zero, zero_add] using h

/-- **Linear ODE averaging with arbitrarily small residual forcing (stability transfer)**:
If for every `η > 0` there exist uniformly bounded `B` and `D` with
`B'(s) = Ψinv s * A * Ψ s - Abar - D s` and `‖D s‖ ≤ η` on `[0, ∞)` and `Abar` is Hurwitz stable
on finite-dimensional `E`, then solutions decay uniformly exponentially for all small `ε > 0`. -/
theorem exists_eps_expDecay_of_isHurwitzStable_with_residual {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A Abar : E →L[ℝ] E}
    {V Ψ Ψinv : ℝ → E →L[ℝ] E} {MΨ MΨinv : ℝ}
    (hΨinv_cont : ContinuousOn Ψinv (Ici 0))
    (hΨ_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Ψ (V s * Ψ s) (Ici 0) s)
    (hΨ_mul : ∀ s ∈ Ici (0 : ℝ), Ψ s * Ψinv s = 1)
    (hΨinv_mul : ∀ s ∈ Ici (0 : ℝ), Ψinv s * Ψ s = 1)
    (hΨ_bdd : ∀ s ∈ Ici (0 : ℝ), ‖Ψ s‖ ≤ MΨ)
    (hΨinv_bdd : ∀ s ∈ Ici (0 : ℝ), ‖Ψinv s‖ ≤ MΨinv) (hAbar : Abar.IsHurwitzStable)
    (happrox : ∀ η > (0 : ℝ), ∃ (B D : ℝ → E →L[ℝ] E) (MB : ℝ),
      ContinuousOn B (Ici 0) ∧
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt B (Ψinv s * A * Ψ s - Abar - D s) (Ici 0) s) ∧
      (∀ s ∈ Ici (0 : ℝ), ‖B s‖ ≤ MB) ∧ (∀ s ∈ Ici (0 : ℝ), ‖D s‖ ≤ η)) :
    ∃ ε₀ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s₀ ≥ (0 : ℝ), ∀ x : ℝ → E,
        ContinuousOn x (Ici s₀) →
        (∀ s ∈ Ici s₀, HasDerivWithinAt x ((ε • A + V s) (x s)) (Ici s₀) s) →
        ∀ s ≥ s₀, ‖x s‖ ≤ K * Real.exp (-α * ε * (s - s₀)) * ‖x s₀‖ := by
  have hMΨ0 : 0 ≤ MΨ := (norm_nonneg (Ψ 0)).trans (hΨ_bdd 0 le_rfl)
  have hMΨinv0 : 0 ≤ MΨinv := (norm_nonneg (Ψinv 0)).trans (hΨinv_bdd 0 le_rfl)
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨1, one_pos, 1, le_rfl, 1, one_pos, fun _ _ _ _ x _ _ s _ ↦ ?_⟩
    simp [Subsingleton.elim (x s) 0, Subsingleton.elim (x _) 0]
  · let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let e : E ≃L[ℝ] H := ((Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv
    let BH : H →L[ℝ] H := (e : E →L[ℝ] H).comp (Abar.comp (e.symm : H →L[ℝ] E))
    have hBH : BH.IsHurwitzStable := (ContinuousLinearMap.isHurwitzStable_conj_iff e Abar).mpr hAbar
    obtain ⟨c₁, c₂, hc₁, hc₂, hquad⟩ := hBH.exists_lyapunovQuadratic_bounds
    obtain ⟨c₂', hc₂', hbilin⟩ := hBH.exists_abs_lyapunovBilinForm_le
    let C1 : ℝ := ‖(e : E →L[ℝ] H)‖
    let C2 : ℝ := ‖(e.symm : H →L[ℝ] E)‖
    have hC1 : 0 < C1 := norm_pos_iff.mpr fun h ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact hv (e.injective (by simpa using DFunLike.congr_fun h v))
    have hC2 : 0 < C2 := norm_pos_iff.mpr fun h ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact hv (by simpa using DFunLike.congr_fun h (e v))
    let η : ℝ := 1 / (16 * c₂' * C1 * C2)
    have hη_pos : 0 < η := by positivity
    obtain ⟨B, D, MB, hB_cont, hB_deriv, hB_bdd, hD_bdd⟩ := happrox η hη_pos
    have hMB0 : 0 ≤ MB := (norm_nonneg (B 0)).trans (hB_bdd 0 le_rfl)
    let CM : ℝ := MΨinv * ‖A‖ * MΨ
    let CR : ℝ := ‖Abar‖ * MB + MB * CM
    let Ccomb : ℝ := 4 * c₂' * C1 * C2 * CR
    let ε₀ : ℝ := min (1 / (2 * (MB + 1))) (1 / (4 * (Ccomb + 1)))
    have hε₀ : 0 < ε₀ := lt_min (by positivity) (by positivity)
    let K : ℝ := max 1 (3 * MΨ * MΨinv * Real.sqrt (c₂ / c₁) * C2 * C1)
    let α : ℝ := 1 / (4 * c₂)
    refine ⟨ε₀, hε₀, K, le_max_left _ _, α, by positivity,
      fun ε hε s₀ hs₀ x hx_cont hx_deriv s hs ↦ ?_⟩
    have hε_MB : ε * MB ≤ 1 / 2 := by
      have h1 : ε < 1 / (2 * (MB + 1)) := hε.2.trans_le (min_le_left _ _)
      have h2 : ε * (2 * (MB + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp h1
      nlinarith [hε.1]
    have hε_C : ε * Ccomb ≤ 1 / 4 := by
      have h1 : ε < 1 / (4 * (Ccomb + 1)) := hε.2.trans_le (min_le_right _ _)
      have h2 : ε * (4 * (Ccomb + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp h1
      nlinarith [hε.1]
    have hsub : Ici s₀ ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr hs₀
    let z : ℝ → E := fun t ↦ Ψinv t (x t)
    let y : ℝ → E := fun t ↦ z t - ε • B t (z t)
    let p : ℝ → H := fun t ↦ e (y t)
    let W : ℝ → ℝ := fun t ↦ BH.lyapunovQuadratic (p t)
    have hz_cont : ContinuousOn z (Ici s₀) := (hΨinv_cont.mono hsub).clm_apply hx_cont
    have hy_cont : ContinuousOn y (Ici s₀) :=
      hz_cont.sub (continuousOn_const.smul ((hB_cont.mono hsub).clm_apply hz_cont))
    have hp_cont : ContinuousOn p (Ici s₀) := e.continuous.comp_continuousOn hy_cont
    have hW_cont : ContinuousOn W (Ici s₀) :=
      hBH.continuous_lyapunovQuadratic.comp_continuousOn hp_cont
    let R : ℝ → E →L[ℝ] E := fun t ↦ Abar * B t - B t * (Ψinv t * A * Ψ t)
    let W' : ℝ → ℝ := fun t ↦
      2 * BH.lyapunovBilinForm (p t)
        (e (ε • Abar (y t) + ε • D t (z t) + (ε ^ 2) • (R t (z t))))
    have hW_deriv : ∀ t ∈ Ici s₀, HasDerivWithinAt W (W' t) (Ici t) t := fun t ht ↦ by
      have ht0 : t ∈ Ici (0 : ℝ) := hsub ht
      have hIci_sub : Ici t ⊆ Ici s₀ := Ici_subset_Ici.mpr ht
      have hy_d := hasDerivWithinAt_pert_sol_with_residual (hΨinv_cont.mono hsub t ht)
        ((hΨ_deriv t ht0).mono hsub) (fun r hr ↦ hΨ_mul r (hsub hr))
        (fun r hr ↦ hΨinv_mul r (hsub hr)) ((hB_deriv t ht0).mono hsub)
        (hx_deriv t ht) ht
      have hp_d : HasDerivWithinAt p
          (e (ε • Abar (y t) + ε • D t (z t) + (ε ^ 2) • (R t (z t)))) (Ici t) t := by
        simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe, p] using
          (e : E →L[ℝ] H).hasFDerivAt.comp_hasDerivWithinAt t (hy_d.mono hIci_sub)
      exact hBH.hasDerivWithinAt_lyapunovQuadratic_comp hp_d
    have hy_norm : ∀ t ∈ Ici s₀, (1 / 2 : ℝ) * ‖z t‖ ≤ ‖y t‖ ∧ ‖y t‖ ≤ (3 / 2 : ℝ) * ‖z t‖ := by
      intro t ht
      have hBz : ‖ε • B t (z t)‖ ≤ (1 / 2 : ℝ) * ‖z t‖ := by
        rw [norm_smul, Real.norm_of_nonneg hε.1.le]
        calc ε * ‖B t (z t)‖ ≤ ε * (‖B t‖ * ‖z t‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hε.1.le
          _ ≤ ε * (MB * ‖z t‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hB_bdd t (hsub ht)) (norm_nonneg _)) hε.1.le
          _ = (ε * MB) * ‖z t‖ := by ring
          _ ≤ (1 / 2 : ℝ) * ‖z t‖ := mul_le_mul_of_nonneg_right hε_MB (norm_nonneg _)
      exact ⟨by linarith [norm_sub_norm_le (z t) (ε • B t (z t))],
        by linarith [norm_sub_le (z t) (ε • B t (z t))]⟩
    have hW_dec : ∀ t ∈ Ici s₀, W' t ≤ -(ε / 2) * ‖p t‖ ^ 2 := fun t ht ↦ by
      have ht0 : t ∈ Ici (0 : ℝ) := hsub ht
      have hR_bdd : ‖R t‖ ≤ CR := by
        have hM : ‖Ψinv t * A * Ψ t‖ ≤ CM := by
          calc ‖Ψinv t * A * Ψ t‖ ≤ ‖Ψinv t * A‖ * ‖Ψ t‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (‖Ψinv t‖ * ‖A‖) * ‖Ψ t‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
            _ ≤ MΨinv * ‖A‖ * MΨ :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hΨinv_bdd t ht0) (norm_nonneg _))
                  (hΨ_bdd t ht0) (norm_nonneg _) (by positivity)
        calc ‖R t‖ ≤ ‖Abar * B t‖ + ‖B t * (Ψinv t * A * Ψ t)‖ := norm_sub_le _ _
          _ ≤ ‖Abar‖ * ‖B t‖ + ‖B t‖ * ‖Ψinv t * A * Ψ t‖ :=
              add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
                (ContinuousLinearMap.opNorm_comp_le _ _)
          _ ≤ ‖Abar‖ * MB + MB * CM :=
              add_le_add (mul_le_mul_of_nonneg_left (hB_bdd t ht0) (norm_nonneg _))
                (mul_le_mul (hB_bdd t ht0) hM (norm_nonneg _) hMB0)
      have hz_le_p : ‖z t‖ ≤ 2 * C2 * ‖p t‖ := by
        have hy_le : ‖y t‖ ≤ C2 * ‖p t‖ := by
          rw [show y t = (e.symm : H →L[ℝ] E) (p t) by simp [p]]
          exact (e.symm : H →L[ℝ] E).le_opNorm (p t)
        linarith [(hy_norm t ht).1]
      have hD_norm : ‖e (D t (z t))‖ ≤ C1 * η * (2 * C2 * ‖p t‖) := by
        calc ‖e (D t (z t))‖ ≤ C1 * ‖D t (z t)‖ := (e : E →L[ℝ] H).le_opNorm (D t (z t))
          _ ≤ C1 * (‖D t‖ * ‖z t‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hC1.le
          _ ≤ C1 * (η * (2 * C2 * ‖p t‖)) := by gcongr; exact hD_bdd t ht0
          _ = C1 * η * (2 * C2 * ‖p t‖) := by ring
      have hrem_norm : ‖e (R t (z t))‖ ≤ C1 * CR * (2 * C2 * ‖p t‖) := by
        calc ‖e (R t (z t))‖ ≤ C1 * ‖R t (z t)‖ := (e : E →L[ℝ] H).le_opNorm (R t (z t))
          _ ≤ C1 * (‖R t‖ * ‖z t‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hC1.le
          _ ≤ C1 * (CR * (2 * C2 * ‖p t‖)) := by gcongr
          _ = C1 * CR * (2 * C2 * ‖p t‖) := by ring
      have he_Abar : e (Abar (y t)) = BH (p t) := by simp [BH, p]
      have hW'eq : W' t = -(ε * ‖p t‖ ^ 2) +
          2 * ε * BH.lyapunovBilinForm (p t) (e (D t (z t))) +
          2 * ε ^ 2 * BH.lyapunovBilinForm (p t) (e (R t (z t))) := by
        dsimp only [W']
        rw [map_add, map_add, map_smul, map_smul, map_smul, he_Abar,
          hBH.lyapunovBilinForm_add_right, hBH.lyapunovBilinForm_add_right,
          ContinuousLinearMap.lyapunovBilinForm_smul_right,
          ContinuousLinearMap.lyapunovBilinForm_smul_right,
          ContinuousLinearMap.lyapunovBilinForm_smul_right, mul_add, mul_add,
          ← mul_assoc 2 ε, mul_comm 2 ε, mul_assoc ε 2, hBH.two_mul_lyapunovBilinForm_apply]
        ring
      have hpertD : 2 * ε * BH.lyapunovBilinForm (p t) (e (D t (z t))) ≤
          (ε / 4) * ‖p t‖ ^ 2 := by
        have h1 : BH.lyapunovBilinForm (p t) (e (D t (z t))) ≤ c₂' * ‖p t‖ * ‖e (D t (z t))‖ :=
          (le_abs_self _).trans (hbilin _ _)
        have h2 : c₂' * ‖p t‖ * ‖e (D t (z t))‖ ≤ (1 / 8 : ℝ) * ‖p t‖ ^ 2 := by
          calc c₂' * ‖p t‖ * ‖e (D t (z t))‖
              ≤ c₂' * ‖p t‖ * (C1 * η * (2 * C2 * ‖p t‖)) := by gcongr
            _ = (1 / 8 : ℝ) * ‖p t‖ ^ 2 := by
                dsimp [η]; field_simp [hc₂'.ne', hC1.ne', hC2.ne']; ring
        calc 2 * ε * BH.lyapunovBilinForm (p t) (e (D t (z t)))
            ≤ 2 * ε * ((1 / 8 : ℝ) * ‖p t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg (by norm_num) hε.1.le)
          _ = (ε / 4) * ‖p t‖ ^ 2 := by ring
      have hpertR : 2 * ε ^ 2 * BH.lyapunovBilinForm (p t) (e (R t (z t))) ≤
          (ε / 4) * ‖p t‖ ^ 2 := by
        have h1 : BH.lyapunovBilinForm (p t) (e (R t (z t))) ≤ c₂' * ‖p t‖ * ‖e (R t (z t))‖ :=
          (le_abs_self _).trans (hbilin _ _)
        have h2 : c₂' * ‖p t‖ * ‖e (R t (z t))‖ ≤ (Ccomb / 2) * ‖p t‖ ^ 2 := by
          calc c₂' * ‖p t‖ * ‖e (R t (z t))‖
              ≤ c₂' * ‖p t‖ * (C1 * CR * (2 * C2 * ‖p t‖)) := by gcongr
            _ = (Ccomb / 2) * ‖p t‖ ^ 2 := by dsimp [Ccomb]; ring
        calc 2 * ε ^ 2 * BH.lyapunovBilinForm (p t) (e (R t (z t)))
            ≤ 2 * ε ^ 2 * ((Ccomb / 2) * ‖p t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
          _ = ε * (ε * Ccomb) * ‖p t‖ ^ 2 := by ring
          _ ≤ ε * (1 / 4 : ℝ) * ‖p t‖ ^ 2 := by gcongr; exact hε.1.le
          _ = (ε / 4) * ‖p t‖ ^ 2 := by ring
      linarith [hW'eq, hpertD, hpertR]
    have hq := (ODE.quadraticLyapunov_exp_decay hc₁ hc₂ (by linarith [hε.1])
      hW_cont hW_deriv (fun t _ ↦ (hquad (p t)).1) (fun t _ ↦ (hquad (p t)).2) hW_dec hs).2
    have hdiv_eq : (ε / 2) / (2 * c₂) = α * ε := by dsimp [α]; ring
    rw [hdiv_eq] at hq
    have hx_le_z : ‖x s‖ ≤ MΨ * ‖z s‖ := by
      rw [show x s = Ψ s (z s) by
        change x s = (Ψ s * Ψinv s) (x s); rw [hΨ_mul s (hsub hs)]; rfl]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hΨ_bdd s (hsub hs)) (norm_nonneg _))
    have hz_le_p : ‖z s‖ ≤ 2 * C2 * ‖p s‖ := by
      have hy_le : ‖y s‖ ≤ C2 * ‖p s‖ := by
        rw [show y s = (e.symm : H →L[ℝ] E) (p s) by simp [p]]
        exact (e.symm : H →L[ℝ] E).le_opNorm (p s)
      linarith [(hy_norm s hs).1]
    have hp0_le : ‖p s₀‖ ≤ (3 / 2 : ℝ) * C1 * MΨinv * ‖x s₀‖ := by
      have hp0_y : ‖p s₀‖ ≤ C1 * ‖y s₀‖ := (e : E →L[ℝ] H).le_opNorm (y s₀)
      have hy0_z : ‖y s₀‖ ≤ (3 / 2 : ℝ) * ‖z s₀‖ := (hy_norm s₀ le_rfl).2
      have hz0_x : ‖z s₀‖ ≤ MΨinv * ‖x s₀‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hΨinv_bdd s₀ (hsub le_rfl)) (norm_nonneg _))
      calc ‖p s₀‖ ≤ C1 * ‖y s₀‖ := hp0_y
        _ ≤ C1 * ((3 / 2 : ℝ) * ‖z s₀‖) := mul_le_mul_of_nonneg_left hy0_z hC1.le
        _ ≤ C1 * ((3 / 2 : ℝ) * (MΨinv * ‖x s₀‖)) := by gcongr
        _ = (3 / 2 : ℝ) * C1 * MΨinv * ‖x s₀‖ := by ring
    calc ‖x s‖ ≤ MΨ * ‖z s‖ := hx_le_z
      _ ≤ MΨ * (2 * C2 * ‖p s‖) := mul_le_mul_of_nonneg_left hz_le_p hMΨ0
      _ ≤ MΨ * (2 * C2 * (Real.sqrt (c₂ / c₁) * ‖p s₀‖ * Real.exp (-(α * ε) * (s - s₀)))) := by
          gcongr
      _ ≤ MΨ * (2 * C2 * (Real.sqrt (c₂ / c₁) * ((3 / 2 : ℝ) * C1 * MΨinv * ‖x s₀‖) *
            Real.exp (-(α * ε) * (s - s₀)))) := by gcongr
      _ = (3 * MΨ * MΨinv * Real.sqrt (c₂ / c₁) * C2 * C1) *
            Real.exp (-α * ε * (s - s₀)) * ‖x s₀‖ := by
          rw [show -(α * ε) * (s - s₀) = -α * ε * (s - s₀) by ring]; ring
      _ ≤ K * Real.exp (-α * ε * (s - s₀)) * ‖x s₀‖ := by
          gcongr; exact le_max_right _ _

/-- **Linear ODE averaging (exponential stability transfer)**:
Under uniform bounds on `Ψ`, `Ψinv`, and the fluctuation primitive `B` with
`B'(s) = Ψinv s * A * Ψ s - Abar` on `[0, ∞)`, if `E` is finite-dimensional and `Abar` is Hurwitz
stable, then there exist `ε₀ > 0`, `K ≥ 1`, and `α > 0` such that every forward solution of
`x'(s) = (ε A + V s) (x s)` on `[s₀, ∞)` (`s₀ ≥ 0`, `0 < ε < ε₀`) satisfies uniform exponential
decay `‖x s‖ ≤ K * Real.exp (-α * ε * (s - s₀)) * ‖x s₀‖`. -/
theorem exists_eps_expDecay_of_isHurwitzStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A Abar : E →L[ℝ] E} {V Ψ Ψinv B : ℝ → E →L[ℝ] E}
    {MΨ MΨinv MB : ℝ} (hΨinv_cont : ContinuousOn Ψinv (Ici 0))
    (hΨ_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Ψ (V s * Ψ s) (Ici 0) s)
    (hΨ_mul : ∀ s ∈ Ici (0 : ℝ), Ψ s * Ψinv s = 1)
    (hΨinv_mul : ∀ s ∈ Ici (0 : ℝ), Ψinv s * Ψ s = 1)
    (hΨ_bdd : ∀ s ∈ Ici (0 : ℝ), ‖Ψ s‖ ≤ MΨ)
    (hΨinv_bdd : ∀ s ∈ Ici (0 : ℝ), ‖Ψinv s‖ ≤ MΨinv)
    (hB_cont : ContinuousOn B (Ici 0))
    (hB_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt B (Ψinv s * A * Ψ s - Abar) (Ici 0) s)
    (hB_bdd : ∀ s ∈ Ici (0 : ℝ), ‖B s‖ ≤ MB) (hAbar : Abar.IsHurwitzStable) :
    ∃ ε₀ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s₀ ≥ (0 : ℝ), ∀ x : ℝ → E,
        ContinuousOn x (Ici s₀) →
        (∀ s ∈ Ici s₀, HasDerivWithinAt x ((ε • A + V s) (x s)) (Ici s₀) s) →
        ∀ s ≥ s₀, ‖x s‖ ≤ K * Real.exp (-α * ε * (s - s₀)) * ‖x s₀‖ :=
  exists_eps_expDecay_of_isHurwitzStable_with_residual hΨinv_cont hΨ_deriv hΨ_mul hΨinv_mul
    hΨ_bdd hΨinv_bdd hAbar fun η hη ↦
      ⟨B, fun _ ↦ 0, MB, hB_cont, fun s hs ↦ by simpa only [sub_zero] using hB_deriv s hs,
        hB_bdd, fun _ _ ↦ by simpa using hη.le⟩

/-- Rescaling fast-timescale exponential decay (`x'(s) = (ε A + V s) x`) back to original time
`t = ε s` (`x'(t) = (A + ε⁻¹ V(t / ε)) x`) yields an `ε`-independent decay rate `α > 0`. -/
theorem exists_eps_expDecay_rescaled_of_slow_decay {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : E →L[ℝ] E} {V : ℝ → E →L[ℝ] E} {ε₀ K α : ℝ}
    (hdec : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s₀ ≥ (0 : ℝ), ∀ x : ℝ → E,
      ContinuousOn x (Ici s₀) →
      (∀ s ∈ Ici s₀, HasDerivWithinAt x ((ε • A + V s) (x s)) (Ici s₀) s) →
      ∀ s ≥ s₀, ‖x s‖ ≤ K * Real.exp (-α * ε * (s - s₀)) * ‖x s₀‖) :
    ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t₀ ≥ (0 : ℝ), ∀ x : ℝ → E,
      ContinuousOn x (Ici t₀) →
      (∀ t ∈ Ici t₀, HasDerivWithinAt x ((A + ε⁻¹ • V (t / ε)) (x t)) (Ici t₀) t) →
      ∀ t ≥ t₀, ‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖ := by
  intro ε hε t₀ ht₀ x hx_cont hx_deriv t ht
  let s₀ : ℝ := t₀ / ε
  have hs₀ : 0 ≤ s₀ := div_nonneg ht₀ hε.1.le
  let y : ℝ → E := fun s ↦ x (ε * s)
  have hmaps : MapsTo (fun s : ℝ ↦ ε * s) (Ici s₀) (Ici t₀) := fun s hs ↦ by
    have : ε * s₀ ≤ ε * s := mul_le_mul_of_nonneg_left hs hε.1.le
    simpa only [s₀, mul_div_cancel₀ t₀ hε.1.ne', mem_Ici] using this
  have hy_cont : ContinuousOn y (Ici s₀) :=
    hx_cont.comp (continuous_const.mul continuous_id).continuousOn hmaps
  have hy_deriv : ∀ s ∈ Ici s₀, HasDerivWithinAt y ((ε • A + V s) (y s)) (Ici s₀) s := by
    intro s hs
    have hxt := hx_deriv (ε * s) (hmaps hs)
    have hmul_d : HasDerivWithinAt (fun r : ℝ ↦ ε * r) ε (Ici s₀) s := by
      simpa using ((hasDerivAt_id s).const_mul ε).hasDerivWithinAt
    have hcomp : HasDerivWithinAt y (ε • ((A + ε⁻¹ • V ((ε * s) / ε)) (x (ε * s)))) (Ici s₀) s :=
      hxt.scomp s hmul_d hmaps
    refine hcomp.congr_deriv ?_
    rw [mul_div_cancel_left₀ s hε.1.ne']
    simp only [y, add_apply, smul_apply, smul_add, smul_smul, mul_inv_cancel₀ hε.1.ne', one_smul]
  have hs_ge : s₀ ≤ t / ε := div_le_div_of_nonneg_right ht hε.1.le
  have hbound := hdec ε hε s₀ hs₀ y hy_cont hy_deriv (t / ε) hs_ge
  have hy_t : y (t / ε) = x t := by simp [y, mul_div_cancel₀ t hε.1.ne']
  have hy_s₀ : y s₀ = x t₀ := by simp [y, s₀, mul_div_cancel₀ t₀ hε.1.ne']
  have hrate : -α * ε * (t / ε - s₀) = -α * (t - t₀) := by
    dsimp [s₀]; field_simp [hε.1.ne']
  simpa only [hy_t, hy_s₀, hrate] using hbound

/-- **Original-timescale vibrational stabilization**:
Under the hypotheses of `ODE.exists_eps_expDecay_of_isHurwitzStable`, for all `ε ∈ (0, ε₀)`, all
`t₀ ≥ 0`, and every forward solution `x` of `x'(t) = (A + ε⁻¹ • V (t / ε)) (x t)` on `[t₀, ∞)`,
`‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖` with `ε`-independent rate `α > 0`. -/
theorem exists_eps_expDecay_rescaled_of_isHurwitzStable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A Abar : E →L[ℝ] E}
    {V Ψ Ψinv B : ℝ → E →L[ℝ] E} {MΨ MΨinv MB : ℝ}
    (hΨinv_cont : ContinuousOn Ψinv (Ici 0))
    (hΨ_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt Ψ (V s * Ψ s) (Ici 0) s)
    (hΨ_mul : ∀ s ∈ Ici (0 : ℝ), Ψ s * Ψinv s = 1)
    (hΨinv_mul : ∀ s ∈ Ici (0 : ℝ), Ψinv s * Ψ s = 1)
    (hΨ_bdd : ∀ s ∈ Ici (0 : ℝ), ‖Ψ s‖ ≤ MΨ)
    (hΨinv_bdd : ∀ s ∈ Ici (0 : ℝ), ‖Ψinv s‖ ≤ MΨinv)
    (hB_cont : ContinuousOn B (Ici 0))
    (hB_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt B (Ψinv s * A * Ψ s - Abar) (Ici 0) s)
    (hB_bdd : ∀ s ∈ Ici (0 : ℝ), ‖B s‖ ≤ MB) (hAbar : Abar.IsHurwitzStable) :
    ∃ ε₀ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t₀ ≥ (0 : ℝ), ∀ x : ℝ → E,
        ContinuousOn x (Ici t₀) →
        (∀ t ∈ Ici t₀, HasDerivWithinAt x ((A + ε⁻¹ • V (t / ε)) (x t)) (Ici t₀) t) →
        ∀ t ≥ t₀, ‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖ := by
  obtain ⟨ε₀, hε₀, K, hK, α, hα, hdec⟩ :=
    exists_eps_expDecay_of_isHurwitzStable hΨinv_cont hΨ_deriv hΨ_mul hΨinv_mul
      hΨ_bdd hΨinv_bdd hB_cont hB_deriv hB_bdd hAbar
  exact ⟨ε₀, hε₀, K, hK, α, hα, exists_eps_expDecay_rescaled_of_slow_decay hdec⟩

end LinearAveraging

end ODE

/-! ### 3. Matrix Averaging Specializations -/

namespace Matrix

section MatrixAveraging

variable {ι : Type*} [Fintype ι]

/-- Continuous linear map `(ι → ℝ) →L[ℝ] (ι → ℝ)` induced by left multiplication by `M`. -/
noncomputable def toMulVecCLM (M : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap M.mulVecLin

/-- Definitional unfolding of `Matrix.toMulVecCLM`. -/
theorem toMulVecCLM_def (M : Matrix ι ι ℝ) :
    M.toMulVecCLM = LinearMap.toContinuousLinearMap M.mulVecLin := rfl

@[simp, grind =]
theorem toMulVecCLM_apply (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    M.toMulVecCLM v = M *ᵥ v := rfl

@[simp]
theorem toMulVecCLM_one [DecidableEq ι] : (1 : Matrix ι ι ℝ).toMulVecCLM = 1 := by
  ext v i; simp [toMulVecCLM]

@[simp]
theorem toMulVecCLM_zero : (0 : Matrix ι ι ℝ).toMulVecCLM = 0 := by
  ext v i; simp [toMulVecCLM]

@[simp]
theorem toMulVecCLM_add (M N : Matrix ι ι ℝ) :
    (M + N).toMulVecCLM = M.toMulVecCLM + N.toMulVecCLM := by
  ext v i; simp [toMulVecCLM]

@[simp]
theorem toMulVecCLM_sub (M N : Matrix ι ι ℝ) :
    (M - N).toMulVecCLM = M.toMulVecCLM - N.toMulVecCLM := by
  ext v i; simp [toMulVecCLM]

@[simp]
theorem toMulVecCLM_smul (c : ℝ) (M : Matrix ι ι ℝ) :
    (c • M).toMulVecCLM = c • M.toMulVecCLM := by
  ext v i; simp [toMulVecCLM]

@[simp]
theorem toMulVecCLM_mul (M N : Matrix ι ι ℝ) :
    (M * N).toMulVecCLM = M.toMulVecCLM * N.toMulVecCLM := by
  ext v i
  change ((M * N) *ᵥ v) i = (M *ᵥ (N *ᵥ v)) i
  rw [Matrix.mulVec_mulVec]

private noncomputable def toMulVecCLMLin :
    Matrix ι ι ℝ →L[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.toMulVecCLM
      map_add' := Matrix.toMulVecCLM_add
      map_smul' := fun c M ↦ Matrix.toMulVecCLM_smul c M }

/-- The map `M ↦ M.toMulVecCLM` from finite real matrices to continuous linear operators is
continuous. -/
theorem continuous_toMulVecCLM :
    Continuous (fun M : Matrix ι ι ℝ ↦ M.toMulVecCLM) :=
  (toMulVecCLMLin (ι := ι)).continuous

/-- Entrywise bound `|M i j| ≤ C` implies operator norm bound `‖M.toMulVecCLM‖ ≤ card ι * C`. -/
theorem opNorm_toMulVecCLM_le (M : Matrix ι ι ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ i j, |M i j| ≤ C) : ‖M.toMulVecCLM‖ ≤ (Fintype.card ι : ℝ) * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [toMulVecCLM_apply, Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  calc |∑ j : ι, M i j * v j| ≤ ∑ j : ι, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι, |M i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ _j : ι, C * ‖v‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul (hM i j) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
          (abs_nonneg _) hC
    _ = (Fintype.card ι : ℝ) * C * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Entrywise `HasDerivWithinAt` on a matrix path lifts to `HasDerivWithinAt` of
`r ↦ (B r).toMulVecCLM`. -/
theorem hasDerivWithinAt_toMulVecCLM_of_entries {B M : ℝ → Matrix ι ι ℝ}
    {s : Set ℝ} {t : ℝ}
    (hBM : ∀ i j, HasDerivWithinAt (fun r ↦ B r i j) (M t i j) s t) :
    HasDerivWithinAt (fun r ↦ (B r).toMulVecCLM) (M t).toMulVecCLM s t := by
  classical
  have hdecomp : ∀ N : Matrix ι ι ℝ,
      N.toMulVecCLM = ∑ i : ι, ∑ j : ι, N i j • (Matrix.single i j (1 : ℝ)).toMulVecCLM := by
    intro N
    ext v k
    simp only [toMulVecCLM_apply, sum_apply, smul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [hik]) (by simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsingle : (∑ x : ι, Matrix.single k j (1 : ℝ) k x * v x) = v j := by
      rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj.symm]) (by simp)]
      simp
    rw [hsingle]
  have hsum : HasDerivWithinAt
      (fun r ↦ ∑ i : ι, ∑ j : ι, B r i j • (Matrix.single i j (1 : ℝ)).toMulVecCLM)
      (∑ i : ι, ∑ j : ι, M t i j • (Matrix.single i j (1 : ℝ)).toMulVecCLM) s t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (hBM i j).smul_const (Matrix.single i j (1 : ℝ)).toMulVecCLM
  simpa only [← hdecomp] using hsum

/-- **Matrix finite-horizon `O(ε)` averaging theorem**:
Matrix-entry specialization of `ODE.exists_norm_inv_apply_sub_le_mul_eps`. -/
theorem exists_norm_inv_mulVec_sub_le_mul_eps [DecidableEq ι] {A Abar : Matrix ι ι ℝ}
    {V Ψ Ψinv B : ℝ → Matrix ι ι ℝ} {MΨ MΨinv MB : ℝ}
    (hΨinv_cont : ContinuousOn Ψinv (Ici 0))
    (hΨ_deriv : ∀ s ∈ Ici (0 : ℝ), ∀ i j,
      HasDerivWithinAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) (Ici 0) s)
    (hΨ_mul : ∀ s ∈ Ici (0 : ℝ), Ψ s * Ψinv s = 1)
    (hΨinv_mul : ∀ s ∈ Ici (0 : ℝ), Ψinv s * Ψ s = 1)
    (hΨ_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψ s i j| ≤ MΨ)
    (hΨinv_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψinv s i j| ≤ MΨinv)
    (hB_cont : ContinuousOn B (Ici 0))
    (hB_deriv : ∀ s ∈ Ici (0 : ℝ), ∀ i j,
      HasDerivWithinAt (fun r ↦ B r i j) ((Ψinv s * A * Ψ s - Abar) i j) (Ici 0) s)
    (hB_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |B s i j| ≤ MB) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ x xbar : ℝ → ι → ℝ,
      ContinuousOn x (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt x ((ε • A + V s) *ᵥ x s) (Ici 0) s) →
      ContinuousOn xbar (Ici 0) →
      (∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt xbar ((ε • Abar) *ᵥ xbar s) (Ici 0) s) →
      Ψinv 0 *ᵥ x 0 = xbar 0 →
      ∀ s ∈ Icc (0 : ℝ) (T / ε), ‖Ψinv s *ᵥ x s - xbar s‖ ≤ C * ε * ‖xbar 0‖ := by
  have hMΨ0 : 0 ≤ max MΨ 0 := le_max_right _ _
  have hMΨinv0 : 0 ≤ max MΨinv 0 := le_max_right _ _
  have hMB0 : 0 ≤ max MB 0 := le_max_right _ _
  obtain ⟨C, hC, havg⟩ := ODE.exists_norm_inv_apply_sub_le_mul_eps
    (A := A.toMulVecCLM) (Abar := Abar.toMulVecCLM)
    (V := fun s ↦ (V s).toMulVecCLM) (Ψ := fun s ↦ (Ψ s).toMulVecCLM)
    (Ψinv := fun s ↦ (Ψinv s).toMulVecCLM) (B := fun s ↦ (B s).toMulVecCLM)
    (MΨ := (Fintype.card ι : ℝ) * max MΨ 0)
    (MΨinv := (Fintype.card ι : ℝ) * max MΨinv 0)
    (MB := (Fintype.card ι : ℝ) * max MB 0)
    (continuous_toMulVecCLM.comp_continuousOn hΨinv_cont)
    (fun s hs ↦ by
      simpa only [toMulVecCLM_mul] using
        hasDerivWithinAt_toMulVecCLM_of_entries (M := fun r ↦ V r * Ψ r) (hΨ_deriv s hs))
    (fun s hs ↦ by rw [← toMulVecCLM_mul, hΨ_mul s hs, toMulVecCLM_one])
    (fun s hs ↦ by rw [← toMulVecCLM_mul, hΨinv_mul s hs, toMulVecCLM_one])
    (fun s hs ↦ opNorm_toMulVecCLM_le (Ψ s) hMΨ0 fun i j ↦
      (hΨ_bdd s hs i j).trans (le_max_left _ _))
    (fun s hs ↦ opNorm_toMulVecCLM_le (Ψinv s) hMΨinv0 fun i j ↦
      (hΨinv_bdd s hs i j).trans (le_max_left _ _))
    (continuous_toMulVecCLM.comp_continuousOn hB_cont)
    (fun s hs ↦ by
      simpa only [toMulVecCLM_sub, toMulVecCLM_mul] using
        hasDerivWithinAt_toMulVecCLM_of_entries (M := fun r ↦ Ψinv r * A * Ψ r - Abar)
          (hB_deriv s hs))
    (fun s hs ↦ opNorm_toMulVecCLM_le (B s) hMB0 fun i j ↦
      (hB_bdd s hs i j).trans (le_max_left _ _))
    hT
  refine ⟨C, hC, fun ε hε x xbar hx_cont hx_deriv hxbar_cont hxbar_deriv hinit s hs ↦ ?_⟩
  refine havg ε hε x xbar hx_cont (fun r hr ↦ ?_) hxbar_cont (fun r hr ↦ ?_) hinit s hs
  · convert hx_deriv r hr using 1
    simp [Matrix.add_mulVec, Matrix.smul_mulVec]
  · convert hxbar_deriv r hr using 1
    simp [Matrix.smul_mulVec]

/-- **Matrix original-timescale vibrational stabilization**:
If `Abar` is Hurwitz stable and `Ψ`, `Ψinv`, and the fluctuation primitive `B` with
`B'(s) = Ψinv s * A * Ψ s - Abar` are uniformly bounded entrywise on `[0, ∞)`, then there exist
`ε₀ > 0`, `K ≥ 1`, `α > 0` such that every forward solution of
`x'(t) = (A + ε⁻¹ • V (t / ε)) *ᵥ x t` decays uniformly exponentially for all `0 < ε < ε₀`. -/
theorem exists_eps_expDecay_rescaled_of_isHurwitzStable [DecidableEq ι] {A Abar : Matrix ι ι ℝ}
    {V Ψ Ψinv B : ℝ → Matrix ι ι ℝ} {MΨ MΨinv MB : ℝ}
    (hΨinv_cont : ContinuousOn Ψinv (Ici 0))
    (hΨ_deriv : ∀ s ∈ Ici (0 : ℝ), ∀ i j,
      HasDerivWithinAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) (Ici 0) s)
    (hΨ_mul : ∀ s ∈ Ici (0 : ℝ), Ψ s * Ψinv s = 1)
    (hΨinv_mul : ∀ s ∈ Ici (0 : ℝ), Ψinv s * Ψ s = 1)
    (hΨ_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψ s i j| ≤ MΨ)
    (hΨinv_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |Ψinv s i j| ≤ MΨinv)
    (hB_cont : ContinuousOn B (Ici 0))
    (hB_deriv : ∀ s ∈ Ici (0 : ℝ), ∀ i j,
      HasDerivWithinAt (fun r ↦ B r i j) ((Ψinv s * A * Ψ s - Abar) i j) (Ici 0) s)
    (hB_bdd : ∀ s ∈ Ici (0 : ℝ), ∀ i j, |B s i j| ≤ MB) (hAbar : Abar.IsHurwitzStable) :
    ∃ ε₀ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t₀ ≥ (0 : ℝ), ∀ x : ℝ → ι → ℝ,
        ContinuousOn x (Ici t₀) →
        (∀ t ∈ Ici t₀, HasDerivWithinAt x ((A + ε⁻¹ • V (t / ε)) *ᵥ x t) (Ici t₀) t) →
        ∀ t ≥ t₀, ‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖ := by
  have hMΨ0 : 0 ≤ max MΨ 0 := le_max_right _ _
  have hMΨinv0 : 0 ≤ max MΨinv 0 := le_max_right _ _
  have hMB0 : 0 ≤ max MB 0 := le_max_right _ _
  have hAbar_clm : Abar.toMulVecCLM.IsHurwitzStable :=
    (isHurwitzStable_toContinuousLinearMap_mulVecLin_iff Abar).mpr hAbar
  obtain ⟨ε₀, hε₀, K, hK, α, hα, hdec⟩ := ODE.exists_eps_expDecay_rescaled_of_isHurwitzStable
    (A := A.toMulVecCLM) (Abar := Abar.toMulVecCLM)
    (V := fun s ↦ (V s).toMulVecCLM) (Ψ := fun s ↦ (Ψ s).toMulVecCLM)
    (Ψinv := fun s ↦ (Ψinv s).toMulVecCLM) (B := fun s ↦ (B s).toMulVecCLM)
    (MΨ := (Fintype.card ι : ℝ) * max MΨ 0)
    (MΨinv := (Fintype.card ι : ℝ) * max MΨinv 0)
    (MB := (Fintype.card ι : ℝ) * max MB 0)
    (continuous_toMulVecCLM.comp_continuousOn hΨinv_cont)
    (fun s hs ↦ by
      simpa only [toMulVecCLM_mul] using
        hasDerivWithinAt_toMulVecCLM_of_entries (M := fun r ↦ V r * Ψ r) (hΨ_deriv s hs))
    (fun s hs ↦ by rw [← toMulVecCLM_mul, hΨ_mul s hs, toMulVecCLM_one])
    (fun s hs ↦ by rw [← toMulVecCLM_mul, hΨinv_mul s hs, toMulVecCLM_one])
    (fun s hs ↦ opNorm_toMulVecCLM_le (Ψ s) hMΨ0 fun i j ↦
      (hΨ_bdd s hs i j).trans (le_max_left _ _))
    (fun s hs ↦ opNorm_toMulVecCLM_le (Ψinv s) hMΨinv0 fun i j ↦
      (hΨinv_bdd s hs i j).trans (le_max_left _ _))
    (continuous_toMulVecCLM.comp_continuousOn hB_cont)
    (fun s hs ↦ by
      simpa only [toMulVecCLM_sub, toMulVecCLM_mul] using
        hasDerivWithinAt_toMulVecCLM_of_entries (M := fun r ↦ Ψinv r * A * Ψ r - Abar)
          (hB_deriv s hs))
    (fun s hs ↦ opNorm_toMulVecCLM_le (B s) hMB0 fun i j ↦
      (hB_bdd s hs i j).trans (le_max_left _ _))
    hAbar_clm
  refine ⟨ε₀, hε₀, K, hK, α, hα, fun ε hε t₀ ht₀ x hx_cont hx_deriv t ht ↦ ?_⟩
  refine hdec ε hε t₀ ht₀ x hx_cont (fun r hr ↦ ?_) t ht
  convert hx_deriv r hr using 1
  simp [Matrix.add_mulVec, Matrix.smul_mulVec]

end MatrixAveraging

/-! ### 4. Triangular and Acyclic-Digraph Hurwitz Criteria -/

section TriangularHurwitz

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- An upper-triangular real matrix with strictly negative diagonal entries is Hurwitz stable. -/
theorem isHurwitzStable_of_isUpperTriangular {M : Matrix ι ι ℝ}
    (htri : M.IsUpperTriangular) (hdiag : ∀ i, M i i < 0) : M.IsHurwitzStable := by
  rw [isHurwitzStable_iff]
  intro z hz
  rw [Matrix.charpoly_of_isUpperTriangular M htri, map_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, -, hi⟩ := hz
  have hzi : z = (M i i : ℂ) := by
    simpa only [map_sub, aeval_X, aeval_C, Complex.coe_algebraMap, sub_eq_zero] using hi
  simpa only [hzi, Complex.ofReal_re] using hdiag i

/-- A lower-triangular real matrix with strictly negative diagonal entries is Hurwitz stable. -/
theorem isHurwitzStable_of_isLowerTriangular {M : Matrix ι ι ℝ}
    (htri : M.IsLowerTriangular) (hdiag : ∀ i, M i i < 0) : M.IsHurwitzStable := by
  rw [← isHurwitzStable_transpose_iff]
  exact isHurwitzStable_of_isUpperTriangular htri.transpose (fun i ↦ by simpa using hdiag i)

end TriangularHurwitz

end Matrix

namespace Digraph

/-- **Acyclic-digraph Hurwitz stability theorem**: if every diagonal entry of `A : Matrix V V ℝ`
is strictly negative and the off-diagonal interconnection digraph `{ (j, i) | j ≠ i ∧ A i j ≠ 0 }`
is acyclic, then `A` is Hurwitz stable. -/
theorem isHurwitzStable_of_isAcyclic_of_diag_neg {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ}
    (hacyc : (⟨fun j i : V ↦ j ≠ i ∧ A i j ≠ 0⟩ : Digraph V).IsAcyclic)
    (hdiag : ∀ i, A i i < 0) : A.IsHurwitzStable := by
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp hacyc
  rw [← Matrix.isHurwitzStable_reindex_iff σ A, ← Matrix.isHurwitzStable_transpose_iff]
  refine Matrix.isHurwitzStable_of_isUpperTriangular ?_ (fun i ↦ by simpa using hdiag (σ.symm i))
  intro i j hij
  change j < i at hij
  by_contra hne
  have hij_ne : σ.symm i ≠ σ.symm j := fun h ↦ hij.ne' (σ.symm.injective h)
  have harc : (⟨fun u v : V ↦ u ≠ v ∧ A v u ≠ 0⟩ : Digraph V).Adj (σ.symm i) (σ.symm j) :=
    ⟨hij_ne, by simpa using hne⟩
  have hlt := hσ harc
  simp only [Equiv.apply_symm_apply] at hlt
  exact hij.not_gt hlt

end Digraph

/-! ### 5. Nontrivial Vibrational Stabilization and Coordinate Witnesses -/

namespace ODE

private lemma hasDerivWithinAt_fin_two_of_entries {f : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {f' : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : ∀ s, HasDerivAt (fun r ↦ f r 0 0) (f' s 0 0) s)
    (h01 : ∀ s, HasDerivAt (fun r ↦ f r 0 1) (f' s 0 1) s)
    (h10 : ∀ s, HasDerivAt (fun r ↦ f r 1 0) (f' s 1 0) s)
    (h11 : ∀ s, HasDerivAt (fun r ↦ f r 1 1) (f' s 1 1) s) :
    ∀ s ∈ Ici (0 : ℝ), ∀ i j, HasDerivWithinAt (fun r ↦ f r i j) (f' s i j) (Ici 0) s := by
  intro s _ i j
  fin_cases i <;> fin_cases j
  · exact (h00 s).hasDerivWithinAt
  · exact (h01 s).hasDerivWithinAt
  · exact (h10 s).hasDerivWithinAt
  · exact (h11 s).hasDerivWithinAt

/-- **Positive vibrational stabilization witness (`Fin 2 × Fin 2`)**: the unstable matrix
`A = [[1, 1], [1, -3]]` (`¬ A.IsHurwitzStable`) is exponentially stabilized for all sufficiently
small `ε > 0` by `V(s) = [[0, 0], [4 sin s, 0]]`, whose averaged matrix is
`Abar = [[1, 1], [-7, -3]]`. -/
theorem exists_fin_two_vibrational_stabilization_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -3]]
    let Abar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-7, -3]]
    let V : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![0, 0], ![4 * Real.sin s, 0]]
    ¬ A.IsHurwitzStable ∧ Abar.IsHurwitzStable ∧
      ∃ ε₀ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ t₀ ≥ (0 : ℝ), ∀ x : ℝ → Fin 2 → ℝ,
          ContinuousOn x (Ici t₀) →
          (∀ t ∈ Ici t₀, HasDerivWithinAt x ((A + ε⁻¹ • V (t / ε)) *ᵥ x t) (Ici t₀) t) →
          ∀ t ≥ t₀, ‖x t‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖x t₀‖ := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -3]]
  set Abar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-7, -3]]
  set V : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![0, 0], ![4 * Real.sin s, 0]]
  have hnot : ¬ A.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.det_fin_two]
    simp [A]; norm_num
  have hbar : Abar.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp [Abar]; norm_num
  refine ⟨hnot, hbar, ?_⟩
  let Ψ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![1, 0], ![-4 * Real.cos s, 1]]
  let Ψinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![1, 0], ![4 * Real.cos s, 1]]
  let B : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦
    Matrix.of ![![-4 * Real.sin s, 0], ![16 * Real.sin s - 4 * Real.sin (2 * s), 4 * Real.sin s]]
  have hΨinv_cont : Continuous Ψinv := continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const.mul Real.continuous_cos
    · exact continuous_const
  have hB_cont : Continuous B := continuous_matrix fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact continuous_const.mul Real.continuous_sin
    · exact continuous_const
    · exact (continuous_const.mul Real.continuous_sin).sub
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    · exact continuous_const.mul Real.continuous_sin
  have hΨ_mul : ∀ s ∈ Ici (0 : ℝ), Ψ s * Ψinv s = 1 := fun s _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ, Ψinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hΨinv_mul : ∀ s ∈ Ici (0 : ℝ), Ψinv s * Ψ s = 1 := fun s _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ, Ψinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hΨ_deriv : ∀ s ∈ Ici (0 : ℝ), ∀ i j,
      HasDerivWithinAt (fun r ↦ Ψ r i j) ((V s * Ψ s) i j) (Ici 0) s :=
    hasDerivWithinAt_fin_two_of_entries (f := Ψ) (f' := fun s ↦ V s * Ψ s)
      (fun s ↦ by simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s 1)
      (fun s ↦ by simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s 0)
      (fun s ↦ by
        simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_two] using
          (Real.hasDerivAt_cos s).const_mul (-4))
      (fun s ↦ by simpa [Ψ, V, Matrix.mul_apply, Fin.sum_univ_two] using hasDerivAt_const s 1)
  have hB_deriv : ∀ s ∈ Ici (0 : ℝ), ∀ i j,
      HasDerivWithinAt (fun r ↦ B r i j) ((Ψinv s * A * Ψ s - Abar) i j) (Ici 0) s :=
    hasDerivWithinAt_fin_two_of_entries (f := B) (f' := fun s ↦ Ψinv s * A * Ψ s - Abar)
      (fun s ↦ by
        have h : (Ψinv s * A * Ψ s - Abar) 0 0 = -4 * Real.cos s := by
          dsimp only [Ψinv, A, Ψ, Abar]
          simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [h]
        simpa [B] using (Real.hasDerivAt_sin s).const_mul (-4))
      (fun s ↦ by
        have h : (Ψinv s * A * Ψ s - Abar) 0 1 = 0 := by
          dsimp only [Ψinv, A, Ψ, Abar]
          simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [h]
        simpa [B] using hasDerivAt_const s 0)
      (fun s ↦ by
        have h : (Ψinv s * A * Ψ s - Abar) 1 0 = 16 * Real.cos s - 8 * Real.cos (2 * s) := by
          dsimp only [Ψinv, A, Ψ, Abar]
          simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [Real.cos_two_mul]
          ring
        rw [h]
        have h2s : HasDerivAt (fun r : ℝ ↦ 4 * Real.sin (2 * r)) (8 * Real.cos (2 * s)) s := by
          have harg : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
            simpa using (hasDerivAt_id s).const_mul 2
          have := ((Real.hasDerivAt_sin (2 * s)).comp s harg).const_mul 4
          exact this.congr_deriv (by ring)
        simpa [B] using (((Real.hasDerivAt_sin s).const_mul 16).fun_sub h2s))
      (fun s ↦ by
        have h : (Ψinv s * A * Ψ s - Abar) 1 1 = 4 * Real.cos s := by
          dsimp only [Ψinv, A, Ψ, Abar]
          simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
            Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [h]
        simpa [B] using (Real.hasDerivAt_sin s).const_mul 4)
  obtain ⟨ε₀, hε₀, K, hK, α, hα, hdec⟩ := Matrix.exists_eps_expDecay_rescaled_of_isHurwitzStable
    (A := A) (Abar := Abar) (V := V) (Ψ := Ψ) (Ψinv := Ψinv) (B := B)
    (MΨ := 4) (MΨinv := 4) (MB := 20)
    hΨinv_cont.continuousOn hΨ_deriv hΨ_mul hΨinv_mul
    (fun s _ i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Ψ]
      linarith [Real.abs_cos_le_one s, abs_nonneg (Real.cos s)])
    (fun s _ i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Ψinv]
      linarith [Real.abs_cos_le_one s, abs_nonneg (Real.cos s)])
    hB_cont.continuousOn hB_deriv
    (fun s _ i j ↦ by
      fin_cases i <;> fin_cases j
      · change |(-4) * Real.sin s| ≤ 20
        rw [abs_mul]; norm_num; linarith [Real.abs_sin_le_one s]
      · change |(0 : ℝ)| ≤ 20; norm_num
      · change |16 * Real.sin s - 4 * Real.sin (2 * s)| ≤ 20
        calc |16 * Real.sin s - 4 * Real.sin (2 * s)|
            ≤ |16 * Real.sin s| + |4 * Real.sin (2 * s)| := abs_sub _ _
          _ ≤ 16 * 1 + 4 * 1 := by
              rw [abs_mul, abs_mul]; norm_num
              linarith [Real.abs_sin_le_one s, Real.abs_sin_le_one (2 * s)]
          _ = 20 := by norm_num
      · change |4 * Real.sin s| ≤ 20
        rw [abs_mul]; norm_num; linarith [Real.abs_sin_le_one s])
    hbar
  exact ⟨ε₀, hε₀, K, hK, α, hα, hdec⟩

/-- **Coordinate-transformation necessity witness (`Fin 2 × Fin 2`)**: for `A = -1` and
`V(s) = [[0, 0], [2 sin s, 0]]`, the fundamental matrix `Ψ(s) = [[1, 0], [-2 cos s, 1]]` satisfies
`Ψ⁻¹(s) A Ψ(s) = -1 = Abar`. Thus `Ψ⁻¹(s) *ᵥ x(s)` agrees identically with the averaged solution
`xbar_match(s)` starting from `Ψ⁻¹(0) *ᵥ x(0) = ![1, 2]`, whereas the un-transformed solutions with
`x(0) = xbar(0) = ![1, 0]` satisfy `x(π) - xbar(π) → ![0, 4]` as `ε → 0⁺`. -/
theorem exists_fin_two_coordinate_transform_necessity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let V : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![0, 0], ![2 * Real.sin s, 0]]
    let Ψinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![1, 0], ![2 * Real.cos s, 1]]
    let x : ℝ → ℝ → Fin 2 → ℝ :=
      fun ε s ↦ Real.exp (-ε * s) • ![1, 2 - 2 * Real.cos s]
    let xbar : ℝ → ℝ → Fin 2 → ℝ := fun ε s ↦ Real.exp (-ε * s) • ![1, 0]
    let xbarMatch : ℝ → ℝ → Fin 2 → ℝ := fun ε s ↦ Real.exp (-ε * s) • ![1, 2]
    (∀ ε s, HasDerivAt (x ε) ((ε • A + V s) *ᵥ x ε s) s) ∧
      (∀ ε s, HasDerivAt (xbar ε) ((ε • A) *ᵥ xbar ε s) s) ∧
      (∀ ε s, HasDerivAt (xbarMatch ε) ((ε • A) *ᵥ xbarMatch ε s) s) ∧
      (∀ ε, x ε 0 = ![1, 0] ∧ xbar ε 0 = ![1, 0] ∧ Ψinv 0 *ᵥ x ε 0 = xbarMatch ε 0) ∧
      Tendsto (fun ε ↦ x ε Real.pi - xbar ε Real.pi) (𝓝[>] 0) (𝓝 ![0, 4]) ∧
      (∀ ε s, Ψinv s *ᵥ x ε s - xbarMatch ε s = 0) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := -1
  set V : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![0, 0], ![2 * Real.sin s, 0]]
  set Ψinv : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ Matrix.of ![![1, 0], ![2 * Real.cos s, 1]]
  let x : ℝ → ℝ → Fin 2 → ℝ := fun ε s ↦ Real.exp (-ε * s) • ![1, 2 - 2 * Real.cos s]
  let xbar : ℝ → ℝ → Fin 2 → ℝ := fun ε s ↦ Real.exp (-ε * s) • ![1, 0]
  let xbarMatch : ℝ → ℝ → Fin 2 → ℝ := fun ε s ↦ Real.exp (-ε * s) • ![1, 2]
  have hxbar_deriv : ∀ (v : Fin 2 → ℝ) (ε s : ℝ),
      HasDerivAt (fun r ↦ Real.exp (-ε * r) • v) ((ε • A) *ᵥ (Real.exp (-ε * s) • v)) s := by
    intro v ε s
    rw [hasDerivAt_pi]
    intro i
    have harg : HasDerivAt (fun r : ℝ ↦ -ε * r) (-ε) s := by
      simpa using (hasDerivAt_id s).const_mul (-ε)
    have hexp : HasDerivAt (fun r ↦ Real.exp (-ε * r)) (-ε * Real.exp (-ε * s)) s :=
      ((Real.hasDerivAt_exp (-ε * s)).comp s harg).congr_deriv (by ring)
    have hrhs : ((ε • A) *ᵥ (Real.exp (-ε * s) • v)) i = (-ε * Real.exp (-ε * s)) * v i := by
      fin_cases i
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [hrhs]
    exact hexp.mul_const (v i)
  refine ⟨fun ε s ↦ ?_, fun ε s ↦ hxbar_deriv ![1, 0] ε s, fun ε s ↦ hxbar_deriv ![1, 2] ε s,
    fun ε ↦ ?_, ?_, fun ε s ↦ ?_⟩
  · rw [hasDerivAt_pi]
    intro i
    have harg : HasDerivAt (fun r : ℝ ↦ -ε * r) (-ε) s := by
      simpa using (hasDerivAt_id s).const_mul (-ε)
    have hexp : HasDerivAt (fun r ↦ Real.exp (-ε * r)) (-ε * Real.exp (-ε * s)) s :=
      ((Real.hasDerivAt_exp (-ε * s)).comp s harg).congr_deriv (by ring)
    fin_cases i
    · have hrhs : ((ε • A + V s) *ᵥ x ε s) 0 = -ε * Real.exp (-ε * s) := by
        simp [A, V, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change HasDerivAt (fun r ↦ (x ε r) 0) (((ε • A + V s) *ᵥ x ε s) 0) s
      rw [hrhs]
      simpa [x] using hexp
    · have hrhs : ((ε • A + V s) *ᵥ x ε s) 1 =
          (-ε * Real.exp (-ε * s)) * (2 - 2 * Real.cos s) +
            Real.exp (-ε * s) * (2 * Real.sin s) := by
        simp [A, V, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      change HasDerivAt (fun r ↦ (x ε r) 1) (((ε • A + V s) *ᵥ x ε s) 1) s
      rw [hrhs]
      have hcos : HasDerivAt (fun r ↦ 2 - 2 * Real.cos r) (2 * Real.sin s) s := by
        simpa using (hasDerivAt_const s (2 : ℝ)).fun_sub ((Real.hasDerivAt_cos s).const_mul 2)
      simpa [x] using hexp.fun_mul hcos
  · refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hpi : (fun ε : ℝ ↦ x ε Real.pi - xbar ε Real.pi) =
        fun ε : ℝ ↦ Real.exp (-ε * Real.pi) • ![0, 4] := by
      funext ε; ext i; fin_cases i
      · simp [x, xbar]
      · simp [x, xbar, Real.cos_pi]; ring
    rw [hpi]
    have hlim : Tendsto (fun ε : ℝ ↦ Real.exp (-ε * Real.pi)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ ↦ Real.exp (-ε * Real.pi)) := by fun_prop
      simpa using (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    simpa using hlim.smul (tendsto_const_nhds (x := (![0, 4] : Fin 2 → ℝ)))
  · ext i; fin_cases i
    · simp
    · simp; ring

end ODE
