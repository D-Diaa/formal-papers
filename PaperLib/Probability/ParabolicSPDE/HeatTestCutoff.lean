module

public import PaperLib.Probability.ParabolicSPDE.BesselGradDuality

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Cutoff
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.MeasureTheory.Function.AEEqOfIntegralContinuous

/-!
# Uniform Heat Test-Function Cutoffs, Duality Density, and Separating Families

This module provides the spatial test-function approximation tools used in the weak-to-mild
identification and predictable approximation for Krylov's analytic $L^p$ SPDE regularity proof:

1. **Uniform Gaussian tails** for heat convolutions `K_u ⋆ g` of compactly supported continuous
   functions, both on compact time intervals `u ∈ [ε, T_max]` and down to `u ∈ (0, T_max]`.
2. **Smooth compactly supported cutoffs** `φ_{u, n} = χ_n · (K_u ⋆ ψ)` with uniform-in-time
   Gaussian-tail domination for both `φ_{u, n} - K_u ⋆ ψ` and `Δ φ_{u, n} - K_u ⋆ Δ ψ`,
   yielding uniform `L^q` and polynomially weighted `L¹` convergence.
3. **Kernel commutation & pairing identities** for `K_u - Δ K_u`, `G_{1 - δ}`, and `N_u`.
4. **$L^q$ density of Bessel duality ranges** `{R_δ ⋆ (2 φ - Δ φ) : φ ∈ C_c^∞}` (`0 < δ < 1`)
   and `{G_1 ⋆ (φ - Δ φ) : φ ∈ C_c^∞}` (`δ = 1`).
5. **Countable $C_c^\infty$ separating family** for locally integrable functions on any
   finite-dimensional real inner product space.
-/

@[expose] public section

open MeasureTheory Filter Set Topology TauCeti
open scoped Real ENNReal Convolution FourierTransform RealInnerProductSpace Laplacian Gradient
open scoped ContDiff BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### Section 1: Uniform Gaussian tail bounds for heat convolutions -/

section GaussianTails

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Polynomial-weighted Gaussian `x ↦ (1 + ‖x‖²)^N exp(-α ‖x‖²)` is integrable on `E`. -/
theorem integrable_one_add_norm_sq_pow_mul_exp_neg {α : ℝ} (hα : 0 < α) (N : ℕ) :
    Integrable (fun x : E => (1 + ‖x‖ ^ 2) ^ N * Real.exp (-α * ‖x‖ ^ 2)) volume := by
  set t : ℝ := 1 / (4 * α)
  have ht : 0 < t := by positivity
  obtain ⟨C, hC0, hC⟩ := exists_one_add_norm_pow_mul_heatKernel_le (E := E) ht (2 * N)
  set K₀ : ℝ := (4 * π * t) ^ ((Module.finrank ℝ E : ℝ) / 2)
  have hK₀_pos : 0 < K₀ := by positivity
  refine ((integrable_heatKernel (E := E) (by positivity : 0 < 2 * t)).const_mul (C * K₀)).mono'
    ((((continuous_const.add (continuous_norm.pow 2)).pow N).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))))
        |>.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  have h1 : 1 + ‖x‖ ^ 2 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : (1 + ‖x‖ ^ 2) ^ N ≤ (1 + ‖x‖) ^ (2 * N) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 N
  have hexp : Real.exp (-α * ‖x‖ ^ 2) = K₀ * heatKernel t x := by
    rw [heatKernel_apply]
    have h4t : 4 * t = α⁻¹ := by dsimp only [t]; field_simp
    have harg : -‖x‖ ^ 2 / (4 * t) = -α * ‖x‖ ^ 2 := by rw [h4t]; field_simp
    rw [harg, ← mul_assoc, ← Real.rpow_add (by positivity : 0 < 4 * π * t)]
    have hzero : (Module.finrank ℝ E : ℝ) / 2 + -(Module.finrank ℝ E : ℝ) / 2 = 0 := by ring
    rw [hzero, Real.rpow_zero, one_mul]
  rw [Real.norm_of_nonneg (by positivity), hexp]
  calc (1 + ‖x‖ ^ 2) ^ N * (K₀ * heatKernel t x)
      ≤ (1 + ‖x‖) ^ (2 * N) * (K₀ * heatKernel t x) :=
        mul_le_mul_of_nonneg_right h2 (mul_nonneg hK₀_pos.le (heatKernel_pos ht x).le)
    _ = K₀ * ((1 + ‖x‖) ^ (2 * N) * heatKernel t x) := by ring
    _ ≤ K₀ * (C * heatKernel (2 * t) x) := mul_le_mul_of_nonneg_left (hC x) hK₀_pos.le
    _ = C * K₀ * heatKernel (2 * t) x := by ring

/-- Uniform-in-time Gaussian tail bound for `K_u ⋆ g` when `g` is continuous with compact support
and `u ∈ [ε, T_max]` (`0 < ε ≤ T_max`). -/
theorem exists_norm_heatKernel_conv_le_gaussian {g : E → F}
    (hg : Continuous g) (hcg : HasCompactSupport g) {ε T_max : ℝ}
    (hε : 0 < ε) (hεT : ε ≤ T_max) :
    ∃ C > 0, ∃ α > 0, ∀ u ∈ Set.Icc ε T_max, ∀ x : E,
      ‖(heatKernel u ⋆ g) x‖ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
  have hT : 0 < T_max := hε.trans_le hεT
  obtain ⟨M₀, hM₀⟩ := hg.bounded_above_of_compact_support hcg
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hMg : ∀ y : E, ‖g y‖ ≤ M := fun y => (hM₀ y).trans (le_max_left _ _)
  obtain ⟨A₀, hA₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).1 hcg.isBounded
  set A : ℝ := max A₀ 1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp : ∀ y : E, y ∉ Metric.closedBall (0 : E) A → g y = 0 := fun y hy => by
    by_contra hne
    exact hy (Metric.closedBall_subset_closedBall (le_max_left _ _) (hA₀ (subset_tsupport _ hne)))
  set α : ℝ := 1 / (8 * T_max)
  have hα : 0 < α := by positivity
  set d_r : ℝ := (Module.finrank ℝ E : ℝ)
  set V : ℝ := volume.real (Metric.closedBall (0 : E) A)
  set C : ℝ := (M * V + 1) * (4 * π * ε) ^ (-d_r / 2) * Real.exp (A ^ 2 / (4 * ε))
  have hC : 0 < C := by
    have hV : 0 ≤ V := measureReal_nonneg
    positivity
  refine ⟨C, hC, α, hα, fun u hu x => ?_⟩
  have hu0 : 0 < u := hε.trans_le hu.1
  have hconv : (heatKernel u ⋆ g) x = ∫ y : E, heatKernel u (x - y) • g y := by
    rw [convolution_lsmul_swap]
  rw [hconv]
  have hdom : ∀ y : E, ‖heatKernel u (x - y) • g y‖ ≤
      (Metric.closedBall (0 : E) A).indicator
        (fun _ => M * (4 * π * ε) ^ (-d_r / 2) * Real.exp (A ^ 2 / (4 * ε)) *
          Real.exp (-α * ‖x‖ ^ 2)) y := fun y => by
    by_cases hy : y ∈ Metric.closedBall (0 : E) A
    · rw [Set.indicator_of_mem hy, norm_smul, Real.norm_of_nonneg (heatKernel_pos hu0 _).le]
      have hyA : ‖y‖ ≤ A := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have htri : ‖x‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * A ^ 2 := by
        have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
        have h2 : ‖x‖ ≤ ‖x - y‖ + A := h1.trans (by linarith)
        nlinarith [sq_nonneg (‖x - y‖ - A), norm_nonneg x]
      have hexp : -‖x - y‖ ^ 2 / (4 * u) ≤ A ^ 2 / (4 * ε) + (-α * ‖x‖ ^ 2) := by
        have h1 : -‖x - y‖ ^ 2 / (4 * u) ≤ A ^ 2 / (4 * u) - ‖x‖ ^ 2 / (8 * u) := by
          have hnum : -‖x - y‖ ^ 2 ≤ A ^ 2 - ‖x‖ ^ 2 / 2 := by linarith
          calc -‖x - y‖ ^ 2 / (4 * u)
              ≤ (A ^ 2 - ‖x‖ ^ 2 / 2) / (4 * u) :=
                div_le_div_of_nonneg_right hnum (by positivity)
            _ = A ^ 2 / (4 * u) - ‖x‖ ^ 2 / (8 * u) := by ring
        have h2 : A ^ 2 / (4 * u) ≤ A ^ 2 / (4 * ε) :=
          div_le_div_of_nonneg_left (sq_nonneg A) (by positivity) (by linarith [hu.1])
        have h3 : ‖x‖ ^ 2 / (8 * T_max) ≤ ‖x‖ ^ 2 / (8 * u) :=
          div_le_div_of_nonneg_left (sq_nonneg ‖x‖) (by positivity) (by linarith [hu.2])
        have h4 : -α * ‖x‖ ^ 2 = -(‖x‖ ^ 2 / (8 * T_max)) := by dsimp only [α]; ring
        linarith
      have hpref : (4 * π * u) ^ (-d_r / 2) ≤ (4 * π * ε) ^ (-d_r / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos, hu.1])
          (by
            dsimp only [d_r]
            have : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
            linarith)
      have hK : heatKernel u (x - y) ≤
          (4 * π * ε) ^ (-d_r / 2) * Real.exp (A ^ 2 / (4 * ε)) * Real.exp (-α * ‖x‖ ^ 2) := by
        rw [heatKernel_apply, show (Module.finrank ℝ E : ℝ) = d_r from rfl,
          mul_assoc ((4 * π * ε) ^ (-d_r / 2)), ← Real.exp_add]
        exact mul_le_mul hpref (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (by positivity)
      calc heatKernel u (x - y) * ‖g y‖
          ≤ ((4 * π * ε) ^ (-d_r / 2) * Real.exp (A ^ 2 / (4 * ε)) * Real.exp (-α * ‖x‖ ^ 2)) * M :=
            mul_le_mul hK (hMg y) (norm_nonneg _) (by positivity)
        _ = M * (4 * π * ε) ^ (-d_r / 2) * Real.exp (A ^ 2 / (4 * ε)) *
              Real.exp (-α * ‖x‖ ^ 2) := by ring
    · rw [Set.indicator_of_notMem hy, hsupp y hy, smul_zero, norm_zero]
  have hint_ind : Integrable ((Metric.closedBall (0 : E) A).indicator
      (fun _ => M * (4 * π * ε) ^ (-d_r / 2) * Real.exp (A ^ 2 / (4 * ε)) *
        Real.exp (-α * ‖x‖ ^ 2))) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hint_f : Integrable (fun y : E => heatKernel u (x - y) • g y) volume :=
    hint_ind.mono'
      (((contDiff_heatKernel (k := ⊤) u).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (Eventually.of_forall hdom)
  calc ‖∫ y : E, heatKernel u (x - y) • g y‖
      ≤ ∫ y : E, ‖heatKernel u (x - y) • g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : E, (Metric.closedBall (0 : E) A).indicator
          (fun _ => M * (4 * π * ε) ^ (-d_r / 2) * Real.exp (A ^ 2 / (4 * ε)) *
            Real.exp (-α * ‖x‖ ^ 2)) y := integral_mono hint_f.norm hint_ind hdom
    _ = V * (M * (4 * π * ε) ^ (-d_r / 2) * Real.exp (A ^ 2 / (4 * ε)) *
          Real.exp (-α * ‖x‖ ^ 2)) := by
        rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
    _ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
        have h1 : V * M ≤ M * V + 1 := by linarith
        dsimp only [C]
        calc V * (M * (4 * π * ε) ^ (-d_r / 2) * Real.exp (A ^ 2 / (4 * ε)) *
              Real.exp (-α * ‖x‖ ^ 2))
            = (V * M) * ((4 * π * ε) ^ (-d_r / 2) * Real.exp (A ^ 2 / (4 * ε)) *
                Real.exp (-α * ‖x‖ ^ 2)) := by ring
          _ ≤ (M * V + 1) * ((4 * π * ε) ^ (-d_r / 2) * Real.exp (A ^ 2 / (4 * ε)) *
                Real.exp (-α * ‖x‖ ^ 2)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = _ := by ring

/-- Small-time uniform Gaussian tail bound for `K_u ⋆ g` over `u ∈ (0, T_max]`: for continuous
compactly supported `g : E → ℝ` and `0 < T_max`, there exist `C, α > 0` with
`|(K_u ⋆ g) x| ≤ C * exp(-α ‖x‖²)` uniformly for all `u ∈ (0, T_max]` and `x : E`. -/
theorem exists_abs_heatKernel_conv_le_gaussian_Ioc {g : E → ℝ}
    (hg : Continuous g) (hcg : HasCompactSupport g) {T_max : ℝ} (hT : 0 < T_max) :
    ∃ C > 0, ∃ α > 0, ∀ u ∈ Set.Ioc 0 T_max, ∀ x : E,
      |(heatKernel u ⋆ g) x| ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
  obtain ⟨M₀, hM₀⟩ := hg.bounded_above_of_compact_support hcg
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hMg : ∀ y : E, |g y| ≤ M := fun y => by
    have h1 : |g y| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ y
    exact h1.trans (le_max_left M₀ 0)
  obtain ⟨A₀, hA₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).1 hcg.isBounded
  set A : ℝ := max A₀ 1
  have hA1 : 1 ≤ A := le_max_right _ _
  have hsupp : ∀ y : E, y ∉ Metric.closedBall (0 : E) A → g y = 0 := fun y hy => by
    by_contra hne
    exact hy (Metric.closedBall_subset_closedBall (le_max_left _ _) (hA₀ (subset_tsupport _ hne)))
  set α : ℝ := 1 / (32 * T_max)
  have hα : 0 < α := by positivity
  set d : ℕ := Module.finrank ℝ E
  set V : ℝ := volume.real (Metric.closedBall (0 : E) A)
  set C_in : ℝ := M * Real.exp (α * (2 * A) ^ 2) + 1
  set C_out : ℝ := M * V * (2 / π) ^ ((d : ℝ) / 2) * (d.factorial : ℝ) + 1
  set C : ℝ := max C_in C_out
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < C_in) (le_max_left _ _)
  refine ⟨C, hC, α, hα, fun u hu x => ?_⟩
  have hu0 : 0 < u := hu.1
  by_cases hx : ‖x‖ ≤ 2 * A
  · have hbound : |(heatKernel u ⋆ g) x| ≤ M := by
      have h := norm_heatKernel_convolution_le (E := E) (g := g) hu0
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hMg y) x
      simpa [Real.norm_eq_abs] using h
    have hexp_ge : Real.exp (-(α * (2 * A) ^ 2)) ≤ Real.exp (-α * ‖x‖ ^ 2) := by
      refine Real.exp_le_exp.2 ?_
      have hsq : ‖x‖ ^ 2 ≤ (2 * A) ^ 2 := by nlinarith [norm_nonneg x]
      nlinarith
    calc |(heatKernel u ⋆ g) x|
        ≤ M := hbound
      _ = (M * Real.exp (α * (2 * A) ^ 2)) * Real.exp (-(α * (2 * A) ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ C_in * Real.exp (-α * ‖x‖ ^ 2) :=
          mul_le_mul (by dsimp only [C_in]; linarith) hexp_ge (Real.exp_pos _).le (by positivity)
      _ ≤ C * Real.exp (-α * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hx
    have hconv : (heatKernel u ⋆ g) x = ∫ y : E, heatKernel u (x - y) * g y := by
      rw [convolution_lsmul_swap]; rfl
    rw [hconv]
    have hdom : ∀ y : E, ‖heatKernel u (x - y) * g y‖ ≤
        (Metric.closedBall (0 : E) A).indicator
          (fun _ => M * (2 / π) ^ ((d : ℝ) / 2) * (d.factorial : ℝ) *
            Real.exp (-α * ‖x‖ ^ 2)) y := fun y => by
      by_cases hy : y ∈ Metric.closedBall (0 : E) A
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_mul,
          abs_of_pos (heatKernel_pos hu0 _)]
        have hyA : ‖y‖ ≤ A := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
        have hxy_ge : ‖x‖ / 2 ≤ ‖x - y‖ := by
          have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (x - y) y
          linarith
        have hxy1 : 1 ≤ ‖x - y‖ := by linarith
        have hxy_sq : ‖x‖ ^ 2 / 4 ≤ ‖x - y‖ ^ 2 := by
          have h1 : (‖x‖ / 2) ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith [norm_nonneg x]
          linarith
        set s : ℝ := 1 / (8 * u)
        have hs0 : 0 < s := by positivity
        have hpow_exp : s ^ ((d : ℝ) / 2) * Real.exp (-s) ≤ (d.factorial : ℝ) := by
          have hfac : s ^ d / (d.factorial : ℝ) ≤ Real.exp s :=
            Real.pow_div_factorial_le_exp s hs0.le d
          have hfac' : s ^ d ≤ (d.factorial : ℝ) * Real.exp s := by
            rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos d))] at hfac
            linarith
          have hfac1 : (1 : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
          have hd_half : (d : ℝ) / 2 ≤ (d : ℝ) := by
            have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d; linarith
          rcases le_total s 1 with h1 | h1
          · calc s ^ ((d : ℝ) / 2) * Real.exp (-s)
                ≤ 1 * 1 := mul_le_mul
                  ((Real.rpow_le_rpow hs0.le h1 (by positivity)).trans_eq (Real.one_rpow _))
                  (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le zero_le_one
              _ = 1 := mul_one 1
              _ ≤ (d.factorial : ℝ) := hfac1
          · calc s ^ ((d : ℝ) / 2) * Real.exp (-s)
                ≤ s ^ d * Real.exp (-s) :=
                  mul_le_mul_of_nonneg_right
                    ((Real.rpow_le_rpow_of_exponent_le h1 hd_half).trans_eq
                      (Real.rpow_natCast s d)) (Real.exp_pos _).le
              _ ≤ ((d.factorial : ℝ) * Real.exp s) * Real.exp (-s) :=
                  mul_le_mul_of_nonneg_right hfac' (Real.exp_pos _).le
              _ = (d.factorial : ℝ) := by
                  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        have hpref : (4 * π * u) ^ (-(d : ℝ) / 2) =
            (2 / π) ^ ((d : ℝ) / 2) * s ^ ((d : ℝ) / 2) := by
          rw [neg_div, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
            ← Real.mul_rpow (by positivity) hs0.le]
          congr 1; dsimp only [s]; field_simp; ring
        have hexp_split : -‖x - y‖ ^ 2 / (4 * u) ≤ -s + (-α * ‖x‖ ^ 2) := by
          have h1 : -‖x - y‖ ^ 2 / (4 * u) = -‖x - y‖ ^ 2 / (8 * u) + -‖x - y‖ ^ 2 / (8 * u) := by
            ring
          have h2 : -‖x - y‖ ^ 2 / (8 * u) ≤ -s := by
            dsimp only [s]
            rw [neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
          have h3 : -‖x - y‖ ^ 2 / (8 * u) ≤ -α * ‖x‖ ^ 2 := by
            have ha : ‖x‖ ^ 2 / (32 * T_max) ≤ ‖x - y‖ ^ 2 / (8 * u) := by
              calc ‖x‖ ^ 2 / (32 * T_max)
                  = (‖x‖ ^ 2 / 4) / (8 * T_max) := by ring
                _ ≤ ‖x - y‖ ^ 2 / (8 * T_max) :=
                    div_le_div_of_nonneg_right hxy_sq (by positivity)
                _ ≤ ‖x - y‖ ^ 2 / (8 * u) :=
                    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hu.2])
            have hb : -α * ‖x‖ ^ 2 = -(‖x‖ ^ 2 / (32 * T_max)) := by dsimp only [α]; ring
            rw [hb, neg_div]; linarith
          linarith
        have hK : heatKernel u (x - y) ≤
            (2 / π) ^ ((d : ℝ) / 2) * (d.factorial : ℝ) * Real.exp (-α * ‖x‖ ^ 2) := by
          rw [heatKernel_apply, show (Module.finrank ℝ E : ℝ) = (d : ℝ) from rfl, hpref]
          calc (2 / π) ^ ((d : ℝ) / 2) * s ^ ((d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * u))
              ≤ (2 / π) ^ ((d : ℝ) / 2) * s ^ ((d : ℝ) / 2) *
                  (Real.exp (-s) * Real.exp (-α * ‖x‖ ^ 2)) := by
                rw [← Real.exp_add]
                exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_split) (by positivity)
            _ = (2 / π) ^ ((d : ℝ) / 2) * (s ^ ((d : ℝ) / 2) * Real.exp (-s)) *
                  Real.exp (-α * ‖x‖ ^ 2) := by ring
            _ ≤ (2 / π) ^ ((d : ℝ) / 2) * (d.factorial : ℝ) * Real.exp (-α * ‖x‖ ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
                exact mul_le_mul_of_nonneg_left hpow_exp (by positivity)
        calc heatKernel u (x - y) * |g y|
            ≤ ((2 / π) ^ ((d : ℝ) / 2) * (d.factorial : ℝ) * Real.exp (-α * ‖x‖ ^ 2)) * M :=
              mul_le_mul hK (hMg y) (abs_nonneg _) (by positivity)
          _ = M * (2 / π) ^ ((d : ℝ) / 2) * (d.factorial : ℝ) * Real.exp (-α * ‖x‖ ^ 2) := by ring
      · rw [Set.indicator_of_notMem hy, hsupp y hy, mul_zero, norm_zero]
    have hint_ind : Integrable ((Metric.closedBall (0 : E) A).indicator
        (fun _ => M * (2 / π) ^ ((d : ℝ) / 2) * (d.factorial : ℝ) *
          Real.exp (-α * ‖x‖ ^ 2))) volume :=
      (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
        measurableSet_closedBall
    have hint_f : Integrable (fun y : E => heatKernel u (x - y) * g y) volume :=
      hint_ind.mono'
        (((contDiff_heatKernel (k := ⊤) u).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
        (Eventually.of_forall hdom)
    calc |∫ y : E, heatKernel u (x - y) * g y|
        ≤ ∫ y : E, ‖heatKernel u (x - y) * g y‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ y : E, (Metric.closedBall (0 : E) A).indicator
            (fun _ => M * (2 / π) ^ ((d : ℝ) / 2) * (d.factorial : ℝ) *
              Real.exp (-α * ‖x‖ ^ 2)) y := integral_mono hint_f.norm hint_ind hdom
      _ = V * (M * (2 / π) ^ ((d : ℝ) / 2) * (d.factorial : ℝ) * Real.exp (-α * ‖x‖ ^ 2)) := by
          rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
      _ ≤ C_out * Real.exp (-α * ‖x‖ ^ 2) := by
          have h1 : V * (M * (2 / π) ^ ((d : ℝ) / 2) * (d.factorial : ℝ)) ≤ C_out := by
            dsimp only [C_out]; linarith
          calc V * (M * (2 / π) ^ ((d : ℝ) / 2) * (d.factorial : ℝ) * Real.exp (-α * ‖x‖ ^ 2))
              = (V * (M * (2 / π) ^ ((d : ℝ) / 2) * (d.factorial : ℝ))) *
                  Real.exp (-α * ‖x‖ ^ 2) := by ring
            _ ≤ C_out * Real.exp (-α * ‖x‖ ^ 2) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ ≤ C * Real.exp (-α * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end GaussianTails

/-! ### Section 2: Uniform smooth cutoffs for heat-smoothed test functions -/

section HeatTestCutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform smooth compactly supported cutoff sequence for `u ↦ K_u ⋆ ψ` on `u ∈ [ε, T_max]`:
both `χ_n · (K_u ⋆ ψ) - K_u ⋆ ψ` and `Δ(χ_n · (K_u ⋆ ψ)) - K_u ⋆ Δ ψ` vanish inside `ball 0 (n+1)`
and are dominated uniformly in `u ∈ [ε, T_max]` by `C * exp(-α ‖x‖²)`. -/
theorem exists_heatTestCutoff_uniform_bounds {ψ : E → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hcψ : HasCompactSupport ψ)
    {ε T_max : ℝ} (hε : 0 < ε) (hεT : ε ≤ T_max) :
    ∃ (χ : ℕ → E → ℝ) (C : ℝ) (α : ℝ), 0 < C ∧ 0 < α ∧
      (∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (χ n) ∧ HasCompactSupport (χ n)) ∧
      ∀ n : ℕ, ∀ u ∈ Set.Icc ε T_max,
        ContDiff ℝ (⊤ : ℕ∞) (fun x => χ n x * (heatKernel u ⋆ ψ) x) ∧
        HasCompactSupport (fun x => χ n x * (heatKernel u ⋆ ψ) x) ∧
        (∀ x : E, |χ n x * (heatKernel u ⋆ ψ) x - (heatKernel u ⋆ ψ) x| ≤
          (Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ.indicator
            (fun y => C * Real.exp (-α * ‖y‖ ^ 2)) x) ∧
        (∀ x : E, |Δ (fun y => χ n y * (heatKernel u ⋆ ψ) y) x - (heatKernel u ⋆ Δ ψ) x| ≤
          (Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ.indicator
            (fun y => C * Real.exp (-α * ‖y‖ ^ 2)) x) := by
  obtain ⟨Cχ₀, hχ_ex⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  set Cχ : ℝ := max Cχ₀ 1
  have hCχ_pos : 0 < Cχ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  choose χ hχ_cd hχ_cs hχ_one hχ_zero hχ_fd hχ_lap hχ_Icc using
    fun n : ℕ => hχ_ex ((n : ℝ) + 1) (by positivity)
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hfd_cont : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hfd_cs : HasCompactSupport (fderiv ℝ ψ) := hcψ.fderiv (𝕜 := ℝ)
  have hΔ_cont : Continuous (Δ ψ) := hψ2.continuous_laplacian
  have hΔ_cs : HasCompactSupport (Δ ψ) := hcψ.laplacian
  obtain ⟨M₀, hM₀⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
  obtain ⟨M₁, hM₁⟩ := hfd_cont.bounded_above_of_compact_support hfd_cs
  have hM₀' : ∀ x : E, |ψ x| ≤ M₀ := fun x => by simpa [Real.norm_eq_abs] using hM₀ x
  obtain ⟨C₀, hC₀, α₀, hα₀, hB₀⟩ :=
    exists_norm_heatKernel_conv_le_gaussian hψ.continuous hcψ hε hεT
  obtain ⟨C₁, hC₁, α₁, hα₁, hB₁⟩ :=
    exists_norm_heatKernel_conv_le_gaussian hfd_cont hfd_cs hε hεT
  obtain ⟨C₂, hC₂, α₂, hα₂, hB₂⟩ :=
    exists_norm_heatKernel_conv_le_gaussian hΔ_cont hΔ_cs hε hεT
  set α : ℝ := min α₀ (min α₁ α₂)
  have hα : 0 < α := lt_min hα₀ (lt_min hα₁ hα₂)
  set C : ℝ := Cχ * C₀ + 2 * Cχ * C₁ + C₂ + C₀
  have hC : 0 < C := by positivity
  refine ⟨χ, C, α, hC, hα, fun n => ⟨hχ_cd n, hχ_cs n⟩, fun n u hu => ?_⟩
  have hu0 : 0 < u := hε.trans_le hu.1
  have hKu_cd : ContDiff ℝ (⊤ : ℕ∞) (heatKernel u ⋆ ψ) :=
    contDiff_heatKernel_convolution hu0
      (ae_of_all _ fun y => by simpa [Real.norm_eq_abs] using hM₀' y)
  have hKu_lap : Δ (heatKernel u ⋆ ψ) = heatKernel u ⋆ Δ ψ :=
    hcψ.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_heatKernel hu0).locallyIntegrable hψ2
  have hKu_fd : ∀ x : E,
      fderiv ℝ (heatKernel u ⋆ ψ) x = (heatKernel u ⋆ fderiv ℝ ψ) x := fun x =>
    ((hasFDerivAt_convolution_of_integrable_of_bdd (integrable_heatKernel hu0)
      (fun y => (hψ.differentiable (by simp) y).hasFDerivAt)
      hψ.continuous hfd_cont hM₀' hM₁).1 x).fderiv
  have hR_ge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  refine ⟨(hχ_cd n).mul hKu_cd, (hχ_cs n).mul_right, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ Metric.ball (0 : E) ((n : ℝ) + 1)
    · rw [Set.indicator_of_notMem (by simp [hx])]
      have h1 : χ n x = 1 :=
        (hχ_one n x (by simpa [Metric.mem_ball, dist_zero_right] using hx)).eq_of_nhds
      rw [h1, one_mul, sub_self, abs_zero]
    · rw [Set.indicator_of_mem hx]
      have hIcc := hχ_Icc n x
      have h1sub : |χ n x - 1| ≤ 1 := abs_le.2 ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩
      have hval : |(heatKernel u ⋆ ψ) x| ≤ C₀ * Real.exp (-α * ‖x‖ ^ 2) := by
        have h := hB₀ u hu x
        rw [Real.norm_eq_abs] at h
        refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀.le)
        nlinarith [sq_nonneg ‖x‖, min_le_left α₀ (min α₁ α₂)]
      calc |χ n x * (heatKernel u ⋆ ψ) x - (heatKernel u ⋆ ψ) x|
          = |χ n x - 1| * |(heatKernel u ⋆ ψ) x| := by
            rw [← abs_mul]; congr 1; ring
        _ ≤ 1 * (C₀ * Real.exp (-α * ‖x‖ ^ 2)) :=
            mul_le_mul h1sub hval (abs_nonneg _) zero_le_one
        _ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
            rw [one_mul]; refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            dsimp only [C]; linarith [mul_nonneg hCχ_pos.le hC₀.le, mul_nonneg hCχ_pos.le hC₁.le]
  · by_cases hx : x ∈ Metric.ball (0 : E) ((n : ℝ) + 1)
    · rw [Set.indicator_of_notMem (by simp [hx])]
      have heq : (fun y => χ n y * (heatKernel u ⋆ ψ) y) =ᶠ[𝓝 x] (heatKernel u ⋆ ψ) := by
        filter_upwards [hχ_one n x (by simpa [Metric.mem_ball, dist_zero_right] using hx)]
          with y hy
        rw [hy, one_mul]
      rw [(InnerProductSpace.laplacian_congr_nhds heq).eq_of_nhds, hKu_lap, sub_self, abs_zero]
    · rw [Set.indicator_of_mem hx]
      have hleib := ((hχ_cd n).of_le (by simp)).contDiffAt.laplacian_fun_mul
        (hKu_cd.of_le (by simp)).contDiffAt (x := x)
      rw [hleib, hKu_lap]
      have hIcc := hχ_Icc n x
      have h1sub : |χ n x - 1| ≤ 1 := abs_le.2 ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩
      have hfdχ : ‖∇ (χ n) x‖ ≤ Cχ := by
        rw [gradient, LinearIsometryEquiv.norm_map]
        have h := hχ_fd n x
        calc ‖fderiv ℝ (χ n) x‖ ≤ Cχ₀ / ((n : ℝ) + 1) := h
          _ ≤ Cχ / ((n : ℝ) + 1) := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ Cχ / 1 := div_le_div_of_nonneg_left hCχ_pos.le zero_lt_one hR_ge1
          _ = Cχ := div_one Cχ
      have hlapχ : |Δ (χ n) x| ≤ Cχ := by
        have h : |Δ (χ n) x| ≤ Cχ₀ / ((n : ℝ) + 1) ^ 2 := by
          simpa [Real.norm_eq_abs] using hχ_lap n x
        have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        calc |Δ (χ n) x| ≤ Cχ₀ / ((n : ℝ) + 1) ^ 2 := h
          _ ≤ Cχ / ((n : ℝ) + 1) ^ 2 :=
              div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ Cχ / 1 := div_le_div_of_nonneg_left hCχ_pos.le zero_lt_one hsq
          _ = Cχ := div_one Cχ
      have hval0 : |(heatKernel u ⋆ ψ) x| ≤ C₀ * Real.exp (-α * ‖x‖ ^ 2) := by
        have h := hB₀ u hu x; rw [Real.norm_eq_abs] at h
        refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₀.le)
        nlinarith [sq_nonneg ‖x‖, min_le_left α₀ (min α₁ α₂)]
      have hval1 : ‖∇ (heatKernel u ⋆ ψ) x‖ ≤ C₁ * Real.exp (-α * ‖x‖ ^ 2) := by
        rw [gradient, LinearIsometryEquiv.norm_map, hKu_fd x]
        refine (hB₁ u hu x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₁.le)
        have hα1 : α ≤ α₁ := (min_le_right α₀ _).trans (min_le_left α₁ α₂)
        nlinarith [sq_nonneg ‖x‖]
      have hval2 : |(heatKernel u ⋆ Δ ψ) x| ≤ C₂ * Real.exp (-α * ‖x‖ ^ 2) := by
        have h := hB₂ u hu x; rw [Real.norm_eq_abs] at h
        refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC₂.le)
        have hα2 : α ≤ α₂ := (min_le_right α₀ _).trans (min_le_right α₁ α₂)
        nlinarith [sq_nonneg ‖x‖]
      have hsplit : χ n x * (heatKernel u ⋆ Δ ψ) x +
          2 * ⟪∇ (χ n) x, ∇ (heatKernel u ⋆ ψ) x⟫ +
          (heatKernel u ⋆ ψ) x * Δ (χ n) x - (heatKernel u ⋆ Δ ψ) x =
          (χ n x - 1) * (heatKernel u ⋆ Δ ψ) x + 2 * ⟪∇ (χ n) x, ∇ (heatKernel u ⋆ ψ) x⟫ +
          (heatKernel u ⋆ ψ) x * Δ (χ n) x := by ring
      rw [hsplit]
      have hinner : |⟪∇ (χ n) x, ∇ (heatKernel u ⋆ ψ) x⟫| ≤
          Cχ * (C₁ * Real.exp (-α * ‖x‖ ^ 2)) :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul hfdχ hval1 (norm_nonneg _) hCχ_pos.le)
      calc |(χ n x - 1) * (heatKernel u ⋆ Δ ψ) x + 2 * ⟪∇ (χ n) x, ∇ (heatKernel u ⋆ ψ) x⟫ +
              (heatKernel u ⋆ ψ) x * Δ (χ n) x|
          ≤ |(χ n x - 1) * (heatKernel u ⋆ Δ ψ) x + 2 * ⟪∇ (χ n) x, ∇ (heatKernel u ⋆ ψ) x⟫| +
              |(heatKernel u ⋆ ψ) x * Δ (χ n) x| := abs_add_le _ _
        _ ≤ |(χ n x - 1) * (heatKernel u ⋆ Δ ψ) x| + |2 * ⟪∇ (χ n) x, ∇ (heatKernel u ⋆ ψ) x⟫| +
              |(heatKernel u ⋆ ψ) x * Δ (χ n) x| := by
            linarith [abs_add_le ((χ n x - 1) * (heatKernel u ⋆ Δ ψ) x)
              (2 * ⟪∇ (χ n) x, ∇ (heatKernel u ⋆ ψ) x⟫)]
        _ = |χ n x - 1| * |(heatKernel u ⋆ Δ ψ) x| + 2 * |⟪∇ (χ n) x, ∇ (heatKernel u ⋆ ψ) x⟫| +
              |(heatKernel u ⋆ ψ) x| * |Δ (χ n) x| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (a := (2 : ℝ)) two_pos]
        _ ≤ 1 * (C₂ * Real.exp (-α * ‖x‖ ^ 2)) + 2 * (Cχ * (C₁ * Real.exp (-α * ‖x‖ ^ 2))) +
              (C₀ * Real.exp (-α * ‖x‖ ^ 2)) * Cχ := by
            have h1 := mul_le_mul h1sub hval2 (abs_nonneg _) zero_le_one
            have h2 := mul_le_mul_of_nonneg_left hinner (by norm_num : (0 : ℝ) ≤ 2)
            have h3 := mul_le_mul hval0 hlapχ (abs_nonneg _) (by positivity)
            linarith
        _ ≤ C * Real.exp (-α * ‖x‖ ^ 2) := by
            have hcoeff : C₂ + 2 * Cχ * C₁ + C₀ * Cχ ≤ C := by dsimp only [C]; linarith
            calc 1 * (C₂ * Real.exp (-α * ‖x‖ ^ 2)) +
                    2 * (Cχ * (C₁ * Real.exp (-α * ‖x‖ ^ 2))) +
                    (C₀ * Real.exp (-α * ‖x‖ ^ 2)) * Cχ
                = (C₂ + 2 * Cχ * C₁ + C₀ * Cχ) * Real.exp (-α * ‖x‖ ^ 2) := by ring
              _ ≤ C * Real.exp (-α * ‖x‖ ^ 2) :=
                  mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le

/-- Tail `L^q` norm of `1_{‖x‖ ≥ n + 1} * C * exp(-α ‖x‖²)` tends to `0` as `n → ∞` for `1 ≤ q`. -/
theorem tendsto_eLpNorm_tail_gaussian {C α q : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hq : 1 ≤ q) :
    Tendsto (fun n : ℕ =>
      eLpNorm ((Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ.indicator
        (fun y => C * Real.exp (-α * ‖y‖ ^ 2))) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  have hq_netop : ENNReal.ofReal q ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hrpow_cont : Continuous (fun r : ℝ => r ^ q) :=
    continuous_id.rpow_const fun _ => Or.inr hq0.le
  have hint_q : Integrable (fun y : E => (C * Real.exp (-α * ‖y‖ ^ 2)) ^ q) volume := by
    have hdom := (integrable_one_add_norm_sq_pow_mul_exp_neg (E := E) (mul_pos hq0 hα) 0)
      |>.const_mul (C ^ q)
    refine hdom.mono'
      (hrpow_cont.comp (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_norm.pow 2))))).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) q),
      Real.mul_rpow hC (Real.exp_pos _).le, ← Real.exp_mul]
    simp only [pow_zero, one_mul]
    have harg : -α * ‖y‖ ^ 2 * q = -(q * α) * ‖y‖ ^ 2 := by ring
    rw [harg]
  have htail_int : Tendsto (fun n : ℕ =>
      ∫ y : E, ((Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ.indicator
        (fun z => C * Real.exp (-α * ‖z‖ ^ 2)) y) ^ q) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : E, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence
      (fun y => (C * Real.exp (-α * ‖y‖ ^ 2)) ^ q) (fun n => ?_) hint_q (fun n => ?_) ?_
    · exact hrpow_cont.comp_aestronglyMeasurable
        (((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable).indicator
            measurableSet_ball.compl)
    · refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ (Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ
      · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) q)]
      · rw [Set.indicator_of_notMem hy, Real.zero_rpow hq0.ne', norm_zero]
        exact Real.rpow_nonneg (by positivity) q
    · refine Eventually.of_forall fun y => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (Nat.floor ‖y‖)] with n hn
      have hy : y ∈ Metric.ball (0 : E) ((n : ℝ) + 1) := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : (Nat.floor ‖y‖ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [Nat.lt_floor_add_one ‖y‖]
      rw [Set.indicator_of_notMem (by simp [hy]), Real.zero_rpow hq0.ne']
  have hlim_rpow : Tendsto (fun n : ℕ =>
      (ENNReal.ofReal (∫ y : E, ((Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ.indicator
        (fun z => C * Real.exp (-α * ‖z‖ ^ 2)) y) ^ q)) ^ (1 / q)) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_rpow_const (y := 1 / q)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htail_int)
    simpa [Function.comp_def, one_div, ENNReal.zero_rpow_of_pos (inv_pos.2 hq0)] using h1
  refine hlim_rpow.congr fun n => ?_
  have hmeas : AEStronglyMeasurable ((Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ.indicator
      (fun z => C * Real.exp (-α * ‖z‖ ^ 2))) volume :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable).indicator
      measurableSet_ball.compl
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hmeas, ENNReal.toReal_ofReal hq0.le]
  congr 1
  have hint_n : Integrable (fun y : E => ((Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ.indicator
      (fun z => C * Real.exp (-α * ‖z‖ ^ 2)) y) ^ q) volume :=
    hint_q.mono' (hrpow_cont.comp_aestronglyMeasurable hmeas) (Eventually.of_forall fun y => by
      by_cases hy : y ∈ (Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ
      · rw [Set.indicator_of_mem hy, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) q)]
      · rw [Set.indicator_of_notMem hy, Real.zero_rpow hq0.ne', norm_zero]
        exact Real.rpow_nonneg (by positivity) q)
  rw [ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun y => by
    simp only [Pi.zero_apply]
    by_cases hy : y ∈ (Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ
    · rw [Set.indicator_of_mem hy]; exact Real.rpow_nonneg (by positivity) q
    · rw [Set.indicator_of_notMem hy, Real.zero_rpow hq0.ne'])]
  refine lintegral_congr fun y => ?_
  have hnn : 0 ≤ (Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ.indicator
      (fun z => C * Real.exp (-α * ‖z‖ ^ 2)) y :=
    Set.indicator_nonneg (fun _ _ => by positivity) y
  rw [← ENNReal.ofReal_rpow_of_nonneg hnn hq0.le, ← Real.eNorm_eq_ofReal hnn]

end HeatTestCutoff

/-! ### Section 3: Kernel commutation & deterministic pairing identities -/

section KernelCommutation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Convolution of two `L¹` kernels commutes on bounded continuous `L¹` functions:
`k₁ ⋆ (k₂ ⋆ ψ) = k₂ ⋆ (k₁ ⋆ ψ)`. -/
theorem convolution_assoc_comm_real {k₁ k₂ ψ : E → ℝ}
    (hk₁ : Integrable k₁ volume) (hk₂ : Integrable k₂ volume)
    (hψ_int : Integrable ψ volume) (hψ_cont : Continuous ψ) {M : ℝ} (hM : ∀ x : E, |ψ x| ≤ M) :
    ∀ x : E, (k₁ ⋆ (k₂ ⋆ ψ)) x = (k₂ ⋆ (k₁ ⋆ ψ)) x := by
  have hae : (k₁ ⋆ (k₂ ⋆ ψ)) =ᵐ[volume] (k₂ ⋆ (k₁ ⋆ ψ)) := by
    refine ae_eq_of_fourier_eq
      (integrable_convolution_real hk₁ (integrable_convolution_real hk₂ hψ_int))
      (integrable_convolution_real hk₂ (integrable_convolution_real hk₁ hψ_int)) fun ξ => ?_
    rw [fourier_convolution_real hk₁ (integrable_convolution_real hk₂ hψ_int),
      fourier_convolution_real hk₂ hψ_int,
      fourier_convolution_real hk₂ (integrable_convolution_real hk₁ hψ_int),
      fourier_convolution_real hk₁ hψ_int]
    ring
  have hc1 := continuous_convolution_of_integrable_of_bdd_continuous hk₁
    (continuous_convolution_of_integrable_of_bdd_continuous hk₂ hψ_cont M hM) _
    (abs_convolution_le_of_bdd hk₂ hψ_cont hM)
  have hc2 := continuous_convolution_of_integrable_of_bdd_continuous hk₂
    (continuous_convolution_of_integrable_of_bdd_continuous hk₁ hψ_cont M hM) _
    (abs_convolution_le_of_bdd hk₁ hψ_cont hM)
  exact fun x => congr_fun ((hc1.ae_eq_iff_eq volume hc2).1 hae) x

/-- Pointwise deterministic kernel identity:
`K_u ⋆ (ψ - Δ ψ) = (K_u - Δ K_u) ⋆ ψ` for `u > 0` and `ψ ∈ C_c²`. -/
theorem heatKernel_conv_sub_laplacian_eq {u : ℝ} (hu : 0 < u)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hcψ : HasCompactSupport ψ) :
    (heatKernel u ⋆ fun y => ψ y - Δ ψ y) =
      (fun z : E => heatKernel u z - Δ (heatKernel u : E → ℝ) z) ⋆ ψ := by
  obtain ⟨M, hM⟩ := hψ.continuous.bounded_above_of_compact_support hcψ
  have hM' : ∀ y : E, ‖ψ y‖ ≤ M := hM
  have h1 : Δ (heatKernel u ⋆ ψ) = heatKernel u ⋆ Δ ψ :=
    hcψ.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_heatKernel hu).locallyIntegrable hψ
  have h2 : Δ (heatKernel u ⋆ ψ) = Δ (heatKernel u : E → ℝ) ⋆ ψ :=
    funext fun x =>
      laplacian_heatKernel_convolution hu hψ.continuous.aestronglyMeasurable (ae_of_all _ hM') x
  ext x
  have hKψ_int : Integrable (fun y : E => heatKernel u y * ψ (x - y)) volume :=
    ((integrable_heatKernel hu).norm.mul_const M).mono'
      ((contDiff_heatKernel (k := ⊤) u).continuous.aestronglyMeasurable.mul
        (hψ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hu y).le]
        exact mul_le_mul_of_nonneg_left (hM' _) (heatKernel_pos hu y).le)
  have hKΔψ_int : Integrable (fun y : E => heatKernel u y * Δ ψ (x - y)) volume := by
    obtain ⟨M₂, hM₂⟩ := hψ.continuous_laplacian.bounded_above_of_compact_support hcψ.laplacian
    exact ((integrable_heatKernel hu).norm.mul_const M₂).mono'
      ((contDiff_heatKernel (k := ⊤) u).continuous.aestronglyMeasurable.mul
        (hψ.continuous_laplacian.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hu y).le]
        exact mul_le_mul_of_nonneg_left (hM₂ _) (heatKernel_pos hu y).le)
  have hΔK_int : Integrable (Δ (heatKernel u : E → ℝ)) volume := by
    have hlap : Δ (heatKernel u : E → ℝ) = fun z =>
        ∑ i, iteratedFDeriv ℝ 2 (heatKernel u : E → ℝ) z
          ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] :=
      InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis (heatKernel u : E → ℝ)
    rw [hlap]
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    have hi : Integrable (iteratedFDeriv ℝ 2 (heatKernel u : E → ℝ)) volume :=
      integrable_iteratedFDeriv_heatKernel hu 2
    refine hi.norm.mono'
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ
        ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]).continuous.comp
        ((contDiff_heatKernel (k := ⊤) u).continuous_iteratedFDeriv
          (by simp))).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    have hbd := ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ 2 (heatKernel u : E → ℝ) z)
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i]
    have hprod :
        ∏ j : Fin 2, ‖(![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] : Fin 2 → E) j‖ =
          1 := by
      simp [Fin.prod_univ_two, (stdOrthonormalBasis ℝ E).orthonormal.1 i]
    simpa [hprod] using hbd
  have hΔKψ_int : Integrable (fun y : E => Δ (heatKernel u : E → ℝ) y * ψ (x - y)) volume :=
    (hΔK_int.norm.mul_const M).mono'
      (hΔK_int.aestronglyMeasurable.mul
        (hψ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM' _) (norm_nonneg _))
  have hlhs : (heatKernel u ⋆ fun y => ψ y - Δ ψ y) x =
      (heatKernel u ⋆ ψ) x - (heatKernel u ⋆ Δ ψ) x := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_sub]
    exact integral_sub hKψ_int hKΔψ_int
  have hrhs : ((fun z : E => heatKernel u z - Δ (heatKernel u : E → ℝ) z) ⋆ ψ) x =
      (heatKernel u ⋆ ψ) x - (Δ (heatKernel u : E → ℝ) ⋆ ψ) x := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_mul]
    exact integral_sub hKψ_int hΔKψ_int
  rw [hlhs, hrhs, ← h1, h2]

/-- Pointwise commutation of `G_{1 - δ}` and `N_u` on compactly supported continuous `ψ`:
`G_{1 - δ} ⋆ (N_u ⋆ ψ) = N_u ⋆ (G_{1 - δ} ⋆ ψ)`. -/
theorem besselKernel_conv_stochasticHalfKernel_comm {d : ℕ} {δ u : ℝ}
    (hδ1 : δ < 1) (hu : 0 < u) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ_cont : Continuous ψ) (hcψ : HasCompactSupport ψ) :
    ∀ x : EuclideanSpace ℝ (Fin d),
      (besselKernel (1 - δ) ⋆ (stochasticHalfKernel d u ⋆ ψ)) x =
        (stochasticHalfKernel d u ⋆ (besselKernel (1 - δ) ⋆ ψ)) x := by
  obtain ⟨M, hM⟩ := hψ_cont.bounded_above_of_compact_support hcψ
  exact convolution_assoc_comm_real
    (integrable_besselKernel (sub_pos.2 hδ1))
    (integrable_stochasticHalfKernel hu)
    (hψ_cont.integrable_of_hasCompactSupport hcψ)
    hψ_cont (fun y => by simpa [Real.norm_eq_abs] using hM y)

end KernelCommutation

/-! ### Section 4: $L^q$ density of Bessel duality ranges -/

section DualityRangeDensity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise inversion `R_δ ⋆ (2 (G_δ ⋆ (K_ε ⋆ ρ)) - Δ (G_δ ⋆ (K_ε ⋆ ρ))) = K_ε ⋆ ρ`
for `0 < δ < 2`, `ε > 0`, and `ρ ∈ C_c^∞(E)`. -/
private theorem besselDualityKernel_conv_two_sub_laplacian_bessel_heat {δ ε : ℝ}
    (hδ0 : 0 < δ) (hδ2 : δ < 2) (hε : 0 < ε)
    {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ) :
    ∀ x : E, (besselDualityKernel δ ⋆
      (besselKernel δ ⋆ (heatKernel ε ⋆ fun y => 2 * ρ y - Δ ρ y))) x = (heatKernel ε ⋆ ρ) x := by
  set ρ₂ : E → ℝ := fun y => 2 * ρ y - Δ ρ y
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by simp)
  have hρ₂_cont : Continuous ρ₂ :=
    (continuous_const.mul hρ.continuous).sub hρ2.continuous_laplacian
  have hρ₂_cs : HasCompactSupport ρ₂ := hcρ.mul_left.sub hcρ.laplacian
  have hρ₂_int : Integrable ρ₂ volume := hρ₂_cont.integrable_of_hasCompactSupport hρ₂_cs
  have hρ_int : Integrable ρ volume := hρ.continuous.integrable_of_hasCompactSupport hcρ
  have hR := integrable_besselDualityKernel (E := E) hδ0 hδ2
  have hG := integrable_besselKernel (E := E) hδ0
  have hK := integrable_heatKernel (E := E) hε
  have hG2_2 := integrable_shiftedBesselKernel (E := E) zero_lt_two zero_lt_two
  have hae : (besselDualityKernel δ ⋆ (besselKernel δ ⋆ (heatKernel ε ⋆ ρ₂))) =ᵐ[volume]
      (heatKernel ε ⋆ ρ) := by
    refine ae_eq_of_fourier_eq
      (integrable_convolution_real hR
        (integrable_convolution_real hG (integrable_convolution_real hK hρ₂_int)))
      (integrable_convolution_real hK hρ_int) fun ξ => ?_
    have h2 : shiftedBesselKernel 2 2 ⋆ ρ₂ = ρ := by
      ext x
      have h := shiftedBesselKernel_two_conv_sub_laplacian zero_lt_two hρ2 hcρ x
      rw [convolution_lsmul_swap]; simpa [ρ₂] using h
    have hf2 : 𝓕 (fun x : E => (shiftedBesselKernel 2 2 x : ℂ)) ξ *
        𝓕 (fun x : E => (ρ₂ x : ℂ)) ξ = 𝓕 (fun x : E => (ρ x : ℂ)) ξ := by
      rw [← fourier_convolution_real hG2_2 hρ₂_int, h2]
    rw [fourier_shiftedBesselKernel zero_lt_two zero_lt_two] at hf2
    set c : ℝ := 4 * π ^ 2 * ‖ξ‖ ^ 2
    have h1c : 0 < 1 + c := by positivity
    rw [show -((2 : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one] at hf2
    rw [fourier_convolution_real hR
        (integrable_convolution_real hG (integrable_convolution_real hK hρ₂_int)),
      fourier_convolution_real hG (integrable_convolution_real hK hρ₂_int),
      fourier_convolution_real hK hρ₂_int, fourier_convolution_real hK hρ_int,
      fourier_besselDualityKernel hδ0 hδ2, fourier_besselKernel hδ0]
    have hcancel : ((1 + c) ^ (δ / 2) / (2 + c)) * (1 + c) ^ (-(δ / 2)) = (2 + c)⁻¹ := by
      rw [div_eq_mul_inv, mul_right_comm, ← Real.rpow_add h1c, add_neg_cancel, Real.rpow_zero,
        one_mul]
    calc (((1 + c) ^ (δ / 2) / (2 + c) : ℝ) : ℂ) *
            ((((1 + c) ^ (-(δ / 2)) : ℝ) : ℂ) *
              (𝓕 (fun x : E => (heatKernel ε x : ℂ)) ξ * 𝓕 (fun x : E => (ρ₂ x : ℂ)) ξ))
        = 𝓕 (fun x : E => (heatKernel ε x : ℂ)) ξ *
            (((((1 + c) ^ (δ / 2) / (2 + c)) * (1 + c) ^ (-(δ / 2)) : ℝ) : ℂ) *
              𝓕 (fun x : E => (ρ₂ x : ℂ)) ξ) := by rw [Complex.ofReal_mul]; ring
      _ = 𝓕 (fun x : E => (heatKernel ε x : ℂ)) ξ *
            ((((2 + c)⁻¹ : ℝ) : ℂ) * 𝓕 (fun x : E => (ρ₂ x : ℂ)) ξ) := by rw [hcancel]
      _ = 𝓕 (fun x : E => (heatKernel ε x : ℂ)) ξ * 𝓕 (fun x : E => (ρ x : ℂ)) ξ := by rw [hf2]
  obtain ⟨M₂, hM₂⟩ := hρ₂_cont.bounded_above_of_compact_support hρ₂_cs
  obtain ⟨M₀, hM₀⟩ := hρ.continuous.bounded_above_of_compact_support hcρ
  have hM₂' : ∀ x : E, |ρ₂ x| ≤ M₂ := fun x => by simpa [Real.norm_eq_abs] using hM₂ x
  have hM₀' : ∀ x : E, |ρ x| ≤ M₀ := fun x => by simpa [Real.norm_eq_abs] using hM₀ x
  have hcK₂ := continuous_convolution_of_integrable_of_bdd_continuous hK hρ₂_cont M₂ hM₂'
  have hcGK₂ := continuous_convolution_of_integrable_of_bdd_continuous hG hcK₂ _
    (abs_convolution_le_of_bdd hK hρ₂_cont hM₂')
  have hcL := continuous_convolution_of_integrable_of_bdd_continuous hR hcGK₂ _
    (abs_convolution_le_of_bdd hG hcK₂ (abs_convolution_le_of_bdd hK hρ₂_cont hM₂'))
  have hcR := continuous_convolution_of_integrable_of_bdd_continuous hK hρ.continuous M₀ hM₀'
  exact fun x => congr_fun ((hcL.ae_eq_iff_eq volume hcR).1 hae) x

/-- **$L^q$ density of the Bessel duality range (`0 < δ < 2`)**: for every `ρ ∈ C_c^∞(E)`,
`ε > 0`, and `1 ≤ q < ∞`, `K_ε ⋆ ρ` is an `L^q` limit of `R_δ ⋆ (2 φ_n - Δ φ_n)` with
`φ_n ∈ C_c^∞(E)`. -/
theorem exists_compactSmooth_tendsto_besselDualityKernel_conv {δ ε q : ℝ}
    (hδ0 : 0 < δ) (hδ2 : δ < 2) (hε : 0 < ε) (hq : 1 ≤ q)
    {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ) :
    ∃ φ : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n : ℕ =>
        eLpNorm (fun x : E => (besselDualityKernel δ ⋆ fun y => 2 * φ n y - Δ (φ n) y) x -
          (heatKernel ε ⋆ ρ) x) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := by simp [hq0]
  have hq_netop : ENNReal.ofReal q ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  obtain ⟨χ, C, α, hC, hα, hχ_test, hχ_bd⟩ :=
    exists_heatTestCutoff_uniform_bounds hρ hcρ hε le_rfl
  obtain ⟨_, hη_ex⟩ := exists_forall_contDiff_cutoff_ball_norm_laplacian_le (E := E)
  choose η hη_cd hη_cs hη_one _ _ _ hη_Icc using fun n : ℕ => hη_ex ((n : ℝ) + 1) (by positivity)
  set Gδ : E → ℝ := besselKernel δ
  have hGδ : Integrable Gδ volume := integrable_besselKernel hδ0
  have hRδ : Integrable (besselDualityKernel δ : E → ℝ) volume :=
    integrable_besselDualityKernel hδ0 hδ2
  set g : ℕ → E → ℝ := fun n x => χ n x * (heatKernel ε ⋆ ρ) x
  set k : ℕ → E → ℝ := fun n x => η n x * Gδ x
  set φ : ℕ → E → ℝ := fun n => k n ⋆ g n
  have hk_int : ∀ n, Integrable (k n) volume := fun n =>
    hGδ.norm.mono' ((hη_cd n).continuous.aestronglyMeasurable.mul hGδ.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_of_nonneg (hη_Icc n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hη_Icc n x).2)
  have hφ_test : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) := fun n => by
    obtain ⟨hg_cd, hg_cs, _, _⟩ := hχ_bd n ε ⟨le_rfl, le_rfl⟩
    refine ⟨hg_cs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
      (hk_int n).locallyIntegrable hg_cd, ?_⟩
    exact ((hη_cs n).mul_right).convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg_cs
  refine ⟨φ, hφ_test, ?_⟩
  set g₂ : ℕ → E → ℝ := fun n y => 2 * g n y - Δ (g n) y
  have h2sub : ∀ n : ℕ, (fun y : E => 2 * φ n y - Δ (φ n) y) = k n ⋆ g₂ n := fun n => by
    obtain ⟨hg_cd, hg_cs, _, _⟩ := hχ_bd n ε ⟨le_rfl, le_rfl⟩
    have hlap : Δ (φ n) = k n ⋆ Δ (g n) :=
      hg_cs.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (hk_int n).locallyIntegrable (hg_cd.of_le (by simp))
    ext x; rw [hlap]
    simp only [φ, g₂, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have h1 : Integrable (fun t : E => k n t * (2 * g n (x - t))) volume := by
      obtain ⟨M, hM⟩ := hg_cd.continuous.bounded_above_of_compact_support hg_cs
      exact ((hk_int n).norm.mul_const (2 * M)).mono'
        ((hk_int n).aestronglyMeasurable.mul
          (continuous_const.mul (hg_cd.continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          calc ‖k n t * (2 * g n (x - t))‖
              = ‖k n t‖ * (2 * ‖g n (x - t)‖) := by
                rw [norm_mul (k n t), norm_mul (2 : ℝ), Real.norm_of_nonneg two_pos.le]
            _ ≤ ‖k n t‖ * (2 * M) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hM _) two_pos.le) (norm_nonneg _))
    have h2 : Integrable (fun t : E => k n t * Δ (g n) (x - t)) volume := by
      obtain ⟨M, hM⟩ :=
        (hg_cd.of_le (by simp)).continuous_laplacian.bounded_above_of_compact_support
          hg_cs.laplacian
      exact ((hk_int n).norm.mul_const M).mono'
        ((hk_int n).aestronglyMeasurable.mul
          ((hg_cd.of_le (by simp)).continuous_laplacian.comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
    rw [show (fun t : E => k n t * (2 * g n (x - t) - Δ (g n) (x - t))) =
        fun t => k n t * (2 * g n (x - t)) - k n t * Δ (g n) (x - t) by ext t; ring,
      integral_sub h1 h2, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun t => by ring)
  set ψ₂ : E → ℝ := heatKernel ε ⋆ fun y => 2 * ρ y - Δ ρ y
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by simp)
  have hρ₂_cont : Continuous (fun y : E => 2 * ρ y - Δ ρ y) :=
    (continuous_const.mul hρ.continuous).sub hρ2.continuous_laplacian
  have hρ₂_cs : HasCompactSupport (fun y : E => 2 * ρ y - Δ ρ y) := hcρ.mul_left.sub hcρ.laplacian
  obtain ⟨M₂, hM₂⟩ := hρ₂_cont.bounded_above_of_compact_support hρ₂_cs
  have hψ₂_cont : Continuous ψ₂ :=
    continuous_convolution_of_integrable_of_bdd_continuous (integrable_heatKernel hε) hρ₂_cont M₂
      (fun x => by simpa [Real.norm_eq_abs] using hM₂ x)
  have hψ₂_bdd : ∀ x : E, |ψ₂ x| ≤ M₂ := fun x => by
    have h := norm_heatKernel_convolution_le (E := E) hε (ae_of_all _ hM₂) x
    simpa [Real.norm_eq_abs] using h
  have hψ₂_int : Integrable ψ₂ volume :=
    integrable_convolution_real (integrable_heatKernel hε)
      (hρ₂_cont.integrable_of_hasCompactSupport hρ₂_cs)
  have hψ₂_memLp : MemLp ψ₂ (ENNReal.ofReal q) volume := by
    change eLpNorm ψ₂ (ENNReal.ofReal q) volume < (⊤ : ℝ≥0∞)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 hq_netop hψ₂_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    have hint_q : Integrable (fun x : E => |ψ₂ x| ^ q) volume := by
      have hM₂_nn : 0 ≤ M₂ := (abs_nonneg (ψ₂ 0)).trans (hψ₂_bdd 0)
      refine (hψ₂_int.norm.const_mul (M₂ ^ (q - 1))).mono'
        ((hψ₂_cont.abs.rpow_const fun _ => Or.inr hq0.le).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q), Real.norm_eq_abs]
      by_cases hx0 : |ψ₂ x| = 0
      · rw [hx0, Real.zero_rpow hq0.ne', mul_zero]
      · have hpos : 0 < |ψ₂ x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx0)
        calc |ψ₂ x| ^ q = |ψ₂ x| ^ (q - 1) * |ψ₂ x| := by
              rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
          _ ≤ M₂ ^ (q - 1) * |ψ₂ x| :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (abs_nonneg _) (hψ₂_bdd x) (by linarith)) hpos.le
    have hfin : ∫⁻ x : E, ‖ψ₂ x‖ₑ ^ q < (⊤ : ℝ≥0∞) := by
      have heq : ∫⁻ x : E, ‖ψ₂ x‖ₑ ^ q = ENNReal.ofReal (∫ x : E, |ψ₂ x| ^ q) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_q
          (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) q)]
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le, ← ofReal_norm, Real.norm_eq_abs]
      rw [heq]; exact ENNReal.ofReal_lt_top
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin.ne
  have hψ₂_eq : (heatKernel ε ⋆ ρ) = besselDualityKernel δ ⋆ (Gδ ⋆ ψ₂) := by
    ext x; exact (besselDualityKernel_conv_two_sub_laplacian_bessel_heat hδ0 hδ2 hε hρ hcρ x).symm
  have hψ₂_split : ∀ x : E, ψ₂ x = 2 * (heatKernel ε ⋆ ρ) x - (heatKernel ε ⋆ Δ ρ) x := fun x => by
    simp only [ψ₂, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, mul_sub]
    obtain ⟨Mρ, hMρ⟩ := hρ.continuous.bounded_above_of_compact_support hcρ
    obtain ⟨MΔ, hMΔ⟩ := hρ2.continuous_laplacian.bounded_above_of_compact_support hcρ.laplacian
    have h1 : Integrable (fun y : E => heatKernel ε y * (2 * ρ (x - y))) volume :=
      ((integrable_heatKernel hε).norm.mul_const (2 * Mρ)).mono'
        ((contDiff_heatKernel (k := ⊤) ε).continuous.aestronglyMeasurable.mul
          (continuous_const.mul (hρ.continuous.comp
            (continuous_const.sub continuous_id))).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (heatKernel_pos hε y).le,
            Real.norm_of_nonneg two_pos.le]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hMρ _) two_pos.le) (heatKernel_pos hε y).le)
    have h2 : Integrable (fun y : E => heatKernel ε y * Δ ρ (x - y)) volume :=
      ((integrable_heatKernel hε).norm.mul_const MΔ).mono'
        ((contDiff_heatKernel (k := ⊤) ε).continuous.aestronglyMeasurable.mul
          (hρ2.continuous_laplacian.comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hε y).le]
          exact mul_le_mul_of_nonneg_left (hMΔ _) (heatKernel_pos hε y).le)
    rw [integral_sub h1 h2, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hg₂_diff : Tendsto (fun n : ℕ =>
      eLpNorm (g₂ n - ψ₂) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
    have htail := tendsto_eLpNorm_tail_gaussian (E := E) (C := 3 * C) (by positivity) hα hq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
      (fun _ => bot_le) fun n => ?_
    obtain ⟨hg_cd, hg_cs, hbd0, hbd2⟩ := hχ_bd n ε ⟨le_rfl, le_rfl⟩
    have hg₂_cont : Continuous (g₂ n) :=
      (continuous_const.mul hg_cd.continuous).sub (hg_cd.of_le (by simp)).continuous_laplacian
    refine eLpNorm_mono_ae (hg₂_cont.sub hψ₂_cont).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply, Real.norm_eq_abs, g₂, hψ₂_split x]
    have h1 := hbd0 x; have h2 := hbd2 x
    by_cases hx : x ∈ (Metric.ball (0 : E) ((n : ℝ) + 1))ᶜ
    · rw [Set.indicator_of_mem hx] at h1 h2 ⊢
      have htri : |2 * g n x - Δ (g n) x - (2 * (heatKernel ε ⋆ ρ) x - (heatKernel ε ⋆ Δ ρ) x)| ≤
          2 * |g n x - (heatKernel ε ⋆ ρ) x| + |Δ (g n) x - (heatKernel ε ⋆ Δ ρ) x| := by
        have hrew : 2 * g n x - Δ (g n) x - (2 * (heatKernel ε ⋆ ρ) x - (heatKernel ε ⋆ Δ ρ) x) =
            2 * (g n x - (heatKernel ε ⋆ ρ) x) + (-(Δ (g n) x - (heatKernel ε ⋆ Δ ρ) x)) := by ring
        rw [hrew]
        calc |2 * (g n x - (heatKernel ε ⋆ ρ) x) + -(Δ (g n) x - (heatKernel ε ⋆ Δ ρ) x)|
            ≤ |2 * (g n x - (heatKernel ε ⋆ ρ) x)| + |-(Δ (g n) x - (heatKernel ε ⋆ Δ ρ) x)| :=
              abs_add_le _ _
          _ = 2 * |g n x - (heatKernel ε ⋆ ρ) x| + |Δ (g n) x - (heatKernel ε ⋆ Δ ρ) x| := by
              rw [abs_mul, abs_of_pos two_pos, abs_neg]
      rw [abs_of_nonneg (show 0 ≤ 3 * C * Real.exp (-α * ‖x‖ ^ 2) by positivity)]
      linarith
    · rw [Set.indicator_of_notMem hx] at h1 h2 ⊢
      have hz1 : g n x - (heatKernel ε ⋆ ρ) x = 0 := abs_nonpos_iff.1 h1
      have hz2 : Δ (g n) x - (heatKernel ε ⋆ Δ ρ) x = 0 := abs_nonpos_iff.1 h2
      have h0 : 2 * g n x - Δ (g n) x -
          (2 * (heatKernel ε ⋆ ρ) x - (heatKernel ε ⋆ Δ ρ) x) = 0 := by
        linarith
      rw [h0, abs_zero]
  have hk_diff : Tendsto (fun n : ℕ => eLpNorm (k n - Gδ) 1 volume) atTop (𝓝 0) := by
    have hint_lim : Tendsto (fun n : ℕ => ∫ x : E, |k n x - Gδ x|) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : E, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x => ‖Gδ x‖)
        (fun n => continuous_abs.comp_aestronglyMeasurable
          ((hk_int n).sub hGδ).aestronglyMeasurable)
        hGδ.norm (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_eq_abs]
        have hIcc := hη_Icc n x
        have h1 : |η n x - 1| ≤ 1 := abs_le.2 ⟨by linarith [hIcc.1], by linarith [hIcc.2]⟩
        calc |η n x * Gδ x - Gδ x| = |η n x - 1| * |Gδ x| := by rw [← abs_mul]; congr 1; ring
          _ ≤ 1 * |Gδ x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ = |Gδ x| := one_mul _
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (Nat.floor ‖x‖)] with n hn
        have hx : ‖x‖ < (n : ℝ) + 1 := by
          have h1 : (Nat.floor ‖x‖ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          linarith [Nat.lt_floor_add_one ‖x‖]
        have h1 : η n x = 1 := (hη_one n x hx).eq_of_nhds
        simp [k, h1]
    have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hint_lim
    simp only [Function.comp_def, ENNReal.ofReal_zero] at hof
    refine hof.congr fun n => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm ((hk_int n).sub hGδ).aestronglyMeasurable]
    have hrew : (fun x : E => |k n x - Gδ x|) = fun x => |(k n - Gδ) x| := rfl
    rw [hrew, ofReal_integral_eq_lintegral_ofReal ((hk_int n).sub hGδ).abs
      (Eventually.of_forall fun _ => abs_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
  set CR : ℝ≥0∞ := eLpNorm (besselDualityKernel δ : E → ℝ) 1 (volume : Measure E)
  set CG : ℝ≥0∞ := eLpNorm Gδ 1 volume
  set Cψ : ℝ≥0∞ := eLpNorm ψ₂ (ENNReal.ofReal q) volume
  have hCR_top : CR ≠ (⊤ : ℝ≥0∞) := (memLp_one_iff_integrable.2 hRδ).eLpNorm_lt_top.ne
  have hCG_top : CG ≠ (⊤ : ℝ≥0∞) := (memLp_one_iff_integrable.2 hGδ).eLpNorm_lt_top.ne
  have hCψ_top : Cψ ≠ (⊤ : ℝ≥0∞) := hψ₂_memLp.eLpNorm_lt_top.ne
  have hbound_lim : Tendsto (fun n : ℕ =>
      CR * (CG * eLpNorm (g₂ n - ψ₂) (ENNReal.ofReal q) volume +
        eLpNorm (k n - Gδ) 1 volume * Cψ)) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul hg₂_diff (Or.inr hCG_top)
    have h2 := ENNReal.Tendsto.mul_const hk_diff (Or.inr hCψ_top)
    have h3 := ENNReal.Tendsto.const_mul (h1.add h2) (Or.inr hCR_top)
    simpa [mul_zero, zero_mul, add_zero] using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
    (fun _ => bot_le) fun n => ?_
  have hsplit_eq : (fun x : E => (besselDualityKernel δ ⋆ fun y => 2 * φ n y - Δ (φ n) y) x -
      (heatKernel ε ⋆ ρ) x) =
      besselDualityKernel δ ⋆ (k n ⋆ (g₂ n - ψ₂) + (k n - Gδ) ⋆ ψ₂) := by
    rw [h2sub n, hψ₂_eq]
    obtain ⟨hg_cd, hg_cs, _, _⟩ := hχ_bd n ε ⟨le_rfl, le_rfl⟩
    have hg₂_cont : Continuous (g₂ n) :=
      (continuous_const.mul hg_cd.continuous).sub (hg_cd.of_le (by simp)).continuous_laplacian
    have hg₂_cs : HasCompactSupport (g₂ n) := hg_cs.mul_left.sub hg_cs.laplacian
    obtain ⟨Mg, hMg⟩ := hg₂_cont.bounded_above_of_compact_support hg₂_cs
    have hconv_k_g₂ : ∀ x : E, (k n ⋆ g₂ n) x - (Gδ ⋆ ψ₂) x =
        (k n ⋆ (g₂ n - ψ₂)) x + ((k n - Gδ) ⋆ ψ₂) x := fun x => by
      have ha : Integrable (fun t : E => k n t * g₂ n (x - t)) volume :=
        ((hk_int n).norm.mul_const Mg).mono'
          ((hk_int n).aestronglyMeasurable.mul
            (hg₂_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun t => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hMg _) (norm_nonneg _))
      have hb : Integrable (fun t : E => k n t * ψ₂ (x - t)) volume :=
        ((hk_int n).norm.mul_const M₂).mono'
          ((hk_int n).aestronglyMeasurable.mul
            (hψ₂_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun t => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hψ₂_bdd _) (abs_nonneg _))
      have hc : Integrable (fun t : E => Gδ t * ψ₂ (x - t)) volume :=
        (hGδ.norm.mul_const M₂).mono'
          (hGδ.aestronglyMeasurable.mul
            (hψ₂_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun t => by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hψ₂_bdd _) (abs_nonneg _))
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.sub_apply]
      rw [show (fun t => k n t * (g₂ n (x - t) - ψ₂ (x - t))) =
          fun t => k n t * g₂ n (x - t) - k n t * ψ₂ (x - t) by ext t; ring,
        show (fun t => (k n t - Gδ t) * ψ₂ (x - t)) =
          fun t => k n t * ψ₂ (x - t) - Gδ t * ψ₂ (x - t) by ext t; ring,
        integral_sub ha hb, integral_sub hb hc]
      ring
    ext x
    have hkg_bdd : ∀ y : E, |(k n ⋆ g₂ n) y| ≤ Mg * ∫ t, |k n t| := fun y =>
      abs_convolution_le_of_bdd (hk_int n) hg₂_cont
        (fun z => by simpa [Real.norm_eq_abs] using hMg z) y
    have hGψ_bdd : ∀ y : E, |(Gδ ⋆ ψ₂) y| ≤ M₂ * ∫ t, |Gδ t| := fun y =>
      abs_convolution_le_of_bdd hGδ hψ₂_cont hψ₂_bdd y
    have h1 : Integrable (fun t : E => besselDualityKernel δ t * (k n ⋆ g₂ n) (x - t)) volume :=
      (hRδ.norm.mul_const (Mg * ∫ t, |k n t|)).mono'
        (hRδ.aestronglyMeasurable.mul
          ((continuous_convolution_of_integrable_of_bdd_continuous (hk_int n) hg₂_cont Mg
            (fun z => by simpa [Real.norm_eq_abs] using hMg z)).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hkg_bdd _) (abs_nonneg _))
    have h2 : Integrable (fun t : E => besselDualityKernel δ t * (Gδ ⋆ ψ₂) (x - t)) volume :=
      (hRδ.norm.mul_const (M₂ * ∫ t, |Gδ t|)).mono'
        (hRδ.aestronglyMeasurable.mul
          ((continuous_convolution_of_integrable_of_bdd_continuous hGδ hψ₂_cont M₂ hψ₂_bdd).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Eventually.of_forall fun t => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hGψ_bdd _) (abs_nonneg _))
    rw [convolution_def, convolution_def, convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.add_apply]
    rw [← integral_sub h1 h2]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← mul_sub, hconv_k_g₂ (x - t)]
  rw [hsplit_eq]
  have hg₂_sub_meas : AEStronglyMeasurable (g₂ n - ψ₂) volume :=
    (((continuous_const.mul (hχ_bd n ε ⟨le_rfl, le_rfl⟩).1.continuous).sub
      ((hχ_bd n ε ⟨le_rfl, le_rfl⟩).1.of_le (by simp)).continuous_laplacian).sub
      hψ₂_cont).aestronglyMeasurable
  have hm_a : AEStronglyMeasurable (k n ⋆ (g₂ n - ψ₂)) volume :=
    (hk_int n).aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hg₂_sub_meas
  have hm_b : AEStronglyMeasurable ((k n - Gδ) ⋆ ψ₂) volume :=
    ((hk_int n).sub hGδ).aestronglyMeasurable.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      hψ₂_cont.aestronglyMeasurable
  have hk_le_G : eLpNorm (k n) 1 volume ≤ CG :=
    eLpNorm_mono_ae (hk_int n).aestronglyMeasurable (Eventually.of_forall fun x => by
      dsimp only [k]
      rw [norm_mul, Real.norm_of_nonneg (hη_Icc n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hη_Icc n x).2)
  have hY0 := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
    hRδ.aestronglyMeasurable (hm_a.add hm_b) hq1
  have hY1 := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
    (hk_int n).aestronglyMeasurable hg₂_sub_meas hq1
  have hY2 := MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
    ((hk_int n).sub hGδ).aestronglyMeasurable hψ₂_cont.aestronglyMeasurable hq1
  have hlsmul : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a =>
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => by simp [norm_mul])
  have hstep1 : eLpNorm (k n ⋆ (g₂ n - ψ₂)) (ENNReal.ofReal q) volume ≤
      CG * eLpNorm (g₂ n - ψ₂) (ENNReal.ofReal q) volume := by
    refine hY1.trans ?_
    calc ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ * eLpNorm (k n) 1 volume *
            eLpNorm (g₂ n - ψ₂) (ENNReal.ofReal q) volume
        ≤ 1 * CG * eLpNorm (g₂ n - ψ₂) (ENNReal.ofReal q) volume := by gcongr
      _ = CG * eLpNorm (g₂ n - ψ₂) (ENNReal.ofReal q) volume := by rw [one_mul]
  have hstep2 : eLpNorm ((k n - Gδ) ⋆ ψ₂) (ENNReal.ofReal q) volume ≤
      eLpNorm (k n - Gδ) 1 volume * Cψ := by
    refine hY2.trans ?_
    calc ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ * eLpNorm (k n - Gδ) 1 volume * Cψ
        ≤ 1 * eLpNorm (k n - Gδ) 1 volume * Cψ := by gcongr
      _ = eLpNorm (k n - Gδ) 1 volume * Cψ := by rw [one_mul]
  calc eLpNorm (besselDualityKernel δ ⋆ (k n ⋆ (g₂ n - ψ₂) + (k n - Gδ) ⋆ ψ₂))
          (ENNReal.ofReal q) volume
      ≤ ‖ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)‖ₑ * CR *
          eLpNorm (k n ⋆ (g₂ n - ψ₂) + (k n - Gδ) ⋆ ψ₂) (ENNReal.ofReal q) volume := hY0
    _ ≤ 1 * CR * (eLpNorm (k n ⋆ (g₂ n - ψ₂)) (ENNReal.ofReal q) volume +
          eLpNorm ((k n - Gδ) ⋆ ψ₂) (ENNReal.ofReal q) volume) := by
        have hadd := eLpNorm_add_le (f := k n ⋆ (g₂ n - ψ₂)) (g := (k n - Gδ) ⋆ ψ₂)
          (μ := volume) hq1
        gcongr
    _ ≤ CR * (CG * eLpNorm (g₂ n - ψ₂) (ENNReal.ofReal q) volume +
          eLpNorm (k n - Gδ) 1 volume * Cψ) := by
        rw [one_mul]; gcongr

/-- **$L^q$ density of the endpoint Bessel duality range (`δ = 1`)**: for every `ρ ∈ C_c^∞(E)`,
`ε > 0`, and `1 ≤ q < ∞`, `K_ε ⋆ ρ` is an `L^q` limit of `G_1 ⋆ (φ_n - Δ φ_n)` with
`φ_n ∈ C_c^∞(E)`. -/
theorem exists_compactSmooth_tendsto_besselKernel_one_conv {ε q : ℝ}
    (hε : 0 < ε) (hq : 1 ≤ q)
    {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hcρ : HasCompactSupport ρ) :
    ∃ φ : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n : ℕ =>
        eLpNorm (fun x : E => (besselKernel 1 ⋆ fun y => φ n y - Δ (φ n) y) x -
          (heatKernel ε ⋆ ρ) x) (ENNReal.ofReal q) volume) atTop (𝓝 0) := by
  obtain ⟨φ, hφ_test, hlim⟩ :=
    exists_compactSmooth_tendsto_besselDualityKernel_conv zero_lt_one one_lt_two hε hq hρ hcρ
  refine ⟨φ, hφ_test, hlim.congr fun n => ?_⟩
  congr 1; ext x
  rw [besselDualityKernel_one_conv_two_sub_laplacian
    ((hφ_test n).1.of_le (by simp)) (hφ_test n).2 x]

end DualityRangeDensity

/-! ### Section 5: Countable $C_c^\infty$ separating family -/

section SeparatingFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- There exists a countable family `Ψ : ℕ → E → ℝ` of smooth compactly supported test functions
separating locally integrable functions: if `LocallyIntegrable h volume` and `∫ h * Ψ n = 0` for
all `n : ℕ`, then `h =ᵐ[volume] 0`. -/
theorem exists_countable_compactSmooth_separating :
    ∃ Ψ : ℕ → E → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (Ψ n) ∧ HasCompactSupport (Ψ n)) ∧
      ∀ h : E → ℝ, LocallyIntegrable h volume →
        (∀ n : ℕ, ∫ x : E, h x * Ψ n x = 0) → h =ᵐ[volume] 0 := by
  classical
  let bump (K : ℕ) : ContDiffBump (0 : E) :=
    ⟨(K : ℝ) + 1, (K : ℝ) + 2, by positivity, by linarith⟩
  let seq (K : ℕ) : ℕ → C(Metric.closedBall (0 : E) ((K : ℝ) + 2), ℝ) :=
    TopologicalSpace.denseSeq C(Metric.closedBall (0 : E) ((K : ℝ) + 2), ℝ)
  let ext (K j : ℕ) (x : E) : ℝ :=
    if hx : x ∈ Metric.closedBall (0 : E) ((K : ℝ) + 2) then seq K j ⟨x, hx⟩ else 0
  let fam (p : ℕ × ℕ × ℕ) (x : E) : ℝ :=
    bump p.1 x * (heatKernel (1 / ((p.2.2 : ℝ) + 1)) ⋆ ext p.1 p.2.1) x
  have hext_bdd : ∀ K j : ℕ, ∃ M : ℝ, ∀ x : E, ‖ext K j x‖ ≤ M := fun K j => by
    refine ⟨max ‖seq K j‖ 0, fun x => ?_⟩
    dsimp only [ext]
    split_ifs with hx
    · exact (ContinuousMap.norm_coe_le_norm (seq K j) ⟨x, hx⟩).trans (le_max_left _ _)
    · rw [norm_zero]; exact le_max_right _ _
  have hext_meas : ∀ K j : ℕ, AEStronglyMeasurable (ext K j) volume := fun K j => by
    have hEq : ext K j = (Metric.closedBall (0 : E) ((K : ℝ) + 2)).indicator (ext K j) := by
      ext x
      by_cases hx : x ∈ Metric.closedBall (0 : E) ((K : ℝ) + 2)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; dsimp only [ext]; rw [dite_eq_right hx]
    rw [hEq, aestronglyMeasurable_indicator_iff measurableSet_closedBall]
    have hcontOn : ContinuousOn (ext K j) (Metric.closedBall (0 : E) ((K : ℝ) + 2)) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (Metric.closedBall (0 : E) ((K : ℝ) + 2)).domRestrict (ext K j) = seq K j := by
        ext ⟨x, hx⟩; dsimp only [Set.domRestrict, ext]; rw [dite_eq_left hx]
      rw [this]; exact (seq K j).continuous
    exact hcontOn.aestronglyMeasurable measurableSet_closedBall
  have hfam_test : ∀ p : ℕ × ℕ × ℕ, ContDiff ℝ (⊤ : ℕ∞) (fam p) ∧ HasCompactSupport (fam p) := by
    intro ⟨K, j, m⟩
    obtain ⟨M, hM⟩ := hext_bdd K j
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (heatKernel (1 / ((m : ℝ) + 1)) ⋆ ext K j) :=
      contDiff_heatKernel_convolution (by positivity) (ae_of_all _ hM)
    exact ⟨(bump K).contDiff.mul hsm, (bump K).hasCompactSupport.mul_right⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  refine ⟨fun n => fam (e n), fun n => hfam_test (e n), fun h hh hzero => ?_⟩
  have hzero_fam : ∀ p : ℕ × ℕ × ℕ, ∫ x : E, h x * fam p x = 0 := fun p => by
    obtain ⟨n, rfl⟩ := he p; exact hzero n
  -- First show `∫ h * φ = 0` for every continuous compactly supported `φ : E → ℝ`.
  have hcc : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ → ∫ x : E, h x * φ x = 0 := by
    intro φ hφ_cont hcφ
    obtain ⟨A₀, hA₀⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : E)).1 hcφ.isBounded
    set K : ℕ := Nat.ceil (max A₀ 0)
    have hsuppK : ∀ x : E, x ∉ Metric.closedBall (0 : E) ((K : ℝ) + 1) → φ x = 0 := fun x hx => by
      by_contra hne
      have h1 : x ∈ Metric.closedBall (0 : E) A₀ := hA₀ (subset_tsupport _ hne)
      have h2 : A₀ ≤ (K : ℝ) + 1 := by
        have := Nat.le_ceil (max A₀ 0)
        linarith [le_max_left A₀ 0]
      exact hx (Metric.closedBall_subset_closedBall h2 h1)
    have hsuppK2 : ∀ x : E, x ∉ Metric.closedBall (0 : E) ((K : ℝ) + 2) → φ x = 0 := fun x hx =>
      hsuppK x (fun h => hx (Metric.closedBall_subset_closedBall (by linarith) h))
    have hφ_bdd : ∃ M : ℝ, ∀ x : E, ‖φ x‖ ≤ M := hφ_cont.bounded_above_of_compact_support hcφ
    let φb : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ_cont
      (Classical.choose hφ_bdd) (Classical.choose_spec hφ_bdd)
    have hI_h : IntegrableOn h (Metric.closedBall (0 : E) ((K : ℝ) + 2)) volume :=
      hh.integrableOn_isCompact (isCompact_closedBall _ _)
    set I_norm : ℝ := ∫ x in Metric.closedBall (0 : E) ((K : ℝ) + 2), ‖h x‖
    have hI_nn : 0 ≤ I_norm := setIntegral_nonneg measurableSet_closedBall fun _ _ => norm_nonneg _
    have habs_le : ∀ ε > 0, |∫ x : E, h x * φ x| ≤ ε := fun ε hε => by
      set δ : ℝ := ε / (2 * (I_norm + 1))
      have hδ : 0 < δ := by positivity
      have htunif := tendstoUniformly_heatKernel_convolution (E := E) φb
        (hcφ.uniformContinuous_of_continuous hφ_cont)
      have hseq_t : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun m => by simp only [one_div, mem_Ioi, inv_pos]; positivity)
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hclose_m : ∀ᶠ m : ℕ in atTop, ∀ x : E,
          dist (φ x) ((heatKernel (1 / ((m : ℝ) + 1)) ⋆ φ) x) < δ :=
        hseq_t.eventually (Metric.tendstoUniformly_iff.1 htunif δ hδ)
      obtain ⟨m, hm⟩ := hclose_m.exists
      let φ_res : C(Metric.closedBall (0 : E) ((K : ℝ) + 2), ℝ) :=
        ⟨fun x => φ x.1, hφ_cont.comp continuous_subtype_val⟩
      obtain ⟨j, hj⟩ := Metric.denseRange_iff.1
        (TopologicalSpace.denseRange_denseSeq C(Metric.closedBall (0 : E) ((K : ℝ) + 2), ℝ))
        φ_res δ hδ
      have hj_pt : ∀ x : E, |ext K j x - φ x| ≤ δ := fun x => by
        by_cases hx : x ∈ Metric.closedBall (0 : E) ((K : ℝ) + 2)
        · have h1 := ContinuousMap.dist_apply_le_dist (f := seq K j) (g := φ_res) ⟨x, hx⟩
          have h2 : dist (ext K j x) (φ x) < δ := by
            have heval : ext K j x = seq K j ⟨x, hx⟩ := by
              dsimp only [ext]; rw [dite_eq_left hx]
            rw [heval]; exact h1.trans_lt (dist_comm φ_res (seq K j) ▸ hj)
          exact (Real.dist_eq _ _ ▸ h2).le
        · rw [show ext K j x = 0 by dsimp only [ext]; rw [dite_eq_right hx],
            hsuppK2 x hx, sub_self, abs_zero]
          exact hδ.le
      have hdiff_conv : ∀ x : E, |(heatKernel (1 / ((m : ℝ) + 1)) ⋆ ext K j) x -
          (heatKernel (1 / ((m : ℝ) + 1)) ⋆ φ) x| ≤ δ := fun x => by
        have hu0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        have h1 := norm_heatKernel_convolution_le (E := E) (g := ext K j - φ) hu0
          (ae_of_all _ fun y => by rw [Pi.sub_apply, Real.norm_eq_abs]; exact hj_pt y) x
        have heq : (heatKernel (1 / ((m : ℝ) + 1)) ⋆ (ext K j - φ)) x =
            (heatKernel (1 / ((m : ℝ) + 1)) ⋆ ext K j) x -
            (heatKernel (1 / ((m : ℝ) + 1)) ⋆ φ) x := by
          obtain ⟨Me, hMe⟩ := hext_bdd K j
          obtain ⟨Mφ, hMφ⟩ := hφ_bdd
          have ha : Integrable (fun y : E => heatKernel (1 / ((m : ℝ) + 1)) y * ext K j (x - y))
              volume :=
            ((integrable_heatKernel hu0).norm.mul_const Me).mono'
              ((contDiff_heatKernel (k := ⊤) _).continuous.aestronglyMeasurable.mul
                ((hext_meas K j).comp_quasiMeasurePreserving
                  (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
              (Eventually.of_forall fun y => by
                rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hu0 y).le]
                exact mul_le_mul_of_nonneg_left (hMe _) (heatKernel_pos hu0 y).le)
          have hb : Integrable (fun y : E => heatKernel (1 / ((m : ℝ) + 1)) y * φ (x - y))
              volume :=
            ((integrable_heatKernel hu0).norm.mul_const Mφ).mono'
              ((contDiff_heatKernel (k := ⊤) _).continuous.aestronglyMeasurable.mul
                (hφ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
              (Eventually.of_forall fun y => by
                rw [norm_mul, Real.norm_of_nonneg (heatKernel_pos hu0 y).le]
                exact mul_le_mul_of_nonneg_left (hMφ _) (heatKernel_pos hu0 y).le)
          simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, Pi.sub_apply,
            mul_sub]
          exact integral_sub ha hb
        rw [← heq]; simpa [Real.norm_eq_abs] using h1
      have hdiff_fam : ∀ x : E, |fam (K, j, m) x - φ x| ≤ 2 * δ := fun x => by
        have hbm : bump K x * φ x = φ x := by
          by_cases hx : x ∈ Metric.closedBall (0 : E) ((K : ℝ) + 1)
          · rw [(bump K).one_of_mem_closedBall hx, one_mul]
          · rw [hsuppK x hx, mul_zero]
        rw [show fam (K, j, m) x - φ x =
            bump K x * ((heatKernel (1 / ((m : ℝ) + 1)) ⋆ ext K j) x - φ x) by
          dsimp only [fam]; rw [mul_sub, hbm]]
        rw [abs_mul, abs_of_nonneg (bump K).nonneg]
        have htri : |(heatKernel (1 / ((m : ℝ) + 1)) ⋆ ext K j) x - φ x| ≤ 2 * δ := by
          have h1 := hdiff_conv x
          have h2 : |(heatKernel (1 / ((m : ℝ) + 1)) ⋆ φ) x - φ x| ≤ δ := by
            rw [abs_sub_comm]; exact (Real.dist_eq _ _ ▸ hm x).le
          calc |(heatKernel (1 / ((m : ℝ) + 1)) ⋆ ext K j) x - φ x|
              = |((heatKernel (1 / ((m : ℝ) + 1)) ⋆ ext K j) x -
                  (heatKernel (1 / ((m : ℝ) + 1)) ⋆ φ) x) +
                  ((heatKernel (1 / ((m : ℝ) + 1)) ⋆ φ) x - φ x)| := by ring_nf
            _ ≤ |(heatKernel (1 / ((m : ℝ) + 1)) ⋆ ext K j) x -
                  (heatKernel (1 / ((m : ℝ) + 1)) ⋆ φ) x| +
                  |(heatKernel (1 / ((m : ℝ) + 1)) ⋆ φ) x - φ x| := abs_add_le _ _
            _ ≤ δ + δ := add_le_add h1 h2
            _ = 2 * δ := by ring
        exact (mul_le_of_le_one_left (abs_nonneg _) (bump K).le_one).trans htri
      have hsupp_diff : ∀ x : E, x ∉ Metric.closedBall (0 : E) ((K : ℝ) + 2) →
          fam (K, j, m) x - φ x = 0 := fun x hx => by
        have hb0 : bump K x = 0 := (bump K).zero_of_le_dist (by
          rw [Metric.mem_closedBall] at hx; linarith)
        simp [fam, hb0, hsuppK2 x hx]
      have hint_mul_cc : ∀ ψ : E → ℝ, Continuous ψ → HasCompactSupport ψ →
          Integrable (fun x : E => h x * ψ x) volume := fun ψ hψc hcψ => by
        have h1 : IntegrableOn (fun x : E => h x * ψ x) (tsupport ψ) volume :=
          (hh.integrableOn_isCompact hcψ.isCompact).mul_continuousOn hψc.continuousOn hcψ.isCompact
        have h2 := h1.integrable_indicator hcψ.isCompact.measurableSet
        refine h2.congr (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ tsupport ψ
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          dsimp only; rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
      have hint_φ : Integrable (fun x : E => h x * φ x) volume := hint_mul_cc φ hφ_cont hcφ
      have hint_fam : Integrable (fun x : E => h x * fam (K, j, m) x) volume :=
        hint_mul_cc (fam (K, j, m)) (hfam_test (K, j, m)).1.continuous (hfam_test (K, j, m)).2
      have hsub_eq : ∫ x : E, h x * φ x =
          ∫ x in Metric.closedBall (0 : E) ((K : ℝ) + 2), h x * (φ x - fam (K, j, m) x) := by
        have h1 : ∫ x : E, h x * φ x = ∫ x : E, h x * (φ x - fam (K, j, m) x) := by
          rw [show (fun x => h x * (φ x - fam (K, j, m) x)) =
              fun x => h x * φ x - h x * fam (K, j, m) x by ext x; ring,
            integral_sub hint_φ hint_fam, hzero_fam (K, j, m), sub_zero]
        rw [h1, ← integral_indicator measurableSet_closedBall]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ Metric.closedBall (0 : E) ((K : ℝ) + 2)
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]
          have h0 := hsupp_diff x hx
          dsimp only
          rw [show φ x - fam (K, j, m) x = -(fam (K, j, m) x - φ x) by ring,
            h0, neg_zero, mul_zero]
      rw [hsub_eq]
      calc |∫ x in Metric.closedBall (0 : E) ((K : ℝ) + 2), h x * (φ x - fam (K, j, m) x)|
          ≤ ∫ x in Metric.closedBall (0 : E) ((K : ℝ) + 2), ‖h x * (φ x - fam (K, j, m) x)‖ := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ x in Metric.closedBall (0 : E) ((K : ℝ) + 2), ‖h x‖ * (2 * δ) := by
            have hint_sub : Integrable (fun x : E => h x * (φ x - fam (K, j, m) x)) volume :=
              (hint_φ.sub hint_fam).congr (Eventually.of_forall fun x => by simp [mul_sub])
            refine setIntegral_mono_on hint_sub.norm.integrableOn
              (hI_h.norm.mul_const (2 * δ)) measurableSet_closedBall fun x _ => ?_
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (hdiff_fam x) (abs_nonneg _)
        _ = I_norm * (2 * δ) := integral_mul_const _ _
        _ ≤ (I_norm + 1) * (2 * δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε := by dsimp only [δ]; field_simp
    exact abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => by simpa using habs_le ε hε)
  -- Apply `ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero` to `bump K * h`.
  have hball : ∀ K : ℕ, ∀ᵐ x ∂volume, x ∈ Metric.closedBall (0 : E) ((K : ℝ) + 1) → h x = 0 := by
    intro K
    have hbh_int : Integrable (fun x : E => bump K x * h x) volume := by
      have h1 : IntegrableOn (fun x : E => h x * bump K x) (tsupport (bump K)) volume :=
        (hh.integrableOn_isCompact (bump K).hasCompactSupport.isCompact).mul_continuousOn
          (bump K).continuous.continuousOn (bump K).hasCompactSupport.isCompact
      have h2 := h1.integrable_indicator (bump K).hasCompactSupport.isCompact.measurableSet
      refine h2.congr (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ tsupport (bump K)
      · rw [Set.indicator_of_mem hx, mul_comm]
      · rw [Set.indicator_of_notMem hx]
        dsimp only; rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have hae := hbh_int.ae_eq_zero_of_forall_integral_hasCompactSupport_smul_eq_zero
      fun φ hφ_cont hcφ => by
        have hrew : (fun x : E => φ x • (bump K x * h x)) =
            fun x => h x * (φ x * bump K x) := by ext x; simp [smul_eq_mul]; ring
        rw [hrew]
        exact hcc (fun x => φ x * bump K x) (hφ_cont.mul (bump K).continuous) hcφ.mul_right
    filter_upwards [hae] with x hx hmem
    simp only [Pi.zero_apply] at hx
    rw [(bump K).one_of_mem_closedBall hmem, one_mul] at hx
    exact hx
  filter_upwards [ae_all_iff.2 hball] with x hx
  exact hx (Nat.ceil ‖x‖) (by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [Nat.le_ceil ‖x‖])

end SeparatingFamily

end ProbabilityTheory
