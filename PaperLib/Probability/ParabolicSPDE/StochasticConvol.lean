module

public import PaperLib.Probability.ParabolicSPDE.ElemFieldApprox
public import PaperLib.Probability.ParabolicSPDE.StochasticKernelLp

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Stochastic Half-Kernel Convolution in `L^p` and Exact Duality Pairing

Constructs the `L^p(Ω × (0, T] × ℝ^d)` stochastic convolution `g` associated with the stopped
Bessel-lifted noise `1_{(0, τ]} J_δ σ` (`p ≥ 2`, `0 < δ ≤ 1`), using BDG estimates, the
parabolic square-function `L^p` bound from `StochasticKernelLp`, and elementary dyadic-grid
approximations from `ElemFieldApprox`.

## Main declarations

* `ProbabilityTheory.elemStochConv`: smoothed elementary stochastic convolution on a dyadic grid.
* `ProbabilityTheory.stronglyMeasurable_elemStochConv`: joint strong measurability.
* `ProbabilityTheory.integral_elemStochConv_mul_eq_cylElemIntegral`: exact pointwise duality
  pairing with `Φ_{δ, ε, ψ}`.
* `ProbabilityTheory.lintegral_heatKernel_conv_ell2_rpow_le`: `L^p(ℓ²)` contraction of `K_ε ⋆ ·`.
* `ProbabilityTheory.lintegral_timeDiscError_rpow_le`: time-discretization error `L^p` bound.
* `ProbabilityTheory.lintegral_mainStochSquare_rpow_le`: continuous-time square-function `L^p`
  bound for smoothed elementary differences.
-/

@[expose] public section

open MeasureTheory Filter Set Topology Finset TauCeti
open scoped ENNReal NNReal Real Convolution Laplacian FourierTransform

namespace ProbabilityTheory

/-! ### Section 1: Elementary stochastic convolution `elemStochConv` and exact pairing -/

section ElemStochConv

variable {d : ℕ} {Ω : Type*}

/-- Smoothed elementary stochastic convolution on the dyadic grid `dyadicTimeGrid T m`:
convolves each spatial-box slice with `stochasticHalfKernel d (max (t - u_i) 0 + ε₀)`. -/
noncomputable def elemStochConv (d : ℕ) (β : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (m K : ℕ) (h : ℝ) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) (ε₀ : ℝ)
    (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K
    (fun i ω k => ∫ y : EuclideanSpace ℝ (Fin d),
      stochasticHalfKernel d (max ((t : ℝ) - (dyadicTimeGrid T m i : ℝ)) 0 + ε₀) (x - y) *
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y)) t ω

theorem elemStochConv_def (d : ℕ) (β : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (m K : ℕ) (h : ℝ) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) (ε₀ : ℝ)
    (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    elemStochConv d β T m K h S a ε₀ t ω x =
      cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K
        (fun i ω k => ∫ y : EuclideanSpace ℝ (Fin d),
          stochasticHalfKernel d (max ((t : ℝ) - (dyadicTimeGrid T m i : ℝ)) 0 + ε₀) (x - y) *
            (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y)) t ω := rfl

@[simp] theorem elemStochConv_zero_time (d : ℕ) (β : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (m K : ℕ) (h : ℝ) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) (ε₀ : ℝ)
    (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    elemStochConv d β T m K h S a ε₀ 0 ω x = 0 := by
  simp [elemStochConv]

@[simp] theorem elemStochConv_zero_modes (d : ℕ) (β : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (m : ℕ) (h : ℝ) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) (ε₀ : ℝ)
    (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    elemStochConv d β T m 0 h S a ε₀ t ω x = 0 := by
  simp [elemStochConv]

@[simp] theorem elemStochConv_empty_grid (d : ℕ) (β : ℕ → ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (m K : ℕ) (h : ℝ) (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) (ε₀ : ℝ)
    (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
    elemStochConv d β T m K h ∅ a ε₀ t ω x = 0 := by
  simp [elemStochConv, cylElemIntegral_def]

/-- Every dyadic spatial box `spatialBox h α` (`h > 0`) has finite Lebesgue measure. -/
theorem volume_spatialBox_lt_top {h : ℝ} (hh : 0 < h) (α : Fin d → ℤ) :
    volume (spatialBox h α) < ⊤ := by
  have hsub : spatialBox h α ⊆ Metric.closedBall (spatialBoxPoint h α) (Real.sqrt d * h) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_sub_spatialBoxPoint_le hh hx
  exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

/-- Finite-sum decomposition of a `stochasticHalfKernel` convolution against a box step field. -/
theorem integral_stochasticHalfKernel_mul_boxSum {u h : ℝ} (hu : 0 < u)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), stochasticHalfKernel d u (x - y) *
        (∑ α ∈ S, (spatialBox h α).indicator (fun _ => c α) y) =
      ∑ α ∈ S, c α * ∫ y in spatialBox h α, stochasticHalfKernel d u (x - y) ∂volume := by
  have hshift : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      stochasticHalfKernel d u (x - y)) volume :=
    (integrable_stochasticHalfKernel (d := d) hu).comp_sub_left x
  have hterm (α : Fin d → ℤ) : Integrable (fun y : EuclideanSpace ℝ (Fin d) =>
      stochasticHalfKernel d u (x - y) * (spatialBox h α).indicator (fun _ => c α) y) volume := by
    have heq : (fun y : EuclideanSpace ℝ (Fin d) =>
        stochasticHalfKernel d u (x - y) * (spatialBox h α).indicator (fun _ => c α) y) =
        (spatialBox h α).indicator (fun y => c α * stochasticHalfKernel d u (x - y)) := by
      ext y; by_cases hy : y ∈ spatialBox h α <;> simp [hy, mul_comm]
    rw [heq]
    exact (hshift.const_mul (c α)).indicator (measurableSet_spatialBox h α)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum S fun α _ => hterm α]
  refine Finset.sum_congr rfl fun α _ => ?_
  have heq : (fun y : EuclideanSpace ℝ (Fin d) =>
      stochasticHalfKernel d u (x - y) * (spatialBox h α).indicator (fun _ => c α) y) =
      (spatialBox h α).indicator (fun y => c α * stochasticHalfKernel d u (x - y)) := by
    ext y; by_cases hy : y ∈ spatialBox h α <;> simp [hy, mul_comm]
  rw [heq, integral_indicator (measurableSet_spatialBox h α), integral_const_mul]

/-- Joint strong measurability of `elemStochConv` on `ℝ≥0 × Ω × ℝ^d`. -/
theorem stronglyMeasurable_elemStochConv [MeasurableSpace Ω] {β : ℕ → ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {m K : ℕ} {h : ℝ} {S : Finset (Fin d → ℤ)}
    {a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hβ_sm : ∀ k t, StronglyMeasurable (fun ω => β k t ω))
    (hβ_cont : ∀ k ω, Continuous (fun t => β k t ω))
    (ha_sm : ∀ i k α, StronglyMeasurable (fun ω => a i ω k α)) :
    StronglyMeasurable (fun q : ℝ≥0 × Ω × EuclideanSpace ℝ (Fin d) =>
      elemStochConv d β T m K h S a ε₀ q.1 q.2.1 q.2.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let u := dyadicTimeGrid T m
  have heq : (fun q : ℝ≥0 × Ω × E => elemStochConv d β T m K h S a ε₀ q.1 q.2.1 q.2.2) =
      fun q => ∑ i ∈ range (2 ^ m), ∑ k ∈ range K, ∑ α ∈ S,
        ((a i q.2.1 k α *
          (∫ y in spatialBox h α, stochasticHalfKernel d
            (max ((q.1 : ℝ) - (u i : ℝ)) 0 + ε₀) (q.2.2 - y) ∂volume)) *
          (β k (min q.1 (u (i + 1))) q.2.1 - β k (min q.1 (u i)) q.2.1)) := by
    ext q
    rw [elemStochConv_def, cylElemIntegral_def]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    have hu_pos : 0 < max ((q.1 : ℝ) - (u i : ℝ)) 0 + ε₀ := by
      linarith [le_max_right ((q.1 : ℝ) - (u i : ℝ)) 0]
    rw [integral_stochasticHalfKernel_mul_boxSum hu_pos S (fun α => a i q.2.1 k α) q.2.2,
      Finset.sum_mul]
  rw [heq]
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    Finset.stronglyMeasurable_fun_sum _ fun k _ =>
      Finset.stronglyMeasurable_fun_sum _ fun α _ => ?_
  have hβ_joint : StronglyMeasurable (fun p : ℝ≥0 × Ω => β k p.1 p.2) :=
    stronglyMeasurable_uncurry_of_continuous (hβ_sm k) (hβ_cont k)
  have hinc : StronglyMeasurable (fun q : ℝ≥0 × Ω × E =>
      β k (min q.1 (u (i + 1))) q.2.1 - β k (min q.1 (u i)) q.2.1) := by
    have h1 : Measurable (fun q : ℝ≥0 × Ω × E => (min q.1 (u (i + 1)), q.2.1)) :=
      (measurable_fst.min measurable_const).prodMk (measurable_fst.comp measurable_snd)
    have h2 : Measurable (fun q : ℝ≥0 × Ω × E => (min q.1 (u i), q.2.1)) :=
      (measurable_fst.min measurable_const).prodMk (measurable_fst.comp measurable_snd)
    exact (hβ_joint.comp_measurable h1).sub (hβ_joint.comp_measurable h2)
  have hker : StronglyMeasurable (fun q : ℝ≥0 × Ω × E =>
      ∫ y in spatialBox h α, stochasticHalfKernel d
        (max ((q.1 : ℝ) - (u i : ℝ)) 0 + ε₀) (q.2.2 - y) ∂volume) := by
    have hm : Measurable (fun z : (ℝ≥0 × Ω × E) × E =>
        stochasticHalfKernel d (max ((z.1.1 : ℝ) - (u i : ℝ)) 0 + ε₀) (z.1.2.2 - z.2)) :=
      (measurable_stochasticHalfKernel_uncurry d).comp
        ((((NNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst)).sub
            measurable_const).max measurable_const |>.add measurable_const).prodMk
          ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right
  have ha_q : StronglyMeasurable (fun q : ℝ≥0 × Ω × E => a i q.2.1 k α) :=
    (ha_sm i k α).comp_measurable (measurable_fst.comp measurable_snd)
  exact (ha_q.mul hker).mul hinc

/-- Fourier-level convolution identity combining `stochasticHalfKernel d u` with the test function
`Φ_{δ, ε, ψ} := if δ < 1 then G_{1 - δ} ⋆ (K_ε ⋆ ψ) else K_ε ⋆ ψ`. -/
theorem stochasticHalfKernel_conv_testPhi {δ u ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hu : 0 < u) (hε : 0 < ε) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) (x : EuclideanSpace ℝ (Fin d)) :
    (stochasticHalfKernel d u ⋆ (if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ)
      else heatKernel ε ⋆ ψ)) x =
      (besselDualityKernel δ ⋆ (heatKernel (u + ε) ⋆ fun y => 2 * ψ y - Δ ψ y)) x := by
  let E := EuclideanSpace ℝ (Fin d)
  have hψ_int : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨M₀, hM₀⟩ := hψ.continuous.bounded_above_of_compact_support hc
  have hM₀' : ∀ y : E, |ψ y| ≤ M₀ := fun y => by simpa [Real.norm_eq_abs] using hM₀ y
  have hKε := integrable_heatKernel (E := E) hε
  have hNu := integrable_stochasticHalfKernel (d := d) hu
  have hNue := integrable_stochasticHalfKernel (d := d) (add_pos hu hε)
  have hcKψ := continuous_convolution_of_integrable_of_bdd_continuous hKε hψ.continuous M₀ hM₀'
  have hKψ_bdd := abs_convolution_le_of_bdd hKε hψ.continuous hM₀'
  by_cases hδlt : δ < 1
  · simp only [ite_eq_left hδlt]
    rw [besselDualityKernel_conv_heatKernel_two_sub_laplacian_stoch
      hδ0 hδlt (add_pos hu hε) hψ hc x]
    have hG := integrable_besselKernel (E := E) (sub_pos.mpr hδlt)
    have hae : (stochasticHalfKernel d u ⋆ (besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ))) =ᵐ[volume]
        (stochasticHalfKernel d (u + ε) ⋆ (besselKernel (1 - δ) ⋆ ψ)) := by
      refine ae_eq_of_fourier_eq
        (integrable_convolution_real hNu
          (integrable_convolution_real hG (integrable_convolution_real hKε hψ_int)))
        (integrable_convolution_real hNue (integrable_convolution_real hG hψ_int)) fun ξ => ?_
      rw [fourier_convolution_real hNu
          (integrable_convolution_real hG (integrable_convolution_real hKε hψ_int)),
        fourier_convolution_real hG (integrable_convolution_real hKε hψ_int),
        fourier_convolution_real hKε hψ_int,
        fourier_convolution_real hNue (integrable_convolution_real hG hψ_int),
        fourier_convolution_real hG hψ_int,
        fourier_stochasticHalfKernel hu, fourier_heatKernel hε,
        fourier_stochasticHalfKernel (add_pos hu hε)]
      have hexp : Real.exp (-(4 * π ^ 2 * (u + ε) * ‖ξ‖ ^ 2)) =
          Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) * Real.exp (-(4 * π ^ 2 * ε * ‖ξ‖ ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; push_cast; ring
    have hcGKψ := continuous_convolution_of_integrable_of_bdd_continuous hG hcKψ _ hKψ_bdd
    have hcL := continuous_convolution_of_integrable_of_bdd_continuous hNu hcGKψ _
      (abs_convolution_le_of_bdd hG hcKψ hKψ_bdd)
    have hcGψ := continuous_convolution_of_integrable_of_bdd_continuous hG hψ.continuous M₀ hM₀'
    have hcR := continuous_convolution_of_integrable_of_bdd_continuous hNue hcGψ _
      (abs_convolution_le_of_bdd hG hψ.continuous hM₀')
    exact congr_fun ((hcL.ae_eq_iff_eq volume hcR).mp hae) x
  · have hδeq : δ = 1 := le_antisymm hδ1 (not_lt.mp hδlt)
    subst hδeq
    simp only [lt_irrefl, ↓reduceIte]
    rw [besselDualityKernel_one_conv_heatKernel_two_sub_laplacian_stoch (add_pos hu hε) hψ hc x]
    have hae : (stochasticHalfKernel d u ⋆ (heatKernel ε ⋆ ψ)) =ᵐ[volume]
        (stochasticHalfKernel d (u + ε) ⋆ ψ) := by
      refine ae_eq_of_fourier_eq
        (integrable_convolution_real hNu (integrable_convolution_real hKε hψ_int))
        (integrable_convolution_real hNue hψ_int) fun ξ => ?_
      rw [fourier_convolution_real hNu (integrable_convolution_real hKε hψ_int),
        fourier_convolution_real hKε hψ_int, fourier_convolution_real hNue hψ_int,
        fourier_stochasticHalfKernel hu, fourier_heatKernel hε,
        fourier_stochasticHalfKernel (add_pos hu hε)]
      have hexp : Real.exp (-(4 * π ^ 2 * (u + ε) * ‖ξ‖ ^ 2)) =
          Real.exp (-(4 * π ^ 2 * u * ‖ξ‖ ^ 2)) * Real.exp (-(4 * π ^ 2 * ε * ‖ξ‖ ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; push_cast; ring
    have hcL := continuous_convolution_of_integrable_of_bdd_continuous hNu hcKψ _ hKψ_bdd
    have hcR := continuous_convolution_of_integrable_of_bdd_continuous hNue hψ.continuous M₀ hM₀'
    exact congr_fun ((hcL.ae_eq_iff_eq volume hcR).mp hae) x

/-- Pointwise boundedness and integrability of the test function
`Φ_{δ, ε, ψ} := if δ < 1 then G_{1 - δ} ⋆ (K_ε ⋆ ψ) else K_ε ⋆ ψ`. -/
theorem testPhi_integrable_and_bdd {δ ε : ℝ} (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ_cont : Continuous ψ) (hc : HasCompactSupport ψ) :
    let Φ := if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ) else heatKernel ε ⋆ ψ
    Integrable Φ volume ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |Φ x| ≤ M := by
  let E := EuclideanSpace ℝ (Fin d)
  have hψ_int : Integrable ψ volume := hψ_cont.integrable_of_hasCompactSupport hc
  obtain ⟨M₀, hM₀⟩ := hψ_cont.bounded_above_of_compact_support hc
  have hM₀' : ∀ x : E, |ψ x| ≤ M₀ := fun x => by simpa [Real.norm_eq_abs] using hM₀ x
  have hKε := integrable_heatKernel (E := E) hε
  have hKψ_int := integrable_convolution_real hKε hψ_int
  have hcKψ := continuous_convolution_of_integrable_of_bdd_continuous hKε hψ_cont M₀ hM₀'
  have hKψ_bdd := abs_convolution_le_of_bdd hKε hψ_cont hM₀'
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (ψ 0)).trans (hM₀' 0)
  dsimp only
  by_cases hδlt : δ < 1
  · simp only [ite_eq_left hδlt]
    have hG := integrable_besselKernel (E := E) (sub_pos.mpr hδlt)
    refine ⟨integrable_convolution_real hG hKψ_int,
      (M₀ * ∫ z : E, |heatKernel ε z|) * ∫ z : E, |besselKernel (1 - δ) z|, ?_,
      abs_convolution_le_of_bdd hG hcKψ hKψ_bdd⟩
    exact mul_nonneg (mul_nonneg hM₀_nn (integral_nonneg fun _ => abs_nonneg _))
      (integral_nonneg fun _ => abs_nonneg _)
  · simp only [ite_eq_right hδlt]
    refine ⟨hKψ_int, M₀ * ∫ z : E, |heatKernel ε z|, ?_, hKψ_bdd⟩
    exact mul_nonneg hM₀_nn (integral_nonneg fun _ => abs_nonneg _)

/-- **Exact pointwise pairing identity** for `elemStochConv`: for every `t, ω, ε, ε₀ > 0`, and
`ψ ∈ C_c²`, pairing `elemStochConv` against `Φ_{δ, ε, ψ}` equals the `cylElemIntegral` of the
box-step field against `R_δ ⋆ (K_{max (t - u_i) 0 + ε₀ + ε} ⋆ (2ψ - Δψ))`. -/
theorem integral_elemStochConv_mul_eq_cylElemIntegral {β : ℕ → ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    {m K : ℕ} {h : ℝ} {S : Finset (Fin d → ℤ)} {a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    {δ ε₀ ε : ℝ} (hh : 0 < h) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hε₀ : 0 < ε₀) (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (t : ℝ≥0) (ω : Ω) :
    ∫ x : EuclideanSpace ℝ (Fin d), elemStochConv d β T m K h S a ε₀ t ω x *
        (if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ) else heatKernel ε ⋆ ψ) x =
      cylElemIntegral β (dyadicTimeGrid T m) (2 ^ m) K
        (fun i ω k => ∫ y : EuclideanSpace ℝ (Fin d),
          (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
            (besselDualityKernel δ ⋆ (heatKernel
              (max ((t : ℝ) - (dyadicTimeGrid T m i : ℝ)) 0 + ε₀ + ε) ⋆
                fun z => 2 * ψ z - Δ ψ z)) y) t ω := by
  let E := EuclideanSpace ℝ (Fin d)
  let u := dyadicTimeGrid T m
  set Φ : E → ℝ := if δ < 1 then besselKernel (1 - δ) ⋆ (heatKernel ε ⋆ ψ) else heatKernel ε ⋆ ψ
  obtain ⟨hΦ_int, MΦ, hMΦ0, hΦ_bdd⟩ := testPhi_integrable_and_bdd hε hψ.continuous hc
  have hprod_int (v : ℝ) (hv : 0 < v) (α : Fin d → ℤ) :
      Integrable (fun p : E × E => stochasticHalfKernel d v (p.1 - p.2) * Φ p.1)
        (volume.prod (volume.restrict (spatialBox h α))) := by
    have hm : AEStronglyMeasurable (fun p : E × E =>
        stochasticHalfKernel d v (p.1 - p.2) * Φ p.1)
        (volume.prod (volume.restrict (spatialBox h α))) :=
      (((measurable_stochasticHalfKernel_uncurry d).comp
          (measurable_const.prodMk (measurable_fst.sub measurable_snd))).aestronglyMeasurable).mul
        (hΦ_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm]
    have hL1 : ∫⁻ z : E, ‖stochasticHalfKernel d v z‖ₑ ∂volume < ⊤ :=
      (integrable_stochasticHalfKernel (d := d) hv).hasFiniteIntegral
    calc ∫⁻ y in spatialBox h α, ∫⁻ x : E,
            ‖stochasticHalfKernel d v (x - y) * Φ x‖ₑ ∂volume ∂volume
        ≤ ∫⁻ y in spatialBox h α, ∫⁻ x : E,
            ENNReal.ofReal MΦ * ‖stochasticHalfKernel d v (x - y)‖ₑ ∂volume ∂volume := by
          refine lintegral_mono fun y => lintegral_mono fun x => ?_
          rw [eNorm_mul, mul_comm]
          exact mul_le_mul_left ((Real.eNorm_eq_ofReal_abs (Φ x)).trans_le
            (ENNReal.ofReal_le_ofReal (hΦ_bdd x))) _
      _ = ∫⁻ _y in spatialBox h α,
            ENNReal.ofReal MΦ * (∫⁻ z : E, ‖stochasticHalfKernel d v z‖ₑ ∂volume) ∂volume := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_sub_right_eq_self (fun z => ‖stochasticHalfKernel d v z‖ₑ) y]
      _ = ENNReal.ofReal MΦ * (∫⁻ z : E, ‖stochasticHalfKernel d v z‖ₑ ∂volume) *
            volume (spatialBox h α) := by rw [setLIntegral_const, mul_comm]
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL1)
          (volume_spatialBox_lt_top hh α)
  have hswap_box (v : ℝ) (hv : 0 < v) (α : Fin d → ℤ) :
      (∫ x : E, (∫ y in spatialBox h α, stochasticHalfKernel d v (x - y) ∂volume) * Φ x) =
        ∫ y in spatialBox h α,
          (besselDualityKernel δ ⋆ (heatKernel (v + ε) ⋆ fun z => 2 * ψ z - Δ ψ z)) y ∂volume := by
    have h1 : (∫ x : E, (∫ y in spatialBox h α, stochasticHalfKernel d v (x - y) ∂volume) * Φ x) =
        ∫ x : E, ∫ y in spatialBox h α, stochasticHalfKernel d v (x - y) * Φ x ∂volume :=
      integral_congr_ae (.of_forall fun x => (integral_mul_const (Φ x) _).symm)
    rw [h1, integral_integral_swap (hprod_int v hv α)]
    refine setIntegral_congr_fun (measurableSet_spatialBox h α) fun y _ => ?_
    rw [← stochasticHalfKernel_conv_testPhi hδ0 hδ1 hv hε hψ hc y, convolution_lsmul_swap]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only [smul_eq_mul]
    rw [← stochasticHalfKernel_neg v (x - y), neg_sub]
  have hterm_int (v : ℝ) (hv : 0 < v) (α : Fin d → ℤ) :
      Integrable (fun x : E =>
        (∫ y in spatialBox h α, stochasticHalfKernel d v (x - y) ∂volume) * Φ x) volume := by
    have := (hprod_int v hv α).integral_prod_left
    exact this.congr (.of_forall fun x => integral_mul_const (Φ x) _)
  have hR_int (v : ℝ) (hv : 0 < v) (α : Fin d → ℤ) :
      IntegrableOn (fun y : E =>
        (besselDualityKernel δ ⋆ (heatKernel (v + ε) ⋆ fun z => 2 * ψ z - Δ ψ z)) y)
        (spatialBox h α) volume := by
    have hψ₂_int : Integrable (fun z : E => 2 * ψ z - Δ ψ z) volume :=
      ((continuous_const.mul hψ.continuous).sub
        hψ.continuous_laplacian).integrable_of_hasCompactSupport
        (hc.mul_left.sub hc.laplacian)
    exact (integrable_convolution_real (integrable_besselDualityKernel hδ0 (by linarith))
      (integrable_convolution_real (integrable_heatKernel (add_pos hv hε)) hψ₂_int)).integrableOn
  have hexpand : (fun x : E => elemStochConv d β T m K h S a ε₀ t ω x * Φ x) =
      fun x => ∑ i ∈ range (2 ^ m), ∑ k ∈ range K, ∑ α ∈ S,
        (a i ω k α * (β k (min t (u (i + 1))) ω - β k (min t (u i)) ω)) *
          ((∫ y in spatialBox h α, stochasticHalfKernel d
            (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀) (x - y) ∂volume) * Φ x) := by
    ext x
    rw [elemStochConv_def, cylElemIntegral_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hv : 0 < max ((t : ℝ) - (u i : ℝ)) 0 + ε₀ := by
      linarith [le_max_right ((t : ℝ) - (u i : ℝ)) 0]
    rw [integral_stochasticHalfKernel_mul_boxSum hv S (fun α => a i ω k α) x,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => by ring
  rw [hexpand, cylElemIntegral_def]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun α _ =>
        (hterm_int _ (by linarith [le_max_right ((t : ℝ) - (u i : ℝ)) 0]) α).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : 0 < max ((t : ℝ) - (u i : ℝ)) 0 + ε₀ := by
    linarith [le_max_right ((t : ℝ) - (u i : ℝ)) 0]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun α _ =>
      (hterm_int _ hv α).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun α _ => (hterm_int _ hv α).const_mul _]
  simp_rw [integral_const_mul, hswap_box _ hv]
  have hfold : (∫ y : E, (∑ α ∈ S, (spatialBox h α).indicator (fun _ => a i ω k α) y) *
        (besselDualityKernel δ ⋆ (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀ + ε) ⋆
          fun z => 2 * ψ z - Δ ψ z)) y) =
      ∑ α ∈ S, a i ω k α * ∫ y in spatialBox h α,
        (besselDualityKernel δ ⋆ (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀ + ε) ⋆
          fun z => 2 * ψ z - Δ ψ z)) y ∂volume := by
    simp_rw [Finset.sum_mul]
    have hti (α : Fin d → ℤ) : Integrable (fun y : E =>
        (spatialBox h α).indicator (fun _ => a i ω k α) y *
          (besselDualityKernel δ ⋆ (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀ + ε) ⋆
            fun z => 2 * ψ z - Δ ψ z)) y) volume := by
      have heq : (fun y : E => (spatialBox h α).indicator (fun _ => a i ω k α) y *
            (besselDualityKernel δ ⋆ (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀ + ε) ⋆
              fun z => 2 * ψ z - Δ ψ z)) y) =
          (spatialBox h α).indicator (fun y => a i ω k α *
            (besselDualityKernel δ ⋆ (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀ + ε) ⋆
              fun z => 2 * ψ z - Δ ψ z)) y) := by
        ext y; by_cases hy : y ∈ spatialBox h α <;> simp [hy]
      rw [heq]
      exact (integrable_indicator_iff (measurableSet_spatialBox h α)).mpr
        ((hR_int _ hv α).const_mul (a i ω k α))
    rw [integral_finsetSum S fun α _ => hti α]
    refine Finset.sum_congr rfl fun α _ => ?_
    have heq : (fun y : E => (spatialBox h α).indicator (fun _ => a i ω k α) y *
          (besselDualityKernel δ ⋆ (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀ + ε) ⋆
            fun z => 2 * ψ z - Δ ψ z)) y) =
        (spatialBox h α).indicator (fun y => a i ω k α *
          (besselDualityKernel δ ⋆ (heatKernel (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀ + ε) ⋆
            fun z => 2 * ψ z - Δ ψ z)) y) := by
      ext y; by_cases hy : y ∈ spatialBox h α <;> simp [hy]
    rw [heq, integral_indicator (measurableSet_spatialBox h α), integral_const_mul]
  rw [hfold, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => by ring

end ElemStochConv

/-! ### Section 2: Weighted Jensen, time-discretization, and BDG `L^p` convolution bounds -/

section StochConvLpBounds

variable {d : ℕ} {Ω : Type*}

/-- Weighted `ENNReal` Jensen/Hölder inequality: for `q ≥ 1` and `∫⁻ w ≤ A`,
`(∫⁻ w * f) ^ q ≤ A ^ (q - 1) * ∫⁻ w * f ^ q`. -/
theorem lintegral_mul_rpow_le₁ {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q : ℝ} (hq : 1 ≤ q) {A : ℝ≥0∞} {w f : α → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hf : AEMeasurable f μ) (hA : ∫⁻ a, w a ∂μ ≤ A) :
    (∫⁻ a, w a * f a ∂μ) ^ q ≤ A ^ (q - 1) * ∫⁻ a, w a * f a ^ q ∂μ := by
  rcases eq_or_lt_of_le hq with rfl | hq1
  · simp
  have hq0 : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := sub_pos.mpr hq1
  set q' : ℝ := q / (q - 1)
  have hq'_pos : 0 < q' := div_pos hq0 hq1_pos
  have hconj : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    exact ⟨hq1, by dsimp only [q']; field_simp; ring⟩
  have hsplit (a : α) : w a * f a = (w a ^ (1 / q) * f a) * w a ^ (1 / q') := by
    rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg (1 / q) (1 / q')
        (div_nonneg zero_le_one hq0.le) (div_nonneg zero_le_one hq'_pos.le),
      show 1 / q + 1 / q' = 1 from by
        have := hconj.inv_add_inv_eq_one; simpa only [one_div] using this,
      ENNReal.rpow_one]
  have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj
    ((hw.pow_const (1 / q)).mul hf) (hw.pow_const (1 / q'))
  have hrew1 : (fun a => (w a ^ (1 / q) * f a) ^ q) = fun a => w a * f a ^ q := by
    ext a
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have hrew2 : (fun a => (w a ^ (1 / q')) ^ q') = w := by
    ext a
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq'_pos.ne', ENNReal.rpow_one]
  have hle : ∫⁻ a, w a * f a ∂μ ≤
      (∫⁻ a, w a * f a ^ q ∂μ) ^ (1 / q) * (∫⁻ a, w a ∂μ) ^ (1 / q') := by
    simpa only [Pi.mul_apply, ← hsplit, hrew1, hrew2] using hhol
  calc (∫⁻ a, w a * f a ∂μ) ^ q
      ≤ ((∫⁻ a, w a * f a ^ q ∂μ) ^ (1 / q) * (∫⁻ a, w a ∂μ) ^ (1 / q')) ^ q :=
        ENNReal.rpow_le_rpow hle hq0.le
    _ = (∫⁻ a, w a * f a ^ q ∂μ) * (∫⁻ a, w a ∂μ) ^ (q - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
          show 1 / q' * q = q - 1 by dsimp only [q']; field_simp]
    _ ≤ A ^ (q - 1) * ∫⁻ a, w a * f a ^ q ∂μ := by
        rw [mul_comm]; exact mul_le_mul_left (ENNReal.rpow_le_rpow hA hq1_pos.le) _

/-- Pushforward identity converting `nnvolume` set `lintegral` on `Ioc a b` to Lebesgue measure
on `ℝ`. -/
theorem lintegral_Ioc_nnvolume_eq_volume {a b : ℝ≥0} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s in Set.Ioc a b, f (s : ℝ) ∂nnvolume =
      ∫⁻ r in Set.Ioc (a : ℝ) (b : ℝ), f r ∂volume := by
  have hsub : Set.Ioc (a : ℝ) (b : ℝ) ⊆ Set.Ici (0 : ℝ) :=
    fun _ hr => (NNReal.coe_nonneg a).trans hr.1.le
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  rw [show (fun s : ℝ≥0 => (Set.Ioc a b).indicator (fun s => f (s : ℝ)) s) =
      fun s : ℝ≥0 => ((Set.Ioc (a : ℝ) (b : ℝ)).indicator f) (s : ℝ) from by
        ext s
        have hiff : s ∈ Set.Ioc a b ↔ (s : ℝ) ∈ Set.Ioc (a : ℝ) (b : ℝ) := by
          simp only [Set.mem_Ioc, NNReal.coe_lt_coe, NNReal.coe_le_coe]
        by_cases hs : s ∈ Set.Ioc a b
        · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hiff.mp hs)]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (mt hiff.mpr hs)],
    ← lintegral_map (hf.indicator measurableSet_Ioc) NNReal.continuous_coe.measurable,
    map_coe_nnvolume, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub,
    lintegral_indicator measurableSet_Ioc]

/-- **`L^p(ℓ²)` contraction of spatial heat-kernel convolution `K_ε ⋆ ·`** (`p ≥ 2`, `ε > 0`). -/
theorem lintegral_heatKernel_conv_ell2_rpow_le {ε p : ℝ} (hε : 0 < ε) (hp : 2 ≤ p)
    {H : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ∀ k, AEStronglyMeasurable (H k) volume) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖(heatKernel ε ⋆ H k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin d),
        (∑' k : ℕ, ‖H k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hp2 : 1 ≤ p / 2 := by linarith
  have hw_meas : Measurable (fun y : E => ENNReal.ofReal (heatKernel ε y)) :=
    (contDiff_heatKernel (k := ⊤) ε).continuous.measurable.ennreal_ofReal
  have hw_int : ∫⁻ y : E, ENNReal.ofReal (heatKernel ε y) ∂volume = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_heatKernel (E := E) hε)
      (.of_forall fun y => (heatKernel_pos hε y).le), integral_heatKernel hε, ENNReal.ofReal_one]
  have hpt (x : E) : (∑' k : ℕ, ‖(heatKernel ε ⋆ H k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ≤
      ∫⁻ y : E, ENNReal.ofReal (heatKernel ε y) *
        (∑' k : ℕ, ‖H k (x - y)‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume := by
    have hmode (k : ℕ) : ‖(heatKernel ε ⋆ H k) x‖ₑ ^ (2 : ℝ) ≤
        ∫⁻ y : E, ENNReal.ofReal (heatKernel ε y) * ‖H k (x - y)‖ₑ ^ (2 : ℝ) ∂volume := by
      have hconv : ‖(heatKernel ε ⋆ H k) x‖ₑ ≤
          ∫⁻ y : E, ENNReal.ofReal (heatKernel ε y) * ‖H k (x - y)‖ₑ ∂volume := by
        rw [convolution_def]
        refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => ?_)
        simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, eNorm_mul,
          Real.eNorm_eq_ofReal (heatKernel_pos hε y).le]
      have hsub_am : AEMeasurable (fun y : E => ‖H k (x - y)‖ₑ) volume :=
        ((hH k).comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).eNorm
      have hjen := lintegral_mul_rpow_le₁ (q := 2) one_le_two hw_meas.aemeasurable hsub_am hw_int.le
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, one_mul] using
        (ENNReal.rpow_le_rpow hconv zero_le_two).trans hjen
    have hsum_le : (∑' k : ℕ, ‖(heatKernel ε ⋆ H k) x‖ₑ ^ (2 : ℝ)) ≤
        ∫⁻ y : E, ENNReal.ofReal (heatKernel ε y) *
          (∑' k : ℕ, ‖H k (x - y)‖ₑ ^ (2 : ℝ)) ∂volume := by
      calc ∑' k : ℕ, ‖(heatKernel ε ⋆ H k) x‖ₑ ^ (2 : ℝ)
          ≤ ∑' k : ℕ, ∫⁻ y : E, ENNReal.ofReal (heatKernel ε y) *
              ‖H k (x - y)‖ₑ ^ (2 : ℝ) ∂volume := tsum_le_tsum hmode
        _ = ∫⁻ y : E, ∑' k : ℕ, ENNReal.ofReal (heatKernel ε y) *
              ‖H k (x - y)‖ₑ ^ (2 : ℝ) ∂volume :=
            (lintegral_tsum fun k => (hw_meas.aemeasurable.mul
              (((hH k).comp_quasiMeasurePreserving
                (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
                  ).eNorm.pow_const (2 : ℝ)))).symm
        _ = ∫⁻ y : E, ENNReal.ofReal (heatKernel ε y) *
              (∑' k : ℕ, ‖H k (x - y)‖ₑ ^ (2 : ℝ)) ∂volume :=
            lintegral_congr fun y => ENNReal.tsum_mul_left
    have hf_am : AEMeasurable (fun y : E => ∑' k : ℕ, ‖H k (x - y)‖ₑ ^ (2 : ℝ)) volume :=
      AEMeasurable.tsum fun k =>
        ((hH k).comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving).eNorm.pow_const
            (2 : ℝ)
    have hjen2 := lintegral_mul_rpow_le₁ hp2 hw_meas.aemeasurable hf_am hw_int.le
    simpa only [ENNReal.one_rpow, one_mul] using
      (ENNReal.rpow_le_rpow hsum_le (by linarith)).trans hjen2
  have hprod_am : AEMeasurable (fun q : E × E => ENNReal.ofReal (heatKernel ε q.2) *
      (∑' k : ℕ, ‖H k (q.1 - q.2)‖ₑ ^ (2 : ℝ)) ^ (p / 2)) (volume.prod volume) := by
    have hsub_mp : QuasiMeasurePreserving (fun q : E × E => q.1 - q.2)
        (volume.prod volume) volume :=
      (Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
        (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
    exact (hw_meas.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
      ((AEMeasurable.tsum fun k =>
        ((hH k).comp_quasiMeasurePreserving hsub_mp).eNorm.pow_const (2 : ℝ)).pow_const (p / 2))
  calc ∫⁻ x : E, (∑' k : ℕ, ‖(heatKernel ε ⋆ H k) x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume
      ≤ ∫⁻ x : E, ∫⁻ y : E, ENNReal.ofReal (heatKernel ε y) *
          (∑' k : ℕ, ‖H k (x - y)‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂volume :=
        lintegral_mono hpt
    _ = ∫⁻ y : E, ∫⁻ x : E, ENNReal.ofReal (heatKernel ε y) *
          (∑' k : ℕ, ‖H k (x - y)‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂volume :=
        lintegral_lintegral_swap hprod_am
    _ = ∫⁻ y : E, ENNReal.ofReal (heatKernel ε y) *
          (∫⁻ x : E, (∑' k : ℕ, ‖H k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume) ∂volume := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun z => (∑' k : ℕ, ‖H k z‖ₑ ^ (2 : ℝ)) ^ (p / 2)) y]
    _ = ∫⁻ x : E, (∑' k : ℕ, ‖H k x‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume := by
        rw [lintegral_mul_const _ hw_meas, hw_int, one_mul]

/-- Unique dyadic subinterval index `j < 2 ^ m` containing any `s ∈ Set.Ioc 0 T` (`T > 0`). -/
private lemma exists_unique_mem_Ioc_dyadicTimeGrid {T : ℝ≥0} (hT : 0 < T) (m : ℕ) {s : ℝ≥0}
    (hs : s ∈ Set.Ioc (0 : ℝ≥0) T) :
    ∃! j : ℕ, j < 2 ^ m ∧ s ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1)) := by
  let u := dyadicTimeGrid T m
  have hst_mono : StrictMono u := by
    intro a b hab
    change ((a : ℝ≥0) * T / (2 : ℝ≥0) ^ m) < ((b : ℝ≥0) * T / (2 : ℝ≥0) ^ m)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) hT) (by positivity)
  have hex : ∃ j, j < 2 ^ m ∧ s ∈ Set.Ioc (u j) (u (j + 1)) := by
    have hP : ∃ k, k ≤ 2 ^ m ∧ s ≤ u k := ⟨2 ^ m, le_rfl, by simpa [u] using hs.2⟩
    set k₀ := Nat.find hP
    have hk₀ : k₀ ≤ 2 ^ m ∧ s ≤ u k₀ := Nat.find_spec hP
    have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      have : s ≤ 0 := by simpa [u, hk0] using hk₀.2
      exact not_lt_of_ge this hs.1
    refine ⟨k₀ - 1, by omega, ?_, by rw [Nat.sub_add_cancel hk₀_pos]; exact hk₀.2⟩
    by_contra hle
    exact Nat.find_min hP (Nat.sub_lt hk₀_pos one_pos) ⟨by omega, not_lt.mp hle⟩
  obtain ⟨j, hj_lt, hj_mem⟩ := hex
  refine ⟨j, ⟨hj_lt, hj_mem⟩, fun j' ⟨_, hj'_mem⟩ => ?_⟩
  rcases lt_trichotomy j' j with hlt | rfl | hgt
  · exfalso
    have hle : u (j' + 1) ≤ u j := hst_mono.monotone hlt
    exact not_lt_of_ge (hj'_mem.2.trans hle) hj_mem.1
  · rfl
  · exfalso
    have hle : u (j + 1) ≤ u j' := hst_mono.monotone hgt
    exact not_lt_of_ge (hj_mem.2.trans hle) hj'_mem.1

/-- Direct joint measurability in `(s, x) : ℝ≥0 × E` of `‖spatialElemField ...‖ₑ` at fixed `ω`. -/
private lemma measurable_enorm_spatialElemField_fixed
    (T : ℝ≥0) (m K : ℕ) (h : ℝ) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) (ω : Ω) (k : ℕ) :
    Measurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      ‖spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a q.1 ω k q.2‖ₑ) := by
  refine Measurable.eNorm ?_
  by_cases hk : k < K
  · have heq : (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a q.1 ω k q.2) =
      fun q => ∑ j ∈ range (2 ^ m), {r : ℝ≥0 × EuclideanSpace ℝ (Fin d) |
        r.1 ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))}.indicator
          (fun r => ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a j ω k α) r.2) q := by
      ext q
      rw [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def, ite_eq_left hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hq : q.1 ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))
      · rw [Set.indicator_of_mem hq,
          Set.indicator_of_mem (show q ∈ {r : ℝ≥0 × EuclideanSpace ℝ (Fin d) |
            r.1 ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))} from hq)]
      · rw [Set.indicator_of_notMem hq,
          Set.indicator_of_notMem (show q ∉ {r : ℝ≥0 × EuclideanSpace ℝ (Fin d) |
            r.1 ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))} from hq)]
    rw [heq]
    refine Finset.measurable_sum (range (2 ^ m)) fun j _ => ?_
    refine (Finset.measurable_sum S fun α _ =>
      (measurable_const.indicator (measurableSet_spatialBox h α)).comp measurable_snd).indicator ?_
    exact measurableSet_Ioc.preimage measurable_fst
  · have h0 : (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a q.1 ω k q.2) = 0 :=
      funext fun q => spatialElemField_of_ge _ _ _ _ _ _ _ _ (not_lt.mp hk) q.2
    rw [h0]; exact measurable_const

/-- Piecewise-constant time-discretization kernel difference for `stochasticHalfKernel`. -/
private noncomputable def timeDiscKernelDiff (d : ℕ) (T : ℝ≥0) (m₀ : ℕ) (ε₀ : ℝ)
    (t s : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ range (2 ^ m₀), (Set.Ioc (dyadicTimeGrid T m₀ j) (dyadicTimeGrid T m₀ (j + 1))).indicator
    (fun _ => stochasticHalfKernel d (max ((t : ℝ) - (dyadicTimeGrid T m₀ j : ℝ)) 0 + ε₀) z -
      stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) z) s

private lemma timeDiscKernelDiff_meas_and_L1
    {T : ℝ≥0} (hT : 0 < T) {ε₀ L : ℝ} (hε₀ : 0 < ε₀) (hL : 0 < L)
    {m₀ : ℕ} (hmesh : (T : ℝ) / (2 : ℝ) ^ m₀ ≤ ε₀)
    (hLip : ∀ a b : ℝ, ε₀ ≤ a → ε₀ ≤ b → |b - a| ≤ ε₀ →
      ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticHalfKernel d b z - stochasticHalfKernel d a z| ≤ L * |b - a|)
    {t : ℝ≥0} (ht : t ∈ Set.Ioc (0 : ℝ≥0) T) :
    Measurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      ‖timeDiscKernelDiff d T m₀ ε₀ t q.1 q.2‖ₑ) ∧
    ∀ s ∈ Set.Ioc (0 : ℝ≥0) t, ∫⁻ z : EuclideanSpace ℝ (Fin d),
      ‖timeDiscKernelDiff d T m₀ ε₀ t s z‖ₑ ∂volume ≤
      ENNReal.ofReal (L * ((T : ℝ) / (2 : ℝ) ^ m₀)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let u := dyadicTimeGrid T m₀
  set dt : ℝ := (T : ℝ) / (2 : ℝ) ^ m₀
  refine ⟨?_, fun s hs => ?_⟩
  · refine (Finset.measurable_sum (range (2 ^ m₀)) fun j _ => ?_).eNorm
    have hm1 : Measurable (fun q : ℝ≥0 × E =>
        stochasticHalfKernel d (max ((t : ℝ) - (u j : ℝ)) 0 + ε₀) q.2 -
          stochasticHalfKernel d ((t : ℝ) - (q.1 : ℝ) + ε₀) q.2) :=
      ((measurable_stochasticHalfKernel_uncurry d).comp
          (measurable_const.prodMk measurable_snd)).sub
        ((measurable_stochasticHalfKernel_uncurry d).comp
          (((measurable_const.sub (NNReal.continuous_coe.measurable.comp measurable_fst)).add
            measurable_const).prodMk measurable_snd))
    exact hm1.indicator (measurableSet_Ioc.preimage measurable_fst)
  · obtain ⟨j, ⟨hj_lt, hj_mem⟩, hj_uniq⟩ :=
      exists_unique_mem_Ioc_dyadicTimeGrid hT m₀ ⟨hs.1, hs.2.trans ht.2⟩
    have hK_eq (z : E) : timeDiscKernelDiff d T m₀ ε₀ t s z =
        stochasticHalfKernel d ((t : ℝ) - (u j : ℝ) + ε₀) z -
          stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) z := by
      have hs_eq : timeDiscKernelDiff d T m₀ ε₀ t s z =
          (Set.Ioc (u j) (u (j + 1))).indicator
            (fun _ => stochasticHalfKernel d (max ((t : ℝ) - (u j : ℝ)) 0 + ε₀) z -
              stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) z) s :=
        Finset.sum_eq_single j
          (fun j' hj' hne => Set.indicator_of_notMem
            (fun hm => hne (hj_uniq j' ⟨Finset.mem_range.mp hj', hm⟩)) _)
          (fun hnot => absurd (Finset.mem_range.mpr hj_lt) hnot)
      rw [hs_eq, Set.indicator_of_mem hj_mem]
      have hts : (u j : ℝ) ≤ (t : ℝ) := by exact_mod_cast hj_mem.1.le.trans hs.2
      rw [max_eq_left (sub_nonneg.mpr hts)]
    have haε : ε₀ ≤ (t : ℝ) - (s : ℝ) + ε₀ := by linarith [show (s : ℝ) ≤ t from hs.2]
    have hbε : ε₀ ≤ (t : ℝ) - (u j : ℝ) + ε₀ := by
      linarith [show (u j : ℝ) ≤ t by exact_mod_cast hj_mem.1.le.trans hs.2]
    have habs_le : |((t : ℝ) - (u j : ℝ) + ε₀) - ((t : ℝ) - (s : ℝ) + ε₀)| ≤ dt := by
      rw [show ((t : ℝ) - (u j : ℝ) + ε₀) - ((t : ℝ) - (s : ℝ) + ε₀) = (s : ℝ) - (u j : ℝ) by ring,
        abs_of_nonneg (sub_nonneg.mpr (show (u j : ℝ) ≤ s from hj_mem.1.le))]
      linarith [show (s : ℝ) ≤ u (j + 1) from hj_mem.2, dyadicTimeGrid_step T m₀ j]
    have hint_diff : Integrable (fun z : E =>
        |stochasticHalfKernel d ((t : ℝ) - (u j : ℝ) + ε₀) z -
          stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) z|) volume :=
      ((integrable_stochasticHalfKernel (hε₀.trans_le hbε)).sub
        (integrable_stochasticHalfKernel (hε₀.trans_le haε))).abs
    have hlin : ∫⁻ z : E, ‖timeDiscKernelDiff d T m₀ ε₀ t s z‖ₑ ∂volume = ENNReal.ofReal (∫ z : E,
        |stochasticHalfKernel d ((t : ℝ) - (u j : ℝ) + ε₀) z -
          stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) z|) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_diff (.of_forall fun _ => abs_nonneg _)]
      exact lintegral_congr fun z => by rw [hK_eq z, Real.eNorm_eq_ofReal_abs]
    rw [hlin]
    exact ENNReal.ofReal_le_ofReal ((hLip _ _ haε hbε (habs_le.trans hmesh)).trans
      (mul_le_mul_of_nonneg_left habs_le hL.le))

private lemma timeDiscError_inner_le
    {T : ℝ≥0} (hT : 0 < T) {ε₀ L h₀ : ℝ} (hε₀ : 0 < ε₀)
    {m₀ K₀ : ℕ} {S₀ : Finset (Fin d → ℤ)} {a₀ : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    (ω : Ω) {t : ℝ≥0} (ht : t ∈ Set.Ioc (0 : ℝ≥0) T)
    (hK_meas : Measurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      ‖timeDiscKernelDiff d T m₀ ε₀ t q.1 q.2‖ₑ))
    (hK_L1 : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t, ∫⁻ z : EuclideanSpace ℝ (Fin d),
      ‖timeDiscKernelDiff d T m₀ ε₀ t s z‖ₑ ∂volume ≤
      ENNReal.ofReal (L * ((T : ℝ) / (2 : ℝ) ^ m₀)))
    (x : EuclideanSpace ℝ (Fin d)) {s : ℝ≥0} (hs : s ∈ Set.Ioc (0 : ℝ≥0) t) (k : ℕ) :
    ‖cylElemIntegrand (dyadicTimeGrid T m₀) (2 ^ m₀) K₀
        (fun i ω k => ∫ y : EuclideanSpace ℝ (Fin d),
          stochasticHalfKernel d (max ((t : ℝ) - (dyadicTimeGrid T m₀ i : ℝ)) 0 + ε₀) (x - y) *
            (∑ α ∈ S₀, (spatialBox h₀ α).indicator (fun _ => a₀ i ω k α) y)) s ω k -
      ∫ y : EuclideanSpace ℝ (Fin d),
        stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) (x - y) *
          spatialElemField (dyadicTimeGrid T m₀) (2 ^ m₀) K₀ h₀ S₀ a₀ s ω k y‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (L * ((T : ℝ) / (2 : ℝ) ^ m₀)) *
        ∫⁻ z : EuclideanSpace ℝ (Fin d), ‖timeDiscKernelDiff d T m₀ ε₀ t s z‖ₑ *
          ‖spatialElemField (dyadicTimeGrid T m₀) (2 ^ m₀) K₀ h₀ S₀ a₀ s ω k (x - z)‖ₑ ^
            (2 : ℝ) ∂volume := by
  let E := EuclideanSpace ℝ (Fin d)
  let u := dyadicTimeGrid T m₀
  let H := spatialElemField u (2 ^ m₀) K₀ h₀ S₀ a₀
  change ‖cylElemIntegrand u (2 ^ m₀) K₀ (fun i ω k => ∫ y : E,
      stochasticHalfKernel d (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀) (x - y) *
        (∑ α ∈ S₀, (spatialBox h₀ α).indicator (fun _ => a₀ i ω k α) y)) s ω k -
      ∫ y : E, stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) (x - y) * H s ω k y‖ₑ ^ (2 : ℝ) ≤
    ENNReal.ofReal (L * ((T : ℝ) / (2 : ℝ) ^ m₀)) *
      ∫⁻ z : E, ‖timeDiscKernelDiff d T m₀ ε₀ t s z‖ₑ * ‖H s ω k (x - z)‖ₑ ^ (2 : ℝ) ∂volume
  by_cases hk : k < K₀
  · obtain ⟨j, ⟨hj_lt, hj_mem⟩, hj_uniq⟩ :=
      exists_unique_mem_Ioc_dyadicTimeGrid hT m₀ ⟨hs.1, hs.2.trans ht.2⟩
    have hLHS_eq : cylElemIntegrand u (2 ^ m₀) K₀ (fun i ω k => ∫ y : E,
        stochasticHalfKernel d (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀) (x - y) *
          (∑ α ∈ S₀, (spatialBox h₀ α).indicator (fun _ => a₀ i ω k α) y)) s ω k =
        ∫ y : E, stochasticHalfKernel d (max ((t : ℝ) - (u j : ℝ)) 0 + ε₀) (x - y) *
          (∑ α ∈ S₀, (spatialBox h₀ α).indicator (fun _ => a₀ j ω k α) y) := by
      rw [cylElemIntegrand_def, ite_eq_left hk,
        Finset.sum_eq_single j
          (fun j' hj' hne => Set.indicator_of_notMem
            (fun hm => hne (hj_uniq j' ⟨Finset.mem_range.mp hj', hm⟩)) _)
          (fun hnot => absurd (Finset.mem_range.mpr hj_lt) hnot), Set.indicator_of_mem hj_mem]
    have hH_eq (y : E) : H s ω k y =
        ∑ α ∈ S₀, (spatialBox h₀ α).indicator (fun _ => a₀ j ω k α) y := by
      change spatialElemField u (2 ^ m₀) K₀ h₀ S₀ a₀ s ω k y = _
      rw [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def, ite_eq_left hk,
        Finset.sum_eq_single j
          (fun j' hj' hne => Set.indicator_of_notMem
            (fun hm => hne (hj_uniq j' ⟨Finset.mem_range.mp hj', hm⟩)) _)
          (fun hnot => absurd (Finset.mem_range.mpr hj_lt) hnot), Set.indicator_of_mem hj_mem]
    have hK_eq (z : E) : timeDiscKernelDiff d T m₀ ε₀ t s z =
        stochasticHalfKernel d (max ((t : ℝ) - (u j : ℝ)) 0 + ε₀) z -
          stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) z := by
      rw [show timeDiscKernelDiff d T m₀ ε₀ t s z = (Set.Ioc (u j) (u (j + 1))).indicator
        (fun _ => stochasticHalfKernel d (max ((t : ℝ) - (u j : ℝ)) 0 + ε₀) z -
          stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) z) s from
        Finset.sum_eq_single j
          (fun j' hj' hne => Set.indicator_of_notMem
            (fun hm => hne (hj_uniq j' ⟨Finset.mem_range.mp hj', hm⟩)) _)
          (fun hnot => absurd (Finset.mem_range.mpr hj_lt) hnot), Set.indicator_of_mem hj_mem]
    have hint_ker (v : ℝ) (hv : 0 < v) :
        Integrable (fun y : E => stochasticHalfKernel d v (x - y) * H s ω k y) volume := by
      have heq : (fun y : E => stochasticHalfKernel d v (x - y) * H s ω k y) =
          fun y => ∑ α ∈ S₀, (spatialBox h₀ α).indicator
            (fun y => a₀ j ω k α * stochasticHalfKernel d v (x - y)) y := by
        ext y; rw [hH_eq y, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases hy : y ∈ spatialBox h₀ α <;> simp [hy, mul_comm]
      rw [heq]
      exact integrable_finsetSum S₀ fun α _ =>
        (((integrable_stochasticHalfKernel (d := d) hv).comp_sub_left x).const_mul _).indicator
          (measurableSet_spatialBox h₀ α)
    have hv1 : 0 < max ((t : ℝ) - (u j : ℝ)) 0 + ε₀ := by
      linarith [le_max_right ((t : ℝ) - (u j : ℝ)) 0]
    have hv2 : 0 < (t : ℝ) - (s : ℝ) + ε₀ := by have : (s : ℝ) ≤ (t : ℝ) := hs.2; linarith
    have hdiff_int : cylElemIntegrand u (2 ^ m₀) K₀ (fun i ω k => ∫ y : E,
          stochasticHalfKernel d (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀) (x - y) *
            (∑ α ∈ S₀, (spatialBox h₀ α).indicator (fun _ => a₀ i ω k α) y)) s ω k -
        ∫ y : E, stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) (x - y) * H s ω k y =
        ∫ z : E, timeDiscKernelDiff d T m₀ ε₀ t s z * H s ω k (x - z) := by
      rw [hLHS_eq, show (fun y : E => stochasticHalfKernel d (max ((t : ℝ) - (u j : ℝ)) 0 + ε₀)
          (x - y) * (∑ α ∈ S₀, (spatialBox h₀ α).indicator (fun _ => a₀ j ω k α) y)) =
          fun y => stochasticHalfKernel d (max ((t : ℝ) - (u j : ℝ)) 0 + ε₀) (x - y) * H s ω k y
          from funext fun y => by rw [hH_eq y],
        ← integral_sub (hint_ker _ hv1) (hint_ker _ hv2),
        ← integral_sub_left_eq_self (fun y : E =>
          stochasticHalfKernel d (max ((t : ℝ) - (u j : ℝ)) 0 + ε₀) (x - y) * H s ω k y -
            stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) (x - y) * H s ω k y) volume x]
      exact integral_congr_ae (.of_forall fun z => by simp only [sub_sub_cancel, hK_eq z, sub_mul])
    rw [hdiff_int]
    have hlin_le : ‖∫ z : E, timeDiscKernelDiff d T m₀ ε₀ t s z * H s ω k (x - z)‖ₑ ≤
        ∫⁻ z : E, ‖timeDiscKernelDiff d T m₀ ε₀ t s z‖ₑ * ‖H s ω k (x - z)‖ₑ ∂volume :=
      (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun z => eNorm_mul _ _)
    have hpairK : Measurable (fun z : E => (s, z)) := measurable_const.prodMk measurable_id
    have hpairH : Measurable (fun z : E => (s, x - z)) :=
      measurable_const.prodMk (measurable_const.sub measurable_id)
    have hjen := lintegral_mul_rpow_le₁ (q := 2) one_le_two
      (hK_meas.comp hpairK).aemeasurable
      ((measurable_enorm_spatialElemField_fixed T m₀ K₀ h₀ S₀ a₀ ω k).comp hpairH).aemeasurable
      (hK_L1 s hs)
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, Function.comp_apply] using
      (ENNReal.rpow_le_rpow hlin_le zero_le_two).trans hjen
  · have h1 : cylElemIntegrand u (2 ^ m₀) K₀ (fun i ω k => ∫ y : E,
        stochasticHalfKernel d (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀) (x - y) *
          (∑ α ∈ S₀, (spatialBox h₀ α).indicator (fun _ => a₀ i ω k α) y)) s ω k = 0 := by
      rw [cylElemIntegrand_def, ite_eq_right hk]
    have h2 : H s ω k = 0 := funext fun y =>
      spatialElemField_of_ge u (2 ^ m₀) K₀ h₀ S₀ a₀ s ω (not_lt.mp hk) y
    simp [h1, h2]

/-- Abstract Fubini + weighted Jensen estimate for a time-space convolution weight `w` and
nonnegative field `g`. -/
private lemma lintegral_convWeight_rpow_le
    {T t : ℝ≥0} (ht : t ∈ Set.Ioc (0 : ℝ≥0) T) {p c : ℝ} (hp : 2 ≤ p) (hc : 0 < c)
    {w g : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hw : Measurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => w q.1 q.2))
    (hg : Measurable (fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) => g q.1 q.2))
    (hw_L1 : ∀ s ∈ Set.Ioc (0 : ℝ≥0) t,
      ∫⁻ z : EuclideanSpace ℝ (Fin d), w s z ∂volume ≤ ENNReal.ofReal c) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d),
      (ENNReal.ofReal c * ∫⁻ s in Set.Ioc (0 : ℝ≥0) t,
        ∫⁻ z : EuclideanSpace ℝ (Fin d), w s z * g s (x - z) ∂volume ∂nnvolume) ^ (p / 2)
        ∂volume ≤
      ENNReal.ofReal (c ^ p * (T : ℝ) ^ (p / 2 - 1)) *
        ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
          (g s y) ^ (p / 2) ∂volume ∂nnvolume := by
  let E := EuclideanSpace ℝ (Fin d)
  let μt : Measure ℝ≥0 := nnvolume.restrict (Set.Ioc (0 : ℝ≥0) t)
  have hp2 : 1 ≤ p / 2 := by linarith
  have hp2_pos : 0 < p / 2 := by linarith
  have hw_prod : ∫⁻ q : ℝ≥0 × E, w q.1 q.2 ∂(μt.prod volume) ≤ ENNReal.ofReal ((T : ℝ) * c) := by
    rw [lintegral_prod _ hw.aemeasurable]
    calc ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∫⁻ z : E, w s z ∂volume ∂nnvolume
        ≤ ∫⁻ _s in Set.Ioc (0 : ℝ≥0) t, ENNReal.ofReal c ∂nnvolume :=
          setLIntegral_mono_ae' measurableSet_Ioc (.of_forall hw_L1)
      _ = ENNReal.ofReal c * nnvolume (Set.Ioc (0 : ℝ≥0) t) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (T : ℝ) := by
          rw [nnvolume_Ioc, tsub_zero, ← ENNReal.ofReal_coe_nnreal]
          exact mul_le_mul_right (ENNReal.ofReal_le_ofReal ht.2) _
      _ = ENNReal.ofReal ((T : ℝ) * c) := by rw [mul_comm, ENNReal.ofReal_mul (NNReal.coe_nonneg T)]
  have hx_le (x : E) : (ENNReal.ofReal c * ∫⁻ s in Set.Ioc (0 : ℝ≥0) t,
      ∫⁻ z : E, w s z * g s (x - z) ∂volume ∂nnvolume) ^ (p / 2) ≤
      ENNReal.ofReal (c ^ (p / 2)) * (ENNReal.ofReal ((T : ℝ) * c) ^ (p / 2 - 1) *
        ∫⁻ q : ℝ≥0 × E, w q.1 q.2 * (g q.1 (x - q.2)) ^ (p / 2) ∂(μt.prod volume)) := by
    have hg_x : Measurable (fun q : ℝ≥0 × E => g q.1 (x - q.2)) :=
      hg.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
    have hm_prod : Measurable (fun q : ℝ≥0 × E => w q.1 q.2 * g q.1 (x - q.2)) := hw.mul hg_x
    rw [← lintegral_prod _ hm_prod.aemeasurable, ENNReal.mul_rpow_of_nonneg _ _ hp2_pos.le,
      ENNReal.ofReal_rpow_of_nonneg hc.le hp2_pos.le]
    exact mul_le_mul_right (lintegral_mul_rpow_le₁ hp2 hw.aemeasurable hg_x.aemeasurable hw_prod) _
  have hconst : ENNReal.ofReal (c ^ (p / 2)) *
      (ENNReal.ofReal ((T : ℝ) * c) ^ (p / 2 - 1) * ENNReal.ofReal c) =
      ENNReal.ofReal (c ^ p * (T : ℝ) ^ (p / 2 - 1)) := by
    have hT_nn : (0 : ℝ) ≤ (T : ℝ) := NNReal.coe_nonneg T
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hT_nn hc.le) (sub_nonneg.mpr hp2),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [Real.mul_rpow hT_nn hc.le]
    have hpow : c ^ (p / 2) * c ^ (p / 2 - 1) * c = c ^ p := by
      rw [← Real.rpow_add hc, ← Real.rpow_add_one hc.ne']; congr 1; ring
    rw [← hpow]; ring
  have hprod_m : Measurable (fun q : E × (ℝ≥0 × E) =>
      w q.2.1 q.2.2 * (g q.2.1 (q.1 - q.2.2)) ^ (p / 2)) :=
    (hw.comp measurable_snd).mul ((hg.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.sub (measurable_snd.comp measurable_snd)))).pow_const (p / 2))
  calc ∫⁻ x : E, _ ∂volume
      ≤ ∫⁻ x : E, ENNReal.ofReal (c ^ (p / 2)) * (ENNReal.ofReal ((T : ℝ) * c) ^ (p / 2 - 1) *
          ∫⁻ q : ℝ≥0 × E, w q.1 q.2 * (g q.1 (x - q.2)) ^ (p / 2) ∂(μt.prod volume)) ∂volume :=
        lintegral_mono hx_le
    _ = ENNReal.ofReal (c ^ (p / 2)) * ENNReal.ofReal ((T : ℝ) * c) ^ (p / 2 - 1) *
          ∫⁻ x : E, ∫⁻ q : ℝ≥0 × E, w q.1 q.2 * (g q.1 (x - q.2)) ^ (p / 2)
            ∂(μt.prod volume) ∂volume := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _
            (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp2) ENNReal.ofReal_ne_top), mul_assoc]
    _ = ENNReal.ofReal (c ^ (p / 2)) * ENNReal.ofReal ((T : ℝ) * c) ^ (p / 2 - 1) *
          ∫⁻ q : ℝ≥0 × E, w q.1 q.2 * (∫⁻ y : E, (g q.1 y) ^ (p / 2) ∂volume)
            ∂(μt.prod volume) := by
        congr 1; rw [lintegral_lintegral_swap hprod_m.aemeasurable]
        refine lintegral_congr fun q => ?_
        have hg_q : Measurable (fun x : E => (g q.1 (x - q.2)) ^ (p / 2)) :=
          (hg.comp (measurable_const.prodMk (measurable_id.sub measurable_const))).pow_const (p / 2)
        rw [lintegral_const_mul _ hg_q,
          lintegral_sub_right_eq_self (fun z => (g q.1 z) ^ (p / 2)) q.2]
    _ = ENNReal.ofReal (c ^ (p / 2)) * ENNReal.ofReal ((T : ℝ) * c) ^ (p / 2 - 1) *
          ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, (∫⁻ z : E, w s z ∂volume) *
            (∫⁻ y : E, (g s y) ^ (p / 2) ∂volume) ∂nnvolume := by
        congr 1
        have hm_q : Measurable (fun q : ℝ≥0 × E =>
            w q.1 q.2 * ∫⁻ y : E, (g q.1 y) ^ (p / 2) ∂volume) :=
          hw.mul (((hg.pow_const (p / 2)).lintegral_prod_right').comp measurable_fst)
        rw [lintegral_prod _ hm_q.aemeasurable]
        refine lintegral_congr fun s => ?_
        dsimp only
        exact lintegral_mul_const _ (show Measurable (fun z : E => w s z) from
          hw.comp (measurable_const.prodMk measurable_id))
    _ ≤ ENNReal.ofReal (c ^ (p / 2)) * ENNReal.ofReal ((T : ℝ) * c) ^ (p / 2 - 1) *
          ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ENNReal.ofReal c *
            (∫⁻ y : E, (g s y) ^ (p / 2) ∂volume) ∂nnvolume :=
        mul_le_mul_right (setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun s hs =>
          mul_le_mul_left (hw_L1 s hs) _)) _
    _ = ENNReal.ofReal (c ^ p * (T : ℝ) ^ (p / 2 - 1)) *
          ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∫⁻ y : E, (g s y) ^ (p / 2) ∂volume ∂nnvolume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
          mul_assoc (ENNReal.ofReal (c ^ (p / 2))), hconst]
    _ ≤ ENNReal.ofReal (c ^ p * (T : ℝ) ^ (p / 2 - 1)) *
          ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E, (g s y) ^ (p / 2) ∂volume ∂nnvolume :=
        mul_le_mul_right (lintegral_mono_set (Set.Ioc_subset_Ioc_right ht.2)) _

/-- Fixed-`(ω, t)` time-discretization error bound for an elementary field. -/
private lemma lintegral_timeDiscError_fixed_le
    {T : ℝ≥0} (hT : 0 < T) {p ε₀ L h₀ : ℝ} (hp : 2 ≤ p) (hε₀ : 0 < ε₀) (hL : 0 < L)
    {m₀ K₀ : ℕ} (hmesh : (T : ℝ) / (2 : ℝ) ^ m₀ ≤ ε₀)
    (hLip : ∀ a b : ℝ, ε₀ ≤ a → ε₀ ≤ b → |b - a| ≤ ε₀ →
      ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticHalfKernel d b z - stochasticHalfKernel d a z| ≤ L * |b - a|)
    {S₀ : Finset (Fin d → ℤ)} {a₀ : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ}
    (ω : Ω) (t : ℝ≥0) (ht : t ∈ Set.Ioc (0 : ℝ≥0) T) :
    let u := dyadicTimeGrid T m₀
    let H := spatialElemField u (2 ^ m₀) K₀ h₀ S₀ a₀
    let dt := (T : ℝ) / (2 : ℝ) ^ m₀
    ∫⁻ x : EuclideanSpace ℝ (Fin d), (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ,
      ‖cylElemIntegrand u (2 ^ m₀) K₀ (fun i ω k => ∫ y : EuclideanSpace ℝ (Fin d),
        stochasticHalfKernel d (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀) (x - y) *
          (∑ α ∈ S₀, (spatialBox h₀ α).indicator (fun _ => a₀ i ω k α) y)) s ω k -
        ∫ y : EuclideanSpace ℝ (Fin d),
          stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) (x - y) * H s ω k y‖ₑ ^
          (2 : ℝ) ∂nnvolume) ^ (p / 2) ∂volume ≤
      ENNReal.ofReal ((L * dt) ^ p * (T : ℝ) ^ (p / 2 - 1)) *
        ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
          (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume := by
  intro u H dt
  let E := EuclideanSpace ℝ (Fin d)
  have hc_pos : 0 < L * dt := mul_pos hL (div_pos hT (by positivity))
  obtain ⟨hK_meas, hK_L1⟩ := timeDiscKernelDiff_meas_and_L1 hT hε₀ hL hmesh hLip ht
  have hH_meas (k : ℕ) : Measurable (fun q : ℝ≥0 × E => ‖H q.1 ω k q.2‖ₑ) :=
    measurable_enorm_spatialElemField_fixed T m₀ K₀ h₀ S₀ a₀ ω k
  have hg_meas : Measurable (fun q : ℝ≥0 × E => ∑' k : ℕ, ‖H q.1 ω k q.2‖ₑ ^ (2 : ℝ)) :=
    Measurable.tsum fun (k : ℕ) => (hH_meas k).pow_const (2 : ℝ)
  have hmono : ∫⁻ x : E, (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ,
      ‖cylElemIntegrand u (2 ^ m₀) K₀ (fun i ω k => ∫ y : E,
        stochasticHalfKernel d (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀) (x - y) *
          (∑ α ∈ S₀, (spatialBox h₀ α).indicator (fun _ => a₀ i ω k α) y)) s ω k -
        ∫ y : E, stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) (x - y) * H s ω k y‖ₑ ^
          (2 : ℝ) ∂nnvolume) ^ (p / 2) ∂volume ≤
      ∫⁻ x : E, (ENNReal.ofReal (L * dt) * ∫⁻ s in Set.Ioc (0 : ℝ≥0) t,
        ∫⁻ z : E, ‖timeDiscKernelDiff d T m₀ ε₀ t s z‖ₑ *
          (∑' k : ℕ, ‖H s ω k (x - z)‖ₑ ^ (2 : ℝ)) ∂volume ∂nnvolume) ^ (p / 2) ∂volume := by
    refine lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ (by linarith)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun s hs => ?_)
    calc ∑' k : ℕ, _
        ≤ ∑' k : ℕ, ENNReal.ofReal (L * dt) * ∫⁻ z : E, ‖timeDiscKernelDiff d T m₀ ε₀ t s z‖ₑ *
            ‖H s ω k (x - z)‖ₑ ^ (2 : ℝ) ∂volume :=
          tsum_le_tsum fun k => timeDiscError_inner_le hT hε₀ ω ht hK_meas hK_L1 x hs k
      _ = ENNReal.ofReal (L * dt) * ∑' k : ℕ, ∫⁻ z : E, ‖timeDiscKernelDiff d T m₀ ε₀ t s z‖ₑ *
            ‖H s ω k (x - z)‖ₑ ^ (2 : ℝ) ∂volume := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (L * dt) * ∫⁻ z : E, ∑' k : ℕ, ‖timeDiscKernelDiff d T m₀ ε₀ t s z‖ₑ *
            ‖H s ω k (x - z)‖ₑ ^ (2 : ℝ) ∂volume := by
          congr 1
          refine (lintegral_tsum fun k => ?_).symm
          have hpairK : Measurable (fun z : E => (s, z)) := measurable_const.prodMk measurable_id
          have hpairH : Measurable (fun z : E => (s, x - z)) :=
            measurable_const.prodMk (measurable_const.sub measurable_id)
          exact ((hK_meas.comp hpairK).mul
            (((hH_meas k).comp hpairH).pow_const (2 : ℝ))).aemeasurable
      _ = ENNReal.ofReal (L * dt) * ∫⁻ z : E, ‖timeDiscKernelDiff d T m₀ ε₀ t s z‖ₑ *
            (∑' k : ℕ, ‖H s ω k (x - z)‖ₑ ^ (2 : ℝ)) ∂volume := by
          congr 1; exact lintegral_congr fun z => ENNReal.tsum_mul_left
  exact hmono.trans (lintegral_convWeight_rpow_le
    (w := fun s z => ‖timeDiscKernelDiff d T m₀ ε₀ t s z‖ₑ)
    (g := fun s y => ∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ht hp hc_pos hK_meas hg_meas hK_L1)

/-- Time-discretization error bound for a single elementary field `(m₀, K₀, h₀, S₀, a₀)` with
mesh `T / 2 ^ m₀ ≤ ε₀` and `L¹`-time Lipschitz constant `L` on `[ε₀, ∞)`. -/
theorem lintegral_timeDiscError_rpow_le [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} (hT : 0 < T) {p ε₀ L h₀ : ℝ} (hp : 2 ≤ p) (hε₀ : 0 < ε₀) (hL : 0 < L)
    {m₀ K₀ : ℕ} (hmesh : (T : ℝ) / (2 : ℝ) ^ m₀ ≤ ε₀)
    (hLip : ∀ a b : ℝ, ε₀ ≤ a → ε₀ ≤ b → |b - a| ≤ ε₀ →
      ∫ z : EuclideanSpace ℝ (Fin d),
        |stochasticHalfKernel d b z - stochasticHalfKernel d a z| ≤ L * |b - a|)
    {S₀ : Finset (Fin d → ℤ)} {a₀ : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ} :
    let u := dyadicTimeGrid T m₀
    let H := spatialElemField u (2 ^ m₀) K₀ h₀ S₀ a₀
    let c_disc : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℕ → Ω → ℕ → ℝ := fun t x i ω k =>
      ∫ y : EuclideanSpace ℝ (Fin d),
        stochasticHalfKernel d (max ((t : ℝ) - (u i : ℝ)) 0 + ε₀) (x - y) *
          (∑ α ∈ S₀, (spatialBox h₀ α).indicator (fun _ => a₀ i ω k α) y)
    let E_err : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ≥0 → Ω → ℕ → ℝ := fun t x s ω k =>
      cylElemIntegrand u (2 ^ m₀) K₀ (c_disc t x) s ω k -
        ∫ y : EuclideanSpace ℝ (Fin d),
          stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₀) (x - y) * H s ω k y
    ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ, ‖E_err t x s ω k‖ₑ ^ (2 : ℝ) ∂nnvolume) ^ (p / 2)
        ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal ((L * ((T : ℝ) / (2 : ℝ) ^ m₀)) ^ p * (T : ℝ) ^ (p / 2)) *
        ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
          (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
  let E := EuclideanSpace ℝ (Fin d)
  let H := spatialElemField (dyadicTimeGrid T m₀) (2 ^ m₀) K₀ h₀ S₀ a₀
  set dt : ℝ := (T : ℝ) / (2 : ℝ) ^ m₀
  have hdt_pos : 0 < dt := div_pos hT (by positivity)
  have hT_pow : ENNReal.ofReal ((L * dt) ^ p * (T : ℝ) ^ (p / 2 - 1)) *
      nnvolume (Set.Ioc (0 : ℝ≥0) T) = ENNReal.ofReal ((L * dt) ^ p * (T : ℝ) ^ (p / 2)) := by
    rw [nnvolume_Ioc, tsub_zero, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_assoc, ← Real.rpow_add_one (NNReal.coe_pos.mpr hT).ne']
    congr 2; ring
  calc ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E, _ ∂volume ∂nnvolume ∂P
      ≤ ∫⁻ ω, ∫⁻ _t in Set.Ioc (0 : ℝ≥0) T,
          ENNReal.ofReal ((L * dt) ^ p * (T : ℝ) ^ (p / 2 - 1)) *
            ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂nnvolume ∂P :=
        lintegral_mono fun ω => setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun t ht =>
          lintegral_timeDiscError_fixed_le hT hp hε₀ hL hmesh hLip ω t ht)
    _ = ∫⁻ ω, ENNReal.ofReal ((L * dt) ^ p * (T : ℝ) ^ (p / 2)) *
          ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
            (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [setLIntegral_const, mul_right_comm, hT_pow]
    _ = ENNReal.ofReal ((L * dt) ^ p * (T : ℝ) ^ (p / 2)) *
          ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
            (∑' k : ℕ, ‖H s ω k y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Convolution Fubini identity for a bounded `L¹` spatial field `f`:
`∫ y, N_{u + ε}(x - y) * f y = ∫ w, N_u(w) * (K_ε ⋆ f)(x - w)` for `u, ε > 0`. -/
private lemma integral_stochasticHalfKernel_add_mul_eq {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_int : Integrable f volume)
    (hf_bdd : ∃ M : ℝ, ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y : EuclideanSpace ℝ (Fin d), stochasticHalfKernel d (u + ε) (x - y) * f y =
      ∫ w : EuclideanSpace ℝ (Fin d), stochasticHalfKernel d u w * (heatKernel ε ⋆ f) (x - w) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨M, hM⟩ := hf_bdd
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  have hNu := integrable_stochasticHalfKernel (d := d) hu
  have hKε := integrable_heatKernel (E := E) hε
  have hprod : Integrable (fun p : E × E =>
      stochasticHalfKernel d u p.2 * heatKernel ε (x - p.1 - p.2) * f p.1)
      (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : E × E =>
        stochasticHalfKernel d u p.2 * heatKernel ε (x - p.1 - p.2) * f p.1)
        (volume.prod volume) :=
      ((((measurable_stochasticHalfKernel_uncurry d).comp
          (measurable_const.prodMk measurable_snd)).aestronglyMeasurable).mul
        (((contDiff_heatKernel (k := ⊤) ε).continuous.measurable.comp
          ((measurable_const.sub measurable_fst).sub measurable_snd)).aestronglyMeasurable)).mul
        (hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hm.eNorm]
    have hK_L1 : ∫⁻ z : E, ‖heatKernel ε z‖ₑ ∂volume < ⊤ := hKε.hasFiniteIntegral
    have hN_L1 : ∫⁻ z : E, ‖stochasticHalfKernel d u z‖ₑ ∂volume < ⊤ := hNu.hasFiniteIntegral
    calc ∫⁻ y : E, ∫⁻ w : E,
            ‖stochasticHalfKernel d u w * heatKernel ε (x - y - w) * f y‖ₑ ∂volume ∂volume
        ≤ ∫⁻ y : E, ‖f y‖ₑ * (ENNReal.ofReal ((4 * π * ε) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
            ∫⁻ w : E, ‖stochasticHalfKernel d u w‖ₑ ∂volume) ∂volume := by
          refine lintegral_mono fun y => ?_
          rw [← mul_assoc,
            ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top)]
          refine lintegral_mono fun w => ?_
          rw [eNorm_mul, eNorm_mul, mul_comm _ (‖f y‖ₑ), mul_assoc (‖f y‖ₑ)]
          refine mul_le_mul_right ?_ _
          rw [mul_comm (‖stochasticHalfKernel d u w‖ₑ)]
          exact mul_le_mul_left
            ((Real.eNorm_eq_ofReal (heatKernel_pos hε (x - y - w)).le).trans_le
              (ENNReal.ofReal_le_ofReal (heatKernel_le hε (x - y - w)))) _
      _ = (∫⁻ y : E, ‖f y‖ₑ ∂volume) *
            (ENNReal.ofReal ((4 * π * ε) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
              ∫⁻ w : E, ‖stochasticHalfKernel d u w‖ₑ ∂volume) :=
          lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hN_L1.ne)
      _ < ⊤ := ENNReal.mul_lt_top hf_int.hasFiniteIntegral
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN_L1)
  have h1 : (∫ y : E, stochasticHalfKernel d (u + ε) (x - y) * f y) =
      ∫ y : E, ∫ w : E, stochasticHalfKernel d u w * heatKernel ε (x - y - w) * f y := by
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [← stochasticHalfKernel_conv_heatKernel hu hε, convolution_def, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [h1, integral_integral_swap hprod]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [convolution_lsmul_swap, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  rw [show x - w - y = x - y - w by abel]
  ring

/-- Direct joint measurability in `(r, x)` of `spatialElemField` at fixed `ω` and `k`. -/
private lemma stronglyMeasurable_spatialElemField_toNNReal
    (T : ℝ≥0) (m K : ℕ) (h : ℝ) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) (ω : Ω) (k : ℕ) :
    StronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a q.1.toNNReal ω k q.2) := by
  by_cases hk : k < K
  · have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
        spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a q.1.toNNReal ω k q.2) =
      fun q => ∑ j ∈ range (2 ^ m), {r : ℝ × EuclideanSpace ℝ (Fin d) |
        r.1.toNNReal ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))}.indicator
          (fun r => ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a j ω k α) r.2) q := by
      ext q
      rw [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def, ite_eq_left hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hq : q.1.toNNReal ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))
      · rw [Set.indicator_of_mem hq,
          Set.indicator_of_mem (show q ∈ {r : ℝ × EuclideanSpace ℝ (Fin d) |
            r.1.toNNReal ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))} from hq)]
      · rw [Set.indicator_of_notMem hq,
          Set.indicator_of_notMem (show q ∉ {r : ℝ × EuclideanSpace ℝ (Fin d) |
            r.1.toNNReal ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))} from hq)]
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum (range (2 ^ m)) fun j _ => ?_
    refine (Finset.stronglyMeasurable_fun_sum S fun α _ =>
      (stronglyMeasurable_const.indicator (measurableSet_spatialBox h α)).comp_measurable
        measurable_snd).indicator ?_
    exact measurableSet_Ioc.preimage (measurable_real_toNNReal.comp measurable_fst)
  · have h0 : (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
        spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a q.1.toNNReal ω k q.2) = 0 :=
      funext fun q => spatialElemField_of_ge _ _ _ _ _ _ _ _ (not_lt.mp hk) q.2
    rw [h0]; exact stronglyMeasurable_const

/-- Joint measurability of `(r, x) ↦ (heatKernel ε ⋆ H r.toNNReal ω k) x` for an elementary
spatial field `H` on a dyadic time grid. -/
private lemma measurable_heatKernel_conv_spatialElemField
    (T : ℝ≥0) (m K : ℕ) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (S : Finset (Fin d → ℤ))
    (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) (ω : Ω) (k : ℕ) :
    Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      (heatKernel ε ⋆ spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a
        z.1.toNNReal ω k) z.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  by_cases hk : k < K
  · have hbox_cont (α : Fin d → ℤ) :
        Continuous (fun x : E => ∫ y in spatialBox h α, heatKernel ε (x - y)) := by
      let M : ℝ := (4 * π * ε) ^ (-(Module.finrank ℝ E : ℝ) / 2)
      refine continuous_of_dominated (bound := fun _ => M)
        (fun x => ((contDiff_heatKernel (k := ⊤) ε).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (fun x => .of_forall fun y => by
          rw [Real.norm_of_nonneg (heatKernel_pos hε (x - y)).le]; exact heatKernel_le hε (x - y))
        (integrableOn_const (volume_spatialBox_lt_top hh α).ne)
        (.of_forall fun y =>
          (contDiff_heatKernel (k := ⊤) ε).continuous.comp (continuous_id.sub continuous_const))
    have hconv_eq : (fun z : ℝ × E =>
          (heatKernel ε ⋆ spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a
            z.1.toNNReal ω k) z.2) =
        fun z => ∑ j ∈ range (2 ^ m), {q : ℝ × E |
          q.1.toNNReal ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))}.indicator
          (fun q => ∑ α ∈ S, a j ω k α * ∫ y in spatialBox h α, heatKernel ε (q.2 - y)) z := by
      ext z
      rw [convolution_lsmul_swap]
      have hsp (y : E) : heatKernel ε (z.2 - y) •
          spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a z.1.toNNReal ω k y =
          ∑ j ∈ range (2 ^ m), (Set.Ioc (dyadicTimeGrid T m j)
            (dyadicTimeGrid T m (j + 1))).indicator (fun _ =>
              ∑ α ∈ S, (spatialBox h α).indicator
                (fun y => a j ω k α * heatKernel ε (z.2 - y)) y) z.1.toNNReal := by
        rw [smul_eq_mul, spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def, ite_eq_left hk,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : z.1.toNNReal ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))
        · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          by_cases hy : y ∈ spatialBox h α <;> simp [hy, mul_comm]
        · simp [hj]
      simp_rw [hsp]
      have hint_j (j : ℕ) : Integrable (fun y : E =>
          (Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))).indicator (fun _ =>
            ∑ α ∈ S, (spatialBox h α).indicator
              (fun y => a j ω k α * heatKernel ε (z.2 - y)) y) z.1.toNNReal) volume := by
        by_cases hj : z.1.toNNReal ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))
        · simp_rw [Set.indicator_of_mem hj]
          exact integrable_finsetSum S fun α _ =>
            (((integrable_heatKernel (E := E) hε).comp_sub_left z.2).const_mul _).indicator
              (measurableSet_spatialBox h α)
        · simp [hj]
      rw [integral_finsetSum _ fun j _ => hint_j j]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : z.1.toNNReal ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))
      · simp_rw [Set.indicator_of_mem hj]
        rw [Set.indicator_of_mem (show z ∈ {q : ℝ × E |
              q.1.toNNReal ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))} from hj),
          integral_finsetSum S fun α _ =>
            (((integrable_heatKernel (E := E) hε).comp_sub_left z.2).const_mul _).indicator
              (measurableSet_spatialBox h α)]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [integral_indicator (measurableSet_spatialBox h α), integral_const_mul]
      · simp_rw [Set.indicator_of_notMem hj]
        rw [Set.indicator_of_notMem (show z ∉ {q : ℝ × E |
              q.1.toNNReal ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))} from hj),
          integral_zero]
    rw [hconv_eq]
    refine Finset.measurable_sum (range (2 ^ m)) fun j _ => ?_
    refine (Finset.measurable_sum S fun α _ =>
      measurable_const.mul ((hbox_cont α).measurable.comp measurable_snd)).indicator ?_
    exact measurableSet_Ioc.preimage (measurable_real_toNNReal.comp measurable_fst)
  · have h0 : (fun z : ℝ × E =>
        (heatKernel ε ⋆ spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a
          z.1.toNNReal ω k) z.2) = 0 := by
      ext z
      have hsp0 : spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a z.1.toNNReal ω k = 0 :=
        funext fun y => spatialElemField_of_ge _ _ _ _ _ _ _ _ (not_lt.mp hk) y
      simp [hsp0, convolution_def]
    rw [h0]; exact measurable_const

/-- Continuous-time stochastic square-function `L^p` bound for the difference of two elementary
fields smoothed at scales `ε₁, ε₂ > 0`, via `exists_lintegral_eStochasticSquareOp_rpow_le`. -/
theorem lintegral_mainStochSquare_rpow_le [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {p C_sq ε₁ ε₂ h₁ h₂ : ℝ} (hp : 2 ≤ p) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hSq : ∀ {H : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
      (∀ k, AEStronglyMeasurable (H k) volume) →
      ∫⁻ z, eStochasticSquareOp d (T : ℝ) H z ^ p ∂volume ≤
        ENNReal.ofReal (C_sq * ((T : ℝ) ^ (p / 2) + 1)) * ∫⁻ z, seqL2ENorm H z ^ p ∂volume)
    {m₁ K₁ m₂ K₂ : ℕ} {S₁ S₂ : Finset (Fin d → ℤ)}
    {a₁ a₂ : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ} :
    let H₁ := spatialElemField (dyadicTimeGrid T m₁) (2 ^ m₁) K₁ h₁ S₁ a₁
    let H₂ := spatialElemField (dyadicTimeGrid T m₂) (2 ^ m₂) K₂ h₂ S₂ a₂
    ∫⁻ ω, ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : EuclideanSpace ℝ (Fin d),
      (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ,
        ‖∫ y : EuclideanSpace ℝ (Fin d),
          (stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₁) (x - y) * H₁ s ω k y -
            stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₂) (x - y) * H₂ s ω k y)‖ₑ ^
            (2 : ℝ) ∂nnvolume) ^ (p / 2) ∂volume ∂nnvolume ∂P ≤
      ENNReal.ofReal (C_sq * ((T : ℝ) ^ (p / 2) + 1)) *
        ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : EuclideanSpace ℝ (Fin d),
          (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ s ω k) y - (heatKernel ε₂ ⋆ H₂ s ω k) y‖ₑ ^
            (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume ∂P := by
  let E := EuclideanSpace ℝ (Fin d)
  let H₁ := spatialElemField (dyadicTimeGrid T m₁) (2 ^ m₁) K₁ h₁ S₁ a₁
  let H₂ := spatialElemField (dyadicTimeGrid T m₂) (2 ^ m₂) K₂ h₂ S₂ a₂
  have hElem_int_bdd : ∀ (m K : ℕ) (h : ℝ) (hh : 0 < h) (S : Finset (Fin d → ℤ))
      (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) (s : ℝ≥0) (ω : Ω) (k : ℕ),
      Integrable (spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a s ω k) volume ∧
      ∃ M : ℝ, ∀ y, |spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a s ω k y| ≤ M := by
    intro m K h hh S a s ω k
    by_cases hk : k < K
    · have heq : spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a s ω k =
          fun y => ∑ j ∈ range (2 ^ m), (Set.Ioc (dyadicTimeGrid T m j)
            (dyadicTimeGrid T m (j + 1))).indicator (fun _ =>
              ∑ α ∈ S, (spatialBox h α).indicator (fun _ => a j ω k α) y) s := by
        ext y; rw [spatialElemField_eq_cylElemIntegrand, cylElemIntegrand_def, ite_eq_left hk]
      rw [heq]
      constructor
      · refine integrable_finsetSum _ fun j _ => ?_
        by_cases hs : s ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))
        · simp only [Set.indicator_of_mem hs]
          exact integrable_finsetSum S fun α _ =>
            (integrableOn_const (volume_spatialBox_lt_top hh α).ne).integrable_indicator
              (measurableSet_spatialBox h α)
        · simp only [Set.indicator_of_notMem hs]; exact integrable_zero _ _ _
      · refine ⟨∑ j ∈ range (2 ^ m), ∑ α ∈ S, |a j ω k α|, fun y => ?_⟩
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        by_cases hs : s ∈ Set.Ioc (dyadicTimeGrid T m j) (dyadicTimeGrid T m (j + 1))
        · simp only [Set.indicator_of_mem hs]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
          by_cases hy : y ∈ spatialBox h α <;> simp [hy]
        · simp only [Set.indicator_of_notMem hs, abs_zero]
          exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · have h0 : spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a s ω k = 0 :=
        funext fun y => spatialElemField_of_ge _ _ _ _ _ _ _ _ (not_lt.mp hk) y
      rw [h0]
      exact ⟨integrable_zero _ _ _, ⟨0, fun _ => by simp⟩⟩
  have hω_bound (ω : Ω) :
      ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
        (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ,
          ‖∫ y : E, (stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₁) (x - y) * H₁ s ω k y -
            stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₂) (x - y) * H₂ s ω k y)‖ₑ ^
              (2 : ℝ) ∂nnvolume) ^ (p / 2) ∂volume ∂nnvolume ≤
        ENNReal.ofReal (C_sq * ((T : ℝ) ^ (p / 2) + 1)) *
          ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
            (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ s ω k) y - (heatKernel ε₂ ⋆ H₂ s ω k) y‖ₑ ^
              (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume := by
    let G : ℕ → ℝ × E → ℝ := fun k z =>
      if z.1 ∈ Set.Ioc (0 : ℝ) (T : ℝ) then
        (heatKernel ε₁ ⋆ H₁ z.1.toNNReal ω k) z.2 - (heatKernel ε₂ ⋆ H₂ z.1.toNNReal ω k) z.2
      else 0
    have hG_sm (k : ℕ) : Measurable (G k) :=
      ((measurable_heatKernel_conv_spatialElemField T m₁ K₁ hh₁ hε₁ S₁ a₁ ω k).sub
        (measurable_heatKernel_conv_spatialElemField T m₂ K₂ hh₂ hε₂ S₂ a₂ ω k)).ite
        (measurableSet_Ioc.preimage measurable_fst) measurable_const
    have hpt_le (t : ℝ≥0) (ht : t ∈ Set.Ioc (0 : ℝ≥0) T) (x : E) :
        (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ,
          ‖∫ y : E, (stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₁) (x - y) * H₁ s ω k y -
            stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₂) (x - y) * H₂ s ω k y)‖ₑ ^
              (2 : ℝ) ∂nnvolume) ^ (p / 2) ≤
          eStochasticSquareOp d (T : ℝ) G ((t : ℝ), x) ^ p := by
      have hp_eq : eStochasticSquareOp d (T : ℝ) G ((t : ℝ), x) ^ p =
          (∫⁻ u in Set.Ioo (0 : ℝ) (T : ℝ), ∑' k : ℕ,
            ‖∫ w : E, stochasticHalfKernel d u w * G k ((t : ℝ) - u, x - w)‖ₑ ^ (2 : ℝ)) ^
              (p / 2) := by
        rw [eStochasticSquareOp_def, eKernelSquareOp_def, ← ENNReal.rpow_mul,
          show (2 : ℝ)⁻¹ * p = p / 2 by ring]
      rw [hp_eq]
      refine ENNReal.rpow_le_rpow ?_ (by linarith)
      let f_s (r : ℝ) : ℝ≥0∞ := ∑' k : ℕ,
        ‖∫ y : E, (stochasticHalfKernel d ((t : ℝ) - r + ε₁) (x - y) * H₁ r.toNNReal ω k y -
          stochasticHalfKernel d ((t : ℝ) - r + ε₂) (x - y) * H₂ r.toNNReal ω k y)‖ₑ ^ (2 : ℝ)
      have hf_s_meas : Measurable f_s := by
        refine Measurable.tsum fun k => ?_
        have hker (m K : ℕ) (h ε : ℝ) (S : Finset (Fin d → ℤ))
            (a : ℕ → Ω → ℕ → (Fin d → ℤ) → ℝ) :
            StronglyMeasurable (fun q : ℝ × E =>
              stochasticHalfKernel d ((t : ℝ) - q.1 + ε) (x - q.2) *
                spatialElemField (dyadicTimeGrid T m) (2 ^ m) K h S a q.1.toNNReal ω k q.2) := by
          have hm_k : StronglyMeasurable (fun q : ℝ × E =>
              stochasticHalfKernel d ((t : ℝ) - q.1 + ε) (x - q.2)) :=
            ((measurable_stochasticHalfKernel_uncurry d).comp
              (((measurable_const.sub measurable_fst).add measurable_const).prodMk
                (measurable_const.sub measurable_snd))).stronglyMeasurable
          exact hm_k.mul (stronglyMeasurable_spatialElemField_toNNReal T m K h S a ω k)
        exact ((hker m₁ K₁ h₁ ε₁ S₁ a₁).sub
          (hker m₂ K₂ h₂ ε₂ S₂ a₂)).integral_prod_right.measurable.eNorm.pow_const (2 : ℝ)
      have hnn_eq : ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ,
            ‖∫ y : E, (stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₁) (x - y) * H₁ s ω k y -
              stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₂) (x - y) * H₂ s ω k y)‖ₑ ^
                (2 : ℝ) ∂nnvolume =
          ∫⁻ r in Set.Ioo (0 : ℝ) (t : ℝ), f_s r ∂volume := by
        rw [show (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ,
              ‖∫ y : E, (stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₁) (x - y) * H₁ s ω k y -
                stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₂) (x - y) * H₂ s ω k y)‖ₑ ^
                  (2 : ℝ) ∂nnvolume) = ∫⁻ s in Set.Ioc (0 : ℝ≥0) t, f_s (s : ℝ) ∂nnvolume from
            lintegral_congr fun s => by simp only [f_s, Real.toNNReal_coe],
          lintegral_Ioc_nnvolume_eq_volume hf_s_meas]
        exact setLIntegral_congr Ioo_ae_eq_Ioc.symm
      rw [hnn_eq]
      -- Change of variable `r = t - u` on `Ioo 0 t ⊆ Ioo 0 T`.
      have hchg : ∫⁻ r in Set.Ioo (0 : ℝ) (t : ℝ), f_s r ∂volume =
          ∫⁻ u in Set.Ioo (0 : ℝ) (t : ℝ), f_s ((t : ℝ) - u) ∂volume := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
          ← lintegral_sub_left_eq_self _ (t : ℝ)]
        refine lintegral_congr fun u => ?_
        by_cases hu : u ∈ Set.Ioo (0 : ℝ) (t : ℝ)
        · have htu : (t : ℝ) - u ∈ Set.Ioo (0 : ℝ) (t : ℝ) :=
            ⟨by linarith [hu.2], by linarith [hu.1]⟩
          simp only [Set.indicator_of_mem hu, Set.indicator_of_mem htu]
        · have htu : (t : ℝ) - u ∉ Set.Ioo (0 : ℝ) (t : ℝ) := fun h =>
            hu ⟨by linarith [h.2], by linarith [h.1]⟩
          simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem htu]
      rw [hchg]
      refine (setLIntegral_mono_ae' measurableSet_Ioo (.of_forall fun u hu => ?_)).trans
        (lintegral_mono_set (Set.Ioo_subset_Ioo_right ht.2))
      have htu_pos : 0 < (t : ℝ) - u := by linarith [hu.2]
      have htT : (t : ℝ) ≤ (T : ℝ) := ht.2
      have htu_leT : (t : ℝ) - u ≤ (T : ℝ) := by linarith [hu.1, htT]
      refine tsum_le_tsum fun k => ?_
      have hterm_eq : (∫ y : E, (stochasticHalfKernel d ((t : ℝ) - ((t : ℝ) - u) + ε₁) (x - y) *
              H₁ ((t : ℝ) - u).toNNReal ω k y -
            stochasticHalfKernel d ((t : ℝ) - ((t : ℝ) - u) + ε₂) (x - y) *
              H₂ ((t : ℝ) - u).toNNReal ω k y)) =
          ∫ w : E, stochasticHalfKernel d u w * G k ((t : ℝ) - u, x - w) := by
        rw [sub_sub_cancel]
        obtain ⟨h1i, h1b⟩ := hElem_int_bdd m₁ K₁ h₁ hh₁ S₁ a₁ ((t : ℝ) - u).toNNReal ω k
        obtain ⟨h2i, h2b⟩ := hElem_int_bdd m₂ K₂ h₂ hh₂ S₂ a₂ ((t : ℝ) - u).toNNReal ω k
        have hker_int (v : ℝ) (hv : 0 < v) {f : E → ℝ} (hfi : Integrable f volume)
            (hfb : ∃ M : ℝ, ∀ y, |f y| ≤ M) :
            Integrable (fun y : E => stochasticHalfKernel d v (x - y) * f y) volume := by
          obtain ⟨M, hM⟩ := hfb
          have hNv := (integrable_stochasticHalfKernel (d := d) hv).comp_sub_left x
          exact (hNv.norm.mul_const M).mono'
            (hNv.aestronglyMeasurable.mul hfi.aestronglyMeasurable)
            (.of_forall fun y => by
              rw [norm_mul, Real.norm_eq_abs (f y)]
              exact mul_le_mul_of_nonneg_left (hM y) (norm_nonneg _))
        have hconv_int (ε : ℝ) (hε : 0 < ε) {f : E → ℝ} (hfi : Integrable f volume)
            (hfb : ∃ M : ℝ, ∀ y, |f y| ≤ M) :
            Integrable (fun w : E =>
              stochasticHalfKernel d u w * (heatKernel ε ⋆ f) (x - w)) volume := by
          obtain ⟨M, hM⟩ := hfb
          have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
          have hKε := integrable_heatKernel (E := E) hε
          have hbdd_c (z : E) : |(heatKernel ε ⋆ f) z| ≤ M := by
            rw [convolution_def]
            calc |∫ y : E, heatKernel ε y * f (z - y)|
                ≤ ∫ y : E, |heatKernel ε y * f (z - y)| := abs_integral_le_integral_abs
              _ ≤ ∫ y : E, heatKernel ε y * M :=
                  integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
                    (hKε.mul_const M) (.of_forall fun y => by
                      dsimp only
                      rw [abs_mul, abs_of_nonneg (heatKernel_pos hε y).le]
                      exact mul_le_mul_of_nonneg_left (hM _) (heatKernel_pos hε y).le)
              _ = M := by rw [integral_mul_const, integral_heatKernel hε, one_mul]
          exact ((integrable_stochasticHalfKernel (d := d) hu.1).norm.mul_const M).mono'
            ((integrable_stochasticHalfKernel (d := d) hu.1).aestronglyMeasurable.mul
              ((integrable_convolution_real hKε hfi).comp_sub_left x).aestronglyMeasurable)
            (.of_forall fun w => by
              rw [norm_mul, Real.norm_eq_abs ((heatKernel ε ⋆ f) (x - w))]
              exact mul_le_mul_of_nonneg_left (hbdd_c _) (norm_nonneg _))
        rw [integral_sub (hker_int _ (add_pos hu.1 hε₁) h1i h1b)
            (hker_int _ (add_pos hu.1 hε₂) h2i h2b),
          integral_stochasticHalfKernel_add_mul_eq hu.1 hε₁ h1i h1b x,
          integral_stochasticHalfKernel_add_mul_eq hu.1 hε₂ h2i h2b x,
          ← integral_sub (hconv_int ε₁ hε₁ h1i h1b) (hconv_int ε₂ hε₂ h2i h2b)]
        refine integral_congr_ae (.of_forall fun w => ?_)
        have hmem : (t : ℝ) - u ∈ Set.Ioc (0 : ℝ) (T : ℝ) := ⟨htu_pos, htu_leT⟩
        simp only [G, ite_eq_left hmem, mul_sub]
        rfl
      rw [hterm_eq]
    have hlhs_le : ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
          (∫⁻ s in Set.Ioc (0 : ℝ≥0) t, ∑' k : ℕ,
            ‖∫ y : E, (stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₁) (x - y) * H₁ s ω k y -
              stochasticHalfKernel d ((t : ℝ) - (s : ℝ) + ε₂) (x - y) * H₂ s ω k y)‖ₑ ^
                (2 : ℝ) ∂nnvolume) ^ (p / 2) ∂volume ∂nnvolume ≤
        ∫⁻ z : ℝ × E, eStochasticSquareOp d (T : ℝ) G z ^ p ∂volume := by
      have hm_sq_p : Measurable (fun z : ℝ × E => eStochasticSquareOp d (T : ℝ) G z ^ p) :=
        (measurable_eKernelSquareOp (K := stochasticHalfKernel d)
          (measurable_stochasticHalfKernel_uncurry d) (T : ℝ) hG_sm).pow_const p
      calc ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E, _ ∂volume ∂nnvolume
          ≤ ∫⁻ t in Set.Ioc (0 : ℝ≥0) T, ∫⁻ x : E,
              eStochasticSquareOp d (T : ℝ) G ((t : ℝ), x) ^ p ∂volume ∂nnvolume :=
            setLIntegral_mono_ae' measurableSet_Ioc (.of_forall fun t ht =>
              lintegral_mono fun x => hpt_le t ht x)
        _ = ∫⁻ r in Set.Ioc (0 : ℝ) (T : ℝ), ∫⁻ x : E,
              eStochasticSquareOp d (T : ℝ) G (r, x) ^ p ∂volume ∂volume :=
            lintegral_Ioc_nnvolume_eq_volume hm_sq_p.lintegral_prod_right'
        _ ≤ ∫⁻ r : ℝ, ∫⁻ x : E, eStochasticSquareOp d (T : ℝ) G (r, x) ^ p ∂volume ∂volume :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ z : ℝ × E, eStochasticSquareOp d (T : ℝ) G z ^ p ∂volume := by
            rw [Measure.volume_eq_prod]
            exact (lintegral_prod _ hm_sq_p.aemeasurable).symm
    have hrhs_eq : ∫⁻ z : ℝ × E, seqL2ENorm G z ^ p ∂volume =
        ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
          (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ s ω k) y - (heatKernel ε₂ ⋆ H₂ s ω k) y‖ₑ ^
            (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume := by
      have hm_seq : Measurable (fun z : ℝ × E => seqL2ENorm G z ^ p) :=
        ((Measurable.tsum fun k =>
          (hG_sm k).eNorm.pow_const (2 : ℝ)).pow_const (2 : ℝ)⁻¹).pow_const p
      rw [Measure.volume_eq_prod, lintegral_prod _ hm_seq.aemeasurable]
      have hpow_z (r : ℝ) (y : E) : seqL2ENorm G (r, y) ^ p =
          (Set.Ioc (0 : ℝ) (T : ℝ)).indicator (fun r =>
            (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ r.toNNReal ω k) y -
              (heatKernel ε₂ ⋆ H₂ r.toNNReal ω k) y‖ₑ ^ (2 : ℝ)) ^ (p / 2)) r := by
        rw [seqL2ENorm_def, ← ENNReal.rpow_mul, show (2 : ℝ)⁻¹ * p = p / 2 by ring]
        by_cases hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)
        · simp only [Set.indicator_of_mem hr, G, ite_eq_left hr]
        · simp only [Set.indicator_of_notMem hr, G, ite_eq_right hr, eNorm_zero,
            ENNReal.zero_rpow_of_pos two_pos, tsum_zero,
            ENNReal.zero_rpow_of_pos (by linarith : 0 < p / 2)]
      have hm_inner : Measurable (fun r : ℝ => ∫⁻ y : E,
          (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ r.toNNReal ω k) y -
            (heatKernel ε₂ ⋆ H₂ r.toNNReal ω k) y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume) :=
        ((Measurable.tsum fun k =>
          ((measurable_heatKernel_conv_spatialElemField T m₁ K₁ hh₁ hε₁ S₁ a₁ ω k).sub
            (measurable_heatKernel_conv_spatialElemField T m₂ K₂ hh₂ hε₂ S₂ a₂ ω
              k)).eNorm.pow_const (2 : ℝ)).pow_const (p / 2)).lintegral_prod_right'
      calc ∫⁻ r : ℝ, ∫⁻ y : E, seqL2ENorm G (r, y) ^ p ∂volume ∂volume
          = ∫⁻ r : ℝ, (Set.Ioc (0 : ℝ) (T : ℝ)).indicator (fun r => ∫⁻ y : E,
              (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ r.toNNReal ω k) y -
                (heatKernel ε₂ ⋆ H₂ r.toNNReal ω k) y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume)
                r ∂volume := by
            refine lintegral_congr fun r => ?_
            by_cases hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)
            · simp only [Set.indicator_of_mem hr, hpow_z r]
            · simp only [Set.indicator_of_notMem hr, hpow_z r, lintegral_zero]
        _ = ∫⁻ r in Set.Ioc (0 : ℝ) (T : ℝ), ∫⁻ y : E,
              (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ r.toNNReal ω k) y -
                (heatKernel ε₂ ⋆ H₂ r.toNNReal ω k) y‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂volume ∂volume :=
            lintegral_indicator measurableSet_Ioc _
        _ = ∫⁻ s in Set.Ioc (0 : ℝ≥0) T, ∫⁻ y : E,
              (∑' k : ℕ, ‖(heatKernel ε₁ ⋆ H₁ s ω k) y - (heatKernel ε₂ ⋆ H₂ s ω k) y‖ₑ ^
                (2 : ℝ)) ^ (p / 2) ∂volume ∂nnvolume := by
            have hnn := lintegral_Ioc_nnvolume_eq_volume (a := 0) (b := T) hm_inner
            simp only [NNReal.coe_zero, Real.toNNReal_coe] at hnn
            exact hnn.symm
    exact (hlhs_le.trans (hSq (fun k => (hG_sm k).aestronglyMeasurable))).trans_eq
      (by rw [hrhs_eq])
  exact (lintegral_mono hω_bound).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)


end StochConvLpBounds

end ProbabilityTheory
