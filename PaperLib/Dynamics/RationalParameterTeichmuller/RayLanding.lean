module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Analysis.Complex.Conformal.Area
public import TauCeti.MeasureTheory.Integral.Circle.LIntegral
public import TauCeti.Topology.ClusterSet

import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Periodic Dynamical Ray Landing via Finite-Area Estimates

This module proves finite-area derivative decay and periodic ray landing with Stolz convergence
for a bounded holomorphic injection $\psi : \mathbb{D} \to \mathbb{C}$ conjugating
$w \mapsto w^d$ ($d \ge 2$) to a continuous sphere map $g : \widehat{\mathbb{C}} \to
\widehat{\mathbb{C}}$ with finitely many fixed points:

1. **Finite-area derivative decay**: by `TauCeti.integrableOn_norm_deriv_sq_of_isBounded`, the
   mean-value identity `DiffContOnCl.circleAverage`, and polar Fubini
   (`TauCeti.lintegral_circleLIntegral_eq_lintegral`), any bounded holomorphic injection
   $\psi : \mathbb{D} \to \mathbb{C}$ satisfies $(1 - \|w\|)\,\|\psi'(w)\| \to 0$ as
   $\|w\| \to 1^-$.
2. **Periodic ray landing and Stolz convergence**: for any $\eta \in S^1$ with $\eta^d = \eta$,
   integrating the decay bound over $[t^d, t]$ shows $\mathrm{dist}(\psi(t\eta),
   \psi(t^d\eta)) \to 0$, so the radial cluster set is a connected subset of the finite fixed-point
   set of $g$, hence a singleton $\{z_*\}$, with uniform Stolz convergence $\psi(e^Z \eta) \to z_*$
   on $\{Z = -s + i\alpha : 0 < s < s_0,\ |\alpha| < s / 4\}$.

## Main declarations

- `Dynamics.tendsto_one_sub_norm_mul_deriv_of_injOn_isBounded`
- `Dynamics.exists_periodic_ray_landing_and_stolz`
-/

@[expose] public section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal OnePoint Real

namespace Dynamics

/-! ### 1. Finite-Area Derivative Decay on the Unit Disc -/

section AreaDecay

/-- Mean-value $L^2$ bound for the derivative of a holomorphic function on a ball:
$\pi \rho^2 \|\psi'(w)\|^2 \le \int_{B(w, \rho)} \|\psi'(z)\|^2 \, dA(z)$. -/
private lemma mul_enorm_deriv_sq_le_setLIntegral_ball {ψ : ℂ → ℂ} {w : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hψ : DifferentiableOn ℂ ψ (Metric.ball w ρ)) :
    ENNReal.ofReal (Real.pi * ρ ^ 2) * ‖deriv ψ w‖ₑ ^ 2 ≤
      ∫⁻ z in Metric.ball w ρ, ‖deriv ψ z‖ₑ ^ 2 := by
  have hψ' : DifferentiableOn ℂ (deriv ψ) (Metric.ball w ρ) := hψ.deriv Metric.isOpen_ball
  let g : ℂ → ℝ≥0∞ := Set.indicator (Metric.ball w ρ) (fun z ↦ ‖deriv ψ z‖ₑ)
  have hg_meas : Measurable g := (measurable_deriv ψ).eNorm.indicator measurableSet_ball
  have hstep : ∀ r ∈ Set.Ioo (0 : ℝ) ρ,
      ENNReal.ofReal (2 * Real.pi * r) * ‖deriv ψ w‖ₑ ^ 2 ≤
        TauCeti.circleLIntegral (fun z ↦ g z ^ 2) w r := by
    intro r ⟨hr0, hrρ⟩
    have hcl_sub : Metric.closedBall w |r| ⊆ Metric.ball w ρ := by
      rw [abs_of_pos hr0]
      exact Metric.closedBall_subset_ball hrρ
    have hdiff_cl : DiffContOnCl ℂ (deriv ψ) (Metric.ball w |r|) :=
      ⟨hψ'.mono (Metric.ball_subset_closedBall.trans hcl_sub),
        hψ'.continuousOn.mono (closure_ball_subset_closedBall.trans hcl_sub)⟩
    have havg : Real.circleAverage (deriv ψ) w r = deriv ψ w := hdiff_cl.circleAverage
    have hle_int : ‖deriv ψ w‖ₑ ≤
        ENNReal.ofReal (2 * Real.pi)⁻¹ *
          ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ‖deriv ψ (circleMap w r θ)‖ₑ := by
      rw [← havg, Real.circleAverage_def, Complex.real_smul, eNorm_mul,
        ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹)]
      gcongr
      have hper : Function.Periodic (fun θ : ℝ ↦ deriv ψ (circleMap w r θ)) (2 * Real.pi) :=
        fun θ ↦ by simp [circleMap, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
      have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
      rw [← hshift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [MeasureTheory.setLIntegral_congr MeasureTheory.Ioo_ae_eq_Ioc.symm]
    have hle_c : ENNReal.ofReal (2 * Real.pi * r) * ‖deriv ψ w‖ₑ ≤
        TauCeti.circleLIntegral g w r := by
      have h2πr : ENNReal.ofReal (2 * Real.pi * r) =
          ENNReal.ofReal r * ENNReal.ofReal (2 * Real.pi) := by
        rw [mul_comm (2 * Real.pi) r, ENNReal.ofReal_mul hr0.le]
      rw [h2πr, TauCeti.circleLIntegral_def, mul_assoc]
      gcongr
      have hcancel : ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (2 * Real.pi)⁻¹ = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
          ENNReal.ofReal_one]
      calc ENNReal.ofReal (2 * Real.pi) * ‖deriv ψ w‖ₑ
          ≤ ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (2 * Real.pi)⁻¹ *
              ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ‖deriv ψ (circleMap w r θ)‖ₑ) := by gcongr
        _ = ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, ‖deriv ψ (circleMap w r θ)‖ₑ := by
            rw [← mul_assoc, hcancel, one_mul]
        _ = ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g (circleMap w r θ) := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
            have hmem : circleMap w r θ ∈ Metric.ball w ρ := by
              rw [Metric.mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
                abs_of_pos hr0]
              exact hrρ
            simp [g, hmem]
    have hsq := TauCeti.circleLIntegral_sq_le (g := g) w r
    have h2πr_pos : ENNReal.ofReal (2 * Real.pi * r) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have h2πr_top : ENNReal.ofReal (2 * Real.pi * r) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hsq2 : (ENNReal.ofReal (2 * Real.pi * r) * ‖deriv ψ w‖ₑ) ^ 2 ≤
        ENNReal.ofReal (2 * Real.pi * r) * TauCeti.circleLIntegral (fun z ↦ g z ^ 2) w r :=
      (pow_le_pow_left' hle_c 2).trans hsq
    rw [mul_pow, sq (ENNReal.ofReal (2 * Real.pi * r)), mul_assoc] at hsq2
    have hmul : (ENNReal.ofReal (2 * Real.pi * r))⁻¹ *
          (ENNReal.ofReal (2 * Real.pi * r) *
            (ENNReal.ofReal (2 * Real.pi * r) * ‖deriv ψ w‖ₑ ^ 2)) ≤
        (ENNReal.ofReal (2 * Real.pi * r))⁻¹ *
          (ENNReal.ofReal (2 * Real.pi * r) * TauCeti.circleLIntegral (fun z ↦ g z ^ 2) w r) := by
      gcongr
    rw [← mul_assoc, ENNReal.inv_mul_cancel h2πr_pos h2πr_top, one_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel h2πr_pos h2πr_top, one_mul] at hmul
    exact hmul
  have hint_r : ∫⁻ r in Set.Ioo (0 : ℝ) ρ, ENNReal.ofReal (2 * Real.pi * r) =
      ENNReal.ofReal (Real.pi * ρ ^ 2) := by
    have hint_lin : IntegrableOn (fun r : ℝ ↦ 2 * Real.pi * r) (Set.Ioo 0 ρ) :=
      ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_lin
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ by have := hr.1; positivity)]
    congr 1
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hρ.le]
    have hderiv : ∀ r ∈ Set.uIcc 0 ρ,
        HasDerivAt (fun x : ℝ ↦ Real.pi * x ^ 2) (2 * Real.pi * r) r := fun r _ ↦ by
      convert ((hasDerivAt_pow 2 r).const_mul Real.pi) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.mul continuous_id).intervalIntegrable 0 ρ)]
    ring
  have hmul_lint : (∫⁻ r in Set.Ioo (0 : ℝ) ρ, ENNReal.ofReal (2 * Real.pi * r)) *
      ‖deriv ψ w‖ₑ ^ 2 =
      ∫⁻ r in Set.Ioo (0 : ℝ) ρ, ENNReal.ofReal (2 * Real.pi * r) * ‖deriv ψ w‖ₑ ^ 2 :=
    (lintegral_mul_const (‖deriv ψ w‖ₑ ^ 2)
      (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id))).symm
  calc ENNReal.ofReal (Real.pi * ρ ^ 2) * ‖deriv ψ w‖ₑ ^ 2
      = (∫⁻ r in Set.Ioo (0 : ℝ) ρ, ENNReal.ofReal (2 * Real.pi * r)) * ‖deriv ψ w‖ₑ ^ 2 := by
        rw [hint_r]
    _ = ∫⁻ r in Set.Ioo (0 : ℝ) ρ, ENNReal.ofReal (2 * Real.pi * r) * ‖deriv ψ w‖ₑ ^ 2 := hmul_lint
    _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) ρ, TauCeti.circleLIntegral (fun z ↦ g z ^ 2) w r :=
        setLIntegral_mono' measurableSet_Ioo hstep
    _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ), TauCeti.circleLIntegral (fun z ↦ g z ^ 2) w r :=
        MeasureTheory.lintegral_mono_set Ioo_subset_Ioi_self
    _ = ∫⁻ z, g z ^ 2 := TauCeti.lintegral_circleLIntegral_eq_lintegral (hg_meas.pow_const 2) w
    _ = ∫⁻ z in Metric.ball w ρ, ‖deriv ψ z‖ₑ ^ 2 := by
        rw [← lintegral_indicator measurableSet_ball]
        congr 1; ext z; by_cases hz : z ∈ Metric.ball w ρ <;> simp [g, hz]

/-- **Finite-area derivative decay**: for every bounded holomorphic injection
$\psi : \mathbb{D} \to \mathbb{C}$, $(1 - \|w\|)\,\|\psi'(w)\| \to 0$ uniformly as
$\|w\| \to 1^-$. -/
theorem tendsto_one_sub_norm_mul_deriv_of_injOn_isBounded {ψ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hψ_inj : Set.InjOn ψ (Metric.ball 0 1))
    (hψ_bdd : Bornology.IsBounded (ψ '' Metric.ball 0 1)) :
    ∀ ε > 0, ∃ r₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ Metric.ball (0 : ℂ) 1,
      r₀ < ‖w‖ → (1 - ‖w‖) * ‖deriv ψ w‖ < ε := by
  have hint_full : IntegrableOn (fun z : ℂ ↦ ‖deriv ψ z‖ ^ 2) (Metric.ball 0 1) :=
    TauCeti.integrableOn_norm_deriv_sq_of_isBounded
      (fun z hz ↦ hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz))
      measurableSet_ball.nullMeasurableSet hψ_inj hψ_bdd
  -- The tail integral over {z ∈ ball 0 1 | r < ‖z‖} tends to 0 as r → 1⁻ by dominated convergence.
  have htail : Filter.Tendsto
      (fun k : ℕ ↦ ∫ z in Metric.ball (0 : ℂ) 1,
        Set.indicator {z : ℂ | 1 - (1 : ℝ) / (k + 2 : ℝ) < ‖z‖} (fun z ↦ ‖deriv ψ z‖ ^ 2) z)
      Filter.atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∫ _z in Metric.ball (0 : ℂ) 1, (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun z : ℂ ↦ ‖deriv ψ z‖ ^ 2) ?_ hint_full ?_ ?_
    · intro k
      exact (((measurable_deriv ψ).norm.pow_const 2).indicator
        (isOpen_lt continuous_const continuous_norm).measurableSet).aestronglyMeasurable
    · intro k
      refine Filter.Eventually.of_forall fun z ↦ ?_
      by_cases hz : 1 - (1 : ℝ) / (k + 2 : ℝ) < ‖z‖
      · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact sq_nonneg _
    · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hz
      have hpos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hle : (1 : ℝ) / (k + 2 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N + 1 ≤ k + 2))
      have hnot : ¬ (1 - (1 : ℝ) / (k + 2 : ℝ) < ‖z‖) := by linarith
      exact Set.indicator_of_notMem hnot _
  intro ε hε
  have hδ : 0 < Real.pi * ε ^ 2 / 4 := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htail (Real.pi * ε ^ 2 / 4) hδ
  set s : ℝ := 1 - 1 / (K + 2 : ℝ)
  have hs_pos : 0 < s := by
    have : (1 : ℝ) / (K + 2 : ℝ) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    dsimp only [s]; linarith
  have hs_lt1 : s < 1 := by
    have : (0 : ℝ) < 1 / (K + 2 : ℝ) := by positivity
    dsimp only [s]; linarith
  set r₀ : ℝ := (1 + 2 * s) / 3
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by dsimp only [r₀]; linarith, by dsimp only [r₀]; linarith⟩
  refine ⟨r₀, hr₀_mem, fun w hw hwr₀ ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hw
  set ρ : ℝ := (1 - ‖w‖) / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith
  have hball_sub : Metric.ball w ρ ⊆
      Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | s < ‖z‖} := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hnorm_lt : ‖z‖ < 1 := by
      calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
        _ < ρ + ‖w‖ := by linarith
        _ < 1 := by dsimp only [ρ]; linarith
    have hnorm_gt : s < ‖z‖ := by
      have hsub := norm_sub_norm_le w z
      rw [norm_sub_rev] at hsub
      have h1 : ‖w‖ - ρ < ‖z‖ := by linarith
      have h2 : s < ‖w‖ - ρ := by dsimp only [ρ, r₀] at hwr₀ ⊢; linarith
      linarith
    exact ⟨by rwa [Metric.mem_ball, dist_zero_right], hnorm_gt⟩
  have hL2 := mul_enorm_deriv_sq_le_setLIntegral_ball hρ_pos
    (hψ_diff.mono (hball_sub.trans inter_subset_left))
  have hL2_tail : ENNReal.ofReal (Real.pi * ρ ^ 2) * ‖deriv ψ w‖ₑ ^ 2 ≤
      ∫⁻ z in Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | s < ‖z‖}, ‖deriv ψ z‖ₑ ^ 2 :=
    hL2.trans (MeasureTheory.lintegral_mono_set hball_sub)
  have hmeas_tail : MeasurableSet {z : ℂ | s < ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have htail_eq : ∫⁻ z in Metric.ball (0 : ℂ) 1 ∩ {z : ℂ | s < ‖z‖}, ‖deriv ψ z‖ₑ ^ 2 =
      ENNReal.ofReal (∫ z in Metric.ball (0 : ℂ) 1,
        Set.indicator {z : ℂ | s < ‖z‖} (fun z ↦ ‖deriv ψ z‖ ^ 2) z) := by
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hint_full.indicator hmeas_tail)
      (ae_restrict_of_forall_mem measurableSet_ball fun z _ ↦
        Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _),
      Set.inter_comm, ← Measure.restrict_restrict hmeas_tail,
      ← lintegral_indicator hmeas_tail]
    refine setLIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
    by_cases hz : s < ‖z‖ <;> simp [hz, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hreal_ineq : Real.pi * ρ ^ 2 * ‖deriv ψ w‖ ^ 2 ≤
      ∫ z in Metric.ball (0 : ℂ) 1,
        Set.indicator {z : ℂ | s < ‖z‖} (fun z ↦ ‖deriv ψ z‖ ^ 2) z := by
    rw [htail_eq] at hL2_tail
    have h1 : ENNReal.ofReal (Real.pi * ρ ^ 2 * ‖deriv ψ w‖ ^ 2) =
        ENNReal.ofReal (Real.pi * ρ ^ 2) * ‖deriv ψ w‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [← h1] at hL2_tail
    exact (ENNReal.ofReal_le_ofReal_iff (MeasureTheory.integral_nonneg fun z ↦
      Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)).mp hL2_tail
  have hK_lt : ∫ z in Metric.ball (0 : ℂ) 1,
      Set.indicator {z : ℂ | s < ‖z‖} (fun z ↦ ‖deriv ψ z‖ ^ 2) z <
        Real.pi * ε ^ 2 / 4 := by
    have hk' := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (MeasureTheory.integral_nonneg fun z ↦
      Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)] at hk'
    exact hk'
  have hsq_lt : ((1 - ‖w‖) * ‖deriv ψ w‖) ^ 2 < ε ^ 2 := by
    have hmul :
        Real.pi * (((1 - ‖w‖) * ‖deriv ψ w‖) ^ 2 / 4) < Real.pi * (ε ^ 2 / 4) := by
      have heq : Real.pi * ρ ^ 2 * ‖deriv ψ w‖ ^ 2 =
          Real.pi * (((1 - ‖w‖) * ‖deriv ψ w‖) ^ 2 / 4) := by dsimp only [ρ]; ring
      linarith
    have hdiv : ((1 - ‖w‖) * ‖deriv ψ w‖) ^ 2 / 4 < ε ^ 2 / 4 :=
      (mul_lt_mul_iff_right₀ Real.pi_pos).mp hmul
    linarith
  nlinarith [norm_nonneg (deriv ψ w), sub_pos.mpr hw]

end AreaDecay

/-! ### 2. Periodic Ray Landing and Stolz Convergence -/

section PeriodicRayLanding

/-- Radial chord bound from the uniform decay bound $(1 - \|w\|)\|\psi'(w)\| < \varepsilon$. -/
private lemma norm_sub_ray_le_of_decay {ψ : ℂ → ℂ} {r₀ ε : ℝ} {η : Circle}
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hdec : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      r₀ < ‖w‖ → (1 - ‖w‖) * ‖deriv ψ w‖ < ε)
    {a b : ℝ} (ha : r₀ < a) (hab : a ≤ b) (hb : b < 1) :
    ‖ψ ((b : ℂ) * (η : ℂ)) - ψ ((a : ℂ) * (η : ℂ))‖ ≤
      ε * Real.log ((1 - a) / (1 - b)) := by
  let γ : ℝ → ℂ := fun t ↦ ψ ((t : ℂ) * (η : ℂ))
  have hη1 : ‖(η : ℂ)‖ = 1 := Circle.norm_coe η
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt γ (deriv ψ ((t : ℂ) * (η : ℂ)) * (η : ℂ)) t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_trans hr₀.1 (lt_of_lt_of_le ha ht.1)
    have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 hb
    have hmem : (t : ℂ) * (η : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hη1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le]
      exact ht_lt1
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * (η : ℂ)) (η : ℂ) t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (η : ℂ)
    exact ((hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt).comp t h1
  have hcont_d :
      ContinuousOn (fun t : ℝ ↦ deriv ψ ((t : ℂ) * (η : ℂ)) * (η : ℂ)) (Set.Icc a b) := by
    have hmap : Set.MapsTo (fun t : ℝ ↦ (t : ℂ) * (η : ℂ)) (Set.Icc a b) (Metric.ball 0 1) := by
      intro t ht
      have ht_pos : 0 < t := lt_trans hr₀.1 (lt_of_lt_of_le ha ht.1)
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hη1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le]
      exact lt_of_le_of_lt ht.2 hb
    exact ((hψ_diff.deriv Metric.isOpen_ball).continuousOn.comp
      (Complex.continuous_ofReal.mul continuous_const).continuousOn hmap).mul continuousOn_const
  have hftc : ∫ t in a..b, deriv ψ ((t : ℂ) * (η : ℂ)) * (η : ℂ) = γ b - γ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hderiv t (Set.uIcc_of_le hab ▸ ht))
      (hcont_d.intervalIntegrable_of_Icc hab)
  have hc : ContinuousOn (fun t : ℝ ↦ ε / (1 - t)) (Set.Icc a b) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      fun t ht ↦ sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt ht.2 hb))
  have hlog_ftc : ∫ t in a..b, ε / (1 - t) = ε * Real.log ((1 - a) / (1 - b)) := by
    have hF : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun x : ℝ ↦ -ε * Real.log (1 - x)) (ε / (1 - t)) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt ht.2 hb))
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
        · rfl
        · norm_num
      have hd2 := (hd1.log h1t).const_mul (-ε)
      convert hd2 using 1
      field_simp [h1t]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable_of_Icc hab),
      Real.log_div (sub_pos.mpr (lt_of_le_of_lt hab hb)).ne' (sub_pos.mpr hb).ne']
    ring
  change ‖γ b - γ a‖ ≤ ε * Real.log ((1 - a) / (1 - b))
  rw [← hftc, ← hlog_ftc]
  refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hc.intervalIntegrable_of_Icc hab)
  refine Filter.Eventually.of_forall fun t ht ↦ ?_
  have ht_pos : 0 < t := lt_trans hr₀.1 (lt_trans ha ht.1)
  have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 hb
  have hw_norm : ‖(t : ℂ) * (η : ℂ)‖ = t := by
    rw [norm_mul, hη1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
  have hmem : (t : ℂ) * (η : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hw_norm]; exact ht_lt1
  have hbd := hdec _ hmem (by rw [hw_norm]; exact lt_trans ha ht.1)
  rw [hw_norm] at hbd
  rw [norm_mul, hη1, mul_one, le_div_iff₀ (sub_pos.mpr ht_lt1), mul_comm]
  exact hbd.le

/-- Circular-arc chord bound at fixed radius $e^{-s}$ from the decay bound. -/
private lemma norm_sub_arc_le_of_decay {ψ : ℂ → ℂ} {r₀ ε : ℝ} {η : Circle}
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hdec : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      r₀ < ‖w‖ → (1 - ‖w‖) * ‖deriv ψ w‖ < ε)
    {s α : ℝ} (hs : 0 < s) (hes : r₀ < Real.exp (-s)) :
    ‖ψ (Complex.exp ((-s : ℂ) + (α : ℂ) * Complex.I) * (η : ℂ)) -
      ψ ((Real.exp (-s) : ℂ) * (η : ℂ))‖ ≤
      ε * (Real.exp (-s) / (1 - Real.exp (-s))) * |α| := by
  have hes_lt1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hη1 : ‖(η : ℂ)‖ = 1 := Circle.norm_coe η
  let path : ℝ → ℂ := fun θ ↦
    Complex.exp ((-s : ℂ) + (θ : ℂ) * Complex.I) * (η : ℂ)
  have hnorm_path : ∀ θ : ℝ, ‖path θ‖ = Real.exp (-s) := fun θ ↦ by
    dsimp only [path]
    rw [norm_mul, hη1, mul_one, Complex.norm_exp]
    simp
  have hpath_mem : ∀ θ : ℝ, path θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [Metric.mem_ball, dist_zero_right, hnorm_path θ]; exact hes_lt1
  have hpath_deriv : ∀ θ : ℝ, HasDerivAt path (path θ * Complex.I) θ := fun θ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (-s : ℂ) + (x : ℂ) * Complex.I) Complex.I θ := by
      have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * Complex.I) Complex.I θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
      simpa using h0.const_add (-s : ℂ)
    convert (h1.cexp.mul_const (η : ℂ)) using 1; dsimp only [path]; ring
  have hcomp_deriv : ∀ θ : ℝ,
      HasDerivAt (fun x : ℝ ↦ ψ (path x)) (deriv ψ (path θ) * (path θ * Complex.I)) θ :=
    fun θ ↦
      ((hψ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hpath_mem θ))).hasDerivAt).comp
        θ (hpath_deriv θ)
  have hpath_cont : Continuous path :=
    (Complex.continuous_exp.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).mul continuous_const
  have hcont_d : Continuous (fun θ : ℝ ↦ deriv ψ (path θ) * (path θ * Complex.I)) :=
    ((hψ_diff.deriv Metric.isOpen_ball).continuousOn.comp_continuous hpath_cont hpath_mem).mul
      (hpath_cont.mul continuous_const)
  have hftc : ∫ θ in (0 : ℝ)..α, deriv ψ (path θ) * (path θ * Complex.I) =
      ψ (path α) - ψ (path 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hcomp_deriv θ)
      (hcont_d.intervalIntegrable 0 α)
  have hpath0 : path 0 = (Real.exp (-s) : ℂ) * (η : ℂ) := by
    simp [path, Complex.ofReal_exp]
  rw [show ψ (Complex.exp ((-s : ℂ) + (α : ℂ) * Complex.I) * (η : ℂ)) -
      ψ ((Real.exp (-s) : ℂ) * (η : ℂ)) = ψ (path α) - ψ (path 0) by rw [hpath0], ← hftc]
  have hpt : ∀ θ : ℝ, ‖deriv ψ (path θ) * (path θ * Complex.I)‖ ≤
      ε * (Real.exp (-s) / (1 - Real.exp (-s))) := fun θ ↦ by
    have hbd := hdec (path θ) (hpath_mem θ) (by rw [hnorm_path θ]; exact hes)
    rw [hnorm_path θ] at hbd
    rw [norm_mul, norm_mul, hnorm_path θ, Complex.norm_I, mul_one]
    have hpos : 0 < 1 - Real.exp (-s) := sub_pos.mpr hes_lt1
    have hdiv : ‖deriv ψ (path θ)‖ ≤ ε / (1 - Real.exp (-s)) := by
      rw [le_div_iff₀ hpos, mul_comm]; exact hbd.le
    calc ‖deriv ψ (path θ)‖ * Real.exp (-s)
        ≤ (ε / (1 - Real.exp (-s))) * Real.exp (-s) :=
          mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
      _ = ε * (Real.exp (-s) / (1 - Real.exp (-s))) := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := α)
    (f := fun θ ↦ deriv ψ (path θ) * (path θ * Complex.I)) (fun θ _ ↦ hpt θ)
  simpa [sub_zero] using hle

/-- **Periodic ray landing and Stolz convergence**: a periodic dynamical ray of a bounded
holomorphic injection $\psi : \mathbb{D} \to \mathbb{C}$ conjugating $w \mapsto w^d$ ($d \ge 2$)
to a continuous sphere map $g$ with finitely many fixed points lands at a fixed point
$z_* \in \mathbb{C} \setminus \psi(\mathbb{D})$ of $g$, with uniform convergence in the Stolz
cone $|\alpha| < s / 4$. -/
theorem exists_periodic_ray_landing_and_stolz {ψ : ℂ → ℂ} {g : OnePoint ℂ → OnePoint ℂ}
    {d : ℕ} (hd : 2 ≤ d) {η : Circle} (hη : η ^ d = η)
    (hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1))
    (hψ_inj : Set.InjOn ψ (Metric.ball 0 1))
    (hψ_bdd : Bornology.IsBounded (ψ '' Metric.ball 0 1))
    (hg_cont : Continuous g)
    (hg_fin : {z : OnePoint ℂ | g z = z}.Finite)
    (hconj : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      g (ψ w : OnePoint ℂ) = (ψ (w ^ d) : OnePoint ℂ)) :
    ∃ z_star : ℂ,
      g (z_star : OnePoint ℂ) = (z_star : OnePoint ℂ) ∧
      z_star ∉ ψ '' Metric.ball (0 : ℂ) 1 ∧
      Filter.Tendsto (fun t : ℝ ↦ ψ ((t : ℂ) * (η : ℂ)))
        (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds z_star) ∧
      (∀ ε > 0, ∃ s₀ > 0, ∀ s : ℝ, ∀ α : ℝ, 0 < s → s < s₀ → |α| < s / 4 →
        dist (ψ (Complex.exp ((-s : ℂ) + (α : ℂ) * Complex.I) * (η : ℂ))) z_star < ε) := by
  let ray : ℝ → ℂ := fun t ↦ ψ ((t : ℂ) * (η : ℂ))
  have hη1 : ‖(η : ℂ)‖ = 1 := Circle.norm_coe η
  have hray_cont : ContinuousOn ray (Set.Ioo (0 : ℝ) 1) :=
    hψ_diff.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      fun t ht ↦ by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, hη1, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2
  have hray_bdd : Bornology.IsBounded (ray '' Set.Ioo (0 : ℝ) 1) :=
    hψ_bdd.subset fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ ⟨(t : ℂ) * (η : ℂ), by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hη1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]; exact ht.2, rfl⟩
  have h1_cl : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact Set.right_mem_Icc.mpr zero_le_one
  have happroach : ∀ s ∈ nhds (1 : ℝ), ∃ t ∈ nhds (1 : ℝ), t ⊆ s ∧
      IsPreconnected (Set.Ioo (0 : ℝ) 1 ∩ t) := fun s hs ↦ by
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.mp hs
    refine ⟨Metric.ball 1 δ, Metric.ball_mem_nhds 1 hδ, hδs, ?_⟩
    have heq : Set.Ioo (0 : ℝ) 1 ∩ Metric.ball 1 δ = Set.Ioo (max 0 (1 - δ)) 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioo, Metric.mem_ball, Real.dist_eq, abs_lt,
        max_lt_iff]
      constructor
      · rintro ⟨⟨h0, h1⟩, h2, _⟩; exact ⟨⟨h0, by linarith⟩, h1⟩
      · rintro ⟨⟨h0, h2⟩, h1⟩; exact ⟨⟨h0, h1⟩, by linarith, by linarith⟩
    rw [heq]; exact isPreconnected_Ioo
  let L : Set ℂ := TauCeti.clusterSetOn ray (Set.Ioo (0 : ℝ) 1) 1
  have hL_conn : IsConnected L :=
    TauCeti.isConnected_clusterSetOn_of_isBounded hray_cont hray_bdd h1_cl
      (TauCeti.isPreconnectedApproachAt_def.mpr happroach)
  -- Step 1: dist(ray t, ray (t^d)) → 0 as t → 1⁻.
  have hdecay := tendsto_one_sub_norm_mul_deriv_of_injOn_isBounded hψ_diff hψ_inj hψ_bdd
  have hstep_zero : Filter.Tendsto (fun t : ℝ ↦ dist (ray t) (ray (t ^ d)))
      (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    obtain ⟨r₀, hr₀, hdec⟩ := hdecay (ε / (2 * Real.log (d : ℝ))) (by positivity)
    have hr₀_d : r₀ ^ ((d : ℝ)⁻¹) < 1 :=
      Real.rpow_lt_one hr₀.1.le hr₀.2 (by positivity)
    have hmem_nhds :
        Set.Ioo (max r₀ (r₀ ^ ((d : ℝ)⁻¹))) 1 ∈ nhdsWithin (1 : ℝ) (Set.Ioo 0 1) := by
      refine mem_nhdsWithin.mpr ⟨Set.Ioi (max r₀ (r₀ ^ ((d : ℝ)⁻¹))), isOpen_Ioi,
        max_lt hr₀.2 hr₀_d, fun t ⟨ht1, ht2⟩ ↦ ⟨ht1, ht2.2⟩⟩
    filter_upwards [hmem_nhds] with t ⟨ht_gt, ht_lt1⟩
    have ht_pos : 0 < t := lt_trans hr₀.1 (lt_of_le_of_lt (le_max_left _ _) ht_gt)
    have htd_gt : r₀ < t ^ d := by
      have h1 : r₀ ^ ((d : ℝ)⁻¹) < t := lt_of_le_of_lt (le_max_right _ _) ht_gt
      have h2 := Real.rpow_lt_rpow (Real.rpow_nonneg hr₀.1.le _) h1
        (by positivity : (0 : ℝ) < (d : ℝ))
      rw [← Real.rpow_mul hr₀.1.le, inv_mul_cancel₀ (by positivity : (d : ℝ) ≠ 0),
        Real.rpow_one, Real.rpow_natCast] at h2
      exact h2
    have htd_le : t ^ d ≤ t := by
      have hd1 : 1 ≤ d := by omega
      calc t ^ d = t * t ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd1]
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht_pos.le ht_lt1.le) ht_pos.le
        _ = t := mul_one t
    have hchord := norm_sub_ray_le_of_decay (η := η) hψ_diff hr₀ hdec htd_gt htd_le ht_lt1
    have hratio : (1 - t ^ d) / (1 - t) ≤ (d : ℝ) := by
      rw [div_le_iff₀ (sub_pos.mpr ht_lt1)]
      have hgeom : 1 - t ^ d = (1 - t) * ∑ i ∈ Finset.range d, t ^ i := by
        rw [mul_comm]; simpa [one_pow] using (geom_sum_mul_neg t d).symm
      rw [hgeom, mul_comm (d : ℝ) (1 - t)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr ht_lt1).le
      calc ∑ i ∈ Finset.range d, t ^ i
          ≤ ∑ _i ∈ Finset.range d, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ pow_le_one₀ ht_pos.le ht_lt1.le
        _ = (d : ℝ) := by simp
    have hlog_le : Real.log ((1 - t ^ d) / (1 - t)) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (div_pos (sub_pos.mpr (pow_lt_one₀ ht_pos.le ht_lt1 (by omega)))
        (sub_pos.mpr ht_lt1)) hratio
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_eq_norm]
    calc ‖ray t - ray (t ^ d)‖
        ≤ ε / (2 * Real.log (d : ℝ)) * Real.log ((1 - t ^ d) / (1 - t)) := hchord
      _ ≤ ε / (2 * Real.log (d : ℝ)) * Real.log (d : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = ε / 2 := by field_simp [hlogd.ne']
      _ < ε := half_lt_self hε
  -- Step 2: Every z ∈ L is a fixed point of g.
  have hL_fix : ∀ z ∈ L, g (z : OnePoint ℂ) = (z : OnePoint ℂ) := by
    intro z hz
    have hcp : MapClusterPt z (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) ray :=
      TauCeti.mem_clusterSetOn_iff.mp hz
    have hne : (nhds z ⊓ Filter.map ray (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1))).NeBot := hcp
    let F : Filter ℝ := nhdsWithin 1 (Set.Ioo (0 : ℝ) 1) ⊓ Filter.comap ray (nhds z)
    have hF_ne : F.NeBot := by
      rw [Filter.inf_neBot_iff]
      intro s hs u hu
      obtain ⟨t, ht, htu⟩ := Filter.mem_comap.mp hu
      have hmem : t ∩ ray '' s ∈
          nhds z ⊓ Filter.map ray (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1)) :=
        Filter.inter_mem_inf ht (Filter.image_mem_map hs)
      obtain ⟨_, hyt, x, hxs, rfl⟩ := Filter.nonempty_of_mem hmem
      exact ⟨x, hxs, htu hyt⟩
    have hF_le : F ≤ nhdsWithin 1 (Set.Ioo (0 : ℝ) 1) := inf_le_left
    have hray_tend : Filter.Tendsto ray F (nhds z) :=
      Filter.tendsto_comap.mono_left inf_le_right
    have hdist_tend : Filter.Tendsto (fun t : ℝ ↦ dist (ray t) (ray (t ^ d))) F (nhds 0) :=
      hstep_zero.mono_left hF_le
    have hrayd_tend : Filter.Tendsto (fun t : ℝ ↦ ray (t ^ d)) F (nhds z) := by
      rw [Metric.tendsto_nhds] at hray_tend hdist_tend ⊢
      intro ε hε
      filter_upwards [hray_tend (ε / 2) (half_pos hε),
        hdist_tend (ε / 2) (half_pos hε)] with t h1 h2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h2
      calc dist (ray (t ^ d)) z
          ≤ dist (ray (t ^ d)) (ray t) + dist (ray t) z := dist_triangle _ _ _
        _ = dist (ray t) (ray (t ^ d)) + dist (ray t) z := by rw [dist_comm]
        _ < ε / 2 + ε / 2 := add_lt_add h2 h1
        _ = ε := add_halves ε
    have hgx_eq : ∀ᶠ t in F, g (ray t : OnePoint ℂ) = (ray (t ^ d) : OnePoint ℂ) := by
      filter_upwards [hF_le self_mem_nhdsWithin] with t ht
      have hmem : (t : ℂ) * (η : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, hη1, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2
      have hpow : ((t : ℂ) * (η : ℂ)) ^ d = ((t ^ d : ℝ) : ℂ) * (η : ℂ) := by
        rw [mul_pow, ← Complex.ofReal_pow, ← Circle.coe_pow, hη]
      simpa [ray, hpow] using hconj _ hmem
    have h1 : Filter.Tendsto (fun t ↦ g (ray t : OnePoint ℂ)) F (nhds (g (z : OnePoint ℂ))) :=
      (hg_cont.comp OnePoint.continuous_coe).continuousAt.tendsto.comp hray_tend
    have h2 : Filter.Tendsto (fun t ↦ g (ray t : OnePoint ℂ)) F (nhds (z : OnePoint ℂ)) :=
      (OnePoint.continuous_coe.continuousAt.tendsto.comp hrayd_tend).congr'
        (hgx_eq.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique h1 h2
  -- Step 3: L is finite, connected, nonempty ⇒ singleton {z_star}.
  have hL_fin : L.Finite :=
    (hg_fin.preimage OnePoint.coe_injective.injOn).subset fun z hz ↦ hL_fix z hz
  obtain ⟨z_star, hz_star⟩ := hL_conn.nonempty
  have hL_sub : L.Subsingleton := by
    intro a ha b hb
    by_contra hne
    have hcl : IsClosed (L \ {a}) := (hL_fin.subset Set.sdiff_subset).isClosed
    have hU1 : IsOpen ({a}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    have hU2 : IsOpen ((L \ {a})ᶜ) := hcl.isOpen_compl
    have hcov : L ⊆ {a}ᶜ ∪ (L \ {a})ᶜ := fun x _ ↦ by
      by_cases hxa : x = a
      · right; intro hx; exact hx.2 hxa
      · left; exact hxa
    obtain ⟨x, hxL, hx1, hx2⟩ := hL_conn.isPreconnected _ _ hU1 hU2 hcov
      ⟨b, hb, Ne.symm hne⟩ ⟨a, ha, fun h ↦ h.2 rfl⟩
    exact hx2 ⟨hxL, hx1⟩
  obtain ⟨z', hland'⟩ := TauCeti.exists_tendsto_of_clusterSetOn_subsingleton
    hray_bdd.isCompact_closure (fun t ht ↦ subset_closure ⟨t, ht, rfl⟩) h1_cl hL_sub
  have hz'_eq : z' = z_star := hL_sub (by
    have hsing : L = {z'} := TauCeti.clusterSetOn_eq_singleton_of_tendsto h1_cl hland'
    rw [hsing]; exact Set.mem_singleton z') hz_star
  rw [hz'_eq] at hland'
  -- Step 4: z_star ∉ ψ '' ball 0 1 (by injectivity + local open mapping at w₀).
  have hz_not : z_star ∉ ψ '' Metric.ball (0 : ℂ) 1 := by
    rintro ⟨w₀, hw₀, hw₀_eq⟩
    have hw₀_lt : ‖w₀‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hw₀
    set r₁ : ℝ := (‖w₀‖ + 1) / 2
    have hr₁_lt1 : r₁ < 1 := by dsimp only [r₁]; linarith
    have hw₀_r₁ : w₀ ∈ Metric.ball (0 : ℂ) r₁ := by
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [r₁]; linarith
    have hψ_an : AnalyticAt ℂ ψ w₀ := hψ_diff.analyticAt (Metric.isOpen_ball.mem_nhds hw₀)
    have hψ_nconst : ¬ (∀ᶠ w in nhds w₀, ψ w = ψ w₀) := by
      intro hconst
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hconst
      set δ' : ℝ := min (δ / 2) ((1 - ‖w₀‖) / 2)
      have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (by linarith)
      have hw₁_ball : w₀ + (δ' : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        calc ‖w₀ + (δ' : ℂ)‖ ≤ ‖w₀‖ + ‖(δ' : ℂ)‖ := norm_add_le _ _
          _ = ‖w₀‖ + δ' := by rw [Complex.norm_real, Real.norm_of_nonneg hδ'_pos.le]
          _ ≤ ‖w₀‖ + (1 - ‖w₀‖) / 2 := by gcongr; exact min_le_right _ _
          _ < 1 := by linarith
      have hw₁_dist : dist (w₀ + (δ' : ℂ)) w₀ < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ'_pos.le]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
      have heq := hψ_inj hw₁_ball hw₀ (hδ hw₁_dist)
      have h0 : (δ' : ℂ) = 0 := by linear_combination heq
      exact hδ'_pos.ne' (Complex.ofReal_eq_zero.mp h0)
    have hopen : nhds (ψ w₀) ≤ Filter.map ψ (nhds w₀) :=
      hψ_an.eventually_constant_or_nhds_le_map_nhds.resolve_left hψ_nconst
    have hmem_nhds : ψ '' Metric.ball (0 : ℂ) r₁ ∈ nhds z_star := by
      rw [← hw₀_eq]
      exact hopen (Filter.image_mem_map (Metric.isOpen_ball.mem_nhds hw₀_r₁))
    have hIoo_nhds : Set.Ioo r₁ 1 ∈ nhdsWithin (1 : ℝ) (Set.Ioo 0 1) :=
      mem_nhdsWithin.mpr
        ⟨Set.Ioi r₁, isOpen_Ioi, hr₁_lt1, fun t ⟨ht1, ht2⟩ ↦ ⟨ht1, ht2.2⟩⟩
    have hnb : (nhdsWithin (1 : ℝ) (Set.Ioo 0 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp h1_cl
    obtain ⟨t, ht_img, ht_r₁, ht_lt1⟩ :=
      ((hland'.eventually hmem_nhds).and hIoo_nhds).exists
    obtain ⟨u, hu_r₁, hu_eq⟩ := ht_img
    have ht_pos : 0 < t := lt_trans (by dsimp only [r₁]; linarith [norm_nonneg w₀]) ht_r₁
    have hteq : u = (t : ℂ) * (η : ℂ) :=
      hψ_inj (Metric.ball_subset_ball hr₁_lt1.le hu_r₁) (by
        rw [Metric.mem_ball, dist_zero_right, norm_mul, hη1, mul_one, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le]; exact ht_lt1) hu_eq
    rw [hteq, Metric.mem_ball, dist_zero_right, norm_mul, hη1, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le] at hu_r₁
    linarith
  -- Step 5: Uniform Stolz convergence on |α| < s / 4.
  have hstolz : ∀ ε > 0, ∃ s₀ > 0, ∀ s α : ℝ, 0 < s → s < s₀ → |α| < s / 4 →
      dist (ψ (Complex.exp ((-s : ℂ) + (α : ℂ) * Complex.I) * (η : ℂ))) z_star < ε := by
    intro ε hε
    obtain ⟨r₀, hr₀, hdec⟩ := hdecay (ε / 2) (half_pos hε)
    have hrad := Metric.tendsto_nhds.mp hland' (ε / 2) (half_pos hε)
    obtain ⟨U, hU_open, h1U, hU_sub⟩ := mem_nhdsWithin.mp hrad
    obtain ⟨δ, hδ_pos, hδU⟩ := Metric.isOpen_iff.mp hU_open 1 h1U
    set s₀ : ℝ := min 1 (min (-Real.log r₀) (min (δ / 2) (1 - r₀)))
    have hlog_neg : 0 < -Real.log r₀ := neg_pos.mpr (Real.log_neg hr₀.1 hr₀.2)
    have hs₀_pos : 0 < s₀ :=
      lt_min zero_lt_one (lt_min hlog_neg (lt_min (half_pos hδ_pos) (sub_pos.mpr hr₀.2)))
    refine ⟨s₀, hs₀_pos, fun s α hs0 hss₀ hα ↦ ?_⟩
    have hs_lt1 : s < 1 := lt_of_lt_of_le hss₀ (min_le_left _ _)
    have hs_log : s < -Real.log r₀ :=
      lt_of_lt_of_le hss₀ ((min_le_right _ _).trans (min_le_left _ _))
    have hs_δ : s < δ / 2 :=
      lt_of_lt_of_le hss₀ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hes_gt : r₀ < Real.exp (-s) := by
      rw [← Real.log_lt_iff_lt_exp hr₀.1]; linarith
    have hes_lt1 : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs0)
    have h1_sub_exp : s / 2 ≤ 1 - Real.exp (-s) := by
      have h1 := Real.add_one_le_exp s
      have hinv : Real.exp (-s) ≤ 1 / (1 + s) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by linarith) (by linarith)
      have hfrac : s / 2 ≤ 1 - 1 / (1 + s) := by
        rw [le_sub_iff_add_le, div_add_div _ _ two_ne_zero (by linarith),
          div_le_one (by positivity)]
        nlinarith
      linarith
    have harc := norm_sub_arc_le_of_decay (η := η) (α := α) hψ_diff hdec hs0 hes_gt
    have harc_lt : ‖ψ (Complex.exp ((-s : ℂ) + (α : ℂ) * Complex.I) * (η : ℂ)) -
        ψ ((Real.exp (-s) : ℂ) * (η : ℂ))‖ < ε / 2 := by
      calc ‖ψ (Complex.exp ((-s : ℂ) + (α : ℂ) * Complex.I) * (η : ℂ)) -
              ψ ((Real.exp (-s) : ℂ) * (η : ℂ))‖
          ≤ (ε / 2) * (Real.exp (-s) / (1 - Real.exp (-s))) * |α| := harc
        _ ≤ (ε / 2) * (1 / (s / 2)) * (s / 4) := by
            have h1 : Real.exp (-s) / (1 - Real.exp (-s)) ≤ 1 / (s / 2) :=
              div_le_div₀ zero_le_one hes_lt1.le (half_pos hs0) h1_sub_exp
            have h2 : 0 ≤ (ε / 2) * (Real.exp (-s) / (1 - Real.exp (-s))) := by
              have := sub_pos.mpr hes_lt1; positivity
            exact (mul_le_mul_of_nonneg_left hα.le h2).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (half_pos hε).le)
                (by positivity))
        _ = ε / 4 := by field_simp [hs0.ne']
        _ < ε / 2 := by linarith
    have hdist_rad : dist (ray (Real.exp (-s))) z_star < ε / 2 := by
      have hes_ball : Real.exp (-s) ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hes_lt1), neg_sub]
        have := Real.add_one_le_exp (-s)
        linarith
      exact hU_sub ⟨hδU hes_ball, Real.exp_pos (-s), hes_lt1⟩
    calc dist (ψ (Complex.exp ((-s : ℂ) + (α : ℂ) * Complex.I) * (η : ℂ))) z_star
        ≤ dist (ψ (Complex.exp ((-s : ℂ) + (α : ℂ) * Complex.I) * (η : ℂ)))
            (ray (Real.exp (-s))) + dist (ray (Real.exp (-s))) z_star := dist_triangle _ _ _
      _ = ‖ψ (Complex.exp ((-s : ℂ) + (α : ℂ) * Complex.I) * (η : ℂ)) -
            ψ ((Real.exp (-s) : ℂ) * (η : ℂ))‖ + dist (ray (Real.exp (-s))) z_star := by
          rw [dist_eq_norm]
      _ < ε / 2 + ε / 2 := add_lt_add harc_lt hdist_rad
      _ = ε := add_halves ε
  exact ⟨z_star, hL_fix z_star hz_star, hz_not, hland', hstolz⟩

end PeriodicRayLanding

end Dynamics
