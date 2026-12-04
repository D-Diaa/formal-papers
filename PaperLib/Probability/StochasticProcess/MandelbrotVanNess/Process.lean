module

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import PaperLib.Probability.StochasticProcess.MandelbrotVanNess.Kernel
public import PaperLib.Probability.StochasticProcess.MandelbrotVanNess.TwoSidedWiener

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.DyadicChaining
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Distributions.Fernique
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Gaussian Hölder Moments, Fernique Tails, and Mandelbrot–Van Ness Realization

This module develops continuous Gaussian path utilities (`holderSeminorm`, all-order $L^p$ Hölder
seminorm moments via dyadic chaining, Fernique exponential-square tails on compact intervals, and
continuous measurable Gaussian modifications on `ℝ`) and constructs the Mandelbrot–Van Ness
fractional Brownian motion `mvnFbm` together with its distributional invariances, adaptedness,
and regularity.

## Main declarations

* `ProbabilityTheory.holderSeminorm`, `ProbabilityTheory.holderSeminorm_def`,
  `ProbabilityTheory.holderSeminorm_nonneg`,
  `ProbabilityTheory.memLp_holderSeminorm_of_gaussian_increments`,
  `ProbabilityTheory.exists_integrable_exp_sq_sup_of_gaussian`,
  `ProbabilityTheory.exists_continuous_real_gaussian_modification`: $C^\alpha([s, t])$ Hölder
  seminorm, dyadic $L^p$ moment bound, Fernique exponential-square integrability, and continuous
  Gaussian modification builder on `ℝ`.
* `ProbabilityTheory.mvnFbm`, `ProbabilityTheory.mvnFbm_ae_eq`,
  `ProbabilityTheory.continuous_mvnFbm`, `ProbabilityTheory.measurable_mvnFbm`,
  `ProbabilityTheory.mvnFbm_zero`, `ProbabilityTheory.memHolderOn_mvnFbm`,
  `ProbabilityTheory.isGaussianProcess_mvnFbm`, `ProbabilityTheory.integral_mvnFbm`,
  `ProbabilityTheory.covariance_mvnFbm`, `ProbabilityTheory.variance_mvnFbm_sub`,
  `ProbabilityTheory.isFractionalBrownianMotion_mvnFbm_div_sqrt`,
  `ProbabilityTheory.aestronglyMeasurable_mvnFbm`,
  `ProbabilityTheory.map_mvnFbm_scale`, `ProbabilityTheory.map_mvnFbm_shift`,
  `ProbabilityTheory.map_mvnFbm_neg`, `ProbabilityTheory.memLp_holderSeminorm_mvnFbm`,
  `ProbabilityTheory.exists_integrable_exp_sq_sup_mvnFbm`: Mandelbrot–Van Ness fractional
  Brownian motion and its distributional, regularity, and Fernique properties.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-! ### Hölder seminorm, dyadic $L^p$ moments, and Fernique exponential tail -/

section HolderAndFernique

/-- The **$C^\alpha([s, t])$ Hölder seminorm** of a real path `w : ℝ → ℝ`:
`holderSeminorm α s t w =`
`⨆ r ∈ Icc s t, ⨆ u ∈ Icc s t, if r < u then |w u - w r| / (u - r) ^ α else 0`. -/
@[expose] def holderSeminorm (α s t : ℝ) (w : ℝ → ℝ) : ℝ :=
  ⨆ r ∈ Icc s t, ⨆ u ∈ Icc s t, if r < u then |w u - w r| / (u - r) ^ α else 0

/-- Definitional formula for `holderSeminorm`. -/
theorem holderSeminorm_def (α s t : ℝ) (w : ℝ → ℝ) :
    holderSeminorm α s t w =
      ⨆ r ∈ Icc s t, ⨆ u ∈ Icc s t, if r < u then |w u - w r| / (u - r) ^ α else 0 := rfl

/-- `holderSeminorm α s t w` is nonnegative whenever `s ≤ t` and `w` is `α`-Hölder bounded on
`[s, t]`. -/
theorem holderSeminorm_nonneg {α s t : ℝ} (hst : s ≤ t) (w : ℝ → ℝ)
    (hbdd : ∃ C : ℝ, ∀ r ∈ Icc s t, ∀ u ∈ Icc s t, r < u → |w u - w r| / (u - r) ^ α ≤ C) :
    0 ≤ holderSeminorm α s t w := by
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hbdd_inner (r : ℝ) (hr : r ∈ Icc s t) :
      BddAbove (range fun u : ℝ ↦ ⨆ (_ : u ∈ Icc s t),
        if r < u then |w u - w r| / (u - r) ^ α else 0) := by
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨u, rfl⟩; dsimp only
    by_cases hu : u ∈ Icc s t
    · rw [ciSup_pos hu]
      split_ifs with hlt
      · exact (hC r hr u hu hlt).trans (le_max_left _ _)
      · exact hC0
    · rw [ciSup_neg hu]; exact Real.sSup_empty ▸ hC0
  have hbdd_outer : BddAbove (range fun r : ℝ ↦ ⨆ (_ : r ∈ Icc s t),
      ⨆ u ∈ Icc s t, if r < u then |w u - w r| / (u - r) ^ α else 0) := by
    refine ⟨max C 0, ?_⟩
    rintro _ ⟨r, rfl⟩; dsimp only
    by_cases hr : r ∈ Icc s t
    · rw [ciSup_pos hr]
      refine ciSup_le fun u ↦ ?_
      by_cases hu : u ∈ Icc s t
      · rw [ciSup_pos hu]
        split_ifs with hlt
        · exact (hC r hr u hu hlt).trans (le_max_left _ _)
        · exact hC0
      · rw [ciSup_neg hu]; exact Real.sSup_empty ▸ hC0
    · rw [ciSup_neg hr]; exact Real.sSup_empty ▸ hC0
  have hs_mem : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have h1 : (0 : ℝ) ≤ ⨆ u ∈ Icc s t, if s < u then |w u - w s| / (u - s) ^ α else 0 := by
    refine le_ciSup_of_le (hbdd_inner s hs_mem) s ?_
    rw [ciSup_pos hs_mem, ite_eq_right (lt_irrefl s)]
  exact h1.trans (le_ciSup_of_le hbdd_outer s (by rw [ciSup_pos hs_mem]))

private lemma holderSeminorm_le_of_bound {α s t C : ℝ} (hC : 0 ≤ C) {w : ℝ → ℝ}
    (h : ∀ r ∈ Icc s t, ∀ u ∈ Icc s t, r < u → |w u - w r| / (u - r) ^ α ≤ C) :
    holderSeminorm α s t w ≤ C := by
  rw [holderSeminorm_def]
  refine ciSup_le fun r ↦ ?_
  by_cases hr : r ∈ Icc s t
  · rw [ciSup_pos hr]
    refine ciSup_le fun u ↦ ?_
    by_cases hu : u ∈ Icc s t
    · rw [ciSup_pos hu]
      split_ifs with hlt
      · exact h r hr u hu hlt
      · exact hC
    · rw [ciSup_neg hu]; exact Real.sSup_empty ▸ hC
  · rw [ciSup_neg hr]; exact Real.sSup_empty ▸ hC

private lemma holder_quot_le_of_dyadic {α s t C : ℝ} (hst : s < t)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc s t))
    (hdyad : ∀ (p q : Icc s t), p ∈ dyadicGridSet s t → q ∈ dyadicGridSet s t →
      (p : ℝ) < (q : ℝ) → |w q - w p| / ((q : ℝ) - (p : ℝ)) ^ α ≤ C)
    {r u : ℝ} (hr : r ∈ Icc s t) (hu : u ∈ Icc s t) (hru : r < u) :
    |w u - w r| / (u - r) ^ α ≤ C := by
  have hd : Dense (dyadicGridSet s t) := dense_dyadicGridSet hst.le
  obtain ⟨p, hp_mem, hp_tend⟩ := mem_closure_iff_seq_limit.mp (hd ⟨r, hr⟩)
  obtain ⟨q, hq_mem, hq_tend⟩ := mem_closure_iff_seq_limit.mp (hd ⟨u, hu⟩)
  have hp_val : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 r) :=
    continuous_subtype_val.continuousAt.tendsto.comp hp_tend
  have hq_val : Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 u) :=
    continuous_subtype_val.continuousAt.tendsto.comp hq_tend
  have hwp : Tendsto (fun n ↦ w (p n : ℝ)) atTop (𝓝 (w r)) :=
    (hw.comp_continuous continuous_subtype_val fun x ↦ x.2).continuousAt.tendsto.comp hp_tend
  have hwq : Tendsto (fun n ↦ w (q n : ℝ)) atTop (𝓝 (w u)) :=
    (hw.comp_continuous continuous_subtype_val fun x ↦ x.2).continuousAt.tendsto.comp hq_tend
  have hsub_tend : Tendsto (fun n ↦ (q n : ℝ) - (p n : ℝ)) atTop (𝓝 (u - r)) := hq_val.sub hp_val
  have hlt_ev : ∀ᶠ n in atTop, (p n : ℝ) < (q n : ℝ) := by
    filter_upwards [hsub_tend.eventually (Ioi_mem_nhds (sub_pos.mpr hru))] with n hn
    exact sub_pos.mp hn
  have hquot_tend : Tendsto (fun n ↦ |w (q n : ℝ) - w (p n : ℝ)| / ((q n : ℝ) - (p n : ℝ)) ^ α)
      atTop (𝓝 (|w u - w r| / (u - r) ^ α)) := by
    refine ((hwq.sub hwp).abs).div ?_ (Real.rpow_pos_of_pos (sub_pos.mpr hru) α).ne'
    exact (Real.continuousAt_rpow_const (u - r) α (Or.inl (sub_pos.mpr hru).ne')).tendsto.comp
      hsub_tend
  exact le_of_tendsto hquot_tend (hlt_ev.mono fun n hn ↦ hdyad (p n) (q n) (hp_mem n) (hq_mem n) hn)

private lemma holderSeminorm_eq_dyadic_iSup_of_bdd {α s t : ℝ} (hst : s < t)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc s t)) {C₀ : ℝ}
    (hC₀ : ∀ r ∈ Icc s t, ∀ u ∈ Icc s t, r < u → |w u - w r| / (u - r) ^ α ≤ C₀) :
    holderSeminorm α s t w =
      ⨆ (p : dyadicGridSet s t) (q : dyadicGridSet s t),
        if (p.1 : ℝ) < (q.1 : ℝ) then |w q.1 - w p.1| / ((q.1 : ℝ) - (p.1 : ℝ)) ^ α else 0 := by
  let D := dyadicGridSet s t
  let p₀ : D := ⟨⟨s, ⟨le_rfl, hst.le⟩⟩, mem_dyadicGridSet_iff.mpr ⟨0, 0, by norm_num, by simp⟩⟩
  have : Nonempty D := ⟨p₀⟩
  have hC₀' : 0 ≤ max C₀ 0 := le_max_right _ _
  have hbdd_pair : ∀ p : D, BddAbove (range fun q : D ↦
      if (p.1 : ℝ) < (q.1 : ℝ) then |w q.1 - w p.1| / ((q.1 : ℝ) - (p.1 : ℝ)) ^ α else 0) := by
    intro p; refine ⟨max C₀ 0, ?_⟩; rintro _ ⟨q, rfl⟩; dsimp only
    split_ifs with hlt
    · exact (hC₀ p.1 p.1.2 q.1 q.1.2 hlt).trans (le_max_left _ _)
    · exact hC₀'
  have hbdd_outer : BddAbove (range fun p : D ↦ ⨆ q : D,
      if (p.1 : ℝ) < (q.1 : ℝ) then |w q.1 - w p.1| / ((q.1 : ℝ) - (p.1 : ℝ)) ^ α else 0) := by
    refine ⟨max C₀ 0, ?_⟩; rintro _ ⟨p, rfl⟩; dsimp only
    refine ciSup_le fun q ↦ ?_
    split_ifs with hlt
    · exact (hC₀ p.1 p.1.2 q.1 q.1.2 hlt).trans (le_max_left _ _)
    · exact hC₀'
  have hrhs_nn : 0 ≤ ⨆ (p : D) (q : D),
      if (p.1 : ℝ) < (q.1 : ℝ) then |w q.1 - w p.1| / ((q.1 : ℝ) - (p.1 : ℝ)) ^ α else 0 := by
    have h1 : (0 : ℝ) ≤ ⨆ q : D,
        if (p₀.1 : ℝ) < (q.1 : ℝ) then |w q.1 - w p₀.1| / ((q.1 : ℝ) - (p₀.1 : ℝ)) ^ α else 0 := by
      refine le_ciSup_of_le (hbdd_pair p₀) p₀ ?_
      rw [ite_eq_right (lt_irrefl _)]
    exact h1.trans (le_ciSup_of_le hbdd_outer p₀ le_rfl)
  apply le_antisymm
  · refine holderSeminorm_le_of_bound hrhs_nn fun r hr u hu hru ↦
      holder_quot_le_of_dyadic hst hw (fun p q hp hq hpq ↦ ?_) hr hu hru
    have h1 : |w q - w p| / ((q : ℝ) - (p : ℝ)) ^ α ≤
        ⨆ q' : D, if (p : ℝ) < (q'.1 : ℝ) then
          |w q'.1 - w p| / ((q'.1 : ℝ) - (p : ℝ)) ^ α else 0 := by
      refine le_ciSup_of_le (hbdd_pair ⟨p, hp⟩) ⟨q, hq⟩ ?_
      rw [ite_eq_left hpq]
    exact h1.trans (le_ciSup_of_le hbdd_outer ⟨p, hp⟩ le_rfl)
  · refine ciSup_le fun p ↦ ciSup_le fun q ↦ ?_
    split_ifs with hpq
    · have hbdd_in : BddAbove (range fun u : ℝ ↦ ⨆ (_ : u ∈ Icc s t),
          if (p.1 : ℝ) < u then |w u - w p.1| / (u - (p.1 : ℝ)) ^ α else 0) := by
        refine ⟨max C₀ 0, ?_⟩; rintro _ ⟨u, rfl⟩; dsimp only
        by_cases hu : u ∈ Icc s t
        · rw [ciSup_pos hu]; split_ifs with hlt
          · exact (hC₀ p.1 p.1.2 u hu hlt).trans (le_max_left _ _)
          · exact hC₀'
        · rw [ciSup_neg hu]; exact Real.sSup_empty ▸ hC₀'
      have hbdd_out : BddAbove (range fun r : ℝ ↦ ⨆ (_ : r ∈ Icc s t),
          ⨆ u ∈ Icc s t, if r < u then |w u - w r| / (u - r) ^ α else 0) := by
        refine ⟨max C₀ 0, ?_⟩; rintro _ ⟨r, rfl⟩; dsimp only
        by_cases hr : r ∈ Icc s t
        · rw [ciSup_pos hr]; refine ciSup_le fun u ↦ ?_
          by_cases hu : u ∈ Icc s t
          · rw [ciSup_pos hu]; split_ifs with hlt
            · exact (hC₀ r hr u hu hlt).trans (le_max_left _ _)
            · exact hC₀'
          · rw [ciSup_neg hu]; exact Real.sSup_empty ▸ hC₀'
        · rw [ciSup_neg hr]; exact Real.sSup_empty ▸ hC₀'
      have hstep : |w q.1 - w p.1| / ((q.1 : ℝ) - (p.1 : ℝ)) ^ α ≤
          ⨆ u ∈ Icc s t, if (p.1 : ℝ) < u then |w u - w p.1| / (u - (p.1 : ℝ)) ^ α else 0 := by
        refine le_ciSup_of_le hbdd_in q.1.1 ?_
        rw [ciSup_pos q.1.2, ite_eq_left hpq]
      exact hstep.trans (le_ciSup_of_le hbdd_out p.1.1 (by rw [ciSup_pos p.1.2]))
    · exact holderSeminorm_nonneg hst.le w ⟨C₀, hC₀⟩

private lemma lintegral_gaussian_abs_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasLaw Z (gaussianReal 0 v) P) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ q) ∂P =
      ENNReal.ofReal (stdGaussianAbsMoment q * (v : ℝ) ^ (q / 2)) := by
  have hint : Integrable (fun z : ℝ ↦ |z| ^ q) (gaussianReal 0 v) :=
    integrable_abs_rpow_gaussianReal v hq.le
  have hint' : Integrable (fun z : ℝ ↦ |z| ^ q) (P.map Z) := hZ.map_eq ▸ hint
  have hintZ : Integrable (fun ω ↦ |Z ω| ^ q) P :=
    (integrable_map_measure hint'.aestronglyMeasurable hZ.aemeasurable).mp hint'
  rw [← ofReal_integral_eq_lintegral_ofReal hintZ
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)]
  congr 1
  change ∫ ω, ((fun z : ℝ ↦ |z| ^ q) ∘ Z) ω ∂P = _
  rw [hZ.integral_comp (f := fun z : ℝ ↦ |z| ^ q) (by fun_prop)]
  by_cases hv : v = 0
  · rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hq.ne',
      NNReal.coe_zero, Real.zero_rpow (by positivity), mul_zero]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]; congr 1
      · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ q) = fun x : ℝ ↦ (v : ℝ) ^ (q / 2) * |x| ^ q :=
      funext fun x ↦ by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (Real.sqrt_nonneg _)
          (abs_nonneg x), Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg v),
          show 1 / 2 * q = q / 2 by ring]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, mul_comm]

/-- **All-order $L^p$ moments of the $C^\alpha([s, t])$ Hölder seminorm**: if `X : ℝ → Ω → ℝ` is a
continuous, coordinatewise measurable, centered Gaussian process on `(Ω, P)` satisfying the
increment variance bound `Var[X r₂ - X r₁; P] ≤ M * |r₂ - r₁| ^ (2 * H)` on `[s, t]` with
`0 < α < H`, then `ω ↦ holderSeminorm α s t (X · ω)` lies in `Lp` for every finite `0 < p`. -/
theorem memLp_holderSeminorm_of_gaussian_increments {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    {H M α s t p : ℝ} (hM : 0 ≤ M) (hα0 : 0 < α) (hαH : α < H)
    (hst : s < t) (hp : 0 < p)
    (hX_gp : IsGaussianProcess X P) (hX_mean : ∀ r : ℝ, ∫ ω, X r ω ∂P = 0)
    (hX_cont : ∀ ω, Continuous (X · ω)) (hX_meas : ∀ r : ℝ, Measurable (X r))
    (hX_var : ∀ r₁ ∈ Icc s t, ∀ r₂ ∈ Icc s t, Var[X r₂ - X r₁; P] ≤ M * |r₂ - r₁| ^ (2 * H)) :
    MemLp (fun ω ↦ holderSeminorm α s t (X · ω)) (ENNReal.ofReal p) P := by
  let q : ℝ := max (max p 1) (2 / (H - α))
  have hq_ge1 : 1 ≤ q := (le_max_right p 1).trans (le_max_left _ _)
  have hq_gep : p ≤ q := (le_max_left p 1).trans (le_max_left _ _)
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge1
  have hgap : 0 < H - α := sub_pos.mpr hαH
  have hq_gap : 1 < q * (H - α) := by
    have h2 : 2 / (H - α) ≤ q := le_max_right _ _
    have := mul_le_mul_of_nonneg_right h2 hgap.le
    rw [div_mul_cancel₀ 2 hgap.ne'] at this; linarith
  let Δ (n : ℕ) (k : Fin (2 ^ n)) (ω : Ω) : ℝ :=
    |X (TauCeti.dyadicPoint hst.le n ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) ω -
      X (TauCeti.dyadicPoint hst.le n ⟨k.1, Nat.lt_succ_of_lt k.2⟩) ω| *
      (2 : ℝ) ^ ((n : ℝ) * α)
  have hΔ_meas (n : ℕ) (k : Fin (2 ^ n)) : Measurable (Δ n k) :=
    (continuous_abs.measurable.comp ((hX_meas _).sub (hX_meas _))).mul_const _
  let S_enn (ω : Ω) : ℝ≥0∞ := ∑' (n : ℕ), ∑ k : Fin (2 ^ n), ENNReal.ofReal (Δ n k ω ^ q)
  have hS_meas : Measurable S_enn := Measurable.tsum fun n ↦
    Finset.measurable_sum _ fun k _ ↦ ENNReal.measurable_ofReal.comp ((hΔ_meas n k).pow_const q)
  have hS_lt_top : ∫⁻ ω, S_enn ω ∂P < ∞ := by
    have htsum : ∫⁻ ω, S_enn ω ∂P =
        ∑' n : ℕ, ∑ k : Fin (2 ^ n), ∫⁻ ω, ENNReal.ofReal (Δ n k ω ^ q) ∂P := by
      dsimp only [S_enn]
      have hterm_m (n : ℕ) : AEMeasurable (fun ω ↦ ∑ k : Fin (2 ^ n), ENNReal.ofReal (Δ n k ω ^ q))
          P := (Finset.measurable_sum _ fun k _ ↦
        ENNReal.measurable_ofReal.comp ((hΔ_meas n k).pow_const q)).aemeasurable
      rw [lintegral_tsum hterm_m]
      refine tsum_congr fun n ↦ ?_
      have hm_k (k : Fin (2 ^ n)) : Measurable (fun ω ↦ ENNReal.ofReal (Δ n k ω ^ q)) :=
        ENNReal.measurable_ofReal.comp ((hΔ_meas n k).pow_const q)
      exact lintegral_finsetSum Finset.univ fun k _ ↦ hm_k k
    rw [htsum]
    have hterm (n : ℕ) (k : Fin (2 ^ n)) :
        ∫⁻ ω, ENNReal.ofReal (Δ n k ω ^ q) ∂P ≤
          ENNReal.ofReal (stdGaussianAbsMoment q * M ^ (q / 2) * (t - s) ^ (q * H)) *
            ENNReal.ofReal ((2⁻¹ : ℝ) ^ ((n : ℝ) * (q * (H - α)))) := by
      let r₁ := TauCeti.dyadicPoint hst.le n ⟨k.1, Nat.lt_succ_of_lt k.2⟩
      let r₂ := TauCeti.dyadicPoint hst.le n ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
      have hG : HasGaussianLaw (X r₂.1 - X r₁.1) P := hX_gp.hasGaussianLaw_sub
      have hm0 : ∫ ω, (X r₂.1 - X r₁.1) ω ∂P = 0 := by
        change ∫ ω, (X r₂.1 ω - X r₁.1 ω) ∂P = 0
        rw [integral_sub (hX_gp.hasGaussianLaw_eval _).integrable
          (hX_gp.hasGaussianLaw_eval _).integrable, hX_mean, hX_mean, sub_self]
      have hlaw : HasLaw (X r₂.1 - X r₁.1) (gaussianReal 0 (Var[X r₂.1 - X r₁.1; P]).toNNReal) P :=
        ⟨hG.aemeasurable, by rw [hG.map_eq_gaussianReal, hm0]⟩
      have hpull : (fun ω ↦ ENNReal.ofReal (Δ n k ω ^ q)) =
          fun ω ↦ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * α * q)) *
            ENNReal.ofReal (|(X r₂.1 - X r₁.1) ω| ^ q) := funext fun ω ↦ by
        simp only [Δ, Pi.sub_apply]
        rw [Real.mul_rpow (abs_nonneg _) (by positivity), ← Real.rpow_mul zero_le_two,
          ENNReal.ofReal_mul (by positivity), mul_comm]
      have hmeas_q : Measurable (fun ω ↦ ENNReal.ofReal (|(X r₂.1 - X r₁.1) ω| ^ q)) :=
        ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp ((hX_meas r₂.1).sub (hX_meas r₁.1))).pow_const q)
      have hstd_nn : 0 ≤ stdGaussianAbsMoment q := stdGaussianAbsMoment_nonneg q
      rw [hpull, lintegral_const_mul _ hmeas_q, lintegral_gaussian_abs_rpow hlaw hq_pos,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hstd_nn (by positivity)) (by positivity))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hdiff : |(r₂ : ℝ) - (r₁ : ℝ)| = (2⁻¹ : ℝ) ^ n * (t - s) := by
        rw [TauCeti.coe_dyadicPoint, TauCeti.coe_dyadicPoint]
        have hsub : (s + ((k.1 + 1 : ℕ) : ℝ) * ((t - s) / (2 : ℝ) ^ n)) -
            (s + (k.1 : ℝ) * ((t - s) / (2 : ℝ) ^ n)) = (2⁻¹ : ℝ) ^ n * (t - s) := by
          push_cast; rw [inv_pow]; ring
        change |s + ((k.1 + 1 : ℕ) : ℝ) * ((t - s) / (2 : ℝ) ^ n) -
            (s + (k.1 : ℝ) * ((t - s) / (2 : ℝ) ^ n))| = _
        rw [hsub, abs_of_pos (mul_pos (by positivity) (sub_pos.mpr hst))]
      have hv_le : ((Var[X r₂.1 - X r₁.1; P]).toNNReal : ℝ) ≤
          M * ((2⁻¹ : ℝ) ^ n * (t - s)) ^ (2 * H) := by
        rw [Real.coe_toNNReal _ (variance_nonneg _ _), ← hdiff]
        exact hX_var r₁.1 r₁.2 r₂.1 r₂.2
      have hpow_le : ((Var[X r₂.1 - X r₁.1; P]).toNNReal : ℝ) ^ (q / 2) ≤
          M ^ (q / 2) * (t - s) ^ (q * H) * (2⁻¹ : ℝ) ^ ((n : ℝ) * (q * H)) := by
        refine (Real.rpow_le_rpow (NNReal.coe_nonneg _) hv_le (by positivity)).trans_eq ?_
        rw [Real.mul_rpow hM (by positivity), Real.mul_rpow (by positivity) (sub_nonneg.mpr hst.le),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (sub_nonneg.mpr hst.le),
          ← Real.rpow_natCast (2⁻¹ : ℝ) n, ← Real.rpow_mul (by positivity)]
        rw [show 2 * H * (q / 2) = q * H by ring]; ring
      calc (2 : ℝ) ^ ((n : ℝ) * α * q) *
            (stdGaussianAbsMoment q * ((Var[X r₂.1 - X r₁.1; P]).toNNReal : ℝ) ^ (q / 2))
          ≤ (2 : ℝ) ^ ((n : ℝ) * α * q) *
            (stdGaussianAbsMoment q * (M ^ (q / 2) * (t - s) ^ (q * H) *
              (2⁻¹ : ℝ) ^ ((n : ℝ) * (q * H)))) := by gcongr
        _ = stdGaussianAbsMoment q * M ^ (q / 2) * (t - s) ^ (q * H) *
            ((2 : ℝ) ^ ((n : ℝ) * α * q) * (2⁻¹ : ℝ) ^ ((n : ℝ) * (q * H))) := by ring
        _ = stdGaussianAbsMoment q * M ^ (q / 2) * (t - s) ^ (q * H) *
            (2⁻¹ : ℝ) ^ ((n : ℝ) * (q * (H - α))) := by
            congr 1
            have h2inv : (2 : ℝ) ^ ((n : ℝ) * α * q) = (2⁻¹ : ℝ) ^ (-((n : ℝ) * α * q)) := by
              rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
            rw [h2inv, ← Real.rpow_add (by norm_num)]
            congr 1; ring
    set A := ENNReal.ofReal (stdGaussianAbsMoment q * M ^ (q / 2) * (t - s) ^ (q * H))
    set ρ := ENNReal.ofReal ((2⁻¹ : ℝ) ^ (q * (H - α) - 1))
    have hρ_lt1 : ρ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
        (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hq_gap))
    have hlevel (n : ℕ) :
        (∑ k : Fin (2 ^ n), ∫⁻ ω, ENNReal.ofReal (Δ n k ω ^ q) ∂P) ≤ A * ρ ^ n := by
      refine (Finset.sum_le_sum fun k _ ↦ hterm n k).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2n : ((2 ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
      have hρn : ρ ^ n = ENNReal.ofReal ((2 : ℝ) ^ n * (2⁻¹ : ℝ) ^ ((n : ℝ) * (q * (H - α)))) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast _ n,
          ← Real.rpow_mul (by norm_num)]
        congr 1
        rw [show (2 : ℝ) ^ n = (2⁻¹ : ℝ) ^ (-(n : ℝ)) by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow, inv_inv],
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      rw [h2n, hρn, mul_comm (ENNReal.ofReal ((2 : ℝ) ^ n)) _, mul_assoc,
        ← ENNReal.ofReal_mul (by positivity), mul_comm ((2⁻¹ : ℝ) ^ _)]
    have h1 : (∑' n : ℕ, ∑ k : Fin (2 ^ n), ∫⁻ ω, ENNReal.ofReal (Δ n k ω ^ q) ∂P) ≤
        ∑' n : ℕ, A * ρ ^ n := tsum_le_tsum hlevel
    exact h1.trans_lt (by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_geometric_lt_top.mpr hρ_lt1))
  have hS_ae_fin : ∀ᵐ ω ∂P, S_enn ω ≠ ∞ :=
    (ae_lt_top' hS_meas.aemeasurable hS_lt_top.ne).mono fun _ h ↦ h.ne
  let K : ℝ := 2 * (2 : ℝ) ^ α / (1 - (2 : ℝ) ^ (-α)) * (t - s) ^ (-α)
  have hK_pos : 0 < K := by
    have h1 : 0 < 1 - (2 : ℝ) ^ (-α) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα0))
    have h2 : 0 < t - s := sub_pos.mpr hst
    positivity
  let C₀ (ω : Ω) : ℝ := (S_enn ω).toReal ^ (1 / q)
  have hC₀_nn (ω : Ω) : 0 ≤ C₀ ω := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hquot_ae : ∀ᵐ ω ∂P, ∀ r ∈ Icc s t, ∀ u ∈ Icc s t, r < u →
      |X u ω - X r ω| / (u - r) ^ α ≤ K * C₀ ω := by
    filter_upwards [hS_ae_fin] with ω hfin
    have hadj : ∀ n : ℕ, 0 ≤ n → ∀ (k : ℕ) (hk : k < 2 ^ n),
        dist (X (TauCeti.dyadicPoint hst.le n ⟨k + 1, Nat.succ_lt_succ hk⟩).1 ω)
          (X (TauCeti.dyadicPoint hst.le n ⟨k, Nat.lt_succ_of_lt hk⟩).1 ω) ≤
          C₀ ω * (2⁻¹ : ℝ) ^ ((n : ℝ) * α) := fun n _ k hk ↦ by
      have hsum_le : ENNReal.ofReal (Δ n ⟨k, hk⟩ ω ^ q) ≤
          ∑ j : Fin (2 ^ n), ENNReal.ofReal (Δ n j ω ^ q) :=
        Finset.single_le_sum (f := fun j : Fin (2 ^ n) ↦ ENNReal.ofReal (Δ n j ω ^ q))
          (fun _ _ ↦ zero_le) (Finset.mem_univ (⟨k, hk⟩ : Fin (2 ^ n)))
      have hterm_le : ENNReal.ofReal (Δ n ⟨k, hk⟩ ω ^ q) ≤ S_enn ω :=
        hsum_le.trans (le_tsum (fun m ↦ ∑ j : Fin (2 ^ m), ENNReal.ofReal (Δ m j ω ^ q)) n)
      have hreal_le : Δ n ⟨k, hk⟩ ω ^ q ≤ (S_enn ω).toReal := by
        have := ENNReal.toReal_mono hfin hterm_le
        rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) _)]
          at this
      have hΔ_le : Δ n ⟨k, hk⟩ ω ≤ C₀ ω := by
        have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (mul_nonneg (abs_nonneg _)
          (by positivity)) _) hreal_le (by positivity : (0 : ℝ) ≤ 1 / q)
        rwa [← Real.rpow_mul (mul_nonneg (abs_nonneg _) (by positivity)),
          mul_one_div_cancel hq_pos.ne', Real.rpow_one] at h1
      rw [Real.dist_eq]
      have hpow : (2 : ℝ) ^ ((n : ℝ) * α) * (2⁻¹ : ℝ) ^ ((n : ℝ) * α) = 1 := by
        rw [← Real.mul_rpow zero_le_two (by norm_num), mul_inv_cancel₀ two_ne_zero, Real.one_rpow]
      calc |X (TauCeti.dyadicPoint hst.le n ⟨k + 1, Nat.succ_lt_succ hk⟩).1 ω -
              X (TauCeti.dyadicPoint hst.le n ⟨k, Nat.lt_succ_of_lt hk⟩).1 ω|
          = Δ n ⟨k, hk⟩ ω * (2⁻¹ : ℝ) ^ ((n : ℝ) * α) := by
            dsimp only [Δ]; rw [mul_assoc, hpow, mul_one]
        _ ≤ C₀ ω * (2⁻¹ : ℝ) ^ ((n : ℝ) * α) :=
            mul_le_mul_of_nonneg_right hΔ_le (by positivity)
    intro r hr u hu hru
    refine holder_quot_le_of_dyadic hst (hX_cont ω).continuousOn (fun p₁ p₂ hp₁ hp₂ hp₁₂ ↦ ?_)
      hr hu hru
    have hdist_le : dist p₁ p₂ ≤ (2⁻¹ : ℝ) ^ (0 : ℕ) * (t - s) := by
      rw [pow_zero, one_mul, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hp₁₂)]
      linarith [p₁.2.1, p₂.2.2]
    have hchain := dist_le_of_dyadicPoint_bound_short (f := fun x : Icc s t ↦ X x.1 ω)
      (γ := α.toNNReal) (n₀ := 0) hst (hC₀_nn ω) (Real.toNNReal_pos.mpr hα0)
      (by simpa [Real.coe_toNNReal α hα0.le] using hadj) hp₁ hp₂ hdist_le
    rw [Real.coe_toNNReal α hα0.le, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
      abs_sub_comm (X p₁.1 ω), abs_sub_comm (p₁ : ℝ), abs_of_pos (sub_pos.mpr hp₁₂)] at hchain
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (sub_pos.mpr hp₁₂) α)]
    exact hchain.trans_eq (by dsimp only [K]; ring)
  have hC₀_mem : MemLp (fun ω ↦ K * C₀ ω) (ENNReal.ofReal q) P := by
    have hC₀_meas : Measurable C₀ := (hS_meas.ennreal_toReal).pow_const (1 / q)
    have hC₀_lt : eLpNorm C₀ (ENNReal.ofReal q) P < ∞ := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
        ENNReal.ofReal_ne_top hC₀_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hq_pos.le]
      have hlint : ∫⁻ ω, ‖C₀ ω‖ₑ ^ q ∂P ≤ ∫⁻ ω, S_enn ω ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hS_ae_fin] with ω hfin
        rw [Real.eNorm_eq_ofReal (hC₀_nn ω), ENNReal.ofReal_rpow_of_nonneg (hC₀_nn ω) hq_pos.le]
        dsimp only [C₀]
        rw [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hq_pos.ne', Real.rpow_one,
          ENNReal.ofReal_toReal hfin]
      exact (ENNReal.rpow_le_rpow hlint (by positivity)).trans_lt
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hS_lt_top.ne)
    exact (memLp_iff.mpr hC₀_lt).const_mul K
  let D := dyadicGridSet s t
  have : Countable D := (countable_dyadicGridSet hst.le).to_subtype
  let G (ω : Ω) : ℝ := ⨆ (p : D) (q : D),
    if (p.1 : ℝ) < (q.1 : ℝ) then |X q.1 ω - X p.1 ω| / ((q.1 : ℝ) - (p.1 : ℝ)) ^ α else 0
  have hG_meas : Measurable G := Measurable.iSup fun p ↦ Measurable.iSup fun q ↦ by
    split_ifs
    · exact (continuous_abs.measurable.comp ((hX_meas q.1).sub (hX_meas p.1))).div_const _
    · exact measurable_const
  have hae_eq : (fun ω ↦ holderSeminorm α s t (X · ω)) =ᵐ[P] G := by
    filter_upwards [hquot_ae] with ω hω
    exact holderSeminorm_eq_dyadic_iSup_of_bdd hst (hX_cont ω).continuousOn hω
  have hmem_q : MemLp (fun ω ↦ holderSeminorm α s t (X · ω)) (ENNReal.ofReal q) P := by
    refine hC₀_mem.mono' (hG_meas.aestronglyMeasurable.congr hae_eq.symm) ?_
    filter_upwards [hquot_ae] with ω hω
    rw [Real.norm_of_nonneg (holderSeminorm_nonneg hst.le (X · ω) ⟨K * C₀ ω, hω⟩)]
    exact holderSeminorm_le_of_bound (mul_nonneg hK_pos.le (hC₀_nn ω)) hω
  exact hmem_q.mono_exponent (ENNReal.ofReal_le_ofReal hq_gep)

private lemma hasGaussianLaw_continuousMap_of_isGaussianProcess {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {s t : ℝ}
    {X : ℝ → Ω → ℝ} (hX_gp : IsGaussianProcess X P) (hX_mean : ∀ r, ∫ ω, X r ω ∂P = 0)
    (hX_cont : ∀ ω, Continuous (X · ω)) (hX_meas : ∀ r, Measurable (X r)) :
    let Φ : Ω → C(Icc s t, ℝ) := fun ω ↦ ⟨fun r ↦ X r.1 ω, (hX_cont ω).comp continuous_subtype_val⟩
    Measurable Φ ∧ ((P.map Φ).prod (P.map Φ)).map (ContinuousLinearMap.rotation (-(Real.pi / 4))) =
      (P.map Φ).prod (P.map Φ) := by
  intro Φ
  have hΦ_meas : Measurable Φ := ContinuousMap.measurable_iff_eval.mpr fun r ↦ hX_meas r.1
  refine ⟨hΦ_meas, ?_⟩
  let μ : Measure C(Icc s t, ℝ) := P.map Φ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  let θ : ℝ := -(Real.pi / 4)
  let ι_eval : C(Icc s t, ℝ) × C(Icc s t, ℝ) → (Icc s t ⊕ Icc s t → ℝ) :=
    fun p x ↦ Sum.elim (fun r ↦ p.1 r) (fun r ↦ p.2 r) x
  have hι_meas : Measurable ι_eval := measurable_pi_iff.mpr fun x ↦ by
    rcases x with r | r
    · exact (ContinuousMap.measurable_eval r).comp measurable_fst
    · exact (ContinuousMap.measurable_eval r).comp measurable_snd
  have hι_comap : MeasurableSpace.comap ι_eval inferInstance =
      (inferInstance : MeasurableSpace (C(Icc s t, ℝ) × C(Icc s t, ℝ))) := by
    apply le_antisymm hι_meas.comap_le
    rw [Prod.instMeasurableSpace, ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine sup_le ?_ ?_
    · rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun r ↦ ?_
      rw [MeasurableSpace.comap_comp]
      have h1 : ((fun b : C(Icc s t, ℝ) ↦ b r) ∘ Prod.fst) = (fun g ↦ g (Sum.inl r)) ∘ ι_eval := rfl
      rw [h1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply (Sum.inl r)).comap_le
    · rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun r ↦ ?_
      rw [MeasurableSpace.comap_comp]
      have h1 : ((fun b : C(Icc s t, ℝ) ↦ b r) ∘ Prod.snd) = (fun g ↦ g (Sum.inr r)) ∘ ι_eval := rfl
      rw [h1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply (Sum.inr r)).comap_le
  have hmap_eq : ((μ.prod μ).map (ContinuousLinearMap.rotation θ)).map ι_eval =
      (μ.prod μ).map ι_eval := by
    have h1 : ((μ.prod μ).map (ContinuousLinearMap.rotation θ)).map ι_eval =
        (P.prod P).map
          (fun ω : Ω × Ω ↦ ι_eval (ContinuousLinearMap.rotation θ (Φ ω.1, Φ ω.2))) := by
      rw [Measure.map_map hι_meas (ContinuousLinearMap.rotation θ).continuous.measurable]
      have hprod : μ.prod μ = (P.prod P).map (Prod.map Φ Φ) :=
        Measure.map_prod_map P P hΦ_meas hΦ_meas
      rw [hprod,
        Measure.map_map (hι_meas.comp (ContinuousLinearMap.rotation θ).continuous.measurable)
        (hΦ_meas.prodMap hΦ_meas)]
      rfl
    have h2 : (μ.prod μ).map ι_eval =
        (P.prod P).map (fun ω : Ω × Ω ↦ ι_eval (Φ ω.1, Φ ω.2)) := by
      have hprod : μ.prod μ = (P.prod P).map (Prod.map Φ Φ) :=
        Measure.map_prod_map P P hΦ_meas hΦ_meas
      rw [hprod, Measure.map_map hι_meas (hΦ_meas.prodMap hΦ_meas)]
      rfl
    rw [h1, h2]
    let Z₁ : (Icc s t ⊕ Icc s t) → Ω × Ω → ℝ := fun x ω ↦
      ι_eval (ContinuousLinearMap.rotation θ (Φ ω.1, Φ ω.2)) x
    let Z₂ : (Icc s t ⊕ Icc s t) → Ω × Ω → ℝ := fun x ω ↦ ι_eval (Φ ω.1, Φ ω.2) x
    have hZ₂_gp : IsGaussianProcess Z₂ (P.prod P) := by
      have hgp1 : IsGaussianProcess (fun (r : Icc s t) (ω : Ω × Ω) ↦ X r.1 ω.1) (P.prod P) := by
        refine ⟨fun I ↦ ?_⟩
        let J : Finset ℝ := I.image Subtype.val
        have hJm : Measurable (fun ω ↦ J.restrict (X · ω)) :=
          measurable_pi_iff.mpr fun (x : J) ↦ hX_meas x.1
        have hcomp : HasGaussianLaw (fun (ω : Ω × Ω) ↦ J.restrict (fun x ↦ X x ω.1)) (P.prod P) :=
          { aemeasurable := (hJm.comp measurable_fst).aemeasurable
            isGaussian_map := by
              have hEq : (P.prod P).map (fun ω : Ω × Ω ↦ J.restrict (fun x ↦ X x ω.1)) =
                  P.map (fun ω ↦ J.restrict (X · ω)) := by
                change (P.prod P).map ((fun ω ↦ J.restrict (X · ω)) ∘ Prod.fst) = _
                rw [← Measure.map_map hJm measurable_fst, Measure.map_fst_prod, measure_univ,
                  one_smul]
              rw [hEq]
              exact (hX_gp.hasGaussianLaw J).isGaussian_map }
        let L₁ : (J → ℝ) →L[ℝ] (I → ℝ) :=
          { toFun := fun f (r : I) ↦ f ⟨r.1.1, Finset.mem_image_of_mem _ r.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            cont := continuous_pi fun r ↦ continuous_apply _ }
        exact hcomp.map L₁
      have hgp2 : IsGaussianProcess (fun (r : Icc s t) (ω : Ω × Ω) ↦ X r.1 ω.2) (P.prod P) := by
        refine ⟨fun I ↦ ?_⟩
        let J : Finset ℝ := I.image Subtype.val
        have hJm : Measurable (fun ω ↦ J.restrict (X · ω)) :=
          measurable_pi_iff.mpr fun (x : J) ↦ hX_meas x.1
        have hcomp : HasGaussianLaw (fun (ω : Ω × Ω) ↦ J.restrict (fun x ↦ X x ω.2)) (P.prod P) :=
          { aemeasurable := (hJm.comp measurable_snd).aemeasurable
            isGaussian_map := by
              have hEq : (P.prod P).map (fun ω : Ω × Ω ↦ J.restrict (fun x ↦ X x ω.2)) =
                  P.map (fun ω ↦ J.restrict (X · ω)) := by
                change (P.prod P).map ((fun ω ↦ J.restrict (X · ω)) ∘ Prod.snd) = _
                rw [← Measure.map_map hJm measurable_snd, Measure.map_snd_prod, measure_univ,
                  one_smul]
              rw [hEq]
              exact (hX_gp.hasGaussianLaw J).isGaussian_map }
        let L₂ : (J → ℝ) →L[ℝ] (I → ℝ) :=
          { toFun := fun f (r : I) ↦ f ⟨r.1.1, Finset.mem_image_of_mem _ r.2⟩
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            cont := continuous_pi fun r ↦ continuous_apply _ }
        exact hcomp.map L₂
      refine ⟨fun I ↦ ?_⟩
      classical
      let I₁ : Finset (Icc s t) := I.preimage Sum.inl (fun _ _ _ _ h ↦ Sum.inl.inj h)
      let I₂ : Finset (Icc s t) := I.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
      have hind : IndepFun (fun (ω : Ω × Ω) ↦ I₁.restrict (fun r ↦ X r.1 ω.1))
          (fun (ω : Ω × Ω) ↦ I₂.restrict (fun r ↦ X r.1 ω.2)) (P.prod P) :=
        indepFun_prod (measurable_pi_iff.mpr fun (r : I₁) ↦ hX_meas r.1.1)
          (measurable_pi_iff.mpr fun (r : I₂) ↦ hX_meas r.1.1)
      have hpair := IndepFun.hasGaussianLaw (hgp1.hasGaussianLaw I₁) (hgp2.hasGaussianLaw I₂) hind
      let L : (I₁ → ℝ) × (I₂ → ℝ) →L[ℝ] (I → ℝ) :=
        { toFun := fun p x ↦ match hx : x.1 with
            | Sum.inl r => p.1 ⟨r, Finset.mem_preimage.mpr (hx ▸ x.2)⟩
            | Sum.inr r => p.2 ⟨r, Finset.mem_preimage.mpr (hx ▸ x.2)⟩
          map_add' := fun a b ↦ by ext ⟨x, hx⟩; cases x <;> rfl
          map_smul' := fun c a ↦ by ext ⟨x, hx⟩; cases x <;> rfl
          cont := continuous_pi fun ⟨x, hx⟩ ↦ by cases x <;> fun_prop }
      have hEq : (fun ω ↦ I.restrict (Z₂ · ω)) =
          L ∘ fun ω ↦ (I₁.restrict (fun r ↦ X r.1 ω.1), I₂.restrict (fun r ↦ X r.1 ω.2)) := by
        ext ω ⟨x, hx⟩; cases x <;> rfl
      rw [hEq]
      exact hpair.map L
    have hZ₁_gp : IsGaussianProcess Z₁ (P.prod P) := by
      refine hZ₂_gp.of_isGaussianProcess fun x ↦ ?_
      classical
      rcases x with r | r
      · refine ⟨{Sum.inl r, Sum.inr r},
          { toFun := fun f ↦ Real.cos θ * f ⟨Sum.inl r, by simp⟩ +
              Real.sin θ * f ⟨Sum.inr r, by simp⟩
            map_add' := fun a b ↦ by simp; ring
            map_smul' := fun c a ↦ by simp; ring }, fun ω ↦ ?_⟩
        simp [Z₁, Z₂, ι_eval, ContinuousLinearMap.rotation_apply, Φ]
      · refine ⟨{Sum.inl r, Sum.inr r},
          { toFun := fun f ↦ -(Real.sin θ * f ⟨Sum.inl r, by simp⟩) +
              Real.cos θ * f ⟨Sum.inr r, by simp⟩
            map_add' := fun a b ↦ by simp; ring
            map_smul' := fun c a ↦ by simp; ring }, fun ω ↦ ?_⟩
        simp [Z₁, Z₂, ι_eval, ContinuousLinearMap.rotation_apply, Φ]
    have hZ₂_meas (x : Icc s t ⊕ Icc s t) : Measurable (Z₂ x) := by
      rcases x with r | r
      · exact (hX_meas r.1).comp measurable_fst
      · exact (hX_meas r.1).comp measurable_snd
    have hZ₁_meas (x : Icc s t ⊕ Icc s t) : Measurable (Z₁ x) := by
      rcases x with r | r
      · exact ((hZ₂_meas (Sum.inl r)).const_mul _).add ((hZ₂_meas (Sum.inr r)).const_mul _)
      · have hEq : Z₁ (Sum.inr r) =
            fun ω ↦ (-Real.sin θ) * Z₂ (Sum.inl r) ω + Real.cos θ * Z₂ (Sum.inr r) ω :=
          funext fun ω ↦ by simp [Z₁, Z₂, ι_eval, ContinuousLinearMap.rotation_apply, Φ]
        rw [hEq]
        exact ((hZ₂_meas (Sum.inl r)).const_mul _).add ((hZ₂_meas (Sum.inr r)).const_mul _)
    have hZ₂_mean (x : Icc s t ⊕ Icc s t) : ∫ ω, Z₂ x ω ∂(P.prod P) = 0 := by
      rcases x with r | r
      · change ∫ ω : Ω × Ω, X r.1 (Prod.fst ω) ∂(P.prod P) = 0
        rw [← integral_map measurable_fst.aemeasurable (hX_meas r.1).aestronglyMeasurable,
          Measure.map_fst_prod, measure_univ, one_smul, hX_mean]
      · change ∫ ω : Ω × Ω, X r.1 (Prod.snd ω) ∂(P.prod P) = 0
        rw [← integral_map measurable_snd.aemeasurable (hX_meas r.1).aestronglyMeasurable,
          Measure.map_snd_prod, measure_univ, one_smul, hX_mean]
    have hZ₁_mean (x : Icc s t ⊕ Icc s t) : ∫ ω, Z₁ x ω ∂(P.prod P) = 0 := by
      rcases x with r | r
      · have h1 : Z₁ (Sum.inl r) = fun ω ↦ Real.cos θ * Z₂ (Sum.inl r) ω +
            Real.sin θ * Z₂ (Sum.inr r) ω := funext fun ω ↦ by
          simp [Z₁, Z₂, ι_eval, ContinuousLinearMap.rotation_apply, Φ]
        rw [h1, integral_add ((hZ₂_gp.hasGaussianLaw_eval _).integrable.const_mul _)
          ((hZ₂_gp.hasGaussianLaw_eval _).integrable.const_mul _),
          integral_const_mul, integral_const_mul, hZ₂_mean, hZ₂_mean]; ring
      · have h1 : Z₁ (Sum.inr r) = fun ω ↦ (-Real.sin θ) * Z₂ (Sum.inl r) ω +
            Real.cos θ * Z₂ (Sum.inr r) ω := funext fun ω ↦ by
          simp [Z₁, Z₂, ι_eval, ContinuousLinearMap.rotation_apply, Φ]
        rw [h1, integral_add ((hZ₂_gp.hasGaussianLaw_eval _).integrable.const_mul _)
          ((hZ₂_gp.hasGaussianLaw_eval _).integrable.const_mul _),
          integral_const_mul, integral_const_mul, hZ₂_mean, hZ₂_mean]; ring
    have hZ₂_cov (x y : Icc s t ⊕ Icc s t) :
        cov[Z₂ x, Z₂ y; P.prod P] = match x, y with
          | Sum.inl r₁, Sum.inl r₂ => cov[X r₁.1, X r₂.1; P]
          | Sum.inr r₁, Sum.inr r₂ => cov[X r₁.1, X r₂.1; P]
          | _, _ => 0 := by
      rcases x with r₁ | r₁ <;> rcases y with r₂ | r₂
      · change cov[X r₁.1 ∘ Prod.fst, X r₂.1 ∘ Prod.fst; P.prod P] = cov[X r₁.1, X r₂.1; P]
        rw [← covariance_map (hX_meas r₁.1).aestronglyMeasurable (hX_meas r₂.1).aestronglyMeasurable
          measurable_fst.aemeasurable, Measure.map_fst_prod, measure_univ, one_smul]
      · exact (indepFun_prod (hX_meas r₁.1) (hX_meas r₂.1)).covariance_eq_zero
          (hZ₂_gp.hasGaussianLaw_eval (Sum.inl r₁)).memLp_two
          (hZ₂_gp.hasGaussianLaw_eval (Sum.inr r₂)).memLp_two
      · rw [covariance_comm]
        exact (indepFun_prod (hX_meas r₂.1) (hX_meas r₁.1)).covariance_eq_zero
          (hZ₂_gp.hasGaussianLaw_eval (Sum.inl r₂)).memLp_two
          (hZ₂_gp.hasGaussianLaw_eval (Sum.inr r₁)).memLp_two
      · change cov[X r₁.1 ∘ Prod.snd, X r₂.1 ∘ Prod.snd; P.prod P] = cov[X r₁.1, X r₂.1; P]
        rw [← covariance_map (hX_meas r₁.1).aestronglyMeasurable (hX_meas r₂.1).aestronglyMeasurable
          measurable_snd.aemeasurable, Measure.map_snd_prod, measure_univ, one_smul]
    have hZ₁_cov (x y : Icc s t ⊕ Icc s t) :
        cov[Z₁ x, Z₁ y; P.prod P] = cov[Z₂ x, Z₂ y; P.prod P] := by
      have htrig := Real.cos_sq_add_sin_sq θ
      have hm (z : Icc s t ⊕ Icc s t) := (hZ₂_gp.hasGaussianLaw_eval z).memLp_two
      have hlin1 (r : Icc s t) : Z₁ (Sum.inl r) =
          (fun ω ↦ Real.cos θ * Z₂ (Sum.inl r) ω) + (fun ω ↦ Real.sin θ * Z₂ (Sum.inr r) ω) :=
        funext fun ω ↦ by simp [Z₁, Z₂, ι_eval, ContinuousLinearMap.rotation_apply, Φ]
      have hlin2 (r : Icc s t) : Z₁ (Sum.inr r) =
          (fun ω ↦ (-Real.sin θ) * Z₂ (Sum.inl r) ω) + (fun ω ↦ Real.cos θ * Z₂ (Sum.inr r) ω) :=
        funext fun ω ↦ by simp [Z₁, Z₂, ι_eval, ContinuousLinearMap.rotation_apply, Φ]
      rcases x with r₁ | r₁ <;> rcases y with r₂ | r₂
      · rw [hlin1 r₁, hlin1 r₂, covariance_add_left ((hm _).const_mul _) ((hm _).const_mul _)
          (((hm _).const_mul _).add ((hm _).const_mul _)),
          covariance_add_right ((hm _).const_mul _) ((hm _).const_mul _) ((hm _).const_mul _),
          covariance_add_right ((hm _).const_mul _) ((hm _).const_mul _) ((hm _).const_mul _)]
        simp only [covariance_const_mul_left, covariance_const_mul_right, hZ₂_cov]
        calc Real.cos θ * (Real.cos θ * cov[X r₁.1, X r₂.1; P]) + Real.sin θ * (Real.cos θ * 0) +
              (Real.cos θ * (Real.sin θ * 0) + Real.sin θ * (Real.sin θ * cov[X r₁.1, X r₂.1; P]))
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * cov[X r₁.1, X r₂.1; P] := by ring
          _ = cov[X r₁.1, X r₂.1; P] := by rw [htrig, one_mul]
      · rw [hlin1 r₁, hlin2 r₂, covariance_add_left ((hm _).const_mul _) ((hm _).const_mul _)
          (((hm _).const_mul _).add ((hm _).const_mul _)),
          covariance_add_right ((hm _).const_mul _) ((hm _).const_mul _) ((hm _).const_mul _),
          covariance_add_right ((hm _).const_mul _) ((hm _).const_mul _) ((hm _).const_mul _)]
        simp only [covariance_const_mul_left, covariance_const_mul_right, hZ₂_cov]; ring
      · rw [hlin2 r₁, hlin1 r₂, covariance_add_left ((hm _).const_mul _) ((hm _).const_mul _)
          (((hm _).const_mul _).add ((hm _).const_mul _)),
          covariance_add_right ((hm _).const_mul _) ((hm _).const_mul _) ((hm _).const_mul _),
          covariance_add_right ((hm _).const_mul _) ((hm _).const_mul _) ((hm _).const_mul _)]
        simp only [covariance_const_mul_left, covariance_const_mul_right, hZ₂_cov]; ring
      · rw [hlin2 r₁, hlin2 r₂, covariance_add_left ((hm _).const_mul _) ((hm _).const_mul _)
          (((hm _).const_mul _).add ((hm _).const_mul _)),
          covariance_add_right ((hm _).const_mul _) ((hm _).const_mul _) ((hm _).const_mul _),
          covariance_add_right ((hm _).const_mul _) ((hm _).const_mul _) ((hm _).const_mul _)]
        simp only [covariance_const_mul_left, covariance_const_mul_right, hZ₂_cov]
        calc -Real.sin θ * (-Real.sin θ * cov[X r₁.1, X r₂.1; P]) +
              Real.cos θ * (-Real.sin θ * 0) +
              (-Real.sin θ * (Real.cos θ * 0) + Real.cos θ * (Real.cos θ * cov[X r₁.1, X r₂.1; P]))
            = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * cov[X r₁.1, X r₂.1; P] := by ring
          _ = cov[X r₁.1, X r₂.1; P] := by rw [htrig, one_mul]
    obtain ⟨_, hEq2⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hZ₂_meas hZ₂_gp hZ₂_mean
      (fun _ _ ↦ rfl)
    obtain ⟨_, hEq1⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hZ₁_meas hZ₁_gp hZ₁_mean
      hZ₁_cov
    exact hEq1.trans hEq2.symm
  ext S hS
  have hS' : MeasurableSet[MeasurableSpace.comap ι_eval inferInstance] S := hι_comap ▸ hS
  obtain ⟨T, hT, rfl⟩ := hS'
  have h1 := congrArg (fun ν : Measure (Icc s t ⊕ Icc s t → ℝ) ↦ ν T) hmap_eq
  rwa [Measure.map_apply hι_meas hT, Measure.map_apply hι_meas hT] at h1

/-- **Fernique exponential-square tail for the sup-norm of a continuous centered Gaussian process**
on a compact interval `[s, t]` (`s ≤ t`): there exists `c > 0` such that
`ω ↦ Real.exp (c * (⨆ r ∈ Icc s t, |X r ω|) ^ 2)` is `P`-integrable. -/
theorem exists_integrable_exp_sq_sup_of_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {s t : ℝ} (hst : s ≤ t)
    {X : ℝ → Ω → ℝ} (hX_gp : IsGaussianProcess X P) (hX_mean : ∀ r, ∫ ω, X r ω ∂P = 0)
    (hX_cont : ∀ ω, Continuous (X · ω)) (hX_meas : ∀ r, Measurable (X r)) :
    ∃ c > 0, Integrable (fun ω ↦ Real.exp (c * (⨆ r ∈ Icc s t, |X r ω|) ^ 2)) P := by
  let Φ : Ω → C(Icc s t, ℝ) := fun ω ↦ ⟨fun r ↦ X r.1 ω, (hX_cont ω).comp continuous_subtype_val⟩
  have ⟨hΦ_meas, hrot⟩ := hasGaussianLaw_continuousMap_of_isGaussianProcess (s := s) (t := t)
    hX_gp hX_mean hX_cont hX_meas
  have : IsProbabilityMeasure (P.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ_meas.aemeasurable).mpr inferInstance
  obtain ⟨c, hc_pos, hint⟩ :=
    exists_integrable_exp_sq_of_map_rotation_eq_self (μ := P.map Φ) hrot
  refine ⟨c, hc_pos, ?_⟩
  have hcomp : Integrable (fun ω ↦ Real.exp (c * ‖Φ ω‖ ^ 2)) P :=
    (integrable_map_measure (by fun_prop) hΦ_meas.aemeasurable).mp hint
  refine hcomp.congr (.of_forall fun ω ↦ ?_)
  dsimp only
  have : Nonempty (Icc s t) := ⟨⟨s, ⟨le_rfl, hst⟩⟩⟩
  have hsup_eq : ‖Φ ω‖ = ⨆ r ∈ Icc s t, |X r ω| := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    have hbdd_sub : BddAbove (range fun r : Icc s t ↦ |X r.1 ω|) := by
      have hc : IsCompact ((fun r : Icc s t ↦ |X r.1 ω|) '' univ) :=
        isCompact_univ.image ((hX_cont ω).comp continuous_subtype_val).abs
      simpa only [image_univ] using hc.bddAbove
    have hbdd_real : BddAbove (range fun r : ℝ ↦ ⨆ (_ : r ∈ Icc s t), |X r ω|) := by
      obtain ⟨M, hM⟩ := hbdd_sub
      refine ⟨max M 0, ?_⟩; rintro _ ⟨r, rfl⟩; dsimp only
      by_cases hr : r ∈ Icc s t
      · rw [ciSup_pos hr]; exact (hM ⟨⟨r, hr⟩, rfl⟩).trans (le_max_left _ _)
      · rw [ciSup_neg hr]; exact Real.sSup_empty ▸ le_max_right _ _
    apply le_antisymm
    · refine ciSup_le fun r ↦ ?_
      rw [Real.norm_eq_abs]; exact le_ciSup_of_le hbdd_real r.1 (by rw [ciSup_pos r.2]; rfl)
    · refine ciSup_le fun r ↦ ?_
      by_cases hr : r ∈ Icc s t
      · rw [ciSup_pos hr]; exact le_ciSup_of_le hbdd_sub ⟨r, hr⟩ (by simp [Φ, Real.norm_eq_abs])
      · rw [ciSup_neg hr, Real.sSup_empty]
        exact (abs_nonneg (X s ω)).trans
          (le_ciSup_of_le hbdd_sub ⟨s, ⟨le_rfl, hst⟩⟩ (by simp [Φ, Real.norm_eq_abs]))
  rw [hsup_eq]

/-- **Continuous, strictly measurable, locally `γ`-Hölder modification builder on `ℝ`** for any
family of two-sided Wiener integrals `r ↦ hW.wienerIntegralReal (k r)` satisfying the increment
bound `‖k t - k s‖ ^ 2 ≤ M * |t - s| ^ (2 * H)`, preserving any a.s. path property `Good` held
by the zero path. -/
theorem exists_continuous_real_gaussian_modification {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {k : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    {W : ℝ → Ω → ℝ} (hW : IsTwoSidedBrownianReal W P)
    {H M : ℝ} (hH0 : 0 < H) (hM : 0 ≤ M)
    (hinc : ∀ s t : ℝ, ‖k t - k s‖ ^ 2 ≤ M * |t - s| ^ (2 * H))
    {Good : (ℝ → ℝ) → Prop} (hGood0 : Good (fun _ ↦ 0))
    (hGood_of_ae : ∀ X : ℝ → Ω → ℝ, (∀ r, X r =ᵐ[P] hW.wienerIntegralReal (k r)) →
      (∀ ω, Continuous (X · ω)) → ∀ᵐ ω ∂P, Good (X · ω)) :
    ∃ X : ℝ → Ω → ℝ, (∀ r, X r =ᵐ[P] hW.wienerIntegralReal (k r)) ∧
      (∀ ω, Continuous (X · ω)) ∧ (∀ r, Measurable (X r)) ∧ (∀ ω, Good (X · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H →
        ∀ a b : ℝ, a ≤ b → MemHolderOn γ (X · ω) (Icc a b)) := by
  classical
  let raw : ℝ → Ω → ℝ := fun r ω ↦ hW.wienerIntegralReal (k r) ω
  have hkolm (p : ℝ) (hp : 0 < p) (a b : ℝ) :
      IsAEKolmogorovProcess (fun r : Icc a b ↦ raw r.1) P p (p * H)
        (stdGaussianAbsMoment p * M ^ (p / 2)).toNNReal := by
    have hmeas (r : Icc a b) : Measurable (raw r.1) := (Lp.stronglyMeasurable _).measurable
    refine ⟨fun r ↦ raw r.1, IsKolmogorovProcess.mk_of_secondCountableTopology hmeas
      (fun r₁ r₂ ↦ ?_) hp (mul_pos hp hH0), fun _ ↦ EventuallyEq.rfl⟩
    have hsub_ae : (fun ω ↦ raw r₁.1 ω - raw r₂.1 ω) =ᵐ[P]
        hW.wienerIntegralReal (k r₁.1 - k r₂.1) := by
      rw [map_sub]; exact (Lp.coeFn_sub _ _).symm
    have hlaw : HasLaw (fun ω ↦ raw r₁.1 ω - raw r₂.1 ω)
        (gaussianReal 0 (‖k r₁.1 - k r₂.1‖ ^ 2).toNNReal) P :=
      (hW.hasLaw_wienerIntegralReal (k r₁.1 - k r₂.1)).congr hsub_ae
    have hl := lintegral_gaussian_abs_rpow hlaw hp
    have hed : (∫⁻ ω, edist (raw r₁.1 ω) (raw r₂.1 ω) ^ p ∂P) =
        ∫⁻ ω, ENNReal.ofReal (|raw r₁.1 ω - raw r₂.1 ω| ^ p) ∂P :=
      lintegral_congr fun ω ↦ by
        rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
    rw [hed, hl]
    have hpow : (((‖k r₁.1 - k r₂.1‖ ^ 2).toNNReal : ℝ≥0) : ℝ) ^ (p / 2) ≤
        M ^ (p / 2) * dist r₁ r₂ ^ (p * H) := by
      rw [Real.coe_toNNReal _ (sq_nonneg _)]
      refine (Real.rpow_le_rpow (sq_nonneg _) (hinc r₂.1 r₁.1) (by positivity)).trans_eq ?_
      rw [Real.mul_rpow hM (by positivity), ← Real.rpow_mul (abs_nonneg _),
        show 2 * H * (p / 2) = p * H by ring, Subtype.dist_eq, Real.dist_eq]
    have hmul : stdGaussianAbsMoment p * (((‖k r₁.1 - k r₂.1‖ ^ 2).toNNReal : ℝ≥0) : ℝ) ^ (p / 2) ≤
        stdGaussianAbsMoment p * M ^ (p / 2) * dist r₁ r₂ ^ (p * H) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (stdGaussianAbsMoment_nonneg p)
    refine (ENNReal.ofReal_le_ofReal hmul).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg (stdGaussianAbsMoment_nonneg p) (by positivity)),
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← edist_dist]; rfl
  have hstage (K m : ℕ) : ∃ Y : Icc (-(K + 1 : ℝ)) (K + 1 : ℝ) → Ω → ℝ,
      IsModification P (fun r : Icc (-(K + 1 : ℝ)) (K + 1 : ℝ) ↦ raw r.1) Y ∧
      (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H - H / ((m : ℝ) + 2) →
        MemHolder γ (Y · ω)) := by
    have hpm : 0 < ((m : ℝ) + 2) / H := div_pos (by positivity) hH0
    have hqm : 1 < ((m : ℝ) + 2) / H * H := by rw [div_mul_cancel₀ _ hH0.ne']; linarith
    obtain ⟨Y, hmod, hcont, hhold, _⟩ :=
      (hkolm _ hpm _ _).exists_holderModification_Icc (by linarith : -(K + 1 : ℝ) ≤ K + 1) hqm
    refine ⟨Y, hmod, hcont, fun ω γ hγ0 hγ ↦ hhold ω γ hγ0 ?_⟩
    have hthresh : (((m : ℝ) + 2) / H * H - 1) / (((m : ℝ) + 2) / H) =
        H - H / ((m : ℝ) + 2) := by
      field_simp [hH0.ne', (by positivity : (0 : ℝ) < (m : ℝ) + 2).ne']
    rwa [hthresh]
  choose Y hY_mod hY_cont hY_hold using hstage
  let Coh : Ω → Prop := fun ω ↦ ∀ (K₁ K₂ m₁ m₂ : ℕ) (r : ℝ)
    (h1 : r ∈ Icc (-(K₁ + 1 : ℝ)) (K₁ + 1 : ℝ)) (h2 : r ∈ Icc (-(K₂ + 1 : ℝ)) (K₂ + 1 : ℝ)),
    Y K₁ m₁ ⟨r, h1⟩ ω = Y K₂ m₂ ⟨r, h2⟩ ω
  have hCoh_ae : ∀ᵐ ω ∂P, Coh ω := by
    rw [ae_all_iff]; intro K₁; rw [ae_all_iff]; intro K₂
    rw [ae_all_iff]; intro m₁; rw [ae_all_iff]; intro m₂
    let K := min K₁ K₂
    have hle1 : (K : ℝ) ≤ K₁ := by exact_mod_cast min_le_left K₁ K₂
    have hle2 : (K : ℝ) ≤ K₂ := by exact_mod_cast min_le_right K₁ K₂
    let incl₁ : Icc (-(K + 1 : ℝ)) (K + 1 : ℝ) → Icc (-(K₁ + 1 : ℝ)) (K₁ + 1 : ℝ) := fun x ↦
      ⟨x.1, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
    let incl₂ : Icc (-(K + 1 : ℝ)) (K + 1 : ℝ) → Icc (-(K₂ + 1 : ℝ)) (K₂ + 1 : ℝ) := fun x ↦
      ⟨x.1, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
    have hmod_eq : IsModification P (fun x ↦ Y K₁ m₁ (incl₁ x)) (fun x ↦ Y K₂ m₂ (incl₂ x)) :=
      ((hY_mod K₁ m₁).reindex incl₁).symm.trans ((hY_mod K₂ m₂).reindex incl₂)
    have hind := hmod_eq.indistinguishable_of_continuous
      (.of_forall fun ω ↦ (hY_cont K₁ m₁ ω).comp (Continuous.subtype_mk continuous_subtype_val _))
      (.of_forall fun ω ↦ (hY_cont K₂ m₂ ω).comp (Continuous.subtype_mk continuous_subtype_val _))
    filter_upwards [hind] with ω hω r h1 h2
    have hK : r ∈ Icc (-(K + 1 : ℝ)) (K + 1 : ℝ) := by
      rcases le_total K₁ K₂ with hle | hle
      · simp only [K, min_eq_left hle]; exact h1
      · simp only [K, min_eq_right hle]; exact h2
    exact hω ⟨r, hK⟩
  let N_of (r : ℝ) : ℕ := ⌈|r|⌉₊
  have hmem_N (r : ℝ) : r ∈ Icc (-((N_of r : ℝ) + 1)) ((N_of r : ℝ) + 1) := by
    have h1 : |r| ≤ (N_of r : ℝ) := Nat.le_ceil |r|
    exact ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩
  let X₀ : ℝ → Ω → ℝ := fun r ω ↦ if Coh ω then Y (N_of r) 0 ⟨r, hmem_N r⟩ ω else 0
  have hX₀_eq (ω : Ω) (hω : Coh ω) (K m : ℕ) (r : ℝ)
      (hr : r ∈ Icc (-(K + 1 : ℝ)) (K + 1 : ℝ)) : X₀ r ω = Y K m ⟨r, hr⟩ ω := by
    simp only [X₀, ite_eq_left hω]; exact hω (N_of r) K 0 m r (hmem_N r) hr
  have hX₀_mod : ∀ r, X₀ r =ᵐ[P] hW.wienerIntegralReal (k r) := fun r ↦ by
    filter_upwards [hY_mod (N_of r) 0 ⟨r, hmem_N r⟩, hCoh_ae] with ω hmod hcoh
    simpa only [X₀, ite_eq_left hcoh] using hmod.symm
  have hX₀_cont (ω : Ω) : Continuous (X₀ · ω) := by
    by_cases hω : Coh ω
    · refine continuous_iff_continuousAt.mpr fun r ↦ ?_
      let K := N_of r + 1
      have hon : ContinuousOn (X₀ · ω) (Icc (-(K + 1 : ℝ)) (K + 1 : ℝ)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : (Icc (-(K + 1 : ℝ)) (K + 1 : ℝ)).domRestrict (X₀ · ω) = fun x ↦ Y K 0 x ω :=
          funext fun x ↦ hX₀_eq ω hω K 0 x.1 x.2
        rw [hEq]; exact hY_cont K 0 ω
      have hnbd : Icc (-(K + 1 : ℝ)) (K + 1 : ℝ) ∈ 𝓝 r := Icc_mem_nhds
        (by have : |r| ≤ (N_of r : ℝ) := Nat.le_ceil |r|
            have : (K : ℝ) = (N_of r : ℝ) + 1 := by simp [K]
            linarith [neg_abs_le r])
        (by have : |r| ≤ (N_of r : ℝ) := Nat.le_ceil |r|
            have : (K : ℝ) = (N_of r : ℝ) + 1 := by simp [K]
            linarith [le_abs_self r])
      exact hon.continuousAt hnbd
    · rw [show (X₀ · ω) = fun _ ↦ 0 by ext; simp [X₀, ite_eq_right hω]]; exact continuous_const
  have hX₀_hold (ω : Ω) (γ : ℝ≥0) (hγ0 : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < H)
      (a b : ℝ) (hab : a ≤ b) : MemHolderOn γ (X₀ · ω) (Icc a b) := by
    by_cases hω : Coh ω
    · have hgap : 0 < H - (γ : ℝ) := sub_pos.mpr hγ
      obtain ⟨m, hm⟩ := exists_nat_gt (H / (H - (γ : ℝ)))
      have hdiv_lt : H / ((m : ℝ) + 2) < H - (γ : ℝ) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]
        nlinarith [(div_lt_iff₀ hgap).mp hm]
      let K := max (N_of a) (N_of b)
      have hsub : Icc a b ⊆ Icc (-(K + 1 : ℝ)) (K + 1 : ℝ) := fun x hx ↦ by
        have ha : |a| ≤ (K : ℝ) := (Nat.le_ceil |a|).trans (by exact_mod_cast le_max_left _ _)
        have hb : |b| ≤ (K : ℝ) := (Nat.le_ceil |b|).trans (by exact_mod_cast le_max_right _ _)
        exact ⟨by linarith [neg_abs_le a, hx.1], by linarith [le_abs_self b, hx.2]⟩
      obtain ⟨C, hC⟩ := hY_hold K m ω γ hγ0 (by linarith)
      refine ⟨C, fun x hx y hy ↦ ?_⟩
      change edist (X₀ x ω) (X₀ y ω) ≤ (C : ℝ≥0∞) * edist x y ^ (γ : ℝ)
      rw [hX₀_eq ω hω K m x (hsub hx), hX₀_eq ω hω K m y (hsub hy)]
      exact hC ⟨x, hsub hx⟩ ⟨y, hsub hy⟩
    · rw [show (X₀ · ω) = fun _ ↦ 0 by ext; simp [X₀, ite_eq_right hω]]
      exact ⟨0, (HolderWith.const (C := 0)).holderOnWith (Icc a b)⟩
  let GoodAll (w : ℝ → ℝ) : Prop :=
    Good w ∧ ∀ (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H → ∀ a b : ℝ, a ≤ b → MemHolderOn γ w (Icc a b)
  have hGoodAll0 : GoodAll (fun _ ↦ 0) :=
    ⟨hGood0, fun _ _ _ a b _ ↦ ⟨0, (HolderWith.const (C := 0)).holderOnWith (Icc a b)⟩⟩
  have hX₀_goodAll : ∀ᵐ ω ∂P, GoodAll (X₀ · ω) := by
    filter_upwards [hGood_of_ae X₀ hX₀_mod hX₀_cont] with ω hω
    exact ⟨hω, hX₀_hold ω⟩
  obtain ⟨X, hX_mod, hX_cont, hX_meas, hX_goodAll⟩ :=
    exists_measurable_continuous_modification hGoodAll0 hX₀_goodAll (.of_forall hX₀_cont)
      fun r ↦ (Lp.stronglyMeasurable _).aemeasurable.congr (hX₀_mod r).symm
  exact ⟨X, fun r ↦ (hX_mod r).symm.trans (hX₀_mod r), hX_cont, hX_meas,
    fun ω ↦ (hX_goodAll ω).1, fun ω ↦ (hX_goodAll ω).2⟩

end HolderAndFernique

/-! ### Mandelbrot–Van Ness fractional Brownian motion -/

section MvnFbm

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ → Ω → ℝ}

private lemma exists_mvnFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) :
    ∃ B : ℝ → Ω → ℝ, (∀ t, B t =ᵐ[P] hW.wienerIntegralReal (mvnKernelLp H hH0 hH1 t)) ∧
      (∀ ω, Continuous (B · ω)) ∧ (∀ t, Measurable (B t)) ∧ (∀ ω, B 0 ω = 0) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H →
        ∀ a b : ℝ, a ≤ b → MemHolderOn γ (B · ω) (Icc a b)) := by
  have := hW.isProbabilityMeasure
  exact exists_continuous_real_gaussian_modification hW hH0 (mvnVarianceConst_pos hH0 hH1).le
    (fun s t ↦ (norm_mvnKernelLp_sub_sq hH0 hH1 s t).le) (Good := fun w ↦ w 0 = 0) rfl
    fun X hmod _ ↦ by
      filter_upwards [hmod 0, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
      rw [h1, mvnKernelLp_zero, map_zero]; exact h2

/-- **Mandelbrot–Van Ness fractional Brownian motion** `B_t = ∫ K_H(t, s) dW_s`: canonical
everywhere-continuous, strictly measurable, locally `γ`-Hölder (`0 < γ < H`) modification of
`t ↦ hW.wienerIntegralReal (mvnKernelLp H hH0 hH1 t)` satisfying `B 0 ω = 0` everywhere. -/
def mvnFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    ℝ → Ω → ℝ :=
  (exists_mvnFbm hW hH0 hH1).choose

/-- Coordinatewise `P`-a.e. identification of `mvnFbm` with the two-sided Wiener integral of
`mvnKernelLp`. -/
theorem mvnFbm_ae_eq (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ) :
    mvnFbm hW hH0 hH1 t =ᵐ[P] hW.wienerIntegralReal (mvnKernelLp H hH0 hH1 t) :=
  (exists_mvnFbm hW hH0 hH1).choose_spec.1 t

/-- Every sample path of `mvnFbm` is continuous on `ℝ`. -/
theorem continuous_mvnFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (ω : Ω) : Continuous (mvnFbm hW hH0 hH1 · ω) :=
  (exists_mvnFbm hW hH0 hH1).choose_spec.2.1 ω

/-- Every coordinate `mvnFbm hW hH0 hH1 t` is measurable. -/
theorem measurable_mvnFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ) : Measurable (mvnFbm hW hH0 hH1 t) :=
  (exists_mvnFbm hW hH0 hH1).choose_spec.2.2.1 t

/-- `mvnFbm` vanishes at time `0` for every sample point `ω`. -/
@[simp, grind =]
theorem mvnFbm_zero (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (ω : Ω) : mvnFbm hW hH0 hH1 0 ω = 0 :=
  (exists_mvnFbm hW hH0 hH1).choose_spec.2.2.2.1 ω

/-- Every sample path of `mvnFbm` is `γ`-Hölder continuous on every compact interval `[a, b]` for
all `0 < γ < H`. -/
theorem memHolderOn_mvnFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (ω : Ω) {γ : ℝ≥0} (hγ0 : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < H) {a b : ℝ} (hab : a ≤ b) :
    MemHolderOn γ (mvnFbm hW hH0 hH1 · ω) (Icc a b) :=
  (exists_mvnFbm hW hH0 hH1).choose_spec.2.2.2.2 ω γ hγ0 hγ a b hab

/-- `mvnFbm` is a Gaussian stochastic process on `ℝ`. -/
theorem isGaussianProcess_mvnFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) : IsGaussianProcess (mvnFbm hW hH0 hH1) P :=
  (hW.isGaussianProcess_wienerIntegralReal (mvnKernelLp H hH0 hH1)).congr
    fun t ↦ (mvnFbm_ae_eq hW hH0 hH1 t).symm

/-- Every coordinate `mvnFbm hW hH0 hH1 t` has mean zero under `P`. -/
@[simp]
theorem integral_mvnFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ) : ∫ ω, mvnFbm hW hH0 hH1 t ω ∂P = 0 := by
  rw [integral_congr_ae (mvnFbm_ae_eq hW hH0 hH1 t), hW.integral_wienerIntegralReal_eq_zero]

private lemma cov_congr_ae {f₁ f₂ g₁ g₂ : Ω → ℝ} (hf : f₁ =ᵐ[P] f₂) (hg : g₁ =ᵐ[P] g₂) :
    cov[f₁, g₁; P] = cov[f₂, g₂; P] := by
  simp only [covariance, integral_congr_ae hf, integral_congr_ae hg]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ω h1 h2; rw [h1, h2]

/-- Covariance of `mvnFbm`:
`cov[B_s, B_t; P] = (mvnVarianceConst H / 2) * (|s|^(2H) + |t|^(2H) - |t - s|^(2H))`. -/
@[simp, grind =]
theorem covariance_mvnFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (s t : ℝ) :
    cov[mvnFbm hW hH0 hH1 s, mvnFbm hW hH0 hH1 t; P] =
      (mvnVarianceConst H / 2) * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) := by
  rw [cov_congr_ae (mvnFbm_ae_eq hW hH0 hH1 s) (mvnFbm_ae_eq hW hH0 hH1 t),
    hW.covariance_wienerIntegralReal, inner_mvnKernelLp hH0 hH1 s t]

/-- Exact increment variance of `mvnFbm`:
`Var[B_t - B_s; P] = mvnVarianceConst H * |t - s| ^ (2 * H)`. -/
@[simp, grind =]
theorem variance_mvnFbm_sub (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (s t : ℝ) :
    Var[mvnFbm hW hH0 hH1 t - mvnFbm hW hH0 hH1 s; P] = mvnVarianceConst H * |t - s| ^ (2 * H) := by
  have := hW.isProbabilityMeasure
  have hsub : mvnFbm hW hH0 hH1 t - mvnFbm hW hH0 hH1 s =ᵐ[P]
      hW.wienerIntegralReal (mvnKernelLp H hH0 hH1 t - mvnKernelLp H hH0 hH1 s) := by
    rw [map_sub]
    filter_upwards [mvnFbm_ae_eq hW hH0 hH1 t, mvnFbm_ae_eq hW hH0 hH1 s,
      Lp.coeFn_sub (hW.wienerIntegralReal (mvnKernelLp H hH0 hH1 t))
        (hW.wienerIntegralReal (mvnKernelLp H hH0 hH1 s))] with ω ht hs hcoe
    simp only [Pi.sub_apply] at hcoe ⊢
    rw [ht, hs, ← hcoe]
  rw [variance_congr hsub, hW.variance_wienerIntegralReal, norm_mvnKernelLp_sub_sq hH0 hH1 s t]

/-- Normalized by `(√(mvnVarianceConst H))⁻¹`, `mvnFbm` restricted to `ℝ≥0` is a standard
fractional Brownian motion `IsFractionalBrownianMotion H`. -/
theorem isFractionalBrownianMotion_mvnFbm_div_sqrt (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) :
    IsFractionalBrownianMotion H
      (fun (t : ℝ≥0) ω ↦ mvnFbm hW hH0 hH1 (t : ℝ) ω / √(mvnVarianceConst H)) P := by
  have := hW.isProbabilityMeasure
  have ha_pos : 0 < mvnVarianceConst H := mvnVarianceConst_pos hH0 hH1
  refine
    { isGaussianProcess := by
        have hcomp := (isGaussianProcess_mvnFbm hW hH0 hH1).comp_right (fun t : ℝ≥0 ↦ (t : ℝ))
        have hsm := hcomp.smul (fun _ : ℝ≥0 ↦ (√(mvnVarianceConst H))⁻¹)
        simpa [Function.comp_def, div_eq_inv_mul] using hsm
      integral_eval := fun t ↦ by
        rw [integral_div, integral_mvnFbm hW hH0 hH1 (t : ℝ), zero_div]
      covariance_eval := fun s t ↦ by
        simp only [div_eq_inv_mul]
        rw [covariance_const_mul_left, covariance_const_mul_right, covariance_mvnFbm hW hH0 hH1,
          fbmCov_apply, abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg]
        have hsq : (√(mvnVarianceConst H))⁻¹ * (√(mvnVarianceConst H))⁻¹ =
            (mvnVarianceConst H)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt ha_pos.le]
        have hne : mvnVarianceConst H ≠ 0 := ha_pos.ne'
        calc (√(mvnVarianceConst H))⁻¹ * ((√(mvnVarianceConst H))⁻¹ *
              (mvnVarianceConst H / 2 * ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H) -
                |(t : ℝ) - (s : ℝ)| ^ (2 * H))))
            = ((√(mvnVarianceConst H))⁻¹ * (√(mvnVarianceConst H))⁻¹) * (mvnVarianceConst H / 2) *
              ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H) - |(t : ℝ) - (s : ℝ)| ^ (2 * H)) := by ring
          _ = 1 / 2 * ((s : ℝ) ^ (2 * H) + (t : ℝ) ^ (2 * H) - |(t : ℝ) - (s : ℝ)| ^ (2 * H)) := by
              rw [hsq]; field_simp [hne]
      ae_continuous := .of_forall fun ω ↦
        ((continuous_mvnFbm hW hH0 hH1 ω).comp continuous_subtype_val).div_const _ }

/-- Adaptedness of `mvnFbm` to `twoSidedFiltration W`: for `0 ≤ t`, `mvnFbm hW hH0 hH1 t` is
`AEStronglyMeasurable[twoSidedFiltration W _ t]`. -/
theorem aestronglyMeasurable_mvnFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) {t : ℝ} (ht : 0 ≤ t) :
    AEStronglyMeasurable[twoSidedFiltration W hW.measurable_eval t] (mvnFbm hW hH0 hH1 t) P :=
  (hW.aestronglyMeasurable_wienerIntegralReal_of_zero_Ioi
    (mvnKernelLp_ae_eq_zero_Ioi hH0 hH1 ht)).congr (mvnFbm_ae_eq hW hH0 hH1 t).symm

/-- **Self-similarity / scaling of `mvnFbm`** (full path law on `ℝ → ℝ`): for every `lam > 0`,
`t ↦ lam * B (lam ^ (-(1 / H)) * t)` has the same path law as `B`. -/
theorem map_mvnFbm_scale (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    {lam : ℝ} (hlam : 0 < lam) :
    P.map (fun ω (t : ℝ) ↦ lam * mvnFbm hW hH0 hH1 (lam ^ (-(1 / H)) * t) ω) =
      P.map (fun ω (t : ℝ) ↦ mvnFbm hW hH0 hH1 t ω) := by
  have := hW.isProbabilityMeasure
  let B := mvnFbm hW hH0 hH1
  let c : ℝ := lam ^ (-(1 / H))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hlam _
  let Y : ℝ → Ω → ℝ := fun t ω ↦ lam * B (c * t) ω
  have hB_gp : IsGaussianProcess B P := isGaussianProcess_mvnFbm hW hH0 hH1
  have hY_gp : IsGaussianProcess Y P := by
    have h1 := (hB_gp.comp_right (fun t : ℝ ↦ c * t)).smul (fun _ : ℝ ↦ lam)
    simpa [Y, Function.comp_def] using h1
  have hY_meas (t : ℝ) : Measurable (Y t) := (measurable_mvnFbm hW hH0 hH1 _).const_mul lam
  have hY_mean (t : ℝ) : ∫ ω, Y t ω ∂P = 0 := by
    rw [integral_const_mul, integral_mvnFbm hW hH0 hH1, mul_zero]
  have hY_cov (s t : ℝ) : cov[Y s, Y t; P] = cov[B s, B t; P] := by
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_mvnFbm hW hH0 hH1,
      covariance_mvnFbm hW hH0 hH1]
    have hpow : lam ^ 2 * c ^ (2 * H) = 1 := by
      dsimp only [c]
      rw [← Real.rpow_mul hlam.le, show -(1 / H) * (2 * H) = -2 by field_simp [hH0.ne'],
        ← Real.rpow_natCast lam 2, ← Real.rpow_add hlam]
      norm_num
    have hmul_abs (x : ℝ) : |c * x| ^ (2 * H) = c ^ (2 * H) * |x| ^ (2 * H) := by
      rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow hc_pos.le (abs_nonneg x)]
    rw [← mul_sub, hmul_abs s, hmul_abs t, hmul_abs (t - s)]
    calc lam * (lam * (mvnVarianceConst H / 2 *
          (c ^ (2 * H) * |s| ^ (2 * H) + c ^ (2 * H) * |t| ^ (2 * H) -
            c ^ (2 * H) * |t - s| ^ (2 * H))))
        = (lam ^ 2 * c ^ (2 * H)) * (mvnVarianceConst H / 2 *
          (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H))) := by ring
      _ = mvnVarianceConst H / 2 * (|s| ^ (2 * H) + |t| ^ (2 * H) - |t - s| ^ (2 * H)) := by
          rw [hpow, one_mul]
  obtain ⟨_, h1⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hY_meas hY_gp hY_mean hY_cov
  obtain ⟨_, h2⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (measurable_mvnFbm hW hH0 hH1) hB_gp (integral_mvnFbm hW hH0 hH1) (fun _ _ ↦ rfl)
  exact h1.trans h2.symm

/-- **Stationary increments of `mvnFbm`** (full path law on `ℝ → ℝ`): for every `s : ℝ`,
`t ↦ B (s + t) - B s` has the same path law as `B`. -/
theorem map_mvnFbm_shift (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (s : ℝ) :
    P.map (fun ω (t : ℝ) ↦ mvnFbm hW hH0 hH1 (s + t) ω - mvnFbm hW hH0 hH1 s ω) =
      P.map (fun ω (t : ℝ) ↦ mvnFbm hW hH0 hH1 t ω) := by
  have := hW.isProbabilityMeasure
  let B := mvnFbm hW hH0 hH1
  let Y : ℝ → Ω → ℝ := fun t ω ↦ B (s + t) ω - B s ω
  have hB_gp : IsGaussianProcess B P := isGaussianProcess_mvnFbm hW hH0 hH1
  have hY_gp : IsGaussianProcess Y P := hB_gp.shift s
  have hY_meas (t : ℝ) : Measurable (Y t) :=
    (measurable_mvnFbm hW hH0 hH1 (s + t)).sub (measurable_mvnFbm hW hH0 hH1 s)
  have hY_mean (t : ℝ) : ∫ ω, Y t ω ∂P = 0 := by
    rw [integral_sub (hB_gp.hasGaussianLaw_eval _).integrable
      (hB_gp.hasGaussianLaw_eval _).integrable,
      integral_mvnFbm hW hH0 hH1, integral_mvnFbm hW hH0 hH1, sub_self]
  have hY_cov (t₁ t₂ : ℝ) : cov[Y t₁, Y t₂; P] = cov[B t₁, B t₂; P] := by
    have hm (r : ℝ) := (hB_gp.hasGaussianLaw_eval r).memLp_two
    change cov[B (s + t₁) - B s, B (s + t₂) - B s; P] = cov[B t₁, B t₂; P]
    rw [covariance_sub_left (hm _) (hm _) ((hm _).sub (hm _)),
      covariance_sub_right (hm _) (hm _) (hm _),
      covariance_sub_right (hm _) (hm _) (hm _),
      covariance_mvnFbm hW hH0 hH1, covariance_mvnFbm hW hH0 hH1,
      covariance_mvnFbm hW hH0 hH1, covariance_mvnFbm hW hH0 hH1,
      covariance_mvnFbm hW hH0 hH1]
    have h1 : |(s + t₂) - (s + t₁)| = |t₂ - t₁| := by congr 1; ring
    have h2 : |s - (s + t₁)| = |t₁| := by rw [show s - (s + t₁) = -t₁ by ring, abs_neg]
    have h3 : |(s + t₂) - s| = |t₂| := by congr 1; ring
    rw [h1, h2, h3, sub_self, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne')]
    ring
  obtain ⟨_, h1⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hY_meas hY_gp hY_mean hY_cov
  obtain ⟨_, h2⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (measurable_mvnFbm hW hH0 hH1) hB_gp (integral_mvnFbm hW hH0 hH1) (fun _ _ ↦ rfl)
  exact h1.trans h2.symm

/-- **Symmetry of `mvnFbm`**: `-B` has the same path law on `ℝ → ℝ` as `B`. -/
theorem map_mvnFbm_neg (hW : IsTwoSidedBrownianReal W P) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    P.map (fun ω (t : ℝ) ↦ -mvnFbm hW hH0 hH1 t ω) =
      P.map (fun ω (t : ℝ) ↦ mvnFbm hW hH0 hH1 t ω) := by
  have := hW.isProbabilityMeasure
  let B := mvnFbm hW hH0 hH1
  let Y : ℝ → Ω → ℝ := fun t ω ↦ -B t ω
  have hB_gp : IsGaussianProcess B P := isGaussianProcess_mvnFbm hW hH0 hH1
  have hY_gp : IsGaussianProcess Y P := by
    simpa [Y] using hB_gp.smul (fun _ : ℝ ↦ (-1 : ℝ))
  have hY_meas (t : ℝ) : Measurable (Y t) := (measurable_mvnFbm hW hH0 hH1 t).neg
  have hY_mean (t : ℝ) : ∫ ω, Y t ω ∂P = 0 := by
    rw [integral_neg, integral_mvnFbm hW hH0 hH1, neg_zero]
  have hY_cov (s t : ℝ) : cov[Y s, Y t; P] = cov[B s, B t; P] := by
    change cov[-B s, -B t; P] = cov[B s, B t; P]
    simp [covariance_neg_left, covariance_neg_right]
  obtain ⟨_, h1⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess hY_meas hY_gp hY_mean hY_cov
  obtain ⟨_, h2⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess
    (measurable_mvnFbm hW hH0 hH1) hB_gp (integral_mvnFbm hW hH0 hH1) (fun _ _ ↦ rfl)
  exact h1.trans h2.symm

/-- **All-order $L^p$ moments of the $C^\alpha([s, t])$ Hölder seminorm of `mvnFbm`** for every
`0 < α < H`, `s < t`, and `0 < p`. -/
theorem memLp_holderSeminorm_mvnFbm (hW : IsTwoSidedBrownianReal W P) {H α s t p : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hα0 : 0 < α) (hαH : α < H) (hst : s < t) (hp : 0 < p) :
    MemLp (fun ω ↦ holderSeminorm α s t (mvnFbm hW hH0 hH1 · ω)) (ENNReal.ofReal p) P := by
  have := hW.isProbabilityMeasure
  exact memLp_holderSeminorm_of_gaussian_increments (mvnVarianceConst_pos hH0 hH1).le hα0 hαH
    hst hp (isGaussianProcess_mvnFbm hW hH0 hH1) (integral_mvnFbm hW hH0 hH1)
    (continuous_mvnFbm hW hH0 hH1) (measurable_mvnFbm hW hH0 hH1)
    fun r₁ _ r₂ _ ↦ (variance_mvnFbm_sub hW hH0 hH1 r₁ r₂).le

/-- **Fernique Gaussian exponential-square tail of `sup_{r ∈ [0, 1]} |B_r|`**. -/
theorem exists_integrable_exp_sq_sup_mvnFbm (hW : IsTwoSidedBrownianReal W P) {H : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) :
    ∃ c > 0, Integrable (fun ω ↦ Real.exp (c * (⨆ r ∈ Icc (0 : ℝ) 1,
      |mvnFbm hW hH0 hH1 r ω|) ^ 2)) P := by
  have := hW.isProbabilityMeasure
  exact exists_integrable_exp_sq_sup_of_gaussian zero_le_one
    (isGaussianProcess_mvnFbm hW hH0 hH1) (integral_mvnFbm hW hH0 hH1)
    (continuous_mvnFbm hW hH0 hH1) (measurable_mvnFbm hW hH0 hH1)

end MvnFbm

end ProbabilityTheory
