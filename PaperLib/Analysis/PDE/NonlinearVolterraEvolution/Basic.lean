/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Power Nonlinearity in $L^2(\mu)$, Volterra Solution Predicates, and Local Heat Well-Posedness

This module defines the $L^2(\mu)$-valued power nonlinearity $u \mapsto |B u|^p$ driven by a
bounded linear operator $B : L^2(\mu; \mathbb{C}) \to L^{2p}(\mu; \mathbb{C})$ ($1 < p < \infty$),
establishes its exact $L^2$-seminorm, growth, local Lipschitz, and continuity properties, defines
the solution predicates for nonlinear heat-type and wave-type Volterra integral equations, and
proves local existence and uniqueness of continuous solutions to the nonlinear heat-type Volterra
equation $u(t) = u_0 + \int_0^t |B u(\tau)|^p\,d\tau$.

## Main declarations

* `MeasureTheory.powerNonlinFun` and `MeasureTheory.powerNonlinLp`: the pointwise map
  $x \mapsto \|(B u)(x)\|^p$ and its canonical lift to `Lp ℂ 2 μ`, together with exact
  $L^2$-seminorm evaluation (`eLpNorm_powerNonlinFun`), growth (`norm_powerNonlinLp_le`),
  local Lipschitz continuity (`norm_powerNonlinLp_sub_le`), and continuity
  (`continuous_powerNonlinLp`).
* `MeasureTheory.IsHeatVolterraSolOn`, `MeasureTheory.IsWaveVolterraSolOn`, and
  `MeasureTheory.IsGlobalWaveVolterraSol`: solution predicates for nonlinear heat-type and
  wave-type Volterra evolution equations, together with the $L^\infty(0, T; L^2(\mu))$ regularity
  bridge `memLp_top_Ioo_of_continuousOn_Icc`.
* `MeasureTheory.eq_zero_of_le_intervalIntegral_mul`: Gronwall-type uniqueness lemma on `[0, T]`
  for continuous nonnegative functions dominated by a weighted Volterra integral with an arbitrary
  nonnegative $L^1(0, T)$ weight.
* `MeasureTheory.isHeatVolterraSolOn_unique` and `MeasureTheory.exists_isHeatVolterraSolOn`:
  uniqueness and local existence of continuous solutions to the nonlinear heat-type Volterra
  equation for arbitrary initial data `u₀`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Elementary real power inequality -/

private lemma abs_rpow_sub_rpow_le {p : ℝ} (hp : 1 < p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ p - b ^ p| ≤ p * (a ^ (p - 1) + b ^ (p - 1)) * |a - b| := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  wlog hle : a ≤ b generalizing a b
  · rw [abs_sub_comm (a ^ p), abs_sub_comm a, add_comm (a ^ (p - 1))]
    exact this hb ha (le_of_not_ge hle)
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  have hdiff : ∀ x ∈ Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (ha.trans_lt hx.1)))
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc a b) :=
    (Real.continuous_rpow_const hp0.le).continuousOn
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
    (fun t : ℝ ↦ p * t ^ (p - 1)) hlt hcont hdiff
  have hsub : b ^ p - a ^ p = p * c ^ (p - 1) * (b - a) := by
    have hmul := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hceq
    linarith
  have hc_le : c ^ (p - 1) ≤ a ^ (p - 1) + b ^ (p - 1) := by
    have h1 : c ^ (p - 1) ≤ b ^ (p - 1) := Real.rpow_le_rpow (ha.trans hc.1.le) hc.2.le hp1
    linarith [Real.rpow_nonneg ha (p - 1)]
  have hba : 0 ≤ b - a := sub_nonneg.mpr hle
  rw [abs_sub_comm (a ^ p), abs_sub_comm a, abs_of_nonneg hba, hsub,
    abs_of_nonneg (mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg (ha.trans hc.1.le) _)) hba)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hp0.le) hba

/-! ### The `L²`-valued power nonlinearity -/

section PowerNonlinearity

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Pointwise power nonlinearity `x ↦ ‖(B u) x‖ ^ p` as a `ℂ`-valued function on `X`, driven by a
bounded linear operator `B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ`. -/
noncomputable def powerNonlinFun {p : ℝ} [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u : Lp ℂ 2 μ) (x : X) : ℂ :=
  ((‖(B u : X → ℂ) x‖ ^ p : ℝ) : ℂ)

lemma powerNonlinFun_def {p : ℝ} [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u : Lp ℂ 2 μ) :
    powerNonlinFun B u = fun x ↦ ((‖(B u : X → ℂ) x‖ ^ p : ℝ) : ℂ) :=
  rfl

@[simp, grind =]
lemma powerNonlinFun_apply {p : ℝ} [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u : Lp ℂ 2 μ) (x : X) :
    powerNonlinFun B u x = ((‖(B u : X → ℂ) x‖ ^ p : ℝ) : ℂ) :=
  rfl

private lemma aestronglyMeasurable_powerNonlinFun {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u : Lp ℂ 2 μ) :
    AEStronglyMeasurable (powerNonlinFun B u) μ :=
  Complex.continuous_ofReal.comp_aestronglyMeasurable
    ((Real.continuous_rpow_const (by linarith)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (B u)).norm)

/-- Exact `L²` seminorm identity for `powerNonlinFun B u`:
`eLpNorm (powerNonlinFun B u) 2 μ = eLpNorm (B u) (ENNReal.ofReal (2 * p)) μ ^ p`. -/
theorem eLpNorm_powerNonlinFun {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u : Lp ℂ 2 μ) :
    eLpNorm (powerNonlinFun B u) 2 μ = eLpNorm (B u) (ENNReal.ofReal (2 * p)) μ ^ p := by
  have hp0 : 0 < p := by linarith
  have hreal : eLpNorm (powerNonlinFun B u) 2 μ =
      eLpNorm (fun x ↦ ‖(B u : X → ℂ) x‖ ^ p) 2 μ := by
    refine eLpNorm_congr_norm_ae (aestronglyMeasurable_powerNonlinFun hp B u)
      ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (B u)).norm) ?_
    filter_upwards with x
    simp [powerNonlinFun_apply, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  rw [hreal, eLpNorm_norm_rpow (B u) (Lp.aestronglyMeasurable (B u)) hp0]
  have h2p : (2 : ℝ≥0∞) * ENNReal.ofReal p = ENNReal.ofReal (2 * p) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h2p]

/-- `powerNonlinFun B u` belongs to `L²(μ)` whenever `1 < p` and `B : L²(μ) →L L^{2p}(μ)`. -/
theorem memLp_powerNonlinFun {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u : Lp ℂ 2 μ) :
    MemLp (powerNonlinFun B u) 2 μ := by
  rw [memLp_iff, eLpNorm_powerNonlinFun hp B u]
  exact ENNReal.rpow_lt_top_of_nonneg (by linarith) (Lp.eLpNorm_ne_top (B u))

/-- The `L²(μ)`-valued power nonlinearity `u ↦ |B u|^p` as an element of `Lp ℂ 2 μ`. -/
noncomputable def powerNonlinLp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_powerNonlinFun hp B u).toLp (powerNonlinFun B u)

lemma powerNonlinLp_def {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u : Lp ℂ 2 μ) :
    powerNonlinLp hp B u = (memLp_powerNonlinFun hp B u).toLp (powerNonlinFun B u) :=
  rfl

/-- Almost-everywhere pointwise identification of `powerNonlinLp hp B u`. -/
theorem coeFn_powerNonlinLp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u : Lp ℂ 2 μ) :
    (powerNonlinLp hp B u : X → ℂ) =ᵐ[μ] fun x ↦ ((‖(B u : X → ℂ) x‖ ^ p : ℝ) : ℂ) :=
  (memLp_powerNonlinFun hp B u).coeFn_toLp

/-- Power growth bound `‖powerNonlinLp hp B u‖ ≤ ‖B‖ ^ p * ‖u‖ ^ p`. -/
theorem norm_powerNonlinLp_le {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u : Lp ℂ 2 μ) :
    ‖powerNonlinLp hp B u‖ ≤ ‖B‖ ^ p * ‖u‖ ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hnorm : ‖powerNonlinLp hp B u‖ = ‖B u‖ ^ p := by
    rw [Lp.norm_def, powerNonlinLp_def, eLpNorm_congr_ae (memLp_powerNonlinFun hp B u).coeFn_toLp,
      eLpNorm_powerNonlinFun hp B u, ← ENNReal.toReal_rpow, ← Lp.norm_def]
  rw [hnorm, ← Real.mul_rpow (norm_nonneg B) (norm_nonneg u)]
  exact Real.rpow_le_rpow (norm_nonneg _) (B.le_opNorm u) hp0

/-- Local Lipschitz estimate for `powerNonlinLp` in `Lp ℂ 2 μ`:
`‖|Bu|^p - |Bv|^p‖₂ ≤ p * ‖B‖^p * (‖u‖₂^(p-1) + ‖v‖₂^(p-1)) * ‖u - v‖₂`. -/
theorem norm_powerNonlinLp_sub_le {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u v : Lp ℂ 2 μ) :
    ‖powerNonlinLp hp B u - powerNonlinLp hp B v‖ ≤
      p * ‖B‖ ^ p * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set q : ℝ≥0∞ := ENNReal.ofReal (2 * p / (p - 1))
  set r : ℝ≥0∞ := ENNReal.ofReal (2 * p)
  have hqr : ENNReal.HolderTriple q r 2 := by
    refine ⟨?_⟩
    have hq_inv : q⁻¹ = ENNReal.ofReal ((p - 1) / (2 * p)) := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_div]
    have hr_inv : r⁻¹ = ENNReal.ofReal (1 / (2 * p)) := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity), one_div]
    rw [hq_inv, hr_inv, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : (p - 1) / (2 * p) + 1 / (2 * p) = (2 : ℝ)⁻¹ := by field_simp; ring
    rw [hsum, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  let φ : X → ℝ := fun x ↦ ‖(B u : X → ℂ) x‖ ^ (p - 1) + ‖(B v : X → ℂ) x‖ ^ (p - 1)
  have hφ_meas : AEStronglyMeasurable φ μ :=
    ((Real.continuous_rpow_const hp1.le).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (B u)).norm).add
      ((Real.continuous_rpow_const hp1.le).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (B v)).norm)
  have hmono : eLpNorm (powerNonlinLp hp B u - powerNonlinLp hp B v) 2 μ ≤
      ENNReal.ofReal p * eLpNorm (fun x ↦ φ x * ‖(B (u - v) : X → ℂ) x‖) 2 μ := by
    have hdiff_ae : ((powerNonlinLp hp B u : X → ℂ) - (powerNonlinLp hp B v : X → ℂ)) =ᵐ[μ]
        fun x ↦ ((‖(B u : X → ℂ) x‖ ^ p - ‖(B v : X → ℂ) x‖ ^ p : ℝ) : ℂ) := by
      filter_upwards [coeFn_powerNonlinLp hp B u, coeFn_powerNonlinLp hp B v] with x hu hv
      rw [Pi.sub_apply, hu, hv, Complex.ofReal_sub]
    have h1 : eLpNorm (powerNonlinLp hp B u - powerNonlinLp hp B v) 2 μ ≤
        eLpNorm (fun x ↦ p * (φ x * ‖(B (u - v) : X → ℂ) x‖)) 2 μ := by
      rw [eLpNorm_congr_ae (Lp.coeFn_sub (powerNonlinLp hp B u) (powerNonlinLp hp B v)),
        eLpNorm_congr_ae hdiff_ae]
      have hmeas_diff : AEStronglyMeasurable
          (fun x ↦ ((‖(B u : X → ℂ) x‖ ^ p - ‖(B v : X → ℂ) x‖ ^ p : ℝ) : ℂ)) μ :=
        ((Lp.aestronglyMeasurable (powerNonlinLp hp B u)).sub
          (Lp.aestronglyMeasurable (powerNonlinLp hp B v))).congr hdiff_ae
      refine eLpNorm_mono_ae_real hmeas_diff ?_
      filter_upwards [Lp.coeFn_sub (B u) (B v)] with x hBsub
      have hBsub' : (B (u - v) : X → ℂ) x = (B u : X → ℂ) x - (B v : X → ℂ) x := by
        rw [map_sub]; exact hBsub
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |‖(B u : X → ℂ) x‖ ^ p - ‖(B v : X → ℂ) x‖ ^ p|
          ≤ p * φ x * |‖(B u : X → ℂ) x‖ - ‖(B v : X → ℂ) x‖| :=
            abs_rpow_sub_rpow_le hp (norm_nonneg _) (norm_nonneg _)
        _ ≤ p * φ x * ‖(B u : X → ℂ) x - (B v : X → ℂ) x‖ := by
            gcongr; exact abs_norm_sub_norm_le _ _
        _ = p * (φ x * ‖(B (u - v) : X → ℂ) x‖) := by rw [hBsub', mul_assoc]
    refine h1.trans ?_
    have h2 : eLpNorm (p • fun x ↦ φ x * ‖(B (u - v) : X → ℂ) x‖) 2 μ ≤
        ENNReal.ofReal p * eLpNorm (fun x ↦ φ x * ‖(B (u - v) : X → ℂ) x‖) 2 μ := by
      simpa only [Real.eNorm_eq_ofReal hp0.le] using
        (eLpNorm_const_smul_le (c := p) (f := fun x ↦ φ x * ‖(B (u - v) : X → ℂ) x‖)
          (p := 2) (μ := μ))
    exact h2
  have hholder : eLpNorm (fun x ↦ φ x * ‖(B (u - v) : X → ℂ) x‖) 2 μ ≤
      eLpNorm φ q μ * eLpNorm (fun x ↦ ‖(B (u - v) : X → ℂ) x‖) r μ :=
    eLpNorm_smul_le_mul_eLpNorm (p := q) (q := r) (r := 2) (μ := μ)
      hφ_meas (Lp.aestronglyMeasurable (B (u - v))).norm
  have hq_ge : 1 ≤ q := by rw [ENNReal.one_le_ofReal, le_div_iff₀ hp1]; linarith
  have hq_mul : q * ENNReal.ofReal (p - 1) = r := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hp1.ne']
  have hpow_eq : ∀ w : Lp ℂ 2 μ,
      eLpNorm (fun x ↦ ‖(B w : X → ℂ) x‖ ^ (p - 1)) q μ = eLpNorm (B w) r μ ^ (p - 1) :=
    fun w ↦ by rw [eLpNorm_norm_rpow (B w) (Lp.aestronglyMeasurable (B w)) hp1, hq_mul]
  have hnorm_eq :
      eLpNorm (fun x ↦ ‖(B (u - v) : X → ℂ) x‖) r μ = eLpNorm (B (u - v)) r μ :=
    eLpNorm_norm (B (u - v)) (Lp.aestronglyMeasurable (B (u - v)))
  have hcombined :
      eLpNorm (powerNonlinLp hp B u - powerNonlinLp hp B v) 2 μ ≤
        ENNReal.ofReal p *
          ((eLpNorm (B u) r μ ^ (p - 1) + eLpNorm (B v) r μ ^ (p - 1)) *
            eLpNorm (B (u - v)) r μ) := by
    calc eLpNorm (powerNonlinLp hp B u - powerNonlinLp hp B v) 2 μ
        ≤ ENNReal.ofReal p * eLpNorm (fun x ↦ φ x * ‖(B (u - v) : X → ℂ) x‖) 2 μ := hmono
      _ ≤ ENNReal.ofReal p * (eLpNorm φ q μ * eLpNorm (B (u - v)) r μ) := by
          gcongr; rwa [hnorm_eq] at hholder
      _ ≤ ENNReal.ofReal p *
            ((eLpNorm (B u) r μ ^ (p - 1) + eLpNorm (B v) r μ ^ (p - 1)) *
              eLpNorm (B (u - v)) r μ) := by
          gcongr
          have hφ_add : eLpNorm φ q μ ≤
              eLpNorm (fun x ↦ ‖(B u : X → ℂ) x‖ ^ (p - 1)) q μ +
                eLpNorm (fun x ↦ ‖(B v : X → ℂ) x‖ ^ (p - 1)) q μ :=
            eLpNorm_add_le hq_ge
          simpa only [hpow_eq u, hpow_eq v] using hφ_add
  have hfin_u : eLpNorm (B u) r μ ^ (p - 1) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg hp1.le (Lp.eLpNorm_ne_top (B u))).ne
  have hfin_v : eLpNorm (B v) r μ ^ (p - 1) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg hp1.le (Lp.eLpNorm_ne_top (B v))).ne
  have hfin_rhs : ENNReal.ofReal p *
      ((eLpNorm (B u) r μ ^ (p - 1) + eLpNorm (B v) r μ ^ (p - 1)) *
        eLpNorm (B (u - v)) r μ) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hfin_u, hfin_v⟩) (Lp.eLpNorm_ne_top (B (u - v))))
  have hreal_bound : ‖powerNonlinLp hp B u - powerNonlinLp hp B v‖ ≤
      p * ((‖B u‖ ^ (p - 1) + ‖B v‖ ^ (p - 1)) * ‖B (u - v)‖) := by
    rw [Lp.norm_def]
    have hle := ENNReal.toReal_mono hfin_rhs hcombined
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_mul,
      ENNReal.toReal_add hfin_u hfin_v, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hle
    simpa only [Lp.norm_def, r] using hle
  have hBu : ‖B u‖ ^ (p - 1) ≤ ‖B‖ ^ (p - 1) * ‖u‖ ^ (p - 1) := by
    rw [← Real.mul_rpow (norm_nonneg B) (norm_nonneg u)]
    exact Real.rpow_le_rpow (norm_nonneg _) (B.le_opNorm u) hp1.le
  have hBv : ‖B v‖ ^ (p - 1) ≤ ‖B‖ ^ (p - 1) * ‖v‖ ^ (p - 1) := by
    rw [← Real.mul_rpow (norm_nonneg B) (norm_nonneg v)]
    exact Real.rpow_le_rpow (norm_nonneg _) (B.le_opNorm v) hp1.le
  have hBuv : ‖B (u - v)‖ ≤ ‖B‖ * ‖u - v‖ := B.le_opNorm (u - v)
  have hBp : ‖B‖ ^ (p - 1) * ‖B‖ = ‖B‖ ^ p := by
    by_cases hB0 : ‖B‖ = 0
    · rw [hB0, Real.zero_rpow hp1.ne', Real.zero_rpow hp0.ne', zero_mul]
    · have hBpos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB0)
      calc ‖B‖ ^ (p - 1) * ‖B‖ = ‖B‖ ^ (p - 1) * ‖B‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖B‖ ^ ((p - 1) + 1) := (Real.rpow_add hBpos _ _).symm
        _ = ‖B‖ ^ p := by ring_nf
  calc ‖powerNonlinLp hp B u - powerNonlinLp hp B v‖
      ≤ p * ((‖B u‖ ^ (p - 1) + ‖B v‖ ^ (p - 1)) * ‖B (u - v)‖) := hreal_bound
    _ ≤ p * ((‖B‖ ^ (p - 1) * ‖u‖ ^ (p - 1) + ‖B‖ ^ (p - 1) * ‖v‖ ^ (p - 1)) *
          (‖B‖ * ‖u - v‖)) := by gcongr
    _ = p * (‖B‖ ^ (p - 1) * ‖B‖) * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖ := by ring
    _ = p * ‖B‖ ^ p * (‖u‖ ^ (p - 1) + ‖v‖ ^ (p - 1)) * ‖u - v‖ := by rw [hBp]

/-- Continuity of `powerNonlinLp hp B : Lp ℂ 2 μ → Lp ℂ 2 μ`. -/
theorem continuous_powerNonlinLp {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) :
    Continuous (powerNonlinLp hp B) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  set L : ℝ := p * ‖B‖ ^ p * (‖u‖ ^ (p - 1) + (‖u‖ + 1) ^ (p - 1)) + 1
  have hL : 0 < L := by positivity
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun v hv ↦ ?_⟩
  have hdist1 : ‖v - u‖ < 1 := by simpa [dist_eq_norm] using lt_of_lt_of_le hv (min_le_left _ _)
  have hdist2 : ‖v - u‖ < ε / L := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hv (min_le_right _ _)
  have hv_le : ‖v‖ ≤ ‖u‖ + 1 := by linarith [norm_sub_norm_le v u]
  have hpow : ‖v‖ ^ (p - 1) ≤ (‖u‖ + 1) ^ (p - 1) := Real.rpow_le_rpow (norm_nonneg v) hv_le hp1
  rw [dist_eq_norm]
  calc ‖powerNonlinLp hp B v - powerNonlinLp hp B u‖
      ≤ p * ‖B‖ ^ p * (‖v‖ ^ (p - 1) + ‖u‖ ^ (p - 1)) * ‖v - u‖ :=
        norm_powerNonlinLp_sub_le hp B v u
    _ ≤ p * ‖B‖ ^ p * ((‖u‖ + 1) ^ (p - 1) + ‖u‖ ^ (p - 1)) * ‖v - u‖ := by gcongr
    _ ≤ L * ‖v - u‖ :=
        mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
    _ < L * (ε / L) := by gcongr
    _ = ε := mul_div_cancel₀ ε hL.ne'

end PowerNonlinearity

/-! ### Solution predicates and $L^\infty(0, T; L^2(\mu))$ regularity bridge -/

section SolutionPredicates

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A curve `u : ℝ → Lp ℂ 2 μ` is a continuous solution on `[0, T]` to the nonlinear heat-type
Volterra equation `u(t) = u₀ + ∫ τ in 0..t, |B (u τ)|^p`. -/
def IsHeatVolterraSolOn {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ)
    (u₀ : Lp ℂ 2 μ) (T : ℝ) (u : ℝ → Lp ℂ 2 μ) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, u t = u₀ + ∫ τ in (0 : ℝ)..t, powerNonlinLp hp B (u τ)

lemma isHeatVolterraSolOn_def {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ)
    (u₀ : Lp ℂ 2 μ) (T : ℝ) (u : ℝ → Lp ℂ 2 μ) :
    IsHeatVolterraSolOn hp B u₀ T u ↔
      ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, u t = u₀ + ∫ τ in (0 : ℝ)..t, powerNonlinLp hp B (u τ) :=
  Iff.rfl

/-- A curve `u : ℝ → Lp ℂ 2 μ` is a continuous solution on `[0, T]` to the nonlinear wave-type
Volterra equation `u(t) = u₀ + t u₁ + ∫ τ in 0..t, (t - τ) b(τ) |B (u τ)|^p`. -/
def IsWaveVolterraSolOn {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ)
    (b : ℝ → ℝ) (u₀ u₁ : Lp ℂ 2 μ) (T : ℝ) (u : ℝ → Lp ℂ 2 μ) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      u t = u₀ + (t : ℂ) • u₁ +
        ∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • powerNonlinLp hp B (u τ)

lemma isWaveVolterraSolOn_def {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ)
    (b : ℝ → ℝ) (u₀ u₁ : Lp ℂ 2 μ) (T : ℝ) (u : ℝ → Lp ℂ 2 μ) :
    IsWaveVolterraSolOn hp B b u₀ u₁ T u ↔
      ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          u t = u₀ + (t : ℂ) • u₁ +
            ∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • powerNonlinLp hp B (u τ) :=
  Iff.rfl

/-- A curve `u : ℝ → Lp ℂ 2 μ` is a global continuous solution on `[0, ∞)` to the nonlinear
wave-type Volterra equation `u(t) = u₀ + t u₁ + ∫ τ in 0..t, (t - τ) b(τ) |B (u τ)|^p`. -/
def IsGlobalWaveVolterraSol {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ)
    (b : ℝ → ℝ) (u₀ u₁ : Lp ℂ 2 μ) (u : ℝ → Lp ℂ 2 μ) : Prop :=
  ContinuousOn u (Ici 0) ∧
    ∀ t ∈ Ici 0,
      u t = u₀ + (t : ℂ) • u₁ +
        ∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • powerNonlinLp hp B (u τ)

lemma isGlobalWaveVolterraSol_def {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ)
    (b : ℝ → ℝ) (u₀ u₁ : Lp ℂ 2 μ) (u : ℝ → Lp ℂ 2 μ) :
    IsGlobalWaveVolterraSol hp B b u₀ u₁ u ↔
      ContinuousOn u (Ici 0) ∧
        ∀ t ∈ Ici 0,
          u t = u₀ + (t : ℂ) • u₁ +
            ∫ τ in (0 : ℝ)..t, (((t - τ) * b τ : ℝ) : ℂ) • powerNonlinLp hp B (u τ) :=
  Iff.rfl

/-- Restriction of a global wave-type Volterra solution on `[0, ∞)` to any compact interval
`[0, T]`. -/
theorem IsGlobalWaveVolterraSol.isWaveVolterraSolOn {p : ℝ} {hp : 1 < p}
    [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    {B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ}
    {b : ℝ → ℝ} {u₀ u₁ : Lp ℂ 2 μ} {u : ℝ → Lp ℂ 2 μ}
    (hu : IsGlobalWaveVolterraSol hp B b u₀ u₁ u) (T : ℝ) :
    IsWaveVolterraSolOn hp B b u₀ u₁ T u :=
  ⟨hu.1.mono fun _ ht ↦ ht.1, fun t ht ↦ hu.2 t ht.1⟩

/-- Any function continuous on `[0, T]` into a normed space belongs to
`L^∞((0, T); E)` with respect to Lebesgue measure. -/
theorem memLp_top_Ioo_of_continuousOn_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {u : ℝ → E} (hu : ContinuousOn u (Icc 0 T)) :
    MemLp u ∞ (volume.restrict (Ioo 0 T)) := by
  have hmeas : AEStronglyMeasurable u (volume.restrict (Ioo 0 T)) :=
    (hu.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hu.norm).isBounded.subset_closedBall 0
  refine memLp_top_of_bound hmeas C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hmem : ‖u t‖ ∈ Metric.closedBall (0 : ℝ) C := hC ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] using hmem

end SolutionPredicates

/-! ### Gronwall uniqueness helper and local heat-type Volterra existence -/

section HeatVolterra

/-- If `φ : ℝ → ℝ` is continuous and nonnegative on `[0, T]` (`0 ≤ T`) and satisfies
`φ t ≤ ∫ τ in 0..t, w τ * φ τ` for a nonnegative integrable weight `w`, then `φ = 0` on `[0, T]`. -/
theorem eq_zero_of_le_intervalIntegral_mul {T : ℝ} (hT : 0 ≤ T)
    {w φ : ℝ → ℝ} (hw_nn : ∀ τ ∈ Icc 0 T, 0 ≤ w τ) (hw_int : IntegrableOn w (Ioc 0 T) volume)
    (hφ_cont : ContinuousOn φ (Icc 0 T)) (hφ_nn : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (hφ_le : ∀ t ∈ Icc 0 T, φ t ≤ ∫ τ in (0 : ℝ)..t, w τ * φ τ) :
    ∀ t ∈ Icc 0 T, φ t = 0 := by
  let W : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, w τ
  have hW_cont : ContinuousOn W (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hw_int)
      (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
    rwa [uIcc_of_le hT] at h
  have hW_mono : ∀ ⦃a b : ℝ⦄, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → W a ≤ W b := by
    intro a b ha hb hab
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1).mpr
        (hw_int.mono_set (Ioc_subset_Ioc_right ha.2)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hw_int.mono_set (Ioc_subset_Ioc ha.1 hb.2)))
    have hnn : 0 ≤ ∫ τ in a..b, w τ :=
      intervalIntegral.integral_nonneg hab fun τ hτ ↦ hw_nn τ ⟨ha.1.trans hτ.1, hτ.2.trans hb.2⟩
    dsimp only [W]; linarith
  have hstep : ∀ a ∈ Icc 0 T, (∀ τ ∈ Icc 0 a, φ τ = 0) →
      ∀ b ∈ Icc a T, W b - W a ≤ 1 / 2 → ∀ t ∈ Icc a b, φ t = 0 := by
    intro a ha hzero b hb hWdiff
    have hsub : Icc a b ⊆ Icc 0 T := fun τ hτ ↦ ⟨ha.1.trans hτ.1, hτ.2.trans hb.2⟩
    obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hb.1⟩
      (hφ_cont.mono hsub)
    have ht₀_Icc : t₀ ∈ Icc 0 T := hsub ht₀
    have hint_0a : IntervalIntegrable (fun τ ↦ w τ * φ τ) volume 0 a := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1]
      have hcongr : EqOn (fun τ ↦ w τ * φ τ) (fun _ ↦ 0) (Ioc 0 a) :=
        fun τ hτ ↦ by dsimp only; rw [hzero τ ⟨hτ.1.le, hτ.2⟩, mul_zero]
      exact (integrableOn_zero (s := Ioc 0 a) (μ := volume)).congr_fun hcongr.symm measurableSet_Ioc
    have hint_at0 : IntervalIntegrable (fun τ ↦ w τ * φ τ) volume a t₀ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.1]
      have hw' := hw_int.mono_set (Ioc_subset_Ioc ha.1 ht₀_Icc.2)
      have hφ_m : AEStronglyMeasurable φ (volume.restrict (Ioc a t₀)) :=
        (hφ_cont.mono fun _ (hτ : _ ∈ Ioc a t₀) ↦ ⟨ha.1.trans hτ.1.le, hτ.2.trans ht₀_Icc.2⟩)
          |>.aestronglyMeasurable measurableSet_Ioc
      refine (hw'.norm.const_mul (φ t₀)).mono' (hw'.aestronglyMeasurable.mul hφ_m) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ_ab : τ ∈ Icc a b := ⟨hτ.1.le, hτ.2.trans ht₀.2⟩
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hw_nn τ (hsub hτ_ab)) (hφ_nn τ (hsub hτ_ab))),
        Real.norm_eq_abs, abs_of_nonneg (hw_nn τ (hsub hτ_ab)), mul_comm]
      exact mul_le_mul_of_nonneg_right (ht₀_max hτ_ab) (hw_nn τ (hsub hτ_ab))
    have h0a_eq : ∫ τ in (0 : ℝ)..a, w τ * φ τ = 0 := by
      rw [intervalIntegral.integral_of_le ha.1]
      exact setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by
        rw [hzero τ ⟨hτ.1.le, hτ.2⟩, mul_zero]
    have hsplit : ∫ τ in (0 : ℝ)..t₀, w τ * φ τ = ∫ τ in a..t₀, w τ * φ τ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_0a hint_at0, h0a_eq, zero_add]
    have hint_w_at0 : IntervalIntegrable w volume a t₀ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.1).mpr
        (hw_int.mono_set (Ioc_subset_Ioc ha.1 ht₀_Icc.2))
    have hint_w_0a : IntervalIntegrable w volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1).mpr
        (hw_int.mono_set (Ioc_subset_Ioc_right ha.2))
    have hbound : ∫ τ in a..t₀, w τ * φ τ ≤ (W t₀ - W a) * φ t₀ := by
      have hmul := intervalIntegral.integral_mono_on ht₀.1 hint_at0 (hint_w_at0.mul_const _)
        fun τ hτ ↦ mul_le_mul_of_nonneg_left (ht₀_max ⟨hτ.1, hτ.2.trans ht₀.2⟩)
          (hw_nn τ (hsub ⟨hτ.1, hτ.2.trans ht₀.2⟩))
      rw [intervalIntegral.integral_mul_const] at hmul
      have hadd := intervalIntegral.integral_add_adjacent_intervals hint_w_0a hint_w_at0
      change W a + ∫ τ in a..t₀, w τ = W t₀ at hadd
      have hWsub : ∫ τ in a..t₀, w τ = W t₀ - W a := by linarith
      rwa [hWsub] at hmul
    have hWle : W t₀ - W a ≤ 1 / 2 := by
      linarith [hW_mono ht₀_Icc ⟨ha.1.trans hb.1, hb.2⟩ ht₀.2]
    have hM_le : φ t₀ ≤ (1 / 2) * φ t₀ :=
      (hsplit ▸ hφ_le t₀ ht₀_Icc).trans
        (hbound.trans (mul_le_mul_of_nonneg_right hWle (hφ_nn t₀ ht₀_Icc)))
    intro t ht
    have hle : φ t ≤ φ t₀ := ht₀_max ht
    linarith [hφ_nn t (hsub ht)]
  obtain ⟨δ, hδpos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hW_cont)
      (1 / 2) (by norm_num)
  let h : ℝ := δ / 2
  have hhpos : 0 < h := half_pos hδpos
  have hind : ∀ n : ℕ, ∀ t ∈ Icc 0 (min ((n : ℝ) * h) T), φ t = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have ht0 : t = 0 := by
        rw [show min ((0 : ℕ) * h) T = 0 by simp [hT]] at ht; linarith [ht.1, ht.2]
      subst ht0
      have h0le := hφ_le 0 (left_mem_Icc.mpr hT)
      simp only [intervalIntegral.integral_same] at h0le
      linarith [hφ_nn 0 (left_mem_Icc.mpr hT)]
    | succ n ih =>
      let a : ℝ := min ((n : ℝ) * h) T
      let b : ℝ := min (((n + 1 : ℕ) : ℝ) * h) T
      have ha : a ∈ Icc 0 T := ⟨le_min (by positivity) hT, min_le_right _ _⟩
      have hb : b ∈ Icc a T :=
        ⟨min_le_min_right T (by push_cast; nlinarith), min_le_right _ _⟩
      have hba : b - a ≤ h := by
        dsimp only [a, b]
        rcases le_total ((n : ℝ) * h) T with hle | hge
        · rw [min_eq_left hle]
          have h1 : min (((n + 1 : ℕ) : ℝ) * h) T ≤ ((n : ℝ) + 1) * h := by
            push_cast; exact min_le_left _ _
          linarith
        · rw [min_eq_right hge, min_eq_right (by push_cast; linarith [hhpos.le])]; linarith
      have hWdiff : W b - W a ≤ 1 / 2 := by
        have hdist : dist b a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hb.1)]
          linarith [show h < δ by dsimp [h]; linarith]
        have hWb := hδ b ⟨ha.1.trans hb.1, hb.2⟩ a ha hdist
        rw [Real.dist_eq] at hWb
        exact (le_abs_self _).trans hWb.le
      intro t ht
      rcases le_total t a with hta | hat
      · exact ih t ⟨ht.1, hta⟩
      · exact hstep a ha ih b hb hWdiff t ⟨hat, ht.2⟩
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (T / h)
  have hmin : min ((n : ℝ) * h) T = T := min_eq_right (by linarith [(div_lt_iff₀ hhpos).mp hn])
  exact hind n t (by simpa [hmin] using ht)

/-- Any continuous function `g : ℝ → E` on `[0, T]` into a normed additive commutative group
admits a uniform nonnegative norm bound `C ≥ 0` on `[0, T]`. -/
private theorem exists_norm_bound_on_Icc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {g : ℝ → E} (hg : ContinuousOn g (Icc 0 T)) :
    ∃ C ≥ 0, ∀ t ∈ Icc 0 T, ‖g t‖ ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg.norm).isBounded.subset_closedBall 0
  refine ⟨max M 0, le_max_right _ _, fun t ht ↦ ?_⟩
  have hmem : ‖g t‖ ∈ Metric.closedBall (0 : ℝ) M := hM ⟨t, ht, rfl⟩
  have h1 : ‖g t‖ ≤ M := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] using hmem
  exact h1.trans (le_max_left _ _)

private noncomputable def heatPicardOp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u₀ : Lp ℂ 2 μ)
    {T : ℝ} (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, Lp ℂ 2 μ)) :
    C(Icc (0 : ℝ) T, Lp ℂ 2 μ) :=
  let g : ℝ → Lp ℂ 2 μ := fun t ↦ powerNonlinLp hp B (f (Set.projIcc 0 T hT t))
  have hint : IntervalIntegrable g volume 0 T :=
    ((continuous_powerNonlinLp hp B).comp
      (f.continuous.comp continuous_projIcc)).intervalIntegrable 0 T
  have hprim : ContinuousOn (fun t : ℝ ↦ u₀ + ∫ τ in (0 : ℝ)..t, g τ) (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hint
      (by rw [uIcc_of_le hT]; exact left_mem_Icc.mpr hT)
    rw [uIcc_of_le hT] at h
    exact continuousOn_const.add h
  ⟨fun t ↦ u₀ + ∫ τ in (0 : ℝ)..(t : ℝ), g τ,
    hprim.comp_continuous continuous_subtype_val fun t ↦ t.2⟩

private lemma heatPicardOp_apply {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u₀ : Lp ℂ 2 μ)
    {T : ℝ} (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, Lp ℂ 2 μ)) (t : Icc (0 : ℝ) T) :
    heatPicardOp hp B u₀ hT f t =
      u₀ + ∫ τ in (0 : ℝ)..(t : ℝ), powerNonlinLp hp B (f (Set.projIcc 0 T hT τ)) :=
  rfl

private lemma heatPicardOp_mapsTo_closedBall {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u₀ : Lp ℂ 2 μ)
    {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hbound : ‖u₀‖ + (‖B‖ ^ p * R ^ p) * T ≤ R) :
    MapsTo (heatPicardOp hp B u₀ hT) {f : C(Icc (0 : ℝ) T, Lp ℂ 2 μ) | ‖f‖ ≤ R}
      {f : C(Icc (0 : ℝ) T, Lp ℂ 2 μ) | ‖f‖ ≤ R} := by
  have hp0 : 0 < p := by linarith
  intro f hf
  change ‖heatPicardOp hp B u₀ hT f‖ ≤ R
  rw [ContinuousMap.norm_le _ hR]
  intro t
  have ht : (t : ℝ) ∈ Icc 0 T := t.2
  have hconst : ∀ τ ∈ uIoc (0 : ℝ) (t : ℝ),
      ‖powerNonlinLp hp B (f (Set.projIcc 0 T hT τ))‖ ≤ ‖B‖ ^ p * R ^ p :=
    fun τ _ ↦ (norm_powerNonlinLp_le hp B _).trans
      (by gcongr; exact (f.norm_coe_le_norm _).trans hf)
  have hnorm_int : ‖∫ τ in (0 : ℝ)..(t : ℝ),
      powerNonlinLp hp B (f (Set.projIcc 0 T hT τ))‖ ≤ (‖B‖ ^ p * R ^ p) * T := by
    calc ‖∫ τ in (0 : ℝ)..(t : ℝ),
            powerNonlinLp hp B (f (Set.projIcc 0 T hT τ))‖
        ≤ (‖B‖ ^ p * R ^ p) * |(t : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hconst
      _ = (‖B‖ ^ p * R ^ p) * (t : ℝ) := by rw [sub_zero, abs_of_nonneg ht.1]
      _ ≤ (‖B‖ ^ p * R ^ p) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
  rw [heatPicardOp_apply]
  exact (norm_add_le _ _).trans (by linarith)

private lemma dist_heatPicardOp_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u₀ : Lp ℂ 2 μ)
    {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    {f₁ f₂ : C(Icc (0 : ℝ) T, Lp ℂ 2 μ)} (hf₁ : ‖f₁‖ ≤ R) (hf₂ : ‖f₂‖ ≤ R) :
    dist (heatPicardOp hp B u₀ hT f₁) (heatPicardOp hp B u₀ hT f₂) ≤
      (2 * p * ‖B‖ ^ p * R ^ (p - 1) * T) * dist f₁ f₂ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  let L : ℝ := 2 * p * ‖B‖ ^ p * R ^ (p - 1)
  rw [dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
  intro t
  have ht : (t : ℝ) ∈ Icc 0 T := t.2
  let g₁ : ℝ → Lp ℂ 2 μ := fun τ ↦ powerNonlinLp hp B (f₁ (Set.projIcc 0 T hT τ))
  let g₂ : ℝ → Lp ℂ 2 μ := fun τ ↦ powerNonlinLp hp B (f₂ (Set.projIcc 0 T hT τ))
  have hg₁_int : IntervalIntegrable g₁ volume 0 (t : ℝ) :=
    ((continuous_powerNonlinLp hp B).comp
      (f₁.continuous.comp continuous_projIcc)).intervalIntegrable 0 (t : ℝ)
  have hg₂_int : IntervalIntegrable g₂ volume 0 (t : ℝ) :=
    ((continuous_powerNonlinLp hp B).comp
      (f₂.continuous.comp continuous_projIcc)).intervalIntegrable 0 (t : ℝ)
  have hconst : ∀ τ ∈ uIoc (0 : ℝ) (t : ℝ), ‖g₁ τ - g₂ τ‖ ≤ L * dist f₁ f₂ := by
    intro τ _
    have h1 := (f₁.norm_coe_le_norm (Set.projIcc 0 T hT τ)).trans hf₁
    have h2 := (f₂.norm_coe_le_norm (Set.projIcc 0 T hT τ)).trans hf₂
    have hd : ‖f₁ (Set.projIcc 0 T hT τ) - f₂ (Set.projIcc 0 T hT τ)‖ ≤ dist f₁ f₂ := by
      simpa [dist_eq_norm] using ContinuousMap.dist_apply_le_dist (f := f₁) (g := f₂)
        (Set.projIcc 0 T hT τ)
    calc ‖g₁ τ - g₂ τ‖
        ≤ p * ‖B‖ ^ p * (‖f₁ (Set.projIcc 0 T hT τ)‖ ^ (p - 1) +
            ‖f₂ (Set.projIcc 0 T hT τ)‖ ^ (p - 1)) *
            ‖f₁ (Set.projIcc 0 T hT τ) - f₂ (Set.projIcc 0 T hT τ)‖ :=
          norm_powerNonlinLp_sub_le hp B _ _
      _ ≤ p * ‖B‖ ^ p * (R ^ (p - 1) + R ^ (p - 1)) * dist f₁ f₂ := by gcongr
      _ = L * dist f₁ f₂ := by dsimp only [L]; ring
  rw [ContinuousMap.coe_sub, Pi.sub_apply, heatPicardOp_apply, heatPicardOp_apply,
    add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hg₁_int hg₂_int]
  calc ‖∫ τ in (0 : ℝ)..(t : ℝ), g₁ τ - g₂ τ‖
      ≤ (L * dist f₁ f₂) * |(t : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hconst
    _ = (L * (t : ℝ)) * dist f₁ f₂ := by rw [sub_zero, abs_of_nonneg ht.1]; ring
    _ ≤ (L * T) * dist f₁ f₂ := by gcongr; exact ht.2

/-- Uniqueness of continuous solutions on `[0, T]` (`0 ≤ T`) to the nonlinear heat-type Volterra
equation `u(t) = u₀ + ∫ τ in 0..t, |B (u τ)|^p`. -/
theorem isHeatVolterraSolOn_unique {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u₀ : Lp ℂ 2 μ)
    {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → Lp ℂ 2 μ}
    (hu : IsHeatVolterraSolOn hp B u₀ T u) (hv : IsHeatVolterraSolOn hp B u₀ T v) :
    ∀ t ∈ Icc 0 T, v t = u t := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  obtain ⟨Cv, hCv0, hCv⟩ := exists_norm_bound_on_Icc hv.1
  obtain ⟨Cu, _, hCu⟩ := exists_norm_bound_on_Icc hu.1
  let Ruv : ℝ := max Cv Cu
  have hRuv_nn : 0 ≤ Ruv := hCv0.trans (le_max_left _ _)
  let Luv : ℝ := 2 * p * ‖B‖ ^ p * Ruv ^ (p - 1)
  have hLuv_nn : 0 ≤ Luv := by positivity
  let φ : ℝ → ℝ := fun t ↦ ‖v t - u t‖
  have hφ_le : ∀ t ∈ Icc 0 T, φ t ≤ ∫ τ in (0 : ℝ)..t, Luv * φ τ := by
    intro t ht
    dsimp only [φ]
    rw [hv.2 t ht, hu.2 t ht, add_sub_add_left_eq_sub]
    have hv_int : IntervalIntegrable (fun τ ↦ powerNonlinLp hp B (v τ)) volume 0 t :=
      (((continuous_powerNonlinLp hp B).comp_continuousOn hv.1).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hu_int : IntervalIntegrable (fun τ ↦ powerNonlinLp hp B (u τ)) volume 0 t :=
      (((continuous_powerNonlinLp hp B).comp_continuousOn hu.1).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hφ_int : IntervalIntegrable (fun τ ↦ Luv * ‖v τ - u τ‖) volume 0 t :=
      (continuousOn_const.mul ((hv.1.sub hu.1).norm.mono
        (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    rw [← intervalIntegral.integral_sub hv_int hu_int]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hφ_int
    refine Eventually.of_forall fun τ hτ ↦ ?_
    have hτ_Icc : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
    have hv_le : ‖v τ‖ ≤ Ruv := (hCv τ hτ_Icc).trans (le_max_left _ _)
    have hu_le : ‖u τ‖ ≤ Ruv := (hCu τ hτ_Icc).trans (le_max_right _ _)
    calc ‖powerNonlinLp hp B (v τ) - powerNonlinLp hp B (u τ)‖
        ≤ p * ‖B‖ ^ p * (‖v τ‖ ^ (p - 1) + ‖u τ‖ ^ (p - 1)) * ‖v τ - u τ‖ :=
          norm_powerNonlinLp_sub_le hp B (v τ) (u τ)
      _ ≤ p * ‖B‖ ^ p * (Ruv ^ (p - 1) + Ruv ^ (p - 1)) * ‖v τ - u τ‖ := by gcongr
      _ = Luv * ‖v τ - u τ‖ := by dsimp only [Luv]; ring
  have hzero := eq_zero_of_le_intervalIntegral_mul hT (fun _ _ ↦ hLuv_nn)
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hv.1.sub hu.1).norm
    (fun _ _ ↦ norm_nonneg _) hφ_le
  intro t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (hzero t ht))

/-- **Local existence and uniqueness for the nonlinear heat-type Volterra equation**.
For any `1 < p`, bounded linear `B : L²(μ) →L L^{2p}(μ)`, and initial datum `u₀ ∈ L²(μ)`, there
exists `T* > 0` and a continuous solution `u : ℝ → L²(μ)` on `[0, T*]` satisfying
`IsHeatVolterraSolOn hp B u₀ T* u` and `MemLp u ∞ (volume.restrict (Ioo 0 T*))`, which is unique
on `[0, T*]` among continuous solutions. -/
theorem exists_isHeatVolterraSolOn {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal (2 * p))]
    (B : Lp ℂ 2 μ →L[ℂ] Lp ℂ (ENNReal.ofReal (2 * p)) μ) (u₀ : Lp ℂ 2 μ) :
    ∃ Tstar > 0, ∃ u : ℝ → Lp ℂ 2 μ,
      IsHeatVolterraSolOn hp B u₀ Tstar u ∧
        MemLp u ∞ (volume.restrict (Ioo 0 Tstar)) ∧
        ∀ v : ℝ → Lp ℂ 2 μ, IsHeatVolterraSolOn hp B u₀ Tstar v →
          ∀ t ∈ Icc 0 Tstar, v t = u t := by
  have hp0 : 0 < p := by linarith
  let R : ℝ := 2 * ‖u₀‖ + 1
  have hR_pos : 0 < R := by positivity
  let M : ℝ := 4 * p * (‖B‖ ^ p + 1) * (R ^ p + R ^ (p - 1) + 1)
  have hM_pos : 0 < M := by positivity
  let Tstar : ℝ := min 1 M⁻¹
  have hTstar_pos : 0 < Tstar := lt_min zero_lt_one (inv_pos.mpr hM_pos)
  have hTstar_nn : 0 ≤ Tstar := hTstar_pos.le
  have hTstar_le_M : Tstar ≤ M⁻¹ := min_le_right _ _
  have hball : ‖u₀‖ + (‖B‖ ^ p * R ^ p) * Tstar ≤ R := by
    have hprod : ‖B‖ ^ p * R ^ p ≤ (‖B‖ ^ p + 1) * (R ^ p + R ^ (p - 1) + 1) :=
      mul_le_mul (by linarith) (by linarith [Real.rpow_nonneg hR_pos.le (p - 1)])
        (by positivity) (by positivity)
    have hle_half : ‖B‖ ^ p * R ^ p ≤ M / 2 := by
      dsimp only [M]
      nlinarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * p by positivity)]
    have hterm : (‖B‖ ^ p * R ^ p) * Tstar ≤ 1 / 2 := by
      calc (‖B‖ ^ p * R ^ p) * Tstar
          ≤ (‖B‖ ^ p * R ^ p) * M⁻¹ := mul_le_mul_of_nonneg_left hTstar_le_M (by positivity)
        _ ≤ (M / 2) * M⁻¹ := mul_le_mul_of_nonneg_right hle_half (inv_nonneg.mpr hM_pos.le)
        _ = 1 / 2 := by field_simp [hM_pos.ne']
    dsimp only [R]; linarith [norm_nonneg u₀]
  have hlip : 2 * p * ‖B‖ ^ p * R ^ (p - 1) * Tstar ≤ 1 / 2 := by
    have hprod : ‖B‖ ^ p * R ^ (p - 1) ≤ (‖B‖ ^ p + 1) * (R ^ p + R ^ (p - 1) + 1) :=
      mul_le_mul (by linarith) (by linarith [Real.rpow_nonneg hR_pos.le p])
        (by positivity) (by positivity)
    have hle_half : 2 * p * ‖B‖ ^ p * R ^ (p - 1) ≤ M / 2 := by
      dsimp only [M]
      linarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * p by positivity)]
    calc 2 * p * ‖B‖ ^ p * R ^ (p - 1) * Tstar
        ≤ (2 * p * ‖B‖ ^ p * R ^ (p - 1)) * M⁻¹ :=
          mul_le_mul_of_nonneg_left hTstar_le_M (by positivity)
      _ ≤ (M / 2) * M⁻¹ := mul_le_mul_of_nonneg_right hle_half (inv_nonneg.mpr hM_pos.le)
      _ = 1 / 2 := by field_simp [hM_pos.ne']
  let I : Type := Icc (0 : ℝ) Tstar
  have : CompleteSpace C(I, Lp ℂ 2 μ) :=
    (ContinuousMap.isometryEquivBoundedOfCompact I (Lp ℂ 2 μ)).completeSpace
  let S : Set C(I, Lp ℂ 2 μ) := {f : C(I, Lp ℂ 2 μ) | ‖f‖ ≤ R}
  have hS_complete : IsComplete S := (isClosed_le continuous_norm continuous_const).isComplete
  let Φ := heatPicardOp hp B u₀ hTstar_nn
  have hΦ_maps : MapsTo Φ S S := heatPicardOp_mapsTo_closedBall hp B u₀ hTstar_nn hR_pos.le hball
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) (hΦ_maps.restrict Φ S S) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun f₁ f₂ ↦ ?_⟩
    have hdist := dist_heatPicardOp_le hp B u₀ hTstar_nn hR_pos.le f₁.2 f₂.2
    have hhalf := hdist.trans (mul_le_mul_of_nonneg_right hlip dist_nonneg)
    simpa [Subtype.dist_eq, MapsTo.val_restrict_apply] using hhalf
  have h0_mem : (0 : C(I, Lp ℂ 2 μ)) ∈ S := by
    change ‖(0 : C(I, Lp ℂ 2 μ))‖ ≤ R; simpa using hR_pos.le
  obtain ⟨f, -, hf_fix, -, -⟩ :=
    hcontract.exists_fixedPoint' hS_complete hΦ_maps h0_mem (edist_ne_top _ _)
  let u : ℝ → Lp ℂ 2 μ := fun t ↦ f (Set.projIcc 0 Tstar hTstar_nn t)
  have hu_cont : ContinuousOn u (Icc 0 Tstar) :=
    (f.continuous.comp continuous_projIcc).continuousOn
  have hu_sol : IsHeatVolterraSolOn hp B u₀ Tstar u := by
    refine ⟨hu_cont, fun t ht ↦ ?_⟩
    have hfix_t := ContinuousMap.congr_fun hf_fix ⟨t, ht⟩
    have hright : f ⟨t, ht⟩ = u t := by dsimp only [u]; rw [Set.projIcc_of_mem hTstar_nn ht]
    rw [← hright, ← hfix_t, heatPicardOp_apply]
  exact ⟨Tstar, hTstar_pos, u, hu_sol, memLp_top_Ioo_of_continuousOn_Icc hu_cont,
    fun _ hv ↦ isHeatVolterraSolOn_unique hp B u₀ hTstar_nn hu_sol hv⟩

end HeatVolterra

end MeasureTheory
