/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildMoments

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.GreenIncrements
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.KolmogorovPatch
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.Predictable
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Bdg
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization

/-!
# Narrow-Wedge (`δ₀`) Walsh `L^{2p}` Moment and Green-Increment Estimates

Provides the Volterra square-root integrability helpers, measurability and `L^2` helper lemmas,
narrow-wedge Walsh BDG/Minkowski `L^{2p}` moment bounds, and anisotropic `L^{12}` space-time
increment bounds on `[T / (k + 2), T] × [-(k + 1), k + 1]` for the narrow-wedge mild SHE
integrand `lineNarrowWedgeMildIntegrand`, together with (under standard Lean axioms) non-vacuity
witnesses on the
caloric trajectory `lineNarrowWedgeCaloricPath`.

## Main declarations

* Volterra square-root helpers:
  `ProbabilityTheory.SheCore.integrableOn_sqrt_volterra_pow`,
  `ProbabilityTheory.SheCore.integrableOn_sqrt_volterra_const`,
  `ProbabilityTheory.SheCore.integral_sqrt_volterra_one`.
* Measurability and `L^2` convergence helpers:
  `ProbabilityTheory.SheCore.lineNarrowWedgeMildIntegrand_of_not_mem`,
  `ProbabilityTheory.SheCore.measurable_uncurry_lineNarrowWedgeMildIntegrand`,
  `ProbabilityTheory.SheCore.lineNarrowWedgeMildIntegrand_sub`,
  `ProbabilityTheory.SheCore.memLp_two_of_two_mul`,
  `ProbabilityTheory.SheCore.ae_eq_of_tendsto_integral_sq`.
* Narrow-wedge Walsh moment and Kolmogorov increment estimates:
  `ProbabilityTheory.SheCore.nwKernelConst`,
  `ProbabilityTheory.SheCore.nwKernelConst_def`,
  `ProbabilityTheory.SheCore.nwKernelConst_nonneg`,
  `ProbabilityTheory.SheCore.integrable_minkowski_lineNarrowWedgeMildIntegrand`,
  `ProbabilityTheory.SheCore.isLinePredictableWalshIntegrand_lineNarrowWedgeMildIntegrand`,
  `ProbabilityTheory.SheCore.memLp_and_lpNorm_walsh_lineNarrowWedgeMildIntegrand`,
  `ProbabilityTheory.SheCore.exists_kolmogorov_increment_bound_lineNarrowWedgeMildIntegrand`.
* Under standard Lean axioms, non-vacuity witnesses:
  `ProbabilityTheory.SheCore.memLp_and_lpNorm_walsh_lineNarrowWedgeCaloricPath`,
  `ProbabilityTheory.SheCore.exists_narrowWedge_caloric_walsh_moment_nontrivial`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory.SheCore

/-! ### Volterra Square-Root Integrability and Evaluation Helpers -/

section VolterraSqrtHelpers

/-- Integrability of the narrow-wedge Volterra kernel weighted by a half-integer power:
$s \mapsto \sqrt{t / ((t - s) s)} \cdot (M s^{k/2})$ is integrable on $(0, t]$ for $t > 0$. -/
theorem integrableOn_sqrt_volterra_pow {t : ℝ} (ht : 0 < t) {k : ℕ} (M : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.sqrt (t / ((t - s) * s)) * (M * s ^ ((k : ℝ) / 2)))
      (Ioc 0 t) := by
  have hβ : -(1 / 2 : ℝ) < (k : ℝ) / 2 := by
    linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity]
  have hcongr : EqOn (fun s : ℝ ↦ Real.sqrt (t / ((t - s) * s)) * (M * s ^ ((k : ℝ) / 2)))
      (fun s : ℝ ↦ (M * Real.sqrt t) * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2 - 1 / 2)))
      (Ioo 0 t) := fun s hs ↦ by
    have hts : 0 < t - s := sub_pos.mpr hs.2
    dsimp only
    rw [Real.sqrt_div ht.le, Real.sqrt_mul hts.le, Real.rpow_neg hts.le, ← Real.sqrt_eq_rpow,
      div_eq_mul_inv, mul_inv, show (Real.sqrt s)⁻¹ = s ^ (-(1 / 2 : ℝ)) from by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.1.le],
      show s ^ ((k : ℝ) / 2 - 1 / 2) = s ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2) by
        rw [← Real.rpow_add hs.1]; ring_nf]
    ring
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have hi : IntegrableOn (fun s : ℝ ↦ (M * Real.sqrt t) *
      ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((k : ℝ) / 2 - 1 / 2))) (Ioo 0 t) :=
    ((integrableOn_beta_volterra ht hβ).mono_set Ioo_subset_Ioc_self).const_mul _
  exact hi.congr_fun hcongr.symm measurableSet_Ioo

/-- Integrability of the constant-weighted narrow-wedge Volterra kernel
$s \mapsto \sqrt{t / ((t - s) s)} \cdot M$ on $(0, t]$ for $t > 0$. -/
theorem integrableOn_sqrt_volterra_const {t : ℝ} (ht : 0 < t) (M : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.sqrt (t / ((t - s) * s)) * M) (Ioc 0 t) := by
  simpa using integrableOn_sqrt_volterra_pow ht (k := 0) M

/-- Exact evaluation $\int_0^t \sqrt{t / ((t - s) s)}\,\mathrm{d}s = \pi \sqrt{t}$ for
$t > 0$. -/
theorem integral_sqrt_volterra_one {t : ℝ} (ht : 0 < t) :
    ∫ s in Ioc (0 : ℝ) t, Real.sqrt (t / ((t - s) * s)) = Real.pi * Real.sqrt t := by
  have hcongr : EqOn (fun s : ℝ ↦ Real.sqrt (t / ((t - s) * s)))
      (fun s : ℝ ↦ Real.sqrt t * ((t - s) ^ (-(1 / 2 : ℝ)) * s ^ ((0 : ℝ) - 1 / 2)))
      (Ioo 0 t) := fun s hs ↦ by
    have hts : 0 < t - s := sub_pos.mpr hs.2
    dsimp only
    rw [Real.sqrt_div ht.le, Real.sqrt_mul hts.le, Real.rpow_neg hts.le, ← Real.sqrt_eq_rpow,
      div_eq_mul_inv, mul_inv, zero_sub,
      show (Real.sqrt s)⁻¹ = s ^ (-(1 / 2 : ℝ)) by rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.1.le]]
  rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hcongr,
    ← integral_Ioc_eq_integral_Ioo, integral_const_mul,
    beta_volterra_integral ht (by norm_num : -(1 / 2 : ℝ) < 0), zero_add, Real.Gamma_one_half_eq,
    zero_add, Real.Gamma_one, div_one, Real.mul_self_sqrt Real.pi_pos.le,
    ← Real.sqrt_eq_rpow, mul_comm]

end VolterraSqrtHelpers

/-! ### Measurability and `L^2` Convergence Helpers -/

section MeasurabilityAndL2Helpers

private lemma measurable_lineHeatKernel_nw (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 p.2) := by
  simp_rw [lineHeatKernel_def]
  by_cases hα : 0 < α
  · exact Measurable.ite (by simpa [hα] using measurableSet_lt measurable_const measurable_fst)
      (by fun_prop) measurable_const
  · simp [hα]

/-- Vanishing of `lineNarrowWedgeMildIntegrand` outside $0 < s < t$. -/
@[simp, grind =]
lemma lineNarrowWedgeMildIntegrand_of_not_mem {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (U : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) {t : Ioc (0 : ℝ) T} {x : ℝ} {sz : ℝ × ℝ}
    (h : ¬ (0 < sz.1 ∧ sz.1 < t.1)) (ω : Ω) :
    lineNarrowWedgeMildIntegrand α lam U t x sz ω = 0 := by
  rw [lineNarrowWedgeMildIntegrand_def, dite_eq_right]; exact fun h' ↦ absurd h' h

/-- Joint space-time-probability measurability of `lineNarrowWedgeMildIntegrand α lam U t x` for
any measurable `C(Ioc 0 T, C(ℝ, ℝ))`-valued process `U`. -/
theorem measurable_uncurry_lineNarrowWedgeMildIntegrand {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} (α lam : ℝ) {U : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hUm : Measurable U)
    (t : Ioc (0 : ℝ) T) (x : ℝ) :
    Measurable (Function.uncurry (lineNarrowWedgeMildIntegrand α lam U t x)) := by
  have heq : Function.uncurry (lineNarrowWedgeMildIntegrand α lam U t x) = fun p : (ℝ × ℝ) × Ω ↦
      if p.1.1 ∈ Ioo (0 : ℝ) t.1 then lam * lineHeatKernel α (t.1 - p.1.1) (x - p.1.2) *
        (if hz : p.1.1 ∈ Ioc (0 : ℝ) T then U p.2 ⟨p.1.1, hz⟩ p.1.2 else 0) else 0 := by
    ext ⟨sz, ω⟩
    change lineNarrowWedgeMildIntegrand α lam U t x sz ω = _
    by_cases h : 0 < sz.1 ∧ sz.1 < t.1
    · have hz : sz.1 ∈ Ioc (0 : ℝ) T := ⟨h.1, h.2.le.trans t.2.2⟩
      rw [lineNarrowWedgeMildIntegrand_of_mem α lam U t x h]; simp [h, hz]
    · rw [lineNarrowWedgeMildIntegrand_of_not_mem α lam U h]; simp [h]
  rw [heq]
  have hK : Measurable (fun p : (ℝ × ℝ) × Ω ↦ lam * lineHeatKernel α (t.1 - p.1.1) (x - p.1.2)) :=
    measurable_const.mul ((measurable_lineHeatKernel_nw α).comp
      ((measurable_const.sub (measurable_fst.comp measurable_fst)).prodMk
        (measurable_const.sub (measurable_snd.comp measurable_fst))))
  exact Measurable.ite (measurableSet_Ioo.preimage (measurable_fst.comp measurable_fst))
    (hK.mul (measurable_uncurry_eval_Ioc hUm)) measurable_const

/-- Linearity under process subtraction for `lineNarrowWedgeMildIntegrand`. -/
lemma lineNarrowWedgeMildIntegrand_sub {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (U₁ U₂ : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))) (t : Ioc (0 : ℝ) T) (x : ℝ) :
    lineNarrowWedgeMildIntegrand α lam U₁ t x - lineNarrowWedgeMildIntegrand α lam U₂ t x =
      lineNarrowWedgeMildIntegrand α lam (fun ω ↦ U₁ ω - U₂ ω) t x := by
  ext sz ω; simp only [Pi.sub_apply]
  by_cases h : 0 < sz.1 ∧ sz.1 < t.1
  · simp only [lineNarrowWedgeMildIntegrand_of_mem α lam _ t x h, ContinuousMap.sub_apply]
    ring
  · simp [lineNarrowWedgeMildIntegrand_of_not_mem α lam _ h]

/-- Descent from `MemLp f (2 * p) μ` to `MemLp f 2 μ` for `p ≥ 1` on a finite measure space. -/
lemma memLp_two_of_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {p : ℕ} (hp : 1 ≤ p) (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ) :
    MemLp f 2 μ :=
  hf.mono_exponent (by exact_mod_cast show 2 ≤ 2 * p by omega)

/-- Uniqueness of `L^2(μ)` limits up to `μ`-almost-everywhere equality. -/
theorem ae_eq_of_tendsto_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {f g : Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 μ) (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (htf : Tendsto (fun n ↦ ∫ ω, (X n ω - f ω) ^ 2 ∂μ) atTop (𝓝 0))
    (htg : Tendsto (fun n ↦ ∫ ω, (X n ω - g ω) ^ 2 ∂μ) atTop (𝓝 0)) : f =ᵐ[μ] g := by
  have hle : ∀ n, ∫ ω, (f ω - g ω) ^ 2 ∂μ ≤
      2 * ∫ ω, (X n ω - f ω) ^ 2 ∂μ + 2 * ∫ ω, (X n ω - g ω) ^ 2 ∂μ := fun n ↦ by
    have hi1 : Integrable (fun ω ↦ 2 * (X n ω - f ω) ^ 2) μ :=
      ((hX n).sub hf).integrable_sq.const_mul 2
    have hi2 : Integrable (fun ω ↦ 2 * (X n ω - g ω) ^ 2) μ :=
      ((hX n).sub hg).integrable_sq.const_mul 2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    refine integral_mono (hf.sub hg).integrable_sq (hi1.add hi2) fun ω ↦ ?_
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ((f ω - X n ω) - (X n ω - g ω))]
  have hle0 : ∫ ω, (f ω - g ω) ^ 2 ∂μ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using (htf.const_mul 2).add (htg.const_mul 2)) (Eventually.of_forall hle)
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (hf.sub hg).integrable_sq).mp
    (le_antisymm hle0 (integral_nonneg fun _ ↦ sq_nonneg _))
  filter_upwards [hae] with ω hω using sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

end MeasurabilityAndL2Helpers

/-! ### Narrow-Wedge Walsh Moment and Predictability Bounds -/

section NarrowWedgeWalshMoments

/-- Narrow-wedge Walsh–Minkowski kernel constant
`walshBdgConst p ^ (1 / p) * lam ^ 2 * (4 * π * α) ^ (-1 / 2)`. -/
noncomputable def nwKernelConst (α lam : ℝ) (p : ℕ) : ℝ :=
  walshBdgConst p ^ (1 / (p : ℝ)) * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ))

/-- Definitional formula for `nwKernelConst`. -/
lemma nwKernelConst_def (α lam : ℝ) (p : ℕ) :
    nwKernelConst α lam p =
      walshBdgConst p ^ (1 / (p : ℝ)) * lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) := rfl

/-- Nonnegativity of `nwKernelConst` for diffusivity $\alpha > 0$. -/
lemma nwKernelConst_nonneg {α : ℝ} (hα : 0 < α) (lam : ℝ) (p : ℕ) :
    0 ≤ nwKernelConst α lam p := by
  rw [nwKernelConst_def]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (walshBdgConst_pos p).le _) (sq_nonneg lam))
    (by positivity)

/-- Space-time Minkowski integrability and narrow-wedge convolution bound for
`lineNarrowWedgeMildIntegrand α lam U t x` under a Gaussian `L^{2p}` envelope
`lpSqNorm μ p (U · s y) ≤ f s * G_α(s, y)^2`. -/
theorem integrable_minkowski_lineNarrowWedgeMildIntegrand {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {T α lam : ℝ} (hα : 0 < α)
    {U : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hUm : Measurable U) {p : ℕ} (hp : 1 ≤ p)
    {f : ℝ → ℝ} (hf_nn : ∀ s ∈ Ioc 0 T, 0 ≤ f s)
    (hf_int : ∀ t ∈ Ioc 0 T, IntegrableOn (fun s ↦ Real.sqrt (t / ((t - s) * s)) * f s)
      (Ioc 0 t))
    (hU_mom : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun ω ↦ U ω s y) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ p (fun ω ↦ U ω s y) ≤ f s.1 * lineHeatKernel α s.1 y ^ 2)
    (t : Ioc (0 : ℝ) T) (x : ℝ) :
    (∀ z : ℝ × ℝ, MemLp (lineNarrowWedgeMildIntegrand α lam U t x z) ((2 * p : ℕ) : ℝ≥0∞) μ) ∧
    Integrable (fun z : ℝ × ℝ ↦ lpSqNorm μ p (lineNarrowWedgeMildIntegrand α lam U t x z))
      posHalfLineSpaceTimeMeasure ∧
    ∫ s in Ioi (0 : ℝ), ∫ y : ℝ, lpSqNorm μ p (lineNarrowWedgeMildIntegrand α lam U t x (s, y)) ≤
      lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * lineHeatKernel α t.1 x ^ 2 *
        ∫ s in Ioc 0 t.1, Real.sqrt (t.1 / ((t.1 - s) * s)) * f s := by
  let H := lineNarrowWedgeMildIntegrand α lam U t x
  have hH_lp : ∀ z : ℝ × ℝ, MemLp (H z) ((2 * p : ℕ) : ℝ≥0∞) μ := fun z ↦ by
    by_cases hz : 0 < z.1 ∧ z.1 < t.1
    · have hcongr : H z = fun ω ↦ (lam * lineHeatKernel α (t.1 - z.1) (x - z.2)) *
          U ω ⟨z.1, ⟨hz.1, hz.2.le.trans t.2.2⟩⟩ z.2 := by
        ext ω; exact lineNarrowWedgeMildIntegrand_of_mem α lam U t x hz ω
      rw [hcongr]; exact (hU_mom ⟨z.1, ⟨hz.1, hz.2.le.trans t.2.2⟩⟩ z.2).1.const_mul _
    · have hcongr : H z = 0 := funext (lineNarrowWedgeMildIntegrand_of_not_mem α lam U hz)
      rw [hcongr]; exact MemLp.zero
  let g : ℝ × ℝ → ℝ := fun z ↦ lpSqNorm μ p (H z)
  have hg_nn : ∀ z, 0 ≤ g z := fun _ ↦ lpSqNorm_nonneg μ p _
  have hg_meas : Measurable g :=
    (((continuous_abs.measurable.comp
      (measurable_uncurry_lineNarrowWedgeMildIntegrand α lam hUm t x)).pow_const
      (2 * p)).stronglyMeasurable.integral_prod_right
      (f := fun z ω ↦ |H z ω| ^ (2 * p))).measurable.pow_const (1 / (p : ℝ))
  have hg_pt : ∀ s y : ℝ, (hs : 0 < s ∧ s < t.1) →
      g (s, y) ≤ lam ^ 2 * f s *
        (lineHeatKernel α (t.1 - s) (x - y) ^ 2 * lineHeatKernel α s y ^ 2) := fun s y hs ↦ by
    have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans t.2.2⟩
    have heq : H (s, y) = fun ω ↦ (lam * lineHeatKernel α (t.1 - s) (x - y)) *
        U ω ⟨s, hsT⟩ y := funext fun ω ↦ lineNarrowWedgeMildIntegrand_of_mem α lam U t x hs ω
    dsimp only [g]
    rw [heq, lpSqNorm_smul μ hp, mul_pow]
    exact (mul_le_mul_of_nonneg_left (hU_mom ⟨s, hsT⟩ y).2 (by positivity)).trans_eq (by ring)
  have hg_y_int : ∀ s ∈ Ioo (0 : ℝ) t.1, Integrable (fun y : ℝ ↦ g (s, y)) := fun s hs ↦
    ((integrable_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x).const_mul (lam ^ 2 * f s)).mono'
      (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hg_nn _)]; exact hg_pt s y hs)
  have hg_y_le : ∀ s ∈ Ioo (0 : ℝ) t.1, ∫ y : ℝ, g (s, y) ≤ lam ^ 2 *
      (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * lineHeatKernel α t.1 x ^ 2 *
        (Real.sqrt (t.1 / ((t.1 - s) * s)) * f s) := fun s hs ↦ by
    have hmono := integral_mono (hg_y_int s hs)
      ((integrable_lineHeatKernel_sq_mul_sq hα hs.1 hs.2 x).const_mul (lam ^ 2 * f s))
      fun y ↦ hg_pt s y hs
    rw [integral_const_mul, integral_lineHeatKernel_sq_conv hα hs.1 hs.2 x] at hmono
    exact hmono.trans_eq (by ring)
  have hg_out : ∀ s y : ℝ, ¬ (0 < s ∧ s < t.1) → g (s, y) = 0 := fun s y hs ↦ by
    have h0 : H (s, y) = 0 := funext (lineNarrowWedgeMildIntegrand_of_not_mem α lam U hs)
    dsimp only [g]; rw [h0, lpSqNorm_zero μ hp]
  have hg_lint : ∫⁻ z : ℝ × ℝ, ‖g z‖ₑ ∂posHalfLineSpaceTimeMeasure < ∞ := by
    rw [posHalfLineSpaceTimeMeasure_def, lintegral_prod _ hg_meas.eNorm.aemeasurable]
    have hset : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖g (s, y)‖ₑ ≤ ∫⁻ s in Ioc (0 : ℝ) t.1,
        ENNReal.ofReal (lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
          lineHeatKernel α t.1 x ^ 2 * (Real.sqrt (t.1 / ((t.1 - s) * s)) * f s)) := by
      rw [← Ioc_union_Ioi_eq_Ioi t.2.1.le,
        Measure.restrict_union Ioc_disjoint_Ioi_same measurableSet_Ioi, lintegral_add_measure]
      have hhi : ∫⁻ s in Ioi t.1, ∫⁻ y : ℝ, ‖g (s, y)‖ₑ = 0 := setLIntegral_eq_zero
        measurableSet_Ioi fun s hs ↦ by simp [hg_out s _ fun h ↦ not_lt.mpr (le_of_lt hs) h.2]
      rw [hhi, add_zero, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
      have heq_y : ∫⁻ y : ℝ, ‖g (s, y)‖ₑ = ENNReal.ofReal (∫ y : ℝ, g (s, y)) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hg_y_int s hs) (.of_forall fun _ ↦ hg_nn _)]
        exact lintegral_congr fun _ ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn _)]
      rw [heq_y]; exact ENNReal.ofReal_le_ofReal (hg_y_le s hs)
    refine hset.trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((hf_int t.1 t.2).const_mul _)]
    · exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (by positivity)
        (mul_nonneg (Real.sqrt_nonneg _) (hf_nn s ⟨hs.1, hs.2.trans t.2.2⟩))
  have hg_int : Integrable g posHalfLineSpaceTimeMeasure := ⟨hg_meas.aestronglyMeasurable, hg_lint⟩
  refine ⟨hH_lp, hg_int, ?_⟩
  have houter_int : IntegrableOn (fun s : ℝ ↦ ∫ y : ℝ, g (s, y)) (Ioi 0) :=
    by rw [posHalfLineSpaceTimeMeasure_def] at hg_int; exact hg_int.integral_prod_left
  rw [← Ioc_union_Ioi_eq_Ioi t.2.1.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (houter_int.mono_set Ioc_subset_Ioi_self) (houter_int.mono_set (Ioi_subset_Ioi t.2.1.le))]
  have hhi0 : ∫ s in Ioi t.1, ∫ y : ℝ, g (s, y) = 0 := setIntegral_eq_zero_of_forall_eq_zero
    fun s hs ↦ by simp [hg_out s _ fun h ↦ not_lt.mpr (le_of_lt hs) h.2]
  have h_rhs_int : IntegrableOn (fun s : ℝ ↦ lam ^ 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
      lineHeatKernel α t.1 x ^ 2 * (Real.sqrt (t.1 / ((t.1 - s) * s)) * f s)) (Ioc 0 t.1) :=
    (hf_int t.1 t.2).const_mul _
  rw [hhi0, add_zero, ← MeasureTheory.integral_const_mul, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_mono_on ((houter_int.mono_set Ioc_subset_Ioi_self).mono_set Ioo_subset_Ioc_self)
    (h_rhs_int.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo hg_y_le

/-- Predictability of `lineNarrowWedgeMildIntegrand α lam U t x` for any measurable adapted
`C(Ioc 0 T, C(ℝ, ℝ))`-valued process `U` satisfying the Gaussian `L^2` envelope
$\mathbb{E}[U(s, y)^2] \le M G_\alpha(s, y)^2$. -/
theorem isLinePredictableWalshIntegrand_lineNarrowWedgeMildIntegrand
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ mΩ} {T α lam : ℝ} (hα : 0 < α)
    {U : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hUm : Measurable U)
    (hUad : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ U ω t x) =ᵐ[μ] Y)
    {M : ℝ} (hM : 0 ≤ M)
    (hU2 : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun ω ↦ U ω s y) 2 μ ∧ ∫ ω, (U ω s y) ^ 2 ∂μ ≤ M * lineHeatKernel α s.1 y ^ 2)
    (t : Ioc (0 : ℝ) T) (x : ℝ) :
    IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam U t x) := by
  let K : ℝ × ℝ → ℝ := fun z ↦
    if 0 < z.1 ∧ z.1 < t.1 then lam * lineHeatKernel α (t.1 - z.1) (x - z.2) else 0
  have hKm : Measurable K :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const))
      (measurable_const.mul ((measurable_lineHeatKernel_nw α).comp
        ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))))
      measurable_const
  have hKsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → K z = 0 := fun z hz ↦
    ite_eq_right fun h ↦ hz ⟨h.1, h.2.le.trans t.2.2⟩
  have hEq : lineNarrowWedgeMildIntegrand α lam U t x =
      fun z ω ↦ if hz : z.1 ∈ Ioc (0 : ℝ) T then K z * U ω ⟨z.1, hz⟩ z.2 else 0 := by
    ext z ω
    by_cases h : 0 < z.1 ∧ z.1 < t.1
    · have hz : z.1 ∈ Ioc (0 : ℝ) T := ⟨h.1, h.2.le.trans t.2.2⟩
      rw [lineNarrowWedgeMildIntegrand_of_mem α lam U t x h]; simp [K, h, hz]
    · rw [lineNarrowWedgeMildIntegrand_of_not_mem α lam U h]
      by_cases hz : z.1 ∈ Ioc (0 : ℝ) T <;> simp [K, h, hz]
  rw [hEq]
  refine isLinePredictableWalshIntegrand_of_continuous_adapted_Ioc hUm hUad hKm hKsupp ?_
  rw [← hEq]
  have hU_mom : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun ω ↦ U ω s y) ((2 * 1 : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ 1 (fun ω ↦ U ω s y) ≤ M * lineHeatKernel α s.1 y ^ 2 :=
    fun s y ↦ ⟨(hU2 s y).1, by rw [lpSqNorm_one]; exact (hU2 s y).2⟩
  obtain ⟨_, hg_int, _⟩ := integrable_minkowski_lineNarrowWedgeMildIntegrand (μ := μ) hα hUm
    (p := 1) le_rfl (fun _ _ ↦ hM) (fun s hs ↦ integrableOn_sqrt_volterra_const hs.1 M)
    hU_mom t x
  have h_asm : AEStronglyMeasurable
      (Function.uncurry (lineNarrowWedgeMildIntegrand α lam U t x))
      (posHalfLineSpaceTimeMeasure.prod μ) :=
    (measurable_uncurry_lineNarrowWedgeMildIntegrand α lam hUm t x).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq h_asm).mpr ?_
  have hmeas_sq : AEStronglyMeasurable (fun zω : (ℝ × ℝ) × Ω ↦
      (lineNarrowWedgeMildIntegrand α lam U t x zω.1 zω.2) ^ 2)
      (posHalfLineSpaceTimeMeasure.prod μ) := h_asm.pow 2
  refine (integrable_prod_iff hmeas_sq).mpr ⟨.of_forall fun z ↦ ?_, ?_⟩
  · by_cases hz : 0 < z.1 ∧ z.1 < t.1
    · have hsT : z.1 ∈ Ioc 0 T := ⟨hz.1, hz.2.le.trans t.2.2⟩
      have hcongr : (fun ω ↦ (lineNarrowWedgeMildIntegrand α lam U t x z ω) ^ 2) =
          fun ω ↦ (lam * lineHeatKernel α (t.1 - z.1) (x - z.2)) ^ 2 *
            (U ω ⟨z.1, hsT⟩ z.2) ^ 2 := by
        ext ω; rw [lineNarrowWedgeMildIntegrand_of_mem α lam U t x hz, mul_pow]
      rw [hcongr]; exact (hU2 ⟨z.1, hsT⟩ z.2).1.integrable_sq.const_mul _
    · have hcongr : (fun ω ↦ (lineNarrowWedgeMildIntegrand α lam U t x z ω) ^ 2) = 0 := by
        ext ω; simp [lineNarrowWedgeMildIntegrand_of_not_mem α lam U hz]
      rw [hcongr]; exact integrable_zero _ _ μ
  · simp_rw [Real.norm_of_nonneg (sq_nonneg _), ← lpSqNorm_one μ]
    exact hg_int

/-- Walsh BDG/Minkowski `L^{2p}` membership and Volterra moment bound for the narrow-wedge mild
integral `J (lineNarrowWedgeMildIntegrand α lam U t x)`. -/
theorem memLp_and_lpNorm_walsh_lineNarrowWedgeMildIntegrand
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α lam : ℝ} (hα : 0 < α) (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {U : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hUm : Measurable U)
    {p : ℕ} (hp : 1 ≤ p)
    {f : ℝ → ℝ} (hf_nn : ∀ s ∈ Ioc 0 T, 0 ≤ f s)
    (hf_int : ∀ t ∈ Ioc 0 T, IntegrableOn (fun s ↦ Real.sqrt (t / ((t - s) * s)) * f s)
      (Ioc 0 t))
    (hU_mom : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun ω ↦ U ω s y) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ p (fun ω ↦ U ω s y) ≤ f s.1 * lineHeatKernel α s.1 y ^ 2)
    {t : Ioc (0 : ℝ) T} {x : ℝ}
    (hH_pred : IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam U t x)) :
    MemLp (J (lineNarrowWedgeMildIntegrand α lam U t x)) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
    lpSqNorm μ p (J (lineNarrowWedgeMildIntegrand α lam U t x)) ≤
      nwKernelConst α lam p * (∫ s in Ioc 0 t.1, Real.sqrt (t.1 / ((t.1 - s) * s)) * f s) *
        lineHeatKernel α t.1 x ^ 2 := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨hH_lp, h_rhs, hint_le⟩ := integrable_minkowski_lineNarrowWedgeMildIntegrand
    hα hUm hp hf_nn hf_int hU_mom t x
  refine ⟨IsLineWalshIntegralFor.memLp_two_mul_of_minkowski hJ hH_pred hp hH_lp h_rhs, ?_⟩
  have hmink : lpSqNorm μ p (J (lineNarrowWedgeMildIntegrand α lam U t x)) ≤
      walshBdgConst p ^ (1 / (p : ℝ)) * ∫ s in Ioi (0 : ℝ), ∫ y : ℝ,
        lpSqNorm μ p (lineNarrowWedgeMildIntegrand α lam U t x (s, y)) :=
    IsLineWalshIntegralFor.lpNorm_two_mul_le_minkowski_iterated hJ hH_pred hp hH_lp h_rhs
  have hbdg_nn : 0 ≤ walshBdgConst p ^ (1 / (p : ℝ)) :=
    Real.rpow_nonneg (walshBdgConst_pos p).le _
  refine hmink.trans ((mul_le_mul_of_nonneg_left hint_le hbdg_nn).trans_eq ?_)
  rw [nwKernelConst_def]; ring

end NarrowWedgeWalshMoments

/-! ### `L^{12}` Space-Time Kolmogorov Increment Bound for Narrow-Wedge Mild Integrands -/

section NarrowWedgeKolmogorovIncrement

private lemma integrableOn_green_inc_sq_mul {α : ℝ} (hα : 0 < α) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₁₂ : t₁ ≤ t₂) (x₁ x₂ : ℝ) :
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      (lineHeatKernel α (t₂ - r) (x₂ - y) - lineHeatKernel α (t₁ - r) (x₁ - y)) ^ 2 *
        lineHeatKernel α r y ^ 2) (Ioc 0 t₁) ∧
    IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      lineHeatKernel α (t₂ - r) (x₂ - y) ^ 2 * lineHeatKernel α r y ^ 2) (Ioc t₁ t₂) := by
  have hm_sub : Measurable (fun p : ℝ × ℝ ↦
      (lineHeatKernel α (t₂ - p.1) (x₂ - p.2) - lineHeatKernel α (t₁ - p.1) (x₁ - p.2)) ^ 2 *
        lineHeatKernel α p.1 p.2 ^ 2) :=
    (((measurable_lineHeatKernel_nw α).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))).sub
      ((measurable_lineHeatKernel_nw α).comp
        ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))
      |>.pow_const 2).mul ((measurable_lineHeatKernel_nw α).pow_const 2)
  have hi_single : ∀ {t : ℝ} (ht : 0 < t) (x : ℝ), IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      lineHeatKernel α (t - r) (x - y) ^ 2 * lineHeatKernel α r y ^ 2) (Ioc 0 t) := by
    intro t ht x
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hi : IntegrableOn (fun r : ℝ ↦ (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        lineHeatKernel α t x ^ 2 * (Real.sqrt (t / ((t - r) * r)) * 1)) (Ioo 0 t) :=
      ((integrableOn_sqrt_volterra_const ht 1).mono_set Ioo_subset_Ioc_self).const_mul _
    exact hi.congr_fun (fun r hr ↦ by rw [integral_lineHeatKernel_sq_conv hα hr.1 hr.2 x]; ring)
      measurableSet_Ioo
  have h1 : IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ,
      (lineHeatKernel α (t₂ - r) (x₂ - y) - lineHeatKernel α (t₁ - r) (x₁ - y)) ^ 2 *
        lineHeatKernel α r y ^ 2) (Ioc 0 t₁) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hdom := (((hi_single ht₁ x₁).mono_set Ioo_subset_Ioc_self).const_mul 2).add
      (((hi_single (ht₁.trans_le ht₁₂) x₂).mono_set
        (Ioo_subset_Ioo_right ht₁₂ |>.trans Ioo_subset_Ioc_self)).const_mul 2)
    refine hdom.mono' hm_sub.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hi1 := (integrable_lineHeatKernel_sq_mul_sq hα hr.1 hr.2 x₁).const_mul 2
    have hi2 := (integrable_lineHeatKernel_sq_mul_sq hα hr.1 (hr.2.trans_le ht₁₂) x₂).const_mul 2
    have hpt : ∀ y, (lineHeatKernel α (t₂ - r) (x₂ - y) - lineHeatKernel α (t₁ - r) (x₁ - y)) ^ 2 *
        lineHeatKernel α r y ^ 2 ≤
        2 * (lineHeatKernel α (t₁ - r) (x₁ - y) ^ 2 * lineHeatKernel α r y ^ 2) +
          2 * (lineHeatKernel α (t₂ - r) (x₂ - y) ^ 2 * lineHeatKernel α r y ^ 2) := fun y ↦ by
      have hsq : (lineHeatKernel α (t₂ - r) (x₂ - y) - lineHeatKernel α (t₁ - r) (x₁ - y)) ^ 2 ≤
          2 * lineHeatKernel α (t₁ - r) (x₁ - y) ^ 2 + 2 * lineHeatKernel α (t₂ - r) (x₂ - y) ^ 2 :=
        by nlinarith [sq_nonneg (lineHeatKernel α (t₂ - r) (x₂ - y) +
          lineHeatKernel α (t₁ - r) (x₁ - y))]
      nlinarith [sq_nonneg (lineHeatKernel α r y)]
    have hsub_y : Integrable (fun y ↦ (lineHeatKernel α (t₂ - r) (x₂ - y) -
        lineHeatKernel α (t₁ - r) (x₁ - y)) ^ 2 * lineHeatKernel α r y ^ 2) :=
      (hi1.add hi2).mono' (hm_sub.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt y)
    calc ∫ y, (lineHeatKernel α (t₂ - r) (x₂ - y) - lineHeatKernel α (t₁ - r) (x₁ - y)) ^ 2 *
          lineHeatKernel α r y ^ 2
      _ ≤ ∫ y, (2 * (lineHeatKernel α (t₁ - r) (x₁ - y) ^ 2 * lineHeatKernel α r y ^ 2) +
            2 * (lineHeatKernel α (t₂ - r) (x₂ - y) ^ 2 * lineHeatKernel α r y ^ 2)) :=
          integral_mono hsub_y (hi1.add hi2) hpt
      _ = ((fun x ↦ 2 * ∫ y, lineHeatKernel α (t₁ - x) (x₁ - y) ^ 2 * lineHeatKernel α x y ^ 2) +
            fun x ↦ 2 * ∫ y, lineHeatKernel α (t₂ - x) (x₂ - y) ^ 2 *
              lineHeatKernel α x y ^ 2) r := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]; rfl
  exact ⟨h1, (hi_single (ht₁.trans_le ht₁₂) x₂).mono_set (Ioc_subset_Ioc_left ht₁.le)⟩

private lemma narrowWedge_increment_ordered_lpSqNorm {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} {α lam ε R C_inc M : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hM : 0 ≤ M) (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (hInc : ∀ s ∈ Icc ε T, ∀ t ∈ Icc ε T, s ≤ t → ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R,
      (∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
        (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x' - y)) ^ 2 *
          lineHeatKernel α r y ^ 2) +
      (∫ r in Ioc s t, ∫ y : ℝ,
        lineHeatKernel α (t - r) (x - y) ^ 2 * lineHeatKernel α r y ^ 2) ≤
        C_inc * (Real.sqrt (t - s) + |x - x'|))
    {U : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))} (hUm : Measurable U)
    (hU_pred : ∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam U t x))
    (hU_12 : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun ω ↦ U ω s y) ((2 * 6 : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ 6 (fun ω ↦ U ω s y) ≤ M * lineHeatKernel α s.1 y ^ 2)
    {s t : ℝ} (hs : s ∈ Icc ε T) (ht : t ∈ Icc ε T) (hst : s ≤ t)
    {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc (-R) R) (hy₂ : y₂ ∈ Icc (-R) R) :
    lpSqNorm μ 6 (fun ω ↦
      J (lineNarrowWedgeMildIntegrand α lam U ⟨t, ⟨hε.trans_le ht.1, ht.2⟩⟩ y₂) ω -
      J (lineNarrowWedgeMildIntegrand α lam U ⟨s, ⟨hε.trans_le hs.1, hs.2⟩⟩ y₁) ω) ≤
      (walshBdgConst 6 ^ (1 / (6 : ℝ)) * lam ^ 2 * M * C_inc) *
        (Real.sqrt (t - s) + |y₂ - y₁|) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let ts : Ioc (0 : ℝ) T := ⟨s, ⟨hε.trans_le hs.1, hs.2⟩⟩
  let tt : Ioc (0 : ℝ) T := ⟨t, ⟨hε.trans_le ht.1, ht.2⟩⟩
  let Hs := lineNarrowWedgeMildIntegrand α lam U ts y₁
  let Ht := lineNarrowWedgeMildIntegrand α lam U tt y₂
  let ΔH := Ht - Hs
  have hΔH_pred : IsLinePredictableWalshIntegrand μ ℱ T ΔH :=
    isLinePredictableWalshIntegrand_sub (hU_pred tt y₂) (hU_pred ts y₁)
  obtain ⟨hHs_lp, hHs_int, _⟩ := integrable_minkowski_lineNarrowWedgeMildIntegrand hα hUm
    (p := 6) (by norm_num) (fun _ _ ↦ hM)
    (fun r hr ↦ integrableOn_sqrt_volterra_const hr.1 M) hU_12 ts y₁
  obtain ⟨hHt_lp, hHt_int, _⟩ := integrable_minkowski_lineNarrowWedgeMildIntegrand hα hUm
    (p := 6) (by norm_num) (fun _ _ ↦ hM)
    (fun r hr ↦ integrableOn_sqrt_volterra_const hr.1 M) hU_12 tt y₂
  have hΔH_lp : ∀ z, MemLp (ΔH z) ((2 * 6 : ℕ) : ℝ≥0∞) μ := fun z ↦ (hHt_lp z).sub (hHs_lp z)
  let g : ℝ × ℝ → ℝ := fun z ↦ lpSqNorm μ 6 (ΔH z)
  have hΔH_m : Measurable (fun p : (ℝ × ℝ) × Ω ↦ |ΔH p.1 p.2| ^ (2 * 6)) :=
    (continuous_abs.measurable.comp
      ((measurable_uncurry_lineNarrowWedgeMildIntegrand α lam hUm tt y₂).sub
        (measurable_uncurry_lineNarrowWedgeMildIntegrand α lam hUm ts y₁))).pow_const (2 * 6)
  have hg_meas : Measurable g := (hΔH_m.stronglyMeasurable.integral_prod_right
    (f := fun z ω ↦ |ΔH z ω| ^ (2 * 6))).measurable.pow_const (1 / (6 : ℝ))
  have hg_dom : Integrable g posHalfLineSpaceTimeMeasure := by
    refine ((hHt_int.const_mul 2).add (hHs_int.const_mul 2)).mono'
      hg_meas.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ 6 _)]
    exact lpSqNorm_sub_le (by norm_num) (hHt_lp z) (hHs_lp z)
  have hbdg : lpSqNorm μ 6 (J ΔH) ≤
      walshBdgConst 6 ^ (1 / (6 : ℝ)) * ∫ r in Ioi (0 : ℝ), ∫ y, g (r, y) :=
    IsLineWalshIntegralFor.lpNorm_two_mul_le_minkowski_iterated hJ hΔH_pred (p := 6)
      (by norm_num) hΔH_lp hg_dom
  rw [lpSqNorm_congr_ae 6
    (IsLineWalshIntegralFor.map_sub hJ (hU_pred tt y₂) (hU_pred ts y₁))] at hbdg
  have hg_outer_int : IntegrableOn (fun r : ℝ ↦ ∫ y : ℝ, g (r, y)) (Ioi 0) :=
    by rw [posHalfLineSpaceTimeMeasure_def] at hg_dom; exact hg_dom.integral_prod_left
  have hg_pt_le : ∀ (r : ℝ) (hr0 : 0 < r) (hrt : r < t) (y c : ℝ),
      (ΔH (r, y) = fun ω ↦ c * U ω ⟨r, ⟨hr0, hrt.le.trans ht.2⟩⟩ y) →
      g (r, y) ≤ c ^ 2 * (M * lineHeatKernel α r y ^ 2) := fun r hr0 hrt y c hc ↦ by
    dsimp only [g]; rw [hc, lpSqNorm_smul μ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (hU_12 ⟨r, ⟨hr0, hrt.le.trans ht.2⟩⟩ y).2 (sq_nonneg c)
  have hg_pt1 : ∀ r ∈ Ioo (0 : ℝ) s, ∀ y, g (r, y) ≤ lam ^ 2 * M *
      ((lineHeatKernel α (t - r) (y₂ - y) - lineHeatKernel α (s - r) (y₁ - y)) ^ 2 *
        lineHeatKernel α r y ^ 2) := fun r hr y ↦ by
    refine (hg_pt_le r hr.1 (hr.2.trans_le hst) y
      (lam * (lineHeatKernel α (t - r) (y₂ - y) - lineHeatKernel α (s - r) (y₁ - y)))
      (funext fun ω ↦ ?_)).trans_eq (by ring)
    change lineNarrowWedgeMildIntegrand α lam U tt y₂ (r, y) ω -
      lineNarrowWedgeMildIntegrand α lam U ts y₁ (r, y) ω = _
    rw [lineNarrowWedgeMildIntegrand_of_mem α lam U tt y₂ (⟨hr.1, hr.2.trans_le hst⟩ :
        0 < r ∧ r < tt.1),
      lineNarrowWedgeMildIntegrand_of_mem α lam U ts y₁ (⟨hr.1, hr.2⟩ : 0 < r ∧ r < ts.1)]
    ring
  have hg_pt2 : ∀ r ∈ Ioo s t, ∀ y, g (r, y) ≤ lam ^ 2 * M *
      (lineHeatKernel α (t - r) (y₂ - y) ^ 2 * lineHeatKernel α r y ^ 2) := fun r hr y ↦ by
    have hr0 : 0 < r := (hε.trans_le hs.1).trans hr.1
    have hnot : ¬ (0 < r ∧ r < ts.1) := fun h ↦ not_lt.mpr hr.1.le h.2
    refine (hg_pt_le r hr0 hr.2 y (lam * lineHeatKernel α (t - r) (y₂ - y))
      (funext fun ω ↦ ?_)).trans_eq (by ring)
    change lineNarrowWedgeMildIntegrand α lam U tt y₂ (r, y) ω -
      lineNarrowWedgeMildIntegrand α lam U ts y₁ (r, y) ω = _
    rw [lineNarrowWedgeMildIntegrand_of_mem α lam U tt y₂ (⟨hr0, hr.2⟩ : 0 < r ∧ r < tt.1),
      lineNarrowWedgeMildIntegrand_of_not_mem α lam U hnot, sub_zero]
  obtain ⟨hi_green1, hi_green2⟩ :=
    integrableOn_green_inc_sq_mul hα (hε.trans_le hs.1) hst y₁ y₂
  have hg_split : ∫ r in Ioi (0 : ℝ), ∫ y, g (r, y) =
      (∫ r in Ioc (0 : ℝ) s, ∫ y, g (r, y)) + ∫ r in Ioc s t, ∫ y, g (r, y) := by
    have hs0 : 0 ≤ s := (hε.trans_le hs.1).le; have ht0 : 0 ≤ t := hs0.trans hst
    rw [← Ioc_union_Ioi_eq_Ioi ht0, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_outer_int.mono_set Ioc_subset_Ioi_self) (hg_outer_int.mono_set (Ioi_subset_Ioi ht0))]
    have hhi0 : ∫ r in Ioi t, ∫ y, g (r, y) = 0 := setIntegral_eq_zero_of_forall_eq_zero
      fun r hr ↦ by
        have h1 : ¬ (0 < r ∧ r < tt.1) := fun h ↦ not_lt.mpr (le_of_lt hr) h.2
        have h2 : ¬ (0 < r ∧ r < ts.1) := fun h ↦ not_lt.mpr (hst.trans (le_of_lt hr)) h.2
        have hg0 : ∀ y, g (r, y) = 0 := fun y ↦ by
          have h0 : ΔH (r, y) = 0 := funext fun ω ↦ by
            change lineNarrowWedgeMildIntegrand α lam U tt y₂ (r, y) ω -
              lineNarrowWedgeMildIntegrand α lam U ts y₁ (r, y) ω = 0
            rw [lineNarrowWedgeMildIntegrand_of_not_mem α lam U h1,
              lineNarrowWedgeMildIntegrand_of_not_mem α lam U h2, sub_zero]
          dsimp only [g]; rw [h0, lpSqNorm_zero μ (by norm_num)]
        simp [hg0]
    rw [hhi0, add_zero, ← Ioc_union_Ioc_eq_Ioc hs0 hst,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_outer_int.mono_set Ioc_subset_Ioi_self)
        (hg_outer_int.mono_set fun x (hx : x ∈ Ioc s t) ↦ hs0.trans_lt hx.1)]
  have hg_piece : ∀ {a b : ℝ} {F : ℝ → ℝ → ℝ}, IntegrableOn (fun r ↦ ∫ y, F r y) (Ioc a b) →
      IntegrableOn (fun r ↦ ∫ y, g (r, y)) (Ioo a b) →
      (∀ r ∈ Ioo a b,
        Integrable (fun y ↦ lam ^ 2 * M * F r y) ∧ ∀ y, g (r, y) ≤ lam ^ 2 * M * F r y) →
      ∫ r in Ioc a b, ∫ y, g (r, y) ≤ lam ^ 2 * M * ∫ r in Ioc a b, ∫ y, F r y := by
    intro a b F hF_int hg_ab hpt
    have hiF : IntegrableOn (fun r ↦ lam ^ 2 * M * ∫ y, F r y) (Ioc a b) := hF_int.const_mul _
    rw [← MeasureTheory.integral_const_mul, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on hg_ab (hiF.mono_set Ioo_subset_Ioc_self)
      measurableSet_Ioo fun r hr ↦ ?_
    obtain ⟨hdom_y, hpt_y⟩ := hpt r hr
    have hg_y : Integrable (fun y ↦ g (r, y)) := hdom_y.mono'
      (hg_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun y ↦ by rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ 6 _)]; exact hpt_y y)
    simpa only [MeasureTheory.integral_const_mul] using integral_mono hg_y hdom_y hpt_y
  have hg1_int := hg_piece hi_green1
    ((hg_outer_int.mono_set Ioc_subset_Ioi_self).mono_set Ioo_subset_Ioc_self) fun r hr ↦ by
    have h1 := (integrable_lineHeatKernel_sq_mul_sq hα hr.1 hr.2 y₁).const_mul 2
    have h2 := (integrable_lineHeatKernel_sq_mul_sq hα hr.1 (hr.2.trans_le hst) y₂).const_mul 2
    have hm_y : Measurable (fun y : ℝ ↦ lam ^ 2 * M * ((lineHeatKernel α (t - r) (y₂ - y) -
        lineHeatKernel α (s - r) (y₁ - y)) ^ 2 * lineHeatKernel α r y ^ 2)) :=
      measurable_const.mul (((((measurable_lineHeatKernel_nw α).comp
        (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
        ((measurable_lineHeatKernel_nw α).comp (measurable_const.prodMk
          (measurable_const.sub measurable_id)))).pow_const 2).mul
        (((measurable_lineHeatKernel_nw α).comp
          (measurable_const.prodMk measurable_id)).pow_const 2))
    refine ⟨((h1.add h2).const_mul (lam ^ 2 * M)).mono' hm_y.aestronglyMeasurable
        (.of_forall fun y ↦ ?_), hg_pt1 r hr⟩
    rw [Real.norm_of_nonneg (by positivity)]; dsimp only [Pi.add_apply]
    have hsq : (lineHeatKernel α (t - r) (y₂ - y) - lineHeatKernel α (s - r) (y₁ - y)) ^ 2 ≤
        2 * lineHeatKernel α (s - r) (y₁ - y) ^ 2 + 2 * lineHeatKernel α (t - r) (y₂ - y) ^ 2 := by
      nlinarith [sq_nonneg (lineHeatKernel α (t - r) (y₂ - y) +
        lineHeatKernel α (s - r) (y₁ - y))]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
      (by positivity)).trans_eq (by ring)
  have hg2_int := hg_piece hi_green2
    ((hg_outer_int.mono_set fun x (hx : x ∈ Ioc s t) ↦
      lt_trans (hε.trans_le hs.1) hx.1).mono_set Ioo_subset_Ioc_self) fun r hr ↦
    ⟨(integrable_lineHeatKernel_sq_mul_sq hα
      (lt_trans (hε.trans_le hs.1) hr.1) hr.2 y₂).const_mul _, hg_pt2 r hr⟩
  calc lpSqNorm μ 6 (fun ω ↦ J Ht ω - J Hs ω)
    _ ≤ walshBdgConst 6 ^ (1 / (6 : ℝ)) * ∫ r in Ioi (0 : ℝ), ∫ y, g (r, y) := hbdg
    _ = walshBdgConst 6 ^ (1 / (6 : ℝ)) * ((∫ r in Ioc (0 : ℝ) s, ∫ y, g (r, y)) +
          ∫ r in Ioc s t, ∫ y, g (r, y)) := by rw [hg_split]
    _ ≤ walshBdgConst 6 ^ (1 / (6 : ℝ)) * (lam ^ 2 * M * ((∫ r in Ioc (0 : ℝ) s, ∫ y,
          (lineHeatKernel α (t - r) (y₂ - y) - lineHeatKernel α (s - r) (y₁ - y)) ^ 2 *
            lineHeatKernel α r y ^ 2) + ∫ r in Ioc s t, ∫ y,
          lineHeatKernel α (t - r) (y₂ - y) ^ 2 * lineHeatKernel α r y ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (walshBdgConst_pos 6).le _)
    _ ≤ walshBdgConst 6 ^ (1 / (6 : ℝ)) *
          (lam ^ 2 * M * (C_inc * (Real.sqrt (t - s) + |y₂ - y₁|))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hInc s hs t ht hst y₂ hy₂ y₁ hy₁) (by positivity))
          (Real.rpow_nonneg (walshBdgConst_pos 6).le _)
    _ = (walshBdgConst 6 ^ (1 / (6 : ℝ)) * lam ^ 2 * M * C_inc) *
          (Real.sqrt (t - s) + |y₂ - y₁|) := by ring

/-- Uniform anisotropic `L^{12}` space-time Kolmogorov increment bound on each exhausting compact
rectangle `[T / (k + 2), T] × [-(k + 1), k + 1]` for narrow-wedge Walsh mild integrals, uniform
over all measurable adapted processes `U` with `L^{12}` Gaussian envelope `M * G_α(s, y)^2`. -/
theorem exists_kolmogorov_increment_bound_lineNarrowWedgeMildIntegrand
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α lam : ℝ} (hα : 0 < α) (hT : 0 < T) (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {M : ℝ} (hM : 0 ≤ M) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {U : Ω → C(Ioc (0 : ℝ) T, C(ℝ, ℝ))}, Measurable U →
        (∀ (t : Ioc (0 : ℝ) T) (x : ℝ),
          IsLinePredictableWalshIntegrand μ ℱ T (lineNarrowWedgeMildIntegrand α lam U t x)) →
        (∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
          MemLp (fun ω ↦ U ω s y) ((2 * 6 : ℕ) : ℝ≥0∞) μ ∧
          lpSqNorm μ 6 (fun ω ↦ U ω s y) ≤ M * lineHeatKernel α s.1 y ^ 2) →
        ∀ {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc (T / ((k : ℝ) + 2)) T)
          (ht₂ : t₂ ∈ Icc (T / ((k : ℝ) + 2)) T),
        ∀ x₁ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
        ∀ x₂ ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ),
          ∫ ω, |J (lineNarrowWedgeMildIntegrand α lam U
              ⟨t₁, ⟨(div_pos hT (by positivity)).trans_le ht₁.1, ht₁.2⟩⟩ x₁) ω -
            J (lineNarrowWedgeMildIntegrand α lam U
              ⟨t₂, ⟨(div_pos hT (by positivity)).trans_le ht₂.1, ht₂.2⟩⟩ x₂) ω| ^
              (12 : ℝ) ∂μ ≤ C * (|t₁ - t₂| ^ (3 : ℝ) + |x₁ - x₂| ^ (6 : ℝ)) := by
  let ε : ℝ := T / ((k : ℝ) + 2); let R : ℝ := ((k + 1 : ℕ) : ℝ)
  have hε : 0 < ε := div_pos hT (by positivity)
  have hεT : ε ≤ T := div_le_self hT.le (by linarith : (1 : ℝ) ≤ (k : ℝ) + 2)
  obtain ⟨C_inc, hC_inc, hInc⟩ :=
    exists_narrowWedge_green_increment_bound hα hε hεT (R := R) (by positivity)
  let C_box : ℝ := walshBdgConst 6 ^ (1 / (6 : ℝ)) * lam ^ 2 * M * C_inc
  have hC_box : 0 ≤ C_box :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (walshBdgConst_pos 6).le _)
      (sq_nonneg lam)) hM) hC_inc.le
  refine ⟨64 * C_box ^ 6, by positivity, fun {U} hUm hU_pred hU_12 {t₁ t₂} ht₁ ht₂
      x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hordered : ∀ {s t : ℝ} (hs : s ∈ Icc ε T) (ht : t ∈ Icc ε T) (hst : s ≤ t)
      {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc (-R) R) (hy₂ : y₂ ∈ Icc (-R) R),
      ∫ ω, |J (lineNarrowWedgeMildIntegrand α lam U ⟨t, ⟨hε.trans_le ht.1, ht.2⟩⟩ y₂) ω -
        J (lineNarrowWedgeMildIntegrand α lam U ⟨s, ⟨hε.trans_le hs.1, hs.2⟩⟩ y₁) ω| ^
          (12 : ℝ) ∂μ ≤
        (64 * C_box ^ 6) * (|s - t| ^ (3 : ℝ) + |y₁ - y₂| ^ (6 : ℝ)) := by
    intro s t hs ht hst y₁ y₂ hy₁ hy₂
    have hcomb := narrowWedge_increment_ordered_lpSqNorm hα hε hM hJ hInc hUm hU_pred hU_12
      hs ht hst hy₁ hy₂
    have hpow6 := pow_le_pow_left₀ (lpSqNorm_nonneg μ 6 _) hcomb 6
    let u := Real.sqrt (t - s); let v := |y₂ - y₁|
    have h6 : (u + v) ^ 6 ≤ 64 * (|s - t| ^ (3 : ℝ) + |y₁ - y₂| ^ (6 : ℝ)) := by
      have ha : (u + v) ^ 6 ≤ 64 * (u ^ 6 + v ^ 6) := by
        have h1 : u + v ≤ 2 * max u v := by linarith [le_max_left u v, le_max_right u v]
        calc (u + v) ^ 6 ≤ (2 * max u v) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
          _ = 64 * (max u v) ^ 6 := by ring
          _ ≤ 64 * (u ^ 6 + v ^ 6) := mul_le_mul_of_nonneg_left (by
              rcases le_total u v with h | h
              · rw [max_eq_right h]; linarith [show 0 ≤ u ^ 6 by positivity]
              · rw [max_eq_left h]; linarith [show 0 ≤ v ^ 6 by positivity]) (by norm_num)
      have hu6 : u ^ 6 = |s - t| ^ (3 : ℝ) := by
        dsimp only [u]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hst),
          show t - s = |s - t| by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]]; norm_num
      have hv6 : v ^ 6 = |y₁ - y₂| ^ (6 : ℝ) := by
        dsimp only [v]; rw [abs_sub_comm, ← Real.rpow_natCast]; norm_num
      rwa [hu6, hv6] at ha
    have hrhs : (C_box * (u + v)) ^ 6 ≤
        (64 * C_box ^ 6) * (|s - t| ^ (3 : ℝ) + |y₁ - y₂| ^ (6 : ℝ)) := by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_left h6 (pow_nonneg hC_box 6)).trans_eq (by ring)
    have h12 : (fun ω ↦
        |J (lineNarrowWedgeMildIntegrand α lam U ⟨t, ⟨hε.trans_le ht.1, ht.2⟩⟩ y₂) ω -
          J (lineNarrowWedgeMildIntegrand α lam U ⟨s, ⟨hε.trans_le hs.1, hs.2⟩⟩ y₁) ω| ^
            (12 : ℝ)) =
        fun ω ↦ |J (lineNarrowWedgeMildIntegrand α lam U ⟨t, ⟨hε.trans_le ht.1, ht.2⟩⟩ y₂) ω -
          J (lineNarrowWedgeMildIntegrand α lam U ⟨s, ⟨hε.trans_le hs.1, hs.2⟩⟩ y₁) ω| ^
            (2 * 6) := by
      ext ω; rw [← Real.rpow_natCast]; norm_num
    rw [h12, integral_abs_pow_eq_lpSqNorm_pow (p := 6) (by norm_num)]
    exact hpow6.trans hrhs
  rcases le_total t₁ t₂ with h12 | h21
  · exact le_trans (le_of_eq (integral_congr_ae (.of_forall fun ω ↦ by rw [abs_sub_comm])))
      (hordered ht₁ ht₂ h12 hx₁ hx₂)
  · rw [abs_sub_comm t₁ t₂, abs_sub_comm x₁ x₂]; exact hordered ht₂ ht₁ h21 hx₂ hx₁

end NarrowWedgeKolmogorovIncrement

/-! ### standard Lean axioms Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Under standard Lean axioms, witness applying predictability and the `L^{2p}` Walsh moment
bound to the
deterministic narrow-wedge caloric trajectory `lineNarrowWedgeCaloricPath α T`. -/
theorem memLp_and_lpNorm_walsh_lineNarrowWedgeCaloricPath
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    {α : ℝ} (hα : 0 < α) (hJ : IsLineWalshIntegralFor μ ℱ T W J) (lam : ℝ)
    {p : ℕ} (hp : 1 ≤ p) (t : Ioc (0 : ℝ) T) (x : ℝ) :
    IsLinePredictableWalshIntegrand μ ℱ T
        (lineNarrowWedgeMildIntegrand α lam (fun _ ↦ lineNarrowWedgeCaloricPath α T) t x) ∧
    MemLp (J (lineNarrowWedgeMildIntegrand α lam (fun _ ↦ lineNarrowWedgeCaloricPath α T) t x))
        ((2 * p : ℕ) : ℝ≥0∞) μ ∧
    lpSqNorm μ p
        (J (lineNarrowWedgeMildIntegrand α lam (fun _ ↦ lineNarrowWedgeCaloricPath α T) t x)) ≤
      nwKernelConst α lam p * (Real.pi * Real.sqrt t.1) * lineHeatKernel α t.1 x ^ 2 := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hpred : IsLinePredictableWalshIntegrand μ ℱ T
      (lineNarrowWedgeMildIntegrand α lam (fun _ ↦ lineNarrowWedgeCaloricPath α T) t x) :=
    isLinePredictableWalshIntegrand_lineNarrowWedgeMildIntegrand hα measurable_const
      (fun _ _ ↦ ⟨_, measurable_const, EventuallyEq.rfl⟩) zero_le_one
      (fun s y ↦ ⟨memLp_const _, by simp [lineNarrowWedgeCaloricPath_apply hα]⟩) t x
  have hmom : ∀ (s : Ioc (0 : ℝ) T) (y : ℝ),
      MemLp (fun _ : Ω ↦ lineNarrowWedgeCaloricPath α T s y) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
      lpSqNorm μ p (fun _ : Ω ↦ lineNarrowWedgeCaloricPath α T s y) ≤
        (1 : ℝ) * lineHeatKernel α s.1 y ^ 2 := fun s y ↦
    ⟨memLp_const _, by simp [lineNarrowWedgeCaloricPath_apply hα, lpSqNorm_const hp]⟩
  obtain ⟨hmem, hbound⟩ := memLp_and_lpNorm_walsh_lineNarrowWedgeMildIntegrand hα hJ
    measurable_const hp (fun _ _ ↦ zero_le_one)
    (fun s hs ↦ integrableOn_sqrt_volterra_const hs.1 1) hmom hpred
  rw [integral_mul_const, mul_one, integral_sqrt_volterra_one t.2.1] at hbound
  exact ⟨hpred, hmem, hbound⟩

/-- Concrete `[Nontrivial]` (under standard Lean axioms) non-vacuity witness for the narrow-wedge
predictability and
`L^{2p}` Walsh moment bounds applied to `lineNarrowWedgeCaloricPath 1 1`. -/
theorem exists_narrowWedge_caloric_walsh_moment_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ),
      IsLineWalshIntegralFor μ ℱ 1 W J ∧
      ∀ {p : ℕ}, 1 ≤ p → ∀ (t : Ioc (0 : ℝ) 1) (x : ℝ),
        IsLinePredictableWalshIntegrand μ ℱ 1
            (lineNarrowWedgeMildIntegrand 1 1 (fun _ ↦ lineNarrowWedgeCaloricPath 1 1) t x) ∧
        MemLp (J (lineNarrowWedgeMildIntegrand 1 1 (fun _ ↦ lineNarrowWedgeCaloricPath 1 1) t x))
            ((2 * p : ℕ) : ℝ≥0∞) μ ∧
        lpSqNorm μ p
            (J (lineNarrowWedgeMildIntegrand 1 1 (fun _ ↦ lineNarrowWedgeCaloricPath 1 1) t x)) ≤
          nwKernelConst 1 1 p * (Real.pi * Real.sqrt t.1) * lineHeatKernel 1 t.1 x ^ 2 := by
  obtain ⟨Ω, hNontriv, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{0} 1
  exact ⟨Ω, hNontriv, mΩ, μ, ℱ, W, J, hJ, fun hp t x ↦
    memLp_and_lpNorm_walsh_lineNarrowWedgeCaloricPath zero_lt_one hJ 1 hp t x⟩

end NonVacuityWitnesses

end ProbabilityTheory.SheCore
