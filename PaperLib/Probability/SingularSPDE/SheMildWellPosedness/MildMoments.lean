/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.HeatVolterra
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.SheWalshCalculus.SlabBdg

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.GreenIncrements
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.KolmogorovPatch
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.Predictable
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Bdg
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# `L^{2p}` Walsh Moment and Heat-Volterra Increment Estimates for the Whole-Line Mild SHE

Provides the squared $L^{2p}(\mu)$ norm functional `lpSqNorm`, predictability of the mild
heat-kernel integrand `lineSheMildIntegrand` for continuous adapted processes of exponential
growth, Walsh BDG/Minkowski Volterra moment bounds, and the $L^{12}$ space-time increment bound
used in the Picard iteration for the whole-line multiplicative stochastic heat equation.

## Main declarations

* `ProbabilityTheory.SheCore.lpSqNorm`: squared $L^{2p}(\mu)$ functional
  $(\int |f|^{2p}\,d\mu)^{1/p}$.
* `ProbabilityTheory.SheCore.isPredictable_mildIntegrand`: predictability of
  `lineSheMildIntegrand α lam Z t x` for measurable adapted `C([0, T], C(ℝ, ℝ))` processes with
  sub-exponential second-moment growth.
* `ProbabilityTheory.SheCore.lpSqNorm_walsh_mildIntegrand_sub_le`: Walsh BDG/Minkowski Volterra
  difference bound in `lpSqNorm μ p`.
* `ProbabilityTheory.SheCore.lpSqNorm_walsh_mildIntegrand_le`: single-process Walsh mild-integral
  `lpSqNorm μ p` bound.
* `ProbabilityTheory.SheCore.mild_increment_pow_12_le`: space-time $L^{12}$ increment bound on
  compact spatial intervals $[-R, R]$ for Kolmogorov patching.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace ProbabilityTheory.SheCore

/-! ### Squared `L^{2p}` Functional `lpSqNorm` -/

/-- Squared $L^{2p}(\mu)$ norm functional $(\int |f|^{2p}\,d\mu)^{1/p}$. -/
noncomputable def lpSqNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℕ)
    (f : Ω → ℝ) : ℝ :=
  (∫ ω, |f ω| ^ (2 * p) ∂μ) ^ (1 / (p : ℝ))

/-- Nonnegativity of `lpSqNorm`. -/
lemma lpSqNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℕ)
    (f : Ω → ℝ) : 0 ≤ lpSqNorm μ p f :=
  Real.rpow_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) _

/-- Almost-everywhere congruence for `lpSqNorm`. -/
lemma lpSqNorm_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (p : ℕ)
    {f g : Ω → ℝ} (h : f =ᵐ[μ] g) : lpSqNorm μ p f = lpSqNorm μ p g := by
  dsimp only [lpSqNorm]; rw [integral_congr_ae (h.mono fun _ hω ↦ by rw [hω])]

/-- `lpSqNorm` vanishes on the zero function for `p ≥ 1`. -/
@[simp]
lemma lpSqNorm_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ}
    (hp : 1 ≤ p) : lpSqNorm μ p (0 : Ω → ℝ) = 0 := by
  have h1 : (p : ℝ)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  simp [lpSqNorm, show 2 * p ≠ 0 by omega, h1]

/-- `lpSqNorm` on a constant function equals its square on a probability space. -/
lemma lpSqNorm_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℕ} (hp : 1 ≤ p) (c : ℝ) :
    lpSqNorm μ p (fun _ ↦ c) = c ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  simp only [lpSqNorm, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [pow_mul, sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg c),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Scalar homogeneity of `lpSqNorm`. -/
lemma lpSqNorm_smul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {p : ℕ}
    (hp : 1 ≤ p) (c : ℝ) (f : Ω → ℝ) :
    lpSqNorm μ p (fun ω ↦ c * f ω) = c ^ 2 * lpSqNorm μ p f := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hexp : (fun ω ↦ |c * f ω| ^ (2 * p)) = fun ω ↦ |c| ^ (2 * p) * |f ω| ^ (2 * p) := by
    ext ω; rw [abs_mul, mul_pow]
  rw [lpSqNorm, hexp, integral_const_mul,
    Real.mul_rpow (pow_nonneg (abs_nonneg _) _)
      (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _),
    pow_mul, sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg c),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  rfl

/-- Negation invariance of `lpSqNorm`. -/
@[simp]
lemma lpSqNorm_neg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (p : ℕ) (f : Ω → ℝ) :
    lpSqNorm μ p (-f) = lpSqNorm μ p f := by
  simp [lpSqNorm]

/-- At `p = 1`, `lpSqNorm` reduces to the second moment integral. -/
lemma lpSqNorm_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) :
    lpSqNorm μ 1 f = ∫ ω, f ω ^ 2 ∂μ := by
  simp [lpSqNorm, sq_abs]

/-- Integrability of `|f| ^ (2 * p)` from `MemLp f (2 * p) μ`. -/
lemma integrable_abs_pow_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℕ} (hp : 1 ≤ p) (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ) :
    Integrable (fun ω ↦ |f ω| ^ (2 * p)) μ := by
  have hp_pos : (0 : ℝ≥0∞) < ((2 * p : ℕ) : ℝ≥0∞) := by positivity
  simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using
    (integrable_norm_rpow_iff hf.aestronglyMeasurable hp_pos.ne'
      (ENNReal.natCast_ne_top _)).mpr hf

/-- Relation between `(eLpNorm f (2 * p) μ).toReal` and `Real.sqrt (lpSqNorm μ p f)`. -/
lemma eLpNorm_two_mul_toReal_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℕ} (hp : 1 ≤ p) (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ) :
    (eLpNorm f ((2 * p : ℕ) : ℝ≥0∞) μ).toReal = Real.sqrt (lpSqNorm μ p f) := by
  have hp2_pos : (0 : ℝ) < (2 * p : ℝ) := by positivity
  have hint := integrable_abs_pow_two_mul hp hf
  have hlint : ∫⁻ ω, ‖f ω‖ₑ ^ (2 * p : ℝ) ∂μ = ENNReal.ofReal (∫ ω, |f ω| ^ (2 * p) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, show (2 * p : ℝ) = ((2 * p : ℕ) : ℝ) by push_cast; rfl,
      ENNReal.rpow_natCast, ENNReal.ofReal_pow (abs_nonneg _)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by positivity) (ENNReal.natCast_ne_top _)
    hf.aestronglyMeasurable, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_ofNat, hlint,
    ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _),
    Real.sqrt_eq_rpow, lpSqNorm,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)]
  congr 1; field_simp

/-- `lpSqNorm μ p f` equals `‖hf.toLp f‖ ^ 2`. -/
lemma lpSqNorm_eq_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℕ} (hp : 1 ≤ p) (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ) :
    lpSqNorm μ p f = ‖hf.toLp f‖ ^ 2 := by
  rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp, eLpNorm_two_mul_toReal_eq hp hf,
    Real.sq_sqrt (lpSqNorm_nonneg μ p _)]

/-- Recovering `∫ |f| ^ (2 * p)` as `lpSqNorm μ p f ^ p`. -/
lemma integral_abs_pow_eq_lpSqNorm_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {p : ℕ} (hp : 1 ≤ p) :
    ∫ ω, |f ω| ^ (2 * p) ∂μ = lpSqNorm μ p f ^ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  rw [lpSqNorm, ← Real.rpow_natCast,
    ← Real.rpow_mul (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp_pos.ne', Real.rpow_one]

/-- Triangle-squared inequality for `lpSqNorm`. -/
lemma lpSqNorm_add_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
    (hp : 1 ≤ p) {f g : Ω → ℝ} (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hg : MemLp g ((2 * p : ℕ) : ℝ≥0∞) μ) :
    lpSqNorm μ p (f + g) ≤ 2 * lpSqNorm μ p f + 2 * lpSqNorm μ p g := by
  have h1 : (1 : ℝ≥0∞) ≤ ((2 * p : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ 2 * p)
  have hto : (eLpNorm (f + g) ((2 * p : ℕ) : ℝ≥0∞) μ).toReal ≤
      (eLpNorm f ((2 * p : ℕ) : ℝ≥0∞) μ).toReal +
        (eLpNorm g ((2 * p : ℕ) : ℝ≥0∞) μ).toReal := by
    rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
      (eLpNorm_add_le h1)
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hto 2
  rw [eLpNorm_two_mul_toReal_eq hp (hf.add hg), Real.sq_sqrt (lpSqNorm_nonneg μ p _),
    eLpNorm_two_mul_toReal_eq hp hf, eLpNorm_two_mul_toReal_eq hp hg] at hsq
  have ha := Real.sq_sqrt (lpSqNorm_nonneg μ p f)
  have hb := Real.sq_sqrt (lpSqNorm_nonneg μ p g)
  nlinarith [sq_nonneg (Real.sqrt (lpSqNorm μ p f) - Real.sqrt (lpSqNorm μ p g))]

/-- Difference triangle-squared inequality for `lpSqNorm`. -/
lemma lpSqNorm_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
    (hp : 1 ≤ p) {f g : Ω → ℝ} (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hg : MemLp g ((2 * p : ℕ) : ℝ≥0∞) μ) :
    lpSqNorm μ p (f - g) ≤ 2 * lpSqNorm μ p f + 2 * lpSqNorm μ p g := by
  have hneg : lpSqNorm μ p (-g) = lpSqNorm μ p g := by simp [lpSqNorm]
  simpa only [sub_eq_add_neg, hneg] using lpSqNorm_add_le hp hf hg.neg

/-- Monotonicity of `lpSqNorm` in the exponent `p` on a probability space. -/
lemma lpSqNorm_mono_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q p : ℕ} (hq : 1 ≤ q) (hqp : q ≤ p) {f : Ω → ℝ}
    (hf : MemLp f ((2 * p : ℕ) : ℝ≥0∞) μ) :
    lpSqNorm μ q f ≤ lpSqNorm μ p f := by
  have hp : 1 ≤ p := hq.trans hqp
  have hle_exp : ((2 * q : ℕ) : ℝ≥0∞) ≤ ((2 * p : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : 2 * q ≤ 2 * p)
  have hnorm : (eLpNorm f ((2 * q : ℕ) : ℝ≥0∞) μ).toReal ≤
      (eLpNorm f ((2 * p : ℕ) : ℝ≥0∞) μ).toReal :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hle_exp)
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hnorm 2
  rw [eLpNorm_two_mul_toReal_eq hq (hf.mono_exponent hle_exp), Real.sq_sqrt (lpSqNorm_nonneg μ q _),
    eLpNorm_two_mul_toReal_eq hp hf, Real.sq_sqrt (lpSqNorm_nonneg μ p _)] at hsq
  exact hsq

/-! ### Caloric Flow Bounds and Mild Kernel Helpers -/

/-- Uniform-in-time `t ∈ [0, T]` sub-exponential pointwise bound on `caloricFlow`. -/
lemma caloricFlow_unif_bound {α T C₀ κ : ℝ} (hα : 0 < α) (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ)
    {z₀ : ℝ → ℝ} (hz₀_bd : ∀ y, |z₀ y| ≤ C₀ * Real.exp (κ * |y|))
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    |caloricFlow α z₀ t.1 x| ≤
      (2 * C₀ * Real.exp (α * κ ^ 2 * T / 2)) * Real.exp (κ * |x|) := by
  have hc := abs_caloricFlow_le hα hC₀ hκ hz₀_bd t.2.1 x
  have hsT : α * κ ^ 2 * t.1 / 2 ≤ α * κ ^ 2 * T / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left t.2.2 (by positivity)) (by norm_num)
  refine hc.trans ?_; rw [Real.exp_add, ← mul_assoc]
  calc 2 * C₀ * Real.exp (κ * |x|) * Real.exp (α * κ ^ 2 * t.1 / 2)
    _ ≤ 2 * C₀ * Real.exp (κ * |x|) * Real.exp (α * κ ^ 2 * T / 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsT) (by positivity)
    _ = _ := by ring

/-- Uniform-in-time `t ∈ [0, T]` sub-exponential squared bound on `caloricFlow`. -/
lemma caloricFlow_sq_bound {α T C₀ κ : ℝ} (hα : 0 < α) (hC₀ : 0 ≤ C₀) (hκ : 0 ≤ κ)
    {z₀ : ℝ → ℝ} (hz₀_bd : ∀ y, |z₀ y| ≤ C₀ * Real.exp (κ * |y|))
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    (caloricFlow α z₀ t.1 x) ^ 2 ≤
      (2 * C₀ * Real.exp (α * κ ^ 2 * T / 2)) ^ 2 * Real.exp ((2 * κ) * |x|) := by
  rw [← sq_abs]
  calc |caloricFlow α z₀ t.1 x| ^ 2
    _ ≤ ((2 * C₀ * Real.exp (α * κ ^ 2 * T / 2)) * Real.exp (κ * |x|)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (caloricFlow_unif_bound hα hC₀ hκ hz₀_bd t x) 2
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf

private lemma setIntegral_Ioi_eq_Ioc {t : ℝ} {f : ℝ → ℝ}
    (hsupp : ∀ s ∈ Ioi (0 : ℝ), s ∉ Ioc (0 : ℝ) t → f s = 0) :
    ∫ s in Ioi (0 : ℝ), f s = ∫ s in Ioc (0 : ℝ) t, f s := by
  have heq : (Ioi (0 : ℝ)).indicator f = (Ioc (0 : ℝ) t).indicator f := by
    ext s
    by_cases hs : s ∈ Ioc (0 : ℝ) t
    · rw [indicator_of_mem (Ioc_subset_Ioi_self hs), indicator_of_mem hs]
    · by_cases hsi : s ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hsi, indicator_of_notMem hs, hsupp s hsi hs]
      · rw [indicator_of_notMem hsi,
          indicator_of_notMem (fun h ↦ hsi (Ioc_subset_Ioi_self h))]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc, heq]

private lemma intervalIntegrable_inv_sqrt_mul_const {r B : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun s ↦ (r - s) ^ (-(1 / 2 : ℝ)) * B) (Ioc 0 r) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  refine IntervalIntegrable.mul_const ?_ B
  simpa only [sub_sub_cancel] using (intervalIntegral.intervalIntegrable_rpow'
    (r := -(1 / 2 : ℝ)) (by norm_num) (a := r - r) (b := r - 0)).symm.comp_sub_left r

/-- Vanishing of `lineSheMildIntegrand` outside `s ∈ (0, t]`. -/
lemma lineSheMildIntegrand_of_not_mem {Ω : Type*} {T : ℝ} (α lam : ℝ)
    (Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) {t : Icc (0 : ℝ) T} {x : ℝ} {z : ℝ × ℝ}
    (hz : ¬ (0 < z.1 ∧ z.1 ≤ t.1)) (ω : Ω) :
    lineSheMildIntegrand α lam Z t x z ω = 0 := by
  rw [lineSheMildIntegrand_def, dite_eq_right]; exact fun h ↦ absurd h hz

private lemma measurable_lineHeatKernel_picard (α : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ lineHeatKernel α p.1 p.2) := by
  simp_rw [lineHeatKernel_def]
  by_cases hα : 0 < α
  · have hs : MeasurableSet {p : ℝ × ℝ | 0 < α ∧ 0 < p.1} := by
      simp only [hα, true_and]; exact measurableSet_lt measurable_const measurable_fst
    exact Measurable.ite hs (by fun_prop) measurable_const
  · simp [hα]

private noncomputable def mildKernel (α lam t x : ℝ) (z : ℝ × ℝ) : ℝ :=
  if 0 < z.1 ∧ z.1 ≤ t then lam * lineHeatKernel α (t - z.1) (x - z.2) else 0

private lemma measurable_mildKernel (α lam t x : ℝ) : Measurable (mildKernel α lam t x) :=
  Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
    (measurable_const.mul ((measurable_lineHeatKernel_picard α).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))))
    measurable_const

private lemma measurable_uncurry_mildIntegrand {Ω : Type*} [MeasurableSpace Ω] {T : ℝ}
    (α lam : ℝ) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z)
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    Measurable (Function.uncurry (lineSheMildIntegrand α lam Z t x)) := by
  have heq : Function.uncurry (lineSheMildIntegrand α lam Z t x) =
      fun p : (ℝ × ℝ) × Ω ↦ mildKernel α lam t.1 x p.1 *
        (if h : p.1.1 ∈ Icc (0 : ℝ) T then Z p.2 ⟨p.1.1, h⟩ p.1.2 else 0) := by
    ext ⟨z, ω⟩
    change lineSheMildIntegrand α lam Z t x z ω = _
    by_cases hz : 0 < z.1 ∧ z.1 ≤ t.1
    · have hcc : z.1 ∈ Icc (0 : ℝ) T := ⟨hz.1.le, hz.2.trans t.2.2⟩
      simp [mildKernel, hz, hcc, mul_assoc]
    · simp [lineSheMildIntegrand_def, mildKernel, hz]
  rw [heq]
  exact ((measurable_mildKernel α lam t.1 x).comp measurable_fst).mul
    (measurable_uncurry_eval_Icc hZm)

private lemma integrable_mildKernelSq_mul_exp {α t A : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (x : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦
      if z.1 ∈ Ioc (0 : ℝ) t then
        lineHeatKernel α (t - z.1) (x - z.2) ^ 2 * Real.exp (A * |z.2|)
      else 0) posHalfLineSpaceTimeMeasure := by
  let f : ℝ × ℝ → ℝ := fun z ↦
    if z.1 ∈ Ioc (0 : ℝ) t then lineHeatKernel α (t - z.1) (x - z.2) ^ 2 * Real.exp (A * |z.2|)
    else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_Ioc.preimage measurable_fst)
      ((((measurable_lineHeatKernel_picard α).comp
        ((measurable_const.sub measurable_fst).prodMk
          (measurable_const.sub measurable_snd))).pow_const 2).mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (continuous_abs.measurable.comp measurable_snd))))
      measurable_const
  let C : ℝ := 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (A * |x| + α * A ^ 2 * t / 4)
  have hC : 0 ≤ C := by positivity
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, posHalfLineSpaceTimeMeasure_def,
    lintegral_prod _ hf_meas.eNorm.aemeasurable]
  have hinner : ∀ s : ℝ, ∫⁻ y : ℝ, ‖f (s, y)‖ₑ ≤
      if s ∈ Ioo (0 : ℝ) t then ENNReal.ofReal (C * (t - s) ^ (-(1 / 2 : ℝ))) else 0 := fun s ↦ by
    by_cases hs : s ∈ Ioo (0 : ℝ) t
    · rw [ite_eq_left hs]
      have hts : 0 < t - s := sub_pos.mpr hs.2
      have hcongr : (fun y : ℝ ↦ ‖f (s, y)‖ₑ) =
          fun y ↦ ENNReal.ofReal (lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (A * |y|)) := by
        ext y; simp only [f, show s ∈ Ioc (0 : ℝ) t from ⟨hs.1, hs.2.le⟩, ↓reduceIte,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_lineHeatKernel_sq_mul_exp_abs hα hts A x)
        (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : Real.exp (A * |x| + α * A ^ 2 * (t - s) / 4) ≤
          Real.exp (A * |x| + α * A ^ 2 * t / 4) := Real.exp_le_exp.mpr <| by
        have h1 : α * A ^ 2 * (t - s) / 4 ≤ α * A ^ 2 * t / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self t hs.1.le)
            (by positivity)) (by norm_num)
        linarith
      calc ∫ y, lineHeatKernel α (t - s) (x - y) ^ 2 * Real.exp (A * |y|)
        _ ≤ 2 * (4 * Real.pi * α * (t - s)) ^ (-(1 / 2 : ℝ)) *
              Real.exp (A * |x| + α * A ^ 2 * (t - s) / 4) :=
            integral_lineHeatKernel_sq_mul_exp_abs_le hα hts hA x
        _ ≤ 2 * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ))) *
              Real.exp (A * |x| + α * A ^ 2 * t / 4) := by
            rw [show 4 * Real.pi * α * (t - s) = (4 * Real.pi * α) * (t - s) by ring,
              Real.mul_rpow (by positivity) hts.le]
            exact mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = C * (t - s) ^ (-(1 / 2 : ℝ)) := by dsimp only [C]; ring
    · rw [ite_eq_right hs]
      have h0 : ∀ y, f (s, y) = 0 := fun y ↦ by
        dsimp only [f]; split_ifs with h
        · have heq : s = t := le_antisymm h.2 (not_lt.mp fun hlt ↦ hs ⟨h.1, hlt⟩)
          rw [heq, sub_self, lineHeatKernel_of_time_nonpos le_rfl]; ring
        · rfl
      simp [h0]
  have houter : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖f (s, y)‖ₑ ≤
      ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (C * (t - s) ^ (-(1 / 2 : ℝ))) := by
    have hae : ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∫⁻ y : ℝ, ‖f (s, y)‖ₑ ≤
        (Ioc (0 : ℝ) t).indicator (fun r ↦ ENNReal.ofReal (C * (t - r) ^ (-(1 / 2 : ℝ)))) s := by
      filter_upwards with s
      refine (hinner s).trans ?_
      by_cases hs : s ∈ Ioo (0 : ℝ) t
      · simp [hs, indicator_of_mem (Ioo_subset_Ioc_self hs)]
      · simp [hs]
    refine (lintegral_mono_ae hae).trans ?_
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left Ioc_subset_Ioi_self]
  refine houter.trans_lt ?_
  have hint_s : IntegrableOn (fun s : ℝ ↦ C * (t - s) ^ (-(1 / 2 : ℝ))) (Ioc 0 t) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine IntervalIntegrable.const_mul ?_ C
    simpa only [sub_sub_cancel] using (intervalIntegral.intervalIntegrable_rpow'
      (r := -(1 / 2 : ℝ)) (by norm_num) (a := t - t) (b := t - 0)).symm.comp_sub_left t
  rw [← ofReal_integral_eq_lintegral_ofReal hint_s
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
      mul_nonneg hC (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _))]
  exact ENNReal.ofReal_lt_top

private lemma integrable_mildKernel_const_mul {α t A : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    (hA : 0 ≤ A) (c x : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦
      if z.1 ∈ Ioc (0 : ℝ) t then
        c * (lineHeatKernel α (t - z.1) (x - z.2) ^ 2 * Real.exp (A * |z.2|))
      else 0) posHalfLineSpaceTimeMeasure := by
  refine ((integrable_mildKernelSq_mul_exp hα ht hA x).const_mul c).congr (.of_forall fun z ↦ ?_)
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) t <;> simp [hz]

/-! ### Predictability and Walsh Moment Bounds -/

/-- The mild integrand `lineSheMildIntegrand α lam Z t x` is predictable whenever `Z` is
measurable, adapted, and satisfies `HasExpGrowthBound μ T Z`. -/
lemma isPredictable_mildIntegrand {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z)
    (hZad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    (hZgr : HasExpGrowthBound μ T Z) (t : Icc (0 : ℝ) T) (x : ℝ) :
    IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have heq_mk : lineSheMildIntegrand α lam Z t x = fun z ω ↦
      if hz : z.1 ∈ Ioc (0 : ℝ) T then
        mildKernel α lam t.1 x z * Z ω ⟨z.1, ⟨hz.1.le, hz.2⟩⟩ z.2
      else 0 := by
    ext z ω
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) T
    · simp only [hz, ↓reduceDIte]
      by_cases hst : 0 < z.1 ∧ z.1 ≤ t.1 <;> simp [lineSheMildIntegrand_def, mildKernel, hst]
    · simp only [hz, ↓reduceDIte]
      exact lineSheMildIntegrand_of_not_mem α lam Z (fun h ↦ hz ⟨h.1, h.2.trans t.2.2⟩) ω
  rw [heq_mk]
  refine isLinePredictableWalshIntegrand_of_continuous_adapted_Icc hZm hZad
    (measurable_mildKernel α lam t.1 x) (fun z hz ↦ by
      have hn : ¬ (0 < z.1 ∧ z.1 ≤ t.1) := fun h ↦ hz ⟨h.1, h.2.trans t.2.2⟩
      simp [mildKernel, hn]) ?_
  rw [← heq_mk]
  obtain ⟨C, _, a, ha, hgr⟩ := hZgr
  have hmeas := measurable_uncurry_mildIntegrand α lam hZm t x
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top
    hmeas.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [lintegral_prod _ (hmeas.eNorm.pow_const 2).aemeasurable]
  have hdom := integrable_mildKernel_const_mul hα t.2.1 ha (lam ^ 2 * C) x
  have hlin : ∫⁻ z, ∫⁻ ω, ‖Function.uncurry (lineSheMildIntegrand α lam Z t x) (z, ω)‖ₑ ^ 2 ∂μ
      ∂posHalfLineSpaceTimeMeasure ≤
      ∫⁻ z, ENNReal.ofReal (if z.1 ∈ Ioc (0 : ℝ) t.1 then
        (lam ^ 2 * C) * (lineHeatKernel α (t.1 - z.1) (x - z.2) ^ 2 * Real.exp (a * |z.2|))
      else 0) ∂posHalfLineSpaceTimeMeasure := by
    refine lintegral_mono fun z ↦ ?_
    change ∫⁻ ω, ‖lineSheMildIntegrand α lam Z t x z ω‖ₑ ^ 2 ∂μ ≤ _
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) t.1
    · rw [ite_eq_left hz]
      let c : ℝ := lam * lineHeatKernel α (t.1 - z.1) (x - z.2)
      let s : Icc (0 : ℝ) T := ⟨z.1, ⟨hz.1.le, hz.2.trans t.2.2⟩⟩
      have hcongr : (fun ω ↦ ‖lineSheMildIntegrand α lam Z t x z ω‖ₑ ^ 2) =
          fun ω ↦ ENNReal.ofReal ((c * Z ω s z.2) ^ 2) := by
        ext ω
        rw [lineSheMildIntegrand_of_mem α lam Z t x hz ω, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_assoc]
      have hint_sq : Integrable (fun ω ↦ (c * Z ω s z.2) ^ 2) μ := by
        simpa only [mul_pow] using (hgr s z.2).1.integrable_sq.const_mul (c ^ 2)
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show ∫ ω, (c * Z ω s z.2) ^ 2 ∂μ = c ^ 2 * ∫ ω, Z ω s z.2 ^ 2 ∂μ by
        simp_rw [mul_pow, integral_const_mul]]
      calc c ^ 2 * ∫ ω, Z ω s z.2 ^ 2 ∂μ
        _ ≤ c ^ 2 * (C * Real.exp (a * |z.2|)) :=
            mul_le_mul_of_nonneg_left (hgr s z.2).2 (sq_nonneg c)
        _ = (lam ^ 2 * C) *
              (lineHeatKernel α (t.1 - z.1) (x - z.2) ^ 2 * Real.exp (a * |z.2|)) := by
            dsimp only [c]; rw [mul_pow]; ring
    · rw [ite_eq_right hz]
      simp [lineSheMildIntegrand_of_not_mem α lam Z hz]
  refine hlin.trans_lt ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hdom (.of_forall fun z ↦ by
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) t.1
    · simp only [hz, ↓reduceIte]; positivity
    · simp only [hz, ↓reduceIte]; exact le_rfl)]
  exact ENNReal.ofReal_lt_top

private lemma mildIntegrand_memLp_and_pt_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {T : ℝ} (α lam : ℝ) {A : ℝ} {p : ℕ} (hp : 1 ≤ p)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_lp : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ)
    {B : ℝ}
    (hZ_bd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      lpSqNorm μ p (fun ω ↦ Z ω s y) ≤ B * Real.exp (A * |y|))
    (t : Icc (0 : ℝ) T) (x : ℝ) (z : ℝ × ℝ) :
    MemLp (lineSheMildIntegrand α lam Z t x z) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
    lpSqNorm μ p (lineSheMildIntegrand α lam Z t x z) ≤
      if z.1 ∈ Ioc (0 : ℝ) t.1 then
        (lam ^ 2 * B) * (lineHeatKernel α (t.1 - z.1) (x - z.2) ^ 2 * Real.exp (A * |z.2|))
      else 0 := by
  by_cases hz : z.1 ∈ Ioc (0 : ℝ) t.1
  · let s : Icc (0 : ℝ) T := ⟨z.1, ⟨hz.1.le, hz.2.trans t.2.2⟩⟩
    have heq : lineSheMildIntegrand α lam Z t x z =
        fun ω ↦ (lam * lineHeatKernel α (t.1 - z.1) (x - z.2)) * Z ω s z.2 := by
      ext ω; rw [lineSheMildIntegrand_of_mem _ _ _ _ _ hz, mul_assoc]
    refine ⟨by rw [heq]; exact (hZ_lp s z.2).const_mul _, ?_⟩
    rw [ite_eq_left hz, heq, lpSqNorm_smul μ hp, mul_pow]
    exact (mul_le_mul_of_nonneg_left (hZ_bd s z.2) (by positivity)).trans_eq (by ring)
  · have heq : lineSheMildIntegrand α lam Z t x z = 0 :=
      funext (lineSheMildIntegrand_of_not_mem α lam Z hz)
    rw [ite_eq_right hz, heq, lpSqNorm_zero μ hp]
    exact ⟨MemLp.zero, le_rfl⟩

private lemma lpSqNorm_walsh_diff_Ioc {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    (α lam : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} {t₁ t₂ : Icc (0 : ℝ) T} (h12 : t₁.1 ≤ t₂.1)
    (x₁ x₂ : ℝ)
    (hH₁ : IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z₁ t₁ x₁))
    (hH₂ : IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z₂ t₂ x₂))
    (hH_lp : ∀ z, MemLp (lineSheMildIntegrand α lam Z₂ t₂ x₂ z -
      lineSheMildIntegrand α lam Z₁ t₁ x₁ z) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (h_rhs : Integrable (fun z ↦ lpSqNorm μ p (lineSheMildIntegrand α lam Z₂ t₂ x₂ z -
      lineSheMildIntegrand α lam Z₁ t₁ x₁ z)) posHalfLineSpaceTimeMeasure) :
    MemLp (fun ω ↦ J (lineSheMildIntegrand α lam Z₂ t₂ x₂) ω -
      J (lineSheMildIntegrand α lam Z₁ t₁ x₁) ω) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
    IntegrableOn (fun s ↦ ∫ y : ℝ, lpSqNorm μ p (lineSheMildIntegrand α lam Z₂ t₂ x₂ (s, y) -
      lineSheMildIntegrand α lam Z₁ t₁ x₁ (s, y))) (Ioc 0 t₂.1) ∧
    lpSqNorm μ p (fun ω ↦ J (lineSheMildIntegrand α lam Z₂ t₂ x₂) ω -
      J (lineSheMildIntegrand α lam Z₁ t₁ x₁) ω) ≤ walshBdgConst p ^ (1 / (p : ℝ)) *
      ∫ s in Ioc (0 : ℝ) t₂.1, ∫ y : ℝ, lpSqNorm μ p
        (lineSheMildIntegrand α lam Z₂ t₂ x₂ (s, y) -
          lineSheMildIntegrand α lam Z₁ t₁ x₁ (s, y)) := by
  let H := lineSheMildIntegrand α lam Z₂ t₂ x₂ - lineSheMildIntegrand α lam Z₁ t₁ x₁
  have hH := isLinePredictableWalshIntegrand_sub hH₂ hH₁
  have hJ_mem := IsLineWalshIntegralFor.memLp_two_mul_of_minkowski hJ hH hp hH_lp h_rhs
  have hJ_sub := IsLineWalshIntegralFor.map_sub hJ hH₂ hH₁
  have hbdg : lpSqNorm μ p (J H) ≤ walshBdgConst p ^ (1 / (p : ℝ)) *
      ∫ s in Ioi (0 : ℝ), ∫ y : ℝ, lpSqNorm μ p (H (s, y)) :=
    IsLineWalshIntegralFor.lpNorm_two_mul_le_minkowski_iterated hJ hH hp hH_lp h_rhs
  rw [lpSqNorm_congr_ae p hJ_sub] at hbdg
  have hIoi : IntegrableOn (fun s ↦ ∫ y : ℝ, lpSqNorm μ p (H (s, y))) (Ioi 0) := by
    rw [posHalfLineSpaceTimeMeasure_def] at h_rhs
    exact h_rhs.integral_prod_left
  have hF_eq : ∫ s in Ioi (0 : ℝ), ∫ y : ℝ, lpSqNorm μ p (H (s, y)) =
      ∫ s in Ioc (0 : ℝ) t₂.1, ∫ y : ℝ, lpSqNorm μ p (H (s, y)) := by
    refine setIntegral_Ioi_eq_Ioc fun s _ hs2 ↦ ?_
    have hs1 : ¬ (0 < s ∧ s ≤ t₁.1) := fun h ↦ hs2 ⟨h.1, h.2.trans h12⟩
    have h0 : ∀ y, H (s, y) = 0 := fun y ↦ funext fun ω ↦ by
      simp [H, lineSheMildIntegrand_of_not_mem α lam Z₂ (t := t₂) (z := (s, y)) hs2,
        lineSheMildIntegrand_of_not_mem α lam Z₁ (t := t₁) (z := (s, y)) hs1]
    simp [h0, lpSqNorm_zero μ hp]
  rw [hF_eq] at hbdg
  exact ⟨hJ_mem.ae_eq hJ_sub, hIoi.mono_set Ioc_subset_Ioi_self, hbdg⟩

/-- Volterra-Minkowski `lpSqNorm` bound on the difference of two Walsh mild integrals. -/
lemma lpSqNorm_walsh_mildIntegrand_sub_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ) {A : ℝ} (hA : 0 ≤ A) {p : ℕ} (hp : 1 ≤ p)
    {Z₁ Z₂ : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZ₁m : Measurable Z₁) (hZ₂m : Measurable Z₂)
    (hH₁ : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z₁ t x))
    (hH₂ : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z₂ t x))
    (hZ₁_lp : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z₁ ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ)
    (hZ₂_lp : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z₂ ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ)
    {g : ℝ → ℝ} {M : ℝ} (hg_nn : ∀ s ∈ Icc (0 : ℝ) T, 0 ≤ g s)
    (hg_le : ∀ s ∈ Icc (0 : ℝ) T, g s ≤ M)
    (hg_int : ∀ t ∈ Ioc (0 : ℝ) T,
      IntegrableOn (fun s ↦ (t - s) ^ (-(1 / 2 : ℝ)) * g s) (Ioc 0 t))
    (hdiff_bd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      lpSqNorm μ p (fun ω ↦ Z₁ ω s y - Z₂ ω s y) ≤ g s.1 * Real.exp (A * |y|))
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    MemLp (fun ω ↦
      J (lineSheMildIntegrand α lam Z₁ t x) ω - J (lineSheMildIntegrand α lam Z₂ t x) ω)
      ((2 * p : ℕ) : ℝ≥0∞) μ ∧
    lpSqNorm μ p (fun ω ↦
      J (lineSheMildIntegrand α lam Z₁ t x) ω - J (lineSheMildIntegrand α lam Z₂ t x) ω) ≤
      walshBdgConst p ^ (1 / (p : ℝ)) * lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        Real.exp (α * A ^ 2 * T / 4) * Real.exp (A * |x|) *
        ∫ s in Ioc (0 : ℝ) t.1, (t.1 - s) ^ (-(1 / 2 : ℝ)) * g s := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let H₁ := lineSheMildIntegrand α lam Z₁ t x
  let H₂ := lineSheMildIntegrand α lam Z₂ t x
  let H := H₁ - H₂
  have hH_lp : ∀ z, MemLp (H z) ((2 * p : ℕ) : ℝ≥0∞) μ := fun z ↦ by
    by_cases hz : 0 < z.1 ∧ z.1 ≤ t.1
    · let s : Icc (0 : ℝ) T := ⟨z.1, ⟨hz.1.le, hz.2.trans t.2.2⟩⟩
      have heq : H z = fun ω ↦ lam * lineHeatKernel α (t.1 - z.1) (x - z.2) *
          (Z₁ ω s z.2 - Z₂ ω s z.2) := by
        ext ω; simp only [H, Pi.sub_apply, H₁, H₂, lineSheMildIntegrand_of_mem _ _ _ t x hz]
        ring
      rw [heq]; exact ((hZ₁_lp s z.2).sub (hZ₂_lp s z.2)).const_mul _
    · have heq : H z = 0 := funext fun ω ↦ by
        simp [H, H₁, H₂, lineSheMildIntegrand_of_not_mem _ _ _ (t := t) (z := z) hz]
      rw [heq]; exact MemLp.zero
  have hnorm_meas : Measurable (fun z : ℝ × ℝ ↦ lpSqNorm μ p (H z)) :=
    (((continuous_abs.measurable.comp ((measurable_uncurry_mildIntegrand α lam hZ₁m t x).sub
      (measurable_uncurry_mildIntegrand α lam hZ₂m t x))).pow_const (2 * p)
      |>.stronglyMeasurable.integral_prod_right).measurable).pow_const (1 / (p : ℝ))
  have hM_nn : 0 ≤ M := (hg_nn 0 (left_mem_Icc.mpr hT)).trans (hg_le 0 (left_mem_Icc.mpr hT))
  have hpt_bd : ∀ z : ℝ × ℝ, lpSqNorm μ p (H z) ≤
      if z.1 ∈ Ioc (0 : ℝ) t.1 then
        (lam ^ 2 * M) * (lineHeatKernel α (t.1 - z.1) (x - z.2) ^ 2 * Real.exp (A * |z.2|))
      else 0 := fun z ↦ by
    by_cases hz : z.1 ∈ Ioc (0 : ℝ) t.1
    · rw [ite_eq_left hz]
      let s : Icc (0 : ℝ) T := ⟨z.1, ⟨hz.1.le, hz.2.trans t.2.2⟩⟩
      have heq : H z = fun ω ↦ (lam * lineHeatKernel α (t.1 - z.1) (x - z.2)) *
          (Z₁ ω s z.2 - Z₂ ω s z.2) := by
        ext ω; simp only [H, Pi.sub_apply, H₁, H₂, lineSheMildIntegrand_of_mem _ _ _ t x hz]
        ring
      rw [heq, lpSqNorm_smul μ hp, mul_pow]
      have hbd2 := mul_le_mul_of_nonneg_right (hg_le s.1 s.2) (Real.exp_pos (A * |z.2|)).le
      exact (mul_le_mul_of_nonneg_left ((hdiff_bd s z.2).trans hbd2) (by positivity)).trans_eq
        (by ring)
    · rw [ite_eq_right hz]
      have heq : H z = 0 := funext fun ω ↦ by
        simp [H, H₁, H₂, lineSheMildIntegrand_of_not_mem _ _ _ (t := t) (z := z) hz]
      rw [heq, lpSqNorm_zero μ hp]
  have h_rhs : Integrable (fun z ↦ lpSqNorm μ p (H z)) posHalfLineSpaceTimeMeasure := by
    refine (integrable_mildKernel_const_mul hα t.2.1 hA (lam ^ 2 * M) x).mono'
      hnorm_meas.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ p _)]; exact hpt_bd z
  obtain ⟨hmem, hint_lhs, hbdg⟩ := lpSqNorm_walsh_diff_Ioc hJ α lam hp le_rfl x x
    (hH₂ t x) (hH₁ t x) hH_lp h_rhs
  refine ⟨hmem, ?_⟩
  rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
  · rw [← ht0, Ioc_self, setIntegral_empty, mul_zero] at hbdg ⊢; exact hbdg
  · have hpt_s : ∀ s ∈ Ioo (0 : ℝ) t.1, ∫ y : ℝ, lpSqNorm μ p (H (s, y)) ≤
        (lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
          Real.exp (α * A ^ 2 * T / 4) * Real.exp (A * |x|)) *
          ((t.1 - s) ^ (-(1 / 2 : ℝ)) * g s) := fun s hs ↦ by
      have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans t.2.2⟩
      have hs_ioc : s ∈ Ioc (0 : ℝ) t.1 := ⟨hs.1, hs.2.le⟩
      have hts : 0 < t.1 - s := sub_pos.mpr hs.2
      have h_int_y : Integrable (fun y : ℝ ↦ lpSqNorm μ p (H (s, y))) := by
        refine ((integrable_lineHeatKernel_sq_mul_exp_abs hα hts A x).const_mul
          (lam ^ 2 * M)).mono' (hnorm_meas.comp (measurable_const.prodMk measurable_id)
          ).aestronglyMeasurable (.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ p _)]; simpa [hs_ioc] using hpt_bd (s, y)
      have hmono_y : ∫ y : ℝ, lpSqNorm μ p (H (s, y)) ≤
          (lam ^ 2 * g s) * ∫ y : ℝ,
            lineHeatKernel α (t.1 - s) (x - y) ^ 2 * Real.exp (A * |y|) := by
        rw [← MeasureTheory.integral_const_mul]
        refine integral_mono h_int_y
          ((integrable_lineHeatKernel_sq_mul_exp_abs hα hts A x).const_mul (lam ^ 2 * g s))
          fun y ↦ ?_
        have heq : H (s, y) = fun ω ↦ (lam * lineHeatKernel α (t.1 - s) (x - y)) *
            (Z₁ ω ⟨s, hs_mem⟩ y - Z₂ ω ⟨s, hs_mem⟩ y) := by
          ext ω
          simp only [H, Pi.sub_apply, H₁, H₂,
            lineSheMildIntegrand_of_mem _ _ _ t x (sz := (s, y)) hs_ioc]
          ring
        rw [heq, lpSqNorm_smul μ hp, mul_pow]
        exact (mul_le_mul_of_nonneg_left (hdiff_bd ⟨s, hs_mem⟩ y) (by positivity)).trans_eq
          (by ring)
      have hexp : Real.exp (A * |x| + α * A ^ 2 * (t.1 - s) / 4) ≤
          Real.exp (A * |x| + α * A ^ 2 * T / 4) := Real.exp_le_exp.mpr <| by
        have h1 : α * A ^ 2 * (t.1 - s) / 4 ≤ α * A ^ 2 * T / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((sub_le_self t.1 hs.1.le).trans t.2.2) (by positivity)) (by norm_num)
        linarith
      have hker2 : ∫ y : ℝ, lineHeatKernel α (t.1 - s) (x - y) ^ 2 * Real.exp (A * |y|) ≤
          2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (A * |x| + α * A ^ 2 * T / 4) *
            (t.1 - s) ^ (-(1 / 2 : ℝ)) := by
        calc _ ≤ 2 * (4 * Real.pi * α * (t.1 - s)) ^ (-(1 / 2 : ℝ)) *
              Real.exp (A * |x| + α * A ^ 2 * (t.1 - s) / 4) :=
              integral_lineHeatKernel_sq_mul_exp_abs_le hα hts hA x
          _ ≤ 2 * ((4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * (t.1 - s) ^ (-(1 / 2 : ℝ))) *
              Real.exp (A * |x| + α * A ^ 2 * T / 4) := by
              rw [show 4 * Real.pi * α * (t.1 - s) = (4 * Real.pi * α) * (t.1 - s) by ring,
                Real.mul_rpow (by positivity) hts.le]
              exact mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = _ := by ring
      calc ∫ y : ℝ, lpSqNorm μ p (H (s, y))
        _ ≤ (lam ^ 2 * g s) * (2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
              Real.exp (A * |x| + α * A ^ 2 * T / 4) * (t.1 - s) ^ (-(1 / 2 : ℝ))) :=
            hmono_y.trans (mul_le_mul_of_nonneg_left hker2
              (mul_nonneg (sq_nonneg _) (hg_nn s hs_mem)))
        _ = _ := by rw [Real.exp_add]; ring
    have hint_rhs : IntegrableOn (fun s ↦ (lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        Real.exp (α * A ^ 2 * T / 4) * Real.exp (A * |x|)) *
        ((t.1 - s) ^ (-(1 / 2 : ℝ)) * g s)) (Ioc 0 t.1) :=
      ((hg_int t.1 ⟨ht_pos, t.2.2⟩).mono_set le_rfl).const_mul _
    have houter : ∫ s in Ioc (0 : ℝ) t.1, ∫ y : ℝ, lpSqNorm μ p (H (s, y)) ≤
        (lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
          Real.exp (α * A ^ 2 * T / 4) * Real.exp (A * |x|)) *
          ∫ s in Ioc (0 : ℝ) t.1, (t.1 - s) ^ (-(1 / 2 : ℝ)) * g s := by
      rw [← integral_const_mul, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on (hint_lhs.mono_set Ioo_subset_Ioc_self)
        (hint_rhs.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo hpt_s
    calc lpSqNorm μ p (fun ω ↦ J H₁ ω - J H₂ ω)
      _ ≤ walshBdgConst p ^ (1 / (p : ℝ)) *
            ((lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
              Real.exp (α * A ^ 2 * T / 4) * Real.exp (A * |x|)) *
              ∫ s in Ioc (0 : ℝ) t.1, (t.1 - s) ^ (-(1 / 2 : ℝ)) * g s) :=
            hbdg.trans (mul_le_mul_of_nonneg_left houter
              (Real.rpow_nonneg (walshBdgConst_pos p).le _))
      _ = _ := by ring

/-- Single-process `lpSqNorm` bound on the Walsh mild integral. -/
lemma lpSqNorm_walsh_mildIntegrand_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {α : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (lam : ℝ) {A : ℝ} (hA : 0 ≤ A) {p : ℕ} (hp : 1 ≤ p)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z)
    (hH : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x))
    (hZ_lp : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z ω t x) ((2 * p : ℕ) : ℝ≥0∞) μ)
    {B : ℝ} (hB : 0 ≤ B)
    (hZ_bd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      lpSqNorm μ p (fun ω ↦ Z ω s y) ≤ B * Real.exp (A * |y|))
    (t : Icc (0 : ℝ) T) (x : ℝ) :
    MemLp (J (lineSheMildIntegrand α lam Z t x)) ((2 * p : ℕ) : ℝ≥0∞) μ ∧
    lpSqNorm μ p (J (lineSheMildIntegrand α lam Z t x)) ≤
      walshBdgConst p ^ (1 / (p : ℝ)) * lam ^ 2 * 2 * (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) *
        Real.exp (α * A ^ 2 * T / 4) * B * (2 * Real.sqrt T) * Real.exp (A * |x|) := by
  have hres := lpSqNorm_walsh_mildIntegrand_sub_le hJ hα hT lam hA hp hZm
    (Z₂ := (0 : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ)))) measurable_const
    hH (fun _ _ ↦ by
      rw [lineSheMildIntegrand_zero_process]; exact isLinePredictableWalshIntegrand_zero _ _ T)
    hZ_lp (fun _ _ ↦ MemLp.zero) (g := fun _ ↦ B) (M := B) (fun _ _ ↦ hB) (fun _ _ ↦ le_rfl)
    (fun r hr ↦ intervalIntegrable_inv_sqrt_mul_const hr.1.le)
    (fun s y ↦ by simpa using hZ_bd s y) t x
  have hJ0 : J (lineSheMildIntegrand α lam 0 t x) =ᵐ[μ] 0 := by
    rw [lineSheMildIntegrand_zero_process]; exact hJ.map_zero_ae_eq
  have hsub : (fun ω ↦ J (lineSheMildIntegrand α lam Z t x) ω -
      J (lineSheMildIntegrand α lam 0 t x) ω) =ᵐ[μ] J (lineSheMildIntegrand α lam Z t x) := by
    filter_upwards [hJ0] with ω hω; simp [hω]
  refine ⟨hres.1.ae_eq hsub, ?_⟩
  rw [← lpSqNorm_congr_ae p hsub]
  have h2 := hres.2
  have hint_eval : ∫ s in Ioc (0 : ℝ) t.1, (t.1 - s) ^ (-(1 / 2 : ℝ)) * B =
      2 * Real.sqrt t.1 * B := by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le t.2.1,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) t.1, sub_self,
      sub_zero, integral_rpow (Or.inl (by norm_num)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring,
      Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
    ring
  rw [hint_eval] at h2
  have hsqt : Real.sqrt t.1 ≤ Real.sqrt T := Real.sqrt_le_sqrt t.2.2
  have hwb := (walshBdgConst_pos p).le
  have hcoeff : 0 ≤ walshBdgConst p ^ (1 / (p : ℝ)) * lam ^ 2 * 2 *
      (4 * Real.pi * α) ^ (-(1 / 2 : ℝ)) * Real.exp (α * A ^ 2 * T / 4) *
      Real.exp (A * |x|) * (2 * B) := by positivity
  nlinarith

/-! ### `L^{12}` Space-Time Increment Bound for Kolmogorov Patching -/

private lemma integrableOn_lineHeatKernel_sub_sq_exp {α t₁ t₂ A : ℝ} (hα : 0 < α)
    (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (hA : 0 ≤ A) (x₁ x₂ : ℝ) :
    IntegrableOn (fun s ↦ ∫ y : ℝ,
      (lineHeatKernel α (t₂ - s) (x₂ - y) - lineHeatKernel α (t₁ - s) (x₁ - y)) ^ 2 *
        Real.exp (A * |y|)) (Ioc 0 t₁) := by
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  have h1d := integrable_mildKernelSq_mul_exp hα ht₁ hA x₁
  have h2d := integrable_mildKernelSq_mul_exp hα (ht₁.trans h12) hA x₂
  rw [posHalfLineSpaceTimeMeasure_def] at h1d h2d
  have hd1 : IntegrableOn _ (Ioo 0 t₁) :=
    h1d.integral_prod_left.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
  have hd2 : IntegrableOn _ (Ioo 0 t₁) :=
    (h2d.integral_prod_left.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
      ).mono_measure (Measure.restrict_mono (Ioo_subset_Ioo (le_rfl : (0 : ℝ) ≤ 0) h12) le_rfl)
  have hm : Measurable (fun p : ℝ × ℝ ↦
      (lineHeatKernel α (t₂ - p.1) (x₂ - p.2) -
        lineHeatKernel α (t₁ - p.1) (x₁ - p.2)) ^ 2 * Real.exp (A * |p.2|)) :=
    (((measurable_lineHeatKernel_picard α).comp
      ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))).sub
      ((measurable_lineHeatKernel_picard α).comp
        ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))
      ).pow_const 2 |>.mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_abs.measurable.comp measurable_snd)))
  refine ((hd2.const_mul 2).add (hd1.const_mul 2)).mono'
    hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have ha := integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr (hs.2.trans_le h12)) A x₂
  have hb := integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr hs.2) A x₁
  have hm_s : Integrable (fun y ↦ (lineHeatKernel α (t₂ - s) (x₂ - y) -
        lineHeatKernel α (t₁ - s) (x₁ - y)) ^ 2 * Real.exp (A * |y|)) :=
    ((ha.const_mul 2).add (hb.const_mul 2)).mono'
      (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (lineHeatKernel α (t₂ - s) (x₂ - y) +
          lineHeatKernel α (t₁ - s) (x₁ - y)), Real.exp_pos (A * |y|)])
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hmono_y := integral_mono hm_s ((ha.const_mul 2).add (hb.const_mul 2)) fun y ↦ by
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (lineHeatKernel α (t₂ - s) (x₂ - y) +
      lineHeatKernel α (t₁ - s) (x₁ - y)), Real.exp_pos (A * |y|)]
  simp only [Pi.add_apply] at hmono_y
  rw [integral_add (ha.const_mul 2) (hb.const_mul 2), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul] at hmono_y
  simpa only [Pi.add_apply, show s ∈ Ioc (0 : ℝ) t₁ from ⟨hs.1, hs.2.le⟩,
    show s ∈ Ioc (0 : ℝ) t₂ from ⟨hs.1, hs.2.le.trans h12⟩, ↓reduceIte] using hmono_y

private lemma mild_increment_ordered_lpSqNorm {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ} (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {α : ℝ} (hα : 0 < α) (lam : ℝ) {A : ℝ} (hA : 0 ≤ A)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z)
    (hH_pred : ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      IsLinePredictableWalshIntegrand μ ℱ T (lineSheMildIntegrand α lam Z t x))
    (hZ_lp : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z ω t x) 12 μ)
    {B : ℝ} (hB : 0 ≤ B)
    (hZ_bd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      lpSqNorm μ 6 (fun ω ↦ Z ω s y) ≤ B * Real.exp (A * |y|))
    {R C_G : ℝ}
    (hinc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R,
        (∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
          (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x' - y)) ^ 2 *
            Real.exp (A * |y|)) +
        (∫ r in Ioc s t, ∫ y : ℝ,
          lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (A * |y|)) ≤
          C_G * (Real.sqrt (t - s) + |x - x'|))
    {t₁ t₂ : Icc (0 : ℝ) T} (h12 : t₁.1 ≤ t₂.1)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc (-R) R) (hx₂ : x₂ ∈ Icc (-R) R) :
    lpSqNorm μ 6 (fun ω ↦
      J (lineSheMildIntegrand α lam Z t₂ x₂) ω - J (lineSheMildIntegrand α lam Z t₁ x₁) ω) ≤
      (walshBdgConst 6 ^ (1 / (6 : ℝ)) * lam ^ 2 * B * C_G) *
        (Real.sqrt (t₂.1 - t₁.1) + |x₂ - x₁|) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  let H₁ := lineSheMildIntegrand α lam Z t₁ x₁
  let H₂ := lineSheMildIntegrand α lam Z t₂ x₂
  let H := H₂ - H₁
  have h1_mem := mildIntegrand_memLp_and_pt_le α lam (by norm_num : 1 ≤ 6) hZ_lp hZ_bd t₁ x₁
  have h2_mem := mildIntegrand_memLp_and_pt_le α lam (by norm_num : 1 ≤ 6) hZ_lp hZ_bd t₂ x₂
  have hH_lp : ∀ z, MemLp (H z) ((2 * 6 : ℕ) : ℝ≥0∞) μ := fun z ↦ (h2_mem z).1.sub (h1_mem z).1
  have hnorm_meas : Measurable (fun z : ℝ × ℝ ↦ lpSqNorm μ 6 (H z)) :=
    (((continuous_abs.measurable.comp ((measurable_uncurry_mildIntegrand α lam hZm t₂ x₂).sub
      (measurable_uncurry_mildIntegrand α lam hZm t₁ x₁))).pow_const (2 * 6)
      |>.stronglyMeasurable.integral_prod_right).measurable).pow_const (1 / (6 : ℝ))
  have h_rhs : Integrable (fun z ↦ lpSqNorm μ 6 (H z)) posHalfLineSpaceTimeMeasure := by
    have hd1 := integrable_mildKernel_const_mul hα t₁.2.1 hA (lam ^ 2 * B) x₁
    have hd2 := integrable_mildKernel_const_mul hα t₂.2.1 hA (lam ^ 2 * B) x₂
    refine ((hd2.const_mul 2).add (hd1.const_mul 2)).mono'
      hnorm_meas.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ 6 _)]
    exact (lpSqNorm_sub_le (by norm_num) (h2_mem z).1 (h1_mem z).1).trans
      (add_le_add (mul_le_mul_of_nonneg_left (h2_mem z).2 zero_le_two)
        (mul_le_mul_of_nonneg_left (h1_mem z).2 zero_le_two))
  obtain ⟨_, hF_int, hbdg⟩ := lpSqNorm_walsh_diff_Ioc hJ α lam (by norm_num : 1 ≤ 6) h12 x₁ x₂
    (hH_pred t₁ x₁) (hH_pred t₂ x₂) hH_lp h_rhs
  have hF_split : ∫ s in Ioc (0 : ℝ) t₂.1, ∫ y : ℝ, lpSqNorm μ 6 (H (s, y)) =
      (∫ s in Ioc (0 : ℝ) t₁.1, ∫ y : ℝ, lpSqNorm μ 6 (H (s, y))) +
        ∫ s in Ioc t₁.1 t₂.1, ∫ y : ℝ, lpSqNorm μ 6 (H (s, y)) := by
    have hun : Ioc (0 : ℝ) t₁.1 ∪ Ioc t₁.1 t₂.1 = Ioc (0 : ℝ) t₂.1 :=
      Ioc_union_Ioc_eq_Ioc t₁.2.1 h12
    rw [← hun]
    exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hF_int.mono_set (hun ▸ subset_union_left))
      (hF_int.mono_set (hun ▸ subset_union_right))
  have hpart1 : ∫ s in Ioc (0 : ℝ) t₁.1, ∫ y : ℝ, lpSqNorm μ 6 (H (s, y)) ≤
      (lam ^ 2 * B) * ∫ s in Ioc (0 : ℝ) t₁.1, ∫ y : ℝ,
        (lineHeatKernel α (t₂.1 - s) (x₂ - y) - lineHeatKernel α (t₁.1 - s) (x₁ - y)) ^ 2 *
          Real.exp (A * |y|) := by
    have hdom_s1 := integrableOn_lineHeatKernel_sub_sq_exp hα t₁.2.1 h12 hA x₁ x₂
    rw [← integral_const_mul, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      ((hF_int.mono_set (Ioc_subset_Ioc_right h12)).mono_set Ioo_subset_Ioc_self)
      ((hdom_s1.mono_set Ioo_subset_Ioc_self).const_mul (lam ^ 2 * B)) measurableSet_Ioo
      fun s hs ↦ ?_
    have hs1 : s ∈ Ioc (0 : ℝ) t₁.1 := ⟨hs.1, hs.2.le⟩
    have hs2 : s ∈ Ioc (0 : ℝ) t₂.1 := ⟨hs.1, hs.2.le.trans h12⟩
    have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans (h12.trans t₂.2.2)⟩
    have ha := integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr (hs.2.trans_le h12)) A x₂
    have hb := integrable_lineHeatKernel_sq_mul_exp_abs hα (sub_pos.mpr hs.2) A x₁
    have hy_int : Integrable (fun y ↦ lpSqNorm μ 6 (H (s, y))) := by
      refine ((ha.const_mul (2 * lam ^ 2 * B)).add (hb.const_mul (2 * lam ^ 2 * B))).mono'
        (hnorm_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ 6 _)]
      have htri := lpSqNorm_sub_le (by norm_num) (h2_mem (s, y)).1 (h1_mem (s, y)).1
      have ha1 := (h2_mem (s, y)).2; simp only [hs2, ↓reduceIte] at ha1
      have hb1 := (h1_mem (s, y)).2; simp only [hs1, ↓reduceIte] at hb1
      have h2 := mul_le_mul_of_nonneg_left ha1 (by norm_num : (0 : ℝ) ≤ 2)
      have h1 := mul_le_mul_of_nonneg_left hb1 (by norm_num : (0 : ℝ) ≤ 2)
      dsimp only [Pi.add_apply]
      calc lpSqNorm μ 6 (H (s, y))
        _ ≤ 2 * lpSqNorm μ 6 (H₂ (s, y)) + 2 * lpSqNorm μ 6 (H₁ (s, y)) := htri
        _ ≤ 2 * (lam ^ 2 * B * (lineHeatKernel α (t₂.1 - s) (x₂ - y) ^ 2 *
              Real.exp (A * |y|))) +
            2 * (lam ^ 2 * B * (lineHeatKernel α (t₁.1 - s) (x₁ - y) ^ 2 *
              Real.exp (A * |y|))) := add_le_add h2 h1
        _ = _ := by ring
    have hrhs_y : Integrable (fun y ↦ (lam ^ 2 * B) *
        ((lineHeatKernel α (t₂.1 - s) (x₂ - y) - lineHeatKernel α (t₁.1 - s) (x₁ - y)) ^ 2 *
          Real.exp (A * |y|))) := by
      refine ((ha.const_mul (2 * lam ^ 2 * B)).add (hb.const_mul (2 * lam ^ 2 * B))).mono'
        (((measurable_const.mul ((((measurable_lineHeatKernel_picard α).comp
          (measurable_const.prodMk (measurable_const.sub measurable_id))).sub
          ((measurable_lineHeatKernel_picard α).comp
            (measurable_const.prodMk (measurable_const.sub measurable_id)))).pow_const 2 |>.mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul continuous_abs.measurable)))).aestronglyMeasurable))
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))]
      dsimp only [Pi.add_apply]
      have hsq : (lineHeatKernel α (t₂.1 - s) (x₂ - y) - lineHeatKernel α (t₁.1 - s) (x₁ - y)) ^ 2 ≤
          2 * lineHeatKernel α (t₂.1 - s) (x₂ - y) ^ 2 +
            2 * lineHeatKernel α (t₁.1 - s) (x₁ - y) ^ 2 := by
        nlinarith [sq_nonneg (lineHeatKernel α (t₂.1 - s) (x₂ - y) +
          lineHeatKernel α (t₁.1 - s) (x₁ - y))]
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsq (Real.exp_pos (A * |y|)).le)
        (by positivity : 0 ≤ lam ^ 2 * B)
      linarith
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono hy_int hrhs_y fun y ↦ ?_
    have heq : H (s, y) = fun ω ↦ (lam * (lineHeatKernel α (t₂.1 - s) (x₂ - y) -
        lineHeatKernel α (t₁.1 - s) (x₁ - y))) * Z ω ⟨s, hs_mem⟩ y := by
      ext ω
      simp only [H, Pi.sub_apply, H₁, H₂,
        lineSheMildIntegrand_of_mem _ _ _ t₁ x₁ (sz := (s, y)) hs1,
        lineSheMildIntegrand_of_mem _ _ _ t₂ x₂ (sz := (s, y)) hs2]
      ring
    rw [heq, lpSqNorm_smul μ (by norm_num), mul_pow]
    exact (mul_le_mul_of_nonneg_left (hZ_bd ⟨s, hs_mem⟩ y) (by positivity)).trans_eq (by ring)
  have hpart2 : ∫ s in Ioc t₁.1 t₂.1, ∫ y : ℝ, lpSqNorm μ 6 (H (s, y)) ≤
      (lam ^ 2 * B) * ∫ s in Ioc t₁.1 t₂.1, ∫ y : ℝ,
        lineHeatKernel α (t₂.1 - s) (x₂ - y) ^ 2 * Real.exp (A * |y|) := by
    have hdom_s2 := (integrable_Ioc_lineHeatKernel_sub_time_sq_exp hα t₁.2.1 h12 hA x₂).2
    rw [← integral_const_mul, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_on
      ((hF_int.mono_set (Ioc_subset_Ioc_left t₁.2.1)).mono_set Ioo_subset_Ioc_self)
      ((hdom_s2.mono_set Ioo_subset_Ioc_self).const_mul (lam ^ 2 * B)) measurableSet_Ioo
      fun s hs ↦ ?_
    have hts : 0 < t₂.1 - s := sub_pos.mpr hs.2
    have hs2 : s ∈ Ioc (0 : ℝ) t₂.1 := ⟨t₁.2.1.trans_lt hs.1, hs.2.le⟩
    have hnot1 : ¬ (0 < s ∧ s ≤ t₁.1) := fun h ↦ not_lt.mpr h.2 hs.1
    have hHeq : ∀ y, H (s, y) = H₂ (s, y) := fun y ↦ funext fun ω ↦ by
      simp [H, H₁, lineSheMildIntegrand_of_not_mem _ _ _ (t := t₁) (z := (s, y)) hnot1]
    have hy_int : Integrable (fun y ↦ lpSqNorm μ 6 (H (s, y))) := by
      refine ((integrable_lineHeatKernel_sq_mul_exp_abs hα hts A x₂).const_mul
        (lam ^ 2 * B)).mono'
        (hnorm_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (lpSqNorm_nonneg μ 6 _), hHeq y]
      simpa only [hs2, ↓reduceIte] using (h2_mem (s, y)).2
    rw [← MeasureTheory.integral_const_mul]
    refine integral_mono hy_int
      ((integrable_lineHeatKernel_sq_mul_exp_abs hα hts A x₂).const_mul (lam ^ 2 * B))
      fun y ↦ ?_
    rw [hHeq y]; simpa only [hs2, ↓reduceIte] using (h2_mem (s, y)).2
  have hgreen := hinc t₁.1 t₁.2 t₂.1 t₂.2 h12 x₂ hx₂ x₁ hx₁
  have hsum : ∫ s in Ioc (0 : ℝ) t₂.1, ∫ y : ℝ, lpSqNorm μ 6 (H (s, y)) ≤
      (lam ^ 2 * B) * (C_G * (Real.sqrt (t₂.1 - t₁.1) + |x₂ - x₁|)) := by
    rw [hF_split]
    calc _ ≤ (lam ^ 2 * B) * _ + (lam ^ 2 * B) * _ := add_le_add hpart1 hpart2
      _ = (lam ^ 2 * B) * (_ + _) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgreen (by positivity)
  refine (hbdg.trans (mul_le_mul_of_nonneg_left hsum
    (Real.rpow_nonneg (walshBdgConst_pos 6).le _))).trans_eq ?_
  push_cast; ring

/-- `L^{12}` space-time increment bound on compact spatial intervals `[-R, R]` for the Walsh
mild integral, ready for Kolmogorov continuity patching. -/
lemma mild_increment_pow_12_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {A : ℝ} (hA : 0 ≤ A) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))} (hZm : Measurable Z)
    (hZad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    (hZ_lp : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), MemLp (fun ω ↦ Z ω t x) 12 μ)
    {B : ℝ} (hB : 0 ≤ B)
    (hZ_bd : ∀ (s : Icc (0 : ℝ) T) (y : ℝ),
      lpSqNorm μ 6 (fun ω ↦ Z ω s y) ≤ B * Real.exp (A * |y|))
    {R C_G : ℝ} (hCG : 0 ≤ C_G)
    (hinc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t →
      ∀ x ∈ Icc (-R) R, ∀ x' ∈ Icc (-R) R,
        (∫ r in Ioc (0 : ℝ) s, ∫ y : ℝ,
          (lineHeatKernel α (t - r) (x - y) - lineHeatKernel α (s - r) (x' - y)) ^ 2 *
            Real.exp (A * |y|)) +
        (∫ r in Ioc s t, ∫ y : ℝ,
          lineHeatKernel α (t - r) (x - y) ^ 2 * Real.exp (A * |y|)) ≤
          C_G * (Real.sqrt (t - s) + |x - x'|))
    (t₁ t₂ : Icc (0 : ℝ) T) {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Icc (-R) R) (hx₂ : x₂ ∈ Icc (-R) R) :
    ∫ ω, |J (lineSheMildIntegrand α lam Z t₁ x₁) ω -
      J (lineSheMildIntegrand α lam Z t₂ x₂) ω| ^ (12 : ℝ) ∂μ ≤
      (64 * (walshBdgConst 6 ^ (1 / (6 : ℝ)) * lam ^ 2 * B * C_G) ^ 6) *
        (|t₁.1 - t₂.1| ^ (3 : ℝ) + |x₁ - x₂| ^ (6 : ℝ)) := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hZgr : HasExpGrowthBound μ T Z := by
    refine ⟨B, hB, A, hA, fun s y ↦ ⟨(hZ_lp s y).mono_exponent (by norm_num), ?_⟩⟩
    rw [← lpSqNorm_one μ (fun ω ↦ Z ω s y)]
    exact (lpSqNorm_mono_exp (by norm_num) (by norm_num) (hZ_lp s y)).trans (hZ_bd s y)
  have hH_pred := isPredictable_mildIntegrand hJ hα lam hZm hZad hZgr
  let K : ℝ := walshBdgConst 6 ^ (1 / (6 : ℝ)) * lam ^ 2 * B * C_G
  have hlp6 : lpSqNorm μ 6 (fun ω ↦
      J (lineSheMildIntegrand α lam Z t₁ x₁) ω -
        J (lineSheMildIntegrand α lam Z t₂ x₂) ω) ≤
      K * (Real.sqrt |t₁.1 - t₂.1| + |x₁ - x₂|) := by
    rcases le_total t₁.1 t₂.1 with hle | hle
    · have hneg : ∀ ω, |J (lineSheMildIntegrand α lam Z t₁ x₁) ω -
          J (lineSheMildIntegrand α lam Z t₂ x₂) ω| ^ (2 * 6) =
          |J (lineSheMildIntegrand α lam Z t₂ x₂) ω -
          J (lineSheMildIntegrand α lam Z t₁ x₁) ω| ^ (2 * 6) := fun ω ↦ by rw [abs_sub_comm]
      have hnorm : lpSqNorm μ 6 (fun ω ↦ J (lineSheMildIntegrand α lam Z t₁ x₁) ω -
            J (lineSheMildIntegrand α lam Z t₂ x₂) ω) =
          lpSqNorm μ 6 (fun ω ↦ J (lineSheMildIntegrand α lam Z t₂ x₂) ω -
            J (lineSheMildIntegrand α lam Z t₁ x₁) ω) := by
        simp only [lpSqNorm, hneg]
      rw [hnorm, abs_sub_comm t₁.1 t₂.1, abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm x₁ x₂]
      exact mild_increment_ordered_lpSqNorm hJ hα lam hA hZm hH_pred hZ_lp hB hZ_bd hinc
        hle hx₁ hx₂
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact mild_increment_ordered_lpSqNorm hJ hα lam hA hZm hH_pred hZ_lp hB hZ_bd hinc
        hle hx₂ hx₁
  have hpow6 : ∫ ω, |J (lineSheMildIntegrand α lam Z t₁ x₁) ω -
        J (lineSheMildIntegrand α lam Z t₂ x₂) ω| ^ (12 : ℝ) ∂μ ≤
      (K * (Real.sqrt |t₁.1 - t₂.1| + |x₁ - x₂|)) ^ 6 := by
    have h12 : (fun ω ↦ |J (lineSheMildIntegrand α lam Z t₁ x₁) ω -
        J (lineSheMildIntegrand α lam Z t₂ x₂) ω| ^ (12 : ℝ)) =
        fun ω ↦ |J (lineSheMildIntegrand α lam Z t₁ x₁) ω -
          J (lineSheMildIntegrand α lam Z t₂ x₂) ω| ^ (2 * 6) := by
      ext ω; rw [← Real.rpow_natCast]; norm_num
    rw [h12, integral_abs_pow_eq_lpSqNorm_pow (by norm_num : 1 ≤ 6)]
    exact pow_le_pow_left₀ (lpSqNorm_nonneg μ 6 _) hlp6 6
  let u := Real.sqrt |t₁.1 - t₂.1|
  let v := |x₁ - x₂|
  have hadd6 : (u + v) ^ 6 ≤ 64 * (u ^ 6 + v ^ 6) := by
    have h1 : u + v ≤ 2 * max u v := by linarith [le_max_left u v, le_max_right u v]
    calc (u + v) ^ 6 ≤ (2 * max u v) ^ 6 := pow_le_pow_left₀ (by positivity) h1 6
      _ = 64 * (max u v) ^ 6 := by ring
      _ ≤ 64 * (u ^ 6 + v ^ 6) := mul_le_mul_of_nonneg_left (by
          rcases le_total u v with h | h
          · rw [max_eq_right h]; linarith [show 0 ≤ u ^ 6 by positivity]
          · rw [max_eq_left h]; linarith [show 0 ≤ v ^ 6 by positivity]) (by norm_num)
  have hu6 : u ^ 6 = |t₁.1 - t₂.1| ^ (3 : ℝ) := by
    dsimp only [u]
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, Real.sq_sqrt (abs_nonneg _), ← Real.rpow_natCast]
    norm_num
  have hv6 : v ^ 6 = |x₁ - x₂| ^ (6 : ℝ) := by
    dsimp only [v]; rw [← Real.rpow_natCast]; norm_num
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg
    (walshBdgConst_pos 6).le _) (sq_nonneg _)) hB) hCG
  calc ∫ ω, |J (lineSheMildIntegrand α lam Z t₁ x₁) ω -
          J (lineSheMildIntegrand α lam Z t₂ x₂) ω| ^ (12 : ℝ) ∂μ
    _ ≤ K ^ 6 * (u + v) ^ 6 := by rwa [mul_pow] at hpow6
    _ ≤ K ^ 6 * (64 * (u ^ 6 + v ^ 6)) := mul_le_mul_of_nonneg_left hadd6 (by positivity)
    _ = (64 * K ^ 6) * (|t₁.1 - t₂.1| ^ (3 : ℝ) + |x₁ - x₂| ^ (6 : ℝ)) := by rw [hu6, hv6]; ring

end ProbabilityTheory.SheCore
