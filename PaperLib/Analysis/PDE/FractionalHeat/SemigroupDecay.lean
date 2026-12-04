module

public import PaperLib.Analysis.PDE.FractionalHeat.KernelEstimates
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovDoubling
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Convolution.Young

/-!
# Fractional Heat Semigroup Smoothing, Compact Bounds, and Large-Time Decay

This module defines the whole-space fractional heat semigroup `PDE.fracHeatSemigroup` generated
by $-(-\Delta)^s$ ($0 < s < 1$) on
$\mathbb{R}^d = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$
via spatial convolution with `PDE.fracHeatKernel`, and establishes positivity, mass conservation,
ultracontractive $L^p \to L^q$ smoothing estimates, small-time $L^q \to L^r$ decay, two-sided
$t^{-d/(2s)}$ polynomial bounds on compact sets, and large-time convergence toward the
self-similar fundamental profile $(\int_{\mathbb{R}^d} \varphi)\,p_{s, t}$.

## Main declarations

* `PDE.fracHeatSemigroup`, `PDE.fracHeatSemigroup_def`, `PDE.fracHeatSemigroup_of_pos`,
  `PDE.fracHeatSemigroup_zero`, `PDE.fracHeatSemigroup_neg`: the fractional heat semigroup
  $(e^{-t(-\Delta)^s}\varphi)(x) = \int_{\mathbb{R}^d} p_{s, t}(x - y)\,\varphi(y)\,dy$ for
  $t > 0$, $\varphi(x)$ at $t = 0$, and $0$ for $t < 0$.
* `PDE.fracHeatSemigroup_nonneg`, `PDE.fracHeatSemigroup_pos`,
  `PDE.integrable_fracHeatSemigroup`, `PDE.integral_fracHeatSemigroup`: positivity and $L^1$
  mass conservation.
* `PDE.eLpNorm_fracHeatSemigroup_le`: ultracontractive $L^p \to L^q$ smoothing estimate
  $\|e^{-t(-\Delta)^s}\varphi\|_{L^q} \le
  \max(1, P_s(0))\,t^{-(d/(2s))(1/p - 1/q)} \|\varphi\|_{L^p}$
  for $1 \le p \le q \le \infty$.
* `PDE.tendsto_rpow_mul_eLpNorm_fracHeatSemigroup_zero`: small-time $L^q \to L^r$ decay
  $\lim_{t \to 0^+} t^{(d/(2s))(1/q - 1/r)} \|e^{-t(-\Delta)^s}\varphi\|_{L^r} = 0$ for
  $1 \le q < r \le \infty$ and $\varphi \in L^q(\mathbb{R}^d)$.
* `PDE.exists_fracHeatSemigroup_compact_bounds`: two-sided polynomial bounds
  $C^{-1} t^{-d/(2s)} \le (e^{-t(-\Delta)^s}\varphi)(x) \le C t^{-d/(2s)}$ on compact sets
  $K \subset \mathbb{R}^d$ for $t \ge 1$ and nontrivial nonnegative $\varphi \in L^1(\mathbb{R}^d)$.
* `PDE.tendsto_eLpNorm_fracHeatSemigroup_sub_mass_L1`,
  `PDE.tendsto_rpow_mul_eLpNorm_fracHeatSemigroup_sub_mass_top`: large-time convergence in $L^1$
  and $t^{d/(2s)}$-rescaled $L^\infty$ toward $(\int_{\mathbb{R}^d} \varphi)\,p_{s, t}$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Convolution ENNReal NNReal Real

namespace PDE

/-! ### Semigroup Definition, Positivity, and Mass Conservation -/

/-- The whole-space fractional heat semigroup $(e^{-t(-\Delta)^s}\varphi)(x)$ on $\mathbb{R}^d$,
defined by convolution with `PDE.fracHeatKernel d s t` for $t > 0$, $\varphi(x)$ at $t = 0$,
and $0$ for $t < 0$. -/
def fracHeatSemigroup (d : ℕ) (s t : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then
    ∫ y : EuclideanSpace ℝ (Fin d), fracHeatKernel d s t (x - y) * φ y
  else if t = 0 then φ x else 0

/-- Unfolding formula for `PDE.fracHeatSemigroup`. -/
@[grind =]
lemma fracHeatSemigroup_def (d : ℕ) (s t : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatSemigroup d s t φ x =
      if 0 < t then
        ∫ y : EuclideanSpace ℝ (Fin d), fracHeatKernel d s t (x - y) * φ y
      else if t = 0 then φ x else 0 := rfl

/-- Positive-time convolution representation of `PDE.fracHeatSemigroup`. -/
lemma fracHeatSemigroup_of_pos {d : ℕ} (s : ℝ) {t : ℝ} (ht : 0 < t)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatSemigroup d s t φ x =
      ∫ y : EuclideanSpace ℝ (Fin d), fracHeatKernel d s t (x - y) * φ y := by
  rw [fracHeatSemigroup_def, ite_eq_left ht]

/-- At $t = 0$, `PDE.fracHeatSemigroup` acts as the identity on $\varphi$. -/
@[simp]
lemma fracHeatSemigroup_zero (d : ℕ) (s : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatSemigroup d s 0 φ x = φ x := by
  simp [fracHeatSemigroup_def]

/-- For $t < 0$, `PDE.fracHeatSemigroup` vanishes identically. -/
@[simp, grind =]
lemma fracHeatSemigroup_neg {d : ℕ} (s : ℝ) {t : ℝ} (ht : t < 0)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatSemigroup d s t φ x = 0 := by
  rw [fracHeatSemigroup_def, ite_eq_right (not_lt.mpr ht.le), ite_eq_right ht.ne]

private lemma fracHeatSemigroup_eq_convolution {d : ℕ} (s : ℝ) {t : ℝ} (ht : 0 < t)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    fracHeatSemigroup d s t φ =
      (fracHeatKernel d s t ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] φ) := by
  ext x
  rw [fracHeatSemigroup_of_pos s ht, convolution_mul,
    ← integral_sub_left_eq_self (fun y ↦ fracHeatKernel d s t y * φ (x - y)) volume x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp [sub_sub_cancel]

/-- Nonnegativity of `PDE.fracHeatSemigroup` for $t \ge 0$ and $\varphi \ge 0$. -/
theorem fracHeatSemigroup_nonneg {d : ℕ} (s : ℝ) {t : ℝ} (ht : 0 ≤ t)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ∀ y, 0 ≤ φ y)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fracHeatSemigroup d s t φ x := by
  rcases ht.eq_or_lt with rfl | ht0
  · simp [hφ x]
  · rw [fracHeatSemigroup_of_pos s ht0]
    exact integral_nonneg fun y ↦ mul_nonneg (fracHeatKernel_nonneg d s t (x - y)) (hφ y)

/-- Strict positivity of `PDE.fracHeatSemigroup d s t φ x` for $0 < s \le 1$, $t > 0$, and
nontrivial nonnegative $\varphi \in L^1(\mathbb{R}^d)$ with $\int_{\mathbb{R}^d} \varphi > 0$. -/
theorem fracHeatSemigroup_pos {d : ℕ} {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_int : Integrable φ volume)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin d), φ y)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < fracHeatSemigroup d s t φ x := by
  have hint_prod : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      fracHeatKernel d s t (x - y) * φ y) volume := by
    refine (hφ_int.const_mul (t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s 0)).mono'
      (((continuous_fracHeatKernel hs0 hs1 t).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hφ_int.aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (fracHeatKernel_nonneg d s t _) (hφ_nn y))]
    exact mul_le_mul_of_nonneg_right (fracHeatKernel_le_onDiag hs0 hs1 ht _) (hφ_nn y)
  have hnn : 0 ≤ fracHeatSemigroup d s t φ x := fracHeatSemigroup_nonneg s ht.le hφ_nn x
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ ?_)
  rw [fracHeatSemigroup_of_pos s ht,
    integral_eq_zero_iff_of_nonneg_ae
      (.of_forall fun y ↦ mul_nonneg (fracHeatKernel_nonneg d s t _) (hφ_nn y)) hint_prod] at h0
  have hae : φ =ᵐ[volume] 0 := h0.mono fun y hy ↦ by
    rcases mul_eq_zero.mp hy with hk | hfy
    · exact absurd hk (fracHeatKernel_pos hs0 hs1 ht (x - y)).ne'
    · exact hfy
  rw [integral_congr_ae hae] at hφ_pos
  simp at hφ_pos

/-- Bochner integrability of `PDE.fracHeatSemigroup d s t φ` for $0 < s \le 1$, $t > 0$, and
$\varphi \in L^1(\mathbb{R}^d)$. -/
theorem integrable_fracHeatSemigroup {d : ℕ} {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Integrable φ volume) :
    Integrable (fracHeatSemigroup d s t φ) volume := by
  rw [fracHeatSemigroup_eq_convolution s ht]
  exact (integrable_fracHeatKernel hs0 hs1 ht).integrable_convolution
    (ContinuousLinearMap.mul ℝ ℝ) hφ

/-- Conservation of total mass $\int_{\mathbb{R}^d} (e^{-t(-\Delta)^s}\varphi)(x)\,dx =
\int_{\mathbb{R}^d} \varphi(y)\,dy$ for $0 < s \le 1$, $t > 0$, and
$\varphi \in L^1(\mathbb{R}^d)$. -/
theorem integral_fracHeatSemigroup {d : ℕ} {s t : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Integrable φ volume) :
    ∫ x : EuclideanSpace ℝ (Fin d), fracHeatSemigroup d s t φ x =
      ∫ y : EuclideanSpace ℝ (Fin d), φ y := by
  rw [fracHeatSemigroup_eq_convolution s ht,
    integral_convolution (ContinuousLinearMap.mul ℝ ℝ)
      (integrable_fracHeatKernel hs0 hs1 ht) hφ,
    ContinuousLinearMap.mul_apply', integral_fracHeatKernel_eq_one hs0 hs1 ht, one_mul]

/-! ### Ultracontractive $L^p \to L^q$ Smoothing and Small-Time Behavior -/

private lemma eLpNorm_fracHeatProfile_le_max {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (fracHeatProfile d s) r volume ≤ ENNReal.ofReal (max 1 (fracHeatProfile d s 0)) := by
  set c : ℝ := fracHeatProfile d s 0
  have hc : 0 < c := fracHeatProfile_pos hs0 hs1.le 0
  have hm : AEStronglyMeasurable (fracHeatProfile d s) volume :=
    (continuous_fracHeatProfile hs0 hs1.le).aestronglyMeasurable
  by_cases hrt : r = ∞
  · subst r
    rw [eLpNorm_exponent_top hm]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
    rw [Real.eNorm_eq_ofReal (fracHeatProfile_nonneg d s x)]
    exact ENNReal.ofReal_le_ofReal
      ((fracHeatProfile_le_onDiag hs0 hs1.le x).trans (le_max_right _ _))
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hrr : 1 ≤ r.toReal := by exact_mod_cast ENNReal.toReal_mono hrt hr
    have hpow (x : EuclideanSpace ℝ (Fin d)) :
        ‖fracHeatProfile d s x‖ₑ ^ r.toReal ≤
          ENNReal.ofReal (c ^ (r.toReal - 1)) * ENNReal.ofReal (fracHeatProfile d s x) := by
      have hnn := fracHeatProfile_nonneg d s x
      rw [Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases hnn.eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), mul_zero]
      · calc fracHeatProfile d s x ^ r.toReal
              = fracHeatProfile d s x ^ (r.toReal - 1) * fracHeatProfile d s x := by
                rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
          _ ≤ c ^ (r.toReal - 1) * fracHeatProfile d s x :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hnn (fracHeatProfile_le_onDiag hs0 hs1.le x) (by linarith)) hnn
    have hint : ∫⁻ x : EuclideanSpace ℝ (Fin d), ‖fracHeatProfile d s x‖ₑ ^ r.toReal ≤
        ENNReal.ofReal (c ^ (r.toReal - 1)) := by
      calc (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖fracHeatProfile d s x‖ₑ ^ r.toReal)
            ≤ ∫⁻ x : EuclideanSpace ℝ (Fin d),
                ENNReal.ofReal (c ^ (r.toReal - 1)) * ENNReal.ofReal (fracHeatProfile d s x) :=
              lintegral_mono hpow
        _ = ENNReal.ofReal (c ^ (r.toReal - 1)) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                ← ofReal_integral_eq_lintegral_ofReal (integrable_fracHeatProfile hs0 hs1.le)
                  (.of_forall (fracHeatProfile_nonneg d s)),
                integral_fracHeatProfile_eq_one hs0 hs1.le, ENNReal.ofReal_one, mul_one]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt hm]
    have hpow_le : (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖fracHeatProfile d s x‖ₑ ^ r.toReal) ^
          (1 / r.toReal) ≤
        ENNReal.ofReal (c ^ (r.toReal - 1)) ^ (1 / r.toReal) :=
      ENNReal.rpow_le_rpow hint (by positivity)
    refine hpow_le.trans ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc _), ← Real.rpow_mul hc.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp_le : (r.toReal - 1) * (1 / r.toReal) ≤ 1 := by
      have hrp : 0 < r.toReal := by positivity
      rw [mul_one_div, div_le_one hrp]; linarith
    rcases le_or_gt 1 c with hc1 | hc1
    · calc c ^ ((r.toReal - 1) * (1 / r.toReal)) ≤ c ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hc1 hexp_le
        _ = c := Real.rpow_one c
        _ ≤ max 1 c := le_max_right 1 c
    · calc c ^ ((r.toReal - 1) * (1 / r.toReal)) ≤ 1 :=
              Real.rpow_le_one hc.le hc1.le (mul_nonneg (by linarith) (by positivity))
        _ ≤ max 1 c := le_max_left 1 c

/-- **Ultracontractive $L^p \to L^q$ smoothing estimate**: for $d \ge 1$, $0 < s < 1$,
$1 \le p \le q \le \infty$, $t > 0$, and strongly measurable
$\varphi : \mathbb{R}^d \to \mathbb{R}$,
$$\|e^{-t(-\Delta)^s}\varphi\|_{L^q(\mathbb{R}^d)} \le
\max\{1, P_s(0)\}\,t^{-\frac{d}{2s}\left(\frac{1}{p} - \frac{1}{q}\right)}
\|\varphi\|_{L^p(\mathbb{R}^d)}.$$ -/
theorem eLpNorm_fracHeatSemigroup_le {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) {t : ℝ} (ht : 0 < t)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : AEStronglyMeasurable φ volume) :
    eLpNorm (fracHeatSemigroup d s t φ) q volume ≤
      ENNReal.ofReal (max 1 (fracHeatProfile d s 0) *
        t ^ (-(d : ℝ) / (2 * s) * (p.toReal⁻¹ - q.toReal⁻¹))) *
      eLpNorm φ p volume := by
  let rInv : ℝ≥0∞ := 1 + q⁻¹ - p⁻¹
  let r : ℝ≥0∞ := rInv⁻¹
  have hqp_inv : q⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hpq
  have hrInv_le_one : rInv ≤ 1 := tsub_le_iff_right.mpr (add_le_add_right hqp_inv 1)
  have hr : 1 ≤ r := ENNReal.one_le_inv.mpr hrInv_le_one
  have hrpq : r⁻¹ + p⁻¹ = 1 + q⁻¹ := by
    dsimp only [r, rInv]
    rw [inv_inv, tsub_add_cancel_of_le ((ENNReal.inv_le_one.mpr hp).trans le_self_add)]
  have hyoung := MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
    (ContinuousLinearMap.mul ℝ ℝ) hr hp hrpq
    (continuous_fracHeatKernel hs0 hs1.le t).aestronglyMeasurable hφ
  have hmul_norm : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ = 1 := by simp
  rw [← fracHeatSemigroup_eq_convolution s ht, hmul_norm, one_mul] at hyoung
  have hk_bound : eLpNorm (fracHeatKernel d s t) r volume ≤
      ENNReal.ofReal (max 1 (fracHeatProfile d s 0) *
        t ^ (-(d : ℝ) / (2 * s) * (p.toReal⁻¹ - q.toReal⁻¹))) := by
    by_cases hrt : r = ∞
    · have hrInv_zero : rInv = 0 := by
        simpa [r] using congrArg (·⁻¹) hrt
      have hp1 : p = 1 := by
        have h1q : 1 + q⁻¹ ≤ p⁻¹ := tsub_eq_zero_iff_le.mp hrInv_zero
        have hp_le1 : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hp
        have hq0 : q⁻¹ = 0 := by
          have : 1 + q⁻¹ ≤ 1 + 0 := by simpa using h1q.trans hp_le1
          exact le_antisymm
            ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp this) zero_le
        have hp_inv1 : p⁻¹ = 1 := le_antisymm hp_le1 (by simpa [hq0] using h1q)
        simpa using congrArg (·⁻¹) hp_inv1
      have hqt : q = ∞ := by
        have h1q : 1 + q⁻¹ ≤ 1 := by
          have h := tsub_eq_zero_iff_le.mp hrInv_zero
          simpa [hp1] using h
        have hq0 : q⁻¹ = 0 := le_antisymm
          ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (by simpa using h1q)) zero_le
        simpa using congrArg (·⁻¹) hq0
      subst p q
      rw [hrt, eLpNorm_fracHeatKernel_top_eq hd hs0 hs1 ht, mul_comm,
        ENNReal.ofReal_mul (le_max_of_le_left zero_le_one)]
      simp only [ENNReal.toReal_one, inv_one, ENNReal.toReal_top, inv_zero, sub_zero, mul_one]
      exact mul_le_mul_of_nonneg_right (eLpNorm_fracHeatProfile_le_max hs0 hs1 le_top) zero_le
    · have hrt_ne : r ≠ ∞ := hrt
      have h_toReal : 1 - r.toReal⁻¹ = p.toReal⁻¹ - q.toReal⁻¹ := by
        have hr_inv_ne : r⁻¹ ≠ ∞ := by
          have : r⁻¹ = rInv := inv_inv rInv
          rw [this]
          exact ne_top_of_le_ne_top ENNReal.one_ne_top hrInv_le_one
        have hr_eq := congrArg ENNReal.toReal hrpq
        rw [ENNReal.toReal_add hr_inv_ne (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp).ne'),
          ENNReal.toReal_add ENNReal.one_ne_top
            (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le (hp.trans hpq)).ne'),
          ENNReal.toReal_one, ENNReal.toReal_inv r, ENNReal.toReal_inv p,
          ENNReal.toReal_inv q] at hr_eq
        linarith
      rw [eLpNorm_fracHeatKernel_eq hd hs0 hs1 ht hr hrt_ne, h_toReal, mul_comm,
        ENNReal.ofReal_mul (le_max_of_le_left zero_le_one)]
      exact mul_le_mul_of_nonneg_right (eLpNorm_fracHeatProfile_le_max hs0 hs1 hr) zero_le
  exact hyoung.trans (mul_le_mul_of_nonneg_right hk_bound zero_le)

/-- **Small-time $L^q \to L^r$ decay**: for $d \ge 1$, $0 < s < 1$, $1 \le q < r \le \infty$,
$\delta = \frac{d}{2s}(\frac{1}{q} - \frac{1}{r})$, and $\varphi \in L^q(\mathbb{R}^d)$,
$$\lim_{t \to 0^+} t^{\delta}\,\bigl\|e^{-t(-\Delta)^s}\varphi\bigr\|_{L^r(\mathbb{R}^d)} = 0.$$ -/
theorem tendsto_rpow_mul_eLpNorm_fracHeatSemigroup_zero {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {q r : ℝ≥0∞} (hq : 1 ≤ q) (hqr : q < r)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : MemLp φ q volume) :
    Tendsto
      (fun t : ℝ ↦ t ^ ((d : ℝ) / (2 * s) * (q.toReal⁻¹ - r.toReal⁻¹)) *
        (eLpNorm (fracHeatSemigroup d s t φ) r volume).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  have hqt : q ≠ ∞ := hqr.ne_top
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  have hqr_inv : r.toReal⁻¹ < q.toReal⁻¹ := by
    by_cases hrt : r = ∞
    · subst r; simp [hq_pos]
    · exact inv_strictAnti₀ hq_pos ((ENNReal.toReal_lt_toReal hqt hrt).mpr hqr)
  set δ : ℝ := (d : ℝ) / (2 * s) * (q.toReal⁻¹ - r.toReal⁻¹)
  have hδ : 0 < δ := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    exact mul_pos (div_pos hd_pos (by positivity)) (sub_pos.mpr hqr_inv)
  set C : ℝ := max 1 (fracHeatProfile d s 0)
  have hC : 1 ≤ C := le_max_left 1 _
  have hC_pos : 0 < C := zero_lt_one.trans_le hC
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨ψ, hψ_dist, hψ_mem⟩ := hφ.exists_simpleFunc_eLpNorm_sub_lt hqt
    (ENNReal.ofReal_pos.mpr (div_pos hε (mul_pos two_pos hC_pos))).ne'
  have hψ_bdd : ∃ M > 0, ∀ x, |ψ x| ≤ M := by
    let S := ψ.range
    have hS : S.Nonempty := ⟨ψ 0, SimpleFunc.mem_range_self ψ 0⟩
    refine ⟨S.sup' hS (fun c ↦ |c|) + 1, by
      have := S.le_sup' (fun c ↦ |c|) hS.choose_spec
      linarith [abs_nonneg hS.choose], fun x ↦ ?_⟩
    exact (S.le_sup' (fun c ↦ |c|) (SimpleFunc.mem_range_self ψ x)).trans (by linarith)
  obtain ⟨M, hM, hψ_le_M⟩ := hψ_bdd
  have hψ_mem_r : MemLp (⇑ψ) r volume := by
    by_cases hrt : r = ∞
    · subst r
      exact memLp_top_of_bound ψ.aestronglyMeasurable M (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hψ_le_M x)
    · have hr0 : r ≠ 0 := (zero_lt_one.trans_le (hq.trans hqr.le)).ne'
      have hr_pos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
      have hpow (x : EuclideanSpace ℝ (Fin d)) :
          ‖ψ x‖ₑ ^ r.toReal ≤ ENNReal.ofReal (M ^ (r.toReal - q.toReal)) * ‖ψ x‖ₑ ^ q.toReal := by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rcases (abs_nonneg (ψ x)).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow hr_pos.ne', Real.zero_rpow hq_pos.ne', mul_zero]
        · calc |ψ x| ^ r.toReal
                = |ψ x| ^ (r.toReal - q.toReal) * |ψ x| ^ q.toReal := by
                  rw [← Real.rpow_add hpos]; congr 1; ring
            _ ≤ M ^ (r.toReal - q.toReal) * |ψ x| ^ q.toReal :=
                  mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow (abs_nonneg _) (hψ_le_M x)
                      (sub_nonneg.mpr ((ENNReal.toReal_le_toReal hqt hrt).mpr hqr.le)))
                    (Real.rpow_nonneg (abs_nonneg _) _)
      rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hrt ψ.aestronglyMeasurable]
      have hlint : ∫⁻ x, ‖ψ x‖ₑ ^ r.toReal ≤
          ENNReal.ofReal (M ^ (r.toReal - q.toReal)) * ∫⁻ x, ‖ψ x‖ₑ ^ q.toReal := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono hpow
      have hq_lint : ∫⁻ x, ‖ψ x‖ₑ ^ q.toReal < ∞ := by
        have := hψ_mem.eLpNorm_lt_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt ψ.aestronglyMeasurable] at this
        exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq_pos)).mp this
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq_lint)).ne
  set N_r : ℝ := (eLpNorm (⇑ψ) r volume).toReal
  have hN_r : 0 ≤ N_r := ENNReal.toReal_nonneg
  have h_lim_t : Tendsto (fun t : ℝ ↦ C * t ^ δ * N_r) (𝓝[>] 0) (𝓝 0) := by
    have ht0 : Tendsto (fun t : ℝ ↦ t ^ δ) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hδ.ne'] using (Real.continuous_rpow_const hδ.le).tendsto 0
    have hmul := ((tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) ht0).const_mul C).mul_const
      N_r
    simpa only [mul_zero, zero_mul] using hmul
  obtain ⟨η, hη, hη_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp h_lim_t (ε / 2) (half_pos hε)
  refine ⟨η, hη, fun t ht_mem ht_dist ↦ ?_⟩
  have ht : 0 < t := ht_mem
  have hsub_mem : MemLp (φ - ⇑ψ) q volume := hφ.sub hψ_mem
  have hlin : fracHeatSemigroup d s t φ =
      fracHeatSemigroup d s t (φ - ⇑ψ) + fracHeatSemigroup d s t ⇑ψ := by
    have hq_conj : q.HolderConjugate q.conjExponent := ENNReal.HolderConjugate.conjExponent hq
    have h1_le_conj : 1 ≤ q.conjExponent := by
      rw [← inv_inv q.conjExponent]
      refine ENNReal.one_le_inv.mpr ?_
      have hsum : q⁻¹ + q.conjExponent⁻¹ = 1 := by simpa using hq_conj.inv_add_inv_eq_inv
      calc q.conjExponent⁻¹ ≤ q⁻¹ + q.conjExponent⁻¹ := le_add_self
        _ = 1 := hsum
    have hk_mem (x : EuclideanSpace ℝ (Fin d)) :
        MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ fracHeatKernel d s t (x - y))
          q.conjExponent volume :=
      (memLp_fracHeatKernel hd hs0 hs1 ht h1_le_conj).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)
    ext x
    have hadd :=
      integral_add ((hk_mem x).integrable_mul hsub_mem) ((hk_mem x).integrable_mul hψ_mem)
    rw [Pi.add_apply, fracHeatSemigroup_of_pos s ht, fracHeatSemigroup_of_pos s ht,
      fracHeatSemigroup_of_pos s ht]
    refine Eq.trans ?_ hadd
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  have hm1 : AEStronglyMeasurable (fracHeatSemigroup d s t (φ - ⇑ψ)) volume := by
    rw [fracHeatSemigroup_eq_convolution s ht]
    exact (continuous_fracHeatKernel hs0 hs1.le t).aestronglyMeasurable.convolution _
      hsub_mem.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fracHeatSemigroup d s t ⇑ψ) volume := by
    rw [fracHeatSemigroup_eq_convolution s ht]
    exact (continuous_fracHeatKernel hs0 hs1.le t).aestronglyMeasurable.convolution _
      ψ.aestronglyMeasurable
  have htri : eLpNorm (fracHeatSemigroup d s t φ) r volume ≤
      eLpNorm (fracHeatSemigroup d s t (φ - ⇑ψ)) r volume +
        eLpNorm (fracHeatSemigroup d s t ⇑ψ) r volume := by
    rw [hlin]; exact eLpNorm_add_le (le_trans hq hqr.le)
  have hb1 := eLpNorm_fracHeatSemigroup_le hd hs0 hs1 hq hqr.le ht hsub_mem.aestronglyMeasurable
  have hb2 := eLpNorm_fracHeatSemigroup_le hd hs0 hs1 (hq.trans hqr.le) le_rfl ht
    ψ.aestronglyMeasurable
  simp only [sub_self, mul_zero, Real.rpow_zero, mul_one] at hb2
  have hb1_lt : eLpNorm (fracHeatSemigroup d s t (φ - ⇑ψ)) r volume < ∞ :=
    hb1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsub_mem.eLpNorm_lt_top)
  have hb2_lt : eLpNorm (fracHeatSemigroup d s t ⇑ψ) r volume < ∞ :=
    hb2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hψ_mem_r.eLpNorm_lt_top)
  have h_toReal_le : (eLpNorm (fracHeatSemigroup d s t φ) r volume).toReal ≤
      (C * t ^ (-δ)) * (eLpNorm (φ - ⇑ψ) q volume).toReal + C * N_r := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb1_lt.ne, hb2_lt.ne⟩) htri
    rw [ENNReal.toReal_add hb1_lt.ne hb2_lt.ne] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hsub_mem.eLpNorm_lt_top.ne) hb1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hψ_mem_r.eLpNorm_lt_top.ne) hb2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_pos.le] at h3
    have hneg : -(d : ℝ) / (2 * s) * (q.toReal⁻¹ - r.toReal⁻¹) = -δ := by dsimp [δ]; ring
    rw [hneg] at h2
    exact h1.trans (add_le_add h2 h3)
  have h_prod : t ^ δ * (eLpNorm (fracHeatSemigroup d s t φ) r volume).toReal ≤
      C * (eLpNorm (φ - ⇑ψ) q volume).toReal + C * t ^ δ * N_r := by
    calc t ^ δ * (eLpNorm (fracHeatSemigroup d s t φ) r volume).toReal
          ≤ t ^ δ * ((C * t ^ (-δ)) * (eLpNorm (φ - ⇑ψ) q volume).toReal + C * N_r) :=
            mul_le_mul_of_nonneg_left h_toReal_le (Real.rpow_nonneg ht.le _)
      _ = C * (t ^ δ * t ^ (-δ)) * (eLpNorm (φ - ⇑ψ) q volume).toReal + C * t ^ δ * N_r := by
            ring
      _ = C * (eLpNorm (φ - ⇑ψ) q volume).toReal + C * t ^ δ * N_r := by
            rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, mul_one]
  have h_psi_real : (eLpNorm (φ - ⇑ψ) q volume).toReal < ε / (2 * C) := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hψ_dist
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have h_term1 : C * (eLpNorm (φ - ⇑ψ) q volume).toReal < ε / 2 := by
    calc C * (eLpNorm (φ - ⇑ψ) q volume).toReal
          < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left h_psi_real hC_pos
      _ = ε / 2 := by field_simp [hC_pos.ne']
  have h_term2 : C * t ^ δ * N_r < ε / 2 := by
    have := hη_bound ht_mem ht_dist
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  linarith

/-! ### Compact-Set Polynomial Bounds and Large-Time Asymptotic Profile -/

/-- **Two-sided polynomial bounds on compact sets**: for $d \ge 1$, $0 < s < 1$,
nontrivial nonnegative $\varphi \in L^1(\mathbb{R}^d)$ with $m = \int_{\mathbb{R}^d} \varphi > 0$,
and any compact subset $K \subset \mathbb{R}^d$, there exists $C > 1$ such that for all $t \ge 1$
and $x \in K$,
$$C^{-1} t^{-d/(2s)} \le \bigl(e^{-t(-\Delta)^s}\varphi\bigr)(x) \le C\,t^{-d/(2s)}.$$ -/
theorem exists_fracHeatSemigroup_compact_bounds {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ_int : Integrable φ volume)
    (hφ_nn : ∀ y, 0 ≤ φ y) (hφ_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin d), φ y)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    ∃ C > 1, ∀ t ≥ 1, ∀ x ∈ K,
      C⁻¹ * t ^ (-(d : ℝ) / (2 * s)) ≤ fracHeatSemigroup d s t φ x ∧
        fracHeatSemigroup d s t φ x ≤ C * t ^ (-(d : ℝ) / (2 * s)) := by
  set m : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), φ y
  have hlim_ball : Tendsto
      (fun n : ℕ ↦ ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ), φ y)
      atTop (𝓝 m) := by
    have hcongr : (fun n : ℕ ↦
          ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ), φ y) =
        fun n : ℕ ↦ ∫ y : EuclideanSpace ℝ (Fin d),
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (n : ℝ)).indicator φ y :=
      funext fun n ↦ (integral_indicator Metric.isClosed_closedBall.measurableSet).symm
    rw [hcongr]
    refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖φ y‖)
      (fun n ↦ hφ_int.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet)
      hφ_int.norm
      (fun n ↦ .of_forall fun y ↦ norm_indicator_le_norm_self φ y)
      (.of_forall fun y ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖y‖⌉₊] with n hn
    rw [indicator_of_mem]
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Nat.le_ceil ‖y‖).trans (Nat.cast_le.mpr hn)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim_ball.eventually (Ioi_mem_nhds (half_lt_self hφ_pos)))
  obtain ⟨R₂, hR₂⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  set R : ℝ := max (max (N : ℝ) R₂) 1
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hK_sub : K ⊆ Metric.closedBall 0 R :=
    hR₂.trans (Metric.closedBall_subset_closedBall ((le_max_right _ _).trans (le_max_left _ _)))
  have hball_mass : m / 2 ≤ ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, φ y := by
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (N : ℝ) ⊆
        Metric.closedBall 0 R :=
      Metric.closedBall_subset_closedBall ((le_max_left _ _).trans (le_max_left _ _))
    exact (hN N le_rfl).le.trans (setIntegral_mono_set hφ_int.integrableOn
      (.of_forall hφ_nn) hsub.eventuallySubset)
  obtain ⟨c_s, hc_s, _, _, hprof_bds⟩ := exists_fracHeatProfile_bounds hd hs0 hs1
  set α : ℝ := c_s * (1 + 2 * R) ^ (-(d : ℝ) - 2 * s) * (m / 2)
  have hα : 0 < α := by positivity
  set C : ℝ := max 2 (max (fracHeatProfile d s 0 * m + 1) (α⁻¹ + 1))
  have hC : 1 < C := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  refine ⟨C, hC, fun t ht x hxK ↦ ⟨?_, ?_⟩⟩
  · have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hxR : ‖x‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hK_sub hxK
    have ht_scale : t ^ (-(1 : ℝ) / (2 * s)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos ht
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    have hlow_pt : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
        (c_s * (1 + 2 * R) ^ (-(d : ℝ) - 2 * s) * t ^ (-(d : ℝ) / (2 * s))) * φ y ≤
          fracHeatKernel d s t (x - y) * φ y := by
      intro y hy
      have hyR : ‖y‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      have hxy : ‖t ^ (-(1 : ℝ) / (2 * s)) • (x - y)‖ ≤ 2 * R := by
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
        calc t ^ (-(1 : ℝ) / (2 * s)) * ‖x - y‖
              ≤ 1 * (‖x‖ + ‖y‖) :=
                mul_le_mul ht_scale (norm_sub_le x y) (norm_nonneg _) zero_le_one
          _ ≤ 2 * R := by linarith
      have hpow_ge : (1 + 2 * R) ^ (-(d : ℝ) - 2 * s) ≤
          (1 + ‖t ^ (-(1 : ℝ) / (2 * s)) • (x - y)‖) ^ (-(d : ℝ) - 2 * s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hk_ge : c_s * (1 + 2 * R) ^ (-(d : ℝ) - 2 * s) * t ^ (-(d : ℝ) / (2 * s)) ≤
          fracHeatKernel d s t (x - y) := by
        rw [fracHeatKernel_of_pos s ht0]
        calc c_s * (1 + 2 * R) ^ (-(d : ℝ) - 2 * s) * t ^ (-(d : ℝ) / (2 * s))
              = t ^ (-(d : ℝ) / (2 * s)) * (c_s * (1 + 2 * R) ^ (-(d : ℝ) - 2 * s)) := by ring
          _ ≤ t ^ (-(d : ℝ) / (2 * s)) *
                (c_s * (1 + ‖t ^ (-(1 : ℝ) / (2 * s)) • (x - y)‖) ^ (-(d : ℝ) - 2 * s)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_ge hc_s.le)
                (Real.rpow_nonneg ht0.le _)
          _ ≤ t ^ (-(d : ℝ) / (2 * s)) *
                fracHeatProfile d s (t ^ (-(1 : ℝ) / (2 * s)) • (x - y)) :=
              mul_le_mul_of_nonneg_left (hprof_bds _).1 (Real.rpow_nonneg ht0.le _)
      exact mul_le_mul_of_nonneg_right hk_ge (hφ_nn y)
    have hint_prod : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        fracHeatKernel d s t (x - y) * φ y) volume := by
      refine (hφ_int.const_mul (t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s 0)).mono'
        (((continuous_fracHeatKernel hs0 hs1.le t).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hφ_int.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (fracHeatKernel_nonneg d s t _) (hφ_nn y))]
      exact mul_le_mul_of_nonneg_right (fracHeatKernel_le_onDiag hs0 hs1.le ht0 _) (hφ_nn y)
    have hset_le : ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          fracHeatKernel d s t (x - y) * φ y ≤
        fracHeatSemigroup d s t φ x := by
      rw [fracHeatSemigroup_of_pos s ht0]
      exact setIntegral_le_integral hint_prod
        (.of_forall fun y ↦ mul_nonneg (fracHeatKernel_nonneg d s t _) (hφ_nn y))
    have hball_le : α * t ^ (-(d : ℝ) / (2 * s)) ≤
        ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R,
          fracHeatKernel d s t (x - y) * φ y := by
      have h1 := setIntegral_mono_on (hφ_int.integrableOn.const_mul _)
        hint_prod.integrableOn Metric.isClosed_closedBall.measurableSet hlow_pt
      rw [integral_const_mul] at h1
      calc α * t ^ (-(d : ℝ) / (2 * s))
            = (c_s * (1 + 2 * R) ^ (-(d : ℝ) - 2 * s) * t ^ (-(d : ℝ) / (2 * s))) * (m / 2) := by
              dsimp [α]; ring
        _ ≤ (c_s * (1 + 2 * R) ^ (-(d : ℝ) - 2 * s) * t ^ (-(d : ℝ) / (2 * s))) *
              ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, φ y :=
            mul_le_mul_of_nonneg_left hball_mass (by positivity)
        _ ≤ _ := h1
    have hCinv : C⁻¹ ≤ α := by
      have hC_ge : α⁻¹ ≤ C := by
        linarith [le_max_right (fracHeatProfile d s 0 * m + 1) (α⁻¹ + 1),
          le_max_right (2 : ℝ) (max (fracHeatProfile d s 0 * m + 1) (α⁻¹ + 1))]
      simpa using inv_anti₀ (inv_pos.mpr hα) hC_ge
    calc C⁻¹ * t ^ (-(d : ℝ) / (2 * s))
          ≤ α * t ^ (-(d : ℝ) / (2 * s)) :=
            mul_le_mul_of_nonneg_right hCinv (Real.rpow_nonneg ht0.le _)
      _ ≤ fracHeatSemigroup d s t φ x := hball_le.trans hset_le
  · have ht0 : 0 < t := zero_lt_one.trans_le ht
    rw [fracHeatSemigroup_of_pos s ht0]
    have hup_pt : ∀ y : EuclideanSpace ℝ (Fin d),
        fracHeatKernel d s t (x - y) * φ y ≤
          (t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s 0) * φ y := fun y ↦
      mul_le_mul_of_nonneg_right (fracHeatKernel_le_onDiag hs0 hs1.le ht0 _) (hφ_nn y)
    have hint_prod : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
        fracHeatKernel d s t (x - y) * φ y) volume := by
      refine (hφ_int.const_mul (t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s 0)).mono'
        (((continuous_fracHeatKernel hs0 hs1.le t).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            hφ_int.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (fracHeatKernel_nonneg d s t _) (hφ_nn y))]
      exact hup_pt y
    have hC_ge : fracHeatProfile d s 0 * m ≤ C := by
      linarith [le_max_left (fracHeatProfile d s 0 * m + 1) (α⁻¹ + 1),
        le_max_right (2 : ℝ) (max (fracHeatProfile d s 0 * m + 1) (α⁻¹ + 1))]
    calc ∫ y : EuclideanSpace ℝ (Fin d), fracHeatKernel d s t (x - y) * φ y
          ≤ ∫ y : EuclideanSpace ℝ (Fin d),
              (t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s 0) * φ y :=
            integral_mono hint_prod (hφ_int.const_mul _) hup_pt
      _ = (fracHeatProfile d s 0 * m) * t ^ (-(d : ℝ) / (2 * s)) := by
            rw [integral_const_mul]; dsimp [m]; ring
      _ ≤ C * t ^ (-(d : ℝ) / (2 * s)) :=
            mul_le_mul_of_nonneg_right hC_ge (Real.rpow_nonneg ht0.le _)

private lemma fracHeatSemigroup_sub_mass_eq {d : ℕ} {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (ht : 0 < t) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Integrable φ volume)
    (x : EuclideanSpace ℝ (Fin d)) :
    fracHeatSemigroup d s t φ x - (∫ y : EuclideanSpace ℝ (Fin d), φ y) * fracHeatKernel d s t x =
      ∫ y : EuclideanSpace ℝ (Fin d),
        (fracHeatKernel d s t (x - y) - fracHeatKernel d s t x) * φ y := by
  have h1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      fracHeatKernel d s t (x - y) * φ y) volume := by
    refine (hφ.norm.const_mul (t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s 0)).mono'
      (((continuous_fracHeatKernel hs0 hs1.le t).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
      (.of_forall fun y ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (fracHeatKernel_nonneg d s t _)]
    exact mul_le_mul_of_nonneg_right (fracHeatKernel_le_onDiag hs0 hs1.le ht _) (norm_nonneg _)
  have h2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      fracHeatKernel d s t x * φ y) volume := hφ.const_mul _
  rw [fracHeatSemigroup_of_pos s ht, mul_comm, ← integral_const_mul, ← integral_sub h1 h2]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  ring

private lemma tendsto_scaled_smul_zero {d : ℕ} {s : ℝ} (hs0 : 0 < s)
    (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ ↦ t ^ (-(1 : ℝ) / (2 * s)) • y) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ ↦ t ^ (-(1 : ℝ) / (2 * s))) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by positivity : 0 < (1 : ℝ) / (2 * s)) |>.congr fun t ↦ by
      rw [neg_div]
  simpa only [zero_smul] using h0.smul_const y

private lemma uniformContinuous_fracHeatProfile {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    UniformContinuous (fracHeatProfile d s) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact CompactSpace.uniformContinuous_of_continuous (continuous_fracHeatProfile hs0 hs1.le)
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    obtain ⟨_, _, C_s, hC_s, hprof_bds⟩ := exists_fracHeatProfile_bounds hd hs0 hs1
    refine (continuous_fracHeatProfile hs0 hs1.le).uniformContinuous_of_tendsto_cocompact
      (x := (0 : ℝ)) ?_
    have hnorm : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖)
        (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
      tendsto_norm_cocompact_atTop
    have h1norm : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖z‖)
        (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
      tendsto_atTop_add_const_left (cocompact (EuclideanSpace ℝ (Fin d))) (1 : ℝ) hnorm
    have hexp_pos : 0 < (d : ℝ) + 2 * s := by positivity
    have hrpow : Tendsto (fun z : EuclideanSpace ℝ (Fin d) ↦
        C_s * (1 + ‖z‖) ^ (-(d : ℝ) - 2 * s))
        (cocompact (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
      have hbase := (tendsto_rpow_neg_atTop hexp_pos).comp h1norm
      have hcongr : ((fun r : ℝ ↦ r ^ (-((d : ℝ) + 2 * s))) ∘
          fun z : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖z‖) =
          fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖) ^ (-(d : ℝ) - 2 * s) := by
        ext z; simp only [Function.comp_apply]; congr 1; ring
      rw [hcongr] at hbase
      simpa only [mul_zero] using hbase.const_mul C_s
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrpow
      (fun z ↦ fracHeatProfile_nonneg d s z) (fun z ↦ (hprof_bds z).2)

private lemma iSup_eq_iSup_dense {α : Type*} [TopologicalSpace α] [Nonempty α] {D : Set α}
    (hD : Dense D) {f : α → ℝ} (hf : Continuous f) (hbdd : BddAbove (range f)) :
    (⨆ z : α, f z) = ⨆ z : D, f z := by
  have hD_ne : Nonempty D := hD.nonempty.to_subtype
  have hbddD : BddAbove (range fun z : D ↦ f z) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, by rintro _ ⟨z, rfl⟩; exact hM ⟨z.1, rfl⟩⟩
  refine le_antisymm (ciSup_le fun z₀ ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_)
    (ciSup_le fun z ↦ le_ciSup hbdd z.1)
  have hopen : IsOpen {z : α | f z₀ - ε < f z} := isOpen_lt continuous_const hf
  have hmem : z₀ ∈ {z : α | f z₀ - ε < f z} := by simp [hε]
  obtain ⟨z, hzU, hzD⟩ := hD.inter_open_nonempty _ hopen ⟨z₀, hmem⟩
  have hz : f z₀ - ε < f z := hzU
  have hle : f z ≤ ⨆ w : D, f w := le_ciSup hbddD ⟨z, hzD⟩
  linarith

private lemma continuous_fracHeatProfile_sub_smul_prod {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (c : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖fracHeatProfile d s (p.2 - c • p.1) - fracHeatProfile d s p.2‖) := by
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.2 - c • p.1) := continuous_snd.sub (continuous_fst.const_smul c)
  have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fracHeatProfile d s (p.2 - c • p.1)) :=
    (continuous_fracHeatProfile hs0 hs1.le).comp h1
  have h3 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      fracHeatProfile d s p.2) :=
    (continuous_fracHeatProfile hs0 hs1.le).comp continuous_snd
  exact (h2.sub h3).norm

private lemma continuous_fracHeatProfile_shift_norm {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (w : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦
      ‖fracHeatProfile d s (z - w) - fracHeatProfile d s z‖) := by
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ fracHeatProfile d s (z - w)) :=
    (continuous_fracHeatProfile hs0 hs1.le).comp (continuous_id.sub continuous_const)
  exact (h1.sub (continuous_fracHeatProfile hs0 hs1.le)).norm

private lemma measurable_fracHeatProfile_shift_param {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (c : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ‖fracHeatProfile d s (z - c • y) - fracHeatProfile d s z‖) := by
  have h1 : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ z - c • y) :=
    continuous_const.sub (continuous_id.const_smul c)
  have h2 : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
      fracHeatProfile d s (z - c • y)) :=
    (continuous_fracHeatProfile hs0 hs1.le).comp h1
  exact (h2.sub continuous_const).norm.measurable

/-- **Large-time $L^1$ asymptotic convergence**: for $d \ge 1$, $0 < s < 1$, and
$\varphi \in L^1(\mathbb{R}^d)$ with total mass $m = \int_{\mathbb{R}^d} \varphi$,
$$\lim_{t \to \infty}
\bigl\|e^{-t(-\Delta)^s}\varphi - m\,p_{s, t}\bigr\|_{L^1(\mathbb{R}^d)} = 0.$$ -/
theorem tendsto_eLpNorm_fracHeatSemigroup_sub_mass_L1 {d : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Integrable φ volume) :
    Tendsto
      (fun t : ℝ ↦
        (eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦
          fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x) 1 volume).toReal)
      atTop (𝓝 0) := by
  let g (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (∫ x : EuclideanSpace ℝ (Fin d),
      ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖) * ‖φ y‖
  have h_inner_eq (t : ℝ) (ht : 0 < t) (y : EuclideanSpace ℝ (Fin d)) :
      (∫ x : EuclideanSpace ℝ (Fin d), ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖) =
        ∫ z : EuclideanSpace ℝ (Fin d),
          ‖fracHeatProfile d s (z - t ^ (-(1 : ℝ) / (2 * s)) • y) - fracHeatProfile d s z‖ := by
    set c : ℝ := t ^ (-(1 : ℝ) / (2 * s))
    have hc : 0 < c := Real.rpow_pos_of_pos ht _
    have hmap := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hc.ne'
    have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖fracHeatProfile d s (z - c • y) - fracHeatProfile d s z‖) :=
      (continuous_fracHeatProfile_shift_norm hs0 hs1 (c • y)).measurable
    have heq : (∫ x : EuclideanSpace ℝ (Fin d),
          ‖fracHeatProfile d s (c • x - c • y) - fracHeatProfile d s (c • x)‖) =
        ∫ z : EuclideanSpace ℝ (Fin d),
          ‖fracHeatProfile d s (z - c • y) - fracHeatProfile d s z‖
            ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).map (c • ·)) :=
      (integral_map (measurable_const_smul c).aemeasurable hmeas.aestronglyMeasurable).symm
    have hpt (x : EuclideanSpace ℝ (Fin d)) :
        ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖ =
          t ^ (-(d : ℝ) / (2 * s)) *
            ‖fracHeatProfile d s (c • x - c • y) - fracHeatProfile d s (c • x)‖ := by
      rw [fracHeatKernel_of_pos s ht, fracHeatKernel_of_pos s ht, ← mul_sub, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), smul_sub]
    simp_rw [hpt]
    rw [integral_const_mul, heq, hmap, integral_smul_measure, smul_eq_mul,
      finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_of_nonneg hc.le,
      ← Real.rpow_natCast c d, ← Real.rpow_neg hc.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hc.le _), ← mul_assoc]
    dsimp only [c]
    rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
    have hexp : -(d : ℝ) / (2 * s) + -(1 : ℝ) / (2 * s) * -(d : ℝ) = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul]
  have hg_meas (t : ℝ) : AEStronglyMeasurable (g t) volume := by
    by_cases ht : 0 < t
    · have hcongr : g t = fun y : EuclideanSpace ℝ (Fin d) ↦
          (∫ z : EuclideanSpace ℝ (Fin d),
            ‖fracHeatProfile d s (z - t ^ (-(1 : ℝ) / (2 * s)) • y) -
              fracHeatProfile d s z‖) * ‖φ y‖ := by
        ext y; dsimp only [g]; rw [h_inner_eq t ht y]
      rw [hcongr]
      have hcont := continuous_fracHeatProfile_sub_smul_prod (d := d) hs0 hs1
        (t ^ (-(1 : ℝ) / (2 * s)))
      exact hcont.aestronglyMeasurable.integral_prod_right'.mul hφ.norm.aestronglyMeasurable
    · have hzero : g t = fun _ ↦ (0 : ℝ) := by
        ext y; dsimp only [g]
        simp [fracHeatKernel_of_nonpos s (not_lt.mp ht)]
      rw [hzero]
      exact aestronglyMeasurable_const
  have hg_bound (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ‖g t y‖ ≤ 2 * ‖φ y‖ := by
    have hnn : 0 ≤ g t y := mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    by_cases ht : 0 < t
    · dsimp only [g]
      rw [h_inner_eq t ht y]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      set w : EuclideanSpace ℝ (Fin d) := t ^ (-(1 : ℝ) / (2 * s)) • y
      have hp : Integrable (fracHeatProfile d s) volume :=
        integrable_fracHeatProfile (d := d) hs0 hs1.le
      have htri : ∀ z : EuclideanSpace ℝ (Fin d),
          ‖fracHeatProfile d s (z - w) - fracHeatProfile d s z‖ ≤
            ‖fracHeatProfile d s (z - w)‖ + ‖fracHeatProfile d s z‖ := fun z ↦
        norm_sub_le _ _
      calc ∫ z : EuclideanSpace ℝ (Fin d), ‖fracHeatProfile d s (z - w) - fracHeatProfile d s z‖
            ≤ ∫ z : EuclideanSpace ℝ (Fin d),
                (‖fracHeatProfile d s (z - w)‖ + ‖fracHeatProfile d s z‖) :=
              integral_mono ((hp.comp_sub_right w).sub hp).norm
                ((hp.norm.comp_sub_right w).add hp.norm) htri
          _ = (∫ z : EuclideanSpace ℝ (Fin d), ‖fracHeatProfile d s (z - w)‖) +
                ∫ z : EuclideanSpace ℝ (Fin d), ‖fracHeatProfile d s z‖ :=
              integral_add (hp.norm.comp_sub_right w) hp.norm
          _ = (∫ z : EuclideanSpace ℝ (Fin d), fracHeatProfile d s z) +
                ∫ z : EuclideanSpace ℝ (Fin d), fracHeatProfile d s z := by
              rw [integral_sub_right_eq_self (fun z ↦ ‖fracHeatProfile d s z‖) w]
              simp_rw [Real.norm_of_nonneg (fracHeatProfile_nonneg d s _)]
          _ = 2 := by rw [integral_fracHeatProfile_eq_one hs0 hs1.le]; norm_num
    · have hzero : g t y = 0 := by
        dsimp only [g]; simp [fracHeatKernel_of_nonpos s (not_lt.mp ht)]
      rw [hzero]
      positivity
  have hg_int (t : ℝ) : Integrable (g t) volume :=
    (hφ.norm.const_mul 2).mono' (hg_meas t) (.of_forall (hg_bound t))
  have hg_lim : Tendsto (fun t : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin d), g t y) atTop (𝓝 0) := by
    have htrans := MeasureTheory.tendsto_integral_norm_comp_sub
      (integrable_fracHeatProfile (d := d) hs0 hs1.le)
    have hpt_lim : ∀ y : EuclideanSpace ℝ (Fin d), Tendsto (fun t : ℝ ↦ g t y) atTop (𝓝 0) := by
      intro y
      have hcomp := (htrans.comp (tendsto_scaled_smul_zero hs0 y)).mul_const ‖φ y‖
      simp only [Function.comp_def, zero_mul] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp only [g]
      rw [h_inner_eq t ht y]
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun y ↦ 2 * ‖φ y‖)
        (.of_forall hg_meas) (.of_forall fun t ↦ .of_forall (hg_bound t))
        (hφ.norm.const_mul 2) (.of_forall hpt_lim)
  have h_le : ∀ t : ℝ, 0 < t →
      (eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦
        fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x) 1 volume).toReal ≤
        ∫ y : EuclideanSpace ℝ (Fin d), g t y := by
    intro t ht
    have hmeas_diff : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x) volume :=
      (integrable_fracHeatSemigroup hs0 hs1.le ht hφ).aestronglyMeasurable.sub
        ((continuous_fracHeatKernel hs0 hs1.le t).aestronglyMeasurable.const_mul _)
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas_diff]
    let H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x y ↦
      ENNReal.ofReal (‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖ * ‖φ y‖)
    have hH_meas : AEMeasurable (Function.uncurry H) (volume.prod volume) := by
      have hk1 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          fracHeatKernel d s t (p.1 - p.2)) :=
        (continuous_fracHeatKernel hs0 hs1.le t).comp (continuous_fst.sub continuous_snd)
      have hk2 : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          fracHeatKernel d s t p.1) :=
        (continuous_fracHeatKernel hs0 hs1.le t).comp continuous_fst
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((hk1.sub hk2).norm.aemeasurable.mul hφ.norm.aemeasurable.comp_snd)
    have h_step1 (x : EuclideanSpace ℝ (Fin d)) :
        ‖fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x‖ₑ ≤
          ∫⁻ y : EuclideanSpace ℝ (Fin d), H x y := by
      have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖ * ‖φ y‖) volume := by
        have hk_sub : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
            fracHeatKernel d s t (x - y)) :=
          (continuous_fracHeatKernel hs0 hs1.le t).comp (continuous_const.sub continuous_id)
        refine (hφ.norm.const_mul
          (2 * (t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s 0))).mono'
          ((hk_sub.sub continuous_const).norm.aestronglyMeasurable.mul
            hφ.norm.aestronglyMeasurable)
          (.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖
              ≤ ‖fracHeatKernel d s t (x - y)‖ + ‖fracHeatKernel d s t x‖ := norm_sub_le _ _
          _ = fracHeatKernel d s t (x - y) + fracHeatKernel d s t x := by
              rw [Real.norm_of_nonneg (fracHeatKernel_nonneg d s t _),
                Real.norm_of_nonneg (fracHeatKernel_nonneg d s t _)]
          _ ≤ 2 * (t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s 0) := by
              linarith [fracHeatKernel_le_onDiag hs0 hs1.le ht (x - y),
                fracHeatKernel_le_onDiag hs0 hs1.le ht x]
      have hnorm_le :
          ‖fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x‖ ≤
            ∫ y : EuclideanSpace ℝ (Fin d),
              ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖ * ‖φ y‖ := by
        rw [fracHeatSemigroup_sub_mass_eq hs0 hs1 ht hφ x]
        calc ‖∫ y, (fracHeatKernel d s t (x - y) - fracHeatKernel d s t x) * φ y‖
              ≤ ∫ y, ‖(fracHeatKernel d s t (x - y) - fracHeatKernel d s t x) * φ y‖ :=
                norm_integral_le_integral_norm _
          _ = ∫ y, ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖ * ‖φ y‖ := by
                simp_rw [norm_mul]
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
        ← ofReal_integral_eq_lintegral_ofReal hint_y
          (.of_forall fun y ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact ENNReal.ofReal_le_ofReal hnorm_le
    have h_step2 (y : EuclideanSpace ℝ (Fin d)) :
        (∫⁻ x : EuclideanSpace ℝ (Fin d), H x y) = ENNReal.ofReal (g t y) := by
      have hk_int : Integrable (fracHeatKernel d s t) volume :=
        integrable_fracHeatKernel hs0 hs1.le ht
      have hint_x : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖ * ‖φ y‖) volume :=
        (((hk_int.comp_sub_right y).sub hk_int).norm).mul_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (.of_forall fun x ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)), integral_mul_const]
    have hlint_le :
        (∫⁻ x : EuclideanSpace ℝ (Fin d),
          ‖fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x‖ₑ) ≤
          ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin d), g t y) := by
      calc (∫⁻ x, ‖fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x‖ₑ)
            ≤ ∫⁻ x, ∫⁻ y, H x y := lintegral_mono h_step1
        _ = ∫⁻ y, ∫⁻ x, H x y := lintegral_lintegral_swap hH_meas
        _ = ∫⁻ y, ENNReal.ofReal (g t y) := lintegral_congr h_step2
        _ = ENNReal.ofReal (∫ y, g t y) :=
              (ofReal_integral_eq_lintegral_ofReal (hg_int t)
                (.of_forall fun y ↦
                  mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _))).symm
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
      (ENNReal.toReal_ofReal (integral_nonneg fun y ↦
        mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_lim
    (.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact h_le t ht

/-- **Large-time rescaled $L^\infty$ asymptotic convergence**: for $d \ge 1$, $0 < s < 1$, and
$\varphi \in L^1(\mathbb{R}^d)$ with total mass $m = \int_{\mathbb{R}^d} \varphi$,
$$\lim_{t \to \infty} t^{d/(2s)}\,
\bigl\|e^{-t(-\Delta)^s}\varphi - m\,p_{s, t}\bigr\|_{L^{\infty}(\mathbb{R}^d)} = 0.$$ -/
theorem tendsto_rpow_mul_eLpNorm_fracHeatSemigroup_sub_mass_top {d : ℕ} {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Integrable φ volume) :
    Tendsto
      (fun t : ℝ ↦ t ^ ((d : ℝ) / (2 * s)) *
        (eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦
          fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x) ∞ volume).toReal)
      atTop (𝓝 0) := by
  have huc : UniformContinuous (fracHeatProfile d s) := uniformContinuous_fracHeatProfile hs0 hs1
  obtain ⟨D, hD_cnt, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  have : Countable D := hD_cnt.to_subtype
  have hbdd_shift : ∀ w : EuclideanSpace ℝ (Fin d),
      BddAbove (range fun z : EuclideanSpace ℝ (Fin d) ↦
        ‖fracHeatProfile d s (z - w) - fracHeatProfile d s z‖) := by
    intro w
    refine ⟨2 * fracHeatProfile d s 0, ?_⟩
    rintro _ ⟨z, rfl⟩
    calc ‖fracHeatProfile d s (z - w) - fracHeatProfile d s z‖
          ≤ ‖fracHeatProfile d s (z - w)‖ + ‖fracHeatProfile d s z‖ := norm_sub_le _ _
      _ = fracHeatProfile d s (z - w) + fracHeatProfile d s z := by
          rw [Real.norm_of_nonneg (fracHeatProfile_nonneg d s _),
            Real.norm_of_nonneg (fracHeatProfile_nonneg d s _)]
      _ ≤ 2 * fracHeatProfile d s 0 := by
          linarith [fracHeatProfile_le_onDiag hs0 hs1.le (z - w),
            fracHeatProfile_le_onDiag hs0 hs1.le z]
  let h (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
    (⨆ z : EuclideanSpace ℝ (Fin d),
      ‖fracHeatProfile d s (z - t ^ (-(1 : ℝ) / (2 * s)) • y) - fracHeatProfile d s z‖) *
      ‖φ y‖
  have hh_nn (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ h t y :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _) (norm_nonneg _)
  have hh_meas (t : ℝ) : AEStronglyMeasurable (h t) volume := by
    set c : ℝ := t ^ (-(1 : ℝ) / (2 * s))
    have hsup_eq : (fun y : EuclideanSpace ℝ (Fin d) ↦
          ⨆ z : EuclideanSpace ℝ (Fin d),
            ‖fracHeatProfile d s (z - c • y) - fracHeatProfile d s z‖) =
        fun y : EuclideanSpace ℝ (Fin d) ↦
          ⨆ z : D, ‖fracHeatProfile d s (z.1 - c • y) - fracHeatProfile d s z.1‖ := by
      ext y
      exact iSup_eq_iSup_dense hD_dense
        (continuous_fracHeatProfile_shift_norm hs0 hs1 (c • y))
        (hbdd_shift (c • y))
    have hmeas_sup : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ⨆ z : EuclideanSpace ℝ (Fin d),
          ‖fracHeatProfile d s (z - c • y) - fracHeatProfile d s z‖) := by
      rw [hsup_eq]
      exact Measurable.iSup fun z ↦ measurable_fracHeatProfile_shift_param hs0 hs1 c z.1
    exact hmeas_sup.aestronglyMeasurable.mul hφ.norm.aestronglyMeasurable
  have hh_bound (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
      ‖h t y‖ ≤ (2 * fracHeatProfile d s 0) * ‖φ y‖ := by
    rw [Real.norm_of_nonneg (hh_nn t y)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine ciSup_le fun z ↦ ?_
    calc ‖fracHeatProfile d s (z - t ^ (-(1 : ℝ) / (2 * s)) • y) - fracHeatProfile d s z‖
          ≤ ‖fracHeatProfile d s (z - t ^ (-(1 : ℝ) / (2 * s)) • y)‖ +
              ‖fracHeatProfile d s z‖ := norm_sub_le _ _
      _ = fracHeatProfile d s (z - t ^ (-(1 : ℝ) / (2 * s)) • y) +
            fracHeatProfile d s z := by
          rw [Real.norm_of_nonneg (fracHeatProfile_nonneg d s _),
            Real.norm_of_nonneg (fracHeatProfile_nonneg d s _)]
      _ ≤ 2 * fracHeatProfile d s 0 := by
          linarith [fracHeatProfile_le_onDiag hs0 hs1.le (z - t ^ (-(1 : ℝ) / (2 * s)) • y),
            fracHeatProfile_le_onDiag hs0 hs1.le z]
  have hh_int (t : ℝ) : Integrable (h t) volume :=
    (hφ.norm.const_mul (2 * fracHeatProfile d s 0)).mono' (hh_meas t) (.of_forall (hh_bound t))
  have hh_lim : Tendsto (fun t : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin d), h t y) atTop (𝓝 0) := by
    have hpt_lim : ∀ y : EuclideanSpace ℝ (Fin d), Tendsto (fun t : ℝ ↦ h t y) atTop (𝓝 0) := by
      intro y
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases eq_or_lt_of_le (norm_nonneg (φ y)) with hφ0 | hφpos
      · refine ⟨0, fun t _ ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh_nn t y)]
        dsimp only [h]
        rw [← hφ0, mul_zero]
        exact hε
      · obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc
          (ε / (2 * ‖φ y‖)) (by positivity)
        have hlim_y := Metric.tendsto_atTop.mp (tendsto_scaled_smul_zero hs0 y) δ hδ
        obtain ⟨T, hT⟩ := hlim_y
        refine ⟨T, fun t ht ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (hh_nn t y)]
        have hsup_le : (⨆ z : EuclideanSpace ℝ (Fin d),
              ‖fracHeatProfile d s (z - t ^ (-(1 : ℝ) / (2 * s)) • y) -
                fracHeatProfile d s z‖) ≤ ε / (2 * ‖φ y‖) := by
          refine ciSup_le fun z ↦ ?_
          have hdist : dist (z - t ^ (-(1 : ℝ) / (2 * s)) • y) z < δ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            simpa [dist_zero_right] using hT t ht
          exact (hδ_uc hdist).le
        calc h t y
              ≤ (ε / (2 * ‖φ y‖)) * ‖φ y‖ :=
                mul_le_mul_of_nonneg_right hsup_le (norm_nonneg _)
          _ = ε / 2 := by field_simp [hφpos.ne']
          _ < ε := half_lt_self hε
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence
        (fun y ↦ (2 * fracHeatProfile d s 0) * ‖φ y‖)
        (.of_forall hh_meas) (.of_forall fun t ↦ .of_forall (hh_bound t))
        (hφ.norm.const_mul (2 * fracHeatProfile d s 0)) (.of_forall hpt_lim)
  have h_le : ∀ t : ℝ, 0 < t →
      t ^ ((d : ℝ) / (2 * s)) *
        (eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦
          fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x) ∞ volume).toReal ≤
        ∫ y : EuclideanSpace ℝ (Fin d), h t y := by
    intro t ht
    set M_t : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), h t y
    have hM_nn : 0 ≤ M_t := integral_nonneg (hh_nn t)
    have ht_pow_pos : 0 < t ^ ((d : ℝ) / (2 * s)) := Real.rpow_pos_of_pos ht _
    have hpt_all : ∀ x : EuclideanSpace ℝ (Fin d),
        t ^ ((d : ℝ) / (2 * s)) *
          ‖fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x‖ ≤ M_t := by
      intro x
      set c : ℝ := t ^ (-(1 : ℝ) / (2 * s))
      have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖ * ‖φ y‖) volume := by
        have hk_sub : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦
            fracHeatKernel d s t (x - y)) :=
          (continuous_fracHeatKernel hs0 hs1.le t).comp (continuous_const.sub continuous_id)
        refine (hφ.norm.const_mul
          (2 * (t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s 0))).mono'
          ((hk_sub.sub continuous_const).norm.aestronglyMeasurable.mul
            hφ.norm.aestronglyMeasurable)
          (.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖
              ≤ ‖fracHeatKernel d s t (x - y)‖ + ‖fracHeatKernel d s t x‖ := norm_sub_le _ _
          _ = fracHeatKernel d s t (x - y) + fracHeatKernel d s t x := by
              rw [Real.norm_of_nonneg (fracHeatKernel_nonneg d s t _),
                Real.norm_of_nonneg (fracHeatKernel_nonneg d s t _)]
          _ ≤ 2 * (t ^ (-(d : ℝ) / (2 * s)) * fracHeatProfile d s 0) := by
              linarith [fracHeatKernel_le_onDiag hs0 hs1.le ht (x - y),
                fracHeatKernel_le_onDiag hs0 hs1.le ht x]
      have hsub_le : ∀ y : EuclideanSpace ℝ (Fin d),
          (t ^ ((d : ℝ) / (2 * s)) *
            ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖) * ‖φ y‖ ≤ h t y := by
        intro y
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hker : t ^ ((d : ℝ) / (2 * s)) *
              ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖ =
            ‖fracHeatProfile d s (c • x - c • y) - fracHeatProfile d s (c • x)‖ := by
          rw [fracHeatKernel_of_pos s ht, fracHeatKernel_of_pos s ht, ← mul_sub, norm_mul,
            Real.norm_of_nonneg (Real.rpow_nonneg ht.le _), smul_sub, ← mul_assoc,
            ← Real.rpow_add ht]
          have hexp : (d : ℝ) / (2 * s) + -(d : ℝ) / (2 * s) = 0 := by ring
          rw [hexp, Real.rpow_zero, one_mul]
        rw [hker]
        exact le_ciSup (hbdd_shift (c • y)) (c • x)
      have hint_scaled : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
          (t ^ ((d : ℝ) / (2 * s)) *
            ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖) * ‖φ y‖) volume :=
        (hint_y.const_mul (t ^ ((d : ℝ) / (2 * s)))).congr
          (.of_forall fun y ↦ by dsimp only; ring)
      rw [fracHeatSemigroup_sub_mass_eq hs0 hs1 ht hφ x]
      calc t ^ ((d : ℝ) / (2 * s)) *
            ‖∫ y, (fracHeatKernel d s t (x - y) - fracHeatKernel d s t x) * φ y‖
          ≤ t ^ ((d : ℝ) / (2 * s)) *
              ∫ y, ‖(fracHeatKernel d s t (x - y) - fracHeatKernel d s t x) * φ y‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) ht_pow_pos.le
        _ = ∫ y, (t ^ ((d : ℝ) / (2 * s)) *
              ‖fracHeatKernel d s t (x - y) - fracHeatKernel d s t x‖) * ‖φ y‖ := by
            rw [← integral_const_mul]
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only
            rw [norm_mul, mul_assoc]
        _ ≤ M_t := integral_mono hint_scaled (hh_int t) hsub_le
    have hmeas_diff : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x) volume :=
      (integrable_fracHeatSemigroup hs0 hs1.le ht hφ).aestronglyMeasurable.sub
        ((continuous_fracHeatKernel hs0 hs1.le t).aestronglyMeasurable.const_mul _)
    have hess : eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦
          fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x) ∞ volume ≤
        ENNReal.ofReal (M_t / t ^ ((d : ℝ) / (2 * s))) := by
      rw [eLpNorm_exponent_top hmeas_diff]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀' ht_pow_pos]
      exact hpt_all x
    have htoReal : (eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦
          fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x) ∞ volume).toReal ≤
        M_t / t ^ ((d : ℝ) / (2 * s)) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq
        (ENNReal.toReal_ofReal (div_nonneg hM_nn ht_pow_pos.le))
    calc t ^ ((d : ℝ) / (2 * s)) *
          (eLpNorm (fun x : EuclideanSpace ℝ (Fin d) ↦
            fracHeatSemigroup d s t φ x - (∫ y, φ y) * fracHeatKernel d s t x) ∞ volume).toReal
        ≤ t ^ ((d : ℝ) / (2 * s)) * (M_t / t ^ ((d : ℝ) / (2 * s))) :=
          mul_le_mul_of_nonneg_left htoReal ht_pow_pos.le
      _ = M_t := mul_div_cancel₀ M_t ht_pow_pos.ne'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh_lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) ENNReal.toReal_nonneg
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact h_le t ht

end PDE
