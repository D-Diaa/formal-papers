module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpDisjointFatou
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Scale Inverse, Radial Kernel Moments, and Euclidean Nash Inequality

This module proves (under standard Lean axioms) analytic estimates for admissible symmetric
pure-jump
kernels:

1. Exact inverse `ProbabilityTheory.stableLikeScaleInv` of the global space-time scale
   $\Phi_{\beta, \alpha}$ together with uniform doubling bounds.
2. Uniform radial tail-rate bounds $\int_{\|y - x\| > R} J(x, y)\,\mathrm{d}y \le C_J / \Phi(R)$
   and truncated second-moment bounds
   $\int_{\|y - x\| \le R} \|y - x\|^2 J(x, y)\,\mathrm{d}y \le C_M R^2 / \Phi(R)$ for all
   $\beta \in [0, \infty]$ and $R > 0$.
3. Elementary telescoping Euclidean Nash inequality on $\mathbb{R}^d$ for all
   $\beta \in [0, \infty]$ and all scales $R > 0$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Global Space-Time Scale Inverse and Doubling -/

section ScaleInverse

/-- Exact generalized inverse $\Phi_{\beta, \alpha}^{-1}(t)$ of `stableLikeScale β α`. -/
noncomputable def stableLikeScaleInv (β : ℝ≥0∞) (α t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then t ^ α⁻¹ else stableLikeAsymptoticScaleInv β α t

/-- Definitional unfolding of `stableLikeScaleInv`. -/
lemma stableLikeScaleInv_def (β : ℝ≥0∞) (α t : ℝ) :
    stableLikeScaleInv β α t =
      if t ≤ 0 then 0 else if t ≤ 1 then t ^ α⁻¹ else stableLikeAsymptoticScaleInv β α t := rfl

/-- `stableLikeScaleInv` vanishes for $t \le 0$. -/
@[simp] lemma stableLikeScaleInv_of_nonpos (β : ℝ≥0∞) (α : ℝ) {t : ℝ} (ht : t ≤ 0) :
    stableLikeScaleInv β α t = 0 := by simp [stableLikeScaleInv_def, ht]

/-- On $(0, 1]$, `stableLikeScaleInv β α t = t ^ α⁻¹`. -/
@[simp] lemma stableLikeScaleInv_of_mem_Ioc (β : ℝ≥0∞) (α : ℝ) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    stableLikeScaleInv β α t = t ^ α⁻¹ := by
  simp [stableLikeScaleInv_def, not_le.mpr ht.1, ht.2]

/-- On $(1, \infty)$, `stableLikeScaleInv` coincides with `stableLikeAsymptoticScaleInv`. -/
@[simp] lemma stableLikeScaleInv_of_one_lt (β : ℝ≥0∞) (α : ℝ) {t : ℝ} (ht : 1 < t) :
    stableLikeScaleInv β α t = stableLikeAsymptoticScaleInv β α t := by
  simp [stableLikeScaleInv_def, not_le.mpr (zero_lt_one.trans ht), not_le.mpr ht]

/-- Strict positivity of `stableLikeScaleInv` on $(0, \infty)$. -/
lemma stableLikeScaleInv_pos (β : ℝ≥0∞) (α : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < stableLikeScaleInv β α t := by
  by_cases ht1 : t ≤ 1
  · rw [stableLikeScaleInv_of_mem_Ioc β α ⟨ht, ht1⟩]; exact Real.rpow_pos_of_pos ht _
  · rw [stableLikeScaleInv_of_one_lt β α (not_le.mp ht1)]
    exact stableLikeAsymptoticScaleInv_pos β α ht

/-- Nonnegativity of `stableLikeScaleInv`. -/
lemma stableLikeScaleInv_nonneg (β : ℝ≥0∞) (α t : ℝ) : 0 ≤ stableLikeScaleInv β α t := by
  by_cases ht : t ≤ 0
  · simp [ht]
  · exact (stableLikeScaleInv_pos β α (not_le.mp ht)).le

/-- Right inverse identity $\Phi_{\beta, \alpha}(\Phi_{\beta, \alpha}^{-1}(t)) = t$ for $t > 0$. -/
theorem stableLikeScale_stableLikeScaleInv (β : ℝ≥0∞) {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    stableLikeScale β α (stableLikeScaleInv β α t) = t := by
  by_cases ht1 : t ≤ 1
  · rw [stableLikeScaleInv_of_mem_Ioc β α ⟨ht, ht1⟩]
    have hu_pos : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht _
    have hu_le1 : t ^ α⁻¹ ≤ 1 := Real.rpow_le_one ht.le ht1 (inv_nonneg.mpr hα.le)
    rw [stableLikeScale_of_mem_Ioc β α ⟨hu_pos, hu_le1⟩, ← Real.rpow_mul ht.le,
      inv_mul_cancel₀ hα.ne', Real.rpow_one]
  · push Not at ht1
    rw [stableLikeScaleInv_of_one_lt β α ht1]
    by_cases hβ : β = 0
    · subst hβ
      rw [stableLikeAsymptoticScaleInv_zero_of_pos α ht,
        stableLikeScale_zero_left,
        stableLikeAsymptoticScale_zero_of_pos α (Real.rpow_pos_of_pos ht _),
        ← Real.rpow_mul ht.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
    · rw [stableLikeAsymptoticScaleInv_ne_zero_of_pos hβ α ht]
      have hu_gt1 : 1 < t ^ (2⁻¹ : ℝ) := Real.one_lt_rpow ht1 (by norm_num)
      rw [stableLikeScale_of_one_lt β α hu_gt1,
        stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α (zero_lt_one.trans hu_gt1),
        ← Real.rpow_mul ht.le]
      norm_num

/-- Left inverse identity $\Phi_{\beta, \alpha}^{-1}(\Phi_{\beta, \alpha}(r)) = r$ for $r > 0$. -/
theorem stableLikeScaleInv_stableLikeScale (β : ℝ≥0∞) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    stableLikeScaleInv β α (stableLikeScale β α r) = r := by
  by_cases hr1 : r ≤ 1
  · rw [stableLikeScale_of_mem_Ioc β α ⟨hr, hr1⟩]
    have ht_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr _
    have ht_le1 : r ^ α ≤ 1 := Real.rpow_le_one hr.le hr1 hα.le
    rw [stableLikeScaleInv_of_mem_Ioc β α ⟨ht_pos, ht_le1⟩, ← Real.rpow_mul hr.le,
      mul_inv_cancel₀ hα.ne', Real.rpow_one]
  · push Not at hr1
    rw [stableLikeScale_of_one_lt β α hr1]
    by_cases hβ : β = 0
    · subst hβ
      rw [stableLikeAsymptoticScale_zero_of_pos α hr]
      have ht_gt1 : 1 < r ^ α := Real.one_lt_rpow hr1 hα
      rw [stableLikeScaleInv_of_one_lt 0 α ht_gt1,
        stableLikeAsymptoticScaleInv_zero_of_pos α (zero_lt_one.trans ht_gt1),
        ← Real.rpow_mul hr.le, mul_inv_cancel₀ hα.ne', Real.rpow_one]
    · rw [stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hr]
      have ht_gt1 : 1 < r ^ (2 : ℝ) := Real.one_lt_rpow hr1 (by norm_num)
      rw [stableLikeScaleInv_of_one_lt β α ht_gt1,
        stableLikeAsymptoticScaleInv_ne_zero_of_pos hβ α (zero_lt_one.trans ht_gt1),
        ← Real.rpow_mul hr.le]
      norm_num

/-- Monotonicity of `stableLikeScaleInv` for $\alpha > 0$. -/
theorem stableLikeScaleInv_mono (β : ℝ≥0∞) {α t₁ t₂ : ℝ} (hα : 0 < α) (h : t₁ ≤ t₂) :
    stableLikeScaleInv β α t₁ ≤ stableLikeScaleInv β α t₂ := by
  by_cases ht₁ : t₁ ≤ 0
  · rw [stableLikeScaleInv_of_nonpos β α ht₁]; exact stableLikeScaleInv_nonneg β α t₂
  · push Not at ht₁
    have ht₂ : 0 < t₂ := ht₁.trans_le h
    by_cases ht₁1 : t₁ ≤ 1
    · rw [stableLikeScaleInv_of_mem_Ioc β α ⟨ht₁, ht₁1⟩]
      by_cases ht₂1 : t₂ ≤ 1
      · rw [stableLikeScaleInv_of_mem_Ioc β α ⟨ht₂, ht₂1⟩]
        exact Real.rpow_le_rpow ht₁.le h (inv_nonneg.mpr hα.le)
      · push Not at ht₂1
        rw [stableLikeScaleInv_of_one_lt β α ht₂1]
        have h1 : t₁ ^ α⁻¹ ≤ 1 := Real.rpow_le_one ht₁.le ht₁1 (inv_nonneg.mpr hα.le)
        by_cases hβ : β = 0
        · simpa [hβ, ht₂] using h1.trans (Real.one_le_rpow ht₂1.le (inv_nonneg.mpr hα.le))
        · simpa [hβ, ht₂] using h1.trans (Real.one_le_rpow ht₂1.le (by norm_num : (0 : ℝ) ≤ 2⁻¹))
    · push Not at ht₁1
      rw [stableLikeScaleInv_of_one_lt β α ht₁1,
        stableLikeScaleInv_of_one_lt β α (ht₁1.trans_le h)]
      by_cases hβ : β = 0
      · simpa [hβ, ht₁, ht₂] using Real.rpow_le_rpow ht₁.le h (inv_nonneg.mpr hα.le)
      · simpa [hβ, ht₁, ht₂] using Real.rpow_le_rpow ht₁.le h (by norm_num : (0 : ℝ) ≤ 2⁻¹)

/-- Upper scaling bound $\Phi_{\beta, \alpha}(\lambda r) \le \lambda^2 \Phi_{\beta, \alpha}(r)$
for $\lambda \ge 1$ and $r > 0$. -/
theorem stableLikeScale_mul_le (β : ℝ≥0∞) {α lam r : ℝ} (hα₂ : α ≤ 2)
    (hlam : 1 ≤ lam) (hr : 0 < r) :
    stableLikeScale β α (lam * r) ≤ lam ^ (2 : ℝ) * stableLikeScale β α r := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hlr : 0 < lam * r := mul_pos hlam0 hr
  have hlam_pow : lam ^ α ≤ lam ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam hα₂
  by_cases hr1 : r ≤ 1
  · rw [stableLikeScale_of_mem_Ioc β α ⟨hr, hr1⟩]
    by_cases hlr1 : lam * r ≤ 1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨hlr, hlr1⟩, Real.mul_rpow hlam0.le hr.le]
      exact mul_le_mul_of_nonneg_right hlam_pow (Real.rpow_nonneg hr.le _)
    · push Not at hlr1
      rw [stableLikeScale_of_one_lt β α hlr1]
      by_cases hβ : β = 0
      · rw [hβ, stableLikeAsymptoticScale_zero_of_pos α hlr, Real.mul_rpow hlam0.le hr.le]
        exact mul_le_mul_of_nonneg_right hlam_pow (Real.rpow_nonneg hr.le _)
      · rw [stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hlr, Real.mul_rpow hlam0.le hr.le]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hr hr1 hα₂) (Real.rpow_nonneg hlam0.le _)
  · push Not at hr1
    have hlr1 : 1 < lam * r := one_lt_mul_of_le_of_lt hlam hr1
    rw [stableLikeScale_of_one_lt β α hr1, stableLikeScale_of_one_lt β α hlr1]
    by_cases hβ : β = 0
    · rw [hβ, stableLikeAsymptoticScale_zero_of_pos α hr,
        stableLikeAsymptoticScale_zero_of_pos α hlr, Real.mul_rpow hlam0.le hr.le]
      exact mul_le_mul_of_nonneg_right hlam_pow (Real.rpow_nonneg hr.le _)
    · rw [stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hr,
        stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hlr, Real.mul_rpow hlam0.le hr.le]

/-- Lower scaling bound $\lambda^\alpha \Phi_{\beta, \alpha}(r) \le
\Phi_{\beta, \alpha}(\lambda r)$ for $\lambda \ge 1$ and $r > 0$. -/
theorem le_stableLikeScale_mul (β : ℝ≥0∞) {α lam r : ℝ} (hα₂ : α ≤ 2)
    (hlam : 1 ≤ lam) (hr : 0 < r) :
    lam ^ α * stableLikeScale β α r ≤ stableLikeScale β α (lam * r) := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hlr : 0 < lam * r := mul_pos hlam0 hr
  have hlam_pow : lam ^ α ≤ lam ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlam hα₂
  by_cases hr1 : r ≤ 1
  · rw [stableLikeScale_of_mem_Ioc β α ⟨hr, hr1⟩]
    by_cases hlr1 : lam * r ≤ 1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨hlr, hlr1⟩, Real.mul_rpow hlam0.le hr.le]
    · push Not at hlr1
      rw [stableLikeScale_of_one_lt β α hlr1]
      by_cases hβ : β = 0
      · rw [hβ, stableLikeAsymptoticScale_zero_of_pos α hlr, Real.mul_rpow hlam0.le hr.le]
      · rw [stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hlr, ← Real.mul_rpow hlam0.le hr.le]
        exact Real.rpow_le_rpow_of_exponent_le hlr1.le hα₂
  · push Not at hr1
    have hlr1 : 1 < lam * r := one_lt_mul_of_le_of_lt hlam hr1
    rw [stableLikeScale_of_one_lt β α hr1, stableLikeScale_of_one_lt β α hlr1]
    by_cases hβ : β = 0
    · rw [hβ, stableLikeAsymptoticScale_zero_of_pos α hr,
        stableLikeAsymptoticScale_zero_of_pos α hlr, Real.mul_rpow hlam0.le hr.le]
    · rw [stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hr,
        stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hlr, Real.mul_rpow hlam0.le hr.le]
      exact mul_le_mul_of_nonneg_right hlam_pow (Real.rpow_nonneg hr.le _)

/-- Lower scaling bound on `stableLikeScaleInv` under halving time:
$2^{-1/\alpha}\,\Phi_{\beta, \alpha}^{-1}(t) \le \Phi_{\beta, \alpha}^{-1}(t / 2)$ for $t > 0$. -/
theorem stableLikeScaleInv_half_ge (β : ℝ≥0∞) {α t : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2) (ht : 0 < t) :
    (2 : ℝ) ^ (-α⁻¹) * stableLikeScaleInv β α t ≤ stableLikeScaleInv β α (t / 2) := by
  set u := stableLikeScaleInv β α (t / 2)
  have hu : 0 < u := stableLikeScaleInv_pos β α (half_pos ht)
  have h1 : t = 2 * stableLikeScale β α u := by
    rw [stableLikeScale_stableLikeScaleInv β hα₀ (half_pos ht)]; ring
  have h2 : t ≤ stableLikeScale β α ((2 : ℝ) ^ α⁻¹ * u) := by
    have hle := le_stableLikeScale_mul β hα₂
      (Real.one_le_rpow one_le_two (inv_nonneg.mpr hα₀.le)) hu
    rw [← Real.rpow_mul zero_le_two, inv_mul_cancel₀ hα₀.ne', Real.rpow_one] at hle
    rwa [h1]
  have h3 := stableLikeScaleInv_mono β hα₀ h2
  rw [stableLikeScaleInv_stableLikeScale β hα₀ (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hu)]
    at h3
  have hmul := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_two (-α⁻¹))
  rw [← mul_assoc, ← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
  exact hmul

/-- Ratio bound $r / \Phi_{\beta, \alpha}^{-1}(s) \le (\Phi_{\beta, \alpha}(r) / s)^{1/\alpha}$
for $0 < s \le \Phi_{\beta, \alpha}(r)$. -/
theorem div_stableLikeScaleInv_le (β : ℝ≥0∞) {α r s : ℝ} (hα₀ : 0 < α) (hα₂ : α ≤ 2)
    (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ stableLikeScale β α r) :
    r / stableLikeScaleInv β α s ≤ (stableLikeScale β α r / s) ^ α⁻¹ := by
  set u := stableLikeScaleInv β α s
  have hu : 0 < u := stableLikeScaleInv_pos β α hs
  have hur : u ≤ r := by
    simpa [u, stableLikeScaleInv_stableLikeScale β hα₀ hr] using
      stableLikeScaleInv_mono β hα₀ hsr
  have hlam : 1 ≤ r / u := (one_le_div hu).mpr hur
  have hsc := le_stableLikeScale_mul β hα₂ hlam hu
  rw [div_mul_cancel₀ r hu.ne', stableLikeScale_stableLikeScaleInv β hα₀ hs] at hsc
  have hdiv : (r / u) ^ α ≤ stableLikeScale β α r / s := (le_div_iff₀ hs).mpr hsc
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg hr.le hu.le) _) hdiv
    (inv_nonneg.mpr hα₀.le)
  rwa [← Real.rpow_mul (div_nonneg hr.le hu.le), mul_inv_cancel₀ hα₀.ne', Real.rpow_one] at hpow

end ScaleInverse

/-! ### 2. Euclidean Ball Volumes and Radial Jump-Kernel Moment Bounds -/

section RadialKernelMoments

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Real Lebesgue volume of a Euclidean ball $B(x, R)$ for $R > 0$. -/
theorem measureReal_ball_euclidean {R : ℝ} (hR : 0 < R) (x : EuclideanSpace ℝ (Fin d)) :
    volume.real (Metric.ball x R) =
      R ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hR, hfr,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le d), ← measureReal_def]

/-- Positivity of the unit Euclidean ball volume. -/
theorem measureReal_unitBall_pos (d : ℕ) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
    Metric.isBounded_ball.measure_lt_top.ne

/-- Exact radial integral of $\|x\|^s$ outside $\overline{B}(0, R)$ when $s < -d$. -/
theorem integral_norm_rpow_compl_closedBall (hd : 1 ≤ d) {s R : ℝ} (hs : s < -(d : ℝ))
    (hR : 0 < R) :
    ∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖x‖ ^ s =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (R ^ ((d : ℝ) + s) / (-((d : ℝ) + s))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  let f : ℝ → ℝ := (Ioi R).indicator fun r ↦ r ^ s
  have hconv : ∫ x in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖x‖ ^ s =
      ∫ x : EuclideanSpace ℝ (Fin d), f ‖x‖ := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet.compl]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [f, Set.indicator, Metric.mem_closedBall, not_le]
  have hrad := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) f
  rw [hfr] at hrad
  have heq : EqOn (fun r : ℝ ↦ r ^ (d - 1) • f r)
      ((Ioi R).indicator fun r ↦ r ^ ((d : ℝ) - 1 + s)) (Ioi 0) := by
    intro r hr
    by_cases h : R < r
    · have hrmem : r ∈ Ioi R := h
      simp only [f, indicator_of_mem hrmem, smul_eq_mul]
      rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr]
    · simp [f, h]
  have h1 : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r =
      ∫ r in Ioi R, r ^ ((d : ℝ) - 1 + s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hR.le]
  have h2 := integral_Ioi_rpow_of_lt (a := (d : ℝ) - 1 + s) (by linarith) hR
  rw [hconv, hrad, h1, h2]
  have hexp : (d : ℝ) - 1 + s + 1 = (d : ℝ) + s := by ring
  rw [hexp, nsmul_eq_mul, smul_eq_mul, neg_div, ← div_neg]; ring

/-- Shifted complement integral $\int_{\|y - x\| > R} \|y - x\|^s\,\mathrm{d}y$ for $s < -d$. -/
private lemma integral_norm_sub_rpow_compl_closedBall (hd : 1 ≤ d) {s R : ℝ} (hs : s < -(d : ℝ))
    (hR : 0 < R) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in (Metric.closedBall x R)ᶜ, ‖y - x‖ ^ s =
      (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (R ^ ((d : ℝ) + s) / (-((d : ℝ) + s))) := by
  have hcomp :
      (Metric.closedBall x R)ᶜ.indicator (fun y ↦ ‖y - x‖ ^ s) =
      fun y ↦ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ.indicator
        (fun z ↦ ‖z‖ ^ s) (y - x) := by
    ext y; simp [Set.indicator, Metric.mem_closedBall, dist_eq_norm]
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet.compl, hcomp,
    integral_sub_right_eq_self (μ := volume) _ x,
    integral_indicator Metric.isClosed_closedBall.measurableSet.compl,
    integral_norm_rpow_compl_closedBall hd hs hR]

/-- Integrability of $y \mapsto \|y - x\|^s$ outside $\overline{B}(x, R)$ when $s < -d$. -/
private lemma integrableOn_norm_sub_rpow_compl_closedBall (hd : 1 ≤ d) {s R : ℝ}
    (hs : s < -(d : ℝ)) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ ‖y - x‖ ^ s) (Metric.closedBall x R)ᶜ volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  have hpow0 : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ s)
      (Metric.closedBall 0 R)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR).mpr (by rw [hfin]; linarith)
  have hind0 : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ.indicator
      fun z ↦ ‖z‖ ^ s) volume :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet.compl).mpr hpow0
  have hcomp :
      (Metric.closedBall x R)ᶜ.indicator (fun y ↦ ‖y - x‖ ^ s) =
      fun y ↦ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ.indicator
        (fun z ↦ ‖z‖ ^ s) (y - x) := by
    ext y; simp [Set.indicator, Metric.mem_closedBall, dist_eq_norm]
  rw [← integrable_indicator_iff Metric.isClosed_closedBall.measurableSet.compl, hcomp]
  exact hind0.comp_sub_right x

/-- Polynomial decay bound for a tempering profile with $0 < \beta < \infty$:
$\psi(r)^{-1} \le C_\psi r^{-3}$ for all $r > 1$. -/
private lemma exists_tempering_inv_le_rpow_neg_three {L₁ L₂ γ₁ γ₂ : ℝ}
    (hβ₀ : β ≠ 0) (hβtop : β ≠ ⊤) (hψ : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ) :
    ∃ C_ψ > 0, ∀ r > 1, (ψ r)⁻¹ ≤ C_ψ * r ^ (-3 : ℝ) := by
  have hb_pos : 0 < β.toReal := ENNReal.toReal_pos hβ₀ hβtop
  let k : ℕ := Nat.ceil (3 / β.toReal) + 1
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) * β.toReal := by
    have h1 : 3 / β.toReal ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hb_pos).mp h1
  let C_ψ : ℝ := L₁⁻¹ * (k.factorial : ℝ) / γ₁ ^ k
  have hL₁ : 0 < L₁ := hψ.L₁_pos
  have hγ₁ : 0 < γ₁ := hψ.γ₁_pos
  have hC_pos : 0 < C_ψ := by positivity
  refine ⟨C_ψ, hC_pos, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hterm : (γ₁ * r ^ β.toReal) ^ k / (k.factorial : ℝ) ≤ Real.exp (γ₁ * r ^ β.toReal) :=
    (Finset.single_le_sum (f := fun i ↦ (γ₁ * r ^ β.toReal) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (k + 1))
  have hpow_ge : r ^ (3 : ℝ) ≤ (r ^ β.toReal) ^ k := by
    rw [← Real.rpow_natCast (r ^ β.toReal) k, ← Real.rpow_mul hr0.le, mul_comm β.toReal]
    exact Real.rpow_le_rpow_of_exponent_le hr.le hk_ge
  have hψ_lb : L₁ * (γ₁ ^ k / (k.factorial : ℝ)) * r ^ (3 : ℝ) ≤ ψ r := by
    calc L₁ * (γ₁ ^ k / (k.factorial : ℝ)) * r ^ (3 : ℝ)
        ≤ L₁ * (γ₁ ^ k / (k.factorial : ℝ)) * (r ^ β.toReal) ^ k :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      _ = L₁ * ((γ₁ * r ^ β.toReal) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
      _ ≤ L₁ * Real.exp (γ₁ * r ^ β.toReal) := mul_le_mul_of_nonneg_left hterm hL₁.le
      _ ≤ ψ r := (hψ.bounds_of_ne_top hβtop hr).1
  have hlb_pos : 0 < L₁ * (γ₁ ^ k / (k.factorial : ℝ)) * r ^ (3 : ℝ) := by positivity
  calc (ψ r)⁻¹
      ≤ (L₁ * (γ₁ ^ k / (k.factorial : ℝ)) * r ^ (3 : ℝ))⁻¹ :=
        (inv_le_inv₀ (hψ.pos_of_pos hr0) hlb_pos).mpr hψ_lb
    _ = C_ψ * r ^ (-3 : ℝ) := by
        rw [Real.rpow_neg hr0.le]
        dsimp only [C_ψ]; field_simp [hL₁.ne', hγ₁.ne']

private lemma stableLikeJumpKernel_top_eq_zero_of_one_lt {L₃ L₄ ρ_h : ℝ}
    (hψ : HasTemperingProfile ⊤ ψ) (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    {x y : EuclideanSpace ℝ (Fin d)} (hgt : 1 < ‖x - y‖) :
    stableLikeJumpKernel ⊤ α ψ κ x y = 0 := by
  have hnn := stableLikeJumpKernel_nonneg hψ hκ.hasEllipticHolderJumpCoeff x y
  have hub := (stableLikeJumpKernel_bounds hψ hκ x y).2
  rw [stableLikeRadialProfile_top_of_one_lt d α ψ hgt, mul_zero] at hub
  exact le_antisymm hub hnn

/-- Uniform radial tail-rate bound $\int_{\|y - x\| > R} J(x, y)\,\mathrm{d}y \le
C_J / \Phi_{\beta, \alpha}(R)$ for every $R > 0$ and $x \in \mathbb{R}^d$. -/
theorem exists_jumpKernel_tail_le (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_J > 0, ∀ R > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y) (Metric.closedBall x R)ᶜ volume ∧
        ∫ y in (Metric.closedBall x R)ᶜ, stableLikeJumpKernel β α ψ κ x y ≤
          C_J / stableLikeScale β α R := by
  have hd := hadm.one_le_dim
  have hα₀ := hadm.alpha_pos
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := hadm.nontrivial_space
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρ_h, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measureReal_unitBall_pos d
  let C_base : ℝ := L₃ * (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / α
  have hC_base : 0 < C_base := by positivity
  have hmeas_y : ∀ x, Measurable (fun y ↦ stableLikeJumpKernel β α ψ κ x y) := fun x ↦
    (measurable_uncurry_stableLikeJumpKernel hψ.hasTemperingProfile
      hκ.hasEllipticHolderJumpCoeff).comp (measurable_const.prodMk measurable_id)
  have hbase_bound : ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin d),
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y) (Metric.closedBall x R)ᶜ volume ∧
        ∫ y in (Metric.closedBall x R)ᶜ, stableLikeJumpKernel β α ψ κ x y ≤
          C_base * R ^ (-α) := fun {R} hR x ↦ by
    have hdom := (integrableOn_norm_sub_rpow_compl_closedBall hd (s := -(d : ℝ) - α)
      (by linarith) hR x).const_mul L₃
    have hpt : ∀ y ∈ (Metric.closedBall x R)ᶜ,
        stableLikeJumpKernel β α ψ κ x y ≤ L₃ * ‖y - x‖ ^ (-(d : ℝ) - α) := fun y hy ↦ by
      have hpos : 0 < ‖x - y‖ := by
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hy
        rw [norm_sub_rev]; exact hR.trans hy
      rw [← norm_sub_rev x y]
      exact (stableLikeJumpKernel_bounds hψ.hasTemperingProfile hκ x y).2.trans
        (mul_le_mul_of_nonneg_left
          (stableLikeRadialProfile_le_rpow d α hψ.hasTemperingProfile hpos) hL₃.le)
    have hint : IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y)
        (Metric.closedBall x R)ᶜ volume :=
      hdom.mono' (hmeas_y x).aestronglyMeasurable
        ((ae_restrict_iff' Metric.isClosed_closedBall.measurableSet.compl).mpr
          (ae_of_all _ fun y hy ↦ by
            rw [Real.norm_of_nonneg (stableLikeJumpKernel_nonneg hψ.hasTemperingProfile
              hκ.hasEllipticHolderJumpCoeff x y)]
            exact hpt y hy))
    refine ⟨hint, (setIntegral_mono_on hint hdom Metric.isClosed_closedBall.measurableSet.compl
      hpt).trans_eq ?_⟩
    rw [integral_const_mul, integral_norm_sub_rpow_compl_closedBall hd (by linarith) hR x]
    have hsub : (d : ℝ) + (-(d : ℝ) - α) = -α := by ring
    rw [hsub, neg_neg]; dsimp only [C_base]; ring
  by_cases hβ₀ : β = 0
  · subst hβ₀
    refine ⟨C_base, hC_base, fun R hR x ↦ ?_⟩
    obtain ⟨hint, hle⟩ := hbase_bound hR x
    refine ⟨hint, hle.trans_eq ?_⟩
    rw [stableLikeScale_zero_left, stableLikeAsymptoticScale_zero_of_pos α hR,
      Real.rpow_neg hR.le, div_eq_mul_inv]
  · by_cases hβtop : β = ⊤
    · subst hβtop
      refine ⟨C_base, hC_base, fun R hR x ↦ ?_⟩
      obtain ⟨hint, hle⟩ := hbase_bound hR x
      refine ⟨hint, ?_⟩
      by_cases hR1 : R ≤ 1
      · rw [stableLikeScale_of_mem_Ioc ⊤ α ⟨hR, hR1⟩, div_eq_mul_inv, ← Real.rpow_neg hR.le]
        exact hle
      · push Not at hR1
        have hzero : ∫ y in (Metric.closedBall x R)ᶜ, stableLikeJumpKernel ⊤ α ψ κ x y = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
          simp only [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hy
          have hgt : 1 < ‖x - y‖ := by rw [norm_sub_rev]; exact hR1.trans hy
          exact stableLikeJumpKernel_top_eq_zero_of_one_lt hψ.hasTemperingProfile hκ hgt
        rw [hzero]; exact div_nonneg hC_base.le (stableLikeScale_nonneg ⊤ α R)
    · obtain ⟨C_ψ, hC_ψ, hψ_inv⟩ := exists_tempering_inv_le_rpow_neg_three hβ₀ hβtop hψ
      let C_tail : ℝ := L₃ * C_ψ * (d : ℝ) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (α + 3)
      let C_J : ℝ := max C_base C_tail
      have hC_J : 0 < C_J := lt_of_lt_of_le hC_base (le_max_left _ _)
      refine ⟨C_J, hC_J, fun R hR x ↦ ?_⟩
      obtain ⟨hint, hle⟩ := hbase_bound hR x
      refine ⟨hint, ?_⟩
      by_cases hR1 : R ≤ 1
      · rw [stableLikeScale_of_mem_Ioc β α ⟨hR, hR1⟩, div_eq_mul_inv, ← Real.rpow_neg hR.le]
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg hR.le _))
      · push Not at hR1
        have hdom :=
          (integrableOn_norm_sub_rpow_compl_closedBall hd (s := -(d : ℝ) - α - 3)
            (by linarith) hR x).const_mul (L₃ * C_ψ)
        have hpt : ∀ y ∈ (Metric.closedBall x R)ᶜ,
            stableLikeJumpKernel β α ψ κ x y ≤ (L₃ * C_ψ) * ‖y - x‖ ^ (-(d : ℝ) - α - 3) :=
          fun y hy ↦ by
            simp only [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le] at hy
            have hgt1 : 1 < ‖y - x‖ := hR1.trans hy
            have hpos : 0 < ‖y - x‖ := zero_lt_one.trans hgt1
            calc stableLikeJumpKernel β α ψ κ x y
                ≤ L₃ * stableLikeRadialProfile β d α ψ ‖x - y‖ :=
                  (stableLikeJumpKernel_bounds hψ.hasTemperingProfile hκ x y).2
              _ = L₃ * (‖y - x‖ ^ (-(d : ℝ) - α) * (ψ ‖y - x‖)⁻¹) := by
                  rw [norm_sub_rev x y, stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hpos]
              _ ≤ L₃ * (‖y - x‖ ^ (-(d : ℝ) - α) * (C_ψ * ‖y - x‖ ^ (-3 : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hψ_inv _ hgt1)
                    (Real.rpow_nonneg hpos.le _)) hL₃.le
              _ = (L₃ * C_ψ) * (‖y - x‖ ^ (-(d : ℝ) - α) * ‖y - x‖ ^ (-3 : ℝ)) := by ring
              _ = (L₃ * C_ψ) * ‖y - x‖ ^ (-(d : ℝ) - α - 3) := by
                  rw [← Real.rpow_add hpos, ← sub_eq_add_neg]
        have hint_le := setIntegral_mono_on hint hdom
          Metric.isClosed_closedBall.measurableSet.compl hpt
        rw [integral_const_mul, integral_norm_sub_rpow_compl_closedBall hd (by linarith) hR x]
          at hint_le
        have hsub : (d : ℝ) + (-(d : ℝ) - α - 3) = -(α + 3) := by ring
        rw [hsub, neg_neg] at hint_le
        have hpow_le : R ^ (-(α + 3)) ≤ R ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hR1.le (by linarith)
        rw [stableLikeScale_of_one_lt β α hR1,
          stableLikeAsymptoticScale_of_ne_zero_of_pos hβ₀ α hR, div_eq_mul_inv,
          ← Real.rpow_neg hR.le]
        calc ∫ y in (Metric.closedBall x R)ᶜ, stableLikeJumpKernel β α ψ κ x y
            ≤ C_tail * R ^ (-(α + 3)) := by
              refine hint_le.trans_eq ?_; dsimp only [C_tail]; ring
          _ ≤ C_tail * R ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ ≤ C_J * R ^ (-2 : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hR.le _)

/-- Uniform truncated second-moment bound
$\int_{\|y - x\| \le R} \|y - x\|^2 J(x, y)\,\mathrm{d}y \le
C_M R^2 / \Phi_{\beta, \alpha}(R)$ for every $R > 0$ and $x \in \mathbb{R}^d$. -/
theorem exists_jumpKernel_sq_moment_le (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_M > 0, ∀ R > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      IntegrableOn (fun y ↦ ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y)
        (Metric.closedBall x R) volume ∧
      ∫ y in Metric.closedBall x R, ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
        C_M * R ^ 2 / stableLikeScale β α R := by
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measureReal_unitBall_pos d
  have hd := hadm.one_le_dim
  have hα₀ := hadm.alpha_pos
  have hα₂ := hadm.alpha_lt_two
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := hadm.nontrivial_space
  obtain ⟨L₃, L₄, ρ_h, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hadm.hasTemperingProfile
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  let C_base : ℝ := L₃ * (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
    (2 - α)
  have hC_base : 0 < C_base := by positivity
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  have hmeas_y : ∀ x, Measurable (fun y ↦ ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y) :=
    fun x ↦ ((continuous_id.sub continuous_const).norm.pow 2).measurable.mul
      ((measurable_uncurry_stableLikeJumpKernel hψ.hasTemperingProfile
        hκ.hasEllipticHolderJumpCoeff).comp (measurable_const.prodMk measurable_id))
  have hball_bound : ∀ {R : ℝ}, 0 < R → ∀ x : EuclideanSpace ℝ (Fin d),
      IntegrableOn (fun y ↦ ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y)
        (Metric.closedBall x R) volume ∧
      ∫ y in Metric.closedBall x R, ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
        C_base * R ^ (2 - α) := fun {R} hR x ↦ by
    have hae : (Metric.ball x R : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
        Metric.closedBall x R := by
      rw [← Metric.ball_union_sphere (x := x) (ε := R)]
      exact (union_ae_eq_left_of_ae_eq_empty
        (ae_eq_empty.mpr (Measure.addHaar_sphere volume x R))).symm
    have hpow_cb : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖ ^ (2 - (d : ℝ) - α))
        (Metric.closedBall x R) volume :=
      (TauCeti.integrableOn_norm_sub_rpow_ball (s := 2 - (d : ℝ) - α) (by rw [hfin]; linarith)
        x (R := R)).congr_set_ae hae.symm
    have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
        ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤ L₃ * ‖x - y‖ ^ (2 - (d : ℝ) - α) :=
      fun y ↦ by
        by_cases hyx : y = x
        · simp only [hyx, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul]
          exact mul_nonneg hL₃.le (Real.rpow_nonneg le_rfl _)
        · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
          calc ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y
              ≤ ‖y - x‖ ^ 2 * (L₃ * ‖x - y‖ ^ (-(d : ℝ) - α)) :=
                mul_le_mul_of_nonneg_left
                  ((stableLikeJumpKernel_bounds hψ.hasTemperingProfile hκ x y).2.trans
                    (mul_le_mul_of_nonneg_left
                      (stableLikeRadialProfile_le_rpow d α hψ.hasTemperingProfile hpos) hL₃.le))
                  (sq_nonneg _)
            _ = L₃ * (‖x - y‖ ^ (2 : ℝ) * ‖x - y‖ ^ (-(d : ℝ) - α)) := by
                rw [norm_sub_rev y x, Real.rpow_two]; ring
            _ = L₃ * ‖x - y‖ ^ (2 - (d : ℝ) - α) := by
                rw [← Real.rpow_add hpos]; congr 2; ring
    have hint : IntegrableOn (fun y ↦ ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y)
        (Metric.closedBall x R) volume :=
      (hpow_cb.const_mul L₃).mono' (hmeas_y x).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
          (stableLikeJumpKernel_nonneg hψ.hasTemperingProfile hκ.hasEllipticHolderJumpCoeff x y))]
        exact hpt y)
    refine ⟨hint, (setIntegral_mono_on hint (hpow_cb.const_mul L₃)
      Metric.isClosed_closedBall.measurableSet fun y _ ↦ hpt y).trans_eq ?_⟩
    rw [integral_const_mul, ← setIntegral_congr_set hae,
      TauCeti.integral_norm_sub_rpow_ball (s := 2 - (d : ℝ) - α) (by rw [hfin]; linarith)
        hR.le x, hfin]
    have hadd : (d : ℝ) + (2 - (d : ℝ) - α) = 2 - α := by ring
    rw [hadd]; dsimp only [C_base]; ring
  by_cases hβ₀ : β = 0
  · subst hβ₀
    refine ⟨C_base, hC_base, fun R hR x ↦ ?_⟩
    obtain ⟨hint, hle⟩ := hball_bound hR x
    refine ⟨hint, hle.trans_eq ?_⟩
    rw [stableLikeScale_zero_left, stableLikeAsymptoticScale_zero_of_pos α hR,
      Real.rpow_sub hR, Real.rpow_two]; ring
  · by_cases hβtop : β = ⊤
    · subst hβtop
      refine ⟨C_base, hC_base, fun R hR x ↦ ?_⟩
      obtain ⟨hint, hle⟩ := hball_bound hR x
      refine ⟨hint, ?_⟩
      by_cases hR1 : R ≤ 1
      · rw [stableLikeScale_of_mem_Ioc ⊤ α ⟨hR, hR1⟩]
        exact hle.trans_eq (by rw [Real.rpow_sub hR, Real.rpow_two]; ring)
      · push Not at hR1
        rw [stableLikeScale_of_one_lt ⊤ α hR1,
          stableLikeAsymptoticScale_of_ne_zero_of_pos hβ₀ α hR, Real.rpow_two,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
        have heq1 : ∫ y in Metric.closedBall x R, ‖y - x‖ ^ 2 * stableLikeJumpKernel ⊤ α ψ κ x y =
            ∫ y in Metric.closedBall x 1, ‖y - x‖ ^ 2 * stableLikeJumpKernel ⊤ α ψ κ x y := by
          rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
            ← integral_indicator Metric.isClosed_closedBall.measurableSet]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          by_cases hy1 : y ∈ Metric.closedBall x 1
          · simp only [Set.indicator_of_mem hy1,
              Set.indicator_of_mem (Metric.closedBall_subset_closedBall hR1.le hy1)]
          · rw [Set.indicator_of_notMem hy1]
            by_cases hyR : y ∈ Metric.closedBall x R
            · rw [Set.indicator_of_mem hyR]
              have hgt : 1 < ‖x - y‖ := by
                simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hy1
                rwa [norm_sub_rev]
              rw [stableLikeJumpKernel_top_eq_zero_of_one_lt hψ.hasTemperingProfile hκ hgt,
                mul_zero]
            · rw [Set.indicator_of_notMem hyR]
        rw [heq1]
        simpa only [Real.one_rpow, mul_one] using (hball_bound zero_lt_one x).2
    · obtain ⟨C_ψ, hC_ψ, hψ_inv⟩ := exists_tempering_inv_le_rpow_neg_three hβ₀ hβtop hψ
      let C_out : ℝ := L₃ * C_ψ * (d : ℝ) *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / (α + 1)
      let C_M : ℝ := C_base + C_out
      have hC_M : 0 < C_M := by positivity
      refine ⟨C_M, hC_M, fun R hR x ↦ ?_⟩
      obtain ⟨hint, hle⟩ := hball_bound hR x
      refine ⟨hint, ?_⟩
      by_cases hR1 : R ≤ 1
      · rw [stableLikeScale_of_mem_Ioc β α ⟨hR, hR1⟩]
        calc ∫ y in Metric.closedBall x R, ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y
            ≤ C_base * R ^ (2 - α) := hle
          _ ≤ C_M * R ^ (2 - α) :=
              mul_le_mul_of_nonneg_right (by linarith [show 0 < C_out by positivity])
                (Real.rpow_nonneg hR.le _)
          _ = C_M * R ^ 2 / R ^ α := by rw [Real.rpow_sub hR, Real.rpow_two]; ring
      · push Not at hR1
        rw [stableLikeScale_of_one_lt β α hR1,
          stableLikeAsymptoticScale_of_ne_zero_of_pos hβ₀ α hR, Real.rpow_two,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 hR.ne')]
        have hsplit : Metric.closedBall x R =
            Metric.closedBall x 1 ∪ (Metric.closedBall x R \ Metric.closedBall x 1) :=
          (union_sdiff_cancel (Metric.closedBall_subset_closedBall hR1.le)).symm
        have hdisj : Disjoint (Metric.closedBall x 1)
            (Metric.closedBall x R \ Metric.closedBall x 1) := disjoint_sdiff_self_right
        have hpart1 := (hball_bound zero_lt_one x).2
        simp only [Real.one_rpow, mul_one] at hpart1
        have hint1 : IntegrableOn (fun y ↦ ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y)
            (Metric.closedBall x 1) volume := (hball_bound zero_lt_one x).1
        have hint2 : IntegrableOn (fun y ↦ ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y)
            (Metric.closedBall x R \ Metric.closedBall x 1) volume := hint.mono_set sdiff_subset
        have hpow_out : IntegrableOn
            (fun y : EuclideanSpace ℝ (Fin d) ↦ (L₃ * C_ψ) * ‖y - x‖ ^ (-(d : ℝ) - α - 1))
            (Metric.closedBall x 1)ᶜ volume :=
          (integrableOn_norm_sub_rpow_compl_closedBall hd (s := -(d : ℝ) - α - 1)
            (by linarith) zero_lt_one x).const_mul (L₃ * C_ψ)
        have hpart2 : ∫ y in Metric.closedBall x R \ Metric.closedBall x 1,
              ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤ C_out := by
          have hsub_compl : Metric.closedBall x R \ Metric.closedBall x 1 ⊆
              (Metric.closedBall x 1)ᶜ := fun _ hy ↦ hy.2
          have hle_out : ∫ y in Metric.closedBall x R \ Metric.closedBall x 1,
                ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
              ∫ y in (Metric.closedBall x 1)ᶜ, (L₃ * C_ψ) * ‖y - x‖ ^ (-(d : ℝ) - α - 1) := by
            calc ∫ y in Metric.closedBall x R \ Metric.closedBall x 1,
                    ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y
                ≤ ∫ y in Metric.closedBall x R \ Metric.closedBall x 1,
                    (L₃ * C_ψ) * ‖y - x‖ ^ (-(d : ℝ) - α - 1) := by
                  refine setIntegral_mono_on hint2 (hpow_out.mono_set hsub_compl)
                    (Metric.isClosed_closedBall.measurableSet.diff
                      Metric.isClosed_closedBall.measurableSet) fun y hy ↦ ?_
                  have hgt1 : 1 < ‖y - x‖ := by
                    have := hy.2; simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at this
                    exact this
                  have hpos : 0 < ‖y - x‖ := zero_lt_one.trans hgt1
                  calc ‖y - x‖ ^ 2 * stableLikeJumpKernel β α ψ κ x y
                      ≤ ‖y - x‖ ^ 2 * (L₃ * stableLikeRadialProfile β d α ψ ‖x - y‖) :=
                        mul_le_mul_of_nonneg_left
                          (stableLikeJumpKernel_bounds hψ.hasTemperingProfile hκ x y).2
                          (sq_nonneg _)
                    _ = ‖y - x‖ ^ 2 * (L₃ * (‖y - x‖ ^ (-(d : ℝ) - α) * (ψ ‖y - x‖)⁻¹)) := by
                        rw [norm_sub_rev x y,
                          stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hpos]
                    _ ≤ ‖y - x‖ ^ 2 *
                          (L₃ * (‖y - x‖ ^ (-(d : ℝ) - α) * (C_ψ * ‖y - x‖ ^ (-3 : ℝ)))) :=
                        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                          (mul_le_mul_of_nonneg_left (hψ_inv _ hgt1) (Real.rpow_nonneg hpos.le _))
                          hL₃.le) (sq_nonneg _)
                    _ = (L₃ * C_ψ) * (‖y - x‖ ^ (2 : ℝ) * ‖y - x‖ ^ (-(d : ℝ) - α) *
                          ‖y - x‖ ^ (-3 : ℝ)) := by rw [Real.rpow_two]; ring
                    _ = (L₃ * C_ψ) * ‖y - x‖ ^ (-(d : ℝ) - α - 1) := by
                        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; congr 2; ring
              _ ≤ ∫ y in (Metric.closedBall x 1)ᶜ, (L₃ * C_ψ) * ‖y - x‖ ^ (-(d : ℝ) - α - 1) :=
                  setIntegral_mono_set hpow_out (ae_of_all _ fun y ↦
                    mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _))
                    (Eventually.of_forall hsub_compl)
          refine hle_out.trans_eq ?_
          rw [integral_const_mul,
            integral_norm_sub_rpow_compl_closedBall hd (by linarith) zero_lt_one x]
          have hadd : (d : ℝ) + (-(d : ℝ) - α - 1) = -(α + 1) := by ring
          rw [hadd, Real.one_rpow, neg_neg]; dsimp only [C_out]; ring
        rw [hsplit, setIntegral_union hdisj
          (Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
          hint1 hint2]
        dsimp only [C_M]; linarith

end RadialKernelMoments

/-! ### 3. Telescoping Euclidean Nash Inequality -/

section EuclideanNash

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Product integrability of $(x, z) \mapsto (u(x) - u(x + z))^2$ on $\mathbb{R}^d \times S$ for
any $L^2(\mathbb{R}^d)$ measurable function $u$ and finite-measure set $S$. -/
private lemma integrable_prod_translate_sub_sq {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_meas : Measurable u) (hu_l2 : MemLp u 2 volume) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSfin : volume S < ⊤) :
    Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u (q.1 + q.2)) ^ 2) (volume.prod (volume.restrict S)) := by
  have hu2_int : Integrable (fun x ↦ u x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_l2.aestronglyMeasurable).mp hu_l2
  have hmeas_prod : Measurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u (q.1 + q.2)) ^ 2) :=
    ((hu_meas.comp measurable_fst).sub
      (hu_meas.comp (measurable_fst.add measurable_snd))).pow_const 2
  have hsm : AEStronglyMeasurable
      (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (u q.1 - u (q.1 + q.2)) ^ 2) (volume.prod (volume.restrict S)) :=
    hmeas_prod.aestronglyMeasurable
  rw [integrable_prod_iff' hsm]
  have hslice : ∀ z, Integrable (fun x ↦ (u x - u (x + z)) ^ 2) volume := fun z ↦
    ((hu2_int.add (hu2_int.comp_add_right z)).const_mul 2).mono'
      (((hu_meas.sub (hu_meas.comp (measurable_id.add measurable_const))).pow_const
        2).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (u x + u (x + z))])
  refine ⟨ae_of_all _ hslice, ?_⟩
  refine (integrableOn_const hSfin.ne (C := 4 * ∫ x, u x ^ 2)).mono'
    (hmeas_prod.norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  have h1 : ∫ x, ‖(u x - u (x + z)) ^ 2‖ = ∫ x, (u x - u (x + z)) ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x ↦ Real.norm_of_nonneg (sq_nonneg _))
  rw [h1]
  calc ∫ x, (u x - u (x + z)) ^ 2
      ≤ ∫ x, 2 * (u x ^ 2 + u (x + z) ^ 2) :=
        integral_mono (hslice z) ((hu2_int.add (hu2_int.comp_add_right z)).const_mul 2)
          fun x ↦ by nlinarith [sq_nonneg (u x + u (x + z))]
    _ = 4 * ∫ x, u x ^ 2 := by
        rw [integral_const_mul, integral_add hu2_int (hu2_int.comp_add_right z),
          integral_add_right_eq_self (μ := volume) (fun x ↦ u x ^ 2) z]; ring

/-- Short-step $L^2$ difference bound for $\|v\| \le 1 / 2$ via ball averaging over $B(0, 1 / 4)$
against the nonlocal Dirichlet energy $\mathcal{E}_{\mathbb{R}^d}(u, u)$. -/
private lemma integral_translate_sub_sq_le_of_norm_le_half {L₃ L₄ ρ_h : ℝ}
    (hα₀ : 0 < α) (hψ : HasTemperingProfile β ψ) (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_l2 : MemLp u 2 volume)
    (hu_dom : u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1 / 2) :
    ∫ x, (u x - u (x + v)) ^ 2 ≤
      4 * L₃ / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) *
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hu2_int : Integrable (fun x ↦ u x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_l2.aestronglyMeasurable).mp hu_l2
  have huJ_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
    simpa only [univ_prod_univ, integrableOn_univ] using hu_dom.2
  have hE_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u =
      ∫ q, (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
    rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hu_dom, univ_prod_univ,
      Measure.restrict_univ]
  have hJ_ae_int : ∀ᵐ x ∂volume, Integrable (fun y ↦
      L₃ * ((u x - u y) ^ 2 * stableLikeJumpKernel β α ψ κ x y)) volume :=
    ((integrable_prod_iff (huJ_int.const_mul L₃).aestronglyMeasurable).mp
      (huJ_int.const_mul L₃)).1
  have hball_int : ∀ (S : Set (EuclideanSpace ℝ (Fin d))),
      MeasurableSet S → volume S < ⊤ → (∀ z ∈ S, ‖z‖ ≤ 1) →
      ∫ z in S, ∫ x, (u x - u (x + z)) ^ 2 ≤
        L₃ * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := fun S hSm hSfin hS1 ↦ by
    have hprod_le := integrable_prod_translate_sub_sq hu_dom.1 hu_l2 hSfin
    have hS_ae_int : ∀ᵐ x ∂volume, IntegrableOn (fun z ↦ (u x - u (x + z)) ^ 2) S volume :=
      ((integrable_prod_iff hprod_le.aestronglyMeasurable).mp hprod_le).1
    rw [← integral_prod_symm _ hprod_le, integral_prod _ hprod_le]
    have hshift : ∫ x, ∫ z in S, (u x - u (x + z)) ^ 2 ≤
        ∫ x, ∫ y, L₃ * ((u x - u y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) := by
      refine integral_mono_ae hprod_le.integral_prod_left
        (huJ_int.const_mul L₃).integral_prod_left ?_
      filter_upwards [hS_ae_int, hJ_ae_int] with x hxS hxJ
      have hind_int : Integrable (S.indicator fun z ↦ (u x - u (x + z)) ^ 2) volume :=
        (integrable_indicator_iff hSm).mpr hxS
      rw [← integral_indicator hSm, ← integral_sub_right_eq_self (μ := volume) _ x]
      refine integral_mono (hind_int.comp_sub_right x) hxJ fun y ↦ ?_
      by_cases hyS : y - x ∈ S
      · rw [Set.indicator_of_mem hyS, add_sub_cancel]
        by_cases hyx : y = x
        · simp only [hyx, sub_self, zero_pow two_ne_zero, zero_mul, mul_zero, le_rfl]
        · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
          have hle1 : ‖x - y‖ ≤ 1 := by rw [norm_sub_rev]; exact hS1 _ hyS
          have hrad_ge : 1 ≤ stableLikeRadialProfile β d α ψ ‖x - y‖ := by
            have hrad_eq : stableLikeRadialProfile β d α ψ ‖x - y‖ =
                ‖x - y‖ ^ (-(d : ℝ) - α) := by
              by_cases hβ : β = ⊤
              · subst hβ; exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hpos, hle1⟩
              · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hpos,
                  hψ.eq_one_of_mem_Ioc ⟨hpos, hle1⟩, inv_one, mul_one]
            rw [hrad_eq]
            exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hpos hle1
              (by linarith [Nat.cast_nonneg (α := ℝ) d])
          have hJ_ge : 1 ≤ L₃ * stableLikeJumpKernel β α ψ κ x y := by
            have h1 := (stableLikeJumpKernel_bounds hψ hκ x y).1
            have h2 := mul_le_mul_of_nonneg_left h1 hL₃.le
            rw [← mul_assoc, mul_inv_cancel₀ hL₃.ne', one_mul] at h2
            exact hrad_ge.trans h2
          calc (u x - u y) ^ 2 = (u x - u y) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (u x - u y) ^ 2 * (L₃ * stableLikeJumpKernel β α ψ κ x y) :=
                mul_le_mul_of_nonneg_left hJ_ge (sq_nonneg _)
            _ = L₃ * ((u x - u y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) := by ring
      · rw [Set.indicator_of_notMem hyS]
        exact mul_nonneg hL₃.le (mul_nonneg (sq_nonneg _)
          (stableLikeJumpKernel_nonneg hψ hκ.hasEllipticHolderJumpCoeff x y))
    refine hshift.trans_eq ?_
    rw [← integral_prod _ (huJ_int.const_mul L₃), integral_const_mul, hE_eq]
  let B₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (1 / 4)
  let Bv : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball v (1 / 4)
  have hB₀_fin : volume B₀ < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hBv_fin : volume Bv < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hvol_pos : 0 < volume.real B₀ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne' hB₀_fin.ne
  have hslice_int : ∀ z, Integrable (fun x ↦ (u x - u (x + z)) ^ 2) volume := fun z ↦
    ((hu2_int.add (hu2_int.comp_add_right z)).const_mul 2).mono'
      (((hu_dom.1.sub (hu_dom.1.comp (measurable_id.add measurable_const))).pow_const
        2).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (u x + u (x + z))])
  have hpt_w : ∀ w : EuclideanSpace ℝ (Fin d),
      ∫ x, (u x - u (x + v)) ^ 2 ≤
        2 * (∫ x, (u x - u (x + w)) ^ 2) + 2 * (∫ x, (u x - u (x + (v - w))) ^ 2) := fun w ↦ by
    have hshift_w : ∫ x, (u (x + w) - u (x + v)) ^ 2 = ∫ x, (u x - u (x + (v - w))) ^ 2 := by
      have heq : (fun x ↦ (u (x + w) - u (x + v)) ^ 2) =
          fun x ↦ (u (x + w) - u ((x + w) + (v - w))) ^ 2 := by
        ext x; congr 3; abel
      rw [heq, integral_add_right_eq_self (μ := volume) (fun y ↦ (u y - u (y + (v - w))) ^ 2) w]
    have hint_w2 : Integrable (fun x ↦ (u (x + w) - u (x + v)) ^ 2) volume := by
      have heq : (fun x ↦ (u (x + w) - u (x + v)) ^ 2) =
          fun x ↦ (u (x + w) - u ((x + w) + (v - w))) ^ 2 := by
        ext x; congr 3; abel
      rw [heq]; exact (hslice_int (v - w)).comp_add_right w
    calc ∫ x, (u x - u (x + v)) ^ 2
        ≤ ∫ x, (2 * (u x - u (x + w)) ^ 2 + 2 * (u (x + w) - u (x + v)) ^ 2) :=
          integral_mono (hslice_int v) (((hslice_int w).const_mul 2).add (hint_w2.const_mul 2))
            fun x ↦ by nlinarith [sq_nonneg ((u x - u (x + w)) - (u (x + w) - u (x + v)))]
      _ = 2 * (∫ x, (u x - u (x + w)) ^ 2) + 2 * (∫ x, (u (x + w) - u (x + v)) ^ 2) := by
          rw [integral_add ((hslice_int w).const_mul 2) (hint_w2.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ = 2 * (∫ x, (u x - u (x + w)) ^ 2) + 2 * (∫ x, (u x - u (x + (v - w))) ^ 2) := by
          rw [hshift_w]
  have hF_B₀ : IntegrableOn (fun w ↦ ∫ x, (u x - u (x + w)) ^ 2) B₀ volume :=
    (integrable_prod_translate_sub_sq hu_dom.1 hu_l2 hB₀_fin).integral_prod_right
  have hF_Bv : IntegrableOn (fun z ↦ ∫ x, (u x - u (x + z)) ^ 2) Bv volume :=
    (integrable_prod_translate_sub_sq hu_dom.1 hu_l2 hBv_fin).integral_prod_right
  have hcomp : B₀.indicator (fun w ↦ ∫ x, (u x - u (x + (v - w))) ^ 2) =
      fun w ↦ Bv.indicator (fun z ↦ ∫ x, (u x - u (x + z)) ^ 2) (v - w) := by
    ext w
    by_cases hw : w ∈ B₀
    · have hvw : v - w ∈ Bv := by
        simp only [B₀, Bv, Metric.mem_ball, dist_eq_norm] at hw ⊢
        simpa [sub_sub_cancel_left, norm_neg] using hw
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hvw]
    · have hvw : v - w ∉ Bv := by
        simp only [B₀, Bv, Metric.mem_ball, dist_eq_norm] at hw ⊢
        simpa [sub_sub_cancel_left, norm_neg] using hw
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hvw]
  have hF_sub : IntegrableOn (fun w ↦ ∫ x, (u x - u (x + (v - w))) ^ 2) B₀ volume := by
    have hBv_ind : Integrable (Bv.indicator fun z ↦ ∫ x, (u x - u (x + z)) ^ 2) volume :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hF_Bv
    rw [← integrable_indicator_iff Metric.isOpen_ball.measurableSet, hcomp]
    exact hBv_ind.comp_sub_left v
  have hsub_eq : ∫ w in B₀, ∫ x, (u x - u (x + (v - w))) ^ 2 =
      ∫ z in Bv, ∫ x, (u x - u (x + z)) ^ 2 := by
    rw [← integral_indicator Metric.isOpen_ball.measurableSet, hcomp,
      integral_sub_left_eq_self (μ := volume) _ v,
      integral_indicator Metric.isOpen_ball.measurableSet]
  have havg : ∫ _ in B₀, (∫ x, (u x - u (x + v)) ^ 2) ≤
      ∫ w in B₀, (2 * (∫ x, (u x - u (x + w)) ^ 2) +
        2 * (∫ x, (u x - u (x + (v - w))) ^ 2)) :=
    setIntegral_mono_on (integrableOn_const hB₀_fin.ne)
      ((hF_B₀.const_mul 2).add (hF_sub.const_mul 2)) Metric.isOpen_ball.measurableSet
      fun w _ ↦ hpt_w w
  rw [setIntegral_const, smul_eq_mul, integral_add (hF_B₀.const_mul 2) (hF_sub.const_mul 2),
    integral_const_mul, integral_const_mul, hsub_eq] at havg
  have hB₀_le := hball_int B₀ Metric.isOpen_ball.measurableSet hB₀_fin fun z hz ↦ by
    simp only [B₀, Metric.mem_ball, dist_zero_right] at hz; linarith
  have hBv_le := hball_int Bv Metric.isOpen_ball.measurableSet hBv_fin fun z hz ↦ by
    simp only [Bv, Metric.mem_ball, dist_eq_norm] at hz
    have htri := norm_le_norm_sub_add z v; linarith
  have htot : volume.real B₀ * ∫ x, (u x - u (x + v)) ^ 2 ≤
      4 * L₃ * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hvol_pos]
  linarith

/-- Uniform Euclidean Nash inequality across all scales $R > 0$ and tempering regimes
$\beta \in [0, \infty]$:
$\|u\|_{L^2}^2 \le C_N\,(\Phi_{\beta, \alpha}(R)\,\mathcal{E}_{\mathbb{R}^d}(u, u) +
R^{-d}\|u\|_{L^1}^2)$. -/
theorem exists_euclidean_nash_inequality (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_N > 0, ∀ R > 0, ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp u 2 volume → Integrable u volume →
      u ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ →
      ∫ x, u x ^ 2 ≤
        C_N * (stableLikeScale β α R * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u +
          R ^ (-(d : ℝ)) * (∫ x, |u x|) ^ 2) := by
  have hα₀ := hadm.alpha_pos
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρ_h, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hω : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measureReal_unitBall_pos d
  have hvol4 : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 (by norm_num)).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  let M_ψ : ℝ := max 1 (L₂ * Real.exp γ₂)
  have hM_ψ_ge1 : 1 ≤ M_ψ := le_max_left _ _
  have hM_ψ : 0 < M_ψ := zero_lt_one.trans_le hM_ψ_ge1
  let C_small : ℝ := L₃ * M_ψ / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  let C_big : ℝ := 36 * L₃ / volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4))
  let C_l1 : ℝ := (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹
  let C_N : ℝ := 2 * max (max C_small C_big) C_l1
  have hC_N : 0 < C_N := by
    have : 0 < C_l1 := inv_pos.mpr hω
    have : 0 < max (max C_small C_big) C_l1 := lt_of_lt_of_le this (le_max_right _ _)
    linarith
  refine ⟨C_N, hC_N, fun R hR u hu_l2 hu_l1 hu_dom ↦ ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 R
  have hB_fin : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simp [hB_fin]⟩
  have hV_eq : volume.real B =
      R ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    measureReal_ball_euclidean hR 0
  have hV_pos : 0 < volume.real B := by rw [hV_eq]; positivity
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (volume.real B)⁻¹ * ∫ z in B, u (x + z)
  have hprod_abs : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |u (q.1 + q.2)|) (volume.prod (volume.restrict B)) := by
    have hmeas_abs : Measurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ |u (q.1 + q.2)|) :=
      continuous_abs.measurable.comp (hu_dom.1.comp (measurable_fst.add measurable_snd))
    have hsm : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ |u (q.1 + q.2)|)
        (volume.prod (volume.restrict B)) :=
      hmeas_abs.aestronglyMeasurable
    rw [integrable_prod_iff' hsm]
    refine ⟨ae_of_all _ fun z ↦ hu_l1.abs.comp_add_right z, ?_⟩
    refine (integrableOn_const hB_fin.ne (C := ∫ x, |u x|)).mono'
      (hmeas_abs.norm.stronglyMeasurable.integral_prod_left).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : ∫ x, ‖|u (x + z)|‖ = ∫ x, |u (x + z)| :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Real.norm_eq_abs, abs_abs])
    rw [heq, integral_add_right_eq_self (μ := volume) (fun x ↦ |u x|) z]
  have hA_meas : AEStronglyMeasurable A volume :=
    ((hu_dom.1.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable.integral_prod_right'
      (μ := volume) (ν := volume.restrict B)).const_mul _
  have hA_pt : ∀ x, |A x| ≤ (volume.real B)⁻¹ * ∫ y, |u y| := fun x ↦ by
    dsimp only [A]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hV_pos.le)
    calc |∫ z in B, u (x + z)|
        ≤ ∫ z in B, |u (x + z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z, |u (x + z)| :=
          setIntegral_le_integral (hu_l1.abs.comp_add_left x) (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ = ∫ y, |u y| := integral_add_left_eq_self (μ := volume) (fun y ↦ |u y|) x
  have hA_dom_int : Integrable (fun x ↦ (volume.real B)⁻¹ * ∫ z in B, |u (x + z)|) volume :=
    hprod_abs.integral_prod_left.const_mul _
  have hA2_int : Integrable (fun x ↦ A x ^ 2) volume :=
    (hA_dom_int.const_mul ((volume.real B)⁻¹ * ∫ y, |u y|)).mono' (hA_meas.pow 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, sq]
        have h1 : |A x| ≤ (volume.real B)⁻¹ * ∫ z in B, |u (x + z)| := by
          dsimp only [A]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
          exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hV_pos.le)
        exact mul_le_mul (hA_pt x) h1 (abs_nonneg _)
          (mul_nonneg (inv_nonneg.mpr hV_pos.le) (integral_nonneg fun _ ↦ abs_nonneg _)))
  have hA2_le : ∫ x, A x ^ 2 ≤ (volume.real B)⁻¹ * (∫ y, |u y|) ^ 2 := by
    have hdom_eval : ∫ x, (volume.real B)⁻¹ * ∫ z in B, |u (x + z)| = ∫ y, |u y| := by
      rw [integral_const_mul, ← integral_prod _ hprod_abs, integral_prod_symm _ hprod_abs]
      have hconst : ∫ z in B, ∫ x, |u (x + z)| = volume.real B * ∫ y, |u y| := by
        have heq : (fun z ↦ ∫ x, |u (x + z)|) = fun _ ↦ ∫ y, |u y| := by
          ext z; exact integral_add_right_eq_self (μ := volume) (fun y ↦ |u y|) z
        rw [heq, setIntegral_const, smul_eq_mul]
      rw [hconst, inv_mul_cancel_left₀ hV_pos.ne']
    calc ∫ x, A x ^ 2
        ≤ ∫ x, ((volume.real B)⁻¹ * ∫ y, |u y|) *
            ((volume.real B)⁻¹ * ∫ z in B, |u (x + z)|) :=
          integral_mono hA2_int (hA_dom_int.const_mul _) fun x ↦ by
            rw [← sq_abs, sq]
            have h1 : |A x| ≤ (volume.real B)⁻¹ * ∫ z in B, |u (x + z)| := by
              dsimp only [A]
              rw [abs_mul, abs_of_pos (inv_pos.mpr hV_pos)]
              exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
                (inv_nonneg.mpr hV_pos.le)
            exact mul_le_mul (hA_pt x) h1 (abs_nonneg _)
              (mul_nonneg (inv_nonneg.mpr hV_pos.le) (integral_nonneg fun _ ↦ abs_nonneg _))
      _ = (volume.real B)⁻¹ * (∫ y, |u y|) ^ 2 := by
          rw [integral_const_mul, hdom_eval]; ring
  have hprod_sq := integrable_prod_translate_sub_sq hu_dom.1 hu_l2 hB_fin
  have hu2_int : Integrable (fun x ↦ u x ^ 2) volume :=
    (memLp_two_iff_integrable_sq hu_l2.aestronglyMeasurable).mp hu_l2
  have huA_int : Integrable (fun x ↦ (u x - A x) ^ 2) volume :=
    ((hu2_int.add hA2_int).const_mul 2).mono' ((hu_l2.aestronglyMeasurable.sub hA_meas).pow 2)
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (u x + A x)])
  have huA_le : ∫ x, (u x - A x) ^ 2 ≤
      (volume.real B)⁻¹ * ∫ z in B, ∫ x, (u x - u (x + z)) ^ 2 := by
    have hpt_x : ∀ x, (u x - A x) ^ 2 ≤ (volume.real B)⁻¹ * ∫ z in B, (u x - u (x + z)) ^ 2 := by
      intro x
      have hshift_l2 : MemLp (fun z ↦ u (x + z)) 2 (volume.restrict B) :=
        (hu_l2.comp_measurePreserving (measurePreserving_add_left volume x)).restrict B
      have hdiff_l2 : MemLp (fun z ↦ u x - u (x + z)) 2 (volume.restrict B) :=
        (memLp_const (u x)).sub hshift_l2
      have hdiff_eq : u x - A x = (volume.real B)⁻¹ * ∫ z in B, (u x - u (x + z)) := by
        rw [integral_sub (integrableOn_const hB_fin.ne) (hshift_l2.integrable one_le_two),
          setIntegral_const, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ hV_pos.ne']
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (μ := volume.restrict B) hdiff_l2 (memLp_const (1 : ℝ))
      simp only [mul_one, one_pow, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
        univ_inter, smul_eq_mul] at hcs
      rw [hdiff_eq, mul_pow, inv_pow]
      calc ((volume.real B) ^ 2)⁻¹ * (∫ z in B, (u x - u (x + z))) ^ 2
          ≤ ((volume.real B) ^ 2)⁻¹ * ((∫ z in B, (u x - u (x + z)) ^ 2) * volume.real B) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (volume.real B)⁻¹ * ∫ z in B, (u x - u (x + z)) ^ 2 := by
            field_simp [hV_pos.ne']
    calc ∫ x, (u x - A x) ^ 2
        ≤ ∫ x, (volume.real B)⁻¹ * ∫ z in B, (u x - u (x + z)) ^ 2 :=
          integral_mono huA_int (hprod_sq.integral_prod_left.const_mul _) hpt_x
      _ = (volume.real B)⁻¹ * ∫ z in B, ∫ x, (u x - u (x + z)) ^ 2 := by
          rw [integral_const_mul, ← integral_prod _ hprod_sq, integral_prod_symm _ hprod_sq]
  have hmain_diff : (volume.real B)⁻¹ * ∫ z in B, ∫ x, (u x - u (x + z)) ^ 2 ≤
      max C_small C_big *
        (stableLikeScale β α R * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u) := by
    by_cases hcase : R ≤ 1 ∨ β = 0
    · have hΦ_eq : stableLikeScale β α R = R ^ α := by
        rcases hcase with hR1 | hβ₀
        · exact stableLikeScale_of_mem_Ioc β α ⟨hR, hR1⟩
        · rw [hβ₀, stableLikeScale_zero_left, stableLikeAsymptoticScale_zero_of_pos α hR]
      have huJ_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2) (volume.prod volume) := by
        simpa only [univ_prod_univ, integrableOn_univ] using hu_dom.2
      have hE_eq : nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u =
          ∫ q, (u q.1 - u q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2
            ∂(volume.prod volume) := by
        rw [nonlocalEuclideanDirichletForm_self_eq_integral_prod hu_dom, univ_prod_univ,
          Measure.restrict_univ]
      let K_R : ℝ := L₃ * M_ψ * R ^ ((d : ℝ) + α)
      have hKR : 0 < K_R := by positivity
      have hJ_ae_int : ∀ᵐ x ∂volume, Integrable (fun y ↦
          K_R * ((u x - u y) ^ 2 * stableLikeJumpKernel β α ψ κ x y)) volume :=
        ((integrable_prod_iff (huJ_int.const_mul K_R).aestronglyMeasurable).mp
          (huJ_int.const_mul K_R)).1
      have hB_ae_int : ∀ᵐ x ∂volume, IntegrableOn (fun z ↦ (u x - u (x + z)) ^ 2) B volume :=
        ((integrable_prod_iff hprod_sq.aestronglyMeasurable).mp hprod_sq).1
      have hdbl : ∫ z in B, ∫ x, (u x - u (x + z)) ^ 2 ≤
          K_R * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u := by
        rw [← integral_prod_symm _ hprod_sq, integral_prod _ hprod_sq]
        have hle : ∫ x, ∫ z in B, (u x - u (x + z)) ^ 2 ≤
            ∫ x, ∫ y, K_R * ((u x - u y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) := by
          refine integral_mono_ae hprod_sq.integral_prod_left
            (huJ_int.const_mul K_R).integral_prod_left ?_
          filter_upwards [hB_ae_int, hJ_ae_int] with x hxB hxJ
          have hind_int : Integrable (B.indicator fun z ↦ (u x - u (x + z)) ^ 2) volume :=
            (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hxB
          rw [← integral_indicator Metric.isOpen_ball.measurableSet,
            ← integral_sub_right_eq_self (μ := volume) _ x]
          refine integral_mono (hind_int.comp_sub_right x) hxJ fun y ↦ ?_
          by_cases hyB : y - x ∈ B
          · rw [Set.indicator_of_mem hyB, add_sub_cancel]
            by_cases hyx : y = x
            · simp only [hyx, sub_self, zero_pow two_ne_zero, zero_mul, mul_zero, le_rfl]
            · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hyx))
              have hltR : ‖x - y‖ < R := by
                simp only [B, Metric.mem_ball, dist_zero_right] at hyB; rwa [norm_sub_rev]
              have hrad_ge : M_ψ⁻¹ * R ^ (-(d : ℝ) - α) ≤
                  stableLikeRadialProfile β d α ψ ‖x - y‖ := by
                have hpow_ge : R ^ (-(d : ℝ) - α) ≤ ‖x - y‖ ^ (-(d : ℝ) - α) :=
                  Real.rpow_le_rpow_of_nonpos hpos hltR.le
                    (by linarith [Nat.cast_nonneg (α := ℝ) d])
                rcases hcase with hR1 | hβ₀
                · have hle1 : ‖x - y‖ ≤ 1 := hltR.le.trans hR1
                  have hrad_eq : stableLikeRadialProfile β d α ψ ‖x - y‖ =
                      ‖x - y‖ ^ (-(d : ℝ) - α) := by
                    by_cases hβ : β = ⊤
                    · subst hβ; exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hpos, hle1⟩
                    · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hpos,
                        hψ.hasTemperingProfile.eq_one_of_mem_Ioc ⟨hpos, hle1⟩, inv_one,
                        mul_one]
                  rw [hrad_eq]
                  calc M_ψ⁻¹ * R ^ (-(d : ℝ) - α)
                      ≤ 1 * R ^ (-(d : ℝ) - α) :=
                        mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hM_ψ_ge1)
                          (Real.rpow_nonneg hR.le _)
                    _ = R ^ (-(d : ℝ) - α) := one_mul _
                    _ ≤ ‖x - y‖ ^ (-(d : ℝ) - α) := hpow_ge
                · subst hβ₀
                  rw [stableLikeRadialProfile_of_ne_top_of_pos ENNReal.zero_ne_top d α ψ hpos]
                  have hψ_le : ψ ‖x - y‖ ≤ M_ψ := by
                    by_cases h1 : ‖x - y‖ ≤ 1
                    · rw [hψ.eq_one_of_mem_Ioc ⟨hpos, h1⟩]; exact hM_ψ_ge1
                    · have hbd := (hψ.bounds_of_ne_top ENNReal.zero_ne_top (not_le.mp h1)).2
                      simp only [ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hbd
                      exact hbd.trans (le_max_right _ _)
                  have hinv_ge : M_ψ⁻¹ ≤ (ψ ‖x - y‖)⁻¹ :=
                    (inv_le_inv₀ hM_ψ (hψ.pos_of_pos hpos)).mpr hψ_le
                  rw [mul_comm (‖x - y‖ ^ _)]
                  exact mul_le_mul hinv_ge hpow_ge (Real.rpow_nonneg hR.le _)
                    (inv_nonneg.mpr (hψ.pos_of_pos hpos).le)
              have hJ_ge : 1 ≤ K_R * stableLikeJumpKernel β α ψ κ x y := by
                have h1 := (stableLikeJumpKernel_bounds hψ.hasTemperingProfile hκ x y).1
                have h2 : L₃⁻¹ * (M_ψ⁻¹ * R ^ (-(d : ℝ) - α)) ≤
                    stableLikeJumpKernel β α ψ κ x y :=
                  (mul_le_mul_of_nonneg_left hrad_ge (inv_nonneg.mpr hL₃.le)).trans h1
                have h3 := mul_le_mul_of_nonneg_left h2 hKR.le
                refine le_trans ?_ h3
                have hneg : -(d : ℝ) - α = -((d : ℝ) + α) := by ring
                rw [hneg, Real.rpow_neg hR.le]
                dsimp only [K_R]
                have hpow_ne : R ^ ((d : ℝ) + α) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
                field_simp [hL₃.ne', hM_ψ.ne', hpow_ne]
                exact le_rfl
              calc (u x - u y) ^ 2 = (u x - u y) ^ 2 * 1 := (mul_one _).symm
                _ ≤ (u x - u y) ^ 2 * (K_R * stableLikeJumpKernel β α ψ κ x y) :=
                    mul_le_mul_of_nonneg_left hJ_ge (sq_nonneg _)
                _ = K_R * ((u x - u y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) := by ring
          · rw [Set.indicator_of_notMem hyB]
            exact mul_nonneg hKR.le (mul_nonneg (sq_nonneg _)
              (stableLikeJumpKernel_nonneg hψ.hasTemperingProfile
                hκ.hasEllipticHolderJumpCoeff x y))
        refine hle.trans_eq ?_
        rw [← integral_prod _ (huJ_int.const_mul K_R), integral_const_mul, hE_eq]
      have hfactor : (volume.real B)⁻¹ * K_R = C_small * stableLikeScale β α R := by
        dsimp only [K_R, C_small]
        rw [hV_eq, hΦ_eq, ← Real.rpow_natCast R d, Real.rpow_add hR]
        have hRd : R ^ (d : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
        field_simp [hRd, hω.ne']
      calc (volume.real B)⁻¹ * ∫ z in B, ∫ x, (u x - u (x + z)) ^ 2
          ≤ (volume.real B)⁻¹ * (K_R * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u) :=
            mul_le_mul_of_nonneg_left hdbl (inv_nonneg.mpr hV_pos.le)
        _ = C_small * (stableLikeScale β α R *
              nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u) := by
            rw [← mul_assoc, hfactor, mul_assoc]
        _ ≤ max C_small C_big * (stableLikeScale β α R *
              nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _)
              (mul_nonneg (stableLikeScale_nonneg β α R)
                (nonlocalEuclideanDirichletForm_self_nonneg hψ.hasTemperingProfile
                  hκ.hasEllipticHolderJumpCoeff Set.univ u))
    · push Not at hcase
      obtain ⟨hR1, hβ₀⟩ := hcase
      have hΦ_eq : stableLikeScale β α R = R ^ 2 := by
        rw [stableLikeScale_of_one_lt β α hR1,
          stableLikeAsymptoticScale_of_ne_zero_of_pos hβ₀ α hR, Real.rpow_two]
      let m : ℕ := Nat.ceil (2 * R)
      have hm_ge : 2 * R ≤ (m : ℝ) := Nat.le_ceil _
      have hm_pos : 0 < m := by
        have : (0 : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this
      have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hm_le : (m : ℝ) ≤ 3 * R := by
        have hlt : (m : ℝ) < 2 * R + 1 := Nat.ceil_lt_add_one (by positivity)
        linarith
      have hpt_z : ∀ z ∈ B, ∫ x, (u x - u (x + z)) ^ 2 ≤
          C_big * (R ^ 2 * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u) := fun z hz ↦ by
        simp only [B, Metric.mem_ball, dist_zero_right] at hz
        let v : EuclideanSpace ℝ (Fin d) := (m : ℝ)⁻¹ • z
        have hv_norm : ‖v‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_real_pos.le),
            inv_mul_le_iff₀ hm_real_pos]
          linarith
        have hv_sum : (m : ℝ) • v = z := by
          dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hm_real_pos.ne', one_smul]
        have hslice : ∀ w : EuclideanSpace ℝ (Fin d), Integrable (fun x ↦ (u x - u (x + w)) ^ 2)
            volume := fun w ↦
          ((hu2_int.add (hu2_int.comp_add_right w)).const_mul 2).mono'
            (((hu_dom.1.sub (hu_dom.1.comp (measurable_id.add measurable_const))).pow_const
              2).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
              nlinarith [sq_nonneg (u x + u (x + w))])
        have hpt_x : ∀ x, (u x - u (x + z)) ^ 2 ≤
            (m : ℝ) * ∑ k ∈ Finset.range m,
              (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2 := fun x ↦ by
          have htelesc : u x - u (x + z) =
              ∑ k ∈ Finset.range m,
                (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) := by
            have h1 := Finset.sum_range_sub' (fun k : ℕ ↦ u (x + (k : ℝ) • v)) m
            simp only [Nat.cast_zero, zero_smul, add_zero, hv_sum] at h1
            exact h1.symm
          rw [htelesc]
          have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range m)
            (f := fun k : ℕ ↦ u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v))
          simpa only [Finset.card_range] using hcs
        have hstep_int : ∀ k : ℕ, Integrable (fun x ↦
            (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2) volume := fun k ↦ by
          have heq : (fun x ↦ (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2) =
              fun x ↦ (u (x + (k : ℝ) • v) - u ((x + (k : ℝ) • v) + v)) ^ 2 := by
            ext x; congr 3; push_cast; rw [add_smul, one_smul, add_assoc]
          rw [heq]; exact (hslice v).comp_add_right ((k : ℝ) • v)
        have hstep_eq : ∀ k : ℕ, ∫ x,
            (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2 =
            ∫ x, (u x - u (x + v)) ^ 2 := fun k ↦ by
          have heq : (fun x ↦ (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2) =
              fun x ↦ (u (x + (k : ℝ) • v) - u ((x + (k : ℝ) • v) + v)) ^ 2 := by
            ext x; congr 3; push_cast; rw [add_smul, one_smul, add_assoc]
          rw [heq, integral_add_right_eq_self (μ := volume)
            (fun y ↦ (u y - u (y + v)) ^ 2) ((k : ℝ) • v)]
        have hsum_int : Integrable (fun x ↦ (m : ℝ) * ∑ k ∈ Finset.range m,
            (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2) volume :=
          (integrable_finsetSum _ fun k _ ↦ hstep_int k).const_mul (m : ℝ)
        have hm2_le : (m : ℝ) ^ 2 ≤ 9 * R ^ 2 := by nlinarith
        have hstep_le := integral_translate_sub_sq_le_of_norm_le_half hα₀
          hψ.hasTemperingProfile hκ hu_l2 hu_dom hv_norm
        calc ∫ x, (u x - u (x + z)) ^ 2
            ≤ ∫ x, (m : ℝ) * ∑ k ∈ Finset.range m,
                (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2 :=
              integral_mono (hslice z) hsum_int hpt_x
          _ = (m : ℝ) * ∑ k ∈ Finset.range m,
                ∫ x, (u (x + (k : ℝ) • v) - u (x + ((k + 1 : ℕ) : ℝ) • v)) ^ 2 := by
              rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hstep_int k]
          _ = (m : ℝ) ^ 2 * ∫ x, (u x - u (x + v)) ^ 2 := by
              simp_rw [hstep_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ (9 * R ^ 2) * (4 * L₃ /
                volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) *
                nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u) :=
              mul_le_mul hm2_le hstep_le (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
          _ = C_big * (R ^ 2 * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u) := by
              dsimp only [C_big]; ring
      have havg_z := setIntegral_mono_on hprod_sq.integral_prod_right
        (integrableOn_const hB_fin.ne) Metric.isOpen_ball.measurableSet hpt_z
      rw [setIntegral_const, smul_eq_mul] at havg_z
      calc (volume.real B)⁻¹ * ∫ z in B, ∫ x, (u x - u (x + z)) ^ 2
          ≤ (volume.real B)⁻¹ * (volume.real B * (C_big * (R ^ 2 *
              nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u))) :=
            mul_le_mul_of_nonneg_left havg_z (inv_nonneg.mpr hV_pos.le)
        _ = C_big * (stableLikeScale β α R *
              nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u) := by
            rw [inv_mul_cancel_left₀ hV_pos.ne', hΦ_eq]
        _ ≤ max C_small C_big * (stableLikeScale β α R *
              nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (mul_nonneg (stableLikeScale_nonneg β α R)
                (nonlocalEuclideanDirichletForm_self_nonneg hψ.hasTemperingProfile
                  hκ.hasEllipticHolderJumpCoeff Set.univ u))
  have hVB_inv : (volume.real B)⁻¹ = C_l1 * R ^ (-(d : ℝ)) := by
    rw [hV_eq, mul_inv, Real.rpow_neg hR.le, Real.rpow_natCast]; dsimp only [C_l1]; ring
  have hA2_final : ∫ x, A x ^ 2 ≤ C_l1 * (R ^ (-(d : ℝ)) * (∫ y, |u y|) ^ 2) := by
    refine hA2_le.trans_eq ?_; rw [hVB_inv]; ring
  have hsplit_u : ∫ x, u x ^ 2 ≤ 2 * (∫ x, (u x - A x) ^ 2) + 2 * (∫ x, A x ^ 2) := by
    calc ∫ x, u x ^ 2
        ≤ ∫ x, (2 * (u x - A x) ^ 2 + 2 * A x ^ 2) :=
          integral_mono hu2_int ((huA_int.const_mul 2).add (hA2_int.const_mul 2)) fun x ↦ by
            nlinarith [sq_nonneg (u x - 2 * A x)]
      _ = 2 * (∫ x, (u x - A x) ^ 2) + 2 * (∫ x, A x ^ 2) := by
          rw [integral_add (huA_int.const_mul 2) (hA2_int.const_mul 2),
            integral_const_mul, integral_const_mul]
  have hE_nn : 0 ≤ stableLikeScale β α R * nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u :=
    mul_nonneg (stableLikeScale_nonneg β α R)
      (nonlocalEuclideanDirichletForm_self_nonneg hψ.hasTemperingProfile
        hκ.hasEllipticHolderJumpCoeff Set.univ u)
  have hL1_nn : 0 ≤ R ^ (-(d : ℝ)) * (∫ y, |u y|) ^ 2 :=
    mul_nonneg (Real.rpow_nonneg hR.le _) (sq_nonneg _)
  have h1 := huA_le.trans hmain_diff
  have h2 : max C_small C_big * (stableLikeScale β α R *
      nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u) ≤
      max (max C_small C_big) C_l1 * (stableLikeScale β α R *
        nonlocalEuclideanDirichletForm β α ψ κ Set.univ u u) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hE_nn
  have h3 : C_l1 * (R ^ (-(d : ℝ)) * (∫ y, |u y|) ^ 2) ≤
      max (max C_small C_big) C_l1 * (R ^ (-(d : ℝ)) * (∫ y, |u y|) ^ 2) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hL1_nn
  dsimp only [C_N]
  rw [mul_add, mul_assoc, mul_assoc]
  linarith [hsplit_u, h1, h2, hA2_final, h3]

end EuclideanNash

end ProbabilityTheory
