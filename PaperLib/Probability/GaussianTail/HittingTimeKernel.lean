module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Brownian Hitting-Time (Lévy) Kernel: Monotonicity, Integrability, and Riemann Sums

This module defines the Brownian first-passage density kernel
$f(b, x) = b (1 - x)^{-1/2} x^{-3/2} \exp\bigl(-\frac{b^2}{2}(\frac{1}{x} - 1)\bigr)$ on
$(0, 1)$, proves its positivity, monotonicity on $(0, 1)$ for $b \ge 1$ paired with a
counterexample at $b = 1 / 2$, integrability and exact integral $\sqrt{2\pi}$ for $b > 0$,
uniform left Riemann sum upper bounds for $b \ge 1$, and Riemann sum convergence to $\sqrt{2\pi}$
for every $b > 0$.

## Main declarations

- `ProbabilityTheory.hittingTimeKernel`, `ProbabilityTheory.hittingTimeKernel_def`,
  `ProbabilityTheory.hittingTimeKernel_apply`, `ProbabilityTheory.hittingTimeKernel_zero_left`,
  `ProbabilityTheory.hittingTimeKernel_zero_right`,
  `ProbabilityTheory.hittingTimeKernel_one_right`, `ProbabilityTheory.hittingTimeKernel_nonneg`,
  `ProbabilityTheory.hittingTimeKernel_pos`: definition, `@[simp]` boundary vanishings,
  nonnegativity on $[0, 1]$, and positivity on $(0, 1)$.
- `ProbabilityTheory.strictMonoOn_hittingTimeKernel`,
  `ProbabilityTheory.monotoneOn_hittingTimeKernel`,
  `ProbabilityTheory.not_monotoneOn_hittingTimeKernel_half`: strict monotonicity and monotonicity
  on $(0, 1)$ for $b \ge 1$, plus threshold sharpness at $b = 1 / 2$.
- `ProbabilityTheory.integrableOn_Ioo_hittingTimeKernel`,
  `ProbabilityTheory.setIntegral_Ioo_hittingTimeKernel`: Lebesgue integrability on $(0, 1)$ and
  exact integral $\int_{(0, 1)} f(b, x)\,\mathrm{d}x = \sqrt{2\pi}$ for $b > 0$.
- `ProbabilityTheory.sum_hittingTimeKernel_div_le`,
  `ProbabilityTheory.tendsto_sum_hittingTimeKernel_div`: uniform left Riemann sum upper bound for
  $b \ge 1$ and convergence to $\sqrt{2\pi}$ for all $b > 0$.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace ProbabilityTheory

/-- First-passage (Lévy) density kernel on $(0, 1)$ for Brownian motion hitting level $b$:
$f(b, x) = b (1 - x)^{-1/2} x^{-3/2} \exp\bigl(-\frac{b^2}{2}(\frac{1}{x} - 1)\bigr)$. -/
def hittingTimeKernel (b x : ℝ) : ℝ :=
  b * (1 - x) ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) * Real.exp (-(b ^ 2 / 2) * (1 / x - 1))

/-- Defining function equality for `ProbabilityTheory.hittingTimeKernel`. -/
theorem hittingTimeKernel_def :
    hittingTimeKernel = fun b x : ℝ ↦
      b * (1 - x) ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(b ^ 2 / 2) * (1 / x - 1)) := by
  rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.hittingTimeKernel`. -/
theorem hittingTimeKernel_apply (b x : ℝ) :
    hittingTimeKernel b x =
      b * (1 - x) ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(b ^ 2 / 2) * (1 / x - 1)) := by
  rfl

/-- `ProbabilityTheory.hittingTimeKernel` vanishes when the barrier $b$ is $0$. -/
@[simp, grind =]
theorem hittingTimeKernel_zero_left (x : ℝ) : hittingTimeKernel 0 x = 0 := by
  simp [hittingTimeKernel_apply]

/-- `ProbabilityTheory.hittingTimeKernel` vanishes at $x = 0$. -/
@[simp, grind =]
theorem hittingTimeKernel_zero_right (b : ℝ) : hittingTimeKernel b 0 = 0 := by
  rw [hittingTimeKernel_apply, Real.zero_rpow (by norm_num)]
  ring

/-- `ProbabilityTheory.hittingTimeKernel` vanishes at $x = 1$. -/
@[simp, grind =]
theorem hittingTimeKernel_one_right (b : ℝ) : hittingTimeKernel b 1 = 0 := by
  rw [hittingTimeKernel_apply, sub_self, Real.zero_rpow (by norm_num)]
  ring

/-- Nonnegativity of `ProbabilityTheory.hittingTimeKernel` for $b \ge 0$ and $x \in [0, 1]$. -/
theorem hittingTimeKernel_nonneg {b x : ℝ} (hb : 0 ≤ b) (hx : x ∈ Set.Icc 0 1) :
    0 ≤ hittingTimeKernel b x := by
  rw [hittingTimeKernel_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg hb (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _))
    (Real.rpow_nonneg hx.1 _)) (Real.exp_nonneg _)

/-- Strict positivity of `ProbabilityTheory.hittingTimeKernel` for $b > 0$ and $x \in (0, 1)$. -/
theorem hittingTimeKernel_pos {b x : ℝ} (hb : 0 < b) (hx : x ∈ Set.Ioo 0 1) :
    0 < hittingTimeKernel b x := by
  rw [hittingTimeKernel_apply]
  exact mul_pos (mul_pos (mul_pos hb (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _))
    (Real.rpow_pos_of_pos hx.1 _)) (Real.exp_pos _)

private lemma hasDerivAt_hittingTimeKernel {b x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (hittingTimeKernel b)
      (hittingTimeKernel b x * (4 * x ^ 2 - (b ^ 2 + 3) * x + b ^ 2) /
        (2 * (1 - x) * x ^ 2)) x := by
  rw [hittingTimeKernel_def]
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have h1 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (-(1 / 2 : ℝ)))
      ((1 / 2 : ℝ) * (1 - x) ^ (-(1 / 2 : ℝ)) * (1 - x)⁻¹) x := by
    have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hx1.ne')).comp x
      ((hasDerivAt_id' x).const_sub 1)
    refine hd.congr_deriv ?_
    rw [Real.rpow_sub hx1, Real.rpow_one]
    ring
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (-(3 / 2 : ℝ)))
      (-(3 / 2 : ℝ) * x ^ (-(3 / 2 : ℝ)) * x⁻¹) x := by
    have hd := Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hx0.ne')
    refine hd.congr_deriv ?_
    rw [Real.rpow_sub hx0, Real.rpow_one]
    ring
  have h3 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(b ^ 2 / 2) * (1 / u - 1)))
      ((b ^ 2 / 2 / x ^ 2) * Real.exp (-(b ^ 2 / 2) * (1 / x - 1))) x := by
    have hinv : HasDerivAt (fun u : ℝ ↦ -(b ^ 2 / 2) * (1 / u - 1)) (b ^ 2 / 2 / x ^ 2) x := by
      have hi := ((hasDerivAt_inv hx0.ne').sub_const 1).const_mul (-(b ^ 2 / 2))
      simpa only [one_div] using hi.congr_deriv (by ring)
    exact hinv.exp.congr_deriv (by ring)
  refine (((h1.const_mul b).fun_mul h2).fun_mul h3).congr_deriv ?_
  dsimp only
  field_simp [hx0.ne', hx1.ne']
  ring

/-- For $b \ge 1$, the hitting-time kernel $x \mapsto f(b, x)$ is strictly increasing on
$(0, 1)$. -/
theorem strictMonoOn_hittingTimeKernel {b : ℝ} (hb : 1 ≤ b) :
    StrictMonoOn (hittingTimeKernel b) (Set.Ioo 0 1) := by
  have hb0 : 0 < b := by linarith
  have hcont : ContinuousOn (hittingTimeKernel b) (Set.Ioo 0 1) :=
    fun x hx ↦ (hasDerivAt_hittingTimeKernel hx).continuousAt.continuousWithinAt
  have hderiv_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ≠ 1 / 2 →
      0 < hittingTimeKernel b x * (4 * x ^ 2 - (b ^ 2 + 3) * x + b ^ 2) /
        (2 * (1 - x) * x ^ 2) := fun x hx hhalf ↦ by
    have hk_pos : 0 < hittingTimeKernel b x := hittingTimeKernel_pos hb0 hx
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hquad : 4 * x ^ 2 - (b ^ 2 + 3) * x + b ^ 2 =
        (b ^ 2 - 1) * (1 - x) + (2 * x - 1) ^ 2 := by ring
    have hsq : 0 < (2 * x - 1) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hhalf; linarith)
    have hb1 : 0 ≤ (b ^ 2 - 1) * (1 - x) := mul_nonneg (by nlinarith) h1x.le
    exact div_pos (mul_pos hk_pos (by linarith))
      (mul_pos (mul_pos two_pos h1x) (sq_pos_of_pos hx.1))
  have hleft : StrictMonoOn (hittingTimeKernel b) (Set.Ioc 0 (1 / 2)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 (1 / 2))
      (hcont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt (by norm_num)⟩)
      (fun x hx ↦ (hasDerivAt_hittingTimeKernel (by
        rw [interior_Ioc] at hx
        exact ⟨hx.1, hx.2.trans (by norm_num)⟩)).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ioc, Set.mem_Ioo] at hx
    exact hderiv_pos x ⟨hx.1, by linarith [hx.2]⟩ hx.2.ne
  have hright : StrictMonoOn (hittingTimeKernel b) (Set.Ico (1 / 2) 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico (1 / 2) 1)
      (hcont.mono fun x hx ↦ ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le hx.1, hx.2⟩)
      (fun x hx ↦ (hasDerivAt_hittingTimeKernel (by
        rw [interior_Ico] at hx
        exact ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hx.1, hx.2⟩)).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ico, Set.mem_Ioo] at hx
    exact hderiv_pos x ⟨by linarith [hx.1], hx.2⟩ hx.1.ne'
  have hhalf_l : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hhalf_r : (1 / 2 : ℝ) ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  intro x hx y hy hxy
  rcases le_or_gt y (1 / 2) with hyhalf | hhalfy
  · exact hleft ⟨hx.1, hxy.le.trans hyhalf⟩ ⟨hy.1, hyhalf⟩ hxy
  · rcases le_or_gt (1 / 2) x with hhalfx | hxhalf
    · exact hright ⟨hhalfx, hx.2⟩ ⟨hhalfy.le, hy.2⟩ hxy
    · exact (hleft ⟨hx.1, hxhalf.le⟩ hhalf_l hxhalf).trans
        (hright hhalf_r ⟨hhalfy.le, hy.2⟩ hhalfy)

/-- For $b \ge 1$, the hitting-time kernel $x \mapsto f(b, x)$ is monotone on $(0, 1)$. -/
theorem monotoneOn_hittingTimeKernel {b : ℝ} (hb : 1 ≤ b) :
    MonotoneOn (hittingTimeKernel b) (Set.Ioo 0 1) :=
  (strictMonoOn_hittingTimeKernel hb).monotoneOn

/-- Threshold sharpness of monotonicity for `ProbabilityTheory.hittingTimeKernel`: at $b = 1 / 2$,
the kernel fails to be monotone on $(0, 1)$ since $f(1 / 2, 3 / 4) < f(1 / 2, 1 / 2)$. -/
theorem not_monotoneOn_hittingTimeKernel_half :
    ¬ MonotoneOn (hittingTimeKernel (1 / 2)) (Set.Ioo 0 1) := by
  intro hmono
  have hle : hittingTimeKernel (1 / 2) (1 / 2) ≤ hittingTimeKernel (1 / 2) (3 / 4) :=
    hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have h12 : hittingTimeKernel (1 / 2) (1 / 2) = 2 * Real.exp (-1 / 8) := by
    rw [hittingTimeKernel_apply]
    have hpow1 : (1 - (1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) = 4 := by
      rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
        show -(1 / 2 : ℝ) + -(3 / 2) = -2 by norm_num, Real.rpow_neg (by norm_num)]
      norm_num
    calc (1 / 2 : ℝ) * (1 - 1 / 2) ^ (-(1 / 2 : ℝ)) * (1 / 2) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-((1 / 2) ^ 2 / 2) * (1 / (1 / 2) - 1))
        = (1 / 2 : ℝ) * ((1 - 1 / 2) ^ (-(1 / 2 : ℝ)) * (1 / 2) ^ (-(3 / 2 : ℝ))) *
            Real.exp (-1 / 8) := by
          rw [show -((1 / 2 : ℝ) ^ 2 / 2) * (1 / (1 / 2 : ℝ) - 1) = -1 / 8 by norm_num]; ring
      _ = 2 * Real.exp (-1 / 8) := by rw [hpow1]; ring
  have h34 : hittingTimeKernel (1 / 2) (3 / 4) =
      8 / (3 * Real.sqrt 3) * Real.exp (-1 / 24) := by
    rw [hittingTimeKernel_apply]
    have ha : (1 - (3 / 4 : ℝ)) ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [show (1 - (3 / 4 : ℝ)) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hb_val : (3 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) = 8 / (3 * Real.sqrt 3) := by
      rw [Real.rpow_neg (by norm_num), inv_eq_one_div, Real.div_rpow (by norm_num) (by norm_num),
        show (4 : ℝ) ^ (3 / 2 : ℝ) = 8 by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num,
        show (3 : ℝ) ^ (3 / 2 : ℝ) = 3 * Real.sqrt 3 by
          rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
            Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, Real.sqrt_eq_rpow]]
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)]
    rw [ha, hb_val, show -((1 / 2 : ℝ) ^ 2 / 2) * (1 / (3 / 4 : ℝ) - 1) = -1 / 24 by norm_num]
    ring
  have hexp_ratio : Real.exp (-1 / 24) ≤ (12 / 11) * Real.exp (-1 / 8) := by
    have hadd := Real.add_one_le_exp (-(1 / 12 : ℝ))
    have hmul : Real.exp (-(1 / 12 : ℝ)) * Real.exp (-1 / 24) = Real.exp (-1 / 8) := by
      rw [← Real.exp_add]; congr 1; norm_num
    have he_pos : 0 < Real.exp (-1 / 24 : ℝ) := Real.exp_pos _
    nlinarith
  have hs3 : (16 : ℝ) < 11 * Real.sqrt 3 := by
    have hsq : (16 : ℝ) ^ 2 < (11 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hlt : hittingTimeKernel (1 / 2) (3 / 4) < hittingTimeKernel (1 / 2) (1 / 2) := by
    rw [h12, h34]
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hcoef : 8 / (3 * Real.sqrt 3) * (12 / 11) < 2 := by
      rw [div_mul_div_comm, div_lt_iff₀ (by positivity)]; linarith
    have he8_pos : 0 < Real.exp (-1 / 8 : ℝ) := Real.exp_pos _
    calc 8 / (3 * Real.sqrt 3) * Real.exp (-1 / 24)
        ≤ 8 / (3 * Real.sqrt 3) * ((12 / 11) * Real.exp (-1 / 8)) :=
          mul_le_mul_of_nonneg_left hexp_ratio (by positivity)
      _ = (8 / (3 * Real.sqrt 3) * (12 / 11)) * Real.exp (-1 / 8) := by ring
      _ < 2 * Real.exp (-1 / 8) := mul_lt_mul_of_pos_right hcoef he8_pos
  linarith

private lemma hittingTimeKernel_subst_data (b : ℝ) :
    let φ : ℝ → ℝ := fun y ↦ (1 + y ^ 2)⁻¹
    (φ '' Set.Ioi 0 = Set.Ioo 0 1) ∧
    InjOn φ (Set.Ioi 0) ∧
    (∀ y ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (-(2 * y) / (1 + y ^ 2) ^ 2) (Set.Ioi 0) y) ∧
    (∀ y ∈ Set.Ioi (0 : ℝ),
      |-(2 * y) / (1 + y ^ 2) ^ 2| • hittingTimeKernel b (φ y) =
        2 * b * Real.exp (-(b ^ 2 / 2) * y ^ 2)) := by
  intro φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro x ⟨y, hy, rfl⟩
      have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
      exact ⟨inv_pos.mpr (by positivity), inv_lt_one_of_one_lt₀ (by linarith)⟩
    · intro x hx
      refine ⟨Real.sqrt (1 / x - 1), Real.sqrt_pos.mpr (sub_pos.mpr (one_lt_one_div hx.1 hx.2)), ?_⟩
      dsimp only [φ]
      rw [Real.sq_sqrt (sub_nonneg.mpr (one_lt_one_div hx.1 hx.2).le), one_div, add_sub_cancel,
        inv_inv]
  · intro y₁ hy₁ y₂ hy₂ heq
    have hsq : y₁ ^ 2 = y₂ ^ 2 := by linarith [inv_injective heq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | hneg
    · rfl
    · exfalso; linarith [Set.mem_Ioi.mp hy₁, Set.mem_Ioi.mp hy₂]
  · intro y _
    have hu : 1 + y ^ 2 ≠ 0 := by positivity
    exact ((((hasDerivAt_pow 2 y).const_add 1).inv hu).congr_deriv (by
      field_simp [hu]; ring)).hasDerivWithinAt
  · intro y hy
    have hy0 : 0 < y := hy
    set u : ℝ := 1 + y ^ 2
    have hu_pos : 0 < u := by positivity
    have h1u : 1 - u⁻¹ = y ^ 2 / u := by dsimp only [u]; field_simp [hu_pos.ne']; ring
    have ha : (1 - u⁻¹) ^ (-(1 / 2 : ℝ)) = u ^ (1 / 2 : ℝ) / y := by
      rw [h1u, Real.rpow_neg (by positivity), Real.div_rpow (sq_nonneg y) hu_pos.le, inv_div,
        ← Real.rpow_natCast y 2, ← Real.rpow_mul hy0.le, Nat.cast_ofNat,
        show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    have hb_pow : u⁻¹ ^ (-(3 / 2 : ℝ)) = u ^ (3 / 2 : ℝ) := by
      rw [Real.inv_rpow hu_pos.le, Real.rpow_neg hu_pos.le, inv_inv]
    have hpow_mul : u ^ (1 / 2 : ℝ) * u ^ (3 / 2 : ℝ) = u ^ 2 := by
      rw [← Real.rpow_add hu_pos, show (1 / 2 : ℝ) + 3 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have habs : |-(2 * y) / u ^ 2| = 2 * y / u ^ 2 := by
      rw [abs_div, abs_neg, abs_of_pos (mul_pos two_pos hy0), abs_of_pos (sq_pos_of_pos hu_pos)]
    have hexp_arg : 1 / u⁻¹ - 1 = y ^ 2 := by rw [one_div, inv_inv]; dsimp only [u]; ring
    rw [smul_eq_mul, habs, hittingTimeKernel_apply]
    change (2 * y / u ^ 2) * (b * (1 - u⁻¹) ^ (-(1 / 2 : ℝ)) * u⁻¹ ^ (-(3 / 2 : ℝ)) *
      Real.exp (-(b ^ 2 / 2) * (1 / u⁻¹ - 1))) = 2 * b * Real.exp (-(b ^ 2 / 2) * y ^ 2)
    rw [ha, hb_pow, hexp_arg, show (2 * y / u ^ 2) * (b * (u ^ (1 / 2 : ℝ) / y) * u ^ (3 / 2 : ℝ) *
        Real.exp (-(b ^ 2 / 2) * y ^ 2)) = (2 * (y / y) * (u ^ (1 / 2 : ℝ) * u ^ (3 / 2 : ℝ) /
        u ^ 2)) * b * Real.exp (-(b ^ 2 / 2) * y ^ 2) by ring, hpow_mul, div_self hy0.ne',
      div_self (pow_ne_zero 2 hu_pos.ne')]
    ring

/-- The hitting-time kernel $x \mapsto f(b, x)$ is Lebesgue integrable on $(0, 1)$ for every
$b \in \mathbb{R}$. -/
theorem integrableOn_Ioo_hittingTimeKernel (b : ℝ) :
    IntegrableOn (hittingTimeKernel b) (Set.Ioo 0 1) := by
  by_cases hb : b = 0
  · subst hb
    change IntegrableOn (fun x ↦ hittingTimeKernel 0 x) (Set.Ioo 0 1)
    simp_rw [hittingTimeKernel_zero_left]
    exact integrableOn_zero
  · obtain ⟨himg, hinj, hderiv, hform⟩ := hittingTimeKernel_subst_data b
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
    have hg : IntegrableOn (fun y ↦ 2 * b * Real.exp (-(b ^ 2 / 2) * y ^ 2)) (Set.Ioi 0) :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < b ^ 2 / 2)).integrableOn.const_mul (2 * b)
    exact IntegrableOn.congr_fun hg (fun y hy ↦ (hform y hy).symm) measurableSet_Ioi

/-- Exact normalization integral of the hitting-time kernel for every $b > 0$:
$\int_{(0, 1)} f(b, x)\,\mathrm{d}x = \sqrt{2\pi}$. -/
theorem setIntegral_Ioo_hittingTimeKernel {b : ℝ} (hb : 0 < b) :
    ∫ x in Set.Ioo 0 1, hittingTimeKernel b x = Real.sqrt (2 * Real.pi) := by
  obtain ⟨himg, hinj, hderiv, hform⟩ := hittingTimeKernel_subst_data b
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hcongr : ∫ y in Set.Ioi (0 : ℝ),
      |-(2 * y) / (1 + y ^ 2) ^ 2| • hittingTimeKernel b ((1 + y ^ 2)⁻¹) =
      ∫ y in Set.Ioi (0 : ℝ), 2 * b * Real.exp (-(b ^ 2 / 2) * y ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ hform y hy
  rw [hcongr, integral_const_mul, integral_gaussian_Ioi (b ^ 2 / 2),
    div_div_eq_mul_div, mul_comm Real.pi 2, Real.sqrt_div (by positivity), Real.sqrt_sq hb.le]
  field_simp [hb.ne']

private lemma pairwiseDisjoint_Ioo_div (n : ℕ) (hn : 0 < n) (a b : ℕ) :
    Set.Pairwise (↑(Finset.Ico a b) : Set ℕ) fun i j ↦
      Disjoint (Set.Ioo ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n))
        (Set.Ioo ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n)) := by
  intro j₁ hj₁ j₂ hj₂ hne
  wlog hlt : j₁ < j₂
  · exact (this n hn a b hj₂ hj₁ hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ not_lt.mpr (hx₁.2.le.trans ?_) hx₂.1
  exact div_le_div_of_nonneg_right (by exact_mod_cast hlt) (Nat.cast_nonneg n)

private lemma real_volume_Ioo_div (j n : ℕ) (hn : 0 < n) :
    volume.real (Set.Ioo ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n)) = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : (j : ℝ) / n ≤ ((j + 1 : ℕ) : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hn_pos.le
  rw [Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
  push_cast; ring

/-- Uniform left Riemann sum upper bound for `ProbabilityTheory.hittingTimeKernel`: for every
$b \ge 1$ and $n \in \mathbb{N}$, $\sum_{j=1}^{n-1} \frac{1}{n} f(b, j/n) \le \sqrt{2\pi}$. -/
theorem sum_hittingTimeKernel_div_le {b : ℝ} (hb : 1 ≤ b) (n : ℕ) :
    ∑ j ∈ Finset.Ico 1 n, (1 / (n : ℝ)) * hittingTimeKernel b ((j : ℝ) / n) ≤
      Real.sqrt (2 * Real.pi) := by
  by_cases hn : n ≤ 1
  · rw [Finset.Ico_eq_empty_of_le hn, Finset.sum_empty]; positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let s : ℕ → Set ℝ := fun j ↦ Set.Ioo ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n)
  have hsub : ∀ j ∈ Finset.Ico 1 n, s j ⊆ Set.Ioo 0 1 := fun j hj x hx ↦ by
    rw [Finset.mem_Ico] at hj
    exact ⟨(div_pos (Nat.cast_pos.mpr hj.1) hn_pos).trans hx.1,
      hx.2.trans_le ((div_le_one hn_pos).mpr (by exact_mod_cast hj.2))⟩
  have hmono := monotoneOn_hittingTimeKernel hb
  have hint := integrableOn_Ioo_hittingTimeKernel b
  have hterm : ∀ j ∈ Finset.Ico 1 n,
      (1 / (n : ℝ)) * hittingTimeKernel b ((j : ℝ) / n) ≤
        ∫ x in s j, hittingTimeKernel b x := fun j hj ↦ by
    have hj' := Finset.mem_Ico.mp hj
    have hj_mem : (j : ℝ) / n ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos (Nat.cast_pos.mpr hj'.1) hn_pos, (div_lt_one hn_pos).mpr (by exact_mod_cast hj'.2)⟩
    rw [← show ∫ _ in s j, hittingTimeKernel b ((j : ℝ) / n) =
        (1 / (n : ℝ)) * hittingTimeKernel b ((j : ℝ) / n) by
      rw [setIntegral_const, smul_eq_mul, real_volume_Ioo_div j n (by omega)]]
    refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; simp))
      (hint.mono_set (hsub j hj)) measurableSet_Ioo fun x hx ↦ hmono hj_mem (hsub j hj hx) hx.1.le
  calc ∑ j ∈ Finset.Ico 1 n, (1 / (n : ℝ)) * hittingTimeKernel b ((j : ℝ) / n)
      ≤ ∑ j ∈ Finset.Ico 1 n, ∫ x in s j, hittingTimeKernel b x := Finset.sum_le_sum hterm
    _ = ∫ x in ⋃ j ∈ Finset.Ico 1 n, s j, hittingTimeKernel b x :=
        (integral_biUnion_finset (Finset.Ico 1 n) (fun _ _ ↦ measurableSet_Ioo)
          (pairwiseDisjoint_Ioo_div n (by omega) 1 n) fun j hj ↦ hint.mono_set (hsub j hj)).symm
    _ ≤ ∫ x in Set.Ioo 0 1, hittingTimeKernel b x :=
        setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioo
          fun x hx ↦ hittingTimeKernel_nonneg (by linarith) ⟨hx.1.le, hx.2.le⟩)
          (Eventually.of_forall (Set.iUnion₂_subset hsub))
    _ = Real.sqrt (2 * Real.pi) := setIntegral_Ioo_hittingTimeKernel (by linarith)

private lemma tendsto_hittingTimeKernel_nhdsGT_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (hittingTimeKernel b) (𝓝[>] 0) (𝓝 0) := by
  have hb2 : 0 < b ^ 2 / 2 := by positivity
  have hmaj : Tendsto (fun x : ℝ ↦ b * Real.sqrt 2 * Real.exp (b ^ 2 / 2) *
      (48 / (b ^ 2) ^ 3) * x ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have hp : Tendsto (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuousAt_rpow_const (0 : ℝ) (3 / 2 : ℝ)
        (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.mul hp
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    exact hittingTimeKernel_nonneg hb.le ⟨hx.1.le, by linarith [hx.2]⟩
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    have hx0 : 0 < x := hx.1
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have hsub : (1 - x) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 := by
      have hinv : (1 - x)⁻¹ ≤ 2 := (inv_le_comm₀ h1x_pos two_pos).mpr (by linarith [hx.2])
      rw [Real.rpow_neg h1x_pos.le, Real.sqrt_eq_rpow, ← Real.inv_rpow h1x_pos.le]
      exact Real.rpow_le_rpow (inv_nonneg.mpr h1x_pos.le) hinv (by norm_num)
    have hpow_exp : Real.exp (-(b ^ 2 / 2) * (1 / x)) ≤ 48 / (b ^ 2) ^ 3 * x ^ 3 := by
      set t : ℝ := b ^ 2 / 2 * (1 / x)
      have ht : 0 < t := by positivity
      have hle : t ^ 3 / 6 ≤ Real.exp t := by
        simpa [Nat.factorial] using Real.pow_div_factorial_le_exp t ht.le 3
      rw [show -(b ^ 2 / 2) * (1 / x) = -t by dsimp only [t]; ring, Real.exp_neg,
        inv_le_comm₀ (Real.exp_pos t) (by positivity)]
      have h6 : (48 / (b ^ 2) ^ 3 * x ^ 3)⁻¹ = t ^ 3 / 6 := by
        dsimp only [t]; field_simp [hb.ne', hx0.ne']; ring
      rwa [h6]
    have hrpow : x ^ (-(3 / 2 : ℝ)) * x ^ 3 = x ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_add hx0]; congr 1; norm_num
    rw [hittingTimeKernel_apply, show -(b ^ 2 / 2) * (1 / x - 1) =
      b ^ 2 / 2 + -(b ^ 2 / 2) * (1 / x) by ring, Real.exp_add]
    calc b * (1 - x) ^ (-(1 / 2 : ℝ)) * x ^ (-(3 / 2 : ℝ)) *
          (Real.exp (b ^ 2 / 2) * Real.exp (-(b ^ 2 / 2) * (1 / x)))
        ≤ b * Real.sqrt 2 * x ^ (-(3 / 2 : ℝ)) *
            (Real.exp (b ^ 2 / 2) * (48 / (b ^ 2) ^ 3 * x ^ 3)) := by gcongr
      _ = b * Real.sqrt 2 * Real.exp (b ^ 2 / 2) * (48 / (b ^ 2) ^ 3) *
            (x ^ (-(3 / 2 : ℝ)) * x ^ 3) := by ring
      _ = b * Real.sqrt 2 * Real.exp (b ^ 2 / 2) * (48 / (b ^ 2) ^ 3) * x ^ (3 / 2 : ℝ) := by
          rw [hrpow]

private lemma hittingTimeKernel_monotoneOn_tail {b : ℝ} (hb : 0 < b) :
    MonotoneOn (hittingTimeKernel b) (Set.Ico (3 / 4) 1) := by
  have hcont : ContinuousOn (hittingTimeKernel b) (Set.Ico (3 / 4) 1) := fun x hx ↦
    (hasDerivAt_hittingTimeKernel ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico (3 / 4) 1) hcont
    (fun x hx ↦ (hasDerivAt_hittingTimeKernel (by
      rw [interior_Ico] at hx; exact ⟨by linarith [hx.1], hx.2⟩)).hasDerivWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ico, Set.mem_Ioo] at hx
  have hk := (hittingTimeKernel_pos hb ⟨by linarith [hx.1], hx.2⟩).le
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hquad : 0 ≤ 4 * x ^ 2 - (b ^ 2 + 3) * x + b ^ 2 := by
    rw [show 4 * x ^ 2 - (b ^ 2 + 3) * x + b ^ 2 = b ^ 2 * (1 - x) + x * (4 * x - 3) by ring]
    exact add_nonneg (mul_nonneg (sq_nonneg b) h1x.le)
      (mul_nonneg (by linarith [hx.1]) (by linarith [hx.1]))
  exact div_nonneg (mul_nonneg hk hquad) (by positivity)

private lemma hittingTimeKernel_continuousOn_Ico {b : ℝ} (hb : 0 < b) :
    ContinuousOn (hittingTimeKernel b) (Set.Ico 0 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [ContinuousWithinAt, hittingTimeKernel_zero_right]
    have hnhds : 𝓝[Set.Ico (0 : ℝ) 1] 0 ≤ 𝓝[>] 0 ⊔ pure 0 := by
      intro s ⟨hs1, hs0⟩
      obtain ⟨u, huo, h0u, hus⟩ := mem_nhdsWithin.mp hs1
      refine mem_nhdsWithin.mpr ⟨u, huo, h0u, fun y ⟨hyu, hy_ico⟩ ↦ ?_⟩
      exact (eq_or_lt_of_le hy_ico.1).elim (fun h ↦ h ▸ hs0) (fun h ↦ hus ⟨hyu, h⟩)
    refine (tendsto_sup.mpr ⟨tendsto_hittingTimeKernel_nhdsGT_zero hb, ?_⟩).mono_left hnhds
    intro s hs
    exact mem_pure.mpr (by rw [hittingTimeKernel_zero_right]; exact mem_of_mem_nhds hs)
  · exact (hasDerivAt_hittingTimeKernel ⟨hx0, hx.2⟩).continuousAt.continuousWithinAt

private lemma hittingTimeKernel_tail_tendsto_zero (b : ℝ) :
    Tendsto (fun k : ℕ ↦ ∫ x in Set.Ico (1 - 1 / ((k : ℝ) + 5)) 1, hittingTimeKernel b x)
      atTop (𝓝 0) := by
  have hint := integrableOn_Ioo_hittingTimeKernel b
  have hfront : Tendsto (fun k : ℕ ↦
      ∫ x in Set.Ioo 0 (1 - 1 / ((k : ℝ) + 5)), hittingTimeKernel b x)
      atTop (𝓝 (∫ x in Set.Ioo 0 1, hittingTimeKernel b x)) := by
    have hm : Tendsto (fun k : ℕ ↦ ∫ x in Set.Ioo 0 1,
        Set.indicator (Set.Ioo 0 (1 - 1 / ((k : ℝ) + 5))) (hittingTimeKernel b) x)
        atTop (𝓝 (∫ x in Set.Ioo 0 1, hittingTimeKernel b x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ |hittingTimeKernel b x|)
        (fun k ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioo)
        hint.norm
        (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun x _ ↦
          by simpa only [Real.norm_eq_abs] using
            norm_indicator_le_norm_self (hittingTimeKernel b) x) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.2)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
      have hk' : 1 / ((k : ℝ) + 5) < 1 - x :=
        (one_div_le_one_div_of_le (by positivity) (by
          have : (K : ℝ) ≤ k := by exact_mod_cast hk
          linarith)).trans_lt hK
      have hmem : x ∈ Set.Ioo 0 (1 - 1 / ((k : ℝ) + 5)) := ⟨hx.1, by linarith⟩
      exact (Set.indicator_of_mem hmem (hittingTimeKernel b)).symm
    refine hm.congr fun k ↦ ?_
    rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr
      (Set.Ioo_subset_Ioo_right (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 5) by positivity]))]
  have hsplit : ∀ k : ℕ, (∫ x in Set.Ioo 0 (1 - 1 / ((k : ℝ) + 5)), hittingTimeKernel b x) +
      (∫ x in Set.Ico (1 - 1 / ((k : ℝ) + 5)) 1, hittingTimeKernel b x) =
      ∫ x in Set.Ioo 0 1, hittingTimeKernel b x := fun k ↦ by
    have hc0 : 0 < 1 - 1 / ((k : ℝ) + 5) := by
      have h5 : 1 / ((k : ℝ) + 5) ≤ 1 / 5 :=
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) (by linarith)
      linarith
    have hc1 : 1 - 1 / ((k : ℝ) + 5) < 1 := by
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 5) by positivity]
    have hu : Set.Ioo 0 (1 - 1 / ((k : ℝ) + 5)) ∪ Set.Ico (1 - 1 / ((k : ℝ) + 5)) 1 =
        Set.Ioo 0 1 := by
      ext x; constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hc1⟩
        · exact ⟨hc0.trans_le h1, h2⟩
      · intro hx; exact (lt_or_ge x _).elim (fun h ↦ Or.inl ⟨hx.1, h⟩) (fun h ↦ Or.inr ⟨h, hx.2⟩)
    rw [← hu]
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) (1 - 1 / ((k : ℝ) + 5)))
        (Set.Ico (1 - 1 / ((k : ℝ) + 5)) 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
    exact (setIntegral_union hdisj measurableSet_Ico
      (hint.mono_set (Set.Ioo_subset_Ioo_right hc1.le))
      (hint.mono_set fun _ hx ↦ ⟨hc0.trans_le hx.1, hx.2⟩)).symm
  have hres := (tendsto_const_nhds (x := ∫ x in Set.Ioo 0 1, hittingTimeKernel b x)).sub hfront
  rw [sub_self] at hres
  exact hres.congr fun k ↦ by linarith [hsplit k]

private lemma hittingTimeKernel_riemann_front_diff_lt {b c' δ M ε : ℝ} (hb : 0 < b)
    (hδ : 0 < δ) (hM : ∀ x ∈ Set.Icc 0 c', hittingTimeKernel b x ≤ M)
    (hδ_unif : ∀ x ∈ Set.Icc 0 c', ∀ y ∈ Set.Icc 0 c', dist x y < δ →
      dist (hittingTimeKernel b x) (hittingTimeKernel b y) < ε / 4)
    {n m : ℕ} (hn_pos : (0 : ℝ) < n) (hm0 : 0 < m) (hm_le_n : m ≤ n)
    (ha_lt : (m : ℝ) / n < c') (hn_δ : 1 / (n : ℝ) < δ) (hn_M : (1 / (n : ℝ)) * max M 1 < ε / 4) :
    |∑ j ∈ Finset.Ico 1 m, (1 / (n : ℝ)) * hittingTimeKernel b ((j : ℝ) / n) -
      ∫ x in Set.Ioo 0 ((m : ℝ) / n), hittingTimeKernel b x| < ε / 2 := by
  let f : ℝ → ℝ := hittingTimeKernel b
  have hint := integrableOn_Ioo_hittingTimeKernel b
  have hn_nat : 0 < n := Nat.cast_pos.mp hn_pos
  have ha_le_one : (m : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hm_le_n)
  let s : ℕ → Set ℝ := fun j ↦ Set.Ioo ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n)
  have hs_sub : ∀ j ∈ Finset.range m, s j ⊆ Set.Ioo 0 ((m : ℝ) / n) := fun j hj x hx ↦ by
    rw [Finset.mem_range] at hj
    exact ⟨(by positivity : (0 : ℝ) ≤ (j : ℝ) / n).trans_lt hx.1,
      hx.2.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hj) hn_pos.le)⟩
  have hunion : (⋃ j ∈ Finset.range m, s j) =ᵐ[volume] Set.Ioo 0 ((m : ℝ) / n) := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [Set.sdiff_eq_empty.mpr (Set.iUnion₂_subset hs_sub), measure_empty]
    · have hpts : Set.Ioo 0 ((m : ℝ) / n) \ (⋃ j ∈ Finset.range m, s j) ⊆
          (Finset.image (fun j : ℕ ↦ (j : ℝ) / n) (Finset.Ico 1 m) : Set ℝ) := by
        intro x ⟨hx, hnot⟩
        set k : ℕ := Nat.floor (x * n)
        have hkx : (k : ℝ) ≤ x * n := Nat.floor_le (mul_nonneg hx.1.le hn_pos.le)
        have hkm : k < m := by exact_mod_cast hkx.trans_lt ((lt_div_iff₀ hn_pos).mp hx.2)
        have hnot_mem : x ∉ s k := fun hmem ↦ hnot (Set.mem_biUnion (Finset.mem_range.mpr hkm) hmem)
        have hright : x < ((k + 1 : ℕ) : ℝ) / n := by
          rw [lt_div_iff₀ hn_pos]; push_cast; exact Nat.lt_floor_add_one (x * n)
        have hx_eq : x = (k : ℝ) / n := le_antisymm (not_lt.mp fun h ↦ hnot_mem ⟨h, hright⟩)
          ((div_le_iff₀ hn_pos).mpr hkx)
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0', Nat.cast_zero, zero_div] at hx_eq; linarith [hx.1]
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨k, Finset.mem_Ico.mpr ⟨hk1, hkm⟩, hx_eq.symm⟩)
      exact measure_mono_null hpts ((Finset.finite_toSet _).countable.measure_zero volume)
  have hint_m : ∫ x in Set.Ioo 0 ((m : ℝ) / n), f x =
      (∫ x in s 0, f x) + ∑ j ∈ Finset.Ico 1 m, ∫ x in s j, f x := by
    rw [← setIntegral_congr_set hunion, Finset.range_eq_Ico,
      integral_biUnion_finset (Finset.Ico 0 m) (fun _ _ ↦ measurableSet_Ioo)
        (pairwiseDisjoint_Ioo_div n hn_nat 0 m) fun j hj ↦ hint.mono_set
          ((hs_sub j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)).trans
            (Set.Ioo_subset_Ioo_right ha_le_one))]
    exact Finset.sum_eq_sum_Ico_succ_bot hm0 (fun j ↦ ∫ x in s j, f x)
  have hs0_bound : |∫ x in s 0, f x| < ε / 4 := by
    have hs0_nn : 0 ≤ ∫ x in s 0, f x := setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      hittingTimeKernel_nonneg hb.le ⟨(hs_sub 0 (Finset.mem_range.mpr hm0) hx).1.le,
        (hs_sub 0 (Finset.mem_range.mpr hm0) hx).2.le.trans ha_le_one⟩
    have h1n : (1 : ℝ) / n ≤ c' :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hm0 : (1 : ℝ) ≤ m) hn_pos.le).trans ha_lt.le
    have hs0_le : ∫ x in s 0, f x ≤ (1 / (n : ℝ)) * max M 1 := by
      calc ∫ x in s 0, f x ≤ ∫ _ in s 0, max M 1 := setIntegral_mono_on
            (hint.mono_set ((hs_sub 0 (Finset.mem_range.mpr hm0)).trans
              (Set.Ioo_subset_Ioo_right ha_le_one)))
            (integrableOn_const (by rw [Real.volume_Ioo]; simp)) measurableSet_Ioo fun x hx ↦
              (hM x ⟨by
                  have hx1 : (0 : ℝ) < x := by simpa only [s, Set.mem_Ioo, Nat.cast_zero, zero_div]
                    using hx.1
                  exact hx1.le,
                by
                  have hx2 : x < 1 / (n : ℝ) := by
                    simpa only [s, Set.mem_Ioo, zero_add, Nat.cast_one] using hx.2
                  exact hx2.le.trans h1n⟩).trans (le_max_left M 1)
        _ = (1 / (n : ℝ)) * max M 1 := by
            rw [setIntegral_const, smul_eq_mul, real_volume_Ioo_div 0 n hn_nat]
    rw [abs_of_nonneg hs0_nn]
    exact hs0_le.trans_lt hn_M
  have hmid : |∑ j ∈ Finset.Ico 1 m, (1 / (n : ℝ)) * f ((j : ℝ) / n) -
      ∑ j ∈ Finset.Ico 1 m, ∫ x in s j, f x| ≤ ((m - 1 : ℝ) / n) * (ε / 4) := by
    rw [← Finset.sum_sub_distrib]
    have hlen : ∀ j, volume.real (s j) = 1 / (n : ℝ) := fun j ↦ real_volume_Ioo_div j n hn_nat
    calc |∑ j ∈ Finset.Ico 1 m, ((1 / (n : ℝ)) * f ((j : ℝ) / n) - ∫ x in s j, f x)|
        ≤ ∑ j ∈ Finset.Ico 1 m, |(1 / (n : ℝ)) * f ((j : ℝ) / n) - ∫ x in s j, f x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.Ico 1 m, (1 / (n : ℝ)) * (ε / 4) := Finset.sum_le_sum fun j hj ↦ by
          have hj' := Finset.mem_Ico.mp hj
          have hconst : (1 / (n : ℝ)) * f ((j : ℝ) / n) = ∫ _ in s j, f ((j : ℝ) / n) := by
            rw [setIntegral_const, smul_eq_mul, hlen j]
          rw [hconst, ← integral_sub (integrableOn_const (by rw [Real.volume_Ioo]; simp))
            (hint.mono_set ((hs_sub j (Finset.mem_range.mpr hj'.2)).trans
              (Set.Ioo_subset_Ioo_right ha_le_one)))]
          calc |∫ x in s j, (f ((j : ℝ) / n) - f x)|
              ≤ ∫ x in s j, |f ((j : ℝ) / n) - f x| := by
                simpa only [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun x ↦ f ((j : ℝ) / n) - f x)
            _ ≤ ∫ _ in s j, (ε / 4) := setIntegral_mono_on
                ((integrableOn_const (by rw [Real.volume_Ioo]; simp)).sub
                  (hint.mono_set ((hs_sub j (Finset.mem_range.mpr hj'.2)).trans
                    (Set.Ioo_subset_Ioo_right ha_le_one)))).norm
                (integrableOn_const (by rw [Real.volume_Ioo]; simp)) measurableSet_Ioo fun x hx ↦ by
                  have hdist : dist ((j : ℝ) / n) x < δ := by
                    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.1), neg_sub]
                    have hx_ub := hx.2
                    rw [Nat.cast_add, Nat.cast_one, add_div] at hx_ub
                    linarith
                  simpa only [Real.dist_eq] using (hδ_unif ((j : ℝ) / n)
                    ⟨by positivity, (div_le_div_of_nonneg_right (by exact_mod_cast hj'.2.le)
                      hn_pos.le).trans ha_lt.le⟩
                    x ⟨(hs_sub j (Finset.mem_range.mpr hj'.2) hx).1.le,
                      (hs_sub j (Finset.mem_range.mpr hj'.2) hx).2.le.trans ha_lt.le⟩
                    hdist).le
            _ = (1 / (n : ℝ)) * (ε / 4) := by rw [setIntegral_const, smul_eq_mul, hlen j]
      _ = ((m - 1 : ℝ) / n) * (ε / 4) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm0, Nat.cast_one]; ring
  have hm1_le1 : ((m - 1 : ℝ) / n) ≤ 1 := by
    rw [div_le_one hn_pos]
    have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm_le_n
    linarith
  have hε4 : 0 < ε / 4 := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 c' :=
      ⟨le_rfl, (by positivity : (0 : ℝ) ≤ (m : ℝ) / n).trans ha_lt.le⟩
    exact dist_nonneg.trans_lt (hδ_unif 0 h0_mem 0 h0_mem (by simpa using hδ))
  rw [hint_m]
  calc |∑ j ∈ Finset.Ico 1 m, (1 / (n : ℝ)) * f ((j : ℝ) / n) -
        ((∫ x in s 0, f x) + ∑ j ∈ Finset.Ico 1 m, ∫ x in s j, f x)|
      = |(∑ j ∈ Finset.Ico 1 m, (1 / (n : ℝ)) * f ((j : ℝ) / n) -
          ∑ j ∈ Finset.Ico 1 m, ∫ x in s j, f x) - ∫ x in s 0, f x| := by ring_nf
    _ ≤ |∑ j ∈ Finset.Ico 1 m, (1 / (n : ℝ)) * f ((j : ℝ) / n) -
          ∑ j ∈ Finset.Ico 1 m, ∫ x in s j, f x| + |∫ x in s 0, f x| := abs_sub _ _
    _ < ((m - 1 : ℝ) / n) * (ε / 4) + ε / 4 := add_lt_add_of_le_of_lt hmid hs0_bound
    _ ≤ 1 * (ε / 4) + ε / 4 := by gcongr
    _ = ε / 2 := by ring

/-- Convergence of the left Riemann sums of `ProbabilityTheory.hittingTimeKernel` to
$\sqrt{2\pi}$ for every $b > 0$. -/
theorem tendsto_sum_hittingTimeKernel_div {b : ℝ} (hb : 0 < b) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ j ∈ Finset.Ico 1 n, (1 / (n : ℝ)) * hittingTimeKernel b ((j : ℝ) / n))
      Filter.atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  rw [← setIntegral_Ioo_hittingTimeKernel hb, Metric.tendsto_atTop]
  intro ε hε
  let f : ℝ → ℝ := hittingTimeKernel b
  have hint := integrableOn_Ioo_hittingTimeKernel b
  have hcont := hittingTimeKernel_continuousOn_Ico hb
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp (hittingTimeKernel_tail_tendsto_zero b)
    (ε / 4) (by positivity)
  set c : ℝ := 1 - 1 / ((k₀ : ℝ) + 5)
  have hc_mem : c ∈ Set.Ioo (3 / 4 : ℝ) 1 := by
    have h1 : 1 / ((k₀ : ℝ) + 5) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) (by linarith)
    have h2 : (0 : ℝ) < 1 / ((k₀ : ℝ) + 5) := by positivity
    exact ⟨by linarith, by linarith⟩
  have htail_lt : ∫ x in Set.Ico c 1, f x < ε / 4 := by
    have h := hk₀ k₀ le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Ico fun x hx ↦
      hittingTimeKernel_nonneg hb.le ⟨by linarith [hc_mem.1, hx.1], hx.2.le⟩)] at h
  set c' : ℝ := (c + 1) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith [hc_mem.2]
  have hc'_lt : c' < 1 := by dsimp only [c']; linarith [hc_mem.2]
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hcont.mono (Set.Icc_subset_Ico_right hc'_lt))
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hcont.mono (Set.Icc_subset_Ico_right hc'_lt)))
    (ε / 4) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hc'_gt)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (by positivity : 0 < (ε / 4) / (max M 1))
  refine ⟨max (max (N₀ + 1) (N₁ + 1)) (max (N₂ + 1) 4), fun n hn ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_inv_δ : 1 / (n : ℝ) < δ := (one_div_le_one_div_of_le (by positivity) (by
    exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn) :
      (N₀ : ℝ) + 1 ≤ n)).trans_lt hN₀
  have hn_inv_cc' : 1 / (n : ℝ) < c' - c := (one_div_le_one_div_of_le (by positivity) (by
    exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn) :
      (N₁ : ℝ) + 1 ≤ n)).trans_lt hN₁
  have hn_inv_M : (1 / (n : ℝ)) * max M 1 < ε / 4 := (lt_div_iff₀ (by positivity)).mp <|
    (one_div_le_one_div_of_le (by positivity) (by
      exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn) :
        (N₂ : ℝ) + 1 ≤ n)).trans_lt hN₂
  set m : ℕ := Nat.ceil (c * n)
  have hm_ge : c * n ≤ m := Nat.le_ceil (c * n)
  have hm_lt : (m : ℝ) < c * n + 1 := Nat.ceil_lt_add_one (mul_nonneg (by linarith [hc_mem.1])
    hn_pos.le)
  have hm_le_n : m ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left hn_pos.le hc_mem.2.le)
  have hm0 : 0 < m := by
    have hm_gt : (3 : ℝ) < m := by
      nlinarith [hc_mem.1, (show (4 : ℝ) ≤ n by exact_mod_cast hn4)]
    exact (Nat.cast_pos (α := ℝ)).mp (by linarith)
  have ha_ge_c : c ≤ (m : ℝ) / n := (le_div_iff₀ hn_pos).mpr hm_ge
  have ha_lt_c' : (m : ℝ) / n < c' := by
    rw [div_lt_iff₀ hn_pos]
    have h1 : 1 < (c' - c) * n := (div_lt_iff₀ hn_pos).mp hn_inv_cc'
    linarith
  have ha_le_one : (m : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hm_le_n)
  let L : ℝ := ∑ j ∈ Finset.Ico 1 m, (1 / (n : ℝ)) * f ((j : ℝ) / n)
  let U : ℝ := ∑ j ∈ Finset.Ico m n, (1 / (n : ℝ)) * f ((j : ℝ) / n)
  have hsum_eq : ∑ j ∈ Finset.Ico 1 n, (1 / (n : ℝ)) * f ((j : ℝ) / n) = L + U := by
    rw [← Finset.Ico_union_Ico_eq_Ico hm0 hm_le_n,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 m n)]
  have hU_nonneg : 0 ≤ U := Finset.sum_nonneg fun j hj ↦ mul_nonneg (by positivity)
    (hittingTimeKernel_nonneg hb.le ⟨by positivity,
      (div_le_one hn_pos).mpr (by rw [Finset.mem_Ico] at hj; exact_mod_cast hj.2.le)⟩)
  let s : ℕ → Set ℝ := fun j ↦ Set.Ioo ((j : ℝ) / n) (((j + 1 : ℕ) : ℝ) / n)
  have hs_tail : ∀ j ∈ Finset.Ico m n, s j ⊆ Set.Ico c 1 := fun j hj x hx ↦ by
    rw [Finset.mem_Ico] at hj
    exact ⟨(ha_ge_c.trans (div_le_div_of_nonneg_right (by exact_mod_cast hj.1)
      hn_pos.le)).trans hx.1.le, hx.2.trans_le ((div_le_one hn_pos).mpr (by exact_mod_cast hj.2))⟩
  have hU_le : U ≤ ∫ x in Set.Ico c 1, f x := by
    have hmono_tail := hittingTimeKernel_monotoneOn_tail hb
    calc U ≤ ∑ j ∈ Finset.Ico m n, ∫ x in s j, f x := Finset.sum_le_sum fun j hj ↦ by
          have hj' := Finset.mem_Ico.mp hj
          rw [← show ∫ _ in s j, f ((j : ℝ) / n) = (1 / (n : ℝ)) * f ((j : ℝ) / n) by
            rw [setIntegral_const, smul_eq_mul, real_volume_Ioo_div j n (by omega)]]
          refine setIntegral_mono_on (integrableOn_const (by rw [Real.volume_Ioo]; simp))
            (hint.mono_set fun x hx ↦ ⟨(by linarith [hc_mem.1] : (0 : ℝ) < c).trans_le
              (hs_tail j hj hx).1, (hs_tail j hj hx).2⟩)
            measurableSet_Ioo fun x hx ↦ hmono_tail ⟨hc_mem.1.le.trans (ha_ge_c.trans
              (div_le_div_of_nonneg_right (by exact_mod_cast hj'.1) hn_pos.le)),
              (div_lt_one hn_pos).mpr (by exact_mod_cast hj'.2)⟩
              ⟨hc_mem.1.le.trans (hs_tail j hj hx).1, (hs_tail j hj hx).2⟩ hx.1.le
      _ = ∫ x in ⋃ j ∈ Finset.Ico m n, s j, f x :=
          (integral_biUnion_finset (Finset.Ico m n) (fun _ _ ↦ measurableSet_Ioo)
            (pairwiseDisjoint_Ioo_div n (by omega) m n) fun j hj ↦ hint.mono_set fun x hx ↦
              ⟨(by linarith [hc_mem.1] : (0 : ℝ) < c).trans_le (hs_tail j hj hx).1,
                (hs_tail j hj hx).2⟩).symm
      _ ≤ ∫ x in Set.Ico c 1, f x := setIntegral_mono_set
          (hint.mono_set fun x hx ↦ ⟨(by linarith [hc_mem.1] : (0 : ℝ) < c).trans_le hx.1, hx.2⟩)
          (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦
            hittingTimeKernel_nonneg hb.le ⟨by linarith [hc_mem.1, hx.1], hx.2.le⟩)
          (Eventually.of_forall (Set.iUnion₂_subset hs_tail))
  have hint_split : ∫ x in Set.Ioo 0 1, f x =
      (∫ x in Set.Ioo 0 ((m : ℝ) / n), f x) + (∫ x in Set.Ico ((m : ℝ) / n) 1, f x) := by
    have hu : Set.Ioo 0 ((m : ℝ) / n) ∪ Set.Ico ((m : ℝ) / n) 1 = Set.Ioo 0 1 := by
      ext x; constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans_le ha_le_one⟩
        · exact ⟨(by positivity : (0 : ℝ) < (m : ℝ) / n).trans_le h1, h2⟩
      · intro hx; exact (lt_or_ge x _).elim (fun h ↦ Or.inl ⟨hx.1, h⟩) (fun h ↦ Or.inr ⟨h, hx.2⟩)
    rw [← hu]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2)
      measurableSet_Ico (hint.mono_set (Set.Ioo_subset_Ioo_right ha_le_one))
      (hint.mono_set fun x hx ↦ ⟨(by positivity : (0 : ℝ) < (m : ℝ) / n).trans_le hx.1, hx.2⟩)
  have htail2_nn : 0 ≤ ∫ x in Set.Ico ((m : ℝ) / n) 1, f x :=
    setIntegral_nonneg measurableSet_Ico fun x hx ↦
      hittingTimeKernel_nonneg hb.le ⟨(by positivity : 0 ≤ (m : ℝ) / n).trans hx.1, hx.2.le⟩
  have htail2_le : ∫ x in Set.Ico ((m : ℝ) / n) 1, f x ≤ ∫ x in Set.Ico c 1, f x :=
    setIntegral_mono_set
      (hint.mono_set fun x hx ↦ ⟨(by linarith [hc_mem.1] : (0 : ℝ) < c).trans_le hx.1, hx.2⟩)
      (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦
        hittingTimeKernel_nonneg hb.le ⟨by linarith [hc_mem.1, hx.1], hx.2.le⟩)
      (Eventually.of_forall (Set.Ico_subset_Ico_left ha_ge_c))
  have hL_diff := hittingTimeKernel_riemann_front_diff_lt hb hδ
    (fun x hx ↦ hM ⟨x, hx, rfl⟩) hδ_unif hn_pos hm0 hm_le_n ha_lt_c' hn_inv_δ hn_inv_M
  have htail_diff : |U - ∫ x in Set.Ico ((m : ℝ) / n) 1, f x| < ε / 4 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [Real.dist_eq, hsum_eq, hint_split]
  calc |(L + U) - ((∫ x in Set.Ioo 0 ((m : ℝ) / n), f x) + ∫ x in Set.Ico ((m : ℝ) / n) 1, f x)|
      = |(L - ∫ x in Set.Ioo 0 ((m : ℝ) / n), f x) +
          (U - ∫ x in Set.Ico ((m : ℝ) / n) 1, f x)| := by ring_nf
    _ ≤ |L - ∫ x in Set.Ioo 0 ((m : ℝ) / n), f x| +
          |U - ∫ x in Set.Ico ((m : ℝ) / n) 1, f x| := abs_add_le _ _
    _ < ε / 2 + ε / 4 := add_lt_add hL_diff htail_diff
    _ < ε := by linarith

end ProbabilityTheory

end
