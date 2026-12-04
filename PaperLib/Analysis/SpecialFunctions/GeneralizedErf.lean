module

public import Mathlib.Analysis.Convex.Function
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Generalized Error Function and Alzer's Incomplete Gamma Inequality

This module develops the generalized error function `Real.genErf` ($\mathrm{erf}_p(x)$),
its nonnegative inverse `Real.genErfInv` on $[0, 1)$, its specialization to `1 - exp (-x)` at
$p = 1$ and `TauCeti.Real.erf` at $p = 2$, its identification with `TauCeti.regularizedGamma`
on $[0, \infty)$, and Alzer's (1997) sharp two-sided incomplete Gamma inequality.

## Main declarations

- `Real.genErf`, `Real.genErf_def`, `Real.genErf_zero`, `Real.genErf_one`, `Real.genErf_two`,
  `Real.genErf_eq_regularizedGamma`: definition, specializations, and regularized Gamma bridge.
- `Real.continuousOn_genErf`, `Real.hasDerivAt_genErf`, `Real.strictMonoOn_genErf`,
  `Real.concaveOn_genErf`, `Real.genErf_nonneg`, `Real.genErf_pos`, `Real.genErf_lt_one`,
  `Real.tendsto_genErf_atTop`, `Real.integral_Ioi_exp_neg_rpow`: regularity, concavity, range,
  and tail limit.
- `Real.genErfInv`, `Real.genErfInv_def`, `Real.genErfInv_zero`, `Real.genErfInv_nonneg`,
  `Real.genErfInv_pos`, `Real.genErf_genErfInv`, `Real.genErfInv_genErf`,
  `Real.genErfInv_eq_iff`, `Real.strictMonoOn_genErfInv`, `Real.continuousOn_genErfInv`,
  `Real.genErfInv_le_iff`, `Real.genErfInv_lt_iff`: inverse on $[0, 1)$.
- `Real.gamma_one_add_inv_gt_one`, `Real.gamma_one_add_inv_lt_one`,
  `Real.strictConcaveOn_log_div_one_sub_exp`,
  `Real.alzer_genErf_lt_of_lt_one`, `Real.alzer_genErf_lt_of_one_lt`:
  Alzer's (1997) sharp two-sided exponential-power bounds for $0 < p < 1$ and $p > 1$.
- `Real.genErf_one_log_two`, `Real.genErf_two_one_pos`, `Real.genErf_zero_param`:
  positive, boundary, and Alzer separation witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### 1. Definition, specializations, and regularized Gamma bridge -/

/-- The generalized error function
$\mathrm{erf}_p(x) = \frac{p}{\Gamma(1/p)} \int_0^x e^{-t^p}\,\mathrm{d}t$. -/
@[expose]
def genErf (p x : ℝ) : ℝ :=
  (p / Gamma (1 / p)) * ∫ t in (0 : ℝ)..x, exp (-t ^ p)

/-- Definitional unfolding of `Real.genErf`. -/
lemma genErf_def (p x : ℝ) :
    genErf p x = (p / Gamma (1 / p)) * ∫ t in (0 : ℝ)..x, exp (-t ^ p) := rfl

/-- At `x = 0`, `Real.genErf p 0 = 0`. -/
@[simp, grind =]
lemma genErf_zero (p : ℝ) : genErf p 0 = 0 := by
  simp [genErf_def]

/-- Specialization at `p = 1`: `genErf 1 x = 1 - exp (-x)` for all `x : ℝ`. -/
@[simp, grind =]
theorem genErf_one (x : ℝ) : genErf 1 x = 1 - exp (-x) := by
  rw [genErf_def, show (1 : ℝ) / 1 = 1 by norm_num, Gamma_one, div_one, one_mul]
  have hcongr : (∫ t in (0 : ℝ)..x, exp (-t ^ (1 : ℝ))) = ∫ t in (0 : ℝ)..x, exp (-t) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [rpow_one]
  rw [hcongr, intervalIntegral.integral_comp_neg fun t ↦ exp t, neg_zero,
    integral_exp, exp_zero]

/-- Specialization at `p = 2`: `genErf 2 x = TauCeti.Real.erf x` for all `x : ℝ`. -/
@[simp, grind =]
theorem genErf_two (x : ℝ) : genErf 2 x = TauCeti.Real.erf x := by
  rw [genErf_def, TauCeti.Real.erf_def, Gamma_one_half_eq]
  have hcongr : (∫ t in (0 : ℝ)..x, exp (-t ^ (2 : ℝ))) = ∫ t in (0 : ℝ)..x, exp (-t ^ 2) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [rpow_two]
  rw [hcongr]

private lemma continuous_exp_neg_max_rpow {p : ℝ} (hp : 0 < p) :
    Continuous fun t : ℝ ↦ exp (-(max t 0) ^ p) :=
  continuous_exp.comp (((continuous_id.max continuous_const).rpow continuous_const
    fun _ ↦ Or.inr hp).neg)

private lemma genErf_eq_max_integral {p x : ℝ} (hx : 0 ≤ x) :
    genErf p x = (p / Gamma (1 / p)) * ∫ t in (0 : ℝ)..x, exp (-(max t 0) ^ p) := by
  rw [genErf_def]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hx] at ht
  rw [max_eq_left ht.1]

/-- For `0 < p` and `0 ≤ x`, `genErf p x` equals `TauCeti.regularizedGamma (1 / p) (x ^ p)`. -/
theorem genErf_eq_regularizedGamma {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    genErf p x = TauCeti.regularizedGamma (1 / p) (x ^ p) := by
  have hp_inv : 0 < 1 / p := one_div_pos.mpr hp
  let F : ℝ → ℝ := fun y ↦ (p / Gamma (1 / p)) * ∫ t in (0 : ℝ)..y, exp (-(max t 0) ^ p)
  have hcont_integrand : Continuous fun t : ℝ ↦ exp (-(max t 0) ^ p) :=
    continuous_exp_neg_max_rpow hp
  have hF_deriv : ∀ y : ℝ, HasDerivAt F (p / Gamma (1 / p) * exp (-(max y 0) ^ p)) y := fun y ↦
    (hcont_integrand.integral_hasStrictDerivAt 0 y).hasDerivAt.const_mul (p / Gamma (1 / p))
  have hreg_deriv : ∀ {y : ℝ}, 0 < y →
      HasDerivAt (fun u : ℝ ↦ TauCeti.regularizedGamma (1 / p) (u ^ p))
        (p / Gamma (1 / p) * exp (-y ^ p)) y := fun {y} hy ↦ by
    have hpow_pos : 0 < y ^ p := rpow_pos_of_pos hy p
    have h1 := TauCeti.hasDerivAt_regularizedGamma (s := 1 / p) hp_inv hpow_pos
    have h2 : HasDerivAt (fun u : ℝ ↦ u ^ p) (p * y ^ (p - 1)) y := by
      simpa using (hasDerivAt_rpow_const (p := p) (Or.inl hy.ne'))
    refine (h1.comp y h2).congr_deriv ?_
    have hmul_pow : (y ^ p) ^ (1 / p - 1) * y ^ (p - 1) = 1 := by
      rw [← rpow_mul hy.le, ← rpow_add hy]
      have hexp : p * (1 / p - 1) + (p - 1) = 0 := by field_simp [hp.ne']; ring
      rw [hexp, rpow_zero]
    calc (y ^ p) ^ (1 / p - 1) * exp (-y ^ p) / Gamma (1 / p) * (p * y ^ (p - 1))
      _ = p / Gamma (1 / p) * exp (-y ^ p) * ((y ^ p) ^ (1 / p - 1) * y ^ (p - 1)) := by ring
      _ = p / Gamma (1 / p) * exp (-y ^ p) := by rw [hmul_pow, mul_one]
  let g : ℝ → ℝ := fun y ↦ F y - TauCeti.regularizedGamma (1 / p) (y ^ p)
  have hg_diff : DifferentiableOn ℝ g (Ioi 0) := fun y hy ↦
    ((hF_deriv y).sub (hreg_deriv hy)).differentiableAt.differentiableWithinAt
  have hg_deriv : EqOn (deriv g) 0 (Ioi 0) := fun y hy ↦ by
    have hFy : HasDerivAt F (p / Gamma (1 / p) * exp (-y ^ p)) y := by
      simpa only [max_eq_left (mem_Ioi.mp hy).le] using hF_deriv y
    have hsub := (hFy.sub (hreg_deriv hy)).deriv
    rw [sub_self] at hsub
    exact hsub
  obtain ⟨c, hc⟩ :=
    isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hg_diff hg_deriv
  have hg_cont : ContinuousOn g (Ici 0) := by
    have hF_cont : Continuous F := by
      rw [show F = fun y ↦ (p / Gamma (1 / p)) * ∫ t in (0 : ℝ)..y, exp (-(max t 0) ^ p) from rfl]
      exact continuous_const.mul
        (intervalIntegral.continuous_primitive (fun a b ↦ hcont_integrand.intervalIntegrable a b) 0)
    have hpow_cont : ContinuousOn (fun y : ℝ ↦ y ^ p) (Ici 0) := fun y _ ↦
      continuousWithinAt_id.rpow continuousWithinAt_const (Or.inr hp)
    exact hF_cont.continuousOn.sub
      ((TauCeti.continuous_regularizedGamma (1 / p)).comp_continuousOn hpow_cont)
  have hg0 : g 0 = 0 := by
    dsimp [g, F]
    rw [intervalIntegral.integral_same, mul_zero, zero_rpow hp.ne',
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, sub_self]
  have hc0 : c = 0 := by
    have hlim0 : Tendsto g (𝓝[Ici 0] 0) (𝓝 (g 0)) := hg_cont 0 self_mem_Ici
    have hlim : Tendsto g (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      rw [hg0] at hlim0
      exact hlim0.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have heq : g =ᶠ[nhdsWithin 0 (Ioi 0)] fun _ ↦ c := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact hc y hy
    exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr' heq)
  rw [genErf_eq_max_integral hx]
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [intervalIntegral.integral_same, mul_zero, zero_rpow hp.ne',
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl]
  · exact sub_eq_zero.mp (by simpa [g, F] using (hc x hx_pos).trans hc0)

/-! ### 2. Regularity, concavity, range, and improper integral -/

/-- `genErf p` is continuous on `[0, ∞)` for every `p > 0`. -/
theorem continuousOn_genErf {p : ℝ} (hp : 0 < p) : ContinuousOn (genErf p) (Ici 0) := by
  have hpow : ContinuousOn (fun x : ℝ ↦ x ^ p) (Ici 0) := fun x _ ↦
    continuousWithinAt_id.rpow continuousWithinAt_const (Or.inr hp)
  have hcont : ContinuousOn (fun x : ℝ ↦ TauCeti.regularizedGamma (1 / p) (x ^ p)) (Ici 0) :=
    (TauCeti.continuous_regularizedGamma (1 / p)).comp_continuousOn hpow
  exact hcont.congr fun x hx ↦ genErf_eq_regularizedGamma hp hx

/-- For `0 < p` and `0 < x`, `genErf p` is differentiable at `x` with derivative
`(p / Gamma (1 / p)) * exp (-x ^ p)`. -/
theorem hasDerivAt_genErf {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    HasDerivAt (genErf p) (p / Gamma (1 / p) * exp (-x ^ p)) x := by
  have hcont := continuous_exp_neg_max_rpow hp
  have hderiv := ((hcont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul (p / Gamma (1 / p))
  have hmax : p / Gamma (1 / p) * exp (-(max x 0) ^ p) = p / Gamma (1 / p) * exp (-x ^ p) := by
    rw [max_eq_left hx.le]
  rw [hmax] at hderiv
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.eventually_mem hx] with y hy
  exact genErf_eq_max_integral (le_of_lt hy)

/-- Right-sided derivative on `[0, ∞)` of `genErf p` at any `x ≥ 0`. -/
theorem hasDerivWithinAt_genErf_Ici {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    HasDerivWithinAt (genErf p) (p / Gamma (1 / p) * exp (-x ^ p)) (Ici 0) x := by
  have hcont := continuous_exp_neg_max_rpow hp
  have hderiv :=
    (((hcont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul
      (p / Gamma (1 / p))).hasDerivWithinAt (s := Ici 0)
  rw [max_eq_left hx] at hderiv
  exact hderiv.congr (fun y hy ↦ genErf_eq_max_integral hy) (genErf_eq_max_integral hx)

/-- Derivative formula on `(0, ∞)` for `Real.genErf`. -/
theorem deriv_genErf {p x : ℝ} (hp : 0 < p) (hx : 0 < x) :
    deriv (genErf p) x = p / Gamma (1 / p) * exp (-x ^ p) :=
  (hasDerivAt_genErf hp hx).deriv

/-- `genErf p` is strictly increasing on `[0, ∞)` for every `p > 0`. -/
theorem strictMonoOn_genErf {p : ℝ} (hp : 0 < p) : StrictMonoOn (genErf p) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_genErf hp) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  rw [deriv_genErf hp hx]
  have hG : 0 < Gamma (1 / p) := Gamma_pos_of_pos (one_div_pos.mpr hp)
  positivity

/-- `genErf p` is monotone nondecreasing on `[0, ∞)` for every `p > 0`. -/
theorem monotoneOn_genErf {p : ℝ} (hp : 0 < p) : MonotoneOn (genErf p) (Ici 0) :=
  (strictMonoOn_genErf hp).monotoneOn

/-- `genErf p` is concave on `[0, ∞)` for every `p > 0`. -/
theorem concaveOn_genErf {p : ℝ} (hp : 0 < p) : ConcaveOn ℝ (Ici 0) (genErf p) := by
  have hG : 0 < Gamma (1 / p) := Gamma_pos_of_pos (one_div_pos.mpr hp)
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (continuousOn_genErf hp) ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_genErf hp hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ici, mem_Ioi] at hx hy
    rw [deriv_genErf hp hx, deriv_genErf hp hy]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
    exact rpow_le_rpow hx.le hxy hp.le

/-- `genErf p x ≥ 0` for `0 < p` and `0 ≤ x`. -/
theorem genErf_nonneg {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) : 0 ≤ genErf p x := by
  rw [genErf_eq_regularizedGamma hp hx]
  exact TauCeti.regularizedGamma_nonneg _ _

/-- `genErf p x > 0` for `0 < p` and `0 < x`. -/
theorem genErf_pos {p x : ℝ} (hp : 0 < p) (hx : 0 < x) : 0 < genErf p x := by
  rw [genErf_eq_regularizedGamma hp hx.le]
  exact TauCeti.regularizedGamma_pos (one_div_pos.mpr hp) (rpow_pos_of_pos hx p)

/-- `genErf p x < 1` for `0 < p` and `0 ≤ x`. -/
theorem genErf_lt_one {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) : genErf p x < 1 := by
  rw [genErf_eq_regularizedGamma hp hx]
  exact TauCeti.regularizedGamma_lt_one _ _

/-- For every `p > 0`, `genErf p x → 1` as `x → +∞`. -/
theorem tendsto_genErf_atTop {p : ℝ} (hp : 0 < p) : Tendsto (genErf p) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ TauCeti.regularizedGamma (1 / p) (x ^ p)) atTop (𝓝 1) :=
    (TauCeti.tendsto_regularizedGamma_atTop (one_div_pos.mpr hp)).comp (tendsto_rpow_atTop hp)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact (genErf_eq_regularizedGamma hp hx).symm

/-- For every `p > 0`, `x ↦ exp (-x ^ p)` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_rpow_Ioi {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun t : ℝ ↦ exp (-t ^ p)) (Ioi 0) := by
  have hG : 0 < Gamma (1 / p) := Gamma_pos_of_pos (one_div_pos.mpr hp)
  have hcont : ContinuousOn (fun t : ℝ ↦ exp (-t ^ p)) (Ici 0) :=
    continuous_exp.comp_continuousOn (ContinuousOn.neg fun _ _ ↦
      continuousWithinAt_id.rpow continuousWithinAt_const (Or.inr hp))
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (Gamma (1 / p) / p) (0 : ℝ)
    (b := fun n : ℕ ↦ (n : ℝ)) ?_ tendsto_natCast_atTop_atTop ?_
  · intro n
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp
      ((hcont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (Nat.cast_nonneg n))
  · refine Eventually.of_forall fun n : ℕ ↦ ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnorm : (∫ t in (0 : ℝ)..(n : ℝ), ‖exp (-t ^ p)‖) =
        ∫ t in (0 : ℝ)..(n : ℝ), exp (-t ^ p) :=
      intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (exp_pos _).le
    rw [hnorm]
    have hlt : genErf p n < 1 := genErf_lt_one hp hn
    rw [genErf_def] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (div_pos hG hp)
    have hcancel : (Gamma (1 / p) / p) * (p / Gamma (1 / p)) = 1 := by
      field_simp [hp.ne', hG.ne']
    rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
    exact hmul.le

/-- Half-line integral formula $\int_0^\infty e^{-t^p}\,\mathrm{d}t = \Gamma(1/p)/p$ for $p > 0$. -/
theorem integral_Ioi_exp_neg_rpow {p : ℝ} (hp : 0 < p) :
    ∫ t in Ioi (0 : ℝ), exp (-t ^ p) = Gamma (1 / p) / p := by
  have hG : 0 < Gamma (1 / p) := Gamma_pos_of_pos (one_div_pos.mpr hp)
  have htend_int :
      Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, exp (-t ^ p)) atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), exp (-t ^ p))) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_exp_neg_rpow_Ioi hp) tendsto_id
  have htend_gen := (tendsto_genErf_atTop hp).const_mul (Gamma (1 / p) / p)
  have hconst : (fun b : ℝ ↦ Gamma (1 / p) / p * genErf p b) =
      fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, exp (-t ^ p) := by
    ext b; rw [genErf_def]; field_simp [hp.ne', hG.ne']
  rw [hconst] at htend_gen
  simpa using tendsto_nhds_unique htend_int htend_gen

/-- Equivalent Gamma-shifted form $\int_0^\infty e^{-t^p}\,\mathrm{d}t = \Gamma(1 + 1/p)$ for
$p > 0$. -/
theorem integral_Ioi_exp_neg_rpow_eq_gamma {p : ℝ} (hp : 0 < p) :
    ∫ t in Ioi (0 : ℝ), exp (-t ^ p) = Gamma (1 + 1 / p) := by
  rw [integral_Ioi_exp_neg_rpow hp, add_comm, Gamma_add_one (one_div_pos.mpr hp).ne']
  field_simp [hp.ne']

/-! ### 3. The inverse generalized error function on `[0, 1)` -/

private lemma image_genErf_Ici {p : ℝ} (hp : 0 < p) : genErf p '' Ici 0 = Ico 0 1 := by
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨genErf_nonneg hp hx, genErf_lt_one hp hx⟩
  · have h0 : genErf p 0 ≤ y := by simpa using hy.1
    obtain ⟨b, hb0, hb1⟩ :=
      ((tendsto_genErf_atTop hp).eventually (lt_mem_nhds hy.2)).and
        (eventually_ge_atTop (0 : ℝ)) |>.exists
    obtain ⟨x, hx, rfl⟩ :=
      intermediate_value_Icc hb1 ((continuousOn_genErf hp).mono Icc_subset_Ici_self) ⟨h0, hb0.le⟩
    exact ⟨x, hx.1, rfl⟩

/-- The nonnegative inverse of `Real.genErf p` on `[0, 1)`, extended by `0` outside
`0 < p` or `y ∈ [0, 1)`. -/
@[expose]
def genErfInv (p y : ℝ) : ℝ :=
  if 0 < p ∧ y ∈ Ico 0 1 then Function.invFunOn (genErf p) (Ici 0) y else 0

/-- Definitional unfolding of `Real.genErfInv`. -/
lemma genErfInv_def (p y : ℝ) :
    genErfInv p y = if 0 < p ∧ y ∈ Ico 0 1 then Function.invFunOn (genErf p) (Ici 0) y else 0 :=
  rfl

/-- At `y = 0`, `Real.genErfInv p 0 = 0`. -/
@[simp, grind =]
lemma genErfInv_zero (p : ℝ) : genErfInv p 0 = 0 := by
  by_cases hp : 0 < p
  · rw [genErfInv_def, ite_eq_left ⟨hp, ⟨le_rfl, zero_lt_one⟩⟩]
    have hinj := (strictMonoOn_genErf hp).injOn
    simpa [genErf_zero] using hinj.leftInvOn_invFunOn (mem_Ici.mpr le_rfl)
  · simp [genErfInv_def, hp]

/-- `Real.genErfInv p y ≥ 0` for all `p, y : ℝ`. -/
lemma genErfInv_nonneg (p y : ℝ) : 0 ≤ genErfInv p y := by
  by_cases h : 0 < p ∧ y ∈ Ico 0 1
  · rw [genErfInv_def, ite_eq_left h]
    have hsurj : y ∈ genErf p '' Ici 0 := by rw [image_genErf_Ici h.1]; exact h.2
    exact Function.invFunOn_mem hsurj
  · rw [genErfInv_def, ite_eq_right h]

/-- Right inverse law: for `0 < p` and `y ∈ [0, 1)`, `genErf p (genErfInv p y) = y`. -/
theorem genErf_genErfInv {p y : ℝ} (hp : 0 < p) (hy : y ∈ Ico 0 1) :
    genErf p (genErfInv p y) = y := by
  rw [genErfInv_def, ite_eq_left ⟨hp, hy⟩]
  have hsurj : y ∈ genErf p '' Ici 0 := by rw [image_genErf_Ici hp]; exact hy
  exact Function.invFunOn_eq hsurj

/-- Left inverse law: for `0 < p` and `0 ≤ x`, `genErfInv p (genErf p x) = x`. -/
theorem genErfInv_genErf {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    genErfInv p (genErf p x) = x := by
  have hy : genErf p x ∈ Ico 0 1 := ⟨genErf_nonneg hp hx, genErf_lt_one hp hx⟩
  rw [genErfInv_def, ite_eq_left ⟨hp, hy⟩]
  exact (strictMonoOn_genErf hp).injOn.leftInvOn_invFunOn hx

/-- Characterization of `Real.genErfInv` on `0 < p`, `y ∈ [0, 1)`, and `0 ≤ x`. -/
theorem genErfInv_eq_iff {p y x : ℝ} (hp : 0 < p) (hy : y ∈ Ico 0 1) (hx : 0 ≤ x) :
    genErfInv p y = x ↔ genErf p x = y := by
  constructor
  · rintro rfl; exact genErf_genErfInv hp hy
  · rintro rfl; exact genErfInv_genErf hp hx

/-- `Real.genErfInv p` is strictly increasing on `[0, 1)` for `p > 0`. -/
theorem strictMonoOn_genErfInv {p : ℝ} (hp : 0 < p) : StrictMonoOn (genErfInv p) (Ico 0 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  push Not at hle
  have hmono := (strictMonoOn_genErf hp).monotoneOn (genErfInv_nonneg p y₂)
    (genErfInv_nonneg p y₁) hle
  rw [genErf_genErfInv hp hy₂, genErf_genErfInv hp hy₁] at hmono
  linarith

/-- Order equivalence `genErfInv p y ≤ x ↔ y ≤ genErf p x` on `[0, 1) × [0, ∞)`. -/
theorem genErfInv_le_iff {p y x : ℝ} (hp : 0 < p) (hy : y ∈ Ico 0 1) (hx : 0 ≤ x) :
    genErfInv p y ≤ x ↔ y ≤ genErf p x := by
  have hx' : genErf p x ∈ Ico 0 1 := ⟨genErf_nonneg hp hx, genErf_lt_one hp hx⟩
  have hiff := (strictMonoOn_genErfInv hp).le_iff_le hy hx'
  rwa [genErfInv_genErf hp hx] at hiff

/-- Strict order equivalence `genErfInv p y < x ↔ y < genErf p x` on `[0, 1) × [0, ∞)`. -/
theorem genErfInv_lt_iff {p y x : ℝ} (hp : 0 < p) (hy : y ∈ Ico 0 1) (hx : 0 ≤ x) :
    genErfInv p y < x ↔ y < genErf p x := by
  have hx' : genErf p x ∈ Ico 0 1 := ⟨genErf_nonneg hp hx, genErf_lt_one hp hx⟩
  have hiff := (strictMonoOn_genErfInv hp).lt_iff_lt hy hx'
  rwa [genErfInv_genErf hp hx] at hiff

/-- Positivity of `Real.genErfInv p y` for `0 < p` and `0 < y < 1`. -/
theorem genErfInv_pos {p y : ℝ} (hp : 0 < p) (hy : y ∈ Ioo 0 1) : 0 < genErfInv p y := by
  rw [← genErfInv_zero p]
  exact strictMonoOn_genErfInv hp ⟨le_rfl, zero_lt_one⟩ ⟨hy.1.le, hy.2⟩ hy.1

/-- `Real.genErfInv p` is continuous on `[0, 1)` for every `p > 0`. -/
theorem continuousOn_genErfInv {p : ℝ} (hp : 0 < p) : ContinuousOn (genErfInv p) (Ico 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.2 fun ⟨y, hy⟩ ↦ ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set x := genErfInv p y
  have hx : 0 ≤ x := genErfInv_nonneg p y
  have hx_eq : genErf p x = y := genErf_genErfInv hp hy
  have h_hi : y < genErf p (x + ε / 2) := by
    rw [← hx_eq]
    exact strictMonoOn_genErf hp (mem_Ici.mpr hx) (mem_Ici.mpr (by linarith)) (by linarith)
  by_cases hx0 : x = 0
  · refine ⟨genErf p (ε / 2) - y, ?_, fun ⟨y', hy'⟩ hdist ↦ ?_⟩
    · rw [hx0, genErf_zero] at hx_eq
      have hpos : 0 < genErf p (ε / 2) := genErf_pos hp (half_pos hε)
      linarith
    · rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hdist
      have hy'0 : 0 ≤ genErfInv p y' := genErfInv_nonneg p y'
      have hy'_lt : y' < genErf p (ε / 2) := by
        rw [hx0, genErf_zero] at hx_eq
        linarith [hdist.2]
      have hinv_lt : genErfInv p y' < ε / 2 :=
        (genErfInv_lt_iff hp hy' (by positivity)).2 hy'_lt
      change |genErfInv p y' - x| < ε
      rw [hx0, sub_zero, abs_of_nonneg hy'0]
      linarith
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    set a := max 0 (x - ε / 2)
    have ha0 : 0 ≤ a := le_max_left _ _
    have hax : a < x := max_lt hx_pos (by linarith)
    have h_lo : genErf p a < y := by
      rw [← hx_eq]
      exact strictMonoOn_genErf hp ha0 hx hax
    set δ := min (y - genErf p a) (genErf p (x + ε / 2) - y)
    refine ⟨δ, lt_min (by linarith) (by linarith), fun ⟨y', hy'⟩ hdist ↦ ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hdist
    have h1 : genErf p a < y' := by
      have hmin : -(y - genErf p a) ≤ -δ := neg_le_neg (min_le_left _ _)
      linarith [hdist.1]
    have h2 : y' < genErf p (x + ε / 2) := by
      have hmin : δ ≤ genErf p (x + ε / 2) - y := min_le_right _ _
      linarith [hdist.2]
    have hinv_lo : a < genErfInv p y' := by
      have ha_mem : genErf p a ∈ Ico 0 1 := ⟨genErf_nonneg hp ha0, genErf_lt_one hp ha0⟩
      rw [← genErfInv_genErf hp ha0]
      exact strictMonoOn_genErfInv hp ha_mem hy' h1
    have hinv_hi : genErfInv p y' < x + ε / 2 :=
      (genErfInv_lt_iff hp hy' (by linarith)).2 h2
    have h_sub : x - ε / 2 < genErfInv p y' := lt_of_le_of_lt (le_max_right _ _) hinv_lo
    change |genErfInv p y' - x| < ε
    rw [abs_lt]
    constructor <;> linarith

/-! ### 4. Gamma convexity bounds and Alzer's double inequality -/

/-- For `0 < p < 1`, `1 < Gamma (1 + 1 / p)`. -/
theorem gamma_one_add_inv_gt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 1 < Gamma (1 + 1 / p) := by
  have hs : 2 < 1 + 1 / p := by
    have h1 : 1 < 1 / p := one_lt_one_div hp0 hp1
    linarith
  calc (1 : ℝ) = Gamma 2 := Gamma_two.symm
    _ < Gamma (1 + 1 / p) := Real.Gamma_strictMonoOn_Ici self_mem_Ici (mem_Ici.mpr hs.le) hs

/-- For `1 < p`, `Gamma (1 + 1 / p) < 1`. -/
theorem gamma_one_add_inv_lt_one {p : ℝ} (hp : 1 < p) : Gamma (1 + 1 / p) < 1 := by
  set s := 1 + 1 / p
  have hs1 : 1 < s := by have := one_div_pos.mpr (zero_lt_one.trans hp); linarith
  have hs2 : s < 2 := by
    have hlt : 1 / p < 1 := (div_lt_one (zero_lt_one.trans hp)).mpr hp
    linarith
  have h32 : Gamma (3 / 2 : ℝ) < 1 := by
    have hG32 : Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * √π := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Gamma_add_one (by norm_num),
        Gamma_one_half_eq]
    rw [hG32]
    have hsqrt : √π < 2 := by
      rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact sqrt_lt_sqrt pi_pos.le (by linarith [pi_lt_four])
    linarith
  have hconv := convexOn_Gamma
  rcases le_or_gt s (3 / 2) with hs_le | hs_gt
  · have ha : 0 ≤ 3 - 2 * s := by linarith
    have hb : 0 < 2 * s - 2 := by linarith
    have hab : (3 - 2 * s) + (2 * s - 2) = 1 := by ring
    have hcomb : (3 - 2 * s) * (1 : ℝ) + (2 * s - 2) * (3 / 2) = s := by ring
    have hineq := hconv.2 (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (3 / 2 : ℝ) ∈ Ioi 0)
      ha hb.le hab
    simp only [smul_eq_mul] at hineq
    rw [hcomb, Gamma_one, mul_one] at hineq
    nlinarith
  · have ha : 0 < 4 - 2 * s := by linarith
    have hb : 0 ≤ 2 * s - 3 := by linarith
    have hab : (4 - 2 * s) + (2 * s - 3) = 1 := by ring
    have hcomb : (4 - 2 * s) * (3 / 2 : ℝ) + (2 * s - 3) * 2 = s := by ring
    have hineq := hconv.2 (by norm_num : (3 / 2 : ℝ) ∈ Ioi 0) (by norm_num : (2 : ℝ) ∈ Ioi 0)
      ha.le hb hab
    simp only [smul_eq_mul] at hineq
    rw [hcomb, Gamma_two, mul_one] at hineq
    nlinarith

private lemma exp_half_sub_neg_half_gt (u : ℝ) (hu : 0 < u) : u < exp (u / 2) - exp (-u / 2) := by
  let g : ℝ → ℝ := fun t ↦ exp (t / 2) - exp (-t / 2) - t
  have hg0 : g 0 = 0 := by simp [g]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((exp (t / 2) + exp (-t / 2)) / 2 - 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ exp (x / 2)) (exp (t / 2) * (1 / 2)) t := by
      simpa using ((hasDerivAt_id t).div_const 2).exp
    have h2 : HasDerivAt (fun x : ℝ ↦ exp (-x / 2)) (exp (-t / 2) * (-1 / 2)) t := by
      simpa [neg_div] using ((hasDerivAt_id t).neg.div_const 2).exp
    exact ((h1.sub h2).sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hg_pos_deriv : ∀ t > (0 : ℝ), 0 < (exp (t / 2) + exp (-t / 2)) / 2 - 1 := fun t ht ↦ by
    have hgt : 1 < exp (t / 2) := one_lt_exp_iff.mpr (by linarith)
    have hsq : 0 < (exp (t / 2) - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr hgt)
    have hmul : exp (t / 2) * exp (-t / 2) = 1 := by
      rw [← exp_add, show t / 2 + -t / 2 = 0 by ring, exp_zero]
    have hid : (exp (t / 2) + exp (-t / 2) - 2) * exp (t / 2) = (exp (t / 2) - 1) ^ 2 := by
      calc (exp (t / 2) + exp (-t / 2) - 2) * exp (t / 2)
        _ = exp (t / 2) ^ 2 + exp (t / 2) * exp (-t / 2) - 2 * exp (t / 2) := by ring
        _ = (exp (t / 2) - 1) ^ 2 := by rw [hmul]; ring
    have hpos : 0 < exp (t / 2) + exp (-t / 2) - 2 :=
      (mul_pos_iff_of_pos_right (exp_pos (t / 2))).mp (by linarith)
    linarith
  have hmono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    exact hg_pos_deriv t ht
  have hgt := hmono self_mem_Ici hu.le hu
  rw [hg0] at hgt
  dsimp [g] at hgt
  linarith

private lemma strictMono_div_one_sub_exp :
    StrictMonoOn (fun u : ℝ ↦ u / (1 - exp (-u))) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · refine continuousOn_id.div (continuousOn_const.sub continuous_neg.rexp.continuousOn)
      fun u hu ↦ sub_ne_zero.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)).ne'
  · intro u hu
    rw [interior_Ioi, mem_Ioi] at hu
    have hden : 1 - exp (-u) ≠ 0 := sub_ne_zero.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ t / (1 - exp (-t)))
        ((1 * (1 - exp (-u)) - u * exp (-u)) / (1 - exp (-u)) ^ 2) u := by
      have hd : HasDerivAt (fun t : ℝ ↦ 1 - exp (-t)) (exp (-u)) u := by
        simpa using ((hasDerivAt_neg u).exp).const_sub 1
      exact (hasDerivAt_id u).div hd hden
    rw [h1.deriv]
    refine div_pos ?_ (sq_pos_of_ne_zero hden)
    have hadd : 1 + u < exp u := by linarith [add_one_lt_exp hu.ne']
    have hmul : (1 * (1 - exp (-u)) - u * exp (-u)) * exp u = exp u - 1 - u := by
      have hexp : exp (-u) * exp u = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      calc (1 * (1 - exp (-u)) - u * exp (-u)) * exp u
        _ = exp u - exp (-u) * exp u - u * (exp (-u) * exp u) := by ring
        _ = exp u - 1 - u := by rw [hexp]; ring
    exact (mul_pos_iff_of_pos_right (exp_pos u)).mp (by linarith)

private lemma tendsto_div_one_sub_exp_nhdsGT_zero :
    Tendsto (fun u : ℝ ↦ u / (1 - exp (-u))) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ ↦ exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_neg 0).exp
  have h1 : Tendsto (fun u : ℝ ↦ (exp (-u) - 1) / u) (𝓝[≠] 0) (𝓝 (-1)) :=
    hd.tendsto_slope.congr fun u ↦ by simp [slope_def_field]
  have h2 : Tendsto (fun u : ℝ ↦ (1 - exp (-u)) / u) (𝓝[>] 0) (𝓝 1) := by
    have h1' := (h1.mono_left (nhdsWithin_mono 0 fun _ hx ↦ (mem_Ioi.mp hx).ne')).neg
    rw [neg_neg] at h1'
    refine h1'.congr fun u ↦ by ring
  have h3 := h2.inv₀ one_ne_zero
  rw [inv_one] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u _
  rw [inv_div]

private lemma tendsto_div_one_sub_exp_atTop :
    Tendsto (fun u : ℝ ↦ u / (1 - exp (-u))) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have h1 : 0 < 1 - exp (-u) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))
  have h2 : 1 - exp (-u) ≤ 1 := sub_le_self 1 (exp_pos _).le
  exact le_div_self hu.le h1 h2

private lemma continuousOn_log_div_one_sub_exp :
    ContinuousOn (fun u : ℝ ↦ if u ≤ 0 then 0 else log (u / (1 - exp (-u)))) (Ici 0) := by
  let k : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else log (u / (1 - exp (-u)))
  intro u hu
  rcases (mem_Ici.mp hu).eq_or_lt with rfl | hu_pos
  · have hlim0 : Tendsto (fun t : ℝ ↦ log (t / (1 - exp (-t)))) (𝓝[>] 0) (𝓝 0) := by
      have hcomp : Tendsto (fun t : ℝ ↦ log (t / (1 - exp (-t)))) (𝓝[>] 0) (𝓝 (log 1)) :=
        (continuousAt_log one_ne_zero).tendsto.comp tendsto_div_one_sub_exp_nhdsGT_zero
      rwa [log_one] at hcomp
    change Tendsto k (𝓝[Ici 0] 0) (𝓝 (k 0))
    rw [show k 0 = 0 by simp [k], Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim0 ε hε
    refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
    rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · simpa [k] using hε
    · rw [show k t = log (t / (1 - exp (-t))) from ite_eq_right (not_le.mpr ht_pos)]
      exact h ht_pos hdist
  · have hden : 1 - exp (-u) ≠ 0 :=
      sub_ne_zero.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)).ne'
    have hpos : u / (1 - exp (-u)) ≠ 0 := div_ne_zero hu_pos.ne' hden
    have hcontAt : ContinuousAt (fun t : ℝ ↦ log (t / (1 - exp (-t)))) u :=
      ((continuousAt_id.div (continuousAt_const.sub (continuousAt_id.neg.rexp)) hden).log hpos)
    have heq : k =ᶠ[𝓝 u] fun t : ℝ ↦ log (t / (1 - exp (-t))) := by
      filter_upwards [eventually_gt_nhds hu_pos] with t ht
      simp [k, not_le.mpr ht]
    exact (hcontAt.congr heq.symm).continuousWithinAt

/-- The function $u \mapsto \log\bigl(u / (1 - e^{-u})\bigr)$ (extended by $0$ at $u = 0$) is
strictly concave on $[0, \infty)$. -/
lemma strictConcaveOn_log_div_one_sub_exp :
    StrictConcaveOn ℝ (Ici 0) (fun u : ℝ ↦ if u ≤ 0 then 0 else log (u / (1 - exp (-u)))) := by
  let k : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else log (u / (1 - exp (-u)))
  let k' : ℝ → ℝ := fun u ↦ 1 / u - 1 / (exp u - 1)
  have hk_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt k (k' u) u := fun u hu ↦ by
    have hu_pos : 0 < u := mem_Ioi.mp hu
    have hden : 1 - exp (-u) ≠ 0 :=
      sub_ne_zero.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hu_pos)).ne'
    have hpos : u / (1 - exp (-u)) ≠ 0 := div_ne_zero hu_pos.ne' hden
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 - exp (-t)) (exp (-u)) u := by
      simpa using ((hasDerivAt_neg u).exp).const_sub 1
    have hd_ratio :
        HasDerivAt (fun t : ℝ ↦ t / (1 - exp (-t)))
          ((1 * (1 - exp (-u)) - u * exp (-u)) / (1 - exp (-u)) ^ 2) u :=
      (hasDerivAt_id u).div hd1 hden
    have hd_log := hd_ratio.log hpos
    have heq : k =ᶠ[𝓝 u] fun t : ℝ ↦ log (t / (1 - exp (-t))) := by
      filter_upwards [eventually_gt_nhds hu_pos] with t ht
      simp [k, not_le.mpr ht]
    refine (hd_log.congr_of_eventuallyEq heq).congr_deriv ?_
    have hexp_ne : exp u - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr hu_pos).ne'
    have hexp_mul : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    dsimp [k']
    field_simp [hu_pos.ne', hden, hexp_ne]
    calc (1 - exp (-u) - u * exp (-u)) * (exp u - 1)
      _ = exp u - exp u * exp (-u) - u * (exp u * exp (-u)) - (1 - exp (-u) - u * exp (-u)) := by
          ring
      _ = exp u - 1 - u * 1 - (1 - exp (-u) - u * exp (-u)) := by rw [hexp_mul]
      _ = (1 - exp (-u)) * (exp u - 1 - u) := by
          have hexp2 : (1 - exp (-u)) * (exp u - 1 - u) =
              exp u - exp u * exp (-u) - 1 + exp (-u) - u + u * exp (-u) := by ring
          rw [hexp2, hexp_mul]; ring
  have hk'_anti : StrictAntiOn k' (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
    · refine (continuousOn_const.div continuousOn_id fun u hu ↦ (mem_Ioi.mp hu).ne').sub ?_
      refine continuousOn_const.div ((continuous_exp.sub continuous_const).continuousOn) fun u hu ↦
        sub_ne_zero.mpr (one_lt_exp_iff.mpr (mem_Ioi.mp hu)).ne'
    · intro u hu
      rw [interior_Ioi, mem_Ioi] at hu
      have hexp_ne : exp u - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_exp_iff.mpr hu).ne'
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / t) (-(1 / u ^ 2)) u :=
        ((hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id u) hu.ne').congr_deriv
          (by simp only [id_eq]; ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ 1 / (exp t - 1)) (-exp u / (exp u - 1) ^ 2) u :=
        ((hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_exp u).sub_const 1) hexp_ne).congr_deriv
          (by ring)
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 / t - 1 / (exp t - 1))
          (-(1 / u ^ 2) - -exp u / (exp u - 1) ^ 2) u := hd1.sub hd2
      change deriv (fun t : ℝ ↦ 1 / t - 1 / (exp t - 1)) u < 0
      rw [hsub.deriv]
      have hsq : u ^ 2 * exp u < (exp u - 1) ^ 2 := by
        have hgt := exp_half_sub_neg_half_gt u hu
        have hpow : u ^ 2 < (exp (u / 2) - exp (-u / 2)) ^ 2 :=
          pow_lt_pow_left₀ hgt hu.le two_ne_zero
        have hid : exp u * (exp (u / 2) - exp (-u / 2)) ^ 2 = (exp u - 1) ^ 2 := by
          have h1 : exp (u / 2) ^ 2 = exp u := by rw [← exp_nat_mul]; congr 1; ring
          have h2 : exp (u / 2) * exp (-u / 2) = 1 := by
            rw [← exp_add, show u / 2 + -u / 2 = 0 by ring, exp_zero]
          have h3 : exp u * exp (-u / 2) ^ 2 = 1 := by
            calc exp u * exp (-u / 2) ^ 2 = (exp (u / 2) * exp (-u / 2)) ^ 2 := by rw [← h1]; ring
              _ = 1 := by rw [h2, one_pow]
          calc exp u * (exp (u / 2) - exp (-u / 2)) ^ 2
            _ = exp u * exp (u / 2) ^ 2 - 2 * (exp u * (exp (u / 2) * exp (-u / 2))) +
                exp u * exp (-u / 2) ^ 2 := by ring
            _ = exp u ^ 2 - 2 * exp u + 1 := by rw [h1, h2, h3]; ring
            _ = (exp u - 1) ^ 2 := by ring
        nlinarith [exp_pos u]
      have hdiv : exp u / (exp u - 1) ^ 2 < 1 / u ^ 2 := by
        rw [div_lt_div_iff₀ (sq_pos_of_ne_zero hexp_ne) (sq_pos_of_ne_zero hu.ne'), one_mul]
        linarith
      rw [neg_div]
      linarith
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) continuousOn_log_div_one_sub_exp ?_
  rw [interior_Ici]
  exact hk'_anti.congr fun u hu ↦ (hk_deriv u hu).deriv.symm

private lemma pos_of_deriv_pos_then_neg {ψ ψ' : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hcont : ContinuousOn ψ (Ici 0)) (h0 : ψ 0 = 0) (htop : Tendsto ψ atTop (𝓝 0))
    (hderiv : ∀ t > (0 : ℝ), HasDerivAt ψ (ψ' t) t)
    (hpos : ∀ t ∈ Ioo 0 x₀, 0 < ψ' t) (hneg : ∀ t > x₀, ψ' t < 0) :
    ∀ x > (0 : ℝ), 0 < ψ x := by
  have hmono : StrictMonoOn ψ (Icc 0 x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀) (hcont.mono Icc_subset_Ici_self)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hderiv t ht.1).deriv]
    exact hpos t ht
  have hanti : StrictAntiOn ψ (Ici x₀) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici x₀) (hcont.mono (Ici_subset_Ici.mpr hx₀.le))
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t (hx₀.trans ht)).deriv]
    exact hneg t ht
  have hnonneg_tail : ∀ x ≥ x₀, 0 ≤ ψ x := fun x hx ↦
    le_of_tendsto htop (eventually_atTop.2 ⟨x, fun y hy ↦
      hanti.antitoneOn (mem_Ici.mpr hx) (mem_Ici.mpr (hx.trans hy)) hy⟩)
  intro x hx
  rcases le_or_gt x x₀ with hle | hgt
  · simpa [h0] using hmono (mem_Icc.mpr ⟨le_rfl, hx₀.le⟩) (mem_Icc.mpr ⟨hx.le, hle⟩) hx
  · have hstrict : ψ (x + 1) < ψ x :=
      hanti (mem_Ici.mpr hgt.le) (mem_Ici.mpr (by linarith)) (lt_add_one x)
    exact lt_of_le_of_lt (hnonneg_tail (x + 1) (by linarith)) hstrict

private lemma neg_of_deriv_neg_then_pos {ψ ψ' : ℝ → ℝ} {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hcont : ContinuousOn ψ (Ici 0)) (h0 : ψ 0 = 0) (htop : Tendsto ψ atTop (𝓝 0))
    (hderiv : ∀ t > (0 : ℝ), HasDerivAt ψ (ψ' t) t)
    (hneg : ∀ t ∈ Ioo 0 x₀, ψ' t < 0) (hpos : ∀ t > x₀, 0 < ψ' t) :
    ∀ x > (0 : ℝ), ψ x < 0 := by
  have hres := pos_of_deriv_pos_then_neg (ψ := fun t ↦ -ψ t) (ψ' := fun t ↦ -ψ' t)
    hx₀ hcont.neg (by simp [h0]) (by simpa using htop.neg)
    (fun t ht ↦ (hderiv t ht).neg) (fun t ht ↦ neg_pos.mpr (hneg t ht))
    (fun t ht ↦ neg_lt_zero.mpr (hpos t ht))
  intro x hx
  linarith [hres x hx]

private lemma continuousOn_alzerBase {p : ℝ} (hp : 0 < p) :
    ContinuousOn (fun t : ℝ ↦ if t ≤ 0 then 0 else (1 - exp (-t ^ p)) ^ (1 / p)) (Ici 0) := by
  let h : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else (1 - exp (-t ^ p)) ^ (1 / p)
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
  · have hlim0 : Tendsto (fun s : ℝ ↦ (1 - exp (-s ^ p)) ^ (1 / p)) (𝓝[>] 0) (𝓝 0) := by
      have hp_inv : 0 < 1 / p := one_div_pos.mpr hp
      have hpow : Tendsto (fun s : ℝ ↦ s ^ p) (𝓝[>] 0) (𝓝 0) := by
        have hcont : ContinuousWithinAt (fun s : ℝ ↦ s ^ p) (Ici 0) 0 :=
          continuousWithinAt_id.rpow continuousWithinAt_const (Or.inr hp)
        simpa [zero_rpow hp.ne'] using hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
      have hexp : Tendsto (fun s : ℝ ↦ 1 - exp (-s ^ p)) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hpow.neg.rexp)
      have hrpow : Tendsto (fun u : ℝ ↦ u ^ (1 / p)) (𝓝 0) (𝓝 0) := by
        have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (1 / p)) 0 :=
          continuousAt_id.rpow continuousAt_const (Or.inr hp_inv)
        have hres : Tendsto (fun u : ℝ ↦ u ^ (1 / p)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / p))) :=
          hcont.tendsto
        rwa [zero_rpow hp_inv.ne'] at hres
      exact hrpow.comp hexp
    change Tendsto h (𝓝[Ici 0] 0) (𝓝 (h 0))
    rw [show h 0 = 0 by simp [h], Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := Metric.tendsto_nhdsWithin_nhds.1 hlim0 ε hε
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    rcases (mem_Ici.mp hs).eq_or_lt with rfl | hs_pos
    · simpa [h] using hε
    · rw [show h s = (1 - exp (-s ^ p)) ^ (1 / p) from ite_eq_right (not_le.mpr hs_pos)]
      exact hbound hs_pos hdist
  · have hcontAt : ContinuousAt (fun s : ℝ ↦ (1 - exp (-s ^ p)) ^ (1 / p)) t := by
      have hpos : 0 < 1 - exp (-t ^ p) :=
        sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (rpow_pos_of_pos ht_pos p)))
      have hc1 : ContinuousAt (fun s : ℝ ↦ 1 - exp (-s ^ p)) t :=
        continuousAt_const.sub
          ((continuousAt_id.rpow continuousAt_const (Or.inl ht_pos.ne')).neg.rexp)
      exact hc1.rpow continuousAt_const (Or.inl hpos.ne')
    have heq : h =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - exp (-s ^ p)) ^ (1 / p) := by
      filter_upwards [eventually_gt_nhds ht_pos] with s hs
      simp [h, not_le.mpr hs]
    exact (hcontAt.congr heq.symm).continuousWithinAt

private lemma tendsto_alzerBase_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ if t ≤ 0 then 0 else (1 - exp (-t ^ p)) ^ (1 / p)) atTop (𝓝 1) := by
  have hexp : Tendsto (fun t : ℝ ↦ 1 - exp (-t ^ p)) atTop (𝓝 1) := by
    have h1 := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_rpow_atTop hp))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hrpow : Tendsto (fun t : ℝ ↦ (1 - exp (-t ^ p)) ^ (1 / p)) atTop (𝓝 1) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (1 / p)) 1 :=
      continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero)
    have hres : Tendsto (fun t : ℝ ↦ (1 - exp (-t ^ p)) ^ (1 / p)) atTop (𝓝 ((1 : ℝ) ^ (1 / p))) :=
      hcont.tendsto.comp hexp
    rwa [one_rpow] at hres
  refine hrpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp [not_le.mpr ht]

private lemma hasDerivAt_alzerBase {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ if s ≤ 0 then 0 else (1 - exp (-s ^ p)) ^ (1 / p))
      (exp (-t ^ p) * (t ^ p / (1 - exp (-t ^ p))) ^ (1 - 1 / p)) t := by
  let h : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else (1 - exp (-s ^ p)) ^ (1 / p)
  have h1m_pos : 0 < 1 - exp (-t ^ p) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (rpow_pos_of_pos ht p)))
  have hd_pow : HasDerivAt (fun s : ℝ ↦ s ^ p) (p * t ^ (p - 1)) t := by
    simpa using (hasDerivAt_rpow_const (p := p) (Or.inl ht.ne'))
  have hd_exp : HasDerivAt (fun s : ℝ ↦ 1 - exp (-s ^ p)) (p * t ^ (p - 1) * exp (-t ^ p)) t := by
    have hd := (hd_pow.neg.exp).const_sub 1
    simpa [mul_comm, mul_assoc] using hd
  have hd_outer :
      HasDerivAt (fun s : ℝ ↦ (1 - exp (-s ^ p)) ^ (1 / p))
        ((1 / p) * (1 - exp (-t ^ p)) ^ (1 / p - 1) * (p * t ^ (p - 1) * exp (-t ^ p))) t :=
    (hd_exp.rpow_const (p := 1 / p) (Or.inl h1m_pos.ne')).congr_deriv (by ring)
  have heq : h =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - exp (-s ^ p)) ^ (1 / p) := by
    filter_upwards [eventually_gt_nhds ht] with s hs
    simp [h, not_le.mpr hs]
  refine (hd_outer.congr_of_eventuallyEq heq).congr_deriv ?_
  have htp_pos : 0 < t ^ p := rpow_pos_of_pos ht p
  have hpow1 : t ^ (p - 1) = (t ^ p) ^ (1 - 1 / p) := by
    rw [← rpow_mul ht.le]
    congr 1
    field_simp [hp.ne']
  have hpow2 : (1 - exp (-t ^ p)) ^ (1 / p - 1) = ((1 - exp (-t ^ p)) ^ (1 - 1 / p))⁻¹ := by
    rw [← rpow_neg h1m_pos.le]
    congr 1
    ring
  rw [hpow1, hpow2, div_rpow htp_pos.le h1m_pos.le, div_eq_mul_inv]
  field_simp [hp.ne']

/-- Internal helper: comparison of `genErf p x` with `(1 - exp (-x ^ p)) ^ (1 / p)`. -/
private lemma alzer_unit_half {p x : ℝ} (hp0 : 0 < p) (hx : 0 < x) :
    (p < 1 → genErf p x < (1 - exp (-x ^ p)) ^ (1 / p)) ∧
    (1 < p → (1 - exp (-x ^ p)) ^ (1 / p) < genErf p x) := by
  set A := Gamma (1 + 1 / p)
  have hA_pos : 0 < A := Gamma_pos_of_pos (by positivity)
  have hA_eq : p / Gamma (1 / p) = 1 / A := by
    dsimp [A]
    rw [add_comm, Gamma_add_one (one_div_pos.mpr hp0).ne']
    field_simp [hp0.ne', (Gamma_pos_of_pos (one_div_pos.mpr hp0)).ne']
  let h : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else (1 - exp (-s ^ p)) ^ (1 / p)
  let ψ : ℝ → ℝ := fun s ↦ genErf p s - h s
  let r : ℝ → ℝ := fun s ↦ (s ^ p / (1 - exp (-s ^ p))) ^ (1 - 1 / p)
  have hcont : ContinuousOn ψ (Ici 0) := (continuousOn_genErf hp0).sub (continuousOn_alzerBase hp0)
  have h0 : ψ 0 = 0 := by simp [ψ, h, genErf_zero]
  have htop : Tendsto ψ atTop (𝓝 0) := by
    change Tendsto (fun s ↦ genErf p s - h s) atTop (𝓝 0)
    simpa [h] using (tendsto_genErf_atTop hp0).sub (tendsto_alzerBase_atTop hp0)
  have hderiv : ∀ t > (0 : ℝ), HasDerivAt ψ (exp (-t ^ p) * (1 / A - r t)) t := fun t ht ↦ by
    have hd1 := hasDerivAt_genErf hp0 ht
    rw [hA_eq] at hd1
    have hd2 := hasDerivAt_alzerBase hp0 ht
    exact (hd1.sub hd2).congr_deriv (by dsimp [r]; ring)
  have hr_cont : ContinuousOn r (Ioi 0) := by
    intro t ht
    have htp : 0 < t ^ p := rpow_pos_of_pos (mem_Ioi.mp ht) p
    have hden : 0 < 1 - exp (-t ^ p) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr htp))
    have hdiv : 0 < t ^ p / (1 - exp (-t ^ p)) := div_pos htp hden
    have hc1 : ContinuousAt (fun s : ℝ ↦ s ^ p / (1 - exp (-s ^ p))) t :=
      (continuousAt_id.rpow continuousAt_const (Or.inl (mem_Ioi.mp ht).ne')).div
        (continuousAt_const.sub ((continuousAt_id.rpow continuousAt_const
          (Or.inl (mem_Ioi.mp ht).ne')).neg.rexp)) hden.ne'
    exact (hc1.rpow continuousAt_const (Or.inl hdiv.ne')).continuousWithinAt
  have hr_lim0 : Tendsto r (𝓝[>] 0) (𝓝 1) := by
    have hp_pow : Tendsto (fun s : ℝ ↦ s ^ p) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hc : ContinuousWithinAt (fun s : ℝ ↦ s ^ p) (Ici 0) 0 :=
          continuousWithinAt_id.rpow continuousWithinAt_const (Or.inr hp0)
        simpa [zero_rpow hp0.ne'] using hc.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self),
        eventually_mem_nhdsWithin.mono fun s hs ↦ rpow_pos_of_pos hs p⟩
    have hv : Tendsto (fun s : ℝ ↦ s ^ p / (1 - exp (-s ^ p))) (𝓝[>] 0) (𝓝 1) :=
      tendsto_div_one_sub_exp_nhdsGT_zero.comp hp_pow
    have hcont1 : ContinuousAt (fun w : ℝ ↦ w ^ (1 - 1 / p)) 1 :=
      continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero)
    have hres : Tendsto r (𝓝[>] 0) (𝓝 ((1 : ℝ) ^ (1 - 1 / p))) := hcont1.tendsto.comp hv
    rwa [one_rpow] at hres
  have hrx_eq : ∀ {t : ℝ}, 0 < t → h t = (1 - exp (-t ^ p)) ^ (1 / p) := fun {t} ht ↦
    ite_eq_right (not_le.mpr ht)
  constructor
  · intro hp_lt
    have hA1 : 1 < A := gamma_one_add_inv_gt_one hp0 hp_lt
    have hinvA_lt : 1 / A < 1 := (div_lt_one hA_pos).mpr hA1
    have hinvA_pos : 0 < 1 / A := one_div_pos.mpr hA_pos
    have hexp_neg : 1 - 1 / p < 0 := sub_neg.mpr (one_lt_one_div hp0 hp_lt)
    have hr_anti : StrictAntiOn r (Ioi 0) := fun s hs t ht hst ↦ by
      have hsp : s ^ p < t ^ p := rpow_lt_rpow (mem_Ioi.mp hs).le hst hp0
      have hv_lt : s ^ p / (1 - exp (-s ^ p)) < t ^ p / (1 - exp (-t ^ p)) :=
        strictMono_div_one_sub_exp (rpow_pos_of_pos hs p) (rpow_pos_of_pos ht p) hsp
      have hv_pos : 0 < s ^ p / (1 - exp (-s ^ p)) := by
        have htp := rpow_pos_of_pos (mem_Ioi.mp hs) p
        exact div_pos htp (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr htp)))
      exact rpow_lt_rpow_of_neg hv_pos hv_lt hexp_neg
    have hr_top : Tendsto r atTop (𝓝 0) := by
      have hv_top := tendsto_div_one_sub_exp_atTop.comp (tendsto_rpow_atTop hp0)
      exact ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp_neg)).comp hv_top).congr fun s ↦ by
        simp [r, neg_sub]
    obtain ⟨t₁, ht₁_gt, ht₁_pos⟩ :=
      ((hr_lim0.eventually (lt_mem_nhds hinvA_lt)).and eventually_mem_nhdsWithin).exists
    obtain ⟨t₂, ht₂_lt, ht₂_gt⟩ :=
      ((hr_top.eventually (gt_mem_nhds hinvA_pos)).and (eventually_gt_atTop t₁)).exists
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc' (le_of_lt ht₂_gt)
      (hr_cont.mono fun t ht ↦ ht₁_pos.trans_le ht.1) ⟨ht₂_lt.le, ht₁_gt.le⟩
    have ht₀_pos : 0 < t₀ := ht₁_pos.trans_le ht₀_mem.1
    have hψ_neg : ψ x < 0 := by
      refine neg_of_deriv_neg_then_pos ht₀_pos hcont h0 htop hderiv ?_ ?_ x hx
      · intro t ht
        have hlt : 1 / A < r t := by rw [← ht₀_eq]; exact hr_anti ht.1 ht₀_pos ht.2
        exact mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr hlt)
      · intro t ht
        have hlt : r t < 1 / A := by rw [← ht₀_eq]; exact hr_anti ht₀_pos (ht₀_pos.trans ht) ht
        exact mul_pos (exp_pos _) (sub_pos.mpr hlt)
    simpa [ψ, hrx_eq hx] using hψ_neg
  · intro hp_gt
    have hA1 : A < 1 := gamma_one_add_inv_lt_one hp_gt
    have hinvA_gt : 1 < 1 / A := (one_lt_div hA_pos).mpr hA1
    have hexp_pos : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp_gt)).mpr hp_gt)
    have hr_mono : StrictMonoOn r (Ioi 0) := fun s hs t ht hst ↦ by
      have hsp : s ^ p < t ^ p := rpow_lt_rpow (mem_Ioi.mp hs).le hst hp0
      have hv_lt : s ^ p / (1 - exp (-s ^ p)) < t ^ p / (1 - exp (-t ^ p)) :=
        strictMono_div_one_sub_exp (rpow_pos_of_pos hs p) (rpow_pos_of_pos ht p) hsp
      have hv_pos : 0 < s ^ p / (1 - exp (-s ^ p)) := by
        have htp := rpow_pos_of_pos (mem_Ioi.mp hs) p
        exact div_pos htp (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr htp)))
      exact rpow_lt_rpow hv_pos.le hv_lt hexp_pos
    have hr_top : Tendsto r atTop atTop :=
      (tendsto_rpow_atTop hexp_pos).comp
        (tendsto_div_one_sub_exp_atTop.comp (tendsto_rpow_atTop hp0))
    obtain ⟨t₁, ht₁_lt, ht₁_pos⟩ :=
      ((hr_lim0.eventually (gt_mem_nhds hinvA_gt)).and eventually_mem_nhdsWithin).exists
    obtain ⟨t₂, ht₂_gtA, ht₂_gt⟩ :=
      ((tendsto_atTop.1 hr_top (1 / A)).and (eventually_gt_atTop t₁)).exists
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (le_of_lt ht₂_gt)
      (hr_cont.mono fun t ht ↦ ht₁_pos.trans_le ht.1) ⟨ht₁_lt.le, ht₂_gtA⟩
    have ht₀_pos : 0 < t₀ := ht₁_pos.trans_le ht₀_mem.1
    have hψ_pos : 0 < ψ x := by
      refine pos_of_deriv_pos_then_neg ht₀_pos hcont h0 htop hderiv ?_ ?_ x hx
      · intro t ht
        have hlt : r t < 1 / A := by rw [← ht₀_eq]; exact hr_mono ht.1 ht₀_pos ht.2
        exact mul_pos (exp_pos _) (sub_pos.mpr hlt)
      · intro t ht
        have hlt : 1 / A < r t := by rw [← ht₀_eq]; exact hr_mono ht₀_pos (ht₀_pos.trans ht) ht
        exact mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr hlt)
    simpa [ψ, hrx_eq hx] using hψ_pos

private lemma strictConcave_sign_crossing_of_not_const_sign {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ (Ici 0) f) (hf0 : f 0 = 0) (hf_cont : ContinuousOn f (Ici 0))
    (h_not_pos : ¬ ∀ u > (0 : ℝ), 0 < f u) (h_not_neg : ¬ ∀ u > (0 : ℝ), f u < 0) :
    ∃ u₀ > (0 : ℝ), (∀ u ∈ Ioo 0 u₀, 0 < f u) ∧ (∀ u > u₀, f u < 0) := by
  have hex_pos : ∃ uPos > (0 : ℝ), 0 < f uPos := by
    by_contra hnone
    push Not at hnone
    apply h_not_neg
    intro u hu
    rcases (hnone u hu).lt_or_eq with hlt | heq
    · exact hlt
    · have hhalf : 0 < f (u / 2) := by
        have hsc := hf.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu.le) hu.ne
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        simp only [smul_eq_mul, hf0, mul_zero, zero_add, heq, add_zero] at hsc
        rw [show (1 / 2 : ℝ) * u = u / 2 by ring] at hsc
        exact hsc
      exact False.elim ((hnone (u / 2) (half_pos hu)).not_gt hhalf)
  obtain ⟨uPos, huPos_pos, hfuPos⟩ := hex_pos
  have hex_neg : ∃ uNeg > (0 : ℝ), f uNeg < 0 := by
    obtain ⟨u₁, hu₁⟩ := not_forall.mp h_not_pos
    rw [not_imp, not_lt] at hu₁
    rcases hu₁.2.lt_or_eq with hlt | heq
    · exact ⟨u₁, hu₁.1, hlt⟩
    · refine ⟨u₁ + 1, by linarith [hu₁.1], ?_⟩
      have hu₁_pos : 0 < u₁ := hu₁.1
      have hsc := hf.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by linarith : 0 ≤ u₁ + 1))
        (by linarith) (by positivity : 0 < 1 / (u₁ + 1))
        (by positivity : 0 < u₁ / (u₁ + 1)) (by field_simp [show u₁ + 1 ≠ 0 by linarith]; ring)
      have hcomb : u₁ / (u₁ + 1) * (u₁ + 1) = u₁ := div_mul_cancel₀ _ (by linarith)
      simp only [smul_eq_mul, hf0, mul_zero, zero_add] at hsc
      rw [hcomb, heq] at hsc
      by_contra hge
      push Not at hge
      have hnn : 0 ≤ u₁ / (u₁ + 1) * f (u₁ + 1) := mul_nonneg (by positivity) hge
      linarith
  obtain ⟨uNeg, huNeg_pos, hfuNeg⟩ := hex_neg
  have hu_lt : uPos < uNeg := by
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with rfl | hlt
    · linarith
    · have ha : 0 < 1 - uNeg / uPos := sub_pos.mpr ((div_lt_one huPos_pos).mpr hlt)
      have hb : 0 < uNeg / uPos := div_pos huNeg_pos huPos_pos
      have hsc := hf.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr huPos_pos.le) huPos_pos.ne ha hb (by ring)
      have hcomb : uNeg / uPos * uPos = uNeg := div_mul_cancel₀ _ huPos_pos.ne'
      simp only [smul_eq_mul, hf0, mul_zero, zero_add] at hsc
      rw [hcomb] at hsc
      have hpos : 0 < (uNeg / uPos) * f uPos := mul_pos hb hfuPos
      linarith
  obtain ⟨u₀, hu₀_mem, hfu₀⟩ := intermediate_value_Icc' hu_lt.le
    (hf_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr huPos_pos.le)))
    ⟨hfuNeg.le, hfuPos.le⟩
  have hu₀_pos' : 0 < u₀ := by
    rcases hu₀_mem.1.eq_or_lt with rfl | hlt
    · linarith
    · exact huPos_pos.trans hlt
  refine ⟨u₀, hu₀_pos', fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · have ha : 0 < 1 - u / u₀ := sub_pos.mpr ((div_lt_one hu₀_pos').mpr hu.2)
    have hb : 0 < u / u₀ := div_pos hu.1 hu₀_pos'
    have hsc := hf.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu₀_pos'.le) hu₀_pos'.ne ha hb (by ring)
    have hcomb : u / u₀ * u₀ = u := div_mul_cancel₀ _ hu₀_pos'.ne'
    simp only [smul_eq_mul, hf0, hfu₀, mul_zero, zero_add] at hsc
    rwa [hcomb] at hsc
  · have ha : 0 < 1 - u₀ / u := sub_pos.mpr ((div_lt_one (hu₀_pos'.trans hu)).mpr hu)
    have hb : 0 < u₀ / u := div_pos hu₀_pos' (hu₀_pos'.trans hu)
    have hsc := hf.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hu₀_pos'.trans hu).le)
      (hu₀_pos'.trans hu).ne ha hb (by ring)
    have hcomb : u₀ / u * u = u₀ := div_mul_cancel₀ _ (hu₀_pos'.trans hu).ne'
    simp only [smul_eq_mul, hf0, mul_zero, zero_add] at hsc
    rw [hcomb, hfu₀] at hsc
    by_contra hge
    push Not at hge
    have hnn : 0 ≤ (u₀ / u) * f u := mul_nonneg hb.le hge
    linarith

private lemma not_forall_deriv_pos_of_zero_tendsto_zero {ψ ψ' : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Ici 0)) (h0 : ψ 0 = 0) (htop : Tendsto ψ atTop (𝓝 0))
    (hderiv : ∀ t > (0 : ℝ), HasDerivAt ψ (ψ' t) t) :
    ¬ ∀ t > (0 : ℝ), 0 < ψ' t := by
  intro hpos
  have hmono : StrictMonoOn ψ (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t ht).deriv]
    exact hpos t ht
  have h1 : 0 < ψ 1 := by simpa [h0] using hmono self_mem_Ici zero_le_one zero_lt_one
  have hge : ∀ y ≥ (1 : ℝ), ψ 1 ≤ ψ y := fun y hy ↦
    hmono.monotoneOn zero_le_one (zero_le_one.trans hy) hy
  have hlim := ge_of_tendsto htop (eventually_atTop.2 ⟨1, hge⟩)
  linarith

private lemma not_forall_deriv_neg_of_zero_tendsto_zero {ψ ψ' : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Ici 0)) (h0 : ψ 0 = 0) (htop : Tendsto ψ atTop (𝓝 0))
    (hderiv : ∀ t > (0 : ℝ), HasDerivAt ψ (ψ' t) t) :
    ¬ ∀ t > (0 : ℝ), ψ' t < 0 := by
  intro hneg
  have hanti : StrictAntiOn ψ (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t ht).deriv]
    exact hneg t ht
  have h1 : ψ 1 < 0 := by simpa [h0] using hanti self_mem_Ici zero_le_one zero_lt_one
  have hle : ∀ y ≥ (1 : ℝ), ψ y ≤ ψ 1 := fun y hy ↦
    hanti.antitoneOn zero_le_one (zero_le_one.trans hy) hy
  have hlim := le_of_tendsto htop (eventually_atTop.2 ⟨1, hle⟩)
  linarith

private lemma alzer_gamma_half {p x : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) (hx : 0 < x) :
    (p < 1 → (1 - exp (-Gamma (1 + 1 / p) ^ (-p) * x ^ p)) ^ (1 / p) < genErf p x) ∧
    (1 < p → genErf p x < (1 - exp (-Gamma (1 + 1 / p) ^ (-p) * x ^ p)) ^ (1 / p)) := by
  set A := Gamma (1 + 1 / p)
  have hA_pos : 0 < A := Gamma_pos_of_pos (by positivity)
  have hA_eq : p / Gamma (1 / p) = 1 / A := by
    dsimp [A]
    rw [add_comm, Gamma_add_one (one_div_pos.mpr hp0).ne']
    field_simp [hp0.ne', (Gamma_pos_of_pos (one_div_pos.mpr hp0)).ne']
  let h : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else (1 - exp (-s ^ p)) ^ (1 / p)
  let ψ₂ : ℝ → ℝ := fun s ↦ genErf p (A * s) - h s
  have hcont : ContinuousOn ψ₂ (Ici 0) := by
    have hmul_cont : ContinuousOn (fun s : ℝ ↦ genErf p (A * s)) (Ici 0) :=
      (continuousOn_genErf hp0).comp (continuousOn_const.mul continuousOn_id)
        (fun s hs ↦ mul_nonneg hA_pos.le hs)
    exact hmul_cont.sub (continuousOn_alzerBase hp0)
  have h0 : ψ₂ 0 = 0 := by simp [ψ₂, h, genErf_zero]
  have htop : Tendsto ψ₂ atTop (𝓝 0) := by
    have h1 := (tendsto_genErf_atTop hp0).comp (tendsto_const_nhds.pos_mul_atTop hA_pos tendsto_id)
    change Tendsto (fun s ↦ genErf p (A * s) - h s) atTop (𝓝 0)
    simpa [h] using h1.sub (tendsto_alzerBase_atTop hp0)
  let k : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else log (u / (1 - exp (-u)))
  let α : ℝ := (1 - A ^ p) / (1 - 1 / p)
  let f : ℝ → ℝ := fun u ↦ k u - α * u
  have hf_strict : StrictConcaveOn ℝ (Ici 0) f := by
    refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hk := strictConcaveOn_log_div_one_sub_exp.2 hx hy hxy ha hb hab
    dsimp [f]
    simp only [smul_eq_mul] at hk ⊢
    linarith [show a * (-α * x) + b * (-α * y) = -α * (a * x + b * y) by ring]
  have hf0 : f 0 = 0 := by simp [f, k]
  have hf_cont : ContinuousOn f (Ici 0) :=
    continuousOn_log_div_one_sub_exp.sub (continuousOn_const.mul continuousOn_id)
  let ψ₂' : ℝ → ℝ := fun t ↦ exp (-A ^ p * t ^ p) - exp (-t ^ p + (1 - 1 / p) * k (t ^ p))
  have hderiv : ∀ t > (0 : ℝ), HasDerivAt ψ₂ (ψ₂' t) t := fun t ht ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ genErf p (A * s)) (exp (-A ^ p * t ^ p)) t := by
      have hd_lin : HasDerivAt (fun s : ℝ ↦ A * s) A t := by
        simpa using (hasDerivAt_id t).const_mul A
      have hd_erf := (hasDerivAt_genErf hp0 (mul_pos hA_pos ht)).comp t hd_lin
      rw [hA_eq] at hd_erf
      refine hd_erf.congr_deriv ?_
      rw [mul_rpow hA_pos.le ht.le]
      field_simp [hA_pos.ne']
    have hd2 : HasDerivAt h (exp (-t ^ p + (1 - 1 / p) * k (t ^ p))) t := by
      refine (hasDerivAt_alzerBase hp0 ht).congr_deriv ?_
      have htp : 0 < t ^ p := rpow_pos_of_pos ht p
      have hden : 0 < 1 - exp (-t ^ p) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr htp))
      have hdiv : 0 < t ^ p / (1 - exp (-t ^ p)) := div_pos htp hden
      have hk_eq : k (t ^ p) = log (t ^ p / (1 - exp (-t ^ p))) := ite_eq_right (not_le.mpr htp)
      rw [exp_add, hk_eq, mul_comm (1 - 1 / p), ← rpow_def_of_pos hdiv]
    exact hd1.sub hd2
  have h1mp_ne : 1 - 1 / p ≠ 0 := sub_ne_zero.mpr (by
    intro heq
    have : 1 / p = 1 := heq.symm
    rw [one_div, inv_eq_one] at this
    exact hp1 this)
  have hdiff_eq : ∀ t > (0 : ℝ),
      (-A ^ p * t ^ p) - (-t ^ p + (1 - 1 / p) * k (t ^ p)) = -(1 - 1 / p) * f (t ^ p) := by
    intro t _
    have hα : (1 - 1 / p) * α = 1 - A ^ p := mul_div_cancel₀ _ h1mp_ne
    dsimp [f]
    linear_combination -t ^ p * hα
  have hnot_pos : ¬ ∀ u > (0 : ℝ), 0 < f u := by
    intro hall
    rcases lt_or_gt_of_ne h1mp_ne with hlt | hgt
    · refine not_forall_deriv_pos_of_zero_tendsto_zero hcont h0 htop hderiv fun t ht ↦ ?_
      dsimp [ψ₂']
      rw [sub_pos, exp_lt_exp]
      linarith [hdiff_eq t ht, mul_pos (neg_pos.mpr hlt) (hall (t ^ p) (rpow_pos_of_pos ht p))]
    · refine not_forall_deriv_neg_of_zero_tendsto_zero hcont h0 htop hderiv fun t ht ↦ ?_
      dsimp [ψ₂']
      rw [sub_neg, exp_lt_exp]
      linarith [hdiff_eq t ht, mul_pos hgt (hall (t ^ p) (rpow_pos_of_pos ht p))]
  have hnot_neg : ¬ ∀ u > (0 : ℝ), f u < 0 := by
    intro hall
    rcases lt_or_gt_of_ne h1mp_ne with hlt | hgt
    · refine not_forall_deriv_neg_of_zero_tendsto_zero hcont h0 htop hderiv fun t ht ↦ ?_
      dsimp [ψ₂']
      rw [sub_neg, exp_lt_exp]
      linarith [hdiff_eq t ht,
        mul_neg_of_pos_of_neg (neg_pos.mpr hlt) (hall (t ^ p) (rpow_pos_of_pos ht p))]
    · refine not_forall_deriv_pos_of_zero_tendsto_zero hcont h0 htop hderiv fun t ht ↦ ?_
      dsimp [ψ₂']
      rw [sub_pos, exp_lt_exp]
      linarith [hdiff_eq t ht, mul_neg_of_pos_of_neg hgt (hall (t ^ p) (rpow_pos_of_pos ht p))]
  obtain ⟨u₀, hu₀_pos, hu₀_pos_seg, hu₀_neg_seg⟩ :=
    strictConcave_sign_crossing_of_not_const_sign hf_strict hf0 hf_cont hnot_pos hnot_neg
  set y₀ := u₀ ^ (1 / p)
  have hy₀_pos : 0 < y₀ := rpow_pos_of_pos hu₀_pos (1 / p)
  have hy₀_pow : y₀ ^ p = u₀ := by
    dsimp [y₀]
    rw [← rpow_mul hu₀_pos.le, one_div_mul_cancel hp0.ne', rpow_one]
  have hy := div_pos hx hA_pos
  have harg : A * (x / A) = x := mul_div_cancel₀ x hA_pos.ne'
  have hpow_arg : (x / A) ^ p = A ^ (-p) * x ^ p := by
    rw [div_rpow hx.le hA_pos.le, rpow_neg hA_pos.le, div_eq_mul_inv, mul_comm]
  constructor
  · intro hp_lt
    have h1mp_neg : 1 - 1 / p < 0 := sub_neg.mpr (one_lt_one_div hp0 hp_lt)
    have hψ₂_pos : 0 < ψ₂ (x / A) := by
      refine pos_of_deriv_pos_then_neg hy₀_pos hcont h0 htop hderiv ?_ ?_ (x / A) hy
      · intro t ht
        have htp_pos : 0 < t ^ p := rpow_pos_of_pos ht.1 p
        have htp_lt : t ^ p < u₀ := by
          rw [← hy₀_pow]; exact rpow_lt_rpow ht.1.le ht.2 hp0
        have hft := hu₀_pos_seg (t ^ p) ⟨htp_pos, htp_lt⟩
        dsimp [ψ₂']
        rw [sub_pos, exp_lt_exp]
        linarith [hdiff_eq t ht.1, mul_pos (neg_pos.mpr h1mp_neg) hft]
      · intro t ht
        have htp_gt : u₀ < t ^ p := by
          rw [← hy₀_pow]; exact rpow_lt_rpow hy₀_pos.le ht hp0
        have hft := hu₀_neg_seg (t ^ p) htp_gt
        dsimp [ψ₂']
        rw [sub_neg, exp_lt_exp]
        linarith [hdiff_eq t (hy₀_pos.trans ht), mul_neg_of_pos_of_neg (neg_pos.mpr h1mp_neg) hft]
    have hy_not : ¬ x / A ≤ 0 := not_le.mpr hy
    dsimp [ψ₂, h] at hψ₂_pos
    rw [harg, ite_eq_right hy_not, hpow_arg, ← neg_mul] at hψ₂_pos
    linarith
  · intro hp_gt
    have h1mp_pos : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp_gt)).mpr hp_gt)
    have hψ₂_neg : ψ₂ (x / A) < 0 := by
      refine neg_of_deriv_neg_then_pos hy₀_pos hcont h0 htop hderiv ?_ ?_ (x / A) hy
      · intro t ht
        have htp_pos : 0 < t ^ p := rpow_pos_of_pos ht.1 p
        have htp_lt : t ^ p < u₀ := by
          rw [← hy₀_pow]; exact rpow_lt_rpow ht.1.le ht.2 hp0
        have hft := hu₀_pos_seg (t ^ p) ⟨htp_pos, htp_lt⟩
        dsimp [ψ₂']
        rw [sub_neg, exp_lt_exp]
        linarith [hdiff_eq t ht.1, mul_pos h1mp_pos hft]
      · intro t ht
        have htp_gt : u₀ < t ^ p := by
          rw [← hy₀_pow]; exact rpow_lt_rpow hy₀_pos.le ht hp0
        have hft := hu₀_neg_seg (t ^ p) htp_gt
        dsimp [ψ₂']
        rw [sub_pos, exp_lt_exp]
        linarith [hdiff_eq t (hy₀_pos.trans ht), mul_neg_of_pos_of_neg h1mp_pos hft]
    have hy_not : ¬ x / A ≤ 0 := not_le.mpr hy
    dsimp [ψ₂, h] at hψ₂_neg
    rw [harg, ite_eq_right hy_not, hpow_arg, ← neg_mul] at hψ₂_neg
    linarith

/-- **Alzer's inequality (`0 < p < 1`)**: for `0 < p < 1` and `x > 0`,
`(1 - exp (-Γ(1 + 1/p)^(-p) * x^p))^(1/p) < erf_p(x) < (1 - exp (-x^p))^(1/p)`. -/
theorem alzer_genErf_lt_of_lt_one {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx : 0 < x) :
    (1 - exp (-Gamma (1 + 1 / p) ^ (-p) * x ^ p)) ^ (1 / p) < genErf p x ∧
      genErf p x < (1 - exp (-x ^ p)) ^ (1 / p) :=
  ⟨(alzer_gamma_half hp0 hp1.ne hx).1 hp1, (alzer_unit_half hp0 hx).1 hp1⟩

/-- **Alzer's inequality (`1 < p`)**: for `1 < p` and `x > 0`,
`(1 - exp (-x^p))^(1/p) < erf_p(x) < (1 - exp (-Γ(1 + 1/p)^(-p) * x^p))^(1/p)`. -/
theorem alzer_genErf_lt_of_one_lt {p x : ℝ} (hp : 1 < p) (hx : 0 < x) :
    (1 - exp (-x ^ p)) ^ (1 / p) < genErf p x ∧
      genErf p x < (1 - exp (-Gamma (1 + 1 / p) ^ (-p) * x ^ p)) ^ (1 / p) :=
  ⟨(alzer_unit_half (zero_lt_one.trans hp) hx).2 hp,
    (alzer_gamma_half (zero_lt_one.trans hp) hp.ne' hx).2 hp⟩

/-! ### 5. Concrete evaluation and boundary witnesses -/

/-- Positive closed-form witness: `genErf 1 (Real.log 2) = 1 / 2`. -/
theorem genErf_one_log_two : genErf 1 (log 2) = 1 / 2 := by
  rw [genErf_one, exp_neg, exp_log two_pos]
  norm_num

/-- Positive evaluation witness: `0 < genErf 2 1` and `genErf 2 1 < 1`. -/
theorem genErf_two_one_pos : 0 < genErf 2 1 ∧ genErf 2 1 < 1 :=
  ⟨genErf_pos zero_lt_two zero_lt_one, genErf_lt_one zero_lt_two zero_le_one⟩

/-- Negative / boundary parameter witness: at `p = 0`, `genErf 0 x = 0` (`Gamma (1 / 0) = 0`). -/
theorem genErf_zero_param (x : ℝ) : genErf 0 x = 0 := by
  simp [genErf_def]

end Real

end
