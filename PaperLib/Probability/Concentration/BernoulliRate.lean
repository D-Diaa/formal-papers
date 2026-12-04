module

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Stirling

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.Basic

/-!
# Bernoulli Relative Entropy, Binomial Tail Bounds, and Implicit Rate Root

This module develops the binary relative entropy (Kullback–Leibler divergence) `bernoulliKL p x`
between Bernoulli distributions of parameters `p` and `x`, sharp upper and lower binomial tail
bounds in terms of `bernoulliKL`, and the implicit rate root `kappaRoot p τ`, all proved under
standard Lean axioms:

- **Bernoulli relative entropy `bernoulliKL`**:
  `bernoulliKL p x = x * log (x / p) + (1 - x) * log ((1 - x) / (1 - p))`, with endpoint
  evaluations at `0`, `1`, and `p`, nonnegativity on `[0, 1]` for `p ∈ (0, 1)`, strict
  antitonicity on `[0, p]`, strict monotonicity on `[p, 1]`, joint continuity on
  `(0, 1) × [0, 1]`, and the small-argument uniform lower bound `bernoulliKL_uniform_lower`.
- **Binomial tail bounds**:
  - `binomial_real_le_le_exp_bernoulliKL`: lower-tail Chernoff bound
    `Bin(N, p).real {k | k ≤ r} ≤ exp (-N * bernoulliKL p (r / N))` for `r ≤ p * N`, proved via
    the binomial MGF at the optimal nonpositive tilt for `1 ≤ r` and directly at `r = 0`.
  - `exists_pos_stirling_binomial_lower`: Stirling-type lower bound
    `δ * max (r ^ (-1/2)) ((N - r) ^ (-1/2)) * exp (-N * bernoulliKL p (r / N)) ≤
      Bin(N, p).real {k | k ≤ r}` for `1 ≤ r`, `r + 1 ≤ N`, `r ≤ p * N`, using
    `Stirling.sqrt_pi_le_stirlingSeq` and monotonicity of `Stirling.stirlingSeq ∘ Nat.succ`.
- **Implicit rate root `kappaRoot`**:
  For `p ∈ (0, 1)` and `τ ≥ 0`, `kappaRoot p τ` is the unique `κ > τ / p` solving
  `(κ / 2) * bernoulliKL p (τ / κ) = 1` (defaulting to `0` outside), together with strict
  threshold characterizations `lt_kappaRoot_iff` and `kappaRoot_lt_iff`, closed form at `τ = 0`,
  strict monotonicity and divergence to `+∞` in `τ`, joint continuity on `(0, 1) × [0, ∞)`, and
  a concrete non-vacuity witness at `p = 1 / 2`, `τ = 0`.

## Main declarations

- `ProbabilityTheory.bernoulliKL`, `ProbabilityTheory.bernoulliKL_def`,
  `ProbabilityTheory.bernoulliKL_zero`, `ProbabilityTheory.bernoulliKL_one`,
  `ProbabilityTheory.bernoulliKL_self`, `ProbabilityTheory.bernoulliKL_nonneg`,
  `ProbabilityTheory.strictAntiOn_bernoulliKL`, `ProbabilityTheory.strictMonoOn_bernoulliKL`,
  `ProbabilityTheory.continuousOn_bernoulliKL`, `ProbabilityTheory.bernoulliKL_uniform_lower`:
  analytic properties of the Bernoulli relative entropy.
- `ProbabilityTheory.binomial_real_le_le_exp_bernoulliKL`,
  `ProbabilityTheory.exists_pos_stirling_binomial_lower`: upper and Stirling lower binomial tail
  bounds in terms of `bernoulliKL`.
- `ProbabilityTheory.kappaRoot`, `ProbabilityTheory.kappaRoot_gt`,
  `ProbabilityTheory.kappaRoot_spec`, `ProbabilityTheory.lt_kappaRoot_iff`,
  `ProbabilityTheory.kappaRoot_lt_iff`, `ProbabilityTheory.kappaRoot_zero`,
  `ProbabilityTheory.strictMonoOn_kappaRoot`, `ProbabilityTheory.tendsto_kappaRoot_atTop`,
  `ProbabilityTheory.continuousOn_kappaRoot`,
  `ProbabilityTheory.exists_nontrivial_bernoulliRate_witness`: implicit rate root, monotonicity,
  asymptotics, joint continuity, and non-vacuity witness.
-/

public section

open Filter MeasureTheory Real Set
open scoped ProbabilityTheory Topology unitInterval

namespace ProbabilityTheory

/-! ### Bernoulli relative entropy -/

section BernoulliKL

/-- Relative entropy (Kullback–Leibler divergence) `D(Ber(x) ‖ Ber(p))` on `ℝ`, defined as
`x * log (x / p) + (1 - x) * log ((1 - x) / (1 - p))`. -/
noncomputable def bernoulliKL (p x : ℝ) : ℝ :=
  x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p))

/-- Definitional unfolding of `bernoulliKL`. -/
theorem bernoulliKL_def (p x : ℝ) :
    bernoulliKL p x = x * Real.log (x / p) + (1 - x) * Real.log ((1 - x) / (1 - p)) := by rfl

/-- Boundary evaluation of `bernoulliKL` at `x = 0` for `p < 1`. -/
@[simp]
theorem bernoulliKL_zero {p : ℝ} (_hp : 0 < 1 - p) :
    bernoulliKL p 0 = -Real.log (1 - p) := by
  rw [bernoulliKL_def, zero_mul, zero_add, sub_zero, one_mul, one_div, Real.log_inv]

/-- Boundary evaluation of `bernoulliKL` at `x = 1` for `0 < p`. -/
@[simp]
theorem bernoulliKL_one {p : ℝ} (_hp : 0 < p) :
    bernoulliKL p 1 = -Real.log p := by
  rw [bernoulliKL_def, sub_self, zero_mul, add_zero, one_mul, one_div, Real.log_inv]

/-- `bernoulliKL` vanishes along the diagonal `x = p` for `p ∈ (0, 1)`. -/
@[simp]
theorem bernoulliKL_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    bernoulliKL p p = 0 := by
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  rw [bernoulliKL_def, div_self hp0.ne', div_self h1p, Real.log_one, mul_zero, mul_zero, add_zero]

private lemma bernoulliKL_eq_expanded {p x : ℝ} (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) :
    bernoulliKL p x =
      (x * Real.log x - x * Real.log p) +
        ((1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - p)) := by
  rw [bernoulliKL_def]
  have h1 : x * Real.log (x / p) = x * Real.log x - x * Real.log p := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [Real.log_div hx hp0, mul_sub]
  have h2 : (1 - x) * Real.log ((1 - x) / (1 - p)) =
      (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - p) := by
    rcases eq_or_ne (1 - x) 0 with hx | hx
    · simp [hx]
    · rw [Real.log_div hx hp1, mul_sub]
  rw [h1, h2]

/-- Joint continuity of `bernoulliKL` on `(0, 1) × [0, 1]`. -/
theorem continuousOn_bernoulliKL :
    ContinuousOn (fun q : ℝ × ℝ ↦ bernoulliKL q.1 q.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  let g : ℝ × ℝ → ℝ := fun q ↦
    (q.2 * Real.log q.2 - q.2 * Real.log q.1) +
      ((1 - q.2) * Real.log (1 - q.2) - (1 - q.2) * Real.log (1 - q.1))
  have hg : ContinuousOn g (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 * Real.log q.2)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (Real.continuous_mul_log.comp continuous_snd).continuousOn
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 * Real.log q.1)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      continuous_snd.continuousOn.mul
        (Real.continuousOn_log.comp continuous_fst.continuousOn fun q hq ↦ hq.1.1.ne')
    have h3 : ContinuousOn (fun q : ℝ × ℝ ↦ (1 - q.2) * Real.log (1 - q.2))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_snd)).continuousOn
    have h4 : ContinuousOn (fun q : ℝ × ℝ ↦ (1 - q.2) * Real.log (1 - q.1))
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      (continuous_const.sub continuous_snd).continuousOn.mul
        (Real.continuousOn_log.comp (continuous_const.sub continuous_fst).continuousOn
          fun q hq ↦ (sub_pos.mpr hq.1.2).ne')
    exact (h1.sub h2).add (h3.sub h4)
  refine hg.congr fun q hq ↦ ?_
  exact bernoulliKL_eq_expanded hq.1.1.ne' (sub_pos.mpr hq.1.2).ne'

private lemma continuousOn_bernoulliKL_slice {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousOn (bernoulliKL p) (Set.Icc (0 : ℝ) 1) := by
  have hcomp : ContinuousOn (fun x : ℝ ↦ (p, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  exact continuousOn_bernoulliKL.comp hcomp fun x hx ↦ ⟨⟨hp0, hp1⟩, hx⟩

private lemma hasDerivAt_bernoulliKL {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (bernoulliKL p) (Real.log (x / p) - Real.log ((1 - x) / (1 - p))) x := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hlogx : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
  have hmul1 : HasDerivAt (fun y : ℝ ↦ y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul hlogx
  have hterm1 : HasDerivAt (fun y : ℝ ↦ y * Real.log y - y * Real.log p)
      (Real.log x + 1 - Real.log p) x := by
    have hd := hmul1.sub ((hasDerivAt_id x).mul_const (Real.log p))
    refine hd.congr_deriv ?_
    rw [one_mul, one_mul, mul_inv_cancel₀ hx0.ne']
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have hlog1x : HasDerivAt (fun y : ℝ ↦ Real.log (1 - y)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log h1x.ne').comp x hsub
  have hmul2 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y))
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
    hsub.mul hlog1x
  have hterm2 : HasDerivAt (fun y : ℝ ↦ (1 - y) * Real.log (1 - y) - (1 - y) * Real.log (1 - p))
      (-Real.log (1 - x) - 1 + Real.log (1 - p)) x := by
    have hd := hmul2.sub (hsub.mul_const (Real.log (1 - p)))
    refine hd.congr_deriv ?_
    rw [← mul_assoc, mul_inv_cancel₀ h1x.ne']
    ring
  have hsum := hterm1.add hterm2
  have hderiv_eq : (Real.log x + 1 - Real.log p) + (-Real.log (1 - x) - 1 + Real.log (1 - p)) =
      Real.log (x / p) - Real.log ((1 - x) / (1 - p)) := by
    rw [Real.log_div hx0.ne' hp0.ne', Real.log_div h1x.ne' h1p.ne']
    ring
  rw [hderiv_eq] at hsum
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Pi.add_apply]
  exact bernoulliKL_eq_expanded hp0.ne' h1p.ne'

/-- For `p ∈ (0, 1)`, `bernoulliKL p` is strictly decreasing on `[0, p]`. -/
theorem strictAntiOn_bernoulliKL {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictAntiOn (bernoulliKL p) (Set.Icc 0 p) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 p)
    ((continuousOn_bernoulliKL_slice hp0 hp1).mono (Set.Icc_subset_Icc_right hp1.le)) ?_
  rw [interior_Icc]
  intro x hx
  have hx1 : x < 1 := hx.2.trans hp1
  rw [(hasDerivAt_bernoulliKL hp0 hp1 hx.1 hx1).deriv]
  have hxp : x / p < 1 := (div_lt_one hp0).mpr hx.2
  have h1xp : 1 < (1 - x) / (1 - p) := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith [hx.2])
  have hl1 : Real.log (x / p) < 0 := Real.log_neg (div_pos hx.1 hp0) hxp
  have hl2 : 0 < Real.log ((1 - x) / (1 - p)) := Real.log_pos h1xp
  linarith

/-- For `p ∈ (0, 1)`, `bernoulliKL p` is strictly increasing on `[p, 1]`. -/
theorem strictMonoOn_bernoulliKL {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (bernoulliKL p) (Set.Icc p 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc p 1)
    ((continuousOn_bernoulliKL_slice hp0 hp1).mono (Set.Icc_subset_Icc_left hp0.le)) ?_
  rw [interior_Icc]
  intro x hx
  have hx0 : 0 < x := hp0.trans hx.1
  rw [(hasDerivAt_bernoulliKL hp0 hp1 hx0 hx.2).deriv]
  have hxp : 1 < x / p := (one_lt_div hp0).mpr hx.1
  have h1xp : (1 - x) / (1 - p) < 1 :=
    (div_lt_one (sub_pos.mpr hp1)).mpr (by linarith [hx.1])
  have hl1 : 0 < Real.log (x / p) := Real.log_pos hxp
  have hl2 : Real.log ((1 - x) / (1 - p)) < 0 :=
    Real.log_neg (div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hp1)) h1xp
  linarith

/-- Nonnegativity of `bernoulliKL p x` for `p ∈ (0, 1)` and `x ∈ [0, 1]`. -/
theorem bernoulliKL_nonneg {p x : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ bernoulliKL p x := by
  rcases le_total x p with hxp | hpx
  · have hanti := (strictAntiOn_bernoulliKL hp0 hp1).antitoneOn
    simpa [bernoulliKL_self hp0 hp1] using hanti ⟨hx0, hxp⟩ ⟨hp0.le, le_rfl⟩ hxp
  · have hmono := (strictMonoOn_bernoulliKL hp0 hp1).monotoneOn
    simpa [bernoulliKL_self hp0 hp1] using hmono ⟨le_rfl, hp1.le⟩ ⟨hpx, hx1⟩ hpx

private lemma one_sub_mul_log_one_sub_ge_neg {x : ℝ} (hx1 : x < 1) :
    -x ≤ (1 - x) * Real.log (1 - x) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  rw [Real.log_inv] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog h1x.le
  have hcancel : (1 - x) * ((1 - x)⁻¹ - 1) = x := by
    field_simp [h1x.ne']
    ring
  rw [hcancel] at hmul
  linarith

/-- **Uniform small-argument lower bound on `bernoulliKL`**: for all `c₀ > 0` and `ζ > 0`, there
exists `a₀ ∈ (0, 1)` such that for all `p ∈ (0, 1 - c₀]` and `a ∈ [0, a₀]`,
`(1 - ζ) * (-log (1 - p)) ≤ bernoulliKL p (a * p)`. -/
theorem bernoulliKL_uniform_lower {c₀ ζ : ℝ} (_hc₀ : 0 < c₀) (hζ : 0 < ζ) :
    ∃ a₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ p ∈ Set.Ioc (0 : ℝ) (1 - c₀), ∀ a ∈ Set.Icc (0 : ℝ) a₀,
      (1 - ζ) * (-Real.log (1 - p)) ≤ bernoulliKL p (a * p) := by
  let g : ℝ → ℝ := fun a ↦ 2 * a - a * Real.log a
  have hg_cont : ContinuousAt g 0 :=
    ((continuous_const.mul continuous_id).sub Real.continuous_mul_log).continuousAt
  have hg0 : g 0 = 0 := by simp [g]
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.continuousAt_iff.mp hg_cont ζ hζ
  let a₀ : ℝ := min (1 / 2) (δ / 2)
  have ha₀_pos : 0 < a₀ := lt_min (by norm_num) (half_pos hδ_pos)
  have ha₀_lt1 : a₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨a₀, ⟨ha₀_pos, ha₀_lt1⟩, fun p hp a ha ↦ ?_⟩
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2.trans_lt (by linarith)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1p_lt1 : 1 - p < 1 := by linarith
  have hL_pos : 0 < -Real.log (1 - p) := neg_pos.mpr (Real.log_neg h1p_pos h1p_lt1)
  have ha_lt1 : a < 1 := ha.2.trans_lt ha₀_lt1
  have hga_lt : g a < ζ := by
    have hdist : dist a 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ha.1]
      exact ha.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ_pos))
    have hres := hδ_lt hdist
    rw [hg0, Real.dist_eq, sub_zero] at hres
    exact (le_abs_self (g a)).trans_lt hres
  have h1z_le : 1 - ζ ≤ 1 - 2 * a + a * Real.log a := by
    dsimp only [g] at hga_lt
    linarith
  have hmain_1 : (1 - ζ) * (-Real.log (1 - p)) ≤
      (1 - 2 * a + a * Real.log a) * (-Real.log (1 - p)) :=
    mul_le_mul_of_nonneg_right h1z_le hL_pos.le
  rcases ha.1.eq_or_lt with rfl | ha_pos
  · rw [zero_mul, bernoulliKL_zero h1p_pos]
    have hle1 : 1 - ζ ≤ 1 := by linarith
    calc
      (1 - ζ) * (-Real.log (1 - p)) ≤ 1 * (-Real.log (1 - p)) :=
        mul_le_mul_of_nonneg_right hle1 hL_pos.le
      _ = -Real.log (1 - p) := one_mul _
  · have hap0 : 0 < a * p := mul_pos ha_pos hp0
    have hap1 : a * p < 1 := by nlinarith
    have h1ap : 0 < 1 - a * p := sub_pos.mpr hap1
    have hdiv_ap : a * p / p = a := by field_simp [hp0.ne']
    have hlog_div_1ap : Real.log ((1 - a * p) / (1 - p)) =
        Real.log (1 - a * p) - Real.log (1 - p) :=
      Real.log_div h1ap.ne' h1p_pos.ne'
    have hkl_eq : bernoulliKL p (a * p) =
        (1 - a * p) * (-Real.log (1 - p)) + (1 - a * p) * Real.log (1 - a * p) +
          a * p * Real.log a := by
      rw [bernoulliKL_def, hdiv_ap, hlog_div_1ap]
      ring
    have hterm1 : -Real.log (1 - p) * (1 - a) ≤ (1 - a * p) * (-Real.log (1 - p)) := by
      have hap_le : a * p ≤ a := mul_le_of_le_one_right ha_pos.le hp1.le
      have h1_le : 1 - a ≤ 1 - a * p := by linarith
      nlinarith
    have hterm2 : -(a * p) ≤ (1 - a * p) * Real.log (1 - a * p) :=
      one_sub_mul_log_one_sub_ge_neg hap1
    have hp_le_L : p ≤ -Real.log (1 - p) := by
      linarith [Real.log_le_sub_one_of_pos h1p_pos]
    have hloga_neg : Real.log a - 1 ≤ 0 := by
      linarith [Real.log_neg ha_pos ha_lt1]
    have hterm3 : a * (-Real.log (1 - p)) * (Real.log a - 1) ≤ a * p * (Real.log a - 1) := by
      have hmul := mul_le_mul_of_nonpos_right hp_le_L hloga_neg
      have hmul2 := mul_le_mul_of_nonneg_left hmul ha_pos.le
      linarith
    calc
      (1 - ζ) * (-Real.log (1 - p))
        ≤ (1 - 2 * a + a * Real.log a) * (-Real.log (1 - p)) := hmain_1
      _ = -Real.log (1 - p) * (1 - a) + a * (-Real.log (1 - p)) * (Real.log a - 1) := by ring
      _ ≤ (1 - a * p) * (-Real.log (1 - p)) + a * p * (Real.log a - 1) := by linarith
      _ = (1 - a * p) * (-Real.log (1 - p)) - a * p + a * p * Real.log a := by ring
      _ ≤ bernoulliKL p (a * p) := by rw [hkl_eq]; linarith

end BernoulliKL

/-! ### Binomial lower-tail upper and Stirling lower bounds -/

section BinomialBounds

/-- **Upper bound on the binomial lower tail in terms of `bernoulliKL`**: for `0 < p < 1`,
`0 < N`, and `r ≤ p * N`, `Bin(N, p).real {k | k ≤ r} ≤ exp (-N * bernoulliKL p (r / N))`. -/
theorem binomial_real_le_le_exp_bernoulliKL {p : unitInterval} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) {N r : ℕ} (hN : 0 < N) (hr : (r : ℝ) ≤ (p : ℝ) * N) :
    Bin(N, p).real {k : ℕ | k ≤ r} ≤ Real.exp (-(N : ℝ) * bernoulliKL (p : ℝ) ((r : ℝ) / N)) := by
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hset : ({k : ℕ | k ≤ 0} : Set ℕ) = {0} := by ext k; simp
    rw [hset, binomial_real_zero, Nat.cast_zero, zero_div, bernoulliKL_zero h1p]
    have harg : -(N : ℝ) * -Real.log (1 - (p : ℝ)) = (N : ℝ) * Real.log (1 - (p : ℝ)) := by ring
    rw [harg, Real.exp_nat_mul, Real.exp_log h1p]
  · have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let x : ℝ := (r : ℝ) / N
    have hx0 : 0 < x := div_pos (Nat.cast_pos.mpr hr_pos) hNr
    have hxp : x ≤ (p : ℝ) := (div_le_iff₀ hNr).mpr hr
    have hx1 : x < 1 := hxp.trans_lt hp1
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    let t : ℝ := Real.log (x * (1 - (p : ℝ)) / ((1 - x) * (p : ℝ)))
    have hratio_pos : 0 < x * (1 - (p : ℝ)) / ((1 - x) * (p : ℝ)) := by positivity
    have hratio_le : x * (1 - (p : ℝ)) / ((1 - x) * (p : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have ht_le : t ≤ 0 := Real.log_nonpos hratio_pos.le hratio_le
    have hmap_eq : Bin(N, p).real {k : ℕ | k ≤ r} = Bin(ℝ, N, p).real {y : ℝ | y ≤ (r : ℝ)} := by
      change _ = (Bin(N, p).map (Nat.cast : ℕ → ℝ)).real (Set.Iic (r : ℝ))
      rw [MeasureTheory.map_measureReal_apply Measurable.of_discrete measurableSet_Iic]
      congr 1; ext k; simp
    have hchernoff := measure_le_le_exp_mul_mgf (μ := Bin(ℝ, N, p)) (X := id)
      (r : ℝ) ht_le (integrable_map_cast_binomial _)
    have hmgf : mgf id Bin(ℝ, N, p) t = ((1 - (p : ℝ)) / (1 - x)) ^ N := by
      rw [TauCeti.Probability.mgf_id_map_cast_binomial]
      congr 1
      have hexpt : Real.exp t = x * (1 - (p : ℝ)) / ((1 - x) * (p : ℝ)) := Real.exp_log hratio_pos
      rw [hexpt]
      field_simp [hp0.ne', h1x.ne']
      ring
    have hr_eq : (r : ℝ) = (N : ℝ) * x := by
      dsimp only [x]; field_simp [hNr.ne']
    have hexp_mgf : ((1 - (p : ℝ)) / (1 - x)) ^ N =
        Real.exp ((N : ℝ) * Real.log ((1 - (p : ℝ)) / (1 - x))) := by
      rw [Real.exp_nat_mul, Real.exp_log (div_pos h1p h1x)]
    have hlog_symm : Real.log ((1 - (p : ℝ)) / (1 - x)) = -Real.log ((1 - x) / (1 - (p : ℝ))) := by
      rw [← Real.log_inv ((1 - x) / (1 - (p : ℝ))), inv_div]
    have ht_split : t = Real.log (x / (p : ℝ)) - Real.log ((1 - x) / (1 - (p : ℝ))) := by
      dsimp only [t]
      have heq : x * (1 - (p : ℝ)) / ((1 - x) * (p : ℝ)) =
          (x / (p : ℝ)) / ((1 - x) / (1 - (p : ℝ))) := by
        field_simp [hp0.ne', h1x.ne', h1p.ne']
      rw [heq, Real.log_div (div_pos hx0 hp0).ne' (div_pos h1x h1p).ne']
    rw [hmap_eq]
    calc
      Bin(ℝ, N, p).real {y : ℝ | y ≤ (r : ℝ)}
        ≤ Real.exp (-t * (r : ℝ)) * mgf id Bin(ℝ, N, p) t := hchernoff
      _ = Real.exp (-t * ((N : ℝ) * x) + (N : ℝ) * Real.log ((1 - (p : ℝ)) / (1 - x))) := by
          rw [hmgf, hexp_mgf, ← Real.exp_add, hr_eq]
      _ = Real.exp (-(N : ℝ) * bernoulliKL (p : ℝ) x) := by
          congr 1
          rw [hlog_symm, ht_split, bernoulliKL_def]
          ring

private lemma stirlingSeq_le_exp_div_sqrt_two {k : ℕ} (hk : 1 ≤ k) :
    Stirling.stirlingSeq k ≤ Real.exp 1 / √2 := by
  cases k with
  | zero => omega
  | succ m =>
    calc
      Stirling.stirlingSeq (m + 1) = (Stirling.stirlingSeq ∘ Nat.succ) m := rfl
      _ ≤ (Stirling.stirlingSeq ∘ Nat.succ) 0 := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
      _ = Real.exp 1 / √2 := Stirling.stirlingSeq_one

private lemma factorial_le_stirling_upper {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hden_pos : 0 < √(2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
  have hseq := stirlingSeq_le_exp_div_sqrt_two hk
  rw [Stirling.stirlingSeq, div_le_iff₀ hden_pos] at hseq
  have hsqrt : √(2 : ℝ) * √(2 * (k : ℝ)) = 2 * √(k : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * (2 * k) = 2 ^ 2 * k by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hmul : (Real.exp 1 / √2) * (√(2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k) =
      Real.exp 1 * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
    have hs2 : √(2 : ℝ) ≠ 0 := by positivity
    calc
      (Real.exp 1 / √2) * (√(2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k)
        = Real.exp 1 * ((√2 * √(2 * (k : ℝ))) / 2) * ((k : ℝ) / Real.exp 1) ^ k := by
          field_simp [hs2]
          rw [sq_sqrt (by norm_num)]
      _ = Real.exp 1 * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
          rw [hsqrt]
          ring
  linarith

/-- **Stirling-type lower bound on the binomial lower tail**: there exists a universal constant
`δ > 0` such that for all `p ∈ (0, 1)` and `1 ≤ r`, `r + 1 ≤ N` with `r ≤ p * N`,
`δ * max (r ^ (-1/2)) ((N - r) ^ (-1/2)) * exp (-N * bernoulliKL p (r / N)) ≤
  Bin(N, p).real {k | k ≤ r}`. -/
theorem exists_pos_stirling_binomial_lower :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (p : unitInterval), 0 < (p : ℝ) → (p : ℝ) < 1 → ∀ (N r : ℕ),
        1 ≤ r → r + 1 ≤ N → (r : ℝ) ≤ (p : ℝ) * N →
          δ * max ((r : ℝ) ^ (-(1 / 2 : ℝ))) (((N - r : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.exp (-(N : ℝ) * bernoulliKL (p : ℝ) ((r : ℝ) / N)) ≤
              Bin(N, p).real {k : ℕ | k ≤ r} := by
  refine ⟨√(2 * Real.pi) / (Real.exp 1) ^ 2, by positivity,
    fun p hp0 hp1 N r hr1 hrN _hrp ↦ ?_⟩
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hr_le_N : r ≤ N := by omega
  have hNr1 : 1 ≤ N - r := by omega
  have hN1 : 1 ≤ N := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hNr_pos : (0 : ℝ) < (N - r : ℕ) := Nat.cast_pos.mpr hNr1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_eq : r + (N - r) = N := Nat.add_sub_of_le hr_le_N
  have hN_real : (N : ℝ) = (r : ℝ) + ((N - r : ℕ) : ℝ) := by exact_mod_cast hN_eq.symm
  have hlow := Stirling.le_factorial_stirling N
  have hup_r := factorial_le_stirling_upper hr1
  have hup_Nr := factorial_le_stirling_upper hNr1
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hden_pos : 0 < (r.factorial : ℝ) * ((N - r).factorial : ℝ) := by positivity
  have hchoose_eq : (N.choose r : ℝ) =
      (N.factorial : ℝ) / ((r.factorial : ℝ) * ((N - r).factorial : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hr_le_N
    rw [mul_assoc] at hnat
    have hcast : (N.choose r : ℝ) * ((r.factorial : ℝ) * ((N - r).factorial : ℝ)) =
        (N.factorial : ℝ) := by
      exact_mod_cast hnat
    exact eq_div_of_mul_eq hden_pos.ne' hcast
  have hup_prod : (r.factorial : ℝ) * ((N - r).factorial : ℝ) ≤
      (Real.exp 1) ^ 2 * (√(r : ℝ) * √((N - r : ℕ) : ℝ)) *
        (((r : ℝ) ^ r * ((N - r : ℕ) : ℝ) ^ (N - r)) / (Real.exp 1) ^ N) := by
    have hpowe : (Real.exp 1) ^ N = (Real.exp 1) ^ r * (Real.exp 1) ^ (N - r) := by
      rw [← pow_add, hN_eq]
    calc
      (r.factorial : ℝ) * ((N - r).factorial : ℝ)
        ≤ (Real.exp 1 * √(r : ℝ) * ((r : ℝ) / Real.exp 1) ^ r) *
            (Real.exp 1 * √((N - r : ℕ) : ℝ) * (((N - r : ℕ) : ℝ) / Real.exp 1) ^ (N - r)) :=
          mul_le_mul hup_r hup_Nr (by positivity) (by positivity)
      _ = (Real.exp 1) ^ 2 * (√(r : ℝ) * √((N - r : ℕ) : ℝ)) *
            (((r : ℝ) ^ r * ((N - r : ℕ) : ℝ) ^ (N - r)) / (Real.exp 1) ^ N) := by
          rw [div_pow, div_pow, hpowe]
          ring
  have hchoose_ge :
      (√(2 * Real.pi) / (Real.exp 1) ^ 2) * √((N : ℝ) / ((r : ℝ) * ((N - r : ℕ) : ℝ))) *
        ((N : ℝ) ^ N / ((r : ℝ) ^ r * ((N - r : ℕ) : ℝ) ^ (N - r))) ≤ (N.choose r : ℝ) := by
    rw [hchoose_eq, le_div_iff₀ hden_pos]
    calc
      (√(2 * Real.pi) / (Real.exp 1) ^ 2) * √((N : ℝ) / ((r : ℝ) * ((N - r : ℕ) : ℝ))) *
          ((N : ℝ) ^ N / ((r : ℝ) ^ r * ((N - r : ℕ) : ℝ) ^ (N - r))) *
          ((r.factorial : ℝ) * ((N - r).factorial : ℝ))
        ≤ (√(2 * Real.pi) / (Real.exp 1) ^ 2) * √((N : ℝ) / ((r : ℝ) * ((N - r : ℕ) : ℝ))) *
            ((N : ℝ) ^ N / ((r : ℝ) ^ r * ((N - r : ℕ) : ℝ) ^ (N - r))) *
            ((Real.exp 1) ^ 2 * (√(r : ℝ) * √((N - r : ℕ) : ℝ)) *
              (((r : ℝ) ^ r * ((N - r : ℕ) : ℝ) ^ (N - r)) / (Real.exp 1) ^ N)) := by
          gcongr
      _ = √(2 * Real.pi * N) * ((N : ℝ) / Real.exp 1) ^ N := by
          have hsqrt_num : √(2 * Real.pi * N) = √(2 * Real.pi) * √(N : ℝ) :=
            Real.sqrt_mul (by positivity) (N : ℝ)
          have hsqrt_div : √((N : ℝ) / ((r : ℝ) * ((N - r : ℕ) : ℝ))) *
              (√(r : ℝ) * √((N - r : ℕ) : ℝ)) = √(N : ℝ) := by
            rw [Real.sqrt_div hN_pos.le, Real.sqrt_mul hr_pos.le]
            field_simp [(Real.sqrt_pos.mpr hr_pos).ne', (Real.sqrt_pos.mpr hNr_pos).ne']
          rw [hsqrt_num, ← hsqrt_div, div_pow]
          field_simp [he_pos.ne', hr_pos.ne', hNr_pos.ne']
      _ ≤ (N.factorial : ℝ) := hlow
  have hsqrt_max :
      max ((r : ℝ) ^ (-(1 / 2 : ℝ))) (((N - r : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        √((N : ℝ) / ((r : ℝ) * ((N - r : ℕ) : ℝ))) := by
    have hsplit : (N : ℝ) / ((r : ℝ) * ((N - r : ℕ) : ℝ)) =
        1 / ((N - r : ℕ) : ℝ) + 1 / (r : ℝ) := by
      rw [hN_real]
      field_simp [hr_pos.ne', hNr_pos.ne']
    have hr_inv : (r : ℝ) ^ (-(1 / 2 : ℝ)) = √(1 / (r : ℝ)) := by
      rw [Real.rpow_neg hr_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one,
        one_div]
    have hNr_inv : ((N - r : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = √(1 / ((N - r : ℕ) : ℝ)) := by
      rw [Real.rpow_neg hNr_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one,
        one_div]
    rw [hr_inv, hNr_inv, hsplit]
    exact max_le (Real.sqrt_le_sqrt (by linarith [div_pos one_pos hNr_pos]))
      (Real.sqrt_le_sqrt (by linarith [div_pos one_pos hr_pos]))
  have hexp_kl : Real.exp (-(N : ℝ) * bernoulliKL (p : ℝ) ((r : ℝ) / N)) =
      ((N : ℝ) ^ N / ((r : ℝ) ^ r * ((N - r : ℕ) : ℝ) ^ (N - r))) *
        (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (N - r) := by
    have h1sub : 1 - (r : ℝ) / N = ((N - r : ℕ) : ℝ) / N := by
      rw [hN_real]
      field_simp [hN_pos.ne']
      ring
    have harg : -(N : ℝ) * bernoulliKL (p : ℝ) ((r : ℝ) / N) =
        (r : ℝ) * Real.log ((p : ℝ) * N / r) +
          ((N - r : ℕ) : ℝ) * Real.log ((1 - (p : ℝ)) * N / ((N - r : ℕ) : ℝ)) := by
      rw [bernoulliKL_def, h1sub]
      have hl1 : Real.log (((r : ℝ) / N) / (p : ℝ)) = -Real.log ((p : ℝ) * N / r) := by
        rw [← Real.log_inv, inv_div]
        congr 1
        field_simp [hN_pos.ne', hr_pos.ne', hp0.ne']
      have hl2 : Real.log ((((N - r : ℕ) : ℝ) / N) / (1 - (p : ℝ))) =
          -Real.log ((1 - (p : ℝ)) * N / ((N - r : ℕ) : ℝ)) := by
        rw [← Real.log_inv, inv_div]
        congr 1
        field_simp [hN_pos.ne', hNr_pos.ne', h1p.ne']
      rw [hl1, hl2]
      field_simp [hN_pos.ne']
      ring
    have hpowN : (N : ℝ) ^ N = (N : ℝ) ^ r * (N : ℝ) ^ (N - r) := by
      rw [← pow_add, hN_eq]
    rw [harg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by positivity), Real.exp_log (by positivity), div_pow, div_pow, mul_pow,
      mul_pow, hpowN]
    field_simp [hr_pos.ne', hNr_pos.ne']
  have htail_ge : (N.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (N - r) ≤
      Bin(N, p).real {k : ℕ | k ≤ r} := by
    rw [← binomial_real_singleton]
    exact measureReal_mono (fun k hk ↦ by simp only [Set.mem_singleton_iff] at hk; exact hk.le)
  calc
    (√(2 * Real.pi) / (Real.exp 1) ^ 2) *
        max ((r : ℝ) ^ (-(1 / 2 : ℝ))) (((N - r : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
        Real.exp (-(N : ℝ) * bernoulliKL (p : ℝ) ((r : ℝ) / N))
      ≤ (√(2 * Real.pi) / (Real.exp 1) ^ 2) * √((N : ℝ) / ((r : ℝ) * ((N - r : ℕ) : ℝ))) *
          (((N : ℝ) ^ N / ((r : ℝ) ^ r * ((N - r : ℕ) : ℝ) ^ (N - r))) *
            (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (N - r)) := by
        rw [hexp_kl]
        gcongr
    _ = ((√(2 * Real.pi) / (Real.exp 1) ^ 2) * √((N : ℝ) / ((r : ℝ) * ((N - r : ℕ) : ℝ))) *
          ((N : ℝ) ^ N / ((r : ℝ) ^ r * ((N - r : ℕ) : ℝ) ^ (N - r)))) *
          ((p : ℝ) ^ r * (1 - (p : ℝ)) ^ (N - r)) := by ring
    _ ≤ (N.choose r : ℝ) * ((p : ℝ) ^ r * (1 - (p : ℝ)) ^ (N - r)) := by gcongr
    _ = (N.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (N - r) := by ring
    _ ≤ Bin(N, p).real {k : ℕ | k ≤ r} := htail_ge

end BinomialBounds

/-! ### Implicit rate root `kappaRoot` -/

section KappaRoot

private noncomputable def kappaObj (p τ κ : ℝ) : ℝ :=
  (κ / 2) * bernoulliKL p (τ / κ)

private lemma continuousOn_kappaObj {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ : 0 ≤ τ) :
    ContinuousOn (kappaObj p τ) (Set.Ioi (τ / p)) := by
  have hcomp : ContinuousOn (fun κ : ℝ ↦ (p, τ / κ)) (Set.Ioi (τ / p)) :=
    continuous_const.continuousOn.prodMk
      (continuousOn_const.div continuousOn_id fun κ hκ ↦
        (lt_of_le_of_lt (div_nonneg hτ hp0.le) hκ).ne')
  have hmaps : Set.MapsTo (fun κ : ℝ ↦ (p, τ / κ)) (Set.Ioi (τ / p))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro κ hκ
    have hκ_pos : 0 < κ := lt_of_le_of_lt (div_nonneg hτ hp0.le) hκ
    have hdiv_lt_p : τ / κ < p := (div_lt_iff₀ hκ_pos).mpr (by
      linarith [(div_lt_iff₀ hp0).mp hκ])
    exact ⟨⟨hp0, hp1⟩, ⟨div_nonneg hτ hκ_pos.le, hdiv_lt_p.le.trans hp1.le⟩⟩
  exact (continuousOn_id.div_const 2).mul (continuousOn_bernoulliKL.comp hcomp hmaps)

private lemma hasDerivAt_kappaObj {p τ κ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ : 0 ≤ τ)
    (hκ : τ / p < κ) :
    HasDerivAt (kappaObj p τ) ((1 / 2 : ℝ) * Real.log ((1 - τ / κ) / (1 - p))) κ := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hκ_pos : 0 < κ := lt_of_le_of_lt (div_nonneg hτ hp0.le) hκ
  have hτ_lt_pκ : τ < p * κ := by linarith [(div_lt_iff₀ hp0).mp hκ]
  have hτ_lt_κ : τ < κ := hτ_lt_pκ.trans_le (mul_le_of_le_one_left hκ_pos.le hp1.le)
  have hκτ_pos : 0 < κ - τ := sub_pos.mpr hτ_lt_κ
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · have hfn : ∀ y ∈ Set.Ioi (0 : ℝ), kappaObj p 0 y =
        (y / 2) * (-Real.log (1 - p)) := fun y _hy ↦ by
      dsimp only [kappaObj]
      rw [zero_div, bernoulliKL_zero h1p]
    have hderiv : HasDerivAt (fun y : ℝ ↦ (y / 2) * (-Real.log (1 - p)))
        ((1 / 2 : ℝ) * Real.log ((1 - 0 / κ) / (1 - p))) κ := by
      have hid := ((hasDerivAt_id κ).div_const 2).mul_const (-Real.log (1 - p))
      simpa [zero_div, sub_zero, one_div, Real.log_inv] using hid
    exact hderiv.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hκ_pos) hfn)
  · have hfn : ∀ y ∈ Set.Ioi τ, kappaObj p τ y =
        (τ / 2) * Real.log (τ / (y * p)) +
          ((y - τ) / 2) * Real.log ((y - τ) / (y * (1 - p))) := fun y hy ↦ by
      have hy_pos : 0 < y := hτ_pos.trans hy
      dsimp only [kappaObj, bernoulliKL]
      have h1 : (y / 2) * ((τ / y) * Real.log ((τ / y) / p)) =
          (τ / 2) * Real.log (τ / (y * p)) := by
        rw [div_div]
        field_simp [hy_pos.ne']
      have h2 : (y / 2) * ((1 - τ / y) * Real.log ((1 - τ / y) / (1 - p))) =
          ((y - τ) / 2) * Real.log ((y - τ) / (y * (1 - p))) := by
        have hsub : 1 - τ / y = (y - τ) / y := by field_simp [hy_pos.ne']
        rw [hsub, div_div]
        field_simp [hy_pos.ne']
      rw [mul_add, h1, h2]
    have hd1 : HasDerivAt (fun y : ℝ ↦ (τ / 2) * Real.log (τ / (y * p)))
        (-(τ / (2 * κ))) κ := by
      have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (τ / (y * p))) (-κ⁻¹) κ := by
        have h1 : ∀ᶠ y in 𝓝 κ, Real.log (τ / (y * p)) = Real.log τ - Real.log p - Real.log y :=
          Filter.eventually_of_mem (Ioi_mem_nhds hκ_pos) fun y hy ↦ by
            rw [Real.log_div hτ_pos.ne' (mul_pos hy hp0).ne', Real.log_mul hy.ne' hp0.ne']
            ring
        exact ((Real.hasDerivAt_log hκ_pos.ne').const_sub _).congr_of_eventuallyEq h1
      convert hlog.const_mul (τ / 2) using 1
      ring
    have hd2 : HasDerivAt (fun y : ℝ ↦ ((y - τ) / 2) * Real.log ((y - τ) / (y * (1 - p))))
        ((1 / 2) * Real.log ((1 - τ / κ) / (1 - p)) + τ / (2 * κ)) κ := by
      have hlin : HasDerivAt (fun y : ℝ ↦ (y - τ) / 2) (1 / 2) κ := by
        simpa using ((hasDerivAt_id κ).sub_const τ).div_const 2
      have hlog : HasDerivAt (fun y : ℝ ↦ Real.log ((y - τ) / (y * (1 - p))))
          ((κ - τ)⁻¹ - κ⁻¹) κ := by
        have h1 : ∀ᶠ y in 𝓝 κ, Real.log ((y - τ) / (y * (1 - p))) =
            Real.log (y - τ) - Real.log y - Real.log (1 - p) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hτ_lt_κ) fun y hy ↦ by
            have hy_pos : 0 < y := hτ_pos.trans hy
            rw [Real.log_div (sub_pos.mpr hy).ne' (mul_pos hy_pos h1p).ne',
              Real.log_mul hy_pos.ne' h1p.ne']
            ring
        have hd_sub := ((Real.hasDerivAt_log hκτ_pos.ne').comp κ
          ((hasDerivAt_id κ).sub_const τ)).sub (Real.hasDerivAt_log hκ_pos.ne')
        simpa [one_mul, sub_zero] using (hd_sub.sub_const _).congr_of_eventuallyEq h1
      have hmul := hlin.mul hlog
      have hrat : (κ - τ) / (κ * (1 - p)) = (1 - τ / κ) / (1 - p) := by
        field_simp [hκ_pos.ne', h1p.ne']
      have halg : (1 / 2) * Real.log ((κ - τ) / (κ * (1 - p))) +
          ((κ - τ) / 2) * ((κ - τ)⁻¹ - κ⁻¹) =
          (1 / 2) * Real.log ((1 - τ / κ) / (1 - p)) + τ / (2 * κ) := by
        rw [hrat]
        field_simp [hκτ_pos.ne', hκ_pos.ne']
        ring
      rwa [halg] at hmul
    have hsum := hd1.add hd2
    have hval : -(τ / (2 * κ)) + ((1 / 2) * Real.log ((1 - τ / κ) / (1 - p)) + τ / (2 * κ)) =
        (1 / 2) * Real.log ((1 - τ / κ) / (1 - p)) := by ring
    rw [hval] at hsum
    exact hsum.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hτ_lt_κ) hfn)

private lemma strictMonoOn_kappaObj {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ : 0 ≤ τ) :
    StrictMonoOn (kappaObj p τ) (Set.Ioi (τ / p)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (τ / p)) (continuousOn_kappaObj hp0 hp1 hτ) ?_
  rw [interior_Ioi]
  intro κ hκ
  rw [(hasDerivAt_kappaObj hp0 hp1 hτ hκ).deriv]
  have hκ_pos : 0 < κ := lt_of_le_of_lt (div_nonneg hτ hp0.le) hκ
  have hdiv_lt : τ / κ < p := (div_lt_iff₀ hκ_pos).mpr (by
    linarith [(div_lt_iff₀ hp0).mp hκ])
  have hgt1 : 1 < (1 - τ / κ) / (1 - p) :=
    (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  exact mul_pos (by norm_num) (Real.log_pos hgt1)

private lemma exists_unique_kappaRoot {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ : 0 ≤ τ) :
    ∃! κ : ℝ, τ / p < κ ∧ kappaObj p τ κ = 1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hkl_mid_pos : 0 < bernoulliKL p (p / 2) := by
    have hlt := (strictAntiOn_bernoulliKL hp0 hp1)
      ⟨by positivity, by linarith⟩ ⟨hp0.le, le_rfl⟩ (by linarith : p / 2 < p)
    simpa [bernoulliKL_self hp0 hp1] using hlt
  let κ_hi : ℝ := max (2 * τ / p + 1) (2 / bernoulliKL p (p / 2) + 1)
  have hκ_hi_gt : τ / p < κ_hi := by
    have h0 : 0 ≤ τ / p := div_nonneg hτ hp0.le
    have h1 : τ / p < 2 * τ / p + 1 := by rw [mul_div_assoc]; linarith
    exact h1.trans_le (le_max_left _ _)
  have hκ_hi_pos : 0 < κ_hi := lt_of_le_of_lt (div_nonneg hτ hp0.le) hκ_hi_gt
  have hκ_hi_val : 1 < kappaObj p τ κ_hi := by
    have h2τ : 2 * τ / p < κ_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hdiv_le : τ / κ_hi ≤ p / 2 := (div_le_iff₀ hκ_hi_pos).mpr (by
      have hmul := (div_lt_iff₀ hp0).mp h2τ
      linarith)
    have hkl_ge : bernoulliKL p (p / 2) ≤ bernoulliKL p (τ / κ_hi) :=
      (strictAntiOn_bernoulliKL hp0 hp1).antitoneOn
        ⟨div_nonneg hτ hκ_hi_pos.le, hdiv_le.trans (by linarith)⟩
        ⟨by positivity, by linarith⟩ hdiv_le
    have hκ_hi_big : 2 / bernoulliKL p (p / 2) < κ_hi :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h1_lt : 1 < (κ_hi / 2) * bernoulliKL p (p / 2) := by
      have hmul := (div_lt_iff₀ hkl_mid_pos).mp hκ_hi_big
      linarith
    calc
      1 < (κ_hi / 2) * bernoulliKL p (p / 2) := h1_lt
      _ ≤ (κ_hi / 2) * bernoulliKL p (τ / κ_hi) := by gcongr
  have hκ_lo_ex : ∃ κ_lo : ℝ, τ / p < κ_lo ∧ κ_lo < κ_hi ∧ kappaObj p τ κ_lo < 1 := by
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · have hL : 0 < -Real.log (1 - p) := neg_pos.mpr (Real.log_neg h1p (by linarith))
      let κ₁ : ℝ := min (1 / (-Real.log (1 - p))) (κ_hi / 2)
      have hκ₁_pos : 0 < κ₁ := lt_min (div_pos one_pos hL) (half_pos hκ_hi_pos)
      refine ⟨κ₁, by simpa [zero_div], (min_le_right _ _).trans_lt (half_lt_self hκ_hi_pos), ?_⟩
      dsimp only [kappaObj]
      rw [zero_div, bernoulliKL_zero h1p]
      have hle : κ₁ ≤ 1 / (-Real.log (1 - p)) := min_le_left _ _
      have hmul : κ₁ * (-Real.log (1 - p)) ≤ 1 := (le_div_iff₀ hL).mp hle
      linarith
    · have hcont : ContinuousWithinAt (bernoulliKL p) (Set.Icc 0 p) p :=
        (continuousOn_bernoulliKL_slice hp0 hp1).continuousWithinAt ⟨hp0.le, hp1.le⟩ |>.mono
          (Set.Icc_subset_Icc_right hp1.le)
      have hlim := Metric.continuousWithinAt_iff.mp hcont (1 / (2 * κ_hi))
        (by positivity)
      obtain ⟨δ, hδ_pos, hδ_lt⟩ := hlim
      let x₀ : ℝ := max (p / 2) (p - δ / 2)
      have hx₀_pos : 0 < x₀ := lt_of_lt_of_le (half_pos hp0) (le_max_left _ _)
      have hx₀_lt_p : x₀ < p := max_lt (half_lt_self hp0) (sub_lt_self p (half_pos hδ_pos))
      have hkl_x₀ : bernoulliKL p x₀ < 1 / (2 * κ_hi) := by
        have hdist : dist x₀ p < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hx₀_lt_p)]
          have : p - δ / 2 ≤ x₀ := le_max_right _ _
          linarith
        have hres := hδ_lt ⟨hx₀_pos.le, hx₀_lt_p.le⟩ hdist
        rw [bernoulliKL_self hp0 hp1, Real.dist_eq, sub_zero] at hres
        exact (le_abs_self _).trans_lt hres
      let κ₀ : ℝ := τ / x₀
      have hκ₀_gt : τ / p < κ₀ := div_lt_div_of_pos_left hτ_pos hx₀_pos hx₀_lt_p
      have hκ₀_pos : 0 < κ₀ := div_pos hτ_pos hx₀_pos
      rcases lt_or_ge κ₀ κ_hi with hlt | hge
      · refine ⟨κ₀, hκ₀_gt, hlt, ?_⟩
        have hτκ₀ : τ / κ₀ = x₀ := by dsimp only [κ₀]; field_simp [hτ_pos.ne', hx₀_pos.ne']
        dsimp only [kappaObj]
        rw [hτκ₀]
        have hkl_nn : 0 ≤ bernoulliKL p x₀ :=
          bernoulliKL_nonneg hp0 hp1 hx₀_pos.le (hx₀_lt_p.le.trans hp1.le)
        calc
          (κ₀ / 2) * bernoulliKL p x₀ ≤ (κ_hi / 2) * bernoulliKL p x₀ := by gcongr
          _ < (κ_hi / 2) * (1 / (2 * κ_hi)) := by gcongr
          _ = 1 / 4 := by field_simp [hκ_hi_pos.ne']; norm_num
          _ < 1 := by norm_num
      · exact False.elim (by
          have hκ₀_big : 1 < kappaObj p τ κ₀ := by
            rcases hge.eq_or_lt with h_eq | hgt
            · rw [← h_eq]; exact hκ_hi_val
            · exact hκ_hi_val.trans
                ((strictMonoOn_kappaObj hp0 hp1 hτ) hκ_hi_gt (hκ_hi_gt.trans hgt) hgt)
          have hτκ₀ : τ / κ₀ = x₀ := by dsimp only [κ₀]; field_simp [hτ_pos.ne', hx₀_pos.ne']
          have hx₀_ge : p / 2 ≤ x₀ := le_max_left _ _
          have hκ₀_le : κ₀ ≤ 2 * τ / p := by
            calc
              κ₀ = τ / x₀ := rfl
              _ ≤ τ / (p / 2) := div_le_div_of_nonneg_left hτ_pos.le (half_pos hp0) hx₀_ge
              _ = 2 * τ / p := by ring
          have h2τ_lt : 2 * τ / p < κ_hi := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          linarith)
  obtain ⟨κ_lo, hκ_lo_gt, hκ_lo_lt, hκ_lo_val⟩ := hκ_lo_ex
  have hcont_seg : ContinuousOn (kappaObj p τ) (Set.Icc κ_lo κ_hi) :=
    (continuousOn_kappaObj hp0 hp1 hτ).mono fun y hy ↦ hκ_lo_gt.trans_le hy.1
  have h1_mem : (1 : ℝ) ∈ Set.Icc (kappaObj p τ κ_lo) (kappaObj p τ κ_hi) :=
    ⟨hκ_lo_val.le, hκ_hi_val.le⟩
  obtain ⟨κ, hκ_mem, hκ_eq⟩ := intermediate_value_Icc hκ_lo_lt.le hcont_seg h1_mem
  have hκ_gt : τ / p < κ := hκ_lo_gt.trans_le hκ_mem.1
  refine ⟨κ, ⟨hκ_gt, hκ_eq⟩, fun κ' ⟨hκ'_gt, hκ'_eq⟩ ↦ ?_⟩
  exact (strictMonoOn_kappaObj hp0 hp1 hτ).injOn hκ'_gt hκ_gt (hκ'_eq.trans hκ_eq.symm)

/-- For `p ∈ (0, 1)` and `τ ≥ 0`, `kappaRoot p τ` is the unique `κ > τ / p` solving
`(κ / 2) * bernoulliKL p (τ / κ) = 1`; it defaults to `0` outside this domain. -/
noncomputable def kappaRoot (p τ : ℝ) : ℝ :=
  if h : 0 < p ∧ p < 1 ∧ 0 ≤ τ then
    Classical.choose (exists_unique_kappaRoot h.1 h.2.1 h.2.2)
  else 0

/-- For `p ∈ (0, 1)` and `τ ≥ 0`, `τ / p < kappaRoot p τ`. -/
theorem kappaRoot_gt {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ : 0 ≤ τ) :
    τ / p < kappaRoot p τ := by
  have h : 0 < p ∧ p < 1 ∧ 0 ≤ τ := ⟨hp0, hp1, hτ⟩
  rw [kappaRoot]
  split_ifs
  exact (Classical.choose_spec (exists_unique_kappaRoot hp0 hp1 hτ)).1.1

/-- Implicit defining equation for `kappaRoot`: for `p ∈ (0, 1)` and `τ ≥ 0`,
`(kappaRoot p τ / 2) * bernoulliKL p (τ / kappaRoot p τ) = 1`. -/
theorem kappaRoot_spec {p τ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ : 0 ≤ τ) :
    (kappaRoot p τ / 2) * bernoulliKL p (τ / kappaRoot p τ) = 1 := by
  have h : 0 < p ∧ p < 1 ∧ 0 ≤ τ := ⟨hp0, hp1, hτ⟩
  rw [kappaRoot]
  split_ifs
  exact (Classical.choose_spec (exists_unique_kappaRoot hp0 hp1 hτ)).1.2

/-- Strict sub-level characterization of `kappaRoot`: for `p ∈ (0, 1)`, `τ ≥ 0`, and `κ > τ / p`,
`κ < kappaRoot p τ ↔ (κ / 2) * bernoulliKL p (τ / κ) < 1`. -/
theorem lt_kappaRoot_iff {p τ κ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ : 0 ≤ τ)
    (hκ : τ / p < κ) :
    κ < kappaRoot p τ ↔ (κ / 2) * bernoulliKL p (τ / κ) < 1 := by
  have hroot_gt := kappaRoot_gt hp0 hp1 hτ
  have hmono := strictMonoOn_kappaObj hp0 hp1 hτ
  rw [← kappaRoot_spec hp0 hp1 hτ]
  exact (hmono.lt_iff_lt hκ hroot_gt).symm

/-- Strict super-level characterization of `kappaRoot`: for `p ∈ (0, 1)`, `τ ≥ 0`, and
`κ > τ / p`, `kappaRoot p τ < κ ↔ 1 < (κ / 2) * bernoulliKL p (τ / κ)`. -/
theorem kappaRoot_lt_iff {p τ κ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hτ : 0 ≤ τ)
    (hκ : τ / p < κ) :
    kappaRoot p τ < κ ↔ 1 < (κ / 2) * bernoulliKL p (τ / κ) := by
  have hroot_gt := kappaRoot_gt hp0 hp1 hτ
  have hmono := strictMonoOn_kappaObj hp0 hp1 hτ
  rw [← kappaRoot_spec hp0 hp1 hτ]
  exact (hmono.lt_iff_lt hroot_gt hκ).symm

/-- Closed form of `kappaRoot` at `τ = 0`: `kappaRoot p 0 = 2 / (-log (1 - p))`. -/
theorem kappaRoot_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    kappaRoot p 0 = 2 / (-Real.log (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hL : 0 < -Real.log (1 - p) := neg_pos.mpr (Real.log_neg h1p (by linarith))
  let κ : ℝ := 2 / (-Real.log (1 - p))
  have hκ_gt : (0 : ℝ) / p < κ := by rw [zero_div]; positivity
  have hκ_eq : kappaObj p 0 κ = 1 := by
    dsimp only [kappaObj, κ]
    rw [zero_div, bernoulliKL_zero h1p]
    field_simp [hL.ne']
    exact div_self (neg_ne_zero.mp hL.ne')
  exact (exists_unique_kappaRoot hp0 hp1 le_rfl).unique
    ⟨kappaRoot_gt hp0 hp1 le_rfl, kappaRoot_spec hp0 hp1 le_rfl⟩ ⟨hκ_gt, hκ_eq⟩

/-- For `p ∈ (0, 1)`, `τ ↦ kappaRoot p τ` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_kappaRoot {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMonoOn (kappaRoot p) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  rcases le_or_gt (kappaRoot p τ₁) (τ₂ / p) with hle | hgt
  · exact hle.trans_lt (kappaRoot_gt hp0 hp1 hτ₂)
  · have hκ₁_pos : 0 < kappaRoot p τ₁ :=
      lt_of_le_of_lt (div_nonneg hτ₁ hp0.le) (kappaRoot_gt hp0 hp1 hτ₁)
    have hdiv₁_lt : τ₁ / kappaRoot p τ₁ < τ₂ / kappaRoot p τ₁ :=
      div_lt_div_of_pos_right hlt hκ₁_pos
    have hdiv₂_lt : τ₂ / kappaRoot p τ₁ < p := (div_lt_iff₀ hκ₁_pos).mpr (by
      linarith [(div_lt_iff₀ hp0).mp hgt])
    have hkl_lt : bernoulliKL p (τ₂ / kappaRoot p τ₁) < bernoulliKL p (τ₁ / kappaRoot p τ₁) :=
      (strictAntiOn_bernoulliKL hp0 hp1)
        ⟨div_nonneg hτ₁ hκ₁_pos.le, (hdiv₁_lt.trans hdiv₂_lt).le⟩
        ⟨div_nonneg hτ₂ hκ₁_pos.le, hdiv₂_lt.le⟩ hdiv₁_lt
    have hobj_lt : (kappaRoot p τ₁ / 2) * bernoulliKL p (τ₂ / kappaRoot p τ₁) < 1 := by
      calc
        (kappaRoot p τ₁ / 2) * bernoulliKL p (τ₂ / kappaRoot p τ₁)
          < (kappaRoot p τ₁ / 2) * bernoulliKL p (τ₁ / kappaRoot p τ₁) := by gcongr
        _ = 1 := kappaRoot_spec hp0 hp1 hτ₁
    exact (lt_kappaRoot_iff hp0 hp1 hτ₂ hgt).mpr hobj_lt

/-- For `p ∈ (0, 1)`, `kappaRoot p τ → +∞` as `τ → +∞`. -/
theorem tendsto_kappaRoot_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (kappaRoot p) atTop atTop := by
  have hdiv : Tendsto (fun τ : ℝ ↦ τ / p) atTop atTop :=
    tendsto_id.atTop_div_const hp0
  exact tendsto_atTop_mono' atTop
    (eventually_atTop.mpr ⟨0, fun τ hτ ↦ (kappaRoot_gt hp0 hp1 hτ).le⟩) hdiv

/-- Joint continuity of `kappaRoot` on `(0, 1) × [0, ∞)`. -/
theorem continuousOn_kappaRoot :
    ContinuousOn (fun q : ℝ × ℝ ↦ kappaRoot q.1 q.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) := by
  let S : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)
  intro q₀ hq₀
  obtain ⟨⟨hp₀_pos, hp₀_lt1⟩, hτ₀⟩ := hq₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let κ₀ : ℝ := kappaRoot q₀.1 q₀.2
  have hκ₀_gt : q₀.2 / q₀.1 < κ₀ := kappaRoot_gt hp₀_pos hp₀_lt1 hτ₀
  let ε' : ℝ := min (ε / 2) ((κ₀ - q₀.2 / q₀.1) / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos (sub_pos.mpr hκ₀_gt))
  let κ_lo : ℝ := κ₀ - ε'
  let κ_hi : ℝ := κ₀ + ε'
  have hκ_lo_gt : q₀.2 / q₀.1 < κ_lo := by
    have : ε' ≤ (κ₀ - q₀.2 / q₀.1) / 2 := min_le_right _ _
    dsimp only [κ_lo]; linarith
  have hκ_hi_gt : q₀.2 / q₀.1 < κ_hi := by dsimp only [κ_hi]; linarith
  have hκ_lo_lt : κ_lo < κ₀ := by dsimp only [κ_lo]; linarith
  have hκ_hi_lt : κ₀ < κ_hi := by dsimp only [κ_hi]; linarith
  have hF_lo_q₀ : (κ_lo / 2) * bernoulliKL q₀.1 (q₀.2 / κ_lo) < 1 :=
    (lt_kappaRoot_iff hp₀_pos hp₀_lt1 hτ₀ hκ_lo_gt).mp hκ_lo_lt
  have hF_hi_q₀ : 1 < (κ_hi / 2) * bernoulliKL q₀.1 (q₀.2 / κ_hi) :=
    (kappaRoot_lt_iff hp₀_pos hp₀_lt1 hτ₀ hκ_hi_gt).mp hκ_hi_lt
  have hdiv_cont : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 / q.1) q₀ :=
    continuousAt_snd.div continuousAt_fst hp₀_pos.ne'
  have hdiv_mem : {q : ℝ × ℝ | q.2 / q.1 < κ_lo} ∈ 𝓝 q₀ :=
    hdiv_cont.preimage_mem_nhds (Iio_mem_nhds hκ_lo_gt)
  have hdiv_ev : ∀ᶠ q in 𝓝[S] q₀, q.2 / q.1 < κ_lo := nhdsWithin_le_nhds hdiv_mem
  let U : Set (ℝ × ℝ) := S ∩ {q : ℝ × ℝ | q.2 / q.1 < κ_lo}
  have hU_maps_lo : Set.MapsTo (fun q : ℝ × ℝ ↦ (q.1, q.2 / κ_lo)) U
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro q ⟨hqS, hq_div⟩
    have hq_div_pos : 0 ≤ q.2 / q.1 := div_nonneg hqS.2 hqS.1.1.le
    have hκ_lo_pos : 0 < κ_lo := lt_of_le_of_lt hq_div_pos hq_div
    have hdiv_le_p : q.2 / κ_lo < q.1 := (div_lt_iff₀ hκ_lo_pos).mpr (by
      linarith [(div_lt_iff₀ hqS.1.1).mp hq_div])
    exact ⟨hqS.1, ⟨div_nonneg hqS.2 hκ_lo_pos.le, hdiv_le_p.le.trans hqS.1.2.le⟩⟩
  have hU_maps_hi : Set.MapsTo (fun q : ℝ × ℝ ↦ (q.1, q.2 / κ_hi)) U
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro q ⟨hqS, hq_div⟩
    have hq_div_pos : 0 ≤ q.2 / q.1 := div_nonneg hqS.2 hqS.1.1.le
    have hκ_lo_pos : 0 < κ_lo := lt_of_le_of_lt hq_div_pos hq_div
    have hκ_hi_pos : 0 < κ_hi := hκ_lo_pos.trans (by dsimp only [κ_lo, κ_hi]; linarith)
    have hq_div_hi : q.2 / q.1 < κ_hi := hq_div.trans (by dsimp only [κ_lo, κ_hi]; linarith)
    have hdiv_le_p : q.2 / κ_hi < q.1 := (div_lt_iff₀ hκ_hi_pos).mpr (by
      linarith [(div_lt_iff₀ hqS.1.1).mp hq_div_hi])
    exact ⟨hqS.1, ⟨div_nonneg hqS.2 hκ_hi_pos.le, hdiv_le_p.le.trans hqS.1.2.le⟩⟩
  have hq₀_U : q₀ ∈ U := ⟨⟨⟨hp₀_pos, hp₀_lt1⟩, hτ₀⟩, hκ_lo_gt⟩
  have hF_lo_cont : ContinuousWithinAt
      (fun q : ℝ × ℝ ↦ (κ_lo / 2) * bernoulliKL q.1 (q.2 / κ_lo)) U q₀ := by
    have hcomp : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, q.2 / κ_lo)) U :=
      (continuous_fst.prodMk (continuous_snd.div_const κ_lo)).continuousOn
    exact continuousWithinAt_const.mul
      ((continuousOn_bernoulliKL.comp hcomp hU_maps_lo).continuousWithinAt hq₀_U)
  have hF_hi_cont : ContinuousWithinAt
      (fun q : ℝ × ℝ ↦ (κ_hi / 2) * bernoulliKL q.1 (q.2 / κ_hi)) U q₀ := by
    have hcomp : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, q.2 / κ_hi)) U :=
      (continuous_fst.prodMk (continuous_snd.div_const κ_hi)).continuousOn
    exact continuousWithinAt_const.mul
      ((continuousOn_bernoulliKL.comp hcomp hU_maps_hi).continuousWithinAt hq₀_U)
  have hU_eq : 𝓝[U] q₀ = 𝓝[S] q₀ :=
    nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hdiv_mem)
  have hF_lo_ev : ∀ᶠ q in 𝓝[S] q₀, (κ_lo / 2) * bernoulliKL q.1 (q.2 / κ_lo) < 1 := by
    rw [← hU_eq]; exact hF_lo_cont.eventually (Iio_mem_nhds hF_lo_q₀)
  have hF_hi_ev : ∀ᶠ q in 𝓝[S] q₀, 1 < (κ_hi / 2) * bernoulliKL q.1 (q.2 / κ_hi) := by
    rw [← hU_eq]; exact hF_hi_cont.eventually (Ioi_mem_nhds hF_hi_q₀)
  filter_upwards [self_mem_nhdsWithin, hdiv_ev, hF_lo_ev, hF_hi_ev] with
    q hqS hq_div hlo hhi
  have hq_div_hi : q.2 / q.1 < κ_hi := hq_div.trans (by dsimp only [κ_lo, κ_hi]; linarith)
  have hlt_lo : κ_lo < kappaRoot q.1 q.2 :=
    (lt_kappaRoot_iff hqS.1.1 hqS.1.2 hqS.2 hq_div).mpr hlo
  have hlt_hi : kappaRoot q.1 q.2 < κ_hi :=
    (kappaRoot_lt_iff hqS.1.1 hqS.1.2 hqS.2 hq_div_hi).mpr hhi
  rw [Real.dist_eq, abs_lt]
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  constructor <;> dsimp only [κ_lo, κ_hi] at hlt_lo hlt_hi <;> linarith

/-- **Non-vacuity witness at `p = 1 / 2`, `τ = 0` and on `Bin(2, 1 / 2)`**: evaluates
`kappaRoot (1 / 2) 0 = 2 / log 2` with `2 < kappaRoot (1 / 2) 0 < 3`, verifies the implicit
equation `(kappaRoot (1 / 2) 0 / 2) * bernoulliKL (1 / 2) (0 / kappaRoot (1 / 2) 0) = 1`, and
exhibits the upper binomial tail bound at `N = 2`, `r = 1`. -/
theorem exists_nontrivial_bernoulliRate_witness :
    Nontrivial ℕ ∧
      bernoulliKL (1 / 2 : ℝ) 0 = Real.log 2 ∧
      kappaRoot (1 / 2 : ℝ) 0 = 2 / Real.log 2 ∧
      2 < kappaRoot (1 / 2 : ℝ) 0 ∧
      kappaRoot (1 / 2 : ℝ) 0 < 3 ∧
      (kappaRoot (1 / 2 : ℝ) 0 / 2) * bernoulliKL (1 / 2 : ℝ) (0 / kappaRoot (1 / 2 : ℝ) 0) = 1 ∧
      Bin(2, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)).real {k : ℕ | k ≤ 1} = 3 / 4 ∧
      Bin(2, (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)).real {k : ℕ | k ≤ 1} ≤
        Real.exp (-(2 : ℝ) * bernoulliKL (1 / 2 : ℝ) ((1 : ℝ) / 2)) := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h1p : (0 : ℝ) < 1 - 1 / 2 := by norm_num
  have hkl0 : bernoulliKL (1 / 2 : ℝ) 0 = Real.log 2 := by
    rw [bernoulliKL_zero h1p]
    norm_num [← Real.log_inv]
  have hκ0 : kappaRoot (1 / 2 : ℝ) 0 = 2 / Real.log 2 := by
    rw [kappaRoot_zero hp0 hp1]
    norm_num [← Real.log_inv]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2_lt : 2 < kappaRoot (1 / 2 : ℝ) 0 := by
    rw [hκ0, lt_div_iff₀ hlog2_pos]
    linarith [Real.log_two_lt_d9]
  have hlt_3 : kappaRoot (1 / 2 : ℝ) 0 < 3 := by
    rw [hκ0, div_lt_iff₀ hlog2_pos]
    linarith [Real.log_two_gt_d9]
  let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hp_val : (p : ℝ) = 1 / 2 := rfl
  have hbin_val : Bin(2, p).real {k : ℕ | k ≤ 1} = 3 / 4 := by
    have hset : ({k : ℕ | k ≤ 1} : Set ℕ) = {0} ∪ {1} := by ext k; simp; omega
    rw [hset, measureReal_union (Set.disjoint_singleton.mpr (by decide))
      (measurableSet_singleton 1), binomial_real_zero, binomial_real_singleton]
    norm_num [p]
  have hbin_ub : Bin(2, p).real {k : ℕ | k ≤ 1} ≤
      Real.exp (-(2 : ℝ) * bernoulliKL (1 / 2 : ℝ) ((1 : ℝ) / 2)) := by
    have h := binomial_real_le_le_exp_bernoulliKL (p := p) (hp_val ▸ hp0) (hp_val ▸ hp1)
      (N := 2) (by decide) (r := 1) (by rw [hp_val]; norm_num)
    simpa [hp_val] using h
  exact ⟨inferInstance, hkl0, hκ0, h2_lt, hlt_3, kappaRoot_spec hp0 hp1 le_rfl, hbin_val,
    hbin_ub⟩

end KappaRoot

end ProbabilityTheory
