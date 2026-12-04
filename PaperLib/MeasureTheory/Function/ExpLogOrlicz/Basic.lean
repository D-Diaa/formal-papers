module

public import PaperLib.MeasureTheory.Function.ExpLogOrlicz.Amemiya

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential–Logarithmic Orlicz Spaces, Zygmund Bounds, and Separation Witnesses

Building on `PaperLib.MeasureTheory.Function.ExpLogOrlicz.Amemiya`, this module develops the
exponential-power Young family `PaperLib.MeasureTheory.expPowYoung`
($M_{\beta, r}(t) = \exp(\beta t^r) - 1$), its exact entropic complement at $r = 1$ and explicit
two-sided Zygmund bounds for $r \ge 1$, the integral exponential–logarithmic complementary pair
`PaperLib.MeasureTheory.expIntYoung` / `PaperLib.MeasureTheory.logPowIntYoung`
($M_{\alpha, \theta}(t) = \int_0^{\alpha t} (e^{u^{1/\theta}} - 1)\,du$ and
$N_{\alpha, \theta}(s) = \int_0^{s/\alpha} (\log(v + 1))^\theta\,dv$), closed-form polynomial
antiderivatives for integer $\theta = m$, global $\Delta_2$ scaling for $N_{\alpha, \theta}$,
explicit Zygmund $L(\log L)^\theta$ Amemiya upper bounds, and positive/negative nontrivial Orlicz
witnesses.

## Main declarations

* `PaperLib.MeasureTheory.expPowYoung`, `PaperLib.MeasureTheory.isYoungFunction_expPowYoung`,
  `PaperLib.MeasureTheory.tendsto_expPowYoung_div_atTop`,
  `PaperLib.MeasureTheory.not_satisfiesDelta2_expPowYoung`,
  `PaperLib.MeasureTheory.entropicComplement`, `PaperLib.MeasureTheory.youngComplement_expYoung`,
  `PaperLib.MeasureTheory.youngComplement_expPowYoung_one`,
  `PaperLib.MeasureTheory.youngComplement_expPowYoung`,
  `PaperLib.MeasureTheory.youngComplement_expPowYoung_le`,
  `PaperLib.MeasureTheory.youngComplement_expPowYoung_le_mul_log_max`,
  `PaperLib.MeasureTheory.le_youngComplement_expPowYoung`,
  `PaperLib.MeasureTheory.eLuxemburgNorm_expPowYoung`,
  `PaperLib.MeasureTheory.luxemburgNorm_expPowYoung`,
  `PaperLib.MeasureTheory.eAmemiyaNorm_youngComplement_expPowYoung`,
  `PaperLib.MeasureTheory.amemiyaNorm_youngComplement_expPowYoung`,
  `PaperLib.MeasureTheory.eAmemiyaNorm_youngComplement_expPowYoung_le`,
  `PaperLib.MeasureTheory.amemiyaNorm_youngComplement_expPowYoung_le`.
* `PaperLib.MeasureTheory.expIntYoung`, `PaperLib.MeasureTheory.logPowIntYoung`,
  `PaperLib.MeasureTheory.logPowPoly`, `PaperLib.MeasureTheory.isYoungFunction_expIntYoung`,
  `PaperLib.MeasureTheory.isYoungFunction_logPowIntYoung`,
  `PaperLib.MeasureTheory.youngComplement_expIntYoung`,
  `PaperLib.MeasureTheory.youngComplement_logPowIntYoung`,
  `PaperLib.MeasureTheory.mul_eq_expIntYoung_add_logPowIntYoung_iff`,
  `PaperLib.MeasureTheory.expIntYoung_le_mul_expPowYoung`,
  `PaperLib.MeasureTheory.logPowIntYoung_nat_eq`,
  `PaperLib.MeasureTheory.logPowIntYoung_div_le`,
  `PaperLib.MeasureTheory.satisfiesDelta2_logPowIntYoung`,
  `PaperLib.MeasureTheory.logPowIntYoung_le_mul_log`,
  `PaperLib.MeasureTheory.eAmemiyaNorm_logPowIntYoung_le`.
* `PaperLib.MeasureTheory.eLuxemburgNorm_expPowYoung_indicator_one`,
  `PaperLib.MeasureTheory.memOrlicz_expPowYoung_indicator_one`,
  `PaperLib.MeasureTheory.eAmemiyaNorm_youngComplement_expPowYoung_indicator_pos`,
  `PaperLib.MeasureTheory.not_memOrlicz_expPowYoung_const_real`,
  `PaperLib.MeasureTheory.not_memOrlicz_logPowIntYoung_const_real`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

private lemma uIcc_subset_Ici_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Set.uIcc a b ⊆ Ici 0 := fun _ hx ↦ by
  rcases Set.mem_uIcc.1 hx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact mem_Ici.2 (by linarith)

section ExpPowYoung

/-- The *exponential-power Young function* `expPowYoung β r t = ofReal (exp (β * t ^ r) - 1)`. -/
def expPowYoung (β r : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (β * (t : ℝ) ^ r) - 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.expPowYoung`. -/
theorem expPowYoung_def (β r : ℝ) :
    expPowYoung β r = fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (β * (t : ℝ) ^ r) - 1) := (rfl)

@[simp, grind =] theorem expPowYoung_apply (β r : ℝ) (t : ℝ≥0) :
    expPowYoung β r t = ENNReal.ofReal (Real.exp (β * (t : ℝ) ^ r) - 1) := (rfl)

@[grind =] theorem expPowYoung_zero {r : ℝ} (hr : r ≠ 0) (β : ℝ) :
    expPowYoung β r 0 = 0 := by simp [expPowYoung_apply, Real.zero_rpow hr]

@[simp] theorem expPowYoung_one_one : expPowYoung 1 1 = expYoung := by
  ext t; simp [expPowYoung_apply, expYoung_apply]

/-- Dilation factorization `expPowYoung β r t = expPowYoung 1 r (β^(1/r) * t)`. -/
theorem expPowYoung_eq_comp_mul {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (t : ℝ≥0) :
    expPowYoung β r t = expPowYoung 1 r ((β ^ (1 / r)).toNNReal * t) := by
  have hb : 0 ≤ β ^ (1 / r) := by positivity
  simp only [expPowYoung_apply, one_mul, NNReal.coe_mul]
  rw [Real.coe_toNNReal _ hb, Real.mul_rpow hb t.coe_nonneg, ← Real.rpow_mul hβ.le,
    one_div_mul_cancel hr.ne', Real.rpow_one]

/-- `expPowYoung β r` is a Young function for `0 < β` and `1 ≤ r`. -/
theorem isYoungFunction_expPowYoung {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) :
    IsYoungFunction (expPowYoung β r) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have h1 : IsYoungFunction (expPowYoung 1 r) := by
    have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ Real.exp (x ^ r) - 1) := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hrp := (convexOn_rpow hr).2 hx hy ha hb hab
      have hex := convexOn_exp.2 (mem_univ (x ^ r)) (mem_univ (y ^ r)) ha hb hab
      simp only [smul_eq_mul] at hrp hex
      linarith [Real.exp_le_exp.2 hrp]
    have hnn : ∀ x : ℝ≥0, 0 ≤ Real.exp ((x : ℝ) ^ r) - 1 := fun x ↦
      sub_nonneg.2 (Real.one_le_exp (by positivity))
    rw [isYoungFunction_iff]
    refine ⟨expPowYoung_zero hr0.ne' 1, fun a b t₁ t₂ ht ↦ ?_, fun _ ↦ ?_,
      ⟨⟨1, zero_lt_one, by simp [expPowYoung_apply]⟩, ⟨1, ?_⟩⟩⟩
    · simp only [expPowYoung_apply, one_mul]
      have hc := hconv.2 (mem_Ici.2 a.coe_nonneg) (mem_Ici.2 b.coe_nonneg)
        t₁.coe_nonneg t₂.coe_nonneg (by exact_mod_cast ht)
      simp only [smul_eq_mul] at hc
      have hcast : ((t₁ * a + t₂ * b : ℝ≥0) : ℝ) = (t₁ : ℝ) * (a : ℝ) + (t₂ : ℝ) * (b : ℝ) := by
        push_cast; rfl
      rw [← hcast] at hc
      refine (ENNReal.ofReal_le_ofReal hc).trans_eq ?_
      rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg (hnn a)) (mul_nonneg t₂.coe_nonneg (hnn b)),
        ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
    · have heq : expPowYoung 1 r = fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp ((t : ℝ) ^ r) - 1) := by
        ext t; simp [expPowYoung_apply]
      rw [heq]
      exact (ENNReal.continuous_ofReal.comp
        ((Real.continuous_exp.comp (NNReal.continuous_coe.rpow_const fun _ ↦ Or.inr hr0.le)).sub
          continuous_const)).continuousWithinAt
    · simp only [expPowYoung_apply, NNReal.coe_one, Real.one_rpow, mul_one, ENNReal.ofReal_pos,
        sub_pos, Real.one_lt_exp_iff, zero_lt_one]
  rw [funext (expPowYoung_eq_comp_mul hβ hr0)]
  exact IsYoungFunction.comp_mul h1 (Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hβ _))

/-- Superlinear growth ($N$-function property) `expPowYoung β r t / t → ∞` as `t → ∞`. -/
theorem tendsto_expPowYoung_div_atTop {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) :
    Tendsto (fun t : ℝ≥0 ↦ expPowYoung β r t / (t : ℝ≥0∞)) atTop (𝓝 ∞) := by
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]; intro M
  filter_upwards [eventually_ge_atTop (max 1 ((2 * ((M : ℝ) + 1) / β ^ 2).toNNReal))] with t ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_max_left _ _).trans ht
  have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
  have htr : (t : ℝ) ≤ (t : ℝ) ^ r := by simpa using Real.rpow_le_rpow_of_exponent_le ht1 hr
  have hquad : (β * (t : ℝ)) ^ 2 / 2 ≤ Real.exp (β * (t : ℝ) ^ r) - 1 := by
    have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ β * (t : ℝ))
    have hexp := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htr hβ.le)
    linarith [mul_nonneg hβ.le t.coe_nonneg]
  have htM : 2 * ((M : ℝ) + 1) / β ^ 2 ≤ (t : ℝ) :=
    Real.toNNReal_le_iff_le_coe.1 ((le_max_right _ _).trans ht)
  have hb2t : 2 * ((M : ℝ) + 1) ≤ β ^ 2 * (t : ℝ) := by
    rwa [div_le_iff₀ (sq_pos_of_pos hβ), mul_comm _ (β ^ 2)] at htM
  have hgt : ((M : ℝ) + 1) * (t : ℝ) ≤ Real.exp (β * (t : ℝ) ^ r) - 1 := by
    have hmul := mul_le_mul_of_nonneg_right hb2t t.coe_nonneg
    linarith [show β ^ 2 * (t : ℝ) * (t : ℝ) = (β * (t : ℝ)) ^ 2 by ring]
  rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ENNReal.coe_ne_zero.2 ht_pos.ne'))
    (Or.inl ENNReal.coe_ne_top), ← ENNReal.coe_mul, expPowYoung_apply]
  exact (ENNReal.coe_lt_coe.2 (show M * t < (M + 1) * t from
    mul_lt_mul_of_pos_right (lt_add_one M) ht_pos)).trans_le <| by
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by push_cast; exact hgt)

/-- Failure of global `Δ₂` for `expPowYoung β r` (`0 < β`, `1 ≤ r`). -/
theorem not_satisfiesDelta2_expPowYoung {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) :
    ¬ SatisfiesDelta2 (expPowYoung β r) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  rw [satisfiesDelta2_iff]; rintro ⟨K, hK⟩
  let t : ℝ≥0 := (((((K : ℝ) + 1) / β) ^ (1 / r)).toNNReal) + 1
  have ht_ge : (((K : ℝ) + 1) / β) ^ (1 / r) < (t : ℝ) := by
    have hnn : 0 ≤ (((K : ℝ) + 1) / β) ^ (1 / r) := by positivity
    rw [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ hnn]; linarith
  have hbt : (K : ℝ) + 1 < β * (t : ℝ) ^ r := by
    have hpow : ((((K : ℝ) + 1) / β) ^ (1 / r)) ^ r < (t : ℝ) ^ r :=
      Real.rpow_lt_rpow (by positivity) ht_ge hr0
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one,
      div_lt_iff₀ hβ] at hpow
    linarith
  have hexp_pos : 0 < Real.exp (β * (t : ℝ) ^ r) - 1 :=
    sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith [K.coe_nonneg]))
  have h2t : Real.exp (2 * (β * (t : ℝ) ^ r)) - 1 ≤
      Real.exp (β * ((2 * t : ℝ≥0) : ℝ) ^ r) - 1 := by
    push_cast; rw [Real.mul_rpow zero_le_two t.coe_nonneg]
    have h2r : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
      simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hr
    have hbt_nn : 0 ≤ β * (t : ℝ) ^ r := by positivity
    have hmul_le : 2 * (β * (t : ℝ) ^ r) ≤ β * ((2 : ℝ) ^ r * (t : ℝ) ^ r) := by
      linarith [mul_le_mul_of_nonneg_right h2r hbt_nn]
    exact sub_le_sub_right (Real.exp_le_exp.2 hmul_le) 1
  have hsq : Real.exp (2 * (β * (t : ℝ) ^ r)) - 1 =
      (Real.exp (β * (t : ℝ) ^ r) + 1) * (Real.exp (β * (t : ℝ) ^ r) - 1) := by
    rw [two_mul, Real.exp_add]; ring
  have hle := hK t
  rw [expPowYoung_apply, expPowYoung_apply, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul K.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg hexp_pos.le)] at hle
  have hge : Real.exp (β * (t : ℝ) ^ r) + 1 ≤ (K : ℝ) :=
    le_of_mul_le_mul_right (by linarith [h2t, hsq, hle]) hexp_pos
  linarith [Real.add_one_le_exp (β * (t : ℝ) ^ r)]

/-- The *entropic complementary profile* `0` on `[0, 1]` and `s log s - s + 1` on `(1, ∞)`. -/
def entropicComplement (s : ℝ≥0) : ℝ≥0∞ :=
  if s ≤ 1 then 0 else ENNReal.ofReal ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ) + 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.entropicComplement`. -/
theorem entropicComplement_def : entropicComplement = fun s : ℝ≥0 ↦
    if s ≤ 1 then 0 else ENNReal.ofReal ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ) + 1) := (rfl)

@[simp, grind =] theorem entropicComplement_apply (s : ℝ≥0) : entropicComplement s =
    if s ≤ 1 then 0 else ENNReal.ofReal ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ) + 1) := (rfl)

@[grind =] theorem entropicComplement_of_le_one {s : ℝ≥0} (hs : s ≤ 1) :
    entropicComplement s = 0 := by simp [entropicComplement_apply, hs]

/-- Exact Legendre–Fenchel complement `youngComplement expYoung = entropicComplement`. -/
theorem youngComplement_expYoung (s : ℝ≥0) : youngComplement expYoung s = entropicComplement s := by
  rw [youngComplement_apply, entropicComplement_apply]
  split_ifs with hs
  · refine nonpos_iff_eq_zero.1 (iSup_le fun t ↦ nonpos_iff_eq_zero.2 (tsub_eq_zero_iff_le.2 ?_))
    have hs1 : (s : ℝ) ≤ 1 := by exact_mod_cast hs
    have hle : (t : ℝ) * (s : ℝ) ≤ Real.exp (t : ℝ) - 1 := by
      linarith [mul_le_of_le_one_right t.coe_nonneg hs1, Real.add_one_le_exp (t : ℝ)]
    rw [expYoung_apply, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul t.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hle
  · have hs1 : 1 < (s : ℝ) := by exact_mod_cast not_le.1 hs
    have hs0 : 0 < (s : ℝ) := zero_lt_one.trans hs1
    refine le_antisymm (iSup_le fun t ↦ tsub_le_iff_left.2 ?_) ?_
    · have hexp_nn : 0 ≤ Real.exp (t : ℝ) - 1 := sub_nonneg.2 (Real.one_le_exp t.coe_nonneg)
      have hent_nn : 0 ≤ (s : ℝ) * Real.log (s : ℝ) - (s : ℝ) + 1 := by
        have h := Real.add_one_le_exp (-Real.log (s : ℝ))
        rw [Real.exp_neg, Real.exp_log hs0] at h
        have hm := mul_le_mul_of_nonneg_left h hs0.le
        rw [mul_add, mul_inv_cancel₀ hs0.ne'] at hm; linarith
      have hreal : (t : ℝ) * (s : ℝ) ≤
          (Real.exp (t : ℝ) - 1) + ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ) + 1) := by
        have h := Real.add_one_le_exp ((t : ℝ) - Real.log (s : ℝ))
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hs0] at h
        have hm := mul_le_mul_of_nonneg_right h hs0.le
        rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hs0.ne', mul_one] at hm; linarith
      rw [expYoung_apply, ← ENNReal.ofReal_add hexp_nn hent_nn, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul t.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    · let t₀ : ℝ≥0 := ⟨Real.log (s : ℝ), Real.log_nonneg hs1.le⟩
      have ht₀ : (t₀ : ℝ) = Real.log (s : ℝ) := rfl
      refine (?_ : _ ≤ (t₀ : ℝ≥0∞) * (s : ℝ≥0∞) - expYoung t₀).trans
        (le_iSup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (s : ℝ≥0∞) - expYoung t) t₀)
      rw [expYoung_apply, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul t₀.coe_nonneg,
        ← ENNReal.ofReal_sub _ (sub_nonneg.2 (Real.one_le_exp t₀.coe_nonneg))]
      exact ENNReal.ofReal_le_ofReal (by rw [ht₀, Real.exp_log hs0]; ring_nf; rfl)

/-- Exact Legendre–Fenchel complement `youngComplement (expPowYoung β 1) s`. -/
theorem youngComplement_expPowYoung_one {β : ℝ} (hβ : 0 < β) (s : ℝ≥0) :
    youngComplement (expPowYoung β 1) s = entropicComplement (s / β.toNNReal) := by
  have heq : expPowYoung β 1 = fun t ↦ expYoung (β.toNNReal * t) := by
    ext t; simp only [expPowYoung_apply, expYoung_apply, Real.rpow_one, NNReal.coe_mul]
    rw [Real.coe_toNNReal β hβ.le]
  rw [heq, youngComplement_comp_mul expYoung (Real.toNNReal_pos.2 hβ) s, youngComplement_expYoung]

/-- Upper comparison `entropicComplement s ≤ (1 + s) log(1 + s) - s`. -/
theorem entropicComplement_le_one_add_mul_log_sub (s : ℝ≥0) :
    entropicComplement s ≤ ENNReal.ofReal ((1 + (s : ℝ)) * Real.log (1 + (s : ℝ)) - (s : ℝ)) := by
  rw [entropicComplement_apply]; split_ifs with hs
  · exact zero_le
  · refine ENNReal.ofReal_le_ofReal ?_
    have hs1 : 1 < (s : ℝ) := by exact_mod_cast not_le.1 hs
    have hs0 : 0 < (s : ℝ) := zero_lt_one.trans hs1
    have h1 : (s : ℝ) / (1 + (s : ℝ)) ≤ Real.log (1 + (s : ℝ)) := by
      have hexp := Real.add_one_le_exp (-Real.log (1 + (s : ℝ)))
      rw [Real.exp_neg, Real.exp_log (by positivity)] at hexp
      have hm := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ 1 + (s : ℝ))
      rw [mul_add, mul_inv_cancel₀ (by positivity)] at hm
      exact (div_le_iff₀' (by positivity)).2 (by linarith)
    have h2 : 1 / (1 + (s : ℝ)) ≤ Real.log (1 + (s : ℝ)) - Real.log (s : ℝ) := by
      rw [← Real.log_div (by positivity) hs0.ne']
      have hx := Real.add_one_le_exp (-Real.log ((1 + (s : ℝ)) / (s : ℝ)))
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hx
      have hmx := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 1 + (s : ℝ))
      rw [mul_add, mul_one, mul_div_cancel₀ _ (by positivity)] at hmx
      exact (div_le_iff₀' (by positivity)).2 (by linarith)
    have hsm := mul_le_mul_of_nonneg_left h2 hs0.le
    have hgt1 : 1 ≤ (s : ℝ) / (1 + (s : ℝ)) + (s : ℝ) * (1 / (1 + (s : ℝ))) := by
      rw [show (s : ℝ) / (1 + (s : ℝ)) + (s : ℝ) * (1 / (1 + (s : ℝ))) =
        2 * (s : ℝ) / (1 + (s : ℝ)) by ring]
      exact (le_div_iff₀ (by positivity)).2 (by linarith)
    linarith

/-- Upper comparison `entropicComplement s ≤ s log(1 + s)`. -/
theorem entropicComplement_le_mul_log_one_add (s : ℝ≥0) :
    entropicComplement s ≤ ENNReal.ofReal ((s : ℝ) * Real.log (1 + (s : ℝ))) :=
  (entropicComplement_le_one_add_mul_log_sub s).trans <| ENNReal.ofReal_le_ofReal <| by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (s : ℝ))]

/-- Dilation scaling of `youngComplement (expPowYoung β r)`. -/
theorem youngComplement_expPowYoung {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (s : ℝ≥0) :
    youngComplement (expPowYoung β r) s =
      youngComplement (expPowYoung 1 r) (s / (β ^ (1 / r)).toNNReal) := by
  rw [funext (expPowYoung_eq_comp_mul hβ hr),
    youngComplement_comp_mul _ (Real.toNNReal_pos.2 (Real.rpow_pos_of_pos hβ _)) s]

/-- Explicit Zygmund upper bound `youngComplement (expPowYoung 1 r) s ≤ s * (log(1 + s))^(1/r)`. -/
theorem youngComplement_expPowYoung_one_left_le {r : ℝ} (hr : 1 ≤ r) (s : ℝ≥0) :
    youngComplement (expPowYoung 1 r) s ≤
      ENNReal.ofReal ((s : ℝ) * (Real.log (1 + (s : ℝ))) ^ (1 / r)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let u : ℝ := (Real.log (1 + (s : ℝ))) ^ (1 / r)
  have hu_nn : 0 ≤ u := Real.rpow_nonneg (Real.log_nonneg (by linarith [s.coe_nonneg])) _
  have hur : u ^ r = Real.log (1 + (s : ℝ)) := by
    dsimp [u]; rw [← Real.rpow_mul (Real.log_nonneg (by linarith [s.coe_nonneg])),
      one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hs_eq : (s : ℝ) = Real.exp (u ^ r) - 1 := by rw [hur, Real.exp_log (by positivity)]; ring
  rw [youngComplement_apply]; refine iSup_le fun t ↦ tsub_le_iff_left.2 ?_
  have hexp_nn : 0 ≤ Real.exp (1 * (t : ℝ) ^ r) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hrhs_nn : 0 ≤ (s : ℝ) * u := mul_nonneg s.coe_nonneg hu_nn
  rw [expPowYoung_apply, ← ENNReal.ofReal_add hexp_nn hrhs_nn, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul t.coe_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt (t : ℝ) u with htu | htu
  · linarith [mul_le_mul_of_nonneg_left htu s.coe_nonneg]
  · rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · have hs0 : (s : ℝ) = 0 := by
        rw [hs_eq, ← hu0, Real.zero_rpow hr0.ne', Real.exp_zero, sub_self]
      rw [hs0]; linarith
    · have ht_pos : 0 < (t : ℝ) := hu_pos.trans htu
      have hpow_diff : u ^ (r - 1) * ((t : ℝ) - u) ≤ (t : ℝ) ^ r - u ^ r := by
        have hmono : u ^ (r - 1) ≤ (t : ℝ) ^ (r - 1) :=
          Real.rpow_le_rpow hu_pos.le htu.le (sub_nonneg.2 hr)
        have htu_r : (t : ℝ) * (t : ℝ) ^ (r - 1) = (t : ℝ) ^ r := by
          simpa [add_sub_cancel] using (Real.rpow_add ht_pos 1 (r - 1)).symm
        have huu_r : u * u ^ (r - 1) = u ^ r := by
          simpa [add_sub_cancel] using (Real.rpow_add hu_pos 1 (r - 1)).symm
        nlinarith
      have hexp_ge : 1 + u ^ (r - 1) * ((t : ℝ) - u) ≤ Real.exp ((t : ℝ) ^ r - u ^ r) := by
        linarith [Real.add_one_le_exp ((t : ℝ) ^ r - u ^ r), hpow_diff]
      have hexp_prod : Real.exp (u ^ r) * Real.exp ((t : ℝ) ^ r - u ^ r) =
          Real.exp ((t : ℝ) ^ r) := by rw [← Real.exp_add, add_sub_cancel]
      have hmul_exp := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos (u ^ r)).le
      rw [mul_add, mul_one, hexp_prod] at hmul_exp
      have hub_s : Real.exp (u ^ r) - 1 ≤ u ^ (r - 1) * Real.exp (u ^ r) := by
        rcases le_or_gt 1 u with hu1 | hu1
        · have hge1 : 1 ≤ u ^ (r - 1) := Real.one_le_rpow hu1 (sub_nonneg.2 hr)
          nlinarith [Real.exp_pos (u ^ r)]
        · have hur_le : u ^ r ≤ u ^ (r - 1) := by
            have hm := mul_le_of_le_one_left (Real.rpow_nonneg hu_pos.le (r - 1)) hu1.le
            simpa [show u * u ^ (r - 1) = u ^ r from by
              simpa [add_sub_cancel] using (Real.rpow_add hu_pos 1 (r - 1)).symm] using hm
          have hexp_neg := Real.add_one_le_exp (-(u ^ r))
          rw [Real.exp_neg] at hexp_neg
          have hme := mul_le_mul_of_nonneg_left hexp_neg (Real.exp_pos (u ^ r)).le
          rw [mul_add, mul_neg, mul_one, mul_inv_cancel₀ (Real.exp_pos (u ^ r)).ne'] at hme
          nlinarith [Real.exp_pos (u ^ r)]
      have hfin_prod := mul_le_mul_of_nonneg_right hub_s (sub_nonneg.2 htu.le)
      have hrearr : Real.exp (u ^ r) * (u ^ (r - 1) * ((t : ℝ) - u)) =
          u ^ (r - 1) * Real.exp (u ^ r) * ((t : ℝ) - u) := by ring
      have hdiff : (Real.exp (u ^ r) - 1) * ((t : ℝ) - u) =
          (t : ℝ) * (Real.exp (u ^ r) - 1) - (Real.exp (u ^ r) - 1) * u := by ring
      have heu1 : 1 ≤ Real.exp (u ^ r) := Real.one_le_exp (by positivity)
      rw [one_mul, hs_eq]; linarith

/-- Explicit Zygmund upper bound for `youngComplement (expPowYoung β r)` (`0 < β`, `1 ≤ r`). -/
theorem youngComplement_expPowYoung_le {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) (s : ℝ≥0) :
    youngComplement (expPowYoung β r) s ≤ ENNReal.ofReal
      (β ^ (-(1 / r)) * (s : ℝ) * (Real.log (1 + (s : ℝ) / β ^ (1 / r))) ^ (1 / r)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hb_pos : 0 < β ^ (1 / r) := Real.rpow_pos_of_pos hβ _
  rw [youngComplement_expPowYoung hβ hr0 s]
  refine (youngComplement_expPowYoung_one_left_le hr _).trans_eq ?_
  congr 1; simp only [NNReal.coe_div]
  rw [Real.coe_toNNReal _ hb_pos.le, Real.rpow_neg hβ.le, div_eq_inv_mul]

/-- Zygmund $\log_+$ upper bound for `youngComplement (expPowYoung β r)` (`2 * β^(1/r) ≤ s`). -/
theorem youngComplement_expPowYoung_le_mul_log_max {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r)
    {s : ℝ≥0} (hs : 2 * β ^ (1 / r) ≤ (s : ℝ)) :
    youngComplement (expPowYoung β r) s ≤ ENNReal.ofReal
      ((2 : ℝ) ^ (1 / r) * β ^ (-(1 / r)) * (s : ℝ) *
        (Real.log (max 1 ((s : ℝ) / β ^ (1 / r)))) ^ (1 / r)) := by
  have hb_pos : 0 < β ^ (1 / r) := Real.rpow_pos_of_pos hβ _
  have h1r_nn : 0 ≤ 1 / r := by positivity
  have hu2 : 2 ≤ (s : ℝ) / β ^ (1 / r) := (le_div_iff₀ hb_pos).2 hs
  refine (youngComplement_expPowYoung_le hβ hr s).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [max_eq_right (by linarith)]
  have hsq : 1 + (s : ℝ) / β ^ (1 / r) ≤ ((s : ℝ) / β ^ (1 / r)) ^ 2 := by nlinarith
  have hlog : Real.log (1 + (s : ℝ) / β ^ (1 / r)) ≤ 2 * Real.log ((s : ℝ) / β ^ (1 / r)) :=
    (Real.log_le_log (by positivity) hsq).trans_eq (Real.log_pow _ 2)
  have hlog_nn : 0 ≤ Real.log ((s : ℝ) / β ^ (1 / r)) := Real.log_nonneg (by linarith)
  have hpow : (Real.log (1 + (s : ℝ) / β ^ (1 / r))) ^ (1 / r) ≤
      (2 : ℝ) ^ (1 / r) * (Real.log ((s : ℝ) / β ^ (1 / r))) ^ (1 / r) :=
    (Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hlog h1r_nn).trans_eq
      (Real.mul_rpow zero_le_two hlog_nn)
  have hcoef : 0 ≤ β ^ (-(1 / r)) * (s : ℝ) := mul_nonneg (by positivity) s.coe_nonneg
  linarith [mul_le_mul_of_nonneg_left hpow hcoef]

/-- Explicit Zygmund lower bound at unit scale (`β = 1`, `1 ≤ r`, `4 ≤ s`). -/
theorem le_youngComplement_expPowYoung_one_left {r : ℝ} (hr : 1 ≤ r) {s : ℝ≥0}
    (hs : 4 ≤ (s : ℝ)) :
    ENNReal.ofReal ((1 / 4 : ℝ) * (s : ℝ) * (Real.log (max 1 (s : ℝ))) ^ (1 / r)) ≤
      youngComplement (expPowYoung 1 r) s := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hs0 : 0 < (s : ℝ) := by linarith
  have hexp_lt4 : Real.exp 1 < 4 := by
    have h1 : (2 / 3 : ℝ) ≤ Real.exp (-1 / 3) := by linarith [Real.add_one_le_exp (-1 / 3 : ℝ)]
    have h3 : (8 / 27 : ℝ) ≤ (Real.exp 1)⁻¹ := by
      have hp : ((2 / 3 : ℝ)) ^ 3 ≤ (Real.exp (-1 / 3)) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      rw [← Real.exp_nat_mul] at hp
      have harg : (3 : ℕ) * (-1 / 3 : ℝ) = -1 := by norm_num
      rw [harg, Real.exp_neg] at hp; linarith
    have hm := mul_le_mul_of_nonneg_right h3 (Real.exp_pos 1).le
    rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hm; linarith
  have hlog_gt1 : 1 < Real.log (s : ℝ) := by
    have hlog4 : 1 < Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp_lt4
    exact hlog4.trans_le (Real.log_le_log (by positivity) hs)
  let t₀ : ℝ≥0 := ⟨(Real.log (s : ℝ) / 2) ^ (1 / r), by positivity⟩
  have ht₀ : (t₀ : ℝ) = (Real.log (s : ℝ) / 2) ^ (1 / r) := rfl
  rw [youngComplement_apply, max_eq_right (by linarith)]
  refine (?_ : _ ≤ (t₀ : ℝ≥0∞) * (s : ℝ≥0∞) - expPowYoung 1 r t₀).trans
    (le_iSup (fun t : ℝ≥0 ↦ (t : ℝ≥0∞) * (s : ℝ≥0∞) - expPowYoung 1 r t) t₀)
  rw [expPowYoung_apply, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul t₀.coe_nonneg,
    ← ENNReal.ofReal_sub _ (sub_nonneg.2 (Real.one_le_exp (by positivity)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have ht0r : (t₀ : ℝ) ^ r = Real.log (s : ℝ) / 2 := by
    rw [ht₀, ← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hexp_t0 : Real.exp (1 * (t₀ : ℝ) ^ r) = Real.sqrt (s : ℝ) := by
    rw [one_mul, ht0r, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hs0, div_eq_mul_inv]; ring_nf
  have hsqrt_le : Real.sqrt (s : ℝ) ≤ (s : ℝ) / 4 + 1 := by
    have hsq : 0 ≤ (Real.sqrt (s : ℝ) / 2 - 1) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt hs0.le]
  have ht0_ge : (1 / 2 : ℝ) * (Real.log (s : ℝ)) ^ (1 / r) ≤ (t₀ : ℝ) := by
    have h2_inv : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / r) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        (div_le_one_of_le₀ hr hr0.le)
    calc (1 / 2 : ℝ) * (Real.log (s : ℝ)) ^ (1 / r)
        ≤ (1 / 2 : ℝ) ^ (1 / r) * (Real.log (s : ℝ)) ^ (1 / r) :=
          mul_le_mul_of_nonneg_right h2_inv (by positivity)
      _ = ((1 / 2 : ℝ) * Real.log (s : ℝ)) ^ (1 / r) :=
          (Real.mul_rpow (by norm_num) (zero_lt_one.trans hlog_gt1).le).symm
      _ = (t₀ : ℝ) := by rw [ht₀]; ring_nf
  have hs_pow : (s : ℝ) ≤ (s : ℝ) * (Real.log (s : ℝ)) ^ (1 / r) :=
    le_mul_of_one_le_right hs0.le (Real.one_le_rpow hlog_gt1.le (by positivity))
  rw [hexp_t0]
  have hts : (1 / 2 : ℝ) * (s : ℝ) * (Real.log (s : ℝ)) ^ (1 / r) ≤ (t₀ : ℝ) * (s : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right ht0_ge hs0.le]
  linarith

/-- Explicit Zygmund lower bound for `youngComplement (expPowYoung β r)` (`4 * β^(1/r) ≤ s`). -/
theorem le_youngComplement_expPowYoung {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) {s : ℝ≥0}
    (hs : 4 * β ^ (1 / r) ≤ (s : ℝ)) :
    ENNReal.ofReal ((1 / 4 : ℝ) * β ^ (-(1 / r)) * (s : ℝ) *
      (Real.log (max 1 ((s : ℝ) / β ^ (1 / r)))) ^ (1 / r)) ≤
      youngComplement (expPowYoung β r) s := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hb_pos : 0 < β ^ (1 / r) := Real.rpow_pos_of_pos hβ _
  rw [youngComplement_expPowYoung hβ hr0 s]
  refine (le_youngComplement_expPowYoung_one_left hr ?_).trans_eq' ?_
  · rw [NNReal.coe_div, Real.coe_toNNReal _ hb_pos.le]; exact (le_div_iff₀ hb_pos).2 hs
  · congr 1; rw [NNReal.coe_div, Real.coe_toNNReal _ hb_pos.le, Real.rpow_neg hβ.le]; ring

/-- Luxemburg scaling law for `expPowYoung β r` (`0 < β`, `0 < r`). -/
theorem eLuxemburgNorm_expPowYoung {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (f : α → E) (μ : Measure α) :
    eLuxemburgNorm (expPowYoung β r) f μ =
      ENNReal.ofReal (β ^ (1 / r)) * eLuxemburgNorm (expPowYoung 1 r) f μ := by
  have hb : 0 < β ^ (1 / r) := Real.rpow_pos_of_pos hβ _
  rw [funext (expPowYoung_eq_comp_mul hβ hr),
    eLuxemburgNorm_comp_mul _ (Real.toNNReal_pos.2 hb) f μ,
    ENNReal.ofReal_eq_coe_nnreal hb.le]
  congr 2; exact NNReal.eq (Real.coe_toNNReal _ hb.le)

/-- Real-valued Luxemburg scaling law for `expPowYoung β r` (`0 < β`, `0 < r`). -/
theorem luxemburgNorm_expPowYoung {α E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]
    {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (f : α → E) (μ : Measure α) :
    youngLuxemburgNorm (expPowYoung β r) f μ =
      β ^ (1 / r) * youngLuxemburgNorm (expPowYoung 1 r) f μ := by
  rw [youngLuxemburgNorm_def, eLuxemburgNorm_expPowYoung hβ hr f μ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), youngLuxemburgNorm_def]

/-- Amemiya scaling law for `youngComplement (expPowYoung β r)` (`0 < β`, `0 < r`). -/
theorem eAmemiyaNorm_youngComplement_expPowYoung {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (g : α → E) (μ : Measure α) :
    eAmemiyaNorm (youngComplement (expPowYoung β r)) g μ =
      ENNReal.ofReal (β ^ (-(1 / r))) *
        eAmemiyaNorm (youngComplement (expPowYoung 1 r)) g μ := by
  have hb : 0 < β ^ (1 / r) := Real.rpow_pos_of_pos hβ _
  have hbn : 0 ≤ β ^ (-(1 / r)) := by positivity
  rw [funext (youngComplement_expPowYoung hβ hr),
    eAmemiyaNorm_comp_div _ (Real.toNNReal_pos.2 hb) g μ,
    ← ENNReal.coe_inv (Real.toNNReal_pos.2 hb).ne', ENNReal.ofReal_eq_coe_nnreal hbn]
  congr 2; apply NNReal.eq
  rw [NNReal.coe_inv, Real.coe_toNNReal _ hb.le, NNReal.coe_mk, Real.rpow_neg hβ.le]

/-- Real-valued Amemiya scaling law for `youngComplement (expPowYoung β r)`. -/
theorem amemiyaNorm_youngComplement_expPowYoung {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {β r : ℝ} (hβ : 0 < β) (hr : 0 < r) (g : α → E) (μ : Measure α) :
    amemiyaNorm (youngComplement (expPowYoung β r)) g μ =
      β ^ (-(1 / r)) * amemiyaNorm (youngComplement (expPowYoung 1 r)) g μ := by
  rw [amemiyaNorm_def, eAmemiyaNorm_youngComplement_expPowYoung hβ hr g μ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), amemiyaNorm_def]

/-- Concrete Zygmund $L(\log L)^{1/r}$ upper bound for `eAmemiyaNorm (M_{β,r}^*) g μ`. -/
theorem eAmemiyaNorm_youngComplement_expPowYoung_le {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) (g : α → E) (μ : Measure α) :
    eAmemiyaNorm (youngComplement (expPowYoung β r)) g μ ≤
      ENNReal.ofReal (β ^ (-(1 / r))) *
        (1 + ∫⁻ x, ENNReal.ofReal (‖g x‖ * (Real.log (1 + ‖g x‖)) ^ (1 / r)) ∂μ) := by
  rw [eAmemiyaNorm_youngComplement_expPowYoung hβ (zero_lt_one.trans_le hr) g μ]
  refine mul_le_mul_of_nonneg_left ((eAmemiyaNorm_le_of_pos _ g μ zero_lt_one).trans ?_) zero_le
  simp only [ENNReal.coe_one, inv_one, one_mul]
  exact add_le_add_right (lintegral_mono fun x ↦ by
    simpa [coe_nnNorm] using youngComplement_expPowYoung_one_left_le hr ‖g x‖₊) 1

/-- Real-valued Zygmund $L(\log L)^{1/r}$ upper bound for `amemiyaNorm (M_{β,r}^*) g μ`. -/
theorem amemiyaNorm_youngComplement_expPowYoung_le {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) {g : α → E} {μ : Measure α}
    (hg : Integrable (fun x ↦ ‖g x‖ * (Real.log (1 + ‖g x‖)) ^ (1 / r)) μ) :
    amemiyaNorm (youngComplement (expPowYoung β r)) g μ ≤
      β ^ (-(1 / r)) * (1 + ∫ x, ‖g x‖ * (Real.log (1 + ‖g x‖)) ^ (1 / r) ∂μ) := by
  have hnn : 0 ≤ᵐ[μ] fun x ↦ ‖g x‖ * (Real.log (1 + ‖g x‖)) ^ (1 / r) :=
    Eventually.of_forall fun x ↦ mul_nonneg (norm_nonneg _)
      (Real.rpow_nonneg (Real.log_nonneg (by linarith [norm_nonneg (g x)])) _)
  have hl_eq : ∫⁻ x, ENNReal.ofReal (‖g x‖ * (Real.log (1 + ‖g x‖)) ^ (1 / r)) ∂μ =
      ENNReal.ofReal (∫ x, ‖g x‖ * (Real.log (1 + ‖g x‖)) ^ (1 / r) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hg hnn).symm
  have hrhs_fin : ENNReal.ofReal (β ^ (-(1 / r))) *
      (1 + ∫⁻ x, ENNReal.ofReal (‖g x‖ * (Real.log (1 + ‖g x‖)) ^ (1 / r)) ∂μ) ≠ ∞ := by
    rw [hl_eq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
  rw [amemiyaNorm_def]
  refine (ENNReal.toReal_mono hrhs_fin
    (eAmemiyaNorm_youngComplement_expPowYoung_le hβ hr g μ)).trans_eq ?_
  rw [hl_eq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

end ExpPowYoung

section ExpLogIntegralPair

/-- The *integral exponential Young function* `∫⁻ u in Ioc 0 (α * t), ofReal (exp(u^(1/θ)) - 1)`. -/
def expIntYoung (α θ : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ u in Ioc (0 : ℝ) (α * (t : ℝ)), ENNReal.ofReal (Real.exp (u ^ (1 / θ)) - 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.expIntYoung`. -/
theorem expIntYoung_def (α θ : ℝ) : expIntYoung α θ = fun t : ℝ≥0 ↦
    ∫⁻ u in Ioc (0 : ℝ) (α * (t : ℝ)), ENNReal.ofReal (Real.exp (u ^ (1 / θ)) - 1) := (rfl)

@[simp, grind =] theorem expIntYoung_apply (α θ : ℝ) (t : ℝ≥0) : expIntYoung α θ t =
    ∫⁻ u in Ioc (0 : ℝ) (α * (t : ℝ)), ENNReal.ofReal (Real.exp (u ^ (1 / θ)) - 1) := (rfl)

/-- The *integral logarithmic-power Young function* `∫⁻ v in Ioc 0 (s/α), ofReal ((log(v+1))^θ)`. -/
def logPowIntYoung (α θ : ℝ) (s : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ v in Ioc (0 : ℝ) ((s : ℝ) / α), ENNReal.ofReal ((Real.log (v + 1)) ^ θ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.logPowIntYoung`. -/
theorem logPowIntYoung_def (α θ : ℝ) : logPowIntYoung α θ = fun s : ℝ≥0 ↦
    ∫⁻ v in Ioc (0 : ℝ) ((s : ℝ) / α), ENNReal.ofReal ((Real.log (v + 1)) ^ θ) := (rfl)

@[simp, grind =] theorem logPowIntYoung_apply (α θ : ℝ) (s : ℝ≥0) : logPowIntYoung α θ s =
    ∫⁻ v in Ioc (0 : ℝ) ((s : ℝ) / α), ENNReal.ofReal ((Real.log (v + 1)) ^ θ) := (rfl)

private lemma expIntDensity_props {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (fun u : ℝ ↦ Real.exp (u ^ (1 / θ)) - 1) (Ici 0) ∧
      StrictMonoOn (fun u : ℝ ↦ Real.exp (u ^ (1 / θ)) - 1) (Ici 0) ∧
      (Real.exp ((0 : ℝ) ^ (1 / θ)) - 1 = 0) := by
  have h1 : 0 < 1 / θ := by positivity
  refine ⟨(Real.continuous_exp.comp_continuousOn
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr h1.le)).sub continuousOn_const,
    fun a (ha : 0 ≤ a) b (_ : 0 ≤ b) hab ↦
      sub_lt_sub_right (Real.exp_lt_exp.2 (Real.rpow_lt_rpow ha hab h1)) 1,
    by rw [Real.zero_rpow h1.ne', Real.exp_zero, sub_self]⟩

private lemma continuousOn_log_add_one : ContinuousOn (fun v : ℝ ↦ Real.log (v + 1)) (Ici 0) :=
  Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
    fun _ (hv : 0 ≤ _) ↦ mem_compl_singleton_iff.2 (by dsimp; linarith)

private lemma logPowDensity_props {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (fun v : ℝ ↦ (Real.log (v + 1)) ^ θ) (Ici 0) ∧
      StrictMonoOn (fun v : ℝ ↦ (Real.log (v + 1)) ^ θ) (Ici 0) ∧
      ((Real.log ((0 : ℝ) + 1)) ^ θ = 0) :=
  ⟨continuousOn_log_add_one.rpow_const fun _ _ ↦ Or.inr hθ.le,
    fun a (ha : 0 ≤ a) _ (_ : 0 ≤ _) hab ↦ Real.rpow_lt_rpow (Real.log_nonneg (by linarith))
      (Real.log_lt_log (by linarith) (by linarith)) hθ,
    by rw [zero_add, Real.log_one, Real.zero_rpow hθ.ne']⟩

private lemma expIntYoung_eq_comp {α θ : ℝ} (hα : 0 ≤ α) (t : ℝ≥0) :
    expIntYoung α θ t =
      integralYoung (fun u ↦ Real.exp (u ^ (1 / θ)) - 1) (α.toNNReal * t) := by
  rw [expIntYoung_apply, integralYoung_apply, NNReal.coe_mul, Real.coe_toNNReal α hα]

private lemma logPowIntYoung_eq_comp {α θ : ℝ} (hα : 0 ≤ α) (s : ℝ≥0) :
    logPowIntYoung α θ s =
      integralYoung (fun v ↦ (Real.log (v + 1)) ^ θ) (s / α.toNNReal) := by
  rw [logPowIntYoung_apply, integralYoung_apply, NNReal.coe_div, Real.coe_toNNReal α hα]

/-- `expIntYoung α θ` is a Young function for `0 < α` and `0 < θ`. -/
theorem isYoungFunction_expIntYoung {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    IsYoungFunction (expIntYoung α θ) := by
  obtain ⟨hc, hm, h0⟩ := expIntDensity_props hθ
  have hbase : IsYoungFunction (integralYoung (fun u ↦ Real.exp (u ^ (1 / θ)) - 1)) :=
    isYoungFunction_integralYoung hc hm.monotoneOn h0
      ⟨1, zero_lt_one, by rw [Real.one_rpow, sub_pos, Real.one_lt_exp_iff]; exact zero_lt_one⟩
  rw [funext (expIntYoung_eq_comp hα.le)]
  exact IsYoungFunction.comp_mul hbase (Real.toNNReal_pos.2 hα)

/-- `logPowIntYoung α θ` is a Young function for `0 < α` and `0 ≤ θ`. -/
theorem isYoungFunction_logPowIntYoung {α θ : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) :
    IsYoungFunction (logPowIntYoung α θ) := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · have heq : logPowIntYoung α 0 = fun s ↦ powerYoung 1 (α.toNNReal⁻¹ * s) := by
      ext s; rw [logPowIntYoung_apply, powerYoung_apply]
      have hcongr : ∫⁻ v in Ioc (0 : ℝ) ((s : ℝ) / α),
          ENNReal.ofReal ((Real.log (v + 1)) ^ (0 : ℝ)) =
          ∫⁻ _ in Ioc (0 : ℝ) ((s : ℝ) / α), (1 : ℝ≥0∞) :=
        setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by simp
      rw [hcongr, setLIntegral_const, Real.volume_Ioc, one_mul, sub_zero, ENNReal.rpow_one,
        ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      congr 1; apply NNReal.eq
      rw [NNReal.coe_mk, NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal α hα.le, div_eq_inv_mul]
    rw [heq]
    exact IsYoungFunction.comp_mul (isYoungFunction_powerYoung le_rfl)
      (inv_pos.2 (Real.toNNReal_pos.2 hα))
  · obtain ⟨hc, hm, h0⟩ := logPowDensity_props hθ_pos
    have hbase : IsYoungFunction (integralYoung (fun v ↦ (Real.log (v + 1)) ^ θ)) :=
      isYoungFunction_integralYoung hc hm.monotoneOn h0
        ⟨1, zero_lt_one, by
          rw [one_add_one_eq_two]
          exact Real.rpow_pos_of_pos (Real.log_pos one_lt_two) θ⟩
    have heq : logPowIntYoung α θ =
        fun s ↦ integralYoung (fun v ↦ (Real.log (v + 1)) ^ θ) (α.toNNReal⁻¹ * s) := by
      ext s; rw [logPowIntYoung_eq_comp hα.le, div_eq_inv_mul]
    rw [heq]; exact IsYoungFunction.comp_mul hbase (inv_pos.2 (Real.toNNReal_pos.2 hα))

/-- Exact Legendre–Fenchel complement `youngComplement (expIntYoung α θ) = logPowIntYoung α θ`. -/
theorem youngComplement_expIntYoung {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    youngComplement (expIntYoung α θ) = logPowIntYoung α θ := by
  obtain ⟨hc1, hm1, h01⟩ := expIntDensity_props hθ
  obtain ⟨hc2, _, _⟩ := logPowDensity_props hθ
  have hinv₁ : ∀ u, 0 ≤ u → (Real.log ((Real.exp (u ^ (1 / θ)) - 1) + 1)) ^ θ = u := fun u hu ↦ by
    rw [sub_add_cancel, Real.log_exp, ← Real.rpow_mul hu, one_div_mul_cancel hθ.ne', Real.rpow_one]
  have hinv₂ : ∀ v, 0 ≤ v → Real.exp (((Real.log (v + 1)) ^ θ) ^ (1 / θ)) - 1 = v := fun v hv ↦ by
    rw [← Real.rpow_mul (Real.log_nonneg (by linarith)), mul_one_div_cancel hθ.ne', Real.rpow_one,
      Real.exp_log (by linarith), add_sub_cancel_right]
  ext s
  rw [funext (expIntYoung_eq_comp hα.le), youngComplement_comp_mul _ (Real.toNNReal_pos.2 hα) s,
    youngComplement_integralYoung hc1 hc2 hm1 h01 hinv₁ hinv₂, logPowIntYoung_eq_comp hα.le]

/-- Reciprocal complement `youngComplement (logPowIntYoung α θ) = expIntYoung α θ`. -/
theorem youngComplement_logPowIntYoung {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    youngComplement (logPowIntYoung α θ) = expIntYoung α θ := by
  obtain ⟨hc1, _, _⟩ := expIntDensity_props hθ
  obtain ⟨hc2, hm2, h02⟩ := logPowDensity_props hθ
  have hinv₁ : ∀ v, 0 ≤ v → Real.exp (((Real.log (v + 1)) ^ θ) ^ (1 / θ)) - 1 = v := fun v hv ↦ by
    rw [← Real.rpow_mul (Real.log_nonneg (by linarith)), mul_one_div_cancel hθ.ne', Real.rpow_one,
      Real.exp_log (by linarith), add_sub_cancel_right]
  have hinv₂ : ∀ u, 0 ≤ u → (Real.log ((Real.exp (u ^ (1 / θ)) - 1) + 1)) ^ θ = u := fun u hu ↦ by
    rw [sub_add_cancel, Real.log_exp, ← Real.rpow_mul hu, one_div_mul_cancel hθ.ne', Real.rpow_one]
  ext t
  have heq : logPowIntYoung α θ =
      fun s ↦ integralYoung (fun v ↦ (Real.log (v + 1)) ^ θ) (α.toNNReal⁻¹ * s) := by
    ext s; rw [logPowIntYoung_eq_comp hα.le, div_eq_inv_mul]
  rw [heq, youngComplement_comp_mul _ (inv_pos.2 (Real.toNNReal_pos.2 hα)) t,
    youngComplement_integralYoung hc2 hc1 hm2 h02 hinv₁ hinv₂, div_inv_eq_mul, mul_comm,
    expIntYoung_eq_comp hα.le]

/-- Sharp Young equality characterization for `(expIntYoung α θ, logPowIntYoung α θ)`. -/
theorem mul_eq_expIntYoung_add_logPowIntYoung_iff {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ)
    (t s : ℝ≥0) :
    (t : ℝ≥0∞) * (s : ℝ≥0∞) = expIntYoung α θ t + logPowIntYoung α θ s ↔
      (s : ℝ) = α * (Real.exp ((α * (t : ℝ)) ^ (1 / θ)) - 1) := by
  obtain ⟨hc1, hm1, h01⟩ := expIntDensity_props hθ
  obtain ⟨hc2, _, _⟩ := logPowDensity_props hθ
  have hinv₁ : ∀ u, 0 ≤ u → (Real.log ((Real.exp (u ^ (1 / θ)) - 1) + 1)) ^ θ = u := fun u hu ↦ by
    rw [sub_add_cancel, Real.log_exp, ← Real.rpow_mul hu, one_div_mul_cancel hθ.ne', Real.rpow_one]
  have hinv₂ : ∀ v, 0 ≤ v → Real.exp (((Real.log (v + 1)) ^ θ) ^ (1 / θ)) - 1 = v := fun v hv ↦ by
    rw [← Real.rpow_mul (Real.log_nonneg (by linarith)), mul_one_div_cancel hθ.ne', Real.rpow_one,
      Real.exp_log (by linarith), add_sub_cancel_right]
  have ha : 0 < α.toNNReal := Real.toNNReal_pos.2 hα
  have hmul : (t : ℝ≥0∞) * (s : ℝ≥0∞) =
      ((α.toNNReal * t : ℝ≥0) : ℝ≥0∞) * ((s / α.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_mul, ← ENNReal.coe_mul]; congr 1
    rw [mul_comm α.toNNReal t, mul_assoc, mul_div_cancel₀ _ ha.ne']
  rw [hmul, expIntYoung_eq_comp hα.le, logPowIntYoung_eq_comp hα.le,
    mul_eq_integralYoung_add_iff hc1 hc2 hm1 h01 hinv₁ hinv₂,
    NNReal.coe_div, NNReal.coe_mul, Real.coe_toNNReal α hα.le, div_eq_iff hα.ne']
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Pointwise Moser–Trudinger upper bound `expIntYoung α θ t ≤ (α * t) * expPowYoung ...`. -/
theorem expIntYoung_le_mul_expPowYoung {α θ : ℝ} (hα : 0 ≤ α) (hθ : 0 < θ) (t : ℝ≥0) :
    expIntYoung α θ t ≤
      ENNReal.ofReal (α * (t : ℝ)) * expPowYoung (α ^ (1 / θ)) (1 / θ) t := by
  rw [expIntYoung_apply, expPowYoung_apply]
  have hmono : ∫⁻ u in Ioc (0 : ℝ) (α * (t : ℝ)), ENNReal.ofReal (Real.exp (u ^ (1 / θ)) - 1) ≤
      ∫⁻ _ in Ioc (0 : ℝ) (α * (t : ℝ)),
        ENNReal.ofReal (Real.exp (α ^ (1 / θ) * (t : ℝ) ^ (1 / θ)) - 1) :=
    setLIntegral_mono measurable_const fun u hu ↦ ENNReal.ofReal_le_ofReal <| by
      rw [← Real.mul_rpow hα t.coe_nonneg]
      exact sub_le_sub_right (Real.exp_le_exp.2 (Real.rpow_le_rpow hu.1.le hu.2 (by positivity))) 1
  refine hmono.trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

/-- Alternating polynomial `P_m(x) = ∑_{k=0}^m (-1)^k (m! / (m - k)!) x^{m - k}`. -/
def logPowPoly (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ k * ((Nat.factorial m : ℝ) / (Nat.factorial (m - k) : ℝ)) * x ^ (m - k)

/-- Definitional unfolding of `PaperLib.MeasureTheory.logPowPoly`. -/
theorem logPowPoly_def (m : ℕ) (x : ℝ) : logPowPoly m x =
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k * ((Nat.factorial m : ℝ) / (Nat.factorial (m - k) : ℝ)) * x ^ (m - k) := (rfl)

@[simp] theorem logPowPoly_zero (x : ℝ) : logPowPoly 0 x = 1 := by simp [logPowPoly_def]

private lemma logPowPoly_succ (m : ℕ) (x : ℝ) :
    logPowPoly (m + 1) x = x ^ (m + 1) - (m + 1 : ℝ) * logPowPoly m x := by
  rw [logPowPoly_def, Finset.sum_range_succ', pow_zero, Nat.sub_zero,
    div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul, one_mul, add_comm,
    logPowPoly_def, Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ (k + 1) * ((Nat.factorial (m + 1) : ℝ) / (Nat.factorial (m + 1 - (k + 1)) : ℝ)) *
        x ^ (m + 1 - (k + 1)) =
      -(∑ k ∈ Finset.range (m + 1), (m + 1 : ℝ) *
        ((-1 : ℝ) ^ k * ((Nat.factorial m : ℝ) / (Nat.factorial (m - k) : ℝ)) * x ^ (m - k))) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.succ_sub_succ_eq_sub, pow_succ (-1 : ℝ), Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]; ring
  rw [hsum]; ring

private lemma hasDerivAt_logPowAntideriv (m : ℕ) :
    ∀ v : ℝ, -1 < v → HasDerivAt
      (fun u : ℝ ↦ (u + 1) * logPowPoly m (Real.log (u + 1)) +
        (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ))
      ((Real.log (v + 1)) ^ m) v := by
  induction m with
  | zero =>
    intro v _
    have h := (((hasDerivAt_id' v).add_const (1 : ℝ)).mul
      (hasDerivAt_const v (1 : ℝ))).add_const ((-1 : ℝ) ^ 1 * (Nat.factorial 0 : ℝ))
    exact (h.congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ by simp [logPowPoly_zero])).congr_deriv (by ring)
  | succ m ih =>
    intro v hv
    have hv1 : 0 < v + 1 := by linarith
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (u + 1)) (1 / (v + 1)) v :=
      ((hasDerivAt_id' v).add_const (1 : ℝ)).log hv1.ne'
    have hpow := (hasDerivAt_pow (m + 1) (Real.log (v + 1))).comp v hlog
    have hterm1 := ((hasDerivAt_id' v).add_const (1 : ℝ)).mul hpow
    have hcomb := (hterm1.sub ((ih v hv).const_mul (m + 1 : ℝ))).add_const
      ((m + 1 : ℝ) * ((-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ)) +
        (-1 : ℝ) ^ (m + 2) * ((m + 1).factorial : ℝ))
    refine (hcomb.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · dsimp; rw [logPowPoly_succ]; ring
    · have hcancel : (v + 1) * ((m + 1 : ℕ) * (Real.log (v + 1)) ^ m * (1 / (v + 1))) =
          (m + 1 : ℝ) * (Real.log (v + 1)) ^ m := by
        rw [Nat.cast_add, Nat.cast_one, one_div, mul_comm _ (v + 1)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ hv1.ne', one_mul]
      simp only [Function.comp_apply, Nat.add_sub_cancel]
      rw [hcancel]; ring

/-- Closed-form antiderivative identity for `logPowIntYoung α m` (`m : ℕ`, `0 < α`). -/
theorem logPowIntYoung_nat_eq {α : ℝ} (hα : 0 < α) (m : ℕ) (s : ℝ≥0) :
    logPowIntYoung α (m : ℝ) s = ENNReal.ofReal
      ((1 + (s : ℝ) / α) * logPowPoly m (Real.log (1 + (s : ℝ) / α)) +
        (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ)) := by
  have hcont : ContinuousOn (fun v : ℝ ↦ (Real.log (v + 1)) ^ m) (Ici 0) :=
    continuousOn_log_add_one.pow m
  have hnn : ∀ v, 0 ≤ v → 0 ≤ (Real.log (v + 1)) ^ m := fun v hv ↦
    pow_nonneg (Real.log_nonneg (by linarith)) m
  rw [logPowIntYoung_apply]
  have hcongr : ∫⁻ v in Ioc (0 : ℝ) ((s : ℝ) / α), ENNReal.ofReal ((Real.log (v + 1)) ^ (m : ℝ)) =
      integralYoung (fun v ↦ (Real.log (v + 1)) ^ m) (s / α.toNNReal) := by
    rw [integralYoung_apply, NNReal.coe_div, Real.coe_toNNReal α hα.le]
    exact setLIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by rw [Real.rpow_natCast]
  rw [hcongr, integralYoung_eq_ofReal_intervalIntegral hcont hnn, NNReal.coe_div,
    Real.coe_toNNReal α hα.le]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (s : ℝ) / α)
    (f := fun u : ℝ ↦ (u + 1) * logPowPoly m (Real.log (u + 1)) +
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ))
    (f' := fun v : ℝ ↦ (Real.log (v + 1)) ^ m)
    (fun v hv ↦ hasDerivAt_logPowAntideriv m v
      (by
        have hv0 : 0 ≤ v := uIcc_subset_Ici_zero le_rfl (by positivity) hv
        linarith))
    ((hcont.mono (uIcc_subset_Ici_zero le_rfl (by positivity))).intervalIntegrable)
  have hF0 : ((0 : ℝ) + 1) * logPowPoly m (Real.log ((0 : ℝ) + 1)) +
      (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) = 0 := by
    have hP0 : ∀ k : ℕ, logPowPoly k 0 = (-1 : ℝ) ^ k * (k.factorial : ℝ) := fun k ↦ by
      induction k with
      | zero => simp [logPowPoly_zero]
      | succ k ih =>
        rw [logPowPoly_succ, zero_pow (Nat.succ_ne_zero k), zero_sub, ih, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ (-1 : ℝ)]
        ring
    rw [zero_add, Real.log_one, one_mul, hP0 m, pow_succ (-1 : ℝ)]; ring
  rw [hftc, hF0, sub_zero, add_comm (1 : ℝ) ((s : ℝ) / α)]

private lemma log_mul_add_one_le {a v : ℝ} (ha : 1 ≤ a) (hv : 0 ≤ v) :
    Real.log (a * v + 1) ≤ a * Real.log (v + 1) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.2 (by positivity : 0 < a * v + 1))
    (mem_Ioi.2 zero_lt_one) (inv_nonneg.2 ha0.le)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ ha)) (add_sub_cancel _ _)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hc
  have hcomb : a⁻¹ * (a * v + 1) + (1 - a⁻¹) * 1 = v + 1 := by field_simp; ring
  rw [hcomb] at hc
  exact (inv_mul_le_iff₀ ha0).1 hc

/-- Submultiplicative dilation bound `logPowIntYoung α θ (s / c) ≤ c^(-(θ+1)) * ...` (`c ≤ 1`). -/
theorem logPowIntYoung_div_le {α θ : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) {c : ℝ≥0} (hc0 : 0 < c)
    (hc1 : c ≤ 1) (s : ℝ≥0) :
    logPowIntYoung α θ (s / c) ≤
      ENNReal.ofReal ((c : ℝ) ^ (-(θ + 1))) * logPowIntYoung α θ s := by
  have hc_pos : 0 < (c : ℝ) := by exact_mod_cast hc0
  have hinv_ge1 : 1 ≤ (c : ℝ)⁻¹ := (one_le_inv₀ hc_pos).2 (by exact_mod_cast hc1)
  have hcont : ContinuousOn (fun v : ℝ ↦ (Real.log (v + 1)) ^ θ) (Ici 0) :=
    continuousOn_log_add_one.rpow_const fun _ _ ↦ Or.inr hθ
  have hnn : ∀ v, 0 ≤ v → 0 ≤ (Real.log (v + 1)) ^ θ := fun v hv ↦
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) θ
  rw [logPowIntYoung_eq_comp hα.le, logPowIntYoung_eq_comp hα.le,
    integralYoung_eq_ofReal_intervalIntegral hcont hnn,
    integralYoung_eq_ofReal_intervalIntegral hcont hnn,
    NNReal.coe_div, NNReal.coe_div, NNReal.coe_div, Real.coe_toNNReal α hα.le,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hchg : ∫ u in (0 : ℝ)..((s : ℝ) / (c : ℝ) / α), (Real.log (u + 1)) ^ θ =
      (c : ℝ)⁻¹ * ∫ v in (0 : ℝ)..((s : ℝ) / α), (Real.log ((c : ℝ)⁻¹ * v + 1)) ^ θ := by
    have hm := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ (Real.log (u + 1)) ^ θ) (inv_ne_zero hc_pos.ne') (a := 0) (b := (s : ℝ) / α)
    simp only [inv_inv, smul_eq_mul, mul_zero] at hm
    have hbd : (s : ℝ) / (c : ℝ) / α = (c : ℝ)⁻¹ * ((s : ℝ) / α) := by
      rw [div_div, mul_comm (c : ℝ) α, ← div_div, inv_mul_eq_div]
    rw [hbd, hm, inv_mul_cancel_left₀ hc_pos.ne']
  rw [hchg]
  have hcomp_cont : ContinuousOn (fun v : ℝ ↦ (Real.log ((c : ℝ)⁻¹ * v + 1)) ^ θ) (Ici 0) :=
    hcont.comp ((continuous_const.mul continuous_id).continuousOn (s := Ici (0 : ℝ)))
      fun v (hv : 0 ≤ v) ↦ mem_Ici.2 (mul_nonneg (inv_nonneg.2 hc_pos.le) hv)
  have hpt : ∫ v in (0 : ℝ)..((s : ℝ) / α), (Real.log ((c : ℝ)⁻¹ * v + 1)) ^ θ ≤
      (c : ℝ) ^ (-θ) * ∫ v in (0 : ℝ)..((s : ℝ) / α), (Real.log (v + 1)) ^ θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity)
      (hcomp_cont.mono (uIcc_subset_Ici_zero le_rfl (by positivity))).intervalIntegrable
      (((hcont.mono (uIcc_subset_Ici_zero le_rfl (by positivity))).intervalIntegrable).const_mul _)
      fun v hv ↦ ?_
    refine (Real.rpow_le_rpow
      (Real.log_nonneg (by linarith [hv.1, mul_nonneg (inv_nonneg.2 hc_pos.le) hv.1]))
      (log_mul_add_one_le hinv_ge1 hv.1) hθ).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.log_nonneg (by linarith [hv.1])),
      Real.inv_rpow hc_pos.le, Real.rpow_neg hc_pos.le]
  refine (mul_le_mul_of_nonneg_left hpt (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_neg_one (c : ℝ), ← Real.rpow_add hc_pos]; ring_nf

/-- `logPowIntYoung α θ` satisfies the global `Δ₂` condition (`0 < α`, `0 ≤ θ`). -/
theorem satisfiesDelta2_logPowIntYoung {α θ : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) :
    SatisfiesDelta2 (logPowIntYoung α θ) := by
  rw [satisfiesDelta2_iff]
  have hnn : 0 ≤ (2 : ℝ) ^ (θ + 1) := by positivity
  refine ⟨((2 : ℝ) ^ (θ + 1)).toNNReal, fun s ↦ ?_⟩
  rw [show 2 * s = s / (2⁻¹ : ℝ≥0) by rw [div_inv_eq_mul, mul_comm]]
  refine (logPowIntYoung_div_le hα hθ (by norm_num) (by norm_num) s).trans_eq ?_
  congr 1; rw [← ENNReal.ofReal_coe_nnreal]; congr 1
  rw [NNReal.coe_inv, NNReal.coe_ofNat, Real.coe_toNNReal _ hnn,
    ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul zero_le_two, neg_one_mul, neg_neg]

/-- Pointwise Zygmund bound `logPowIntYoung α θ s ≤ (s / α) * (log(1 + s / α)) ^ θ`. -/
theorem logPowIntYoung_le_mul_log {α θ : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (s : ℝ≥0) :
    logPowIntYoung α θ s ≤
      ENNReal.ofReal (((s : ℝ) / α) * (Real.log (1 + (s : ℝ) / α)) ^ θ) := by
  rw [logPowIntYoung_apply]
  have hmono : ∫⁻ v in Ioc (0 : ℝ) ((s : ℝ) / α), ENNReal.ofReal ((Real.log (v + 1)) ^ θ) ≤
      ∫⁻ _ in Ioc (0 : ℝ) ((s : ℝ) / α), ENNReal.ofReal ((Real.log (1 + (s : ℝ) / α)) ^ θ) :=
    setLIntegral_mono measurable_const fun v hv ↦ ENNReal.ofReal_le_ofReal <|
      Real.rpow_le_rpow (Real.log_nonneg (by linarith [hv.1]))
        (Real.log_le_log (by linarith [hv.1]) (by linarith [hv.2])) hθ
  refine hmono.trans_eq ?_
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm,
    ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- Zygmund $L(\log L)^\theta$ upper bound for `eAmemiyaNorm (logPowIntYoung α θ) g μ`. -/
theorem eAmemiyaNorm_logPowIntYoung_le {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E]
    {α θ : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) (g : X → E) (μ : Measure X) {c : ℝ≥0} (hc : 0 < c) :
    eAmemiyaNorm (logPowIntYoung α θ) g μ ≤ (c : ℝ≥0∞) * (1 + ∫⁻ x, ENNReal.ofReal
      ((‖g x‖ / ((c : ℝ) * α)) * (Real.log (1 + ‖g x‖ / ((c : ℝ) * α))) ^ θ) ∂μ) := by
  refine (eAmemiyaNorm_le_mul_one_add_div _ g μ hc).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add_right (lintegral_mono fun x ↦ ?_) 1) zero_le
  simpa [NNReal.coe_div, coe_nnNorm, div_div] using logPowIntYoung_le_mul_log hα hθ (‖g x‖₊ / c)

end ExpLogIntegralPair

section Witnesses

/-- Exact Luxemburg norm of a finite-measure indicator under `expPowYoung β r`. -/
theorem eLuxemburgNorm_expPowYoung_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (hs0 : μ s ≠ 0) (hsfin : μ s ≠ ∞)
    {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) :
    eLuxemburgNorm (expPowYoung β r) (s.indicator (fun _ ↦ (1 : ℝ))) μ =
      ENNReal.ofReal ((β⁻¹ * Real.log (1 + (μ s).toReal⁻¹)) ^ (-(1 / r))) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hμ_pos : 0 < (μ s).toReal := ENNReal.toReal_pos hs0 hsfin
  have hlog_pos : 0 < Real.log (1 + (μ s).toReal⁻¹) :=
    Real.log_pos (by linarith [inv_pos.2 hμ_pos])
  let c₀ : ℝ := (β⁻¹ * Real.log (1 + (μ s).toReal⁻¹)) ^ (-(1 / r))
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
  have hc₀_pow : (c₀⁻¹) ^ r = β⁻¹ * Real.log (1 + (μ s).toReal⁻¹) := by
    rw [Real.inv_rpow hc₀_pos.le]
    dsimp [c₀]
    rw [← Real.rpow_mul (by positivity), neg_mul, one_div_mul_cancel hr0.ne',
      Real.rpow_neg_one, inv_inv]
  have hf_meas : AEStronglyMeasurable (s.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
    aestronglyMeasurable_const.indicator hs
  have hint_eq : ∀ c : ℝ≥0, 0 < c →
      ∫⁻ x, expPowYoung β r (‖s.indicator (fun _ : α ↦ (1 : ℝ)) x‖₊ / c) ∂μ =
        ENNReal.ofReal (Real.exp (β * ((c : ℝ)⁻¹) ^ r) - 1) * μ s := fun c _ ↦ by
    have hind : (fun x ↦ expPowYoung β r (‖s.indicator (fun _ : α ↦ (1 : ℝ)) x‖₊ / c)) =
        s.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (β * ((c : ℝ)⁻¹) ^ r) - 1)) := by
      ext x; by_cases hx : x ∈ s
      · simp [hx, expPowYoung_apply, div_eq_inv_mul]
      · rw [indicator_of_notMem hx, nnNorm_zero, zero_div, expPowYoung_zero hr0.ne',
          indicator_of_notMem hx]
    rw [hind, lintegral_indicator hs, setLIntegral_const]
  refine le_antisymm ?_ ?_
  · let c₀n : ℝ≥0 := ⟨c₀, hc₀_pos.le⟩
    have hc₀n_pos : 0 < c₀n := hc₀_pos
    have hc₀_coe : ENNReal.ofReal c₀ = (c₀n : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hc₀_pos.le
    rw [hc₀_coe, eLuxemburgNorm_le_coe_iff (isYoungFunction_expPowYoung hβ hr) hf_meas hc₀n_pos,
      hint_eq c₀n hc₀n_pos]
    change ENNReal.ofReal (Real.exp (β * (c₀⁻¹) ^ r) - 1) * μ s ≤ 1
    rw [hc₀_pow, mul_inv_cancel_left₀ hβ.ne', Real.exp_log (by positivity), add_sub_cancel_left,
      ← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hs0),
      ENNReal.inv_mul_cancel hs0 hsfin]
  · rw [eLuxemburgNorm_def]
    refine le_iInf₂ fun c hc_pos ↦ le_iInf fun hle1 ↦ le_of_not_gt fun hlt ↦ ?_
    have hc_real : (c : ℝ) < c₀ := by
      rw [ENNReal.ofReal_eq_coe_nnreal hc₀_pos.le, ENNReal.coe_lt_coe] at hlt
      exact hlt
    have hpow_gt : β⁻¹ * Real.log (1 + (μ s).toReal⁻¹) < ((c : ℝ)⁻¹) ^ r := by
      have h1 : c₀⁻¹ < (c : ℝ)⁻¹ := inv_strictAnti₀ (by exact_mod_cast hc_pos) hc_real
      simpa [hc₀_pow] using Real.rpow_lt_rpow (by positivity) h1 hr0
    have hexp_gt : (μ s).toReal⁻¹ < Real.exp (β * ((c : ℝ)⁻¹) ^ r) - 1 := by
      have hm := mul_lt_mul_of_pos_left hpow_gt hβ
      rw [mul_inv_cancel_left₀ hβ.ne'] at hm
      have he := Real.exp_lt_exp.2 hm
      rw [Real.exp_log (by positivity)] at he; linarith
    have hexp_pos : 0 < Real.exp (β * ((c : ℝ)⁻¹) ^ r) - 1 := (inv_pos.2 hμ_pos).trans hexp_gt
    have hprod_gt : 1 < ENNReal.ofReal (Real.exp (β * ((c : ℝ)⁻¹) ^ r) - 1) * μ s := by
      rw [← ENNReal.ofReal_toReal hsfin, ← ENNReal.ofReal_mul hexp_pos.le,
        ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (mul_pos hexp_pos hμ_pos)]
      have hm := mul_lt_mul_of_pos_right hexp_gt hμ_pos
      rwa [inv_mul_cancel₀ hμ_pos.ne'] at hm
    exact (hint_eq c hc_pos ▸ hle1).not_gt hprod_gt

/-- Positive `MemOrlicz` witness: finite-measure indicators belong to `L^{M_{β,r}}(μ)`. -/
theorem memOrlicz_expPowYoung_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (hsfin : μ s ≠ ∞)
    {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) :
    MemOrlicz (expPowYoung β r) (s.indicator (fun _ ↦ (1 : ℝ))) μ := by
  rw [memOrlicz_iff]
  refine ⟨aestronglyMeasurable_const.indicator hs, ?_⟩
  rcases eq_or_ne (μ s) 0 with hs0 | hs0
  · have hae : s.indicator (fun _ : α ↦ (1 : ℝ)) =ᵐ[μ] 0 := indicator_meas_zero hs0
    have h0 := (eLuxemburgNorm_eq_zero_iff (isYoungFunction_expPowYoung hβ hr)
      (aestronglyMeasurable_const.indicator hs)).2
      (hae.mono fun _ hx ↦ by rw [hx, Pi.zero_apply, norm_zero])
    rw [h0]; exact ENNReal.zero_lt_top
  · rw [eLuxemburgNorm_expPowYoung_indicator_one hs hs0 hsfin hβ hr]
    exact ENNReal.ofReal_lt_top

/-- Positive `eAmemiyaNorm` witness on any positive finite-measure set (`0 < μ s < ∞`). -/
theorem eAmemiyaNorm_youngComplement_expPowYoung_indicator_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (hs0 : μ s ≠ 0) (hsfin : μ s ≠ ∞)
    {β r : ℝ} (hβ : 0 < β) (hr : 1 ≤ r) :
    0 < eAmemiyaNorm (youngComplement (expPowYoung β r)) (s.indicator (fun _ ↦ (1 : ℝ))) μ ∧
      eAmemiyaNorm (youngComplement (expPowYoung β r)) (s.indicator (fun _ ↦ (1 : ℝ))) μ < ∞ := by
  have hY := (isYoungFunction_expPowYoung hβ hr).youngComplement
  have hf : AEStronglyMeasurable (s.indicator (fun _ : α ↦ (1 : ℝ))) μ :=
    aestronglyMeasurable_const.indicator hs
  refine ⟨?_, (eAmemiyaNorm_youngComplement_expPowYoung_le hβ hr _ μ).trans_lt <|
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ?_⟩)⟩
  · rw [pos_iff_ne_zero, Ne, eAmemiyaNorm_eq_zero_iff hY hf]
    intro hae
    have hsub : s ⊆ {x | ‖s.indicator (fun _ : α ↦ (1 : ℝ)) x‖ ≠ 0} := fun x hx ↦ by simp [hx]
    exact hs0 (measure_mono_null hsub (ae_iff.1 hae))
  · have hind : (fun x ↦ ENNReal.ofReal
        (‖s.indicator (fun _ : α ↦ (1 : ℝ)) x‖ *
          (Real.log (1 + ‖s.indicator (fun _ : α ↦ (1 : ℝ)) x‖)) ^ (1 / r))) =
        s.indicator (fun _ ↦ ENNReal.ofReal ((Real.log 2) ^ (1 / r))) := by
      ext x; by_cases hx : x ∈ s <;> simp [hx, one_add_one_eq_two]
    rw [hind, lintegral_indicator hs, setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsfin.lt_top

/-- Negative `MemOrlicz` witness on `(ℝ, volume)` for `expPowYoung β r`. -/
theorem not_memOrlicz_expPowYoung_const_real {β r : ℝ} (hβ : 0 < β) :
    ¬ MemOrlicz (expPowYoung β r) (fun _ : ℝ ↦ (1 : ℝ)) volume := by
  rw [memOrlicz_iff]; rintro ⟨_, hlt⟩
  simp only [eLuxemburgNorm_def, iInf_lt_top, exists_prop] at hlt
  obtain ⟨c, hc, hle1, _⟩ := hlt
  have hpos : 0 < ENNReal.ofReal (Real.exp (β * ((c : ℝ)⁻¹) ^ r) - 1) :=
    ENNReal.ofReal_pos.2 (sub_pos.2 (Real.one_lt_exp_iff.2
      (mul_pos hβ (Real.rpow_pos_of_pos (inv_pos.2 (by exact_mod_cast hc)) r))))
  have htop : ∫⁻ _ : ℝ, expPowYoung β r (‖(1 : ℝ)‖₊ / c) ∂(volume : Measure ℝ) = ∞ := by
    simp only [nnNorm_one, one_div, expPowYoung_apply, NNReal.coe_inv, lintegral_const,
      Real.volume_univ, ENNReal.mul_top hpos.ne']
  exact (htop ▸ hle1).not_gt ENNReal.one_lt_top

/-- Negative `MemOrlicz` witness on `(ℝ, volume)` for `logPowIntYoung α θ`. -/
theorem not_memOrlicz_logPowIntYoung_const_real {α θ : ℝ} (hα : 0 < α) (hθ : 0 ≤ θ) :
    ¬ MemOrlicz (logPowIntYoung α θ) (fun _ : ℝ ↦ (1 : ℝ)) volume := by
  rw [memOrlicz_iff_orliczModular_lt_top (isYoungFunction_logPowIntYoung hα hθ)
    (satisfiesDelta2_logPowIntYoung hα hθ)]
  rintro ⟨_, hlt⟩
  have hcont : ContinuousOn (fun v : ℝ ↦ (Real.log (v + 1)) ^ θ) (Ici 0) :=
    continuousOn_log_add_one.rpow_const fun _ _ ↦ Or.inr hθ
  have hnn : ∀ v, 0 ≤ v → 0 ≤ (Real.log (v + 1)) ^ θ := fun v hv ↦
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) θ
  have hpos : 0 < logPowIntYoung α θ 1 := by
    rw [logPowIntYoung_eq_comp hα.le, integralYoung_eq_ofReal_intervalIntegral hcont hnn,
      ENNReal.ofReal_pos, NNReal.coe_div, NNReal.coe_one, Real.coe_toNNReal α hα.le]
    have hmid : 0 < 1 / (2 * α) := by positivity
    exact intervalIntegral.integral_pos (by positivity) (hcont.mono Icc_subset_Ici_self)
      (fun v hv ↦ hnn v hv.1.le) ⟨1 / (2 * α),
        ⟨hmid.le, div_le_div_of_nonneg_left zero_le_one hα (by linarith)⟩,
        Real.rpow_pos_of_pos (Real.log_pos (by linarith)) θ⟩
  have htop : orliczModular (logPowIntYoung α θ) (fun _ : ℝ ↦ (1 : ℝ)) volume = ∞ := by
    rw [orliczModular_def]
    simp only [nnNorm_one, lintegral_const, Real.volume_univ, ENNReal.mul_top hpos.ne']
  exact htop.not_lt hlt

end Witnesses

end PaperLib.MeasureTheory
