module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Quadratic Recurrence Decay, Logarithmic Scale Interpolation, and Fatou Lower-Limit Finiteness

This module develops three reusable analytical tools:

1. **Quadratic step map and $O(1/k)$ recurrence decay**: for `c > 0`,
   `TauCeti.quadraticStep c x = x - c⁻¹ * x ^ 2` is strictly increasing on `[0, c / 2]`, bounded by
   `c / 4`, and maps `c / k` strictly below `c / (k + 1)` for `k ≥ 1`. Nonnegative sequences with
   `a (k + 1) ≤ a k - c⁻¹ * (a k) ^ 2` and `a 0 < c`, `a 1 < c / 2` (or `a 0 ≤ c / 2`) obey
   `a k < c / (k + 1)`, with 1-indexed, finite-horizon, and `a k → 0` forms.
2. **Discrete-to-logarithmic scale interpolation**: monotone functions `g` on `(0, r₀]` with
   `g (r₀ / b ^ n) ≤ C / n` (`b > 1`, `C ≥ 0`) satisfy
   `g δ ≤ (2 * C * Real.log b) / Real.log (r₀ / δ)` on `(0, r₀ / b]`, with unit-scale and shifted
   `C / (n + 1)` variants.
3. **Fatou scaled lower-limit finiteness**: on any measure space `(Ω, μ)`, `ℝ≥0∞`-valued
   `∫⁻ ω, (n : ℝ≥0∞) * f n ω ∂μ ≤ C` (`C ≠ ⊤`) yields `∫⁻ ω, liminf ... ∂μ ≤ C` and a.e.
   finiteness; for nonnegative integrable real `g n` with `∫ ω, g n ω ∂μ ≤ C / n`, the real lower
   limit `liminf (fun n ↦ (n : ℝ) * g n ω) atTop` is a.e. bounded/cobounded, a.e. nonnegative,
   integrable, and has integral `≤ C`, with frequent pointwise bounds.

## Main declarations

* `TauCeti.quadraticStep`, `TauCeti.quadraticStep_def`, `TauCeti.quadraticStep_zero`,
  `TauCeti.quadraticStep_self`, `TauCeti.quadraticStep_nonneg`, `TauCeti.quadraticStep_le_self`,
  `TauCeti.quadraticStep_le_div_four`, `TauCeti.strictMonoOn_quadraticStep`,
  `TauCeti.monotoneOn_quadraticStep`, `TauCeti.quadraticStep_div_nat_lt`,
  `TauCeti.quadraticStep_div_nat_succ_lt`.
* `TauCeti.lt_div_nat_add_one_of_quadraticStep_le`, `TauCeti.lt_div_nat_add_one_of_le_half`,
  `TauCeti.lt_div_nat_of_quadraticStep_le`, `TauCeti.le_div_nat_of_quadraticStep_le`,
  `TauCeti.lt_div_nat_of_quadraticStep_le_horizon`, `TauCeti.tendsto_zero_of_quadraticStep_le`.
* `TauCeti.le_two_mul_log_div_log_of_geom_scale_le`,
  `TauCeti.le_two_mul_log_div_log_inv_of_geom_scale_le`,
  `TauCeti.le_mul_log_div_log_inv_of_geom_scale_le_succ`.
* `MeasureTheory.lintegral_liminf_nat_mul_le`, `MeasureTheory.ae_liminf_nat_mul_lt_top`,
  `MeasureTheory.lintegral_liminf_ofReal_nat_mul_le`,
  `MeasureTheory.ae_liminf_ofReal_nat_mul_lt_top`, `MeasureTheory.ae_isBoundedUnder_ge_nat_mul`,
  `MeasureTheory.ae_isCoboundedUnder_ge_nat_mul`, `MeasureTheory.ae_liminf_nat_mul_nonneg`,
  `MeasureTheory.ae_exists_nonneg_frequently_nat_mul_le`, `MeasureTheory.integrable_liminf_nat_mul`,
  `MeasureTheory.integral_liminf_nat_mul_le`.
* `TauCeti.exists_quadraticStep_recurrence_witness`, `TauCeti.not_monotoneOn_quadraticStep_Icc`,
  `MeasureTheory.exists_dirac_liminf_nat_mul_witness`,
  `MeasureTheory.exists_volume_Icc_liminf_nat_mul_witness`.
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace TauCeti

/-! ### Quadratic step map -/

section QuadraticStep

/-- The quadratic decay step map `x ↦ x - c⁻¹ * x ^ 2` with scale parameter `c : ℝ`. -/
noncomputable def quadraticStep (c x : ℝ) : ℝ :=
  x - c⁻¹ * x ^ 2

theorem quadraticStep_def (c x : ℝ) : quadraticStep c x = x - c⁻¹ * x ^ 2 := by
  rfl

@[simp, grind =]
theorem quadraticStep_zero (c : ℝ) : quadraticStep c 0 = 0 := by
  simp [quadraticStep]

@[simp, grind =]
theorem quadraticStep_self {c : ℝ} (hc : c ≠ 0) : quadraticStep c c = 0 := by
  rw [quadraticStep_def, sq, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, sub_self]

theorem quadraticStep_nonneg {c x : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    0 ≤ quadraticStep c x := by
  rw [quadraticStep_def]
  have h1 : c⁻¹ * x ≤ 1 := (inv_mul_le_iff₀ hc).mpr (by simpa using hxc)
  have h2 : c⁻¹ * x ^ 2 ≤ x := by
    calc c⁻¹ * x ^ 2 = (c⁻¹ * x) * x := by ring
      _ ≤ 1 * x := mul_le_mul_of_nonneg_right h1 hx0
      _ = x := one_mul x
  linarith

theorem quadraticStep_le_self {c x : ℝ} (hc : 0 ≤ c) : quadraticStep c x ≤ x := by
  rw [quadraticStep_def]
  linarith [mul_nonneg (inv_nonneg.mpr hc) (sq_nonneg x)]

theorem quadraticStep_le_div_four {c x : ℝ} (hc : 0 < c) : quadraticStep c x ≤ c / 4 := by
  rw [quadraticStep_def]
  have hid : c / 4 - (x - c⁻¹ * x ^ 2) = c⁻¹ * (x - c / 2) ^ 2 := by
    field_simp [hc.ne']; ring
  linarith [mul_nonneg (inv_nonneg.mpr hc.le) (sq_nonneg (x - c / 2))]

/-- On `[0, c / 2]` for `0 < c`, the quadratic step map `x ↦ x - c⁻¹ * x ^ 2` is strictly
increasing. -/
theorem strictMonoOn_quadraticStep {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (quadraticStep c) (Icc 0 (c / 2)) := by
  intro x hx y hy hxy
  rw [quadraticStep_def, quadraticStep_def]
  have hfactor : 0 < 1 - c⁻¹ * (x + y) := by
    have hlt : c⁻¹ * (x + y) < 1 := (inv_mul_lt_iff₀ hc).mpr (by linarith [hx.2, hy.2])
    linarith
  have hid : (y - c⁻¹ * y ^ 2) - (x - c⁻¹ * x ^ 2) = (y - x) * (1 - c⁻¹ * (x + y)) := by ring
  linarith [mul_pos (sub_pos.mpr hxy) hfactor]

/-- On `[0, c / 2]` for `0 < c`, the quadratic step map `x ↦ x - c⁻¹ * x ^ 2` is monotone. -/
theorem monotoneOn_quadraticStep {c : ℝ} (hc : 0 < c) :
    MonotoneOn (quadraticStep c) (Icc 0 (c / 2)) :=
  (strictMonoOn_quadraticStep hc).monotoneOn

/-- For `0 < c` and `1 ≤ k`, one quadratic step from `c / k` lands strictly below `c / (k + 1)`. -/
theorem quadraticStep_div_nat_lt {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    quadraticStep c (c / (k : ℝ)) < c / ((k + 1 : ℕ) : ℝ) := by
  rw [quadraticStep_def, Nat.cast_add, Nat.cast_one]
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hdiff :
      c / ((k : ℝ) + 1) - (c / (k : ℝ) - c⁻¹ * (c / (k : ℝ)) ^ 2) =
        c / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) := by
    field_simp [hc.ne', hkpos.ne', hk1pos.ne']; ring
  have hpos : 0 < c / ((k : ℝ) ^ 2 * ((k : ℝ) + 1)) := by positivity
  linarith

/-- For `0 < c` and every `k : ℕ`, one quadratic step from `c / (k + 1)` lands strictly below
`c / (k + 2)`. -/
theorem quadraticStep_div_nat_succ_lt {c : ℝ} (hc : 0 < c) (k : ℕ) :
    quadraticStep c (c / ((k + 1 : ℕ) : ℝ)) < c / ((k + 2 : ℕ) : ℝ) := by
  simpa [Nat.add_assoc] using
    quadraticStep_div_nat_lt hc (k := k + 1) (Nat.succ_le_succ (Nat.zero_le k))

end QuadraticStep

/-! ### Inductive $O(1/k)$ quadratic recurrence decay -/

section QuadraticDecay

/-- **Shifted quadratic recurrence $O(1/k)$ decay**: if `a : ℕ → ℝ` is nonnegative, satisfies
`a (k + 1) ≤ a k - c⁻¹ * (a k) ^ 2` for all `k : ℕ` with `0 < c`, and starts with `a 0 < c` and
`a 1 < c / 2`, then `a k < c / (k + 1)` for every `k : ℕ`. -/
theorem lt_div_nat_add_one_of_quadraticStep_le {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h0 : a 0 < c) (h1 : a 1 < c / 2)
    (hnonneg : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, a (k + 1) ≤ a k - c⁻¹ * (a k) ^ 2) :
    ∀ k : ℕ, a k < c / ((k + 1 : ℕ) : ℝ)
  | 0 => by simpa using h0
  | 1 => by simpa [show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num] using h1
  | k + 2 => by
    have ih := lt_div_nat_add_one_of_quadraticStep_le hc h0 h1 hnonneg hstep (k + 1)
    have h2le : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
    have hc2 : c / ((k + 2 : ℕ) : ℝ) ≤ c / 2 :=
      div_le_div_of_nonneg_left hc.le (by norm_num) h2le
    calc a (k + 2) ≤ quadraticStep c (a (k + 1)) := hstep (k + 1)
      _ < quadraticStep c (c / ((k + 2 : ℕ) : ℝ)) :=
        strictMonoOn_quadraticStep hc ⟨hnonneg (k + 1), ih.le.trans hc2⟩ ⟨by positivity, hc2⟩ ih
      _ < c / ((k + 3 : ℕ) : ℝ) := by
        simpa [Nat.add_assoc] using quadraticStep_div_nat_succ_lt hc (k + 1)

/-- Shifted quadratic recurrence decay from the single initial condition `a 0 ≤ c / 2`. -/
theorem lt_div_nat_add_one_of_le_half {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h0 : a 0 ≤ c / 2)
    (hnonneg : ∀ k, 0 ≤ a k)
    (hstep : ∀ k, a (k + 1) ≤ a k - c⁻¹ * (a k) ^ 2) :
    ∀ k : ℕ, a k < c / ((k + 1 : ℕ) : ℝ) :=
  lt_div_nat_add_one_of_quadraticStep_le hc (by linarith)
    (lt_of_le_of_lt ((hstep 0).trans (quadraticStep_le_div_four hc)) (by linarith)) hnonneg hstep

/-- **1-indexed quadratic recurrence $O(1/k)$ decay**: if `a : ℕ → ℝ` is nonnegative for `k ≥ 1`,
satisfies `a (k + 1) ≤ a k - c⁻¹ * (a k) ^ 2` for `1 ≤ k` with `0 < c`, and starts with `a 1 < c`
and `a 2 < c / 2`, then `a k < c / k` for every `k ≥ 1`. -/
theorem lt_div_nat_of_quadraticStep_le {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h1 : a 1 < c) (h2 : a 2 < c / 2)
    (hnonneg : ∀ k, 1 ≤ k → 0 ≤ a k)
    (hstep : ∀ k, 1 ≤ k → a (k + 1) ≤ a k - c⁻¹ * (a k) ^ 2) :
    ∀ k, 1 ≤ k → a k < c / (k : ℝ) := by
  have hshift := lt_div_nat_add_one_of_quadraticStep_le (a := fun m ↦ a (m + 1)) hc h1 h2
    (fun m ↦ hnonneg (m + 1) (Nat.succ_le_succ (Nat.zero_le m)))
    (fun m ↦ hstep (m + 1) (Nat.succ_le_succ (Nat.zero_le m)))
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.add_comm] using hshift m

/-- Non-strict 1-indexed $O(1/k)$ decay bound `a k ≤ c / k` for `1 ≤ k`. -/
theorem le_div_nat_of_quadraticStep_le {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h1 : a 1 < c) (h2 : a 2 < c / 2)
    (hnonneg : ∀ k, 1 ≤ k → 0 ≤ a k)
    (hstep : ∀ k, 1 ≤ k → a (k + 1) ≤ a k - c⁻¹ * (a k) ^ 2) :
    ∀ k, 1 ≤ k → a k ≤ c / (k : ℝ) :=
  fun k hk ↦ (lt_div_nat_of_quadraticStep_le hc h1 h2 hnonneg hstep k hk).le

/-- **Finite-horizon 1-indexed quadratic recurrence decay**: if the quadratic recurrence inequality
holds up to horizon `N`, then `a k < c / k` for all `1 ≤ k ≤ N`. -/
theorem lt_div_nat_of_quadraticStep_le_horizon {a : ℕ → ℝ} {c : ℝ} {N : ℕ} (hc : 0 < c)
    (h1 : 1 ≤ N → a 1 < c) (h2 : 2 ≤ N → a 2 < c / 2)
    (hnonneg : ∀ k, 1 ≤ k → k ≤ N → 0 ≤ a k)
    (hstep : ∀ k, 1 ≤ k → k + 1 ≤ N → a (k + 1) ≤ a k - c⁻¹ * (a k) ^ 2) :
    ∀ k, 1 ≤ k → k ≤ N → a k < c / (k : ℝ) := by
  intro k hk hkN
  induction k with
  | zero => exact absurd hk (by omega)
  | succ m ih =>
    match m with
    | 0 => simpa using h1 hkN
    | 1 => simpa [show ((2 : ℕ) : ℝ) = 2 by norm_num] using h2 hkN
    | m + 2 =>
      have hm1 : 1 ≤ m + 2 := by omega
      have hmN : m + 2 ≤ N := by omega
      have ihm := ih hm1 hmN
      have h2le : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
      have hc2 : c / ((m + 2 : ℕ) : ℝ) ≤ c / 2 :=
        div_le_div_of_nonneg_left hc.le (by norm_num) h2le
      calc a (m + 3) ≤ quadraticStep c (a (m + 2)) := hstep (m + 2) hm1 hkN
        _ < quadraticStep c (c / ((m + 2 : ℕ) : ℝ)) :=
          strictMonoOn_quadraticStep hc ⟨hnonneg (m + 2) hm1 hmN, ihm.le.trans hc2⟩
            ⟨by positivity, hc2⟩ ihm
        _ < c / ((m + 3 : ℕ) : ℝ) := quadraticStep_div_nat_lt hc hm1

/-- Any 1-indexed nonnegative sequence satisfying the quadratic decay recurrence converges to
`0`. -/
theorem tendsto_zero_of_quadraticStep_le {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (h1 : a 1 < c) (h2 : a 2 < c / 2)
    (hnonneg : ∀ k, 1 ≤ k → 0 ≤ a k)
    (hstep : ∀ k, 1 ≤ k → a (k + 1) ≤ a k - c⁻¹ * (a k) ^ 2) :
    Tendsto a atTop (𝓝 0) :=
  squeeze_zero' (eventually_atTop.mpr ⟨1, hnonneg⟩)
    (eventually_atTop.mpr ⟨1, le_div_nat_of_quadraticStep_le hc h1 h2 hnonneg hstep⟩) <| by
      simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

end QuadraticDecay

/-! ### Discrete-to-logarithmic scale interpolation -/

section LogarithmicScaleInterpolation

private lemma le_div_pow_floor_log {r₀ b δ : ℝ} (hb : 1 < b)
    (hδ0 : 0 < δ) (hδlt : δ < r₀) :
    δ ≤ r₀ / b ^ Nat.floor (Real.log (r₀ / δ) / Real.log b) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hratio_gt1 : 1 < r₀ / δ := (one_lt_div hδ0).mpr hδlt
  have hx0 : 0 ≤ Real.log (r₀ / δ) / Real.log b := div_nonneg (Real.log_pos hratio_gt1).le hlogb.le
  set n : ℕ := Nat.floor (Real.log (r₀ / δ) / Real.log b)
  have hlog_bn : Real.log (b ^ n) ≤ Real.log (r₀ / δ) := by
    rw [Real.log_pow]
    exact (le_div_iff₀ hlogb).mp (Nat.floor_le hx0)
  have hbn_le : b ^ n ≤ r₀ / δ :=
    (Real.log_le_log_iff (pow_pos hb0 n) (lt_trans zero_lt_one hratio_gt1)).mp hlog_bn
  rw [le_div_iff₀ (pow_pos hb0 n)]
  have hmul := mul_le_mul_of_nonneg_right hbn_le hδ0.le
  rw [div_mul_cancel₀ _ hδ0.ne'] at hmul
  linarith

/-- **Discrete-to-logarithmic scale interpolation**: if `g : ℝ → ℝ` is monotone on `(0, r₀]` with
`0 < r₀`, and satisfies the geometric-scale bound `g (r₀ / b ^ n) ≤ C / n` for all `n ≥ 1` (with
`1 < b` and `0 ≤ C`), then for every `δ ∈ (0, r₀ / b]` one has `0 < Real.log (r₀ / δ)` and
`g δ ≤ (2 * C * Real.log b) / Real.log (r₀ / δ)`. -/
theorem le_two_mul_log_div_log_of_geom_scale_le {g : ℝ → ℝ} {r₀ b C δ : ℝ}
    (hr₀ : 0 < r₀) (hb : 1 < b) (hC : 0 ≤ C)
    (hmono : MonotoneOn g (Ioc 0 r₀))
    (hscale : ∀ n : ℕ, 1 ≤ n → g (r₀ / b ^ n) ≤ C / (n : ℝ))
    (hδ0 : 0 < δ) (hδle : δ ≤ r₀ / b) :
    g δ ≤ (2 * C * Real.log b) / Real.log (r₀ / δ) := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hratio_ge : b ≤ r₀ / δ := (le_div_iff₀ hδ0).mpr (by
    have hmul := mul_le_mul_of_nonneg_right hδle hb0.le
    rw [div_mul_cancel₀ _ hb0.ne'] at hmul; linarith)
  have hlogratio_ge : Real.log b ≤ Real.log (r₀ / δ) := Real.log_le_log hb0 hratio_ge
  have hlogratio_pos : 0 < Real.log (r₀ / δ) := lt_of_lt_of_le hlogb hlogratio_ge
  set x : ℝ := Real.log (r₀ / δ) / Real.log b
  set n : ℕ := Nat.floor x
  have hn1 : 1 ≤ n := Nat.le_floor (by exact_mod_cast (one_le_div hlogb).mpr hlogratio_ge)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hx_le_2n : x ≤ 2 * (n : ℝ) := by
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    linarith [Nat.lt_floor_add_one x]
  have hδlt : δ < r₀ := lt_of_le_of_lt hδle (div_lt_self hr₀ hb)
  have hδ_le_scale : δ ≤ r₀ / b ^ n := le_div_pow_floor_log hb hδ0 hδlt
  have hscale_mem : r₀ / b ^ n ∈ Ioc 0 r₀ :=
    ⟨by positivity, div_le_self hr₀.le (one_le_pow₀ hb.le)⟩
  have hC_bound : C / (n : ℝ) ≤ (2 * C * Real.log b) / Real.log (r₀ / δ) := by
    rw [div_le_div_iff₀ hn_pos hlogratio_pos]
    have hlog_le : Real.log (r₀ / δ) ≤ 2 * (n : ℝ) * Real.log b := by
      simpa [x, div_mul_cancel₀ _ hlogb.ne'] using mul_le_mul_of_nonneg_right hx_le_2n hlogb.le
    linarith [mul_le_mul_of_nonneg_left hlog_le hC]
  exact (hmono ⟨hδ0, hδlt.le⟩ hscale_mem hδ_le_scale).trans ((hscale n hn1).trans hC_bound)

/-- Unit-scale (`r₀ = 1`) discrete-to-logarithmic interpolation: if `g` is monotone on `(0, 1]`
and `g (1 / b ^ n) ≤ C / n` for all `n ≥ 1`, then
`g δ ≤ (2 * C * Real.log b) / Real.log (1 / δ)` for every `δ ∈ (0, 1 / b]`. -/
theorem le_two_mul_log_div_log_inv_of_geom_scale_le {g : ℝ → ℝ} {b C δ : ℝ}
    (hb : 1 < b) (hC : 0 ≤ C)
    (hmono : MonotoneOn g (Ioc 0 1))
    (hscale : ∀ n : ℕ, 1 ≤ n → g (1 / b ^ n) ≤ C / (n : ℝ))
    (hδ0 : 0 < δ) (hδle : δ ≤ 1 / b) :
    g δ ≤ (2 * C * Real.log b) / Real.log (1 / δ) :=
  le_two_mul_log_div_log_of_geom_scale_le zero_lt_one hb hC hmono hscale hδ0 hδle

/-- Shifted unit-scale logarithmic interpolation on the full interval `(0, 1)`: if `g` is monotone
on `(0, 1]` and satisfies `g (1 / b ^ n) ≤ C / (n + 1)` for all `n : ℕ` (with `1 < b`, `0 ≤ C`),
then `g δ ≤ (C * Real.log b) / Real.log (1 / δ)` for every `δ ∈ (0, 1)`. -/
theorem le_mul_log_div_log_inv_of_geom_scale_le_succ {g : ℝ → ℝ} {b C δ : ℝ}
    (hb : 1 < b) (hC : 0 ≤ C)
    (hmono : MonotoneOn g (Ioc 0 1))
    (hscale : ∀ n : ℕ, g (1 / b ^ n) ≤ C / ((n + 1 : ℕ) : ℝ))
    (hδ0 : 0 < δ) (hδlt : δ < 1) :
    g δ ≤ (C * Real.log b) / Real.log (1 / δ) := by
  have hlogb : 0 < Real.log b := Real.log_pos hb
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδlt)
  set x : ℝ := Real.log (1 / δ) / Real.log b
  set n : ℕ := Nat.floor x
  have hδ_le_scale : δ ≤ 1 / b ^ n := le_div_pow_floor_log hb hδ0 hδlt
  have hscale_mem : 1 / b ^ n ∈ Ioc 0 1 :=
    ⟨by positivity, div_le_self zero_le_one (one_le_pow₀ hb.le)⟩
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hC_bound : C / ((n + 1 : ℕ) : ℝ) ≤ (C * Real.log b) / Real.log (1 / δ) := by
    rw [div_le_div_iff₀ hn1_pos hlog_pos, Nat.cast_add, Nat.cast_one]
    have hx_le : x ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hlog_le : Real.log (1 / δ) ≤ ((n : ℝ) + 1) * Real.log b := by
      simpa [x, div_mul_cancel₀ _ hlogb.ne'] using mul_le_mul_of_nonneg_right hx_le hlogb.le
    linarith [mul_le_mul_of_nonneg_left hlog_le hC]
  exact (hmono ⟨hδ0, hδlt.le⟩ hscale_mem hδ_le_scale).trans ((hscale n).trans hC_bound)

end LogarithmicScaleInterpolation

end TauCeti

/-! ### Fatou scaled lower-limit finiteness on arbitrary measure spaces -/

namespace MeasureTheory

section FatouScaledLiminf

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Fatou bound for `ℝ≥0∞`-valued scaled lower limits**: if `f : ℕ → Ω → ℝ≥0∞` are measurable
and `∫⁻ ω, (n : ℝ≥0∞) * f n ω ∂μ ≤ C` for every `n ≥ 1`, then
`∫⁻ ω, liminf (fun n ↦ (n : ℝ≥0∞) * f n ω) atTop ∂μ ≤ C`. -/
theorem lintegral_liminf_nat_mul_le {f : ℕ → Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (hbound : ∀ n : ℕ, 1 ≤ n → ∫⁻ ω, (n : ℝ≥0∞) * f n ω ∂μ ≤ C) :
    ∫⁻ ω, liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * f n ω) atTop ∂μ ≤ C := by
  have hmeas : ∀ n : ℕ, Measurable (fun ω ↦ (n : ℝ≥0∞) * f n ω) :=
    fun n ↦ measurable_const.mul (hf n)
  calc ∫⁻ ω, liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * f n ω) atTop ∂μ
      ≤ liminf (fun n : ℕ ↦ ∫⁻ ω, (n : ℝ≥0∞) * f n ω ∂μ) atTop :=
        lintegral_liminf_le hmeas
    _ ≤ C := by
        refine liminf_le_of_frequently_le' ?_
        exact (eventually_atTop.mpr ⟨1, hbound⟩).frequently

/-- **Almost-everywhere finiteness of `ℝ≥0∞`-valued scaled lower limits**: under the hypotheses
of `lintegral_liminf_nat_mul_le` with `C ≠ ⊤`, `liminf (fun n ↦ (n : ℝ≥0∞) * f n ω) atTop < ⊤`
holds `μ`-almost everywhere. -/
theorem ae_liminf_nat_mul_lt_top {f : ℕ → Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hf : ∀ n, Measurable (f n))
    (hbound : ∀ n : ℕ, 1 ≤ n → ∫⁻ ω, (n : ℝ≥0∞) * f n ω ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * f n ω) atTop < ⊤ := by
  have hmeas : Measurable (fun ω ↦ liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * f n ω) atTop) :=
    Measurable.liminf (fun n ↦ measurable_const.mul (hf n))
  have hlt : ∫⁻ ω, liminf (fun n : ℕ ↦ (n : ℝ≥0∞) * f n ω) atTop ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top hC (lintegral_liminf_nat_mul_le hf hbound)
  exact ae_lt_top hmeas hlt

/-- **Fatou `ℝ≥0∞` bound for nonnegative real-valued functions**: if `g : ℕ → Ω → ℝ` are
measurable, nonnegative, and satisfy `∫ ω, g n ω ∂μ ≤ C / n` (and `Integrable (g n) μ`) for
`n ≥ 1`, then
`∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal ((n : ℝ) * g n ω)) atTop ∂μ ≤ ENNReal.ofReal C`. -/
theorem lintegral_liminf_ofReal_nat_mul_le {g : ℕ → Ω → ℝ} {C : ℝ}
    (hg_meas : ∀ n, Measurable (g n))
    (hg_nonneg : ∀ n ω, 0 ≤ g n ω)
    (hg_int : ∀ n, 1 ≤ n → Integrable (g n) μ)
    (hbound : ∀ n, 1 ≤ n → ∫ ω, g n ω ∂μ ≤ C / (n : ℝ)) :
    ∫⁻ ω, liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * g n ω)) atTop ∂μ ≤
      ENNReal.ofReal C := by
  have hfun_eq : ∀ (n : ℕ) (ω : Ω),
      ENNReal.ofReal ((n : ℝ) * g n ω) = (n : ℝ≥0∞) * ENNReal.ofReal (g n ω) := fun n ω ↦ by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  simp_rw [hfun_eq]
  refine lintegral_liminf_nat_mul_le (fun n ↦ (hg_meas n).ennreal_ofReal) fun n hn ↦ ?_
  have hgn_int_eq : ∫⁻ ω, ENNReal.ofReal (g n ω) ∂μ = ENNReal.ofReal (∫ ω, g n ω ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hg_int n hn) (Eventually.of_forall (hg_nonneg n))).symm
  rw [lintegral_const_mul _ (hg_meas n).ennreal_ofReal, hgn_int_eq,
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine ENNReal.ofReal_le_ofReal ?_
  calc (n : ℝ) * ∫ ω, g n ω ∂μ ≤ (n : ℝ) * (C / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hbound n hn) hn_pos.le
    _ = C := mul_div_cancel₀ C hn_pos.ne'

/-- Almost-everywhere finiteness of `liminf (fun n ↦ ENNReal.ofReal ((n : ℝ) * g n ω)) atTop` for
nonnegative integrable `g n` with `∫ ω, g n ω ∂μ ≤ C / n`. -/
theorem ae_liminf_ofReal_nat_mul_lt_top {g : ℕ → Ω → ℝ} {C : ℝ}
    (hg_meas : ∀ n, Measurable (g n))
    (hg_nonneg : ∀ n ω, 0 ≤ g n ω)
    (hg_int : ∀ n, 1 ≤ n → Integrable (g n) μ)
    (hbound : ∀ n, 1 ≤ n → ∫ ω, g n ω ∂μ ≤ C / (n : ℝ)) :
    ∀ᵐ ω ∂μ, liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * g n ω)) atTop < ⊤ :=
  ae_lt_top
    (Measurable.liminf fun n ↦ (measurable_const.mul (hg_meas n)).ennreal_ofReal)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (lintegral_liminf_ofReal_nat_mul_le hg_meas hg_nonneg hg_int hbound))

private lemma ofReal_liminf_eq_of_liminf_ofReal_lt_top {u : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n)
    (hlt : liminf (fun n ↦ ENNReal.ofReal (u n)) atTop < ⊤) :
    IsBoundedUnder (· ≥ ·) atTop u ∧
    IsCoboundedUnder (· ≥ ·) atTop u ∧
    0 ≤ liminf u atTop ∧
    ENNReal.ofReal (liminf u atTop) = liminf (fun n ↦ ENNReal.ofReal (u n)) atTop := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hu)⟩
  set L : ℝ≥0∞ := liminf (fun n ↦ ENNReal.ofReal (u n)) atTop
  set M : ℝ := L.toReal + 1
  have hM_pos : 0 < M := by positivity
  have hL_lt : L < ENNReal.ofReal M := by
    calc L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hlt.ne).symm
      _ < ENNReal.ofReal M := (ENNReal.ofReal_lt_ofReal_iff hM_pos).mpr (by dsimp [M]; linarith)
  have hfreq_real : ∃ᶠ n in atTop, u n ≤ M :=
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hL_lt).mono fun _ hn ↦
      ((ENNReal.ofReal_lt_ofReal_iff hM_pos).mp hn).le
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop u :=
    IsCoboundedUnder.of_frequently_le (a := M) hfreq_real
  have hnonneg : 0 ≤ liminf u atTop := le_liminf_of_le hcobdd (Eventually.of_forall hu)
  have hmap : ENNReal.ofReal (liminf u atTop) = L := by
    simpa [Function.comp_def] using
      Monotone.map_liminf_of_continuousAt (F := atTop) ENNReal.ofReal_mono u
        ENNReal.continuous_ofReal.continuousAt hcobdd hbdd
  exact ⟨hbdd, hcobdd, hnonneg, hmap⟩

/-- Almost-everywhere lower boundedness of the scaled real sequence `n ↦ (n : ℝ) * g n ω`. -/
theorem ae_isBoundedUnder_ge_nat_mul {g : ℕ → Ω → ℝ}
    (hg_nonneg : ∀ n ω, 0 ≤ g n ω) :
    ∀ᵐ ω ∂μ, IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (n : ℝ) * g n ω) :=
  Eventually.of_forall fun ω ↦
    ⟨0, eventually_map.mpr
      (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hg_nonneg n ω))⟩

/-- Almost-everywhere coboundedness (frequent upper boundedness) of `n ↦ (n : ℝ) * g n ω` under
`∫ ω, g n ω ∂μ ≤ C / n`. -/
theorem ae_isCoboundedUnder_ge_nat_mul {g : ℕ → Ω → ℝ} {C : ℝ}
    (hg_meas : ∀ n, Measurable (g n))
    (hg_nonneg : ∀ n ω, 0 ≤ g n ω)
    (hg_int : ∀ n, 1 ≤ n → Integrable (g n) μ)
    (hbound : ∀ n, 1 ≤ n → ∫ ω, g n ω ∂μ ≤ C / (n : ℝ)) :
    ∀ᵐ ω ∂μ, IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ (n : ℝ) * g n ω) := by
  filter_upwards [ae_liminf_ofReal_nat_mul_lt_top hg_meas hg_nonneg hg_int hbound] with ω hω
  exact (ofReal_liminf_eq_of_liminf_ofReal_lt_top
    (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hg_nonneg n ω)) hω).2.1

/-- Almost-everywhere nonnegativity of the real lower limit
`liminf (fun n ↦ (n : ℝ) * g n ω) atTop`. -/
theorem ae_liminf_nat_mul_nonneg {g : ℕ → Ω → ℝ} {C : ℝ}
    (hg_meas : ∀ n, Measurable (g n))
    (hg_nonneg : ∀ n ω, 0 ≤ g n ω)
    (hg_int : ∀ n, 1 ≤ n → Integrable (g n) μ)
    (hbound : ∀ n, 1 ≤ n → ∫ ω, g n ω ∂μ ≤ C / (n : ℝ)) :
    ∀ᵐ ω ∂μ, 0 ≤ liminf (fun n : ℕ ↦ (n : ℝ) * g n ω) atTop := by
  filter_upwards [ae_liminf_ofReal_nat_mul_lt_top hg_meas hg_nonneg hg_int hbound] with ω hω
  exact (ofReal_liminf_eq_of_liminf_ofReal_lt_top
    (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hg_nonneg n ω)) hω).2.2.1

/-- Almost-everywhere frequent upper bound: for `μ`-a.e. `ω`, there exists `M ≥ 0` such that
`(n : ℝ) * g n ω ≤ M` holds for infinitely many `n : ℕ`. -/
theorem ae_exists_nonneg_frequently_nat_mul_le {g : ℕ → Ω → ℝ} {C : ℝ}
    (hg_meas : ∀ n, Measurable (g n))
    (hg_nonneg : ∀ n ω, 0 ≤ g n ω)
    (hg_int : ∀ n, 1 ≤ n → Integrable (g n) μ)
    (hbound : ∀ n, 1 ≤ n → ∫ ω, g n ω ∂μ ≤ C / (n : ℝ)) :
    ∀ᵐ ω ∂μ, ∃ M : ℝ, 0 ≤ M ∧ ∃ᶠ n : ℕ in atTop, (n : ℝ) * g n ω ≤ M := by
  filter_upwards [ae_liminf_ofReal_nat_mul_lt_top hg_meas hg_nonneg hg_int hbound] with ω hω
  obtain ⟨_, hcobdd, hnn, _⟩ := ofReal_liminf_eq_of_liminf_ofReal_lt_top
    (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hg_nonneg n ω)) hω
  set L : ℝ := liminf (fun n : ℕ ↦ (n : ℝ) * g n ω) atTop
  exact ⟨L + 1, by linarith,
    (frequently_lt_of_liminf_lt hcobdd (by linarith : L < L + 1)).mono fun _ hn ↦ hn.le⟩

/-- **Bochner integrability of the scaled real lower limit**: under `∫ ω, g n ω ∂μ ≤ C / n`
for measurable nonnegative integrable `g n`, the function
`ω ↦ liminf (fun n ↦ (n : ℝ) * g n ω) atTop` is `Integrable` with respect to `μ`. -/
theorem integrable_liminf_nat_mul {g : ℕ → Ω → ℝ} {C : ℝ}
    (hg_meas : ∀ n, Measurable (g n))
    (hg_nonneg : ∀ n ω, 0 ≤ g n ω)
    (hg_int : ∀ n, 1 ≤ n → Integrable (g n) μ)
    (hbound : ∀ n, 1 ≤ n → ∫ ω, g n ω ∂μ ≤ C / (n : ℝ)) :
    Integrable (fun ω ↦ liminf (fun n : ℕ ↦ (n : ℝ) * g n ω) atTop) μ := by
  have hae := ae_liminf_ofReal_nat_mul_lt_top hg_meas hg_nonneg hg_int hbound
  have hF_meas :
      Measurable (fun ω ↦
        (liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * g n ω)) atTop).toReal) :=
    (Measurable.liminf fun n ↦ (measurable_const.mul (hg_meas n)).ennreal_ofReal).ennreal_toReal
  refine ⟨hF_meas.aestronglyMeasurable.congr ?_, ?_⟩
  · filter_upwards [hae] with ω hω
    obtain ⟨_, _, hnn, hmap⟩ := ofReal_liminf_eq_of_liminf_ofReal_lt_top
      (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hg_nonneg n ω)) hω
    rw [← hmap, ENNReal.toReal_ofReal hnn]
  · rw [HasFiniteIntegral,
      lintegral_congr_ae (f := fun ω ↦ ‖liminf (fun n : ℕ ↦ (n : ℝ) * g n ω) atTop‖ₑ)
        (g := fun ω ↦ liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * g n ω)) atTop) ?_]
    · exact lt_of_le_of_lt (lintegral_liminf_ofReal_nat_mul_le hg_meas hg_nonneg hg_int hbound)
        ENNReal.ofReal_lt_top
    · filter_upwards [hae] with ω hω
      obtain ⟨_, _, hnn, hmap⟩ := ofReal_liminf_eq_of_liminf_ofReal_lt_top
        (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hg_nonneg n ω)) hω
      rw [← hmap, Real.eNorm_eq_ofReal hnn]

/-- **Bochner Fatou integral bound for scaled lower limits**: under `∫ ω, g n ω ∂μ ≤ C / n`
for measurable nonnegative integrable `g n` with `0 ≤ C`,
`∫ ω, liminf (fun n ↦ (n : ℝ) * g n ω) atTop ∂μ ≤ C`. -/
theorem integral_liminf_nat_mul_le {g : ℕ → Ω → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hg_meas : ∀ n, Measurable (g n))
    (hg_nonneg : ∀ n ω, 0 ≤ g n ω)
    (hg_int : ∀ n, 1 ≤ n → Integrable (g n) μ)
    (hbound : ∀ n, 1 ≤ n → ∫ ω, g n ω ∂μ ≤ C / (n : ℝ)) :
    ∫ ω, liminf (fun n : ℕ ↦ (n : ℝ) * g n ω) atTop ∂μ ≤ C := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_liminf_nat_mul_nonneg hg_meas hg_nonneg hg_int hbound)
    (integrable_liminf_nat_mul hg_meas hg_nonneg hg_int hbound).aestronglyMeasurable]
  rw [lintegral_congr_ae (g := fun ω ↦ liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * g n ω)) atTop)
    (by
      filter_upwards [ae_liminf_ofReal_nat_mul_lt_top hg_meas hg_nonneg hg_int hbound] with ω hω
      exact (ofReal_liminf_eq_of_liminf_ofReal_lt_top
        (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (hg_nonneg n ω)) hω).2.2.2)]
  calc (∫⁻ ω, liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * g n ω)) atTop ∂μ).toReal
      ≤ (ENNReal.ofReal C).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top
          (lintegral_liminf_ofReal_nat_mul_le hg_meas hg_nonneg hg_int hbound)
    _ = C := ENNReal.toReal_ofReal hC

end FatouScaledLiminf

end MeasureTheory

/-! ### Active non-vacuity and sharpness witnesses -/

namespace TauCeti

section Witnesses

/-- Active witness for `lt_div_nat_add_one_of_quadraticStep_le` and
`tendsto_zero_of_quadraticStep_le`: the exact recurrence `a 0 = 2`,
`a (k + 1) = quadraticStep 12 (a k)` remains nonnegative, satisfies `a k < 12 / (k + 1)` for
every `k : ℕ`, and converges to `0`. -/
theorem exists_quadraticStep_recurrence_witness :
    ∃ a : ℕ → ℝ,
      a 0 = 2 ∧
      (∀ k, a (k + 1) = quadraticStep 12 (a k)) ∧
      (∀ k, 0 ≤ a k) ∧
      (∀ k, a k < 12 / ((k + 1 : ℕ) : ℝ)) ∧
      Tendsto a atTop (𝓝 0) := by
  let a : ℕ → ℝ := Nat.rec 2 (fun _ x ↦ quadraticStep 12 x)
  have hmem : ∀ k, a k ∈ Icc 0 (12 / 2) := fun k ↦ by
    induction k with
    | zero => exact ⟨by norm_num [a], by norm_num [a]⟩
    | succ k ih =>
      exact ⟨quadraticStep_nonneg (by norm_num) ih.1 (by linarith [ih.2]),
        le_trans (quadraticStep_le_div_four (by norm_num)) (by norm_num)⟩
  have hnn : ∀ k, 0 ≤ a k := fun k ↦ (hmem k).1
  have hlt : ∀ k, a k < 12 / ((k + 1 : ℕ) : ℝ) :=
    lt_div_nat_add_one_of_le_half (by norm_num) (by norm_num [a]) hnn (fun _ ↦ le_rfl)
  have htend : Tendsto a atTop (𝓝 0) :=
    squeeze_zero hnn (fun k ↦ (hlt k).le) <| by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact ⟨a, rfl, fun _ ↦ rfl, hnn, hlt, htend⟩

/-- Sharpness witness for the monotonicity domain `[0, c / 2]`: for every `0 < c`, the map
`quadraticStep c` is not monotone on `[0, c]`, since `c / 2 < c` while
`quadraticStep c c = 0 < c / 4 = quadraticStep c (c / 2)`. -/
theorem not_monotoneOn_quadraticStep_Icc {c : ℝ} (hc : 0 < c) :
    ¬ MonotoneOn (quadraticStep c) (Icc 0 c) := by
  intro hmono
  have hle : quadraticStep c (c / 2) ≤ quadraticStep c c :=
    hmono ⟨by linarith, by linarith⟩ ⟨hc.le, le_rfl⟩ (by linarith)
  have hval1 : quadraticStep c (c / 2) = c / 4 := by
    rw [quadraticStep_def]; field_simp [hc.ne']; ring
  rw [hval1, quadraticStep_self hc.ne'] at hle
  linarith

end Witnesses

end TauCeti

namespace MeasureTheory

section Witnesses

/-- Active witness for `integrable_liminf_nat_mul` and `integral_liminf_nat_mul_le` on the
nontrivial Dirac measure `Measure.dirac (0 : ℝ)` using `g n ω = 1 / (n + 1)`. -/
theorem exists_dirac_liminf_nat_mul_witness :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ n, Measurable (g n)) ∧
      (∀ n ω, 0 ≤ g n ω) ∧
      (∀ n, 1 ≤ n → Integrable (g n) (Measure.dirac (0 : ℝ))) ∧
      (∀ n, 1 ≤ n → ∫ ω, g n ω ∂(Measure.dirac (0 : ℝ)) ≤ 1 / (n : ℝ)) ∧
      Integrable (fun ω ↦ liminf (fun n : ℕ ↦ (n : ℝ) * g n ω) atTop) (Measure.dirac (0 : ℝ)) ∧
      ∫ ω, liminf (fun n : ℕ ↦ (n : ℝ) * g n ω) atTop ∂(Measure.dirac (0 : ℝ)) = 1 := by
  let g : ℕ → ℝ → ℝ := fun n _ ↦ 1 / ((n : ℝ) + 1)
  have hg_meas : ∀ n, Measurable (g n) := fun _ ↦ measurable_const
  have hg_nn : ∀ n ω, 0 ≤ g n ω := fun n _ ↦ by positivity
  have hg_int : ∀ n, 1 ≤ n → Integrable (g n) (Measure.dirac (0 : ℝ)) :=
    fun _ _ ↦ integrable_const _
  have hbound : ∀ n, 1 ≤ n → ∫ ω, g n ω ∂(Measure.dirac (0 : ℝ)) ≤ 1 / (n : ℝ) := fun n hn ↦ by
    rw [integral_dirac]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    have hrewrite : ∀ n : ℕ, (n : ℝ) * (1 / ((n : ℝ) + 1)) = 1 - 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]; ring
    simp_rw [hrewrite]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
  exact ⟨g, hg_meas, hg_nn, hg_int, hbound,
    integrable_liminf_nat_mul hg_meas hg_nn hg_int hbound,
    by rw [integral_dirac]; exact htend.liminf_eq⟩

/-- Active witness for `integral_liminf_nat_mul_le` on the Lebesgue measure restricted to `[0, 1]`
using `g n ω = max ω 0 / (n + 1)` (giving integral bound `≤ 1 / n` and Fatou lower-limit integral
bound `≤ 1`). -/
theorem exists_volume_Icc_liminf_nat_mul_witness :
    ∃ g : ℕ → ℝ → ℝ,
      (∀ n, Measurable (g n)) ∧
      (∀ n ω, 0 ≤ g n ω) ∧
      (∀ n, 1 ≤ n → Integrable (g n) (volume.restrict (Icc (0 : ℝ) 1))) ∧
      (∀ n, 1 ≤ n → ∫ ω, g n ω ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤ 1 / (n : ℝ)) ∧
      Integrable (fun ω ↦ liminf (fun n : ℕ ↦ (n : ℝ) * g n ω) atTop)
        (volume.restrict (Icc (0 : ℝ) 1)) ∧
      ∫ ω, liminf (fun n : ℕ ↦ (n : ℝ) * g n ω) atTop ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤ 1 := by
  let g : ℕ → ℝ → ℝ := fun n ω ↦ (max ω 0) / ((n : ℝ) + 1)
  have hg_meas : ∀ n, Measurable (g n) :=
    fun _ ↦ (measurable_id.max measurable_const).div_const _
  have hg_nn : ∀ n ω, 0 ≤ g n ω := fun n ω ↦ div_nonneg (le_max_right ω 0) (by positivity)
  have hg_int : ∀ n, 1 ≤ n → Integrable (g n) (volume.restrict (Icc (0 : ℝ) 1)) := fun _ _ ↦
    ((continuous_id.max continuous_const).div_const _).integrableOn_Icc
  have hbound : ∀ n, 1 ≤ n →
      ∫ ω, g n ω ∂(volume.restrict (Icc (0 : ℝ) 1)) ≤ 1 / (n : ℝ) := fun n hn ↦ by
    have hae : g n ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ 1 / (n : ℝ) :=
      (ae_restrict_iff' measurableSet_Icc).mpr <| Eventually.of_forall fun ω hω ↦ by
        have h1 : g n ω ≤ 1 / ((n : ℝ) + 1) := by
          simp only [g, max_eq_left hω.1]
          exact div_le_div_of_nonneg_right hω.2 (by positivity)
        exact h1.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    calc ∫ ω, g n ω ∂(volume.restrict (Icc (0 : ℝ) 1))
        ≤ ∫ _ω, (1 / (n : ℝ)) ∂(volume.restrict (Icc (0 : ℝ) 1)) :=
          integral_mono_ae (hg_int n hn) (integrable_const _) hae
      _ = 1 / (n : ℝ) := by simp
  exact ⟨g, hg_meas, hg_nn, hg_int, hbound,
    integrable_liminf_nat_mul hg_meas hg_nn hg_int hbound,
    integral_liminf_nat_mul_le zero_le_one hg_meas hg_nn hg_int hbound⟩

end Witnesses

end MeasureTheory
