module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Restricted-Step De Giorgi Extinction and Sublevel Lower Bounds

This module develops two quantitative De Giorgi nonlinear iteration lemmas for monotone functions
on real intervals that complement `PaperLib.Analysis.SpecificLimits.Stampacchia`:

1. **Restricted-step right-tail De Giorgi extinction (Kołodziej / Eyssidieux–Guedj–Zeriahi)**:
   a nonnegative antitone function `φ : ℝ → ℝ` on `[s₀, ∞)` satisfying the step-capped
   superlinear inequality `t * φ (s + t) ≤ C₀ * φ s ^ (1 + δ₀)` for `s ≥ s₀` and `t ∈ (0, τ]`
   vanishes identically on `[s₀ + deGiorgiExtinctionShift C₀ δ₀ (φ s₀), ∞)` whenever the initial
   value satisfies the smallness threshold `2 * C₀ * φ s₀ ^ δ₀ ≤ τ`.
2. **Left-interval De Giorgi extinction and upper bound (Guo–Phong)**: a nonnegative monotone
   function `φ : ℝ → ℝ` on `(0, s₀]` satisfying `t * φ (s - t) ≤ C₀ * φ s ^ (1 + δ₀)` for all
   `s ∈ (0, s₀]` and `t ∈ (0, s)` vanishes on `(0, s₀ - deGiorgiExtinctionShift C₀ δ₀ (φ s₀)]`
   whenever `deGiorgiExtinctionShift C₀ δ₀ (φ s₀) < s₀`. In particular, strict positivity of `φ`
   on `(0, s₀]` forces the quantitative bound `s₀ ≤ deGiorgiExtinctionShift C₀ δ₀ (φ s₀)`.

Both results are proved from the same elementary geometric step schedule
`t_k = 2 * C₀ * φ s₀ ^ δ₀ * (2 ^ (-δ₀)) ^ k`, without requiring continuity of `φ`. We also
exhibit exact-equality active witnesses for both theorems and sharpness counterexamples showing
that both superlinearity (`0 < δ₀`) and the restricted-step smallness hypothesis are essential.

## Main declarations

* `TauCeti.deGiorgiExtinctionShift`, `TauCeti.deGiorgiExtinctionShift_def`,
  `TauCeti.deGiorgiExtinctionShift_zero`, `TauCeti.deGiorgiExtinctionShift_zero_left`,
  `TauCeti.deGiorgiExtinctionShift_zero_mid`, `TauCeti.deGiorgiExtinctionShift_nonneg`,
  `TauCeti.deGiorgiExtinctionShift_pos`, `TauCeti.deGiorgiExtinctionShift_mono_right`:
  explicit geometric De Giorgi extinction shift `2 * C₀ * P ^ δ₀ / (1 - 2 ^ (-δ₀))` and its API.
* `TauCeti.apply_add_deGiorgiExtinctionShift_eq_zero`,
  `TauCeti.apply_eq_zero_of_add_deGiorgiExtinctionShift_le`,
  `TauCeti.apply_add_deGiorgiExtinctionShift_eq_zero_of_step_one`:
  restricted-step right-tail De Giorgi finite-extinction theorems.
* `TauCeti.apply_sub_deGiorgiExtinctionShift_eq_zero`,
  `TauCeti.apply_eq_zero_of_le_sub_deGiorgiExtinctionShift`,
  `TauCeti.le_deGiorgiExtinctionShift_of_mul_apply_sub_le`:
  left-interval De Giorgi extinction and sublevel upper-bound theorems.
* `TauCeti.exists_sharp_right_deGiorgi_extinction_witness`,
  `TauCeti.exists_sharp_left_deGiorgi_bound_witness`,
  `TauCeti.exists_critical_exponent_deGiorgi_nonextinction`,
  `TauCeti.exists_unrestricted_initial_deGiorgi_nonextinction`:
  exact-equality active witnesses and hypothesis-sharpness counterexamples.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

/-! ### Explicit De Giorgi extinction shift -/

section ExtinctionShift

/-- The explicit De Giorgi geometric extinction shift
`2 * C₀ * P ^ δ₀ / (1 - (2 : ℝ) ^ (-δ₀))` associated with recurrence constant `C₀`,
superlinearity exponent `δ₀`, and initial value `P`. -/
noncomputable def deGiorgiExtinctionShift (C₀ δ₀ P : ℝ) : ℝ :=
  2 * C₀ * P ^ δ₀ / (1 - (2 : ℝ) ^ (-δ₀))

/-- Definitional unfolding formula for `TauCeti.deGiorgiExtinctionShift`. -/
theorem deGiorgiExtinctionShift_def (C₀ δ₀ P : ℝ) :
    deGiorgiExtinctionShift C₀ δ₀ P = 2 * C₀ * P ^ δ₀ / (1 - (2 : ℝ) ^ (-δ₀)) := by rfl

/-- At initial value `P = 0`, `TauCeti.deGiorgiExtinctionShift` vanishes. -/
@[simp, grind =]
theorem deGiorgiExtinctionShift_zero (C₀ δ₀ : ℝ) :
    deGiorgiExtinctionShift C₀ δ₀ 0 = 0 := by
  rw [deGiorgiExtinctionShift_def]
  rcases eq_or_ne δ₀ 0 with rfl | hδ₀
  · simp
  · rw [Real.zero_rpow hδ₀, mul_zero, zero_div]

/-- At constant `C₀ = 0`, `TauCeti.deGiorgiExtinctionShift` vanishes. -/
@[simp, grind =]
theorem deGiorgiExtinctionShift_zero_left (δ₀ P : ℝ) :
    deGiorgiExtinctionShift 0 δ₀ P = 0 := by
  simp [deGiorgiExtinctionShift_def]

/-- At critical exponent `δ₀ = 0`, `TauCeti.deGiorgiExtinctionShift` vanishes by totalized
division. -/
@[simp, grind =]
theorem deGiorgiExtinctionShift_zero_mid (C₀ P : ℝ) :
    deGiorgiExtinctionShift C₀ 0 P = 0 := by
  simp [deGiorgiExtinctionShift_def]

private lemma two_rpow_neg_lt_one {δ₀ : ℝ} (hδ₀ : 0 < δ₀) : (2 : ℝ) ^ (-δ₀) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hδ₀)

/-- Nonnegativity of `TauCeti.deGiorgiExtinctionShift` for `0 ≤ C₀`, `0 ≤ δ₀`, and `0 ≤ P`. -/
theorem deGiorgiExtinctionShift_nonneg {C₀ δ₀ P : ℝ}
    (hC₀ : 0 ≤ C₀) (hδ₀ : 0 ≤ δ₀) (hP : 0 ≤ P) :
    0 ≤ deGiorgiExtinctionShift C₀ δ₀ P := by
  rcases hδ₀.eq_or_lt with rfl | hδ₀_pos
  · simp
  · rw [deGiorgiExtinctionShift_def]
    have hden : 0 < 1 - (2 : ℝ) ^ (-δ₀) := sub_pos.2 (two_rpow_neg_lt_one hδ₀_pos)
    positivity

/-- Strict positivity of `TauCeti.deGiorgiExtinctionShift` for `0 < C₀`, `0 < δ₀`, and `0 < P`. -/
theorem deGiorgiExtinctionShift_pos {C₀ δ₀ P : ℝ}
    (hC₀ : 0 < C₀) (hδ₀ : 0 < δ₀) (hP : 0 < P) :
    0 < deGiorgiExtinctionShift C₀ δ₀ P := by
  rw [deGiorgiExtinctionShift_def]
  have hden : 0 < 1 - (2 : ℝ) ^ (-δ₀) := sub_pos.2 (two_rpow_neg_lt_one hδ₀)
  positivity

/-- Monotonicity of `TauCeti.deGiorgiExtinctionShift` in the initial value `P`. -/
theorem deGiorgiExtinctionShift_mono_right {C₀ δ₀ P Q : ℝ}
    (hC₀ : 0 ≤ C₀) (hδ₀ : 0 ≤ δ₀) (hP : 0 ≤ P) (hPQ : P ≤ Q) :
    deGiorgiExtinctionShift C₀ δ₀ P ≤ deGiorgiExtinctionShift C₀ δ₀ Q := by
  rcases hδ₀.eq_or_lt with rfl | hδ₀_pos
  · simp
  · rw [deGiorgiExtinctionShift_def, deGiorgiExtinctionShift_def]
    have hden : 0 < 1 - (2 : ℝ) ^ (-δ₀) := sub_pos.2 (two_rpow_neg_lt_one hδ₀_pos)
    gcongr

end ExtinctionShift

/-! ### Shared geometric step schedule helpers -/

section GeometricSchedule

private lemma deGiorgi_geom_step_sum_lt {C₀ δ₀ P : ℝ}
    (hC₀ : 0 < C₀) (hδ₀ : 0 < δ₀) (hP : 0 < P) (k : ℕ) :
    ∑ j ∈ Finset.range k, (2 * C₀ * P ^ δ₀ * ((2 : ℝ) ^ (-δ₀)) ^ j) <
      deGiorgiExtinctionShift C₀ δ₀ P := by
  set q : ℝ := (2 : ℝ) ^ (-δ₀)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := two_rpow_neg_lt_one hδ₀
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  rw [← Finset.mul_sum, geom_sum_eq hq1.ne, deGiorgiExtinctionShift_def,
    show (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) by
      rw [← neg_div_neg_eq]; ring,
    ← mul_div_assoc]
  refine div_lt_div_of_pos_right ?_ h1q
  have hqk : 0 < q ^ k := pow_pos hq0 k
  have ha : 0 < 2 * C₀ * P ^ δ₀ := by positivity
  nlinarith

private lemma deGiorgi_geom_step_ident {C₀ δ₀ P : ℝ} (hδ₀ : 0 < δ₀) (hP : 0 < P) (k : ℕ) :
    C₀ * (P / (2 : ℝ) ^ k) ^ (1 + δ₀) =
      (2 * C₀ * P ^ δ₀ * ((2 : ℝ) ^ (-δ₀)) ^ k) * (P / (2 : ℝ) ^ (k + 1)) := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv_nonneg : 0 ≤ P / (2 : ℝ) ^ k := by positivity
  rw [Real.rpow_one_add' hdiv_nonneg (by linarith), Real.div_rpow hP.le h2k.le,
    ← Real.rpow_pow_comm zero_le_two, Real.rpow_neg zero_le_two, inv_pow, pow_succ]
  field_simp

private lemma deGiorgi_step_decay {C₀ δ₀ P y y' : ℝ} {k : ℕ}
    (hC₀ : 0 < C₀) (hδ₀ : 0 < δ₀) (hP : 0 < P) (hy0 : 0 ≤ y) (hy : y ≤ P / (2 : ℝ) ^ k)
    (hstep : (2 * C₀ * P ^ δ₀ * ((2 : ℝ) ^ (-δ₀)) ^ k) * y' ≤ C₀ * y ^ (1 + δ₀)) :
    y' ≤ P / (2 : ℝ) ^ (k + 1) := by
  have ht : 0 < 2 * C₀ * P ^ δ₀ * ((2 : ℝ) ^ (-δ₀)) ^ k := by positivity
  have hmul : (2 * C₀ * P ^ δ₀ * ((2 : ℝ) ^ (-δ₀)) ^ k) * y' ≤
      C₀ * (P / (2 : ℝ) ^ k) ^ (1 + δ₀) :=
    hstep.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0 hy (by linarith)) hC₀.le)
  rw [deGiorgi_geom_step_ident hδ₀ hP k] at hmul
  exact le_of_mul_le_mul_left hmul ht

private lemma eq_zero_of_nonneg_of_le_div_two_pow {P v : ℝ} (hv0 : 0 ≤ v)
    (hle : ∀ k : ℕ, v ≤ P / (2 : ℝ) ^ k) : v = 0 := by
  have hlim : Tendsto (fun k : ℕ ↦ P / (2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) < 1)).const_mul P
  exact le_antisymm (ge_of_tendsto' hlim hle) hv0

end GeometricSchedule

/-! ### Restricted-step right-tail De Giorgi extinction -/

section RightTailExtinction

/-- **Restricted-step right-tail De Giorgi extinction lemma.** Let `φ : ℝ → ℝ` be nonnegative
and antitone on `[s₀, ∞)`, and suppose `0 < C₀`, `0 < δ₀`, `2 * C₀ * φ s₀ ^ δ₀ ≤ τ`, and
`t * φ (s + t) ≤ C₀ * φ s ^ (1 + δ₀)` for all `s ≥ s₀` and all `t ∈ (0, τ]`. Then `φ` vanishes
at the finite level `s₀ + deGiorgiExtinctionShift C₀ δ₀ (φ s₀)`. -/
theorem apply_add_deGiorgiExtinctionShift_eq_zero {φ : ℝ → ℝ} {s₀ C₀ δ₀ τ : ℝ}
    (hC₀ : 0 < C₀) (hδ₀ : 0 < δ₀) (hφ : ∀ s, s₀ ≤ s → 0 ≤ φ s)
    (hanti : AntitoneOn φ (Ici s₀)) (hsmall : 2 * C₀ * φ s₀ ^ δ₀ ≤ τ)
    (hrec : ∀ s, s₀ ≤ s → ∀ t ∈ Ioc 0 τ, t * φ (s + t) ≤ C₀ * φ s ^ (1 + δ₀)) :
    φ (s₀ + deGiorgiExtinctionShift C₀ δ₀ (φ s₀)) = 0 := by
  set P := φ s₀
  have hP0 : 0 ≤ P := hφ s₀ le_rfl
  rcases hP0.eq_or_lt with hP_zero | hP_pos
  · rw [← hP_zero, deGiorgiExtinctionShift_zero, add_zero]
    exact hP_zero.symm
  set q : ℝ := (2 : ℝ) ^ (-δ₀)
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := two_rpow_neg_lt_one hδ₀
  set t : ℕ → ℝ := fun k ↦ 2 * C₀ * P ^ δ₀ * q ^ k
  set s : ℕ → ℝ := fun k ↦ s₀ + ∑ j ∈ Finset.range k, t j
  have hs_ge : ∀ k, s₀ ≤ s k := fun k ↦
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ by dsimp only [t]; positivity)
  have hs_lt : ∀ k, s k < s₀ + deGiorgiExtinctionShift C₀ δ₀ P := fun k ↦
    add_lt_add_right (deGiorgi_geom_step_sum_lt hC₀ hδ₀ hP_pos k) s₀
  have ht_mem : ∀ k, t k ∈ Ioc 0 τ := fun k ↦ by
    refine ⟨by dsimp only [t]; positivity, ?_⟩
    have hqk_le : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have ha : 0 ≤ 2 * C₀ * P ^ δ₀ := by positivity
    exact (mul_le_of_le_one_right ha hqk_le).trans hsmall
  have hdecay : ∀ k, φ (s k) ≤ P / (2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [s, P]
    | succ k ih =>
      have hs_succ : s (k + 1) = s k + t k := by
        simp only [s, Finset.sum_range_succ, add_assoc]
      rw [hs_succ]
      exact deGiorgi_step_decay hC₀ hδ₀ hP_pos (hφ _ (hs_ge k)) ih
        (hrec (s k) (hs_ge k) (t k) (ht_mem k))
  have hshift_nonneg : 0 ≤ deGiorgiExtinctionShift C₀ δ₀ P :=
    deGiorgiExtinctionShift_nonneg hC₀.le hδ₀.le hP0
  refine eq_zero_of_nonneg_of_le_div_two_pow (P := P)
    (hφ _ (le_add_of_nonneg_right hshift_nonneg)) fun k ↦ ?_
  exact (hanti (hs_ge k) (le_add_of_nonneg_right hshift_nonneg) (hs_lt k).le).trans (hdecay k)

/-- Under the hypotheses of `TauCeti.apply_add_deGiorgiExtinctionShift_eq_zero`, `φ s = 0` for
every `s ≥ s₀ + deGiorgiExtinctionShift C₀ δ₀ (φ s₀)`. -/
theorem apply_eq_zero_of_add_deGiorgiExtinctionShift_le {φ : ℝ → ℝ} {s₀ C₀ δ₀ τ s : ℝ}
    (hC₀ : 0 < C₀) (hδ₀ : 0 < δ₀) (hφ : ∀ x, s₀ ≤ x → 0 ≤ φ x)
    (hanti : AntitoneOn φ (Ici s₀)) (hsmall : 2 * C₀ * φ s₀ ^ δ₀ ≤ τ)
    (hrec : ∀ x, s₀ ≤ x → ∀ t ∈ Ioc 0 τ, t * φ (x + t) ≤ C₀ * φ x ^ (1 + δ₀))
    (hs : s₀ + deGiorgiExtinctionShift C₀ δ₀ (φ s₀) ≤ s) :
    φ s = 0 := by
  have hshift_nonneg : 0 ≤ deGiorgiExtinctionShift C₀ δ₀ (φ s₀) :=
    deGiorgiExtinctionShift_nonneg hC₀.le hδ₀.le (hφ s₀ le_rfl)
  have hs₀_le : s₀ ≤ s₀ + deGiorgiExtinctionShift C₀ δ₀ (φ s₀) :=
    le_add_of_nonneg_right hshift_nonneg
  have hzero := apply_add_deGiorgiExtinctionShift_eq_zero hC₀ hδ₀ hφ hanti hsmall hrec
  exact le_antisymm ((hanti hs₀_le (hs₀_le.trans hs) hs).trans_eq hzero) (hφ s (hs₀_le.trans hs))

/-- **Unit-step right-tail De Giorgi extinction lemma** (Eyssidieux–Guedj–Zeriahi): specialization
of `TauCeti.apply_add_deGiorgiExtinctionShift_eq_zero` to step cap `τ = 1`, where the initial
smallness threshold is `2 * C₀ * φ s₀ ^ δ₀ ≤ 1` (equivalently `φ s₀ ^ δ₀ ≤ (2 * C₀)⁻¹`). -/
theorem apply_add_deGiorgiExtinctionShift_eq_zero_of_step_one {φ : ℝ → ℝ} {s₀ C₀ δ₀ : ℝ}
    (hC₀ : 0 < C₀) (hδ₀ : 0 < δ₀) (hφ : ∀ s, s₀ ≤ s → 0 ≤ φ s)
    (hanti : AntitoneOn φ (Ici s₀)) (hsmall : 2 * C₀ * φ s₀ ^ δ₀ ≤ 1)
    (hrec : ∀ s, s₀ ≤ s → ∀ t ∈ Ioc 0 1, t * φ (s + t) ≤ C₀ * φ s ^ (1 + δ₀)) :
    φ (s₀ + deGiorgiExtinctionShift C₀ δ₀ (φ s₀)) = 0 :=
  apply_add_deGiorgiExtinctionShift_eq_zero hC₀ hδ₀ hφ hanti hsmall hrec

end RightTailExtinction

/-! ### Left-interval De Giorgi extinction and upper bound -/

section LeftIntervalBound

/-- **Left-interval De Giorgi extinction lemma.** Let `φ : ℝ → ℝ` be nonnegative and monotone on
`(0, s₀]` with `0 < s₀`, `0 < C₀`, `0 < δ₀`, and suppose `t * φ (s - t) ≤ C₀ * φ s ^ (1 + δ₀)`
for all `s ∈ (0, s₀]` and `t ∈ (0, s)`. If `deGiorgiExtinctionShift C₀ δ₀ (φ s₀) < s₀`, then
`φ (s₀ - deGiorgiExtinctionShift C₀ δ₀ (φ s₀)) = 0`. -/
theorem apply_sub_deGiorgiExtinctionShift_eq_zero {φ : ℝ → ℝ} {s₀ C₀ δ₀ : ℝ}
    (hs₀ : 0 < s₀) (hC₀ : 0 < C₀) (hδ₀ : 0 < δ₀)
    (hφ : ∀ s ∈ Ioc 0 s₀, 0 ≤ φ s) (hmono : MonotoneOn φ (Ioc 0 s₀))
    (hshift : deGiorgiExtinctionShift C₀ δ₀ (φ s₀) < s₀)
    (hrec : ∀ s ∈ Ioc 0 s₀, ∀ t ∈ Ioo 0 s, t * φ (s - t) ≤ C₀ * φ s ^ (1 + δ₀)) :
    φ (s₀ - deGiorgiExtinctionShift C₀ δ₀ (φ s₀)) = 0 := by
  set P := φ s₀
  have hP0 : 0 ≤ P := hφ s₀ ⟨hs₀, le_rfl⟩
  rcases hP0.eq_or_lt with hP_zero | hP_pos
  · rw [← hP_zero, deGiorgiExtinctionShift_zero, sub_zero]
    exact hP_zero.symm
  set q : ℝ := (2 : ℝ) ^ (-δ₀)
  set t : ℕ → ℝ := fun k ↦ 2 * C₀ * P ^ δ₀ * q ^ k
  set s : ℕ → ℝ := fun k ↦ s₀ - ∑ j ∈ Finset.range k, t j
  set sInf : ℝ := s₀ - deGiorgiExtinctionShift C₀ δ₀ P
  have hsInf_pos : 0 < sInf := sub_pos.2 hshift
  have hsInf_mem : sInf ∈ Ioc 0 s₀ :=
    ⟨hsInf_pos, sub_le_self _ (deGiorgiExtinctionShift_nonneg hC₀.le hδ₀.le hP0)⟩
  have hs_gt : ∀ k, sInf < s k := fun k ↦
    sub_lt_sub_left (deGiorgi_geom_step_sum_lt hC₀ hδ₀ hP_pos k) s₀
  have hs_le : ∀ k, s k ≤ s₀ := fun k ↦
    sub_le_self _ (Finset.sum_nonneg fun j _ ↦ by dsimp only [t]; positivity)
  have hs_mem : ∀ k, s k ∈ Ioc 0 s₀ := fun k ↦ ⟨hsInf_pos.trans (hs_gt k), hs_le k⟩
  have hs_succ : ∀ k, s (k + 1) = s k - t k := fun k ↦ by
    simp only [s, Finset.sum_range_succ]; ring
  have ht_mem : ∀ k, t k ∈ Ioo 0 (s k) := fun k ↦ by
    refine ⟨by dsimp only [t]; positivity, ?_⟩
    have hpos1 : 0 < s (k + 1) := (hs_mem (k + 1)).1
    rw [hs_succ k] at hpos1
    linarith
  have hdecay : ∀ k, φ (s k) ≤ P / (2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [s, P]
    | succ k ih =>
      rw [hs_succ k]
      exact deGiorgi_step_decay hC₀ hδ₀ hP_pos (hφ _ (hs_mem k)) ih
        (hrec (s k) (hs_mem k) (t k) (ht_mem k))
  refine eq_zero_of_nonneg_of_le_div_two_pow (P := P) (hφ sInf hsInf_mem) fun k ↦ ?_
  exact (hmono hsInf_mem (hs_mem k) (hs_gt k).le).trans (hdecay k)

/-- Under the hypotheses of `TauCeti.apply_sub_deGiorgiExtinctionShift_eq_zero`, `φ s = 0` for
every `s ∈ (0, s₀ - deGiorgiExtinctionShift C₀ δ₀ (φ s₀)]`. -/
theorem apply_eq_zero_of_le_sub_deGiorgiExtinctionShift {φ : ℝ → ℝ} {s₀ C₀ δ₀ s : ℝ}
    (hs₀ : 0 < s₀) (hC₀ : 0 < C₀) (hδ₀ : 0 < δ₀)
    (hφ : ∀ x ∈ Ioc 0 s₀, 0 ≤ φ x) (hmono : MonotoneOn φ (Ioc 0 s₀))
    (hshift : deGiorgiExtinctionShift C₀ δ₀ (φ s₀) < s₀)
    (hrec : ∀ x ∈ Ioc 0 s₀, ∀ t ∈ Ioo 0 x, t * φ (x - t) ≤ C₀ * φ x ^ (1 + δ₀))
    (hs : s ∈ Ioc 0 (s₀ - deGiorgiExtinctionShift C₀ δ₀ (φ s₀))) :
    φ s = 0 := by
  have hshift_nonneg : 0 ≤ deGiorgiExtinctionShift C₀ δ₀ (φ s₀) :=
    deGiorgiExtinctionShift_nonneg hC₀.le hδ₀.le (hφ s₀ ⟨hs₀, le_rfl⟩)
  have hsInf_mem : s₀ - deGiorgiExtinctionShift C₀ δ₀ (φ s₀) ∈ Ioc 0 s₀ :=
    ⟨sub_pos.2 hshift, sub_le_self _ hshift_nonneg⟩
  have hs_mem : s ∈ Ioc 0 s₀ := ⟨hs.1, hs.2.trans hsInf_mem.2⟩
  have hzero := apply_sub_deGiorgiExtinctionShift_eq_zero hs₀ hC₀ hδ₀ hφ hmono hshift hrec
  exact le_antisymm ((hmono hs_mem hsInf_mem hs.2).trans_eq hzero) (hφ s hs_mem)

/-- **Left-interval De Giorgi upper bound** (Guo–Phong): let `φ : ℝ → ℝ` be strictly positive and
monotone on `(0, s₀]` with `0 < s₀`, `0 < C₀`, `0 < δ₀`, and suppose
`t * φ (s - t) ≤ C₀ * φ s ^ (1 + δ₀)` for all `s ∈ (0, s₀]` and `t ∈ (0, s)`. Then
`s₀ ≤ deGiorgiExtinctionShift C₀ δ₀ (φ s₀)`. -/
theorem le_deGiorgiExtinctionShift_of_mul_apply_sub_le {φ : ℝ → ℝ} {s₀ C₀ δ₀ : ℝ}
    (hs₀ : 0 < s₀) (hC₀ : 0 < C₀) (hδ₀ : 0 < δ₀)
    (hφ : ∀ s ∈ Ioc 0 s₀, 0 < φ s) (hmono : MonotoneOn φ (Ioc 0 s₀))
    (hrec : ∀ s ∈ Ioc 0 s₀, ∀ t ∈ Ioo 0 s, t * φ (s - t) ≤ C₀ * φ s ^ (1 + δ₀)) :
    s₀ ≤ deGiorgiExtinctionShift C₀ δ₀ (φ s₀) := by
  by_contra hlt
  push Not at hlt
  have hzero := apply_sub_deGiorgiExtinctionShift_eq_zero hs₀ hC₀ hδ₀
    (fun s hs ↦ (hφ s hs).le) hmono hlt hrec
  have hpos := hφ (s₀ - deGiorgiExtinctionShift C₀ δ₀ (φ s₀))
    ⟨sub_pos.2 hlt, sub_le_self _ (deGiorgiExtinctionShift_nonneg hC₀.le hδ₀.le
      (hφ s₀ ⟨hs₀, le_rfl⟩).le)⟩
  linarith

end LeftIntervalBound

/-! ### Exact-equality witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

private lemma deGiorgiExtinctionShift_quarter_one_one :
    deGiorgiExtinctionShift (1 / 4) 1 1 = 1 := by
  rw [deGiorgiExtinctionShift_def, Real.one_rpow, Real.rpow_neg zero_le_two, Real.rpow_one]
  norm_num

/-- **Active exact-equality witness for right-tail De Giorgi extinction.** The truncated linear
function `φ s = max 0 (1 - s)` satisfies every hypothesis of
`TauCeti.apply_add_deGiorgiExtinctionShift_eq_zero_of_step_one` with `s₀ = 0`, `C₀ = 1 / 4`,
`δ₀ = 1`, achieves `deGiorgiExtinctionShift (1 / 4) 1 (φ 0) = 1`, vanishes at `1`, and remains
strictly positive on `(-∞, 1)`, showing the extinction shift is sharp. -/
theorem exists_sharp_right_deGiorgi_extinction_witness :
    ∃ φ : ℝ → ℝ, (∀ s, 0 ≤ s → 0 ≤ φ s) ∧ AntitoneOn φ (Ici 0) ∧
      2 * (1 / 4 : ℝ) * φ 0 ^ (1 : ℝ) ≤ 1 ∧
      (∀ s, 0 ≤ s → ∀ t ∈ Ioc (0 : ℝ) 1, t * φ (s + t) ≤ (1 / 4 : ℝ) * φ s ^ (1 + 1 : ℝ)) ∧
      deGiorgiExtinctionShift (1 / 4) 1 (φ 0) = 1 ∧
      φ (0 + deGiorgiExtinctionShift (1 / 4) 1 (φ 0)) = 0 ∧
      (∀ s < 1, 0 < φ s) := by
  refine ⟨fun s ↦ max 0 (1 - s), fun s _ ↦ le_max_left _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a _ b _ hab
    exact max_le_max_left 0 (sub_le_sub_left hab 1)
  · norm_num
  · intro s _ t ⟨ht0, _⟩
    dsimp only
    have hpow : (max (0 : ℝ) (1 - s)) ^ (1 + 1 : ℝ) = (max (0 : ℝ) (1 - s)) ^ 2 := by
      rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hpow]
    rcases le_total (1 - (s + t)) 0 with hle | hge
    · rw [max_eq_left hle, mul_zero]
      positivity
    · rw [max_eq_right hge, max_eq_right (by linarith : (0 : ℝ) ≤ 1 - s)]
      nlinarith [sq_nonneg (t - (1 - s) / 2)]
  · simpa using deGiorgiExtinctionShift_quarter_one_one
  · dsimp only
    rw [show max (0 : ℝ) (1 - 0) = 1 by norm_num, deGiorgiExtinctionShift_quarter_one_one]
    norm_num
  · intro s hs
    exact lt_max_of_lt_right (sub_pos.2 hs)

/-- **Active exact-equality witness for the left-interval De Giorgi upper bound.** The identity
function `φ s = s` satisfies every hypothesis of
`TauCeti.le_deGiorgiExtinctionShift_of_mul_apply_sub_le` on `(0, 1]` with `C₀ = 1 / 4`, `δ₀ = 1`,
and attains exact equality `deGiorgiExtinctionShift (1 / 4) 1 (φ 1) = 1`. -/
theorem exists_sharp_left_deGiorgi_bound_witness :
    ∃ φ : ℝ → ℝ, (∀ s ∈ Ioc (0 : ℝ) 1, 0 < φ s) ∧ MonotoneOn φ (Ioc (0 : ℝ) 1) ∧
      (∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioo 0 s, t * φ (s - t) ≤ (1 / 4 : ℝ) * φ s ^ (1 + 1 : ℝ)) ∧
      deGiorgiExtinctionShift (1 / 4) 1 (φ 1) = 1 := by
  refine ⟨id, fun _ hs ↦ hs.1, monotone_id.monotoneOn _, ?_,
    deGiorgiExtinctionShift_quarter_one_one⟩
  intro s _ t _
  rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  dsimp only [id]
  nlinarith [sq_nonneg (t - s / 2)]

/-- **Sharpness of superlinearity (`0 < δ₀`) for finite extinction.** At the critical exponent
`δ₀ = 0`, `φ s = Real.exp (-s)` is strictly positive and antitone on `[0, ∞)`, satisfies
`2 * (1 / 2) * φ 0 ^ 0 ≤ 1` and `t * φ (s + t) ≤ (1 / 2) * φ s ^ (1 + 0)` for all `s ≥ 0` and
all `t > 0`, yet never vanishes at any real level. -/
theorem exists_critical_exponent_deGiorgi_nonextinction :
    ∃ φ : ℝ → ℝ, (∀ s, 0 ≤ s → 0 < φ s) ∧ AntitoneOn φ (Ici 0) ∧
      2 * (1 / 2 : ℝ) * φ 0 ^ (0 : ℝ) ≤ 1 ∧
      (∀ s, 0 ≤ s → ∀ t > 0, t * φ (s + t) ≤ (1 / 2 : ℝ) * φ s ^ (1 + 0 : ℝ)) ∧
      (∀ s : ℝ, φ s ≠ 0) := by
  refine ⟨fun s ↦ Real.exp (-s), fun s _ ↦ Real.exp_pos (-s), ?_, ?_, ?_,
    fun s ↦ (Real.exp_pos (-s)).ne'⟩
  · intro a _ b _ hab
    exact Real.exp_le_exp.2 (neg_le_neg hab)
  · norm_num
  · intro s _ t _
    rw [add_zero, Real.rpow_one]
    have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hte : t * Real.exp (-t) ≤ 1 / 2 := by
      have hmul : t * Real.exp (-t) ≤ Real.exp (-1) := by
        have hstep := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t)).le
        rwa [← Real.exp_add, show t - 1 + -t = -1 by ring] at hstep
      have hinv : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos h2
      exact hmul.trans hinv
    have hsplit : t * Real.exp (-(s + t)) = (t * Real.exp (-t)) * Real.exp (-s) := by
      rw [neg_add, Real.exp_add]; ring
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hte (Real.exp_pos (-s)).le

/-- **Sharpness of the initial smallness threshold for restricted-step extinction.** Without the
smallness condition `2 * C₀ * φ s₀ ^ δ₀ ≤ τ`, the constant function `φ s = 1` satisfies
`t * φ (s + t) ≤ 1 * φ s ^ (1 + 1)` for all `s ≥ 0` and all `t ∈ (0, 1]`, yet never vanishes. -/
theorem exists_unrestricted_initial_deGiorgi_nonextinction :
    ∃ φ : ℝ → ℝ, (∀ s, 0 ≤ s → 0 < φ s) ∧ AntitoneOn φ (Ici 0) ∧
      (∀ s, 0 ≤ s → ∀ t ∈ Ioc (0 : ℝ) 1, t * φ (s + t) ≤ 1 * φ s ^ (1 + 1 : ℝ)) ∧
      (∀ s : ℝ, φ s ≠ 0) := by
  refine ⟨fun _ ↦ 1, fun _ _ ↦ zero_lt_one, fun _ _ _ _ _ ↦ le_rfl, ?_, fun _ ↦ one_ne_zero⟩
  intro _ _ t ⟨_, ht1⟩
  simpa using ht1

end Witnesses

end TauCeti
