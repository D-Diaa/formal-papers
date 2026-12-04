module

public import PaperLib.Analysis.Polynomial.GeneralizedErdosLax.Zhukovsky

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Upper Half-Plane Logarithm and Strip Maximum Principle

This module constructs the single-valued holomorphic logarithm `Complex.genCircleLog` of a
generalized polynomial with unit-circle zeros lifted to the upper half-plane, together with its
real-axis phase step function `Complex.genCircleStep` and the Zhukovsky strip maximum principle
`Complex.strip_max_le`.

## Main declarations

- `Complex.genCircleLog`: single-valued holomorphic logarithm on the upper half-plane whose
  exponential has modulus `exp (S * w.im / 2) * genCircleMod θ s (exp (I * w)) / M`.
- `Complex.genCircleStep`: boundary phase step function on `ℝ`, with consecutive levels separated
  by at least `π` when every exponent satisfies `1 ≤ s k`.
- `Complex.interior_max_exp_eq_two_div`: rigidity at any interior local maximum of
  `zhukovskyGreen (exp (genCircleLog θ s M w - I * β) / K) - S * w.im / 2`.
- `Complex.strip_max_le`: strip maximum principle bounding the Zhukovsky potential on phase strips
  `β - π < (genCircleLog θ s M w).im < β + π`.
-/

@[expose] public section

noncomputable section

open scoped Real Topology
open Filter Set Metric

namespace Complex

/-! ### Upper Half-Plane Holomorphic Logarithm -/

section UpperHalfPlane

/-- Single-valued holomorphic logarithm on the upper half-plane associated to a generalized
polynomial with unit-circle zeros `exp (I * θ k)`, exponents `s k`, and normalization `M`. -/
def genCircleLog {n : ℕ} (θ s : Fin n → ℝ) (M : ℝ) (w : ℂ) : ℂ :=
  (∑ k : Fin n, (s k : ℂ) *
    (-I / 2 * (w - θ k) - I * (π : ℂ) / 2 + log (1 - exp (I * (w - θ k))))) - Real.log M

/-- Boundary phase step function on `ℝ` giving the imaginary part of `Complex.genCircleLog` away
from the lifted zeros `θ k + 2 * π * ℤ`. -/
def genCircleStep {n : ℕ} (θ s : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin n, s k * (-π * ((⌊(x - θ k) / (2 * π)⌋ : ℝ) + 1))

/-- Defining equation for `Complex.genCircleLog`. -/
lemma genCircleLog_def {n : ℕ} (θ s : Fin n → ℝ) (M : ℝ) (w : ℂ) :
    genCircleLog θ s M w =
      (∑ k : Fin n, (s k : ℂ) *
        (-I / 2 * (w - θ k) - I * (π : ℂ) / 2 + log (1 - exp (I * (w - θ k))))) - Real.log M :=
  rfl

/-- Defining equation for `Complex.genCircleStep`. -/
lemma genCircleStep_def {n : ℕ} (θ s : Fin n → ℝ) (x : ℝ) :
    genCircleStep θ s x = ∑ k : Fin n, s k * (-π * ((⌊(x - θ k) / (2 * π)⌋ : ℝ) + 1)) :=
  rfl

/-- For `w` in the open upper half-plane, `1 - exp (I * (w - θ))` lies in the right half-plane. -/
lemma one_sub_exp_I_sub_re_pos_of_im_pos (θ : ℝ) {w : ℂ} (hw : 0 < w.im) :
    0 < (1 - exp (I * (w - θ))).re := by
  have hnorm : ‖exp (I * (w - θ))‖ = Real.exp (-w.im) := by
    rw [norm_exp]; simp
  have hlt1 : ‖exp (I * (w - θ))‖ < 1 := by
    rw [hnorm]; exact Real.exp_lt_one_iff.mpr (by linarith)
  have hle : (exp (I * (w - θ))).re ≤ ‖exp (I * (w - θ))‖ := re_le_norm _
  simp only [sub_re, one_re]; linarith

/-- For real `x` with `exp (I * x) ≠ exp (I * θ)`, `1 - exp (I * (x - θ))` has positive real
part. -/
lemma one_sub_exp_I_sub_re_pos_of_real (θ x : ℝ) (hne : exp (I * x) ≠ exp (I * θ)) :
    0 < (1 - exp (I * ((x : ℂ) - θ))).re := by
  have hcos : Real.cos (x - θ) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one (x - θ)) fun h1 ↦ hne ?_
    have hsin0 : Real.sin (x - θ) = 0 := by
      have := Real.sin_sq_add_cos_sq (x - θ); rw [h1] at this; nlinarith
    have hexp1 : exp (I * ((x : ℂ) - θ)) = 1 := by
      have : I * ((x : ℂ) - θ) = ((x - θ : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, exp_mul_I, ← ofReal_cos, ← ofReal_sin, h1, hsin0]; simp
    have hmul : exp (I * θ) * exp (I * ((x : ℂ) - θ)) = exp (I * x) := by
      rw [← exp_add]; congr 1; ring
    rw [hexp1, mul_one] at hmul; exact hmul.symm
  have hre : (exp (I * ((x : ℂ) - θ))).re = Real.cos (x - θ) := by
    have : I * ((x : ℂ) - θ) = ((x - θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, exp_ofReal_mul_I_re]
  simp only [sub_re, one_re, hre]; linarith

/-- `Complex.genCircleLog` is complex-differentiable wherever every factor `1 - exp (I * (w - θ k))`
has positive real part. -/
lemma differentiableAt_genCircleLog_of_re_pos {n : ℕ} (θ s : Fin n → ℝ) (M : ℝ) {w : ℂ}
    (hre : ∀ k : Fin n, 0 < (1 - exp (I * (w - θ k))).re) :
    DifferentiableAt ℂ (genCircleLog θ s M) w := by
  unfold genCircleLog
  refine DifferentiableAt.sub ?_ (differentiableAt_const _)
  refine DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul ?_ _
  have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ -I / 2 * (u - θ k) - I * (π : ℂ) / 2) w := by fun_prop
  have h2 : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - exp (I * (u - θ k))) w := by fun_prop
  exact h1.add (h2.clog (Or.inl (hre k)))

/-- Modulus of `exp (genCircleLog θ s M w)` in terms of `Complex.genCircleMod`. -/
lemma norm_exp_genCircleLog {n : ℕ} (θ s : Fin n → ℝ) {M : ℝ} (hM : 0 < M) {w : ℂ}
    (hre : ∀ k : Fin n, 0 < (1 - exp (I * (w - θ k))).re) :
    ‖exp (genCircleLog θ s M w)‖ =
      Real.exp ((∑ k, s k) * w.im / 2) * genCircleMod θ s (exp (I * w)) / M := by
  rw [norm_exp]
  have hre_W : (genCircleLog θ s M w).re =
      (∑ k, s k) * w.im / 2 +
        (∑ k : Fin n, s k * Real.log ‖1 - exp (I * (w - θ k))‖) - Real.log M := by
    unfold genCircleLog
    simp only [sub_re, re_sum, ofReal_re]
    have hterm : ∀ k : Fin n,
        ((s k : ℂ) * (-I / 2 * (w - θ k) - I * (π : ℂ) / 2 +
          log (1 - exp (I * (w - θ k))))).re =
        s k * (w.im / 2) + s k * Real.log ‖1 - exp (I * (w - θ k))‖ := by
      intro k
      simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, sub_re, div_ofNat_re,
        neg_re, I_re, neg_zero, zero_div, div_ofNat_im, neg_im, I_im, sub_im, mul_zero, zero_sub,
        log_re]
      ring
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  rw [hre_W, Real.exp_sub, Real.exp_log hM, Real.exp_add, Real.exp_sum]
  congr 1; congr 1
  rw [← norm_genCirclePoly, genCirclePoly_def, norm_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hnorm_pos : 0 < ‖1 - exp (I * (w - θ k))‖ :=
    norm_pos_iff.mpr (fun h0 ↦ by have := hre k; rw [h0] at this; simp at this)
  have hexp_eq : exp (-I * θ k) * exp (I * w) = exp (I * (w - θ k)) := by
    rw [← exp_add]; congr 1; ring
  have hnorm_cpow : ‖(1 - exp (-I * θ k) * exp (I * w)) ^ (s k : ℂ)‖ =
      ‖1 - exp (I * (w - θ k))‖ ^ s k := by
    rw [hexp_eq, norm_cpow_of_ne_zero (norm_pos_iff.mp hnorm_pos)]; simp
  rw [hnorm_cpow, Real.rpow_def_of_pos hnorm_pos, mul_comm]

/-- Explicit formula for the imaginary part (phase) of `Complex.genCircleLog`. -/
lemma genCircleLog_im_eq {n : ℕ} (θ s : Fin n → ℝ) (M : ℝ) (w : ℂ) :
    (genCircleLog θ s M w).im =
      ∑ k : Fin n, s k * (-(w.re - θ k) / 2 - π / 2 + arg (1 - exp (I * (w - θ k)))) := by
  unfold genCircleLog
  simp only [sub_im, im_sum, ofReal_im, sub_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, add_im, sub_im, div_ofNat_re,
    neg_re, I_re, neg_zero, zero_div, div_ofNat_im, neg_im, I_im, sub_re, log_im]
  ring

/-- Uniform linear bounds on `(genCircleLog θ s M w).im` in terms of `w.re` on the upper
half-plane. -/
lemma genCircleLog_im_bounds {n : ℕ} (θ s : Fin n → ℝ) (M : ℝ) (hs : ∀ k, 0 ≤ s k)
    {w : ℂ} (hw : 0 < w.im) :
    -(∑ k, s k) / 2 * w.re + (∑ k, s k * (θ k / 2 - π)) ≤ (genCircleLog θ s M w).im ∧
      (genCircleLog θ s M w).im ≤ -(∑ k, s k) / 2 * w.re + (∑ k, s k * (θ k / 2)) := by
  rw [genCircleLog_im_eq]
  have harg : ∀ k : Fin n,
      -(π / 2) < arg (1 - exp (I * (w - θ k))) ∧ arg (1 - exp (I * (w - θ k))) < π / 2 := fun k ↦
    abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl (one_sub_exp_I_sub_re_pos_of_im_pos (θ k) hw)))
  constructor
  · calc -(∑ k, s k) / 2 * w.re + (∑ k, s k * (θ k / 2 - π))
        = ∑ k : Fin n, s k * (-(w.re - θ k) / 2 - π) := by
            rw [← Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k : Fin n, s k * (-(w.re - θ k) / 2 - π / 2 + arg (1 - exp (I * (w - θ k)))) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (by linarith [(harg k).1]) (hs k)
  · calc ∑ k : Fin n, s k * (-(w.re - θ k) / 2 - π / 2 + arg (1 - exp (I * (w - θ k))))
        ≤ ∑ k : Fin n, s k * (-(w.re - θ k) / 2) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (by linarith [(harg k).2]) (hs k)
      _ = -(∑ k, s k) / 2 * w.re + (∑ k, s k * (θ k / 2)) := by
            rw [← Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma arg_one_sub_exp_I_real {t : ℝ} (hne : exp (I * t) ≠ 1) :
    arg (1 - exp (I * t)) = (t - (⌊t / (2 * π)⌋ : ℝ) * (2 * π)) / 2 - π / 2 := by
  set m : ℤ := ⌊t / (2 * π)⌋
  set u : ℝ := t - (m : ℝ) * (2 * π)
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hu_ge : 0 ≤ u := by
    have := Int.floor_le (t / (2 * π))
    have : (m : ℝ) * (2 * π) ≤ t := (le_div_iff₀ h2pi).mp this
    linarith
  have hu_lt : u < 2 * π := by
    have := Int.lt_floor_add_one (t / (2 * π))
    have : t < ((m : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp this
    linarith
  have hu_pos : 0 < u := by
    refine lt_of_le_of_ne hu_ge fun h0 ↦ hne ?_
    have ht : t = (m : ℝ) * (2 * π) := by linarith
    rw [ht]
    have hmul : I * ((m : ℝ) * (2 * π) : ℝ) = (m : ℂ) * (2 * (π : ℂ) * I) := by push_cast; ring
    rw [hmul, exp_int_mul_two_pi_mul_I]
  have hsin_pos : 0 < Real.sin (u / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hexp_tu : exp (I * t) = exp (I * u) := by
    have hsplit : I * (t : ℂ) = I * (u : ℂ) + (m : ℂ) * (2 * (π : ℂ) * I) := by
      dsimp only [u]; push_cast; ring
    rw [hsplit, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hpolar : 1 - exp (I * u) = ((2 * Real.sin (u / 2) : ℝ) : ℂ) *
      exp (((u / 2 - π / 2 : ℝ) : ℂ) * I) := by
    have he1 : exp (((u / 2 - π / 2 : ℝ) : ℂ) * I) =
        exp (((u / 2 : ℝ) : ℂ) * I) * (-I) := by
      have : ((u / 2 - π / 2 : ℝ) : ℂ) * I = ((u / 2 : ℝ) : ℂ) * I + (-((π / 2 : ℂ) * I)) := by
        push_cast; ring
      rw [this, exp_add, exp_neg, exp_pi_div_two_mul_I, inv_I]
    have he2 : exp (-(((u / 2 : ℝ) : ℂ) * I)) - exp (((u / 2 : ℝ) : ℂ) * I) =
        ((2 * Real.sin (u / 2) : ℝ) : ℂ) * (-I) := by
      rw [show -(((u / 2 : ℝ) : ℂ) * I) = ((-(u / 2) : ℝ) : ℂ) * I by push_cast; ring,
        exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hmul1 : exp (-(((u / 2 : ℝ) : ℂ) * I)) * exp (((u / 2 : ℝ) : ℂ) * I) = 1 := by
      rw [← exp_add]; simp
    have hmul2 : exp (((u / 2 : ℝ) : ℂ) * I) * exp (((u / 2 : ℝ) : ℂ) * I) = exp (I * u) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [he1]
    calc 1 - exp (I * u)
        = (exp (-(((u / 2 : ℝ) : ℂ) * I)) - exp (((u / 2 : ℝ) : ℂ) * I)) *
            exp (((u / 2 : ℝ) : ℂ) * I) := by rw [sub_mul, hmul1, hmul2]
      _ = ((2 * Real.sin (u / 2) : ℝ) : ℂ) * (-I) * exp (((u / 2 : ℝ) : ℂ) * I) := by rw [he2]
      _ = ((2 * Real.sin (u / 2) : ℝ) : ℂ) * (exp (((u / 2 : ℝ) : ℂ) * I) * (-I)) := by ring
  rw [hexp_tu, hpolar, arg_real_mul _ (by positivity), arg_exp_mul_I,
    (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

/-- On the real axis away from the lifted zeros, `(genCircleLog θ s M x).im` equals the step
function `genCircleStep θ s x`. -/
lemma genCircleLog_real_im {n : ℕ} (θ s : Fin n → ℝ) (M : ℝ) {x : ℝ}
    (hx : ∀ k : Fin n, exp (I * x) ≠ exp (I * θ k)) :
    (genCircleLog θ s M x).im = genCircleStep θ s x := by
  rw [genCircleLog_im_eq, genCircleStep]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hne : exp (I * (x - θ k : ℝ)) ≠ 1 := by
    intro h1
    apply hx k
    have : exp (I * θ k) * exp (I * (x - θ k : ℝ)) = exp (I * x) := by
      rw [← exp_add]; congr 1; push_cast; ring
    rw [h1, mul_one] at this; exact this.symm
  have harg := arg_one_sub_exp_I_real hne
  have hcast : ((x : ℂ) - θ k) = ((x - θ k : ℝ) : ℂ) := by push_cast; ring
  simp only [ofReal_re, hcast, harg]
  ring

/-- Distinct values of `Complex.genCircleStep` are separated by at least `π` whenever all exponents
satisfy `1 ≤ s k`. -/
lemma genCircleStep_gap {n : ℕ} (θ s : Fin n → ℝ) (hs : ∀ k, 1 ≤ s k) (x₁ x₂ : ℝ) :
    genCircleStep θ s x₁ = genCircleStep θ s x₂ ∨
      π ≤ |genCircleStep θ s x₁ - genCircleStep θ s x₂| := by
  suffices hmono : ∀ a b : ℝ, a ≤ b →
      genCircleStep θ s a = genCircleStep θ s b ∨
        π ≤ genCircleStep θ s a - genCircleStep θ s b by
    rcases le_total x₁ x₂ with hle | hle
    · rcases hmono x₁ x₂ hle with heq | hge
      · exact Or.inl heq
      · exact Or.inr (le_trans hge (le_abs_self _))
    · rcases hmono x₂ x₁ hle with heq | hge
      · exact Or.inl heq.symm
      · exact Or.inr (le_trans hge (by rw [abs_sub_comm]; exact le_abs_self _))
  intro a b hab
  have hfl : ∀ k : Fin n, ⌊(a - θ k) / (2 * π)⌋ ≤ ⌊(b - θ k) / (2 * π)⌋ := fun k ↦
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) (by positivity))
  by_cases hall : ∀ k : Fin n, ⌊(a - θ k) / (2 * π)⌋ = ⌊(b - θ k) / (2 * π)⌋
  · left; unfold genCircleStep; exact Finset.sum_congr rfl fun k _ ↦ by rw [hall k]
  · right
    push Not at hall
    obtain ⟨k₀, hk₀⟩ := hall
    have hk₀_lt : ⌊(a - θ k₀) / (2 * π)⌋ < ⌊(b - θ k₀) / (2 * π)⌋ :=
      lt_of_le_of_ne (hfl k₀) hk₀
    have hk₀_ge : (1 : ℝ) ≤ (⌊(b - θ k₀) / (2 * π)⌋ : ℝ) - (⌊(a - θ k₀) / (2 * π)⌋ : ℝ) := by
      have : ⌊(a - θ k₀) / (2 * π)⌋ + 1 ≤ ⌊(b - θ k₀) / (2 * π)⌋ := Int.add_one_le_of_lt hk₀_lt
      have : (⌊(a - θ k₀) / (2 * π)⌋ : ℝ) + 1 ≤ (⌊(b - θ k₀) / (2 * π)⌋ : ℝ) := by
        exact_mod_cast this
      linarith
    have hdiff : genCircleStep θ s a - genCircleStep θ s b =
        π * ∑ k : Fin n, s k * ((⌊(b - θ k) / (2 * π)⌋ : ℝ) - (⌊(a - θ k) / (2 * π)⌋ : ℝ)) := by
      unfold genCircleStep
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hdiff]
    have hsum_ge : (1 : ℝ) ≤
        ∑ k : Fin n, s k * ((⌊(b - θ k) / (2 * π)⌋ : ℝ) - (⌊(a - θ k) / (2 * π)⌋ : ℝ)) := by
      calc (1 : ℝ) ≤ s k₀ * ((⌊(b - θ k₀) / (2 * π)⌋ : ℝ) - (⌊(a - θ k₀) / (2 * π)⌋ : ℝ)) := by
              nlinarith [hs k₀]
        _ ≤ ∑ k : Fin n, s k * ((⌊(b - θ k) / (2 * π)⌋ : ℝ) - (⌊(a - θ k) / (2 * π)⌋ : ℝ)) :=
              Finset.single_le_sum
                (f := fun k ↦ s k * ((⌊(b - θ k) / (2 * π)⌋ : ℝ) - (⌊(a - θ k) / (2 * π)⌋ : ℝ)))
                (fun k _ ↦ mul_nonneg (by linarith [hs k]) (by
                  have : (⌊(a - θ k) / (2 * π)⌋ : ℝ) ≤ (⌊(b - θ k) / (2 * π)⌋ : ℝ) := by
                    exact_mod_cast hfl k
                  linarith)) (Finset.mem_univ k₀)
    nlinarith [Real.pi_pos]

/-- Upper bound for the Zhukovsky potential at large imaginary height `w.im`. -/
lemma zhukovskyGreen_exp_genCircleLog_top_bound {n : ℕ} (θ s : Fin n → ℝ) {M K : ℝ}
    (hM : 0 < M) (hK : 0 < K) (β : ℝ) {w : ℂ} (hw : 0 < w.im) :
    zhukovskyGreen (exp (genCircleLog θ s M w - I * β) / (K : ℂ)) - (∑ k, s k) * w.im / 2 ≤
      Real.log (2 / (K * M) * genCircleMod θ s (exp (I * w)) +
        2 * Real.exp (-((∑ k, s k) * w.im / 2))) := by
  set S : ℝ := ∑ k, s k
  set Z : ℂ := exp (genCircleLog θ s M w - I * β) / (K : ℂ)
  have hnormZ : ‖Z‖ = Real.exp (S * w.im / 2) * genCircleMod θ s (exp (I * w)) / (K * M) := by
    dsimp only [Z]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK, exp_sub, norm_div]
    have hIβ : ‖exp (I * β)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I β
    rw [hIβ, div_one, norm_exp_genCircleLog θ s hM
      (fun k ↦ one_sub_exp_I_sub_re_pos_of_im_pos (θ k) hw)]
    ring
  have h1 := zhukovskyGreen_le_log_two_mul_norm_add_one Z
  have hpos1 : 0 < 2 * (‖Z‖ + 1) := by positivity
  have hpos2 : 0 < Real.exp (S * w.im / 2) := Real.exp_pos _
  have hsub : Real.log (2 * (‖Z‖ + 1)) - Real.log (Real.exp (S * w.im / 2)) =
      Real.log (2 * (‖Z‖ + 1) / Real.exp (S * w.im / 2)) :=
    (Real.log_div hpos1.ne' hpos2.ne').symm
  have hsimp : 2 * (‖Z‖ + 1) / Real.exp (S * w.im / 2) =
      2 / (K * M) * genCircleMod θ s (exp (I * w)) + 2 * Real.exp (-(S * w.im / 2)) := by
    rw [hnormZ, Real.exp_neg]
    field_simp [hpos2.ne', hK.ne', hM.ne']
  calc zhukovskyGreen Z - S * w.im / 2
      ≤ Real.log (2 * (‖Z‖ + 1)) - Real.log (Real.exp (S * w.im / 2)) := by
          rw [Real.log_exp]; linarith
    _ = Real.log (2 / (K * M) * genCircleMod θ s (exp (I * w)) +
          2 * Real.exp (-(S * w.im / 2))) := by
          rw [hsub, hsimp]

/-- Interior maximum rigidity: if `zhukovskyGreen (Z w) - S * w.im / 2` attains a nonnegative
local maximum at `w₀` in the open upper half-plane, then its exponential equals `2 / (K * M)`. -/
lemma interior_max_exp_eq_two_div {n : ℕ} (hn : 0 < n) (θ s : Fin n → ℝ)
    (hs : ∀ k, 1 ≤ s k) {M K : ℝ} (hM : 0 < M) (hK : 0 < K) (β : ℝ) {w₀ : ℂ}
    (hw₀ : 0 < w₀.im)
    (hloc : IsLocalMax
      (fun w ↦ zhukovskyGreen (exp (genCircleLog θ s M w - I * β) / (K : ℂ)) -
        (∑ k, s k) * w.im / 2) w₀)
    (hnn : 0 ≤ zhukovskyGreen (exp (genCircleLog θ s M w₀ - I * β) / (K : ℂ)) -
      (∑ k, s k) * w₀.im / 2) :
    Real.exp (zhukovskyGreen (exp (genCircleLog θ s M w₀ - I * β) / (K : ℂ)) -
      (∑ k, s k) * w₀.im / 2) = 2 / (K * M) := by
  set S : ℝ := ∑ k, s k
  have hS_pos : 0 < S := by
    calc (0 : ℝ) < 1 := zero_lt_one
      _ ≤ s ⟨0, hn⟩ := hs ⟨0, hn⟩
      _ ≤ S := Finset.single_le_sum (fun k _ ↦ by linarith [hs k]) (Finset.mem_univ _)
  let Z : ℂ → ℂ := fun w ↦ exp (genCircleLog θ s M w - I * β) / (K : ℂ)
  have hZ_diff : ∀ w : ℂ, 0 < w.im → DifferentiableAt ℂ Z w := fun w hw ↦ by
    have hW := differentiableAt_genCircleLog_of_re_pos θ s M
      (fun k ↦ one_sub_exp_I_sub_re_pos_of_im_pos (θ k) hw)
    exact ((hW.sub (differentiableAt_const _)).cexp).div_const _
  have hZ₀_out : ¬ ((Z w₀).im = 0 ∧ |(Z w₀).re| ≤ 1) := by
    intro hseg
    have hg0 : zhukovskyGreen (Z w₀) = 0 := (zhukovskyGreen_eq_zero_iff (Z w₀)).mpr hseg
    have hpos : 0 < S * w₀.im / 2 := by positivity
    linarith
  obtain ⟨ζ, hζ_diff, hζ_gt, hζ_inv⟩ := exists_local_zhukovsky_inv hZ₀_out
  let Φ : ℂ → ℂ := fun w ↦ ζ (Z w) * exp (I * ((S / 2 : ℝ) : ℂ) * w)
  have hZ_cont : ContinuousAt Z w₀ := (hZ_diff w₀ hw₀).continuousAt
  have hΦ_diff : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ Φ w := by
    have him : ∀ᶠ w in 𝓝 w₀, 0 < w.im :=
      continuous_im.continuousAt.eventually (isOpen_Ioi.mem_nhds hw₀)
    filter_upwards [him, hZ_cont.eventually hζ_diff] with w hw hζw
    exact (hζw.comp w (hZ_diff w hw)).mul (by fun_prop)
  have hΦ_norm : ∀ᶠ w in 𝓝 w₀, Real.log ‖Φ w‖ = zhukovskyGreen (Z w) - S * w.im / 2 := by
    filter_upwards [hZ_cont.eventually hζ_gt, hZ_cont.eventually hζ_inv] with w hgt hinv
    have hnorm_exp : ‖exp (I * ((S / 2 : ℝ) : ℂ) * w)‖ = Real.exp (-(S * w.im / 2)) := by
      rw [norm_exp]; simp only [mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
        ofReal_re, one_mul, mul_im, zero_sub]; congr 1; ring
    have hζ_pos : 0 < ‖ζ (Z w)‖ := by linarith
    dsimp only [Φ]
    rw [norm_mul, hnorm_exp, Real.log_mul hζ_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
      ← zhukovskyGreen_zhukovsky hgt.le, hinv]
    ring
  have hΦ_max : IsLocalMax (norm ∘ Φ) w₀ := by
    filter_upwards [hloc, hΦ_norm, hZ_cont.eventually hζ_gt] with w hle hlog hgt
    have hlog₀ : Real.log ‖Φ w₀‖ = zhukovskyGreen (Z w₀) - S * w₀.im / 2 := hΦ_norm.self_of_nhds
    have hpos_w : 0 < ‖Φ w‖ := by
      dsimp only [Φ]; rw [norm_mul]; exact mul_pos (by linarith) (norm_pos_iff.mpr (exp_ne_zero _))
    have hpos_0 : 0 < ‖Φ w₀‖ := by
      dsimp only [Φ]; rw [norm_mul]
      exact mul_pos (by linarith [hζ_gt.self_of_nhds]) (norm_pos_iff.mpr (exp_ne_zero _))
    have hlog_le : Real.log ‖Φ w‖ ≤ Real.log ‖Φ w₀‖ := by linarith
    exact (Real.log_le_log_iff hpos_w hpos_0).mp hlog_le
  have hΦ_const : ∀ᶠ w in 𝓝 w₀, Φ w = Φ w₀ := eventually_eq_of_isLocalMax_norm hΦ_diff hΦ_max
  set c : ℂ := Φ w₀
  have hc0 : c ≠ 0 := by
    dsimp only [c, Φ]
    exact mul_ne_zero (norm_pos_iff.mp (by linarith [hζ_gt.self_of_nhds])) (exp_ne_zero _)
  let Ψ : ℂ → ℂ := fun w ↦
    (c * exp (-(I * ((S / 2 : ℝ) : ℂ) * w)) + c⁻¹ * exp (I * ((S / 2 : ℝ) : ℂ) * w)) / 2
  have hZ_ev_Ψ : Z =ᶠ[𝓝 w₀] Ψ := by
    filter_upwards [hΦ_const, hZ_cont.eventually hζ_inv] with w hΦw hinv
    have hζ_eq : ζ (Z w) = c * exp (-(I * ((S / 2 : ℝ) : ℂ) * w)) := by
      have : ζ (Z w) * exp (I * ((S / 2 : ℝ) : ℂ) * w) = c := hΦw
      rw [exp_neg, ← this, mul_inv_cancel_right₀ (exp_ne_zero _)]
    rw [← hinv, hζ_eq, mul_inv, exp_neg, inv_inv, ← exp_neg]
  have hℍ_open : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  have hℍ_conv : Convex ℝ {w : ℂ | 0 < w.im} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
      add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have hℍ_pre : IsPreconnected {w : ℂ | 0 < w.im} := hℍ_conv.isPreconnected
  have hZ_an : AnalyticOnNhd ℂ Z {w : ℂ | 0 < w.im} :=
    (show DifferentiableOn ℂ Z {w : ℂ | 0 < w.im} from
      fun w hw ↦ (hZ_diff w hw).differentiableWithinAt).analyticOnNhd hℍ_open
  have hΨ_an : AnalyticOnNhd ℂ Ψ {w : ℂ | 0 < w.im} := by
    have hdiff : DifferentiableOn ℂ Ψ {w : ℂ | 0 < w.im} := fun w _ ↦ by
      dsimp only [Ψ]; exact (by fun_prop : DifferentiableAt ℂ Ψ w).differentiableWithinAt
    exact hdiff.analyticOnNhd hℍ_open
  have hZ_eq_Ψ : Set.EqOn Z Ψ {w : ℂ | 0 < w.im} :=
    hZ_an.eqOn_of_preconnected_of_eventuallyEq hΨ_an hℍ_pre hw₀ hZ_ev_Ψ
  -- Compare asymptotics along w = I * y as y → +∞
  have hlim1 : Tendsto (fun y : ℝ ↦ ‖Z (I * y)‖ * Real.exp (-(S * y / 2)))
      atTop (𝓝 (1 / (K * M))) := by
    have hmod_lim : Tendsto (fun y : ℝ ↦ genCircleMod θ s (exp (I * (I * (y : ℂ)))))
        atTop (𝓝 1) := by
      have hexp0 : Tendsto (fun y : ℝ ↦ exp (I * (I * (y : ℂ)))) atTop (𝓝 (0 : ℂ)) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have : (fun y : ℝ ↦ ‖exp (I * (I * (y : ℂ)))‖) = fun y : ℝ ↦ Real.exp (-y) := by
          ext y; rw [norm_exp]; simp
        rw [this]; exact Real.tendsto_exp_neg_atTop_nhds_zero
      have h0 : genCircleMod θ s 0 = 1 := by
        rw [← norm_genCirclePoly, genCirclePoly_zero, norm_one]
      have hcont : ContinuousAt (genCircleMod θ s) 0 :=
        (continuous_genCircleMod (fun k ↦ by linarith [hs k])).continuousAt
      rw [ContinuousAt, h0] at hcont
      exact hcont.comp hexp0
    have hdiv := hmod_lim.div_const (K * M)
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hw_im : (I * (y : ℂ)).im = y := by simp
    have hnormZ : ‖Z (I * y)‖ =
        Real.exp (S * y / 2) * genCircleMod θ s (exp (I * (I * (y : ℂ)))) / (K * M) := by
      dsimp only [Z]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK, exp_sub, norm_div]
      have hIβ : ‖exp (I * β)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I β
      rw [hIβ, div_one, norm_exp_genCircleLog θ s hM
        (fun k ↦ one_sub_exp_I_sub_re_pos_of_im_pos (θ k) (by simpa [hw_im] using hy)), hw_im]
      ring
    rw [hnormZ]
    have hprod : Real.exp (S * y / 2) * Real.exp (-(S * y / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    symm
    calc Real.exp (S * y / 2) * genCircleMod θ s (exp (I * (I * (y : ℂ)))) / (K * M) *
          Real.exp (-(S * y / 2))
        = (Real.exp (S * y / 2) * Real.exp (-(S * y / 2))) *
          genCircleMod θ s (exp (I * (I * (y : ℂ)))) / (K * M) := by ring
      _ = genCircleMod θ s (exp (I * (I * (y : ℂ)))) / (K * M) := by rw [hprod, one_mul]
  have hlim2 : Tendsto (fun y : ℝ ↦ ‖Z (I * y)‖ * Real.exp (-(S * y / 2)))
      atTop (𝓝 (‖c‖ / 2)) := by
    have htail : Tendsto (fun y : ℝ ↦ c + c⁻¹ * (Real.exp (-(S * y)) : ℂ)) atTop (𝓝 c) := by
      have h0 : Tendsto (fun y : ℝ ↦ Real.exp (-(S * y))) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have := Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hS_pos) tendsto_id
        simpa [neg_mul] using this
      have h1 : Tendsto (fun y : ℝ ↦ c⁻¹ * (Real.exp (-(S * y)) : ℂ)) atTop (𝓝 0) := by
        simpa using (continuous_ofReal.tendsto 0 |>.comp h0).const_mul c⁻¹
      simpa using tendsto_const_nhds.add h1
    have hnorm := (htail.norm).div_const 2
    refine hnorm.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hmem : I * (y : ℂ) ∈ {w : ℂ | 0 < w.im} := by simpa using hy
    rw [hZ_eq_Ψ hmem]
    dsimp only [Ψ]
    have he1 : -(I * ((S / 2 : ℝ) : ℂ) * (I * (y : ℂ))) = ((S * y / 2 : ℝ) : ℂ) := by
      push_cast; ring_nf; simp [I_sq]; ring
    have he2 : I * ((S / 2 : ℝ) : ℂ) * (I * (y : ℂ)) = (-(S * y / 2) : ℝ) := by
      push_cast; ring_nf; simp [I_sq]; ring
    rw [he1, he2, ← ofReal_exp, ← ofReal_exp, norm_div, norm_ofNat]
    have hpos_e : 0 < Real.exp (-(S * y / 2)) := Real.exp_pos _
    have hmul : ‖c * (Real.exp (S * y / 2) : ℂ) + c⁻¹ * (Real.exp (-(S * y / 2)) : ℂ)‖ *
        Real.exp (-(S * y / 2)) = ‖c + c⁻¹ * (Real.exp (-(S * y)) : ℂ)‖ := by
      calc ‖c * (Real.exp (S * y / 2) : ℂ) + c⁻¹ * (Real.exp (-(S * y / 2)) : ℂ)‖ *
            Real.exp (-(S * y / 2))
          = ‖c * (Real.exp (S * y / 2) : ℂ) + c⁻¹ * (Real.exp (-(S * y / 2)) : ℂ)‖ *
            ‖((Real.exp (-(S * y / 2)) : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_e]
        _ = ‖(c * (Real.exp (S * y / 2) : ℂ) + c⁻¹ * (Real.exp (-(S * y / 2)) : ℂ)) *
            ((Real.exp (-(S * y / 2)) : ℝ) : ℂ)‖ := (norm_mul _ _).symm
        _ = ‖c + c⁻¹ * (Real.exp (-(S * y)) : ℂ)‖ := by
            congr 1
            have ha : (Real.exp (S * y / 2) : ℂ) * (Real.exp (-(S * y / 2)) : ℂ) = 1 := by
              rw [← ofReal_mul, ← Real.exp_add]; simp
            have hb : (Real.exp (-(S * y / 2)) : ℂ) * (Real.exp (-(S * y / 2)) : ℂ) =
                (Real.exp (-(S * y)) : ℂ) := by
              rw [← ofReal_mul, ← Real.exp_add]; congr 2; ring
            linear_combination c * ha + c⁻¹ * hb
    rw [div_mul_eq_mul_div, hmul]
  have heq_lim : 1 / (K * M) = ‖c‖ / 2 := tendsto_nhds_unique hlim1 hlim2
  have hc_norm : ‖c‖ = Real.exp (zhukovskyGreen (Z w₀) - S * w₀.im / 2) := by
    have hpos_c : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    rw [← hΦ_norm.self_of_nhds, Real.exp_log hpos_c]
  rw [← hc_norm]
  have h2 : 2 / (K * M) = 2 * (1 / (K * M)) := by ring
  linarith

/-- Strip maximum principle: on any phase strip `β - π < (genCircleLog θ s M w).im < β + π`
truncated at height `Y`, if the Zhukovsky potential is strictly less than `B ≥ 0` on the top edge
and `2 / (K * M) < exp B`, then it is bounded above by `B` throughout the strip. -/
lemma strip_max_le {n : ℕ} (hn : 0 < n) (θ s : Fin n → ℝ) (hs : ∀ k, 1 ≤ s k)
    {M K : ℝ} (hM : 0 < M) (hM_ge : ∀ z ∈ sphere (0 : ℂ) 1, genCircleMod θ s z ≤ M)
    (hK1 : 1 ≤ K)
    (hK_bound : ∀ w : ℂ, 0 < w.im →
      Real.exp ((∑ k, s k) * w.im / 2) * genCircleMod θ s (exp (I * w)) / M ≤
        K * Real.cosh ((∑ k, s k) * w.im / 2))
    {β Y B : ℝ} (hB : 0 ≤ B)
    (hβ : (∃ x_b : ℝ, β = genCircleStep θ s x_b) ∨ (∀ x : ℝ, π ≤ |genCircleStep θ s x - β|))
    (hB_top : ∀ w : ℂ, w.im = Y →
      zhukovskyGreen (exp (genCircleLog θ s M w - I * β) / (K : ℂ)) - (∑ k, s k) * w.im / 2 < B)
    (hB_rigid : 2 / (K * M) < Real.exp B)
    {w : ℂ} (hw_im0 : 0 < w.im) (hw_imY : w.im < Y)
    (hw_lo : β - π < (genCircleLog θ s M w).im) (hw_hi : (genCircleLog θ s M w).im < β + π) :
    zhukovskyGreen (exp (genCircleLog θ s M w - I * β) / (K : ℂ)) - (∑ k, s k) * w.im / 2 ≤ B := by
  set S : ℝ := ∑ k, s k
  have hK : 0 < K := by linarith
  have hS_pos : 0 < S := by
    calc (0 : ℝ) < 1 := zero_lt_one
      _ ≤ s ⟨0, hn⟩ := hs ⟨0, hn⟩
      _ ≤ S := Finset.single_le_sum (fun k _ ↦ by linarith [hs k]) (Finset.mem_univ _)
  let h : ℂ → ℝ := fun u ↦
    zhukovskyGreen (exp (genCircleLog θ s M u - I * β) / (K : ℂ)) - S * u.im / 2
  let hExt : ℂ → ℝ := fun u ↦ if 0 < u.im then h u else 0
  let Ω : Set ℂ := {u : ℂ | 0 < u.im ∧ u.im < Y ∧
    β - π < (genCircleLog θ s M u).im ∧ (genCircleLog θ s M u).im < β + π}
  have hℍ_open : IsOpen {u : ℂ | 0 < u.im} := isOpen_lt continuous_const continuous_im
  have hh_cont_ℍ : ContinuousOn h {u : ℂ | 0 < u.im} := fun u hu ↦ by
    have hW : ContinuousAt (genCircleLog θ s M) u :=
      (differentiableAt_genCircleLog_of_re_pos θ s M
        fun k ↦ one_sub_exp_I_sub_re_pos_of_im_pos (θ k) hu).continuousAt
    have hZ : ContinuousAt (fun v ↦ exp (genCircleLog θ s M v - I * β) / (K : ℂ)) u :=
      ((hW.sub continuousAt_const).cexp).div_const _
    exact ((continuous_zhukovskyGreen.continuousAt.comp hZ).sub
      ((continuous_const.mul continuous_im).div_const 2).continuousAt).continuousWithinAt
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hW : ContinuousAt (genCircleLog θ s M) u :=
      (differentiableAt_genCircleLog_of_re_pos θ s M
        fun k ↦ one_sub_exp_I_sub_re_pos_of_im_pos (θ k) hu.1).continuousAt
    have h1 := continuous_im.continuousAt.eventually (isOpen_Ioi.mem_nhds hu.1)
    have h2 := continuous_im.continuousAt.eventually (isOpen_Iio.mem_nhds hu.2.1)
    have h3 := (continuous_im.continuousAt.comp hW).eventually (isOpen_Ioi.mem_nhds hu.2.2.1)
    have h4 := (continuous_im.continuousAt.comp hW).eventually (isOpen_Iio.mem_nhds hu.2.2.2)
    filter_upwards [h1, h2, h3, h4] with v hv1 hv2 hv3 hv4
    exact ⟨hv1, hv2, hv3, hv4⟩
  -- Ω is bounded, hence closure Ω is compact
  have hΩ_bdd : Bornology.IsBounded Ω := by
    let C_lo : ℝ := ∑ k, s k * (θ k / 2 - π)
    let C_hi : ℝ := ∑ k, s k * (θ k / 2)
    let B_lo : ℝ := (C_lo - (β + π)) / (S / 2)
    let B_hi : ℝ := (C_hi - (β - π)) / (S / 2)
    let R : ℝ := max |B_lo| |B_hi| + Y + 1
    rw [Metric.isBounded_iff_subset_ball 0]
    refine ⟨R, fun u hu ↦ ?_⟩
    have hbd := genCircleLog_im_bounds θ s M (fun k ↦ by linarith [hs k]) hu.1
    have hu_re_lo : B_lo ≤ u.re := by
      rw [div_le_iff₀ (by positivity)]; linarith [hbd.1, hu.2.2.2]
    have hu_re_hi : u.re ≤ B_hi := by
      rw [le_div_iff₀ (by positivity)]; linarith [hbd.2, hu.2.2.1]
    have hre_abs : |u.re| ≤ max |B_lo| |B_hi| :=
      abs_le.mpr ⟨by linarith [le_max_left |B_lo| |B_hi|, neg_abs_le B_lo],
        by linarith [le_max_right |B_lo| |B_hi|, le_abs_self B_hi]⟩
    have him_abs : |u.im| ≤ Y := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2.1]⟩
    have hnorm : ‖u‖ ≤ |u.re| + |u.im| := norm_le_abs_re_add_abs_im u
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  have hcl_compact : IsCompact (closure Ω) := hΩ_bdd.isCompact_closure
  -- Every point p ∈ closure Ω with p.im = 0 has h(u) → 0 along 𝓝[ℍ] p
  have hlim_real : ∀ p ∈ closure Ω, p.im = 0 →
      Tendsto h (𝓝[{u : ℂ | 0 < u.im}] p) (𝓝 0) := by
    intro p hp hp_im
    have hp_eq : p = (p.re : ℂ) := Complex.ext rfl (by simpa using hp_im)
    by_cases hzero : ∃ k : Fin n, exp (I * p.re) = exp (I * θ k)
    · rcases hzero with ⟨k, hk⟩
      have hmod0 : genCircleMod θ s (exp (I * p)) = 0 := by
        rw [hp_eq, genCircleMod_def]
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        rw [hk, sub_self, norm_zero]
        exact Real.zero_rpow (show s k ≠ 0 by linarith [hs k])
      have hZ_lim : Tendsto (fun u : ℂ ↦ exp (genCircleLog θ s M u - I * β) / (K : ℂ))
          (𝓝[{u : ℂ | 0 < u.im}] p) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hcont : Continuous (fun u : ℂ ↦
            Real.exp (S * u.im / 2) * genCircleMod θ s (exp (I * u)) / (K * M)) := by
          have hc1 : Continuous (genCircleMod θ s) :=
            continuous_genCircleMod (fun k ↦ by linarith [hs k])
          fun_prop
        have hval : Real.exp (S * p.im / 2) * genCircleMod θ s (exp (I * p)) / (K * M) = 0 := by
          rw [hmod0, mul_zero, zero_div]
        have hlim : Tendsto (fun u : ℂ ↦
            Real.exp (S * u.im / 2) * genCircleMod θ s (exp (I * u)) / (K * M))
            (𝓝[{u : ℂ | 0 < u.im}] p) (𝓝 0) := by
          rw [← hval]
          exact (hcont.tendsto p).mono_left nhdsWithin_le_nhds
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u.im)
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK, exp_sub, norm_div]
        have hIβ : ‖exp (I * β)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I β
        rw [hIβ, div_one, norm_exp_genCircleLog θ s hM
          fun j ↦ one_sub_exp_I_sub_re_pos_of_im_pos (θ j) hu]
        ring
      have hg0 : zhukovskyGreen 0 = 0 := (zhukovskyGreen_eq_zero_iff 0).mpr (by simp)
      have hg_lim := (continuous_zhukovskyGreen.tendsto 0).comp hZ_lim
      rw [hg0] at hg_lim
      have him_lim : Tendsto (fun u : ℂ ↦ S * u.im / 2) (𝓝[{u : ℂ | 0 < u.im}] p) (𝓝 0) := by
        have hcont_im : Continuous (fun u : ℂ ↦ S * u.im / 2) :=
          (continuous_const.mul continuous_im).div_const 2
        have h := (hcont_im.tendsto p).mono_left (nhdsWithin_le_nhds (s := {u : ℂ | 0 < u.im}))
        simpa [hp_im] using h
      simpa using hg_lim.sub him_lim
    · push Not at hzero
      have hre_p : ∀ k : Fin n, 0 < (1 - exp (I * (p - θ k))).re := fun k ↦ by
        rw [hp_eq]; exact one_sub_exp_I_sub_re_pos_of_real (θ k) p.re (hzero k)
      have hW_cont_p : ContinuousAt (genCircleLog θ s M) p :=
        (differentiableAt_genCircleLog_of_re_pos θ s M hre_p).continuousAt
      have hα_lim : (genCircleLog θ s M p).im = genCircleStep θ s p.re := by
        rw [hp_eq]; exact genCircleLog_real_im θ s M hzero
      have hα_bd : |genCircleStep θ s p.re - β| ≤ π := by
        have hne : (𝓝[Ω] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp
        have hlim_Ω : Tendsto (fun u ↦ (genCircleLog θ s M u).im) (𝓝[Ω] p)
            (𝓝 (genCircleStep θ s p.re)) := by
          rw [← hα_lim]
          exact (continuous_im.continuousAt.comp hW_cont_p).tendsto.mono_left nhdsWithin_le_nhds
        have hmem_Icc : ∀ᶠ u in 𝓝[Ω] p, (genCircleLog θ s M u).im ∈ Icc (β - π) (β + π) := by
          filter_upwards [self_mem_nhdsWithin] with u hu
          exact ⟨hu.2.2.1.le, hu.2.2.2.le⟩
        have hcl_mem := isClosed_Icc.mem_of_tendsto hlim_Ω hmem_Icc
        rw [abs_le]; exact ⟨by linarith [hcl_mem.1], by linarith [hcl_mem.2]⟩
      have hstep_cases : genCircleStep θ s p.re - β = 0 ∨
          genCircleStep θ s p.re - β = π ∨ genCircleStep θ s p.re - β = -π := by
        rcases hβ with ⟨x_b, rfl⟩ | hfar
        · rcases genCircleStep_gap θ s hs p.re x_b with heq | hgap
          · exact Or.inl (sub_eq_zero.mpr heq)
          · have habs : |genCircleStep θ s p.re - genCircleStep θ s x_b| = π :=
              le_antisymm hα_bd hgap
            rcases eq_or_eq_neg_of_abs_eq habs with h1 | h2
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
        · have habs : |genCircleStep θ s p.re - β| = π := le_antisymm hα_bd (hfar p.re)
          rcases eq_or_eq_neg_of_abs_eq habs with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
      -- At p, Z p is real and in [-1, 1], so zhukovskyGreen (Z p) = 0
      set Zp := exp (genCircleLog θ s M p - I * β) / (K : ℂ)
      have hZp_norm : ‖Zp‖ ≤ 1 := by
        dsimp only [Zp]
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK, exp_sub, norm_div]
        have hIβ : ‖exp (I * β)‖ = 1 := by rw [mul_comm]; exact norm_exp_ofReal_mul_I β
        rw [hIβ, div_one, norm_exp_genCircleLog θ s hM hre_p, hp_im, mul_zero, zero_div,
          Real.exp_zero, one_mul]
        have hleM : genCircleMod θ s (exp (I * p)) ≤ M := by
          rw [hp_eq]
          refine hM_ge (exp (I * p.re)) ?_
          simp only [mem_sphere_iff_norm, sub_zero]; rw [mul_comm]; exact norm_exp_ofReal_mul_I p.re
        rw [div_le_iff₀ hK, div_le_iff₀ hM]
        nlinarith [genCircleMod_nonneg θ s (exp (I * p))]
      have hZp_im : Zp.im = 0 := by
        dsimp only [Zp]
        have hexp_im : (genCircleLog θ s M p - I * β).im = genCircleStep θ s p.re - β := by
          simp [hα_lim]
        have hsin0 : Real.sin (genCircleLog θ s M p - I * β).im = 0 := by
          rw [hexp_im]
          rcases hstep_cases with h0 | hpi | hnpi
          · rw [h0, Real.sin_zero]
          · rw [hpi, Real.sin_pi]
          · rw [hnpi, Real.sin_neg, Real.sin_pi, neg_zero]
        rw [div_ofReal_im, exp_im, hsin0, mul_zero, zero_div]
      have hZp_g0 : zhukovskyGreen Zp = 0 := by
        rw [zhukovskyGreen_eq_zero_iff]
        exact ⟨hZp_im, (abs_re_le_norm Zp).trans hZp_norm⟩
      have hh_cont_p : ContinuousAt h p := by
        have hZ_cont : ContinuousAt (fun u ↦ exp (genCircleLog θ s M u - I * β) / (K : ℂ)) p :=
          ((hW_cont_p.sub continuousAt_const).cexp).div_const _
        exact (continuous_zhukovskyGreen.continuousAt.comp hZ_cont).sub
          ((continuous_const.mul continuous_im).div_const 2).continuousAt
      have hhp0 : h p = 0 := by dsimp only [h]; rw [hZp_g0, hp_im]; ring
      rw [← hhp0]
      exact hh_cont_p.tendsto.mono_left nhdsWithin_le_nhds
  -- Hence hExt is continuous on closure Ω
  have hhExt_cont : ContinuousOn hExt (closure Ω) := by
    intro p hp
    have hp_im_nn : 0 ≤ p.im := by
      have hcl : closure Ω ⊆ {u : ℂ | 0 ≤ u.im} :=
        closure_minimal (fun u hu ↦ hu.1.le) (isClosed_le continuous_const continuous_im)
      exact hcl hp
    rcases eq_or_lt_of_le hp_im_nn with hp0 | hp_pos
    · have hhExt_p : hExt p = 0 := by
        dsimp only [hExt]; exact ite_eq_right_iff.mpr fun hpos ↦ by linarith
      rw [ContinuousWithinAt, hhExt_p, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      have hlim := Metric.tendsto_nhdsWithin_nhds.mp (hlim_real p hp hp0.symm) ε hε
      obtain ⟨δ, hδ, hδ_spec⟩ := hlim
      refine ⟨δ, hδ, fun u _ hu_dist ↦ ?_⟩
      dsimp only [hExt]
      split_ifs with hu_pos
      · exact hδ_spec hu_pos hu_dist
      · simpa using hε
    · have hev : hExt =ᶠ[𝓝 p] h := by
        filter_upwards
          [continuous_im.continuousAt.eventually (isOpen_Ioi.mem_nhds hp_pos)] with u hu
        dsimp only [hExt]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hu hnot
      have hcont_h : ContinuousAt h p := (hh_cont_ℍ p hp_pos).continuousAt (hℍ_open.mem_nhds hp_pos)
      exact (hcont_h.congr hev.symm).continuousWithinAt
  -- Boundary bound: hExt p ≤ B for all p ∈ frontier Ω
  have hfrontier_le : ∀ p ∈ frontier Ω, hExt p ≤ B := by
    intro p hp
    have hp_cl : p ∈ closure Ω := hp.1
    have hp_not : p ∉ Ω := by have := hp.2; rwa [hΩ_open.interior_eq] at this
    have hp_im_nn : 0 ≤ p.im :=
      closure_minimal (s := Ω) (fun u hu ↦ hu.1.le)
        (isClosed_le continuous_const continuous_im) hp_cl
    have hp_im_le : p.im ≤ Y :=
      closure_minimal (s := Ω) (fun u hu ↦ hu.2.1.le)
        (isClosed_le continuous_im continuous_const) hp_cl
    rcases eq_or_lt_of_le hp_im_nn with hp0 | hp_pos
    · dsimp only [hExt]
      rw [ite_eq_right_iff.mpr fun hpos ↦ by linarith]
      exact hB
    · dsimp only [hExt]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hp_pos hnot]
      rcases eq_or_lt_of_le hp_im_le with hpY | hp_ltY
      · exact (hB_top p hpY).le
      · -- 0 < p.im < Y, so (genCircleLog θ s M p).im = β ± π
        have hW_p : ContinuousAt (genCircleLog θ s M) p :=
          (differentiableAt_genCircleLog_of_re_pos θ s M
            fun k ↦ one_sub_exp_I_sub_re_pos_of_im_pos (θ k) hp_pos).continuousAt
        have hne : (𝓝[Ω] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hp_cl
        have hmem_Icc : (genCircleLog θ s M p).im ∈ Icc (β - π) (β + π) :=
          isClosed_Icc.mem_of_tendsto
            ((continuous_im.continuousAt.comp hW_p).tendsto.mono_left nhdsWithin_le_nhds)
            (by filter_upwards [self_mem_nhdsWithin] with u (hu : u ∈ Ω)
                exact ⟨hu.2.2.1.le, hu.2.2.2.le⟩)
        have hα_edge : (genCircleLog θ s M p).im - β = π ∨ (genCircleLog θ s M p).im - β = -π := by
          by_contra hneither; push Not at hneither
          have hlo : β - π < (genCircleLog θ s M p).im :=
            lt_of_le_of_ne hmem_Icc.1 fun heq ↦ hneither.2 (by linarith)
          have hhi : (genCircleLog θ s M p).im < β + π :=
            lt_of_le_of_ne hmem_Icc.2 fun heq ↦ hneither.1 (by linarith)
          exact hp_not ⟨hp_pos, hp_ltY, hlo, hhi⟩
        set r : ℝ := Real.exp (S * p.im / 2) * genCircleMod θ s (exp (I * p)) / (K * M)
        have hr_nn : 0 ≤ r :=
          div_nonneg (mul_nonneg (Real.exp_pos _).le (genCircleMod_nonneg _ _ _)) (by positivity)
        have hZp_eq : exp (genCircleLog θ s M p - I * β) / (K : ℂ) = -(r : ℂ) := by
          have hexp_im : (genCircleLog θ s M p - I * β).im = (genCircleLog θ s M p).im - β := by
            simp
          have hcos : Real.cos (genCircleLog θ s M p - I * β).im = -1 := by
            rw [hexp_im]
            rcases hα_edge with hpi | hnpi
            · rw [hpi, Real.cos_pi]
            · rw [hnpi, Real.cos_neg, Real.cos_pi]
          have hsin : Real.sin (genCircleLog θ s M p - I * β).im = 0 := by
            rw [hexp_im]
            rcases hα_edge with hpi | hnpi
            · rw [hpi, Real.sin_pi]
            · rw [hnpi, Real.sin_neg, Real.sin_pi, neg_zero]
          have hre_exp : Real.exp (genCircleLog θ s M p - I * β).re / K = r := by
            have h1 := norm_exp_genCircleLog θ s hM
              (fun k ↦ one_sub_exp_I_sub_re_pos_of_im_pos (θ k) hp_pos)
            rw [norm_exp] at h1
            have hre_eq : (genCircleLog θ s M p - I * β).re = (genCircleLog θ s M p).re := by simp
            rw [hre_eq, h1]; dsimp only [r]; ring
          apply Complex.ext
          · rw [div_ofReal_re, exp_re, hcos, mul_neg_one, neg_div, hre_exp]; simp
          · rw [div_ofReal_im, exp_im, hsin, mul_zero, zero_div]; simp
        have hr_le : r ≤ Real.cosh (S * p.im / 2) := by
          have hKb := hK_bound p hp_pos
          dsimp only [r]
          rw [show Real.exp (S * p.im / 2) * genCircleMod θ s (exp (I * p)) / (K * M) =
            (Real.exp (S * p.im / 2) * genCircleMod θ s (exp (I * p)) / M) / K by ring]
          exact (div_le_iff₀ hK).mpr (by linarith)
        have hmax_le : max 1 r ≤ Real.cosh (S * p.im / 2) :=
          max_le (Real.one_le_cosh _) hr_le
        have hgp : zhukovskyGreen (exp (genCircleLog θ s M p - I * β) / (K : ℂ)) ≤
            S * p.im / 2 := by
          rw [hZp_eq, zhukovskyGreen_neg_ofReal hr_nn,
            ← Real.arcosh_cosh (show 0 ≤ S * p.im / 2 by positivity),
            Real.arcosh_le_arcosh (lt_of_lt_of_le zero_lt_one (le_max_left 1 r))
              (lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _))]
          exact hmax_le
        dsimp only [h]; linarith
  -- Maximize hExt on compact closure Ω
  have hw_mem : w ∈ Ω := ⟨hw_im0, hw_imY, hw_lo, hw_hi⟩
  have hcl_ne : (closure Ω).Nonempty := ⟨w, subset_closure hw_mem⟩
  obtain ⟨w_max, hw_max_cl, hw_max_max⟩ := hcl_compact.exists_isMaxOn hcl_ne hhExt_cont
  by_contra hgt
  push Not at hgt
  have hB_lt_max : B < hExt w_max := by
    have hhw : hExt w = h w := by
      dsimp only [hExt]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd hw_im0 hnot
    exact lt_of_lt_of_le (hhw ▸ hgt) (hw_max_max (subset_closure hw_mem))
  have hw_max_not_fr : w_max ∉ frontier Ω := fun hfr ↦
    not_le_of_gt hB_lt_max (hfrontier_le w_max hfr)
  have hw_max_mem : w_max ∈ Ω := by
    by_contra hnot
    exact hw_max_not_fr ⟨hw_max_cl, by rw [hΩ_open.interior_eq]; exact hnot⟩
  have hloc : IsLocalMax h w_max := by
    filter_upwards [hΩ_open.mem_nhds hw_max_mem] with u hu
    have h1 : hExt u ≤ hExt w_max := hw_max_max (subset_closure hu)
    dsimp only [hExt] at h1
    rwa [ite_eq_left_iff.mpr (fun hnot ↦ absurd hu.1 hnot),
      ite_eq_left_iff.mpr (fun hnot ↦ absurd hw_max_mem.1 hnot)] at h1
  have hhw_max_gt : B < h w_max := by
    dsimp only [hExt] at hB_lt_max
    rwa [ite_eq_left_iff.mpr fun hnot ↦ absurd hw_max_mem.1 hnot] at hB_lt_max
  have hhw_max_nn : 0 ≤ h w_max := by linarith
  have hrigid := interior_max_exp_eq_two_div hn θ s hs hM hK β hw_max_mem.1 hloc hhw_max_nn
  have hexp_lt : Real.exp B < Real.exp (h w_max) := Real.exp_lt_exp.mpr hhw_max_gt
  linarith

end UpperHalfPlane

end Complex
