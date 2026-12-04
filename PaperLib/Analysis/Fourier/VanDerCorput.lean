/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Higher-Derivative Van der Corput Oscillatory Integral Estimates

This module establishes quantitative $C^2$ first-derivative integration-by-parts bounds (without
assuming monotonicity of $F'$) and higher-derivative ($k \ge 2$) Van der Corput oscillatory
integral estimates (Stein, *Harmonic Analysis*, Chapter VIII, Proposition 2) for pure phases,
nonnegative monotone weights, and $C^1$ complex amplitudes:

- **Explicit Van der Corput constants** (`MeasureTheory.vanDerCorputConst`): recursive sequence
  $C_0 = 0$, $C_1 = 2$, $C_2 = 4\sqrt{2}$, and $C_{k+1} = 2 C_k + 4$ for $k \ge 2$, with closed
  form $C_k = (\sqrt{2} + 1) 2^k - 4$ ($k \ge 2$), monotonicity, and elementary bounds
  $0 < C_k \le 5 \cdot 2^k$ ($k \ge 1$).
- **First-derivative $C^2$ integration-by-parts oscillatory bound**
  (`MeasureTheory.norm_integral_mul_exp_I_le_of_c2_ibp`,
  `MeasureTheory.norm_integral_real_mul_exp_I_le_of_c2_ibp`): for $F \in C^2([a, b])$ with
  $|F'| \ge m > 0$ and $|F''| \le M_2$ and $G \in C^1([a, b])$ with $\|G\| \le M_0$ and
  $\|G'\| \le M_1$, integration by parts yields
  $\|\int_a^b G(x) e^{i \xi F(x)}\,dx\| \le
    |\xi|^{-1}(2 M_0 / m + (b - a)(M_1 / m + M_0 M_2 / m^2))$
  without requiring $F'$ to be monotone.
- **Pure-phase $k$-th derivative Van der Corput bounds**
  (`MeasureTheory.norm_integral_exp_I_le_of_iteratedDerivWithin_ge`,
  `MeasureTheory.norm_integral_exp_I_mul_le_of_iteratedDerivWithin_ge`,
  `MeasureTheory.norm_integral_exp_I_mul_le_of_iteratedDeriv_ge`): for $k \ge 2$, $\mu > 0$, and
  $F \in C^k([a, b])$ satisfying $|F^{(k)}(x)| \ge \mu$ on $[a, b]$, induction on $k \ge 2$ yields
  $\|\int_a^b e^{i F(x)}\,dx\| \le C_k \mu^{-1/k}$ and, for $\xi \ne 0$,
  $\|\int_a^b e^{i \xi F(x)}\,dx\| \le C_k (|\xi| \mu)^{-1/k}$.
- **Monotone-weight and $C^1$-amplitude $k$-th derivative Van der Corput bounds**
  (`MeasureTheory.norm_integral_mul_exp_I_mul_le_of_iteratedDerivWithin_ge`,
  `MeasureTheory.norm_integral_mul_exp_I_le_of_iteratedDerivWithin_ge`,
  `MeasureTheory.norm_integral_mul_exp_I_mul_le_of_iteratedDerivWithin_ge_c1`): combining
  subinterval pure-phase bounds with monotone-weight amplitude lifting yields
  $\|\int_a^b G(x) e^{i \xi F(x)}\,dx\| \le C_k M (|\xi| \mu)^{-1/k}$ for nonnegative monotone or
  antitone weights $0 \le G \le M$, alongside the $C^1$ complex amplitude corollary.
- **Cubic-phase witness and constant-phase sharpness**
  (`MeasureTheory.norm_integral_inv_one_add_mul_exp_I_cube_le`,
  `MeasureTheory.norm_integral_inv_one_add_mul_exp_I_cube_le_rpow`,
  `MeasureTheory.tendsto_integral_inv_one_add_mul_exp_I_cube_atTop`,
  `MeasureTheory.norm_integral_exp_I_freq_const_eq`,
  `MeasureTheory.not_tendsto_integral_exp_I_freq_const_atTop`): $O(|\xi|^{-1/3})$ decay for
  $F(x) = x^3$ and $G(x) = (1 + x)^{-1}$ on $[0, 1]$, contrasted with non-decay for constant phase.

## Main declarations

- `MeasureTheory.vanDerCorputConst`, `MeasureTheory.vanDerCorputConst_eq_of_two_le`,
  `MeasureTheory.vanDerCorputConst_pos`, `MeasureTheory.vanDerCorputConst_le_five_mul_two_pow`:
  explicit Van der Corput constant sequence and growth bounds.
- `MeasureTheory.norm_integral_mul_exp_I_le_of_c2_ibp`,
  `MeasureTheory.norm_integral_real_mul_exp_I_le_of_c2_ibp`: first-derivative $C^2$
  integration-by-parts oscillatory bounds without monotonicity of $F'$.
- `MeasureTheory.norm_integral_exp_I_le_of_iteratedDerivWithin_ge`,
  `MeasureTheory.norm_integral_exp_I_mul_le_of_iteratedDerivWithin_ge`,
  `MeasureTheory.norm_integral_exp_I_mul_le_of_iteratedDeriv_ge`: pure-phase $k$-th derivative Van
  der Corput bounds.
- `MeasureTheory.norm_integral_mul_exp_I_mul_le_of_iteratedDerivWithin_ge`,
  `MeasureTheory.norm_integral_mul_exp_I_le_of_iteratedDerivWithin_ge`,
  `MeasureTheory.norm_integral_mul_exp_I_mul_le_of_iteratedDerivWithin_ge_c1`: monotone-weight and
  $C^1$-amplitude $k$-th derivative Van der Corput bounds.
- `MeasureTheory.norm_integral_inv_one_add_mul_exp_I_cube_le`,
  `MeasureTheory.norm_integral_inv_one_add_mul_exp_I_cube_le_rpow`,
  `MeasureTheory.tendsto_integral_inv_one_add_mul_exp_I_cube_atTop`,
  `MeasureTheory.norm_integral_exp_I_freq_const_eq`,
  `MeasureTheory.not_tendsto_integral_exp_I_freq_const_atTop`: cubic-phase monotone-weight witness
  and constant-phase sharpness checks.
-/

@[expose] public section

open scoped ContDiff Topology

namespace MeasureTheory

/-! ### Van der Corput constant sequence -/

/-- Explicit Van der Corput constant sequence `C_k`: `C_0 = 0`, `C_1 = 2`, `C_2 = 4 * √2`, and
`C_{k + 1} = 2 * C_k + 4` for `k ≥ 2`. -/
noncomputable def vanDerCorputConst : ℕ → ℝ
  | 0 => 0
  | 1 => 2
  | 2 => 4 * Real.sqrt 2
  | k + 3 => 2 * vanDerCorputConst (k + 2) + 4

/-- Case-split characterization of `vanDerCorputConst`. -/
lemma vanDerCorputConst_def (k : ℕ) :
    vanDerCorputConst k =
      match k with
      | 0 => 0
      | 1 => 2
      | 2 => 4 * Real.sqrt 2
      | m + 3 => 2 * vanDerCorputConst (m + 2) + 4 := by
  rcases k with _ | _ | _ | m <;> rfl

@[simp, grind =]
lemma vanDerCorputConst_zero : vanDerCorputConst 0 = 0 := rfl

@[simp, grind =]
lemma vanDerCorputConst_one : vanDerCorputConst 1 = 2 := rfl

@[simp, grind =]
lemma vanDerCorputConst_two : vanDerCorputConst 2 = 4 * Real.sqrt 2 := rfl

@[simp, grind =]
lemma vanDerCorputConst_add_three (m : ℕ) :
    vanDerCorputConst (m + 3) = 2 * vanDerCorputConst (m + 2) + 4 := rfl

/-- Recurrence `C_{k + 1} = 2 C_k + 4` for `k ≥ 2`. -/
lemma vanDerCorputConst_succ_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    vanDerCorputConst (k + 1) = 2 * vanDerCorputConst k + 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- Closed-form expression `C_k = (√2 + 1) * 2 ^ k - 4` for all integers `k ≥ 2`. -/
theorem vanDerCorputConst_eq_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    vanDerCorputConst k = (Real.sqrt 2 + 1) * 2 ^ k - 4 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero => simp only [Nat.zero_add, vanDerCorputConst_two]; ring
  | succ m ih =>
    rw [show m + 1 + 2 = m + 3 by omega, vanDerCorputConst_add_three, ih (by omega)]; ring

/-- Every Van der Corput constant `C_k` is nonnegative. -/
theorem vanDerCorputConst_nonneg (k : ℕ) : 0 ≤ vanDerCorputConst k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | _ | m
    · simp
    · rw [show (1 + 1 : ℕ) = 2 from rfl, vanDerCorputConst_two]; positivity
    · rw [vanDerCorputConst_add_three]; linarith

/-- Strict positivity `0 < C_k` for all `k ≥ 1`. -/
theorem vanDerCorputConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < vanDerCorputConst k := by
  rcases k with _ | _ | _ | m
  · omega
  · simp
  · rw [vanDerCorputConst_two]; positivity
  · rw [vanDerCorputConst_add_three]
    have := vanDerCorputConst_nonneg (m + 2)
    linarith

/-- The sequence `vanDerCorputConst` is monotone nondecreasing on `ℕ`. -/
theorem vanDerCorputConst_mono : Monotone vanDerCorputConst := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rcases k with _ | _ | m
  · simp
  · change (2 : ℝ) ≤ 4 * Real.sqrt 2
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
    linarith
  · rw [vanDerCorputConst_add_three]
    have := vanDerCorputConst_nonneg (m + 2)
    linarith

/-- Exponential upper bound `C_k ≤ 5 * 2 ^ k` for all `k : ℕ` (in particular for `k ≥ 1`). -/
theorem vanDerCorputConst_le_five_mul_two_pow (k : ℕ) :
    vanDerCorputConst k ≤ 5 * 2 ^ k := by
  rcases lt_or_ge k 2 with hk | hk
  · interval_cases k <;> norm_num
  · rw [vanDerCorputConst_eq_of_two_le hk]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
    have hpow : (0 : ℝ) ≤ 2 ^ k := by positivity
    nlinarith

/-! ### Private analytic and subinterval calculus helpers -/

private lemma vanDerCorput_bound_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ vanDerCorputConst k * x ^ (-((k : ℕ) : ℝ)⁻¹) :=
  mul_nonneg (vanDerCorputConst_nonneg k) (Real.rpow_nonneg hx _)

private lemma norm_exp_I_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma continuousOn_exp_I_ofReal {f : ℝ → ℝ} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun t ↦ Complex.exp (Complex.I * (f t : ℂ))) s :=
  Complex.continuous_exp.comp_continuousOn
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hf))

private lemma norm_integral_exp_I_le_sub {f : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) :
    ‖∫ x in u..v, Complex.exp (Complex.I * (f x : ℂ))‖ ≤ v - u := by
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
    (a := u) (b := v) (f := fun x ↦ Complex.exp (Complex.I * (f x : ℂ)))
    fun x _ ↦ by rw [norm_exp_I_ofReal]
  rwa [one_mul, abs_of_nonneg (sub_nonneg.mpr huv)] at hbd

private lemma norm_integral_exp_I_le_sum_three {f : ℝ → ℝ} {a u v b : ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (f x : ℂ))‖ ≤
      ‖∫ x in a..u, Complex.exp (Complex.I * (f x : ℂ))‖ +
      ‖∫ x in u..v, Complex.exp (Complex.I * (f x : ℂ))‖ +
      ‖∫ x in v..b, Complex.exp (Complex.I * (f x : ℂ))‖ := by
  have hexp := continuousOn_exp_I_ofReal hf
  have hint : ∀ p q, a ≤ p → p ≤ q → q ≤ b →
      IntervalIntegrable (fun x ↦ Complex.exp (Complex.I * (f x : ℂ))) volume p q :=
    fun p q hap hpq hqb ↦ (hexp.mono (Set.Icc_subset_Icc hap hqb)).intervalIntegrable_of_Icc hpq
  have hsplit : ∫ x in a..b, Complex.exp (Complex.I * (f x : ℂ)) =
      (∫ x in a..u, Complex.exp (Complex.I * (f x : ℂ))) +
      (∫ x in u..v, Complex.exp (Complex.I * (f x : ℂ))) +
      (∫ x in v..b, Complex.exp (Complex.I * (f x : ℂ))) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (hint a u le_rfl hau (huv.trans hvb)) (hint u v hau huv hvb),
      intervalIntegral.integral_add_adjacent_intervals
      (hint a v le_rfl (hau.trans huv) hvb) (hint v b (hau.trans huv) hvb le_rfl)]
  rw [hsplit]
  exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)

private lemma const_sign_of_abs_ge_Icc {f : ℝ → ℝ} {a b m : ℝ}
    (hab : a ≤ b) (hm : 0 < m) (hf : ContinuousOn f (Set.Icc a b))
    (hge : ∀ x ∈ Set.Icc a b, m ≤ |f x|) :
    (∀ x ∈ Set.Icc a b, m ≤ f x) ∨ (∀ x ∈ Set.Icc a b, f x ≤ -m) := by
  rcases le_abs'.mp (hge a ⟨le_rfl, hab⟩) with ha | ha
  · right; intro x hx
    rcases le_abs'.mp (hge x hx) with hx' | hx'
    · exact hx'
    · obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hx.1
        (hf.mono (Set.Icc_subset_Icc_right hx.2))
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (f a) (f x))
      have hcm := hge c ⟨hc_mem.1, hc_mem.2.trans hx.2⟩
      rw [hc_eq, abs_zero] at hcm; linarith
  · left; intro x hx
    rcases le_abs'.mp (hge x hx) with hx' | hx'
    · obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc' hx.1
        (hf.mono (Set.Icc_subset_Icc_right hx.2))
        (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (f x) (f a))
      have hcm := hge c ⟨hc_mem.1, hc_mem.2.trans hx.2⟩
      rw [hc_eq, abs_zero] at hcm; linarith
    · exact hx'

private lemma norm_integral_exp_I_neg_eq {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))‖ =
      ‖∫ x in a..b, Complex.exp (Complex.I * ((-F x : ℝ) : ℂ))‖ := by
  have heq : (∫ x in a..b, Complex.exp (Complex.I * ((-F x : ℝ) : ℂ))) =
      starRingEnd ℂ (∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab, ← integral_conj]
    congr 1; ext x
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; simp [mul_neg]
  rw [heq, Complex.norm_conj]

/-- Subinterval agreement of intrinsic iterated derivatives: when `a ≤ u < v ≤ b` and
`F ∈ C^m([a, b])`, `iteratedDerivWithin j F (Set.Icc u v)` agrees on `[u, v]` with
`iteratedDerivWithin j F (Set.Icc a b)` for all `j ≤ m`. -/
private lemma iteratedDerivWithin_Icc_sub {F : ℝ → ℝ} {m : ℕ} {a b u v : ℝ}
    (hau : a ≤ u) (huv : u < v) (hvb : v ≤ b) (hF : ContDiffOn ℝ m F (Set.Icc a b)) :
    ∀ {j : ℕ}, j ≤ m → ∀ x ∈ Set.Icc u v,
      iteratedDerivWithin j F (Set.Icc u v) x = iteratedDerivWithin j F (Set.Icc a b) x := by
  have hab : a < b := (hau.trans_lt huv).trans_le hvb
  have hud_uv : UniqueDiffOn ℝ (Set.Icc u v) := uniqueDiffOn_Icc huv
  have hud_ab : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
  have hF_uv : ContDiffOn ℝ m F (Set.Icc u v) := hF.mono hsub
  intro j
  induction j with
  | zero => intro _ _ _; simp
  | succ j ih =>
    intro hj
    have heq_j : Set.EqOn (iteratedDerivWithin j F (Set.Icc u v))
        (iteratedDerivWithin j F (Set.Icc a b)) (Set.Icc u v) := ih (Nat.le_of_succ_le hj)
    have heq_Ioo : Set.EqOn (iteratedDerivWithin (j + 1) F (Set.Icc u v))
        (iteratedDerivWithin (j + 1) F (Set.Icc a b)) (Set.Ioo u v) := by
      intro y hy
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
        derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2),
        derivWithin_of_mem_nhds (Icc_mem_nhds (hau.trans_lt hy.1) (hy.2.trans_le hvb))]
      exact (Filter.eventuallyEq_of_mem (Icc_mem_nhds hy.1 hy.2) heq_j).deriv_eq
    exact heq_Ioo.of_subset_closure
      (hF_uv.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hj) hud_uv)
      ((hF.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hj) hud_ab).mono hsub)
      Set.Ioo_subset_Icc_self (closure_Ioo huv.ne).symm.subset

/-! ### First-derivative $C^2$ integration-by-parts oscillatory bounds -/

/-- **First-derivative $C^2$ integration-by-parts oscillatory bound** (complex $C^1$ amplitude):
for $a \le b$, $\xi \ne 0$, $m > 0$, $M_0, M_1, M_2 \ge 0$, $F \in C^2([a, b])$ real-valued with
$|F'(x)| \ge m$ and $|F''(x)| \le M_2$ on $[a, b]$, and $G \in C^1([a, b])$ complex-valued with
$\|G(x)\| \le M_0$ and $\|G'(x)\| \le M_1$ on $[a, b]$,
$\|\int_a^b G(x) e^{i \xi F(x)}\,dx\| \le
  \frac{1}{|\xi|}\left(\frac{2 M_0}{m} + (b - a)\left(\frac{M_1}{m} +
    \frac{M_0 M_2}{m^2}\right)\right)$. -/
theorem norm_integral_mul_exp_I_le_of_c2_ibp
    {F : ℝ → ℝ} {G : ℝ → ℂ} {ξ m M₀ M₁ M₂ a b : ℝ}
    (hab : a ≤ b) (hξ : ξ ≠ 0) (hm : 0 < m)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF : ContDiffOn ℝ 2 F (Set.Icc a b))
    (hF'_ge : ∀ x ∈ Set.Icc a b, m ≤ |derivWithin F (Set.Icc a b) x|)
    (hF''_le : ∀ x ∈ Set.Icc a b, |iteratedDerivWithin 2 F (Set.Icc a b) x| ≤ M₂)
    (hG : ContDiffOn ℝ 1 G (Set.Icc a b))
    (hG₀ : ∀ x ∈ Set.Icc a b, ‖G x‖ ≤ M₀)
    (hG₁ : ∀ x ∈ Set.Icc a b, ‖derivWithin G (Set.Icc a b) x‖ ≤ M₁) :
    ‖∫ x in a..b, G x * Complex.exp (Complex.I * ((ξ * F x : ℝ) : ℂ))‖ ≤
      1 / |ξ| * (2 * M₀ / m + (b - a) * (M₁ / m + M₀ * M₂ / m ^ 2)) := by
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  rcases hab.eq_or_lt with rfl | hab'
  · simp only [intervalIntegral.integral_same, norm_zero, sub_self, zero_mul, add_zero]; positivity
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab'
  let F' : ℝ → ℝ := derivWithin F (Set.Icc a b)
  let F'' : ℝ → ℝ := iteratedDerivWithin 2 F (Set.Icc a b)
  let G' : ℝ → ℂ := derivWithin G (Set.Icc a b)
  have hF'_ne : ∀ x ∈ Set.Icc a b, F' x ≠ 0 := fun x hx h0 ↦ by
    have := hF'_ge x hx; dsimp [F'] at h0; rw [h0, abs_zero] at this; linarith
  have hdenom_ne : ∀ x ∈ Set.Icc a b, (Complex.I * ((ξ * F' x : ℝ) : ℂ)) ≠ 0 :=
    fun x hx ↦ mul_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero hξ (hF'_ne x hx)))
  let u : ℝ → ℂ := fun x ↦ G x * (Complex.I * ((ξ * F' x : ℝ) : ℂ))⁻¹
  let u' : ℝ → ℂ := fun x ↦
    (Complex.I * (ξ : ℂ))⁻¹ *
      (G' x * (F' x : ℂ)⁻¹ - G x * ((F'' x : ℝ) : ℂ) * ((F' x : ℂ) ^ 2)⁻¹)
  let v : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((ξ * F x : ℝ) : ℂ))
  let v' : ℝ → ℂ := fun x ↦ (Complex.I * ((ξ * F' x : ℝ) : ℂ)) * v x
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hF_diff1 : DifferentiableOn ℝ F (Set.Icc a b) := hF.differentiableOn (by norm_num)
  have hF'_diff : DifferentiableOn ℝ F' (Set.Icc a b) := by
    simpa only [F', ← iteratedDerivWithin_one] using
      hF.differentiableOn_iteratedDerivWithin (by norm_num) hud
  have hF'_cont : ContinuousOn F' (Set.Icc a b) := hF'_diff.continuousOn
  have hF''_cont : ContinuousOn F'' (Set.Icc a b) :=
    hF.continuousOn_iteratedDerivWithin (by norm_num) hud
  have hG_diff : DifferentiableOn ℝ G (Set.Icc a b) := hG.differentiableOn one_ne_zero
  have hG_cont : ContinuousOn G (Set.Icc a b) := hG.continuousOn
  have hG'_cont : ContinuousOn G' (Set.Icc a b) := by
    simpa only [G', ← iteratedDerivWithin_one] using hG.continuousOn_iteratedDerivWithin le_rfl hud
  have hv_cont : ContinuousOn v (Set.Icc a b) :=
    continuousOn_exp_I_ofReal (continuousOn_const.mul hF.continuousOn)
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    hG_cont.mul ((continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hF'_cont))).inv₀
      hdenom_ne)
  have hu_deriv_Ioo : ∀ x ∈ Set.Ioo a b, HasDerivAt u (u' x) x := by
    intro x hx
    have hx_Icc : x ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hx
    have hnhds : Set.Icc a b ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdG : HasDerivAt G (G' x) x := (hG_diff x hx_Icc).hasDerivWithinAt.hasDerivAt hnhds
    have hF''_eq : F'' x = derivWithin F' (Set.Icc a b) x := by
      dsimp only [F'', F']
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    have hdF'_w : HasDerivWithinAt F' (F'' x) (Set.Icc a b) x := by
      rw [hF''_eq]; exact (hF'_diff x hx_Icc).hasDerivWithinAt
    have hdF' : HasDerivAt (fun y ↦ (F' y : ℂ)) (F'' x : ℂ) x :=
      (hdF'_w.hasDerivAt hnhds).ofReal_comp
    have hF'c_ne : (F' x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hF'_ne x hx_Icc)
    have hd_prod := (hdG.mul (hdF'.inv hF'c_ne)).const_mul (Complex.I * (ξ : ℂ))⁻¹
    have hu_eq : u = fun y ↦ (Complex.I * (ξ : ℂ))⁻¹ * (G * (fun z ↦ (F' z : ℂ))⁻¹) y := by
      ext y; simp only [u, Pi.mul_apply, Pi.inv_apply, Complex.ofReal_mul, mul_inv]; ring
    rw [hu_eq]
    refine hd_prod.congr_deriv ?_
    simp only [u', Pi.inv_apply, div_eq_mul_inv]; ring
  have hv_deriv_Ioo : ∀ x ∈ Set.Ioo a b, HasDerivAt v (v' x) x := by
    intro x hx
    have hdF : HasDerivAt F (F' x) x :=
      (hF_diff1 x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    simpa only [v, v', mul_comm (v x)] using
      ((hdF.const_mul ξ).ofReal_comp.const_mul Complex.I).cexp
  have hu'_cont : ContinuousOn u' (Set.Icc a b) := by
    have hF'c : ContinuousOn (fun x ↦ (F' x : ℂ)) (Set.Icc a b) :=
      Complex.continuous_ofReal.comp_continuousOn hF'_cont
    have hF'c_ne : ∀ x ∈ Set.Icc a b, (F' x : ℂ) ≠ 0 :=
      fun x hx ↦ Complex.ofReal_ne_zero.mpr (hF'_ne x hx)
    exact continuousOn_const.mul ((hG'_cont.mul (hF'c.inv₀ hF'c_ne)).sub
      ((hG_cont.mul (Complex.continuous_ofReal.comp_continuousOn hF''_cont)).mul
        ((hF'c.pow 2).inv₀ fun x hx ↦ pow_ne_zero 2 (hF'c_ne x hx))))
  have hv'_cont : ContinuousOn v' (Set.Icc a b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul hF'_cont))).mul hv_cont
  have hu'_int : IntervalIntegrable u' volume a b := hu'_cont.intervalIntegrable_of_Icc hab
  have hv'_int : IntervalIntegrable v' volume a b := hv'_cont.intervalIntegrable_of_Icc hab
  have hIoo_eq : Set.Ioo (min a b) (max a b) = Set.Ioo a b := by
    rw [min_eq_left hab, max_eq_right hab]
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right
    (huIcc.symm ▸ hu_cont) (huIcc.symm ▸ hv_cont)
    (fun x hx ↦ (hu_deriv_Ioo x (hIoo_eq ▸ hx)).hasDerivWithinAt)
    (fun x hx ↦ (hv_deriv_Ioo x (hIoo_eq ▸ hx)).hasDerivWithinAt)
    hu'_int hv'_int
  rw [intervalIntegral.integral_add (hu'_int.mul_continuousOn (huIcc.symm ▸ hv_cont))
    (hv'_int.continuousOn_mul (huIcc.symm ▸ hu_cont))] at hibp
  have huv'_eq : Set.EqOn (fun x ↦ G x * v x) (fun x ↦ u x * v' x) (Set.uIcc a b) := by
    rw [huIcc]; intro x hx
    dsimp only [u, v']
    rw [mul_assoc (G x), ← mul_assoc _ _ (v x), inv_mul_cancel₀ (hdenom_ne x hx), one_mul]
  have hident : ∫ x in a..b, G x * v x = u b * v b - u a * v a - ∫ x in a..b, u' x * v x := by
    rw [intervalIntegral.integral_congr huv'_eq, eq_sub_of_add_eq' hibp]
  change ‖∫ x in a..b, G x * v x‖ ≤ _
  rw [hident]
  have hv_norm : ∀ x, ‖v x‖ = 1 := fun x ↦ norm_exp_I_ofReal (ξ * F x)
  have hu_bd : ∀ x ∈ Set.Icc a b, ‖u x * v x‖ ≤ M₀ / (|ξ| * m) := by
    intro x hx
    rw [norm_mul, hv_norm, mul_one]
    simp only [u, norm_mul, norm_inv, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← div_eq_mul_inv]
    exact div_le_div₀ hM₀ (hG₀ x hx) (mul_pos hξ_pos hm)
      (mul_le_mul_of_nonneg_left (hF'_ge x hx) hξ_pos.le)
  have hu'_bd : ∀ x ∈ Set.Icc a b,
      ‖u' x * v x‖ ≤ 1 / |ξ| * (M₁ / m + M₀ * M₂ / m ^ 2) := by
    intro x hx
    rw [norm_mul, hv_norm, mul_one]
    have hsq_ge : m ^ 2 ≤ |F' x| ^ 2 := sq_le_sq' (by linarith [hF'_ge x hx]) (hF'_ge x hx)
    simp only [u', norm_mul, norm_inv, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← one_div]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    exact add_le_add (div_le_div₀ hM₁ (hG₁ x hx) hm (hF'_ge x hx))
      (div_le_div₀ (mul_nonneg hM₀ hM₂)
        (mul_le_mul (hG₀ x hx) (hF''_le x hx) (abs_nonneg _) hM₀) (sq_pos_of_pos hm) hsq_ge)
  have hmid_bd : ‖∫ x in a..b, u' x * v x‖ ≤
      (b - a) * (1 / |ξ| * (M₁ / m + M₀ * M₂ / m ^ 2)) := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 1 / |ξ| * (M₁ / m + M₀ * M₂ / m ^ 2))
      (a := a) (b := b) (f := fun x ↦ u' x * v x) fun x hx ↦ by
        rw [Set.uIoc_of_le hab] at hx; exact hu'_bd x (Set.Ioc_subset_Icc_self hx)
    rwa [abs_of_nonneg (sub_nonneg.mpr hab), mul_comm] at hbd
  calc ‖u b * v b - u a * v a - ∫ x in a..b, u' x * v x‖
      ≤ ‖u b * v b‖ + ‖u a * v a‖ + ‖∫ x in a..b, u' x * v x‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ M₀ / (|ξ| * m) + M₀ / (|ξ| * m) +
          (b - a) * (1 / |ξ| * (M₁ / m + M₀ * M₂ / m ^ 2)) :=
        add_le_add (add_le_add (hu_bd b ⟨hab, le_rfl⟩) (hu_bd a ⟨le_rfl, hab⟩)) hmid_bd
    _ = 1 / |ξ| * (2 * M₀ / m + (b - a) * (M₁ / m + M₀ * M₂ / m ^ 2)) := by
        field_simp [hξ_pos.ne', hm.ne']; ring

/-- **First-derivative $C^2$ integration-by-parts oscillatory bound** (real $C^1$ amplitude):
for $a \le b$, $\xi \ne 0$, $m > 0$, $M_0, M_1, M_2 \ge 0$, $F \in C^2([a, b])$ with
$|F'(x)| \ge m$ and $|F''(x)| \le M_2$ on $[a, b]$, and $G \in C^1([a, b])$ real-valued with
$|G(x)| \le M_0$ and $|G'(x)| \le M_1$ on $[a, b]$,
$\|\int_a^b G(x) e^{i \xi F(x)}\,dx\| \le
  \frac{1}{|\xi|}\left(\frac{2 M_0}{m} + (b - a)\left(\frac{M_1}{m} +
    \frac{M_0 M_2}{m^2}\right)\right)$. -/
theorem norm_integral_real_mul_exp_I_le_of_c2_ibp
    {F G : ℝ → ℝ} {ξ m M₀ M₁ M₂ a b : ℝ}
    (hab : a ≤ b) (hξ : ξ ≠ 0) (hm : 0 < m)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF : ContDiffOn ℝ 2 F (Set.Icc a b))
    (hF'_ge : ∀ x ∈ Set.Icc a b, m ≤ |derivWithin F (Set.Icc a b) x|)
    (hF''_le : ∀ x ∈ Set.Icc a b, |iteratedDerivWithin 2 F (Set.Icc a b) x| ≤ M₂)
    (hG : ContDiffOn ℝ 1 G (Set.Icc a b))
    (hG₀ : ∀ x ∈ Set.Icc a b, |G x| ≤ M₀)
    (hG₁ : ∀ x ∈ Set.Icc a b, |derivWithin G (Set.Icc a b) x| ≤ M₁) :
    ‖∫ x in a..b, (G x : ℂ) * Complex.exp (Complex.I * ((ξ * F x : ℝ) : ℂ))‖ ≤
      1 / |ξ| * (2 * M₀ / m + (b - a) * (M₁ / m + M₀ * M₂ / m ^ 2)) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp only [intervalIntegral.integral_same, norm_zero, sub_self, zero_mul, add_zero]; positivity
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab'
  have hG_diff : DifferentiableOn ℝ G (Set.Icc a b) := hG.differentiableOn one_ne_zero
  refine norm_integral_mul_exp_I_le_of_c2_ibp hab hξ hm hM₀ hM₁ hM₂ hF hF'_ge hF''_le
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hG)
    (fun x hx ↦ by simpa only [Complex.norm_real, Real.norm_eq_abs] using hG₀ x hx) fun x hx ↦ ?_
  have hd : HasDerivWithinAt (fun y ↦ (G y : ℂ)) ((derivWithin G (Set.Icc a b) x : ℝ) : ℂ)
      (Set.Icc a b) x := (hG_diff x hx).hasDerivWithinAt.ofReal_comp
  rw [hd.derivWithin (hud x hx), Complex.norm_real, Real.norm_eq_abs]
  exact hG₁ x hx

/-! ### Pure-phase $k$-th derivative Van der Corput bounds -/

private lemma norm_integral_exp_I_le_of_iteratedDerivWithin_two_ge
    {F : ℝ → ℝ} {μ a b : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hF : ContDiffOn ℝ (2 : ℕ) F (Set.Icc a b))
    (hF2 : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDerivWithin 2 F (Set.Icc a b) x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      vanDerCorputConst 2 * μ ^ (-((2 : ℕ) : ℝ)⁻¹) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp only [intervalIntegral.integral_same, norm_zero]
    exact vanDerCorput_bound_nonneg 2 hμ.le
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab'
  have hF2_cont : ContinuousOn (iteratedDerivWithin 2 F (Set.Icc a b)) (Set.Icc a b) :=
    hF.continuousOn_iteratedDerivWithin le_rfl hud
  have hsign := const_sign_of_abs_ge_Icc hab hμ hF2_cont hF2
  have hF_diff1 : DifferentiableOn ℝ F (Set.Icc a b) := hF.differentiableOn (by norm_num)
  have hF'_diff : DifferentiableOn ℝ (iteratedDerivWithin 1 F (Set.Icc a b)) (Set.Icc a b) :=
    hF.differentiableOn_iteratedDerivWithin (by norm_num) hud
  have htarget_eq : 4 * Real.sqrt 2 / Real.sqrt μ =
      vanDerCorputConst 2 * μ ^ (-((2 : ℕ) : ℝ)⁻¹) := by
    rw [vanDerCorputConst_two, Real.rpow_neg hμ.le, Real.sqrt_eq_rpow μ, div_eq_mul_inv]
    norm_num
  rw [← htarget_eq]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ := min (ε / 2) ((b - a) / 3)
  have hη_pos : 0 < η := lt_min (half_pos hε) (div_pos (sub_pos.mpr hab') (by norm_num))
  have hη_le_ε : 2 * η ≤ ε := by linarith [min_le_left (ε / 2) ((b - a) / 3)]
  have hη_le_ba : η ≤ (b - a) / 3 := min_le_right _ _
  have haa' : a ≤ a + η := by linarith
  have ha'b' : a + η ≤ b - η := by linarith
  have hb'b : b - η ≤ b := by linarith
  have hmid : ‖∫ x in (a + η)..(b - η), Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      4 * Real.sqrt 2 / Real.sqrt μ := by
    refine norm_integral_exp_I_le_of_deriv2_ge
      (F' := iteratedDerivWithin 1 F (Set.Icc a b))
      (F'' := iteratedDerivWithin 2 F (Set.Icc a b))
      ha'b' hμ (fun x hx ↦ ?_) (fun x hx ↦ ?_) ?_
    · have hx_Ioo : x ∈ Set.Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hd := (hF_diff1 x (Set.Ioo_subset_Icc_self hx_Ioo)).hasDerivWithinAt
      rw [← iteratedDerivWithin_one] at hd
      exact hd.hasDerivAt (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)
    · have hx_Ioo : x ∈ Set.Ioo a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hd := (hF'_diff x (Set.Ioo_subset_Icc_self hx_Ioo)).hasDerivWithinAt
      rw [← iteratedDerivWithin_succ] at hd
      exact hd.hasDerivAt (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)
    · exact hsign.imp
        (fun h x hx ↦ h x ⟨haa'.trans hx.1, hx.2.trans hb'b⟩)
        (fun h x hx ↦ h x ⟨haa'.trans hx.1, hx.2.trans hb'b⟩)
  calc ‖∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))‖
      ≤ ‖∫ x in a..(a + η), Complex.exp (Complex.I * (F x : ℂ))‖ +
          ‖∫ x in (a + η)..(b - η), Complex.exp (Complex.I * (F x : ℂ))‖ +
          ‖∫ x in (b - η)..b, Complex.exp (Complex.I * (F x : ℂ))‖ :=
        norm_integral_exp_I_le_sum_three hF.continuousOn haa' ha'b' hb'b
    _ ≤ ((a + η) - a) + 4 * Real.sqrt 2 / Real.sqrt μ + (b - (b - η)) :=
        add_le_add (add_le_add (norm_integral_exp_I_le_sub haa') hmid)
          (norm_integral_exp_I_le_sub hb'b)
    _ ≤ 4 * Real.sqrt 2 / Real.sqrt μ + ε := by linarith

private lemma rpow_mul_rpow_step {k : ℕ} (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ) :
    (μ * μ ^ (-(((k + 1 : ℕ) : ℝ)⁻¹))) ^ (-((k : ℕ) : ℝ)⁻¹) =
      μ ^ (-(((k + 1 : ℕ) : ℝ)⁻¹)) := by
  have hk_ne : ((k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  nth_rw 1 [← Real.rpow_one μ]
  rw [← Real.rpow_add hμ, ← Real.rpow_mul hμ.le]
  congr 1
  push_cast at hk1_ne ⊢
  field_simp [hk_ne, hk1_ne]; ring

private lemma norm_integral_exp_I_le_of_iteratedDerivWithin_succ_pos
    {k : ℕ} (hk : 2 ≤ k)
    (ih : ∀ {G : ℝ → ℝ} {μ' u v : ℝ}, u ≤ v → 0 < μ' →
      ContDiffOn ℝ (k : ℕ) G (Set.Icc u v) →
      (∀ x ∈ Set.Icc u v, μ' ≤ |iteratedDerivWithin k G (Set.Icc u v) x|) →
      ‖∫ x in u..v, Complex.exp (Complex.I * (G x : ℂ))‖ ≤
        vanDerCorputConst k * μ' ^ (-((k : ℕ) : ℝ)⁻¹))
    {F : ℝ → ℝ} {μ a b : ℝ} (hab : a < b) (hμ : 0 < μ)
    (hF : ContDiffOn ℝ (k + 1 : ℕ) F (Set.Icc a b))
    (hFk1 : ∀ x ∈ Set.Icc a b, μ ≤ iteratedDerivWithin (k + 1) F (Set.Icc a b) x) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      vanDerCorputConst (k + 1) * μ ^ (-(((k + 1 : ℕ) : ℝ)⁻¹)) := by
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  obtain ⟨hF_k, hg_c1⟩ :=
    (contDiffOn_nat_succ_iff_contDiffOn_one_iteratedDerivWithin hud).mp hF
  let g : ℝ → ℝ := iteratedDerivWithin k F (Set.Icc a b)
  let g' : ℝ → ℝ := iteratedDerivWithin (k + 1) F (Set.Icc a b)
  have hg_cont : ContinuousOn g (Set.Icc a b) := hg_c1.continuousOn
  have hg_diff : DifferentiableOn ℝ g (Set.Icc a b) :=
    hF.differentiableOn_iteratedDerivWithin (by norm_cast; omega) hud
  have hg_mvt : ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      μ * (y - x) ≤ g y - g x := by
    intro x y hx hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · have hd_Ioo : ∀ z ∈ Set.Ioo x y, HasDerivAt g (g' z) z := by
        intro z hz
        have hz_Ioo : z ∈ Set.Ioo a b := ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
        have hd := (hg_diff z (Set.Ioo_subset_Icc_self hz_Ioo)).hasDerivWithinAt
        rw [← iteratedDerivWithin_succ] at hd
        exact hd.hasDerivAt (Icc_mem_nhds hz_Ioo.1 hz_Ioo.2)
      obtain ⟨z, hz_mem, hz_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
        (hg_cont.mono (Set.Icc_subset_Icc hx.1 hy.2)) hd_Ioo
      have hslope : g' z * (y - x) = g y - g x := by
        rw [hz_eq]; exact div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'
      nlinarith [hFk1 z ⟨hx.1.trans hz_mem.1.le, hz_mem.2.le.trans hy.2⟩, sub_pos.mpr hlt]
  obtain ⟨c, hc_mem, hc_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hab.le) hg_cont.abs
  let δ : ℝ := μ ^ (-(((k + 1 : ℕ) : ℝ)⁻¹))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hμ _
  have hm_pos : 0 < μ * δ := mul_pos hμ hδ_pos
  have hrpow_eq : (μ * δ) ^ (-((k : ℕ) : ℝ)⁻¹) = δ := rpow_mul_rpow_step (by omega) hμ
  have hrec : vanDerCorputConst (k + 1) = 2 * vanDerCorputConst k + 4 :=
    vanDerCorputConst_succ_of_two_le hk
  have hCk_nn : 0 ≤ vanDerCorputConst k := vanDerCorputConst_nonneg k
  rcases le_or_gt (μ * δ) |g c| with hbig | hsmall
  · calc ‖∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))‖
        ≤ vanDerCorputConst k * (μ * δ) ^ (-((k : ℕ) : ℝ)⁻¹) :=
          ih hab.le hm_pos hF_k fun x hx ↦ hbig.trans (hc_min hx)
      _ = vanDerCorputConst k * δ := by rw [hrpow_eq]
      _ ≤ vanDerCorputConst (k + 1) * δ := by rw [hrec]; nlinarith
  · obtain ⟨hgc_gt, hgc_lt⟩ := abs_lt.mp hsmall
    let u : ℝ := max a (c - 2 * δ)
    let v : ℝ := min b (c + 2 * δ)
    have hau : a ≤ u := le_max_left _ _
    have huc : u ≤ c := max_le hc_mem.1 (by linarith)
    have hcv : c ≤ v := le_min hc_mem.2 (by linarith)
    have hvb : v ≤ b := min_le_left _ _
    have huv : u ≤ v := huc.trans hcv
    have hvu_le : v - u ≤ 4 * δ := by
      linarith [le_max_right a (c - 2 * δ), min_le_right b (c + 2 * δ)]
    have hleft : ‖∫ x in a..u, Complex.exp (Complex.I * (F x : ℂ))‖ ≤
        vanDerCorputConst k * δ := by
      rcases hau.eq_or_lt with hu_eq | hau_lt
      · rw [← hu_eq, intervalIntegral.integral_same, norm_zero]; positivity
      · have hu_val : u = c - 2 * δ := by
          rcases max_choice a (c - 2 * δ) with h | h
          · exact (lt_irrefl a (hau_lt.trans_eq h)).elim
          · exact h
        have hsub_au : Set.Icc a u ⊆ Set.Icc a b := Set.Icc_subset_Icc_right (huv.trans hvb)
        have hge_au : ∀ x ∈ Set.Icc a u,
            μ * δ ≤ |iteratedDerivWithin k F (Set.Icc a u) x| := by
          intro x hx
          rw [iteratedDerivWithin_Icc_sub le_rfl hau_lt (huv.trans hvb) hF_k le_rfl x hx]
          have hmvt := hg_mvt (hsub_au hx) hc_mem (hx.2.trans huc)
          have hcx : 2 * δ ≤ c - x := by linarith [hx.2, hu_val]
          exact le_abs'.mpr (Or.inl (by nlinarith))
        exact (ih hau hm_pos (hF_k.mono hsub_au) hge_au).trans_eq (by rw [hrpow_eq])
    have hmid : ‖∫ x in u..v, Complex.exp (Complex.I * (F x : ℂ))‖ ≤ 4 * δ :=
      (norm_integral_exp_I_le_sub huv).trans hvu_le
    have hright : ‖∫ x in v..b, Complex.exp (Complex.I * (F x : ℂ))‖ ≤
        vanDerCorputConst k * δ := by
      rcases hvb.eq_or_lt with hv_eq | hvb_lt
      · rw [hv_eq, intervalIntegral.integral_same, norm_zero]; positivity
      · have hv_val : v = c + 2 * δ := by
          rcases min_choice b (c + 2 * δ) with h | h
          · exact (lt_irrefl b (h.symm.trans_lt hvb_lt)).elim
          · exact h
        have hsub_vb : Set.Icc v b ⊆ Set.Icc a b := Set.Icc_subset_Icc_left (hau.trans huv)
        have hge_vb : ∀ x ∈ Set.Icc v b,
            μ * δ ≤ |iteratedDerivWithin k F (Set.Icc v b) x| := by
          intro x hx
          rw [iteratedDerivWithin_Icc_sub (hau.trans huv) hvb_lt le_rfl hF_k le_rfl x hx]
          have hmvt := hg_mvt hc_mem (hsub_vb hx) (hcv.trans hx.1)
          have hxc : 2 * δ ≤ x - c := by linarith [hx.1, hv_val]
          exact le_abs'.mpr (Or.inr (by nlinarith))
        exact (ih hvb hm_pos (hF_k.mono hsub_vb) hge_vb).trans_eq (by rw [hrpow_eq])
    rw [hrec]
    calc ‖∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))‖
        ≤ ‖∫ x in a..u, Complex.exp (Complex.I * (F x : ℂ))‖ +
            ‖∫ x in u..v, Complex.exp (Complex.I * (F x : ℂ))‖ +
            ‖∫ x in v..b, Complex.exp (Complex.I * (F x : ℂ))‖ :=
          norm_integral_exp_I_le_sum_three hF.continuousOn hau huv hvb
      _ ≤ vanDerCorputConst k * δ + 4 * δ + vanDerCorputConst k * δ :=
          add_le_add (add_le_add hleft hmid) hright
      _ = (2 * vanDerCorputConst k + 4) * δ := by ring

/-- **Pure-phase $k$-th derivative Van der Corput bound** (intrinsic `iteratedDerivWithin` form):
for every integer $k \ge 2$, $a \le b$, $\mu > 0$, and $F \in C^k([a, b])$ satisfying
$|F^{(k)}(x)| \ge \mu$ for all $x \in [a, b]$,
$\|\int_a^b e^{i F(x)}\,dx\| \le C_k \mu^{-1/k}$. -/
theorem norm_integral_exp_I_le_of_iteratedDerivWithin_ge
    {F : ℝ → ℝ} {k : ℕ} {μ a b : ℝ}
    (hk : 2 ≤ k) (hab : a ≤ b) (hμ : 0 < μ)
    (hF : ContDiffOn ℝ k F (Set.Icc a b))
    (hFk : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDerivWithin k F (Set.Icc a b) x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      vanDerCorputConst k * μ ^ (-((k : ℕ) : ℝ)⁻¹) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m generalizing F μ a b with
  | zero => exact norm_integral_exp_I_le_of_iteratedDerivWithin_two_ge hab hμ hF hFk
  | succ m ih =>
    rcases hab.eq_or_lt with rfl | hab'
    · simp only [intervalIntegral.integral_same, norm_zero]
      exact vanDerCorput_bound_nonneg _ hμ.le
    have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab'
    have hm2 : 2 ≤ m + 2 := by omega
    have hstep_eq : m + 1 + 2 = (m + 2) + 1 := by omega
    rw [hstep_eq] at hF hFk ⊢
    have hFk_cont : ContinuousOn (iteratedDerivWithin ((m + 2) + 1) F (Set.Icc a b))
        (Set.Icc a b) := hF.continuousOn_iteratedDerivWithin le_rfl hud
    rcases const_sign_of_abs_ge_Icc hab hμ hFk_cont hFk with hpos | hneg
    · exact norm_integral_exp_I_le_of_iteratedDerivWithin_succ_pos hm2
        (fun huv hμ' hG hGk ↦ ih huv hμ' hG hGk) hab' hμ hF hpos
    · rw [norm_integral_exp_I_neg_eq hab]
      refine norm_integral_exp_I_le_of_iteratedDerivWithin_succ_pos
        (F := fun x ↦ -F x) hm2
        (fun huv hμ' hG hGk ↦ ih huv hμ' hG hGk) hab' hμ hF.neg fun x hx ↦ ?_
      rw [iteratedDerivWithin_fun_neg]
      exact le_neg.mp (hneg x hx)

/-- **Pure-phase $k$-th derivative Van der Corput bound with frequency parameter**
(intrinsic `iteratedDerivWithin` form): for every integer $k \ge 2$, $a \le b$, $\xi \ne 0$,
$\mu > 0$, and $F \in C^k([a, b])$ satisfying $|F^{(k)}(x)| \ge \mu$ for all $x \in [a, b]$,
$\|\int_a^b e^{i \xi F(x)}\,dx\| \le C_k (|\xi| \mu)^{-1/k}$. -/
theorem norm_integral_exp_I_mul_le_of_iteratedDerivWithin_ge
    {F : ℝ → ℝ} {k : ℕ} {ξ μ a b : ℝ}
    (hk : 2 ≤ k) (hab : a ≤ b) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hF : ContDiffOn ℝ k F (Set.Icc a b))
    (hFk : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDerivWithin k F (Set.Icc a b) x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((ξ * F x : ℝ) : ℂ))‖ ≤
      vanDerCorputConst k * (|ξ| * μ) ^ (-((k : ℕ) : ℝ)⁻¹) := by
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  refine norm_integral_exp_I_le_of_iteratedDerivWithin_ge (F := fun x ↦ ξ * F x)
    hk hab (mul_pos hξ_pos hμ) (hF.const_smul ξ) fun x hx ↦ ?_
  rw [iteratedDerivWithin_const_mul_field, abs_mul]
  exact mul_le_mul_of_nonneg_left (hFk x hx) hξ_pos.le

/-- **Pure-phase $k$-th derivative Van der Corput bound with frequency parameter**
(ambient `iteratedDeriv` form): for every integer $k \ge 2$, $a \le b$, $\xi \ne 0$, $\mu > 0$, and
$F : \mathbb{R} \to \mathbb{R}$ that is $C^k$ at every point of $[a, b]$ with
$|F^{(k)}(x)| \ge \mu$ on $[a, b]$,
$\|\int_a^b e^{i \xi F(x)}\,dx\| \le C_k (|\xi| \mu)^{-1/k}$. -/
theorem norm_integral_exp_I_mul_le_of_iteratedDeriv_ge
    {F : ℝ → ℝ} {k : ℕ} {ξ μ a b : ℝ}
    (hk : 2 ≤ k) (hab : a ≤ b) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hF : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ k F x)
    (hFk : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDeriv k F x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((ξ * F x : ℝ) : ℂ))‖ ≤
      vanDerCorputConst k * (|ξ| * μ) ^ (-((k : ℕ) : ℝ)⁻¹) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp only [intervalIntegral.integral_same, norm_zero]
    exact vanDerCorput_bound_nonneg k (mul_nonneg (abs_nonneg ξ) hμ.le)
  have hud : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab'
  refine norm_integral_exp_I_mul_le_of_iteratedDerivWithin_ge hk hab hξ hμ
    (fun x hx ↦ (hF x hx).contDiffWithinAt) fun x hx ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv hud (hF x hx) hx]
  exact hFk x hx

/-! ### Monotone-weight and $C^1$-amplitude $k$-th derivative Van der Corput bounds -/

private lemma norm_integral_exp_I_mul_subinterval_le
    {F : ℝ → ℝ} {k : ℕ} {ξ μ a b u v : ℝ}
    (hk : 2 ≤ k) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hF : ContDiffOn ℝ k F (Set.Icc a b))
    (hFk : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDerivWithin k F (Set.Icc a b) x|) :
    ‖∫ t in u..v, Complex.exp (Complex.I * ((ξ * F t : ℝ) : ℂ))‖ ≤
      vanDerCorputConst k * (|ξ| * μ) ^ (-((k : ℕ) : ℝ)⁻¹) := by
  rcases huv.eq_or_lt with rfl | huv_lt
  · simp only [intervalIntegral.integral_same, norm_zero]
    exact vanDerCorput_bound_nonneg k (mul_nonneg (abs_nonneg ξ) hμ.le)
  · have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hau hvb
    refine norm_integral_exp_I_mul_le_of_iteratedDerivWithin_ge hk huv hξ hμ
      (hF.mono hsub) fun x hx ↦ ?_
    rw [iteratedDerivWithin_Icc_sub hau huv_lt hvb hF le_rfl x hx]
    exact hFk x (hsub hx)

/-- **Monotone-weight $k$-th derivative Van der Corput bound with frequency parameter**:
for $k \ge 2$, $a \le b$, $\xi \ne 0$, $\mu > 0$, $M \ge 0$, $F \in C^k([a, b])$ satisfying
$|F^{(k)}(x)| \ge \mu$ on $[a, b]$, and $G : \mathbb{R} \to \mathbb{R}$ nonnegative, bounded above
by $M$, and monotone or antitone on $[a, b]$,
$\|\int_a^b G(x) e^{i \xi F(x)}\,dx\| \le C_k M (|\xi| \mu)^{-1/k}$. -/
theorem norm_integral_mul_exp_I_mul_le_of_iteratedDerivWithin_ge
    {F G : ℝ → ℝ} {k : ℕ} {ξ μ M a b : ℝ}
    (hk : 2 ≤ k) (hab : a ≤ b) (hξ : ξ ≠ 0) (hμ : 0 < μ) (hM : 0 ≤ M)
    (hF : ContDiffOn ℝ k F (Set.Icc a b))
    (hFk : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDerivWithin k F (Set.Icc a b) x|)
    (hG_nn : ∀ x ∈ Set.Icc a b, 0 ≤ G x)
    (hG_le : ∀ x ∈ Set.Icc a b, G x ≤ M)
    (hG_mono : MonotoneOn G (Set.Icc a b) ∨ AntitoneOn G (Set.Icc a b)) :
    ‖∫ x in a..b, (G x : ℂ) * Complex.exp (Complex.I * ((ξ * F x : ℝ) : ℂ))‖ ≤
      vanDerCorputConst k * M * (|ξ| * μ) ^ (-((k : ℕ) : ℝ)⁻¹) := by
  let B : ℝ := vanDerCorputConst k * (|ξ| * μ) ^ (-((k : ℕ) : ℝ)⁻¹)
  have hB_nn : 0 ≤ B := vanDerCorput_bound_nonneg k (mul_nonneg (abs_nonneg ξ) hμ.le)
  have hbound := norm_integral_mul_exp_I_le_of_bound_monotoneOn (F := fun x ↦ ξ * F x)
    hab hB_nn hM (continuousOn_const.mul hF.continuousOn)
    (fun x hx ↦ norm_integral_exp_I_mul_subinterval_le hk le_rfl hx.1 hx.2 hξ hμ hF hFk)
    (fun x hx ↦ norm_integral_exp_I_mul_subinterval_le hk hx.1 hx.2 le_rfl hξ hμ hF hFk)
    hG_nn hG_le hG_mono
  exact hbound.trans_eq (by dsimp only [B]; ring)

/-- **Monotone-weight $k$-th derivative Van der Corput bound** (unit frequency):
for $k \ge 2$, $a \le b$, $\mu > 0$, $M \ge 0$, $F \in C^k([a, b])$ satisfying
$|F^{(k)}(x)| \ge \mu$ on $[a, b]$, and $G : \mathbb{R} \to \mathbb{R}$ nonnegative, bounded above
by $M$, and monotone or antitone on $[a, b]$,
$\|\int_a^b G(x) e^{i F(x)}\,dx\| \le C_k M \mu^{-1/k}$. -/
theorem norm_integral_mul_exp_I_le_of_iteratedDerivWithin_ge
    {F G : ℝ → ℝ} {k : ℕ} {μ M a b : ℝ}
    (hk : 2 ≤ k) (hab : a ≤ b) (hμ : 0 < μ) (hM : 0 ≤ M)
    (hF : ContDiffOn ℝ k F (Set.Icc a b))
    (hFk : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDerivWithin k F (Set.Icc a b) x|)
    (hG_nn : ∀ x ∈ Set.Icc a b, 0 ≤ G x)
    (hG_le : ∀ x ∈ Set.Icc a b, G x ≤ M)
    (hG_mono : MonotoneOn G (Set.Icc a b) ∨ AntitoneOn G (Set.Icc a b)) :
    ‖∫ x in a..b, (G x : ℂ) * Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      vanDerCorputConst k * M * μ ^ (-((k : ℕ) : ℝ)⁻¹) := by
  simpa only [one_mul, abs_one] using
    norm_integral_mul_exp_I_mul_le_of_iteratedDerivWithin_ge (ξ := 1)
      hk hab one_ne_zero hμ hM hF hFk hG_nn hG_le hG_mono

/-- **$C^1$-amplitude $k$-th derivative Van der Corput bound**: for $k \ge 2$, $a \le b$,
$\xi \ne 0$, $\mu > 0$, $F \in C^k([a, b])$ satisfying $|F^{(k)}(x)| \ge \mu$ on $[a, b]$, and
$\psi : \mathbb{R} \to \mathbb{C}$ differentiable on $[a, b]$ with continuous derivative $\psi'$,
$\|\int_a^b \psi(x) e^{i \xi F(x)}\,dx\| \le
  C_k (|\xi| \mu)^{-1/k} (\|\psi(b)\| + \int_a^b \|\psi'(x)\|\,dx)$. -/
theorem norm_integral_mul_exp_I_mul_le_of_iteratedDerivWithin_ge_c1
    {F : ℝ → ℝ} {ψ ψ' : ℝ → ℂ} {k : ℕ} {ξ μ a b : ℝ}
    (hk : 2 ≤ k) (hab : a ≤ b) (hξ : ξ ≠ 0) (hμ : 0 < μ)
    (hF : ContDiffOn ℝ k F (Set.Icc a b))
    (hFk : ∀ x ∈ Set.Icc a b, μ ≤ |iteratedDerivWithin k F (Set.Icc a b) x|)
    (hψ : ∀ x ∈ Set.Icc a b, HasDerivAt ψ (ψ' x) x)
    (hψ'_cont : ContinuousOn ψ' (Set.Icc a b)) :
    ‖∫ x in a..b, ψ x * Complex.exp (Complex.I * ((ξ * F x : ℝ) : ℂ))‖ ≤
      vanDerCorputConst k * (|ξ| * μ) ^ (-((k : ℕ) : ℝ)⁻¹) *
        (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * ((ξ * F x : ℝ) : ℂ))
  let H : ℝ → ℂ := fun x ↦ ∫ t in a..x, e t
  let B : ℝ := vanDerCorputConst k * (|ξ| * μ) ^ (-((k : ℕ) : ℝ)⁻¹)
  have he_cont : ContinuousOn e (Set.Icc a b) :=
    continuousOn_exp_I_ofReal (continuousOn_const.mul hF.continuousOn)
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hH_deriv : ∀ x ∈ Set.uIcc a b, HasDerivWithinAt H (e x) (Set.uIcc a b) x := by
    rw [huIcc]; intro x hx
    have he_int_ax : IntervalIntegrable e volume a x :=
      (he_cont.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
    have : Fact (x ∈ Set.Icc a b) := ⟨hx⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right he_int_ax
      (he_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (he_cont x hx)
  have hψ_deriv : ∀ x ∈ Set.uIcc a b, HasDerivWithinAt ψ (ψ' x) (Set.uIcc a b) x := by
    rw [huIcc]; exact fun x hx ↦ (hψ x hx).hasDerivWithinAt
  have he_int : IntervalIntegrable e volume a b := he_cont.intervalIntegrable_of_Icc hab
  have hψ'_int : IntervalIntegrable ψ' volume a b := hψ'_cont.intervalIntegrable_of_Icc hab
  have hH_bd : ∀ x ∈ Set.Icc a b, ‖H x‖ ≤ B := fun x hx ↦
    norm_integral_exp_I_mul_subinterval_le hk le_rfl hx.1 hx.2 hξ hμ hF hFk
  have htot := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDeriv_right
    (fun x hx ↦ (hH_deriv x hx).continuousWithinAt)
    (fun x hx ↦ (hψ_deriv x hx).continuousWithinAt)
    (fun x hx ↦ ((hH_deriv x (Set.mem_Icc_of_Ioo hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    (fun x hx ↦ ((hψ_deriv x (Set.mem_Icc_of_Ioo hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    he_int hψ'_int
  rw [intervalIntegral.integral_add
    (he_int.mul_continuousOn fun x hx ↦ (hψ_deriv x hx).continuousWithinAt)
    (hψ'_int.continuousOn_mul fun x hx ↦ (hH_deriv x hx).continuousWithinAt)] at htot
  have hident : ∫ x in a..b, ψ x * e x = H b * ψ b - ∫ x in a..b, H x * ψ' x := by
    rw [intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _, eq_sub_of_add_eq htot,
      show H a = 0 from intervalIntegral.integral_same, zero_mul, sub_zero]
  change ‖∫ x in a..b, ψ x * e x‖ ≤ B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖)
  rw [hident]
  calc ‖H b * ψ b - ∫ x in a..b, H x * ψ' x‖
      ≤ ‖H b * ψ b‖ + ‖∫ x in a..b, H x * ψ' x‖ := norm_sub_le _ _
    _ ≤ B * ‖ψ b‖ + ∫ x in a..b, B * ‖ψ' x‖ := by
        gcongr
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hH_bd b ⟨hab, le_rfl⟩) (norm_nonneg _)
        · refine intervalIntegral.norm_integral_le_of_norm_le hab
            (Filter.Eventually.of_forall fun x hx ↦ ?_) (hψ'_int.norm.const_mul B)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hH_bd x (Set.Ioc_subset_Icc_self hx)) (norm_nonneg _)
    _ = B * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖) := by
        rw [intervalIntegral.integral_const_mul, mul_add]

/-! ### Cubic-phase monotone-weight witness and constant-phase sharpness -/

private lemma iteratedDeriv_three_cube (x : ℝ) :
    iteratedDeriv 3 (fun t : ℝ ↦ t ^ 3) x = 6 := by
  have h1 : deriv (fun t : ℝ ↦ t ^ 3) = fun t : ℝ ↦ 3 * t ^ 2 := by ext t; simp
  have h2 : deriv (fun t : ℝ ↦ 3 * t ^ 2) = fun t : ℝ ↦ 6 * t := by
    ext t
    rw [((hasDerivAt_pow 2 t).const_mul 3).deriv]; ring
  have h3 : deriv (fun t : ℝ ↦ 6 * t) x = 6 := by
    rw [((hasDerivAt_id' x).const_mul (6 : ℝ)).deriv, mul_one]
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3]

/-- **Cubic-phase monotone-weight witness**: for the cubic phase $F(x) = x^3$ ($k = 3$,
$F'''(x) = 6$) and the decreasing weight $G(x) = (1 + x)^{-1}$ on $[0, 1]$, every $\xi \ne 0$
satisfies
$\|\int_0^1 (1 + x)^{-1} e^{i \xi x^3}\,dx\| \le (8\sqrt{2} + 4) (6 |\xi|)^{-1/3}$. -/
theorem norm_integral_inv_one_add_mul_exp_I_cube_le {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ x in (0 : ℝ)..1,
        ((1 / (1 + x) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ξ * x ^ 3 : ℝ) : ℂ))‖ ≤
      (8 * Real.sqrt 2 + 4) * (6 * |ξ|) ^ (-(1 / 3 : ℝ)) := by
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hcd : ContDiff ℝ (3 : ℕ) (fun x : ℝ ↦ x ^ 3) := contDiff_id.pow 3
  have h := norm_integral_mul_exp_I_mul_le_of_iteratedDerivWithin_ge
    (F := fun x : ℝ ↦ x ^ 3) (G := fun x : ℝ ↦ 1 / (1 + x))
    (k := 3) (ξ := ξ) (μ := 6) (M := 1) (a := 0) (b := 1)
    (by omega) zero_le_one hξ (by norm_num) zero_le_one
    hcd.contDiffOn
    (fun x hx ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hud hcd.contDiffAt hx, iteratedDeriv_three_cube]
      norm_num)
    (fun x hx ↦ div_nonneg zero_le_one (by linarith [hx.1]))
    (fun x hx ↦ (div_le_one (by linarith [hx.1])).mpr (by linarith [hx.1]))
    (Or.inr fun x hx y _ hxy ↦ one_div_le_one_div_of_le (by linarith [hx.1]) (by linarith))
  refine h.trans_eq ?_
  have hC3 : vanDerCorputConst 3 = 8 * Real.sqrt 2 + 4 := by
    change 2 * (4 * Real.sqrt 2) + 4 = 8 * Real.sqrt 2 + 4; ring
  rw [hC3, mul_one, mul_comm |ξ| 6]
  norm_num

/-- **Quantitative $O(|\xi|^{-1/3})$ cubic-phase decay**: on $[0, 1]$ with $F(x) = x^3$ and
$G(x) = (1 + x)^{-1}$, every $\xi \ne 0$ satisfies
$\|\int_0^1 (1 + x)^{-1} e^{i \xi x^3}\,dx\| \le
  ((8\sqrt{2} + 4) \cdot 6^{-1/3}) |\xi|^{-1/3}$. -/
theorem norm_integral_inv_one_add_mul_exp_I_cube_le_rpow {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ x in (0 : ℝ)..1,
        ((1 / (1 + x) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ξ * x ^ 3 : ℝ) : ℂ))‖ ≤
      (8 * Real.sqrt 2 + 4) * (6 : ℝ) ^ (-(1 / 3 : ℝ)) * |ξ| ^ (-(1 / 3 : ℝ)) := by
  refine (norm_integral_inv_one_add_mul_exp_I_cube_le hξ).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (abs_nonneg ξ), mul_assoc]

/-- **High-frequency vanishing of the weighted cubic oscillatory integral**:
$\int_0^1 (1 + x)^{-1} e^{i \xi x^3}\,dx \to 0$ as $\xi \to +\infty$. -/
theorem tendsto_integral_inv_one_add_mul_exp_I_cube_atTop :
    Filter.Tendsto
      (fun ξ : ℝ ↦ ∫ x in (0 : ℝ)..1,
        ((1 / (1 + x) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ξ * x ^ 3 : ℝ) : ℂ)))
      Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C : ℝ := (8 * Real.sqrt 2 + 4) * (6 : ℝ) ^ (-(1 / 3 : ℝ))
  have htend : Filter.Tendsto (fun ξ : ℝ ↦ C * ξ ^ (-(1 / 3 : ℝ))) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).const_mul C
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ξ hξ
  simpa only [C, abs_of_pos hξ] using norm_integral_inv_one_add_mul_exp_I_cube_le_rpow hξ.ne'

/-- **Constant-phase sharpness witness**: for any constant phase $F(x) = c$, any frequency
$\xi \in \mathbb{R}$, and any interval length $L \ge 0$,
$\|\int_0^L e^{i \xi c}\,dx\| = L$. -/
theorem norm_integral_exp_I_freq_const_eq (c ξ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ‖∫ _ in (0 : ℝ)..L, Complex.exp (Complex.I * ((ξ * c : ℝ) : ℂ))‖ = L := by
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL, norm_exp_I_ofReal, mul_one]

/-- **Failure of high-frequency decay for constant phase**: on $[0, 1]$, the constant-phase
oscillatory integral $\xi \mapsto \int_0^1 e^{i \xi c}\,dx$ does not tend to $0$ as
$\xi \to +\infty$, showing that nonvanishing derivative/curvature hypotheses are indispensable. -/
theorem not_tendsto_integral_exp_I_freq_const_atTop (c : ℝ) :
    ¬ Filter.Tendsto
      (fun ξ : ℝ ↦ ∫ _ in (0 : ℝ)..1, Complex.exp (Complex.I * ((ξ * c : ℝ) : ℂ)))
      Filter.atTop (𝓝 0) := by
  intro h
  have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp h
  have hconst : (fun ξ : ℝ ↦ ‖∫ _ in (0 : ℝ)..1, Complex.exp (Complex.I * ((ξ * c : ℝ) : ℂ))‖) =
      fun _ ↦ (1 : ℝ) := by
    ext ξ; exact norm_integral_exp_I_freq_const_eq c ξ zero_le_one
  rw [hconst] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end MeasureTheory
