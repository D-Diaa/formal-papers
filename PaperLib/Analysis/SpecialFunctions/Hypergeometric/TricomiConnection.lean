module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.TricomiRecurrence
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric

/-!
# Tricomi Confluent Hypergeometric Connection Formula and Small-Argument Asymptotics

This module establishes the Tricomi–Kummer connection formula and small-argument asymptotic
expansions for Tricomi's confluent hypergeometric function `Complex.kummerU`, building on the
contiguous recurrences and first-parameter analyticity in
`PaperLib.Analysis.SpecialFunctions.Hypergeometric.TricomiRecurrence`:

1. **Tricomi–Kummer connection formula**: for `0 < a.re`, non-integer real `b` (`∀ k : ℤ, b ≠ k`),
   and `0 < x`,
   `U(a, b, x) = (π / sin (π * b)) *`
   `(₁F̃₁(a; b; x) / Γ(a - b + 1) - x ^ (1 - b) * ₁F̃₁(a - b + 1; 2 - b; x) / Γ(a))`
   (`Complex.kummerU_eq_regularizedHGFun`), yielding the Kummer-function connection formulas
   `Complex.kummerU_connection_kummerM` and `Real.kummerU_connection_kummerM` for `0 < a`.
2. **Small-argument two-term asymptotics and boundary-layer pair limits**:
   `Complex.tendsto_kummerU_sub_connection_div`, `Real.tendsto_kummerU_sub_connection_nhdsGT`,
   `Real.tendsto_rpow_mul_kummerU_pair_nhdsGT`, `Real.tendsto_kummerU_pair_small_argument`, and
   exact half-integer closed-form witnesses (`Real.kummerU_three_halves_witness`,
   `Real.kummerU_half_three_halves_witness`).

## Main declarations

* `Complex.kummerU_eq_regularizedHGFun`, `Complex.kummerU_connection_kummerM`,
  `Real.kummerU_connection_kummerM`.
* `Complex.tendsto_kummerU_sub_connection_div`, `Real.tendsto_kummerU_sub_connection_nhdsGT`,
  `Real.tendsto_rpow_mul_kummerU_pair_nhdsGT`, `Real.tendsto_kummerU_pair_small_argument`,
  `Real.kummerU_three_halves_witness`, `Real.kummerU_half_three_halves_witness`.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real ContDiff

/-! ### Part 3: Abel–Liouville Wronskian and the Tricomi–Kummer Connection Formula -/

section ConnectionFormula

private lemma real_kummerU_ode {a b x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    x * deriv (deriv (fun t : ℝ ↦ (Complex.kummerU (a : ℂ) (b : ℂ) (t : ℂ)).re)) x +
      (b - x) * deriv (fun t : ℝ ↦ (Complex.kummerU (a : ℂ) (b : ℂ) (t : ℂ)).re) x -
      a * (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re = 0 := by
  have haC : 0 < ((a : ℂ)).re := by simpa using ha
  have hxC : 0 < ((x : ℂ)).re := by simpa using hx
  have hd1_ev : deriv (fun t : ℝ ↦ (Complex.kummerU (a : ℂ) (b : ℂ) (t : ℂ)).re) =ᶠ[𝓝 x]
      fun t : ℝ ↦ -a * (Complex.kummerU ((a + 1 : ℝ) : ℂ) ((b + 1 : ℝ) : ℂ) (t : ℂ)).re := by
    filter_upwards [eventually_gt_nhds hx] with t (ht : 0 < t)
    have hc : HasDerivAt (fun s : ℝ ↦ Complex.kummerU (a : ℂ) (b : ℂ) (s : ℂ))
        (-(a : ℂ) * Complex.kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)) t := by
      simpa [mul_one] using
        (Complex.hasDerivAt_kummerU haC (b : ℂ) (by simpa using ht)).comp_ofReal
    have hr : deriv (fun s : ℝ ↦ (Complex.kummerU (a : ℂ) (b : ℂ) (s : ℂ)).re) t =
        (-(a : ℂ) * Complex.kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc).deriv
    rw [hr]; push_cast; simp
  have hd1 : deriv (fun t : ℝ ↦ (Complex.kummerU (a : ℂ) (b : ℂ) (t : ℂ)).re) x =
      -a * (Complex.kummerU ((a + 1 : ℝ) : ℂ) ((b + 1 : ℝ) : ℂ) (x : ℂ)).re :=
    hd1_ev.eq_of_nhds
  have hd2 : deriv (deriv (fun t : ℝ ↦ (Complex.kummerU (a : ℂ) (b : ℂ) (t : ℂ)).re)) x =
      a * (a + 1) *
        (Complex.kummerU ((a + 2 : ℝ) : ℂ) ((b + 2 : ℝ) : ℂ) (x : ℂ)).re := by
    have ha1C : 0 < (((a + 1 : ℝ) : ℂ)).re := by simp; linarith
    have hc : HasDerivAt
        (fun s : ℝ ↦ Complex.kummerU ((a + 1 : ℝ) : ℂ) ((b + 1 : ℝ) : ℂ) (s : ℂ))
        (-((a + 1 : ℝ) : ℂ) *
          Complex.kummerU (((a + 1 : ℝ) : ℂ) + 1) (((b + 1 : ℝ) : ℂ) + 1) (x : ℂ)) x := by
      simpa [mul_one] using
        (Complex.hasDerivAt_kummerU ha1C ((b + 1 : ℝ) : ℂ) hxC).comp_ofReal
    have hr : deriv (fun t : ℝ ↦
        -a * (Complex.kummerU ((a + 1 : ℝ) : ℂ) ((b + 1 : ℝ) : ℂ) (t : ℂ)).re) x =
        -a * (-((a + 1 : ℝ) : ℂ) *
          Complex.kummerU (((a + 1 : ℝ) : ℂ) + 1) (((b + 1 : ℝ) : ℂ) + 1) (x : ℂ)).re :=
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).const_mul (-a)).deriv
    rw [hd1_ev.deriv_eq, hr, show ((a + 1 : ℝ) : ℂ) + 1 = ((a + 2 : ℝ) : ℂ) by push_cast; ring,
      show ((b + 1 : ℝ) : ℂ) + 1 = ((b + 2 : ℝ) : ℂ) by push_cast; ring]
    simp; ring
  have hd1C_ev : deriv (Complex.kummerU (a : ℂ) (b : ℂ)) =ᶠ[𝓝 (x : ℂ)]
      fun w ↦ -(a : ℂ) * Complex.kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) w := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hxC] with w hw
    exact Complex.deriv_kummerU haC (b : ℂ) hw
  have hd2C : deriv (deriv (Complex.kummerU (a : ℂ) (b : ℂ))) (x : ℂ) =
      ((a * (a + 1) : ℝ) : ℂ) * Complex.kummerU ((a + 2 : ℝ) : ℂ) ((b + 2 : ℝ) : ℂ) (x : ℂ) := by
    have ha1C : 0 < ((a : ℂ) + 1).re := by simp; linarith
    rw [hd1C_ev.deriv_eq,
      ((Complex.hasDerivAt_kummerU ha1C ((b : ℂ) + 1) hxC).const_mul (-(a : ℂ))).deriv,
      show (a : ℂ) + 1 + 1 = ((a + 2 : ℝ) : ℂ) by push_cast; ring,
      show (b : ℂ) + 1 + 1 = ((b + 2 : ℝ) : ℂ) by push_cast; ring]
    push_cast; ring
  have hodeC := Complex.kummerU_ode haC (b : ℂ) hxC
  rw [hd2C, Complex.deriv_kummerU haC (b : ℂ) hxC,
    show (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) by push_cast; rfl,
    show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; rfl] at hodeC
  have hre := congrArg Complex.re hodeC
  rw [hd2, hd1]
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.sub_im, Complex.zero_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.kummerU_ofReal_im] at hre
  linarith

private lemma kummerM_second_sol_ode (a b : ℝ) (hb2 : ∀ n : ℕ, (2 - b) + n ≠ 0) {x : ℝ}
    (hx : 0 < x) :
    x * deriv (deriv (fun t : ℝ ↦ t ^ (1 - b) * Real.kummerM (a - b + 1) (2 - b) t)) x +
      (b - x) * deriv (fun t : ℝ ↦ t ^ (1 - b) * Real.kummerM (a - b + 1) (2 - b) t) x -
      a * (x ^ (1 - b) * Real.kummerM (a - b + 1) (2 - b) x) = 0 := by
  let a' : ℝ := a - b + 1
  let b' : ℝ := 2 - b
  let g : ℝ → ℝ := Real.kummerM a' b'
  have hb2' : ∀ n : ℕ, (b' + 1) + n ≠ 0 := fun n h ↦
    hb2 (n + 1) (by push_cast; linarith)
  have hd1_ev : deriv (fun t : ℝ ↦ t ^ (1 - b) * g t) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (1 - b) * t ^ (-b) * g t + t ^ (1 - b) * deriv g t := by
    filter_upwards [eventually_gt_nhds hx] with t (ht : 0 < t)
    have hp := (Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := 1 - b)).congr_deriv
      (by rw [show 1 - b - 1 = -b by ring])
    have h := (hp.mul (Real.hasDerivAt_kummerM a' hb2 t)).deriv
    rwa [← Real.deriv_kummerM a' hb2 t] at h
  have hd1 : deriv (fun t : ℝ ↦ t ^ (1 - b) * g t) x =
      (1 - b) * x ^ (-b) * g x + x ^ (1 - b) * deriv g x := hd1_ev.eq_of_nhds
  have hp1 : HasDerivAt (fun t : ℝ ↦ (1 - b) * t ^ (-b)) ((1 - b) * (-b * x ^ (-b - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := -b)).const_mul (1 - b)
  have hp2 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - b)) ((1 - b) * x ^ (-b)) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx.ne') (p := 1 - b)).congr_deriv
      (by rw [show 1 - b - 1 = -b by ring])
  have hdg_diff : DifferentiableAt ℝ (deriv g) x := by
    rw [funext (Real.deriv_kummerM a' hb2)]
    exact ((Real.hasDerivAt_kummerM (a' + 1) hb2' x).const_mul (a' / b')).differentiableAt
  have hsum : HasDerivAt (fun t : ℝ ↦ (1 - b) * t ^ (-b) * g t + t ^ (1 - b) * deriv g t)
      ((1 - b) * (-b * x ^ (-b - 1)) * g x + 2 * (1 - b) * x ^ (-b) * deriv g x +
        x ^ (1 - b) * deriv (deriv g) x) x :=
    ((hp1.mul (Real.hasDerivAt_kummerM a' hb2 x)).add (hp2.mul hdg_diff.hasDerivAt)).congr_deriv
      (by rw [← Real.deriv_kummerM a' hb2 x]; ring)
  have hd2 : deriv (deriv (fun t : ℝ ↦ t ^ (1 - b) * g t)) x =
      (1 - b) * (-b * x ^ (-b - 1)) * g x + 2 * (1 - b) * x ^ (-b) * deriv g x +
        x ^ (1 - b) * deriv (deriv g) x := by
    rw [hd1_ev.deriv_eq, hsum.deriv]
  have hpow1 : x * x ^ (-b - 1) = x ^ (-b) := by
    nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; congr 1; ring
  have hpow2 : x * x ^ (-b) = x ^ (1 - b) := by
    nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx, ← sub_eq_add_neg]
  have hode_g : x * deriv (deriv g) x + (b' - x) * deriv g x - a' * g x = 0 :=
    Real.kummerM_ode a' hb2 x
  change x * deriv (deriv (fun t : ℝ ↦ t ^ (1 - b) * g t)) x +
    (b - x) * deriv (fun t : ℝ ↦ t ^ (1 - b) * g t) x - a * (x ^ (1 - b) * g x) = 0
  rw [hd2, hd1]
  have hrew : x * ((1 - b) * (-b * x ^ (-b - 1)) * g x + 2 * (1 - b) * x ^ (-b) * deriv g x +
        x ^ (1 - b) * deriv (deriv g) x) +
      (b - x) * ((1 - b) * x ^ (-b) * g x + x ^ (1 - b) * deriv g x) - a * (x ^ (1 - b) * g x) =
      (1 - b) * (-b) * (x * x ^ (-b - 1)) * g x + 2 * (1 - b) * (x * x ^ (-b)) * deriv g x +
        (b - x) * x ^ (1 - b) * deriv g x + (b - x) * (1 - b) * x ^ (-b) * g x -
        a * x ^ (1 - b) * g x + x ^ (1 - b) * (x * deriv (deriv g) x) := by ring
  rw [hrew, hpow1, hpow2]
  dsimp only [a', b'] at hode_g
  linear_combination -(1 - b) * g x * hpow2 + x ^ (1 - b) * hode_g

private lemma tricomi_wronskian_const_on_Ioi (a b : ℝ) {y₁ y₂ : ℝ → ℝ}
    (hy₁ : ∀ x > 0, DifferentiableAt ℝ y₁ x)
    (hdy₁ : ∀ x > 0, DifferentiableAt ℝ (deriv y₁) x)
    (hy₂ : ∀ x > 0, DifferentiableAt ℝ y₂ x)
    (hdy₂ : ∀ x > 0, DifferentiableAt ℝ (deriv y₂) x)
    (hode₁ : ∀ x > 0, x * deriv (deriv y₁) x + (b - x) * deriv y₁ x - a * y₁ x = 0)
    (hode₂ : ∀ x > 0, x * deriv (deriv y₂) x + (b - x) * deriv y₂ x - a * y₂ x = 0) :
    ∃ C : ℝ, ∀ x > 0, x ^ b * Real.exp (-x) * (y₁ x * deriv y₂ x - deriv y₁ x * y₂ x) = C := by
  let Φ : ℝ → ℝ := fun x ↦ x ^ b * Real.exp (-x) * (y₁ x * deriv y₂ x - deriv y₁ x * y₂ x)
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt Φ 0 x := fun x (hx : 0 < x) ↦ by
    have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ b) (b * x ^ (b - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hp2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x :=
      ((hasDerivAt_id x).neg.exp).congr_deriv (by simp)
    have hwr : HasDerivAt (fun t ↦ y₁ t * deriv y₂ t - deriv y₁ t * y₂ t)
        (y₁ x * deriv (deriv y₂) x - deriv (deriv y₁) x * y₂ x) x :=
      ((hy₁ x hx).hasDerivAt.mul (hdy₂ x hx).hasDerivAt).sub
        ((hdy₁ x hx).hasDerivAt.mul (hy₂ x hx).hasDerivAt) |>.congr_deriv (by ring)
    have hx_pow : x * x ^ (b - 1) = x ^ b := by
      nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; congr 1; ring
    refine ((hp1.mul hp2).mul hwr).congr_deriv ?_
    simp only [Pi.mul_apply]
    calc (b * x ^ (b - 1) * Real.exp (-x) + x ^ b * -Real.exp (-x)) *
          (y₁ x * deriv y₂ x - deriv y₁ x * y₂ x) +
          x ^ b * Real.exp (-x) * (y₁ x * deriv (deriv y₂) x - deriv (deriv y₁) x * y₂ x)
        = (b * x ^ (b - 1) * Real.exp (-x) + (x * x ^ (b - 1)) * -Real.exp (-x)) *
            (y₁ x * deriv y₂ x - deriv y₁ x * y₂ x) +
            (x * x ^ (b - 1)) * Real.exp (-x) *
              (y₁ x * deriv (deriv y₂) x - deriv (deriv y₁) x * y₂ x) := by rw [hx_pow]
      _ = x ^ (b - 1) * Real.exp (-x) *
            (y₁ x * (x * deriv (deriv y₂) x + (b - x) * deriv y₂ x - a * y₂ x) -
              y₂ x * (x * deriv (deriv y₁) x + (b - x) * deriv y₁ x - a * y₁ x)) := by ring
      _ = 0 := by rw [hode₁ x hx, hode₂ x hx]; ring
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hderiv x hx).deriv)

private lemma add_natCast_ne_zero_of_pos_real {b : ℝ} (hb : 0 < b) (n : ℕ) : b + n ≠ 0 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma tendsto_rpow_mul_kummerU_re_atTop {a b : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ x ^ a * (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re) atTop (𝓝 1) := by
  have hC := Complex.tendsto_cpow_mul_kummerU_ofReal_atTop (a := (a : ℂ)) (b := (b : ℂ))
    (by simpa using ha)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hC
  simp only [Function.comp_def, Complex.one_re] at hre
  refine hre.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x (hx : 0 < x)
  rw [← Complex.ofReal_cpow hx.le, Complex.re_ofReal_mul]

private lemma tendsto_kummerM_div_asymptotic_real {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x : ℝ ↦ Real.kummerM a b x /
        ((Real.Gamma b / Real.Gamma a) * Real.exp x * x ^ (a - b))) atTop (𝓝 1) := by
  have hC := Complex.tendsto_kummerM_ofReal_div_asymptotic ha hab
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hC
  simp only [Function.comp_def, Complex.one_re] at hre
  refine hre.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  rw [Real.complex_kummerM_ofReal, ← Complex.ofReal_div, Complex.ofReal_re]

private lemma tendsto_rpow_mul_exp_neg_mul_u_mul_kummerM {p q α β m : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hαβ : α ≤ β) (hm : m - p + α - β ≤ 0) :
    Tendsto (fun t : ℝ ↦
        t ^ m * Real.exp (-t) *
          ((Complex.kummerU (p : ℂ) (q : ℂ) (t : ℂ)).re * Real.kummerM α β t))
      atTop (𝓝 (if m - p + α - β = 0 then Real.Gamma β / Real.Gamma α else 0)) := by
  let c : ℝ := Real.Gamma β / Real.Gamma α
  have hc_pos : 0 < c :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hα)
  have hpow_lim : Tendsto (fun t : ℝ ↦ t ^ (m - p + α - β)) atTop
      (𝓝 (if m - p + α - β = 0 then (1 : ℝ) else 0)) := by
    by_cases h0 : m - p + α - β = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), h0]
      exact tendsto_const_nhds.congr'
        ((eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ (Real.rpow_zero t).symm)
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      simpa [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr (lt_of_le_of_ne hm h0))
  have hprod := (((tendsto_rpow_mul_kummerU_re_atTop hp (b := q)).const_mul c).mul
    (tendsto_kummerM_div_asymptotic_real hα hαβ)).mul hpow_lim
  have hlim_eq : c * 1 * 1 * (if m - p + α - β = 0 then (1 : ℝ) else 0) =
      if m - p + α - β = 0 then c else 0 := by split_ifs <;> simp
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
  have hM_ne : c * Real.exp t * t ^ (α - β) ≠ 0 := by positivity
  have hexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hpow : t ^ m * t ^ (α - β) = t ^ p * t ^ (m - p + α - β) := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]; congr 1; ring
  have h1 : c * (t ^ p * (Complex.kummerU (p : ℂ) (q : ℂ) (t : ℂ)).re) *
      (Real.kummerM α β t / (c * Real.exp t * t ^ (α - β))) * t ^ (m - p + α - β) =
      (c * (t ^ p * t ^ (m - p + α - β)) *
        (Complex.kummerU (p : ℂ) (q : ℂ) (t : ℂ)).re * Real.kummerM α β t) /
      (c * Real.exp t * t ^ (α - β)) := by ring
  rw [h1, div_eq_iff hM_ne, ← hpow]
  calc c * (t ^ m * t ^ (α - β)) *
        (Complex.kummerU (p : ℂ) (q : ℂ) (t : ℂ)).re * Real.kummerM α β t
      = c * (t ^ m * t ^ (α - β)) *
          (Complex.kummerU (p : ℂ) (q : ℂ) (t : ℂ)).re * Real.kummerM α β t * 1 := by ring
    _ = c * (t ^ m * t ^ (α - β)) *
          (Complex.kummerU (p : ℂ) (q : ℂ) (t : ℂ)).re * Real.kummerM α β t *
          (Real.exp (-t) * Real.exp t) := by rw [hexp]
    _ = _ := by ring

private lemma kummerU_connection_real_on_Ioo {a b x : ℝ} (hb1 : 1 < b) (hb2 : b < 2)
    (ha1 : b - 1 < a) (ha2 : a < 1) (hx : 0 < x) :
    (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re =
      (Real.Gamma (1 - b) / Real.Gamma (a - b + 1)) * Real.kummerM a b x +
        (Real.Gamma (b - 1) / Real.Gamma a) * x ^ (1 - b) *
          Real.kummerM (a - b + 1) (2 - b) x := by
  have ha : 0 < a := by linarith
  have hab : a ≤ b := by linarith
  have ha' : 0 < a - b + 1 := by linarith
  have hb' : 0 < 2 - b := by linarith
  have hab' : a - b + 1 ≤ 2 - b := by linarith
  have hb_ne : ∀ n : ℕ, b + n ≠ 0 := add_natCast_ne_zero_of_pos_real (by linarith)
  have hb'_ne : ∀ n : ℕ, (2 - b) + n ≠ 0 := add_natCast_ne_zero_of_pos_real hb'
  have hb1_ne : ∀ n : ℕ, (b + 1) + n ≠ 0 := add_natCast_ne_zero_of_pos_real (by linarith)
  have hb'1_ne : ∀ n : ℕ, ((2 - b) + 1) + n ≠ 0 := add_natCast_ne_zero_of_pos_real (by linarith)
  let u : ℝ → ℝ := fun t ↦ (Complex.kummerU (a : ℂ) (b : ℂ) (t : ℂ)).re
  let u1 : ℝ → ℝ := fun t ↦ (Complex.kummerU ((a + 1 : ℝ) : ℂ) ((b + 1 : ℝ) : ℂ) (t : ℂ)).re
  let y₁ : ℝ → ℝ := Real.kummerM a b
  let g : ℝ → ℝ := Real.kummerM (a - b + 1) (2 - b)
  let y₂ : ℝ → ℝ := fun t ↦ t ^ (1 - b) * g t
  have hcu : ∀ t : ℝ, 0 < t → HasDerivAt (fun s : ℝ ↦ Complex.kummerU (a : ℂ) (b : ℂ) (s : ℂ))
      (-(a : ℂ) * Complex.kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)) t := fun t ht ↦ by
    simpa [mul_one] using
      (Complex.hasDerivAt_kummerU (by simpa using ha) (b : ℂ) (by simpa using ht)).comp_ofReal
  have hu_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ u t := fun t ht ↦
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hcu t ht)).differentiableAt
  have hdu_eq : ∀ t : ℝ, 0 < t → deriv u t = -a * u1 t := fun t ht ↦ by
    have hr : deriv u t = (-(a : ℂ) * Complex.kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)).re :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hcu t ht)).deriv
    rw [hr]; dsimp only [u1]; push_cast; simp
  have hdu_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (deriv u) t := fun t ht ↦ by
    have hev : deriv u =ᶠ[𝓝 t] fun s : ℝ ↦ -a * u1 s := by
      filter_upwards [eventually_gt_nhds ht] with s hs using hdu_eq s hs
    have hc : HasDerivAt
        (fun s : ℝ ↦ Complex.kummerU ((a + 1 : ℝ) : ℂ) ((b + 1 : ℝ) : ℂ) (s : ℂ))
        (-((a + 1 : ℝ) : ℂ) *
          Complex.kummerU (((a + 1 : ℝ) : ℂ) + 1) (((b + 1 : ℝ) : ℂ) + 1) (t : ℂ)) t := by
      have ha1C : 0 < (((a + 1 : ℝ) : ℂ)).re := by simp; linarith
      simpa [mul_one] using
        (Complex.hasDerivAt_kummerU ha1C ((b + 1 : ℝ) : ℂ) (by simpa using ht)).comp_ofReal
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc).const_mul
      (-a)).differentiableAt.congr_of_eventuallyEq hev
  have hy₁_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ y₁ t := fun t _ ↦
    (Real.hasDerivAt_kummerM a hb_ne t).differentiableAt
  have hdy₁_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (deriv y₁) t := fun t _ ↦ by
    rw [funext (Real.deriv_kummerM a hb_ne)]
    exact ((Real.hasDerivAt_kummerM (a + 1) hb1_ne t).const_mul (a / b)).differentiableAt
  have hg_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ g t := fun t _ ↦
    (Real.hasDerivAt_kummerM (a - b + 1) hb'_ne t).differentiableAt
  have hdg_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (deriv g) t := fun t _ ↦ by
    rw [funext (Real.deriv_kummerM (a - b + 1) hb'_ne)]
    exact ((Real.hasDerivAt_kummerM (a - b + 1 + 1) hb'1_ne t).const_mul
      ((a - b + 1) / (2 - b))).differentiableAt
  have hy₂_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ y₂ t := fun t ht ↦
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := 1 - b)).differentiableAt).mul (hg_diff t ht)
  have hdy₂_eq : ∀ t : ℝ, 0 < t → deriv y₂ t = (1 - b) * t ^ (-b) * g t + t ^ (1 - b) * deriv g t :=
    fun t ht ↦ by
      have hp := (Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := 1 - b)).congr_deriv
        (by rw [show 1 - b - 1 = -b by ring])
      exact (hp.mul (hg_diff t ht).hasDerivAt).deriv
  have hdy₂_diff : ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (deriv y₂) t := fun t ht ↦ by
    have hev : deriv y₂ =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - b) * s ^ (-b) * g s + s ^ (1 - b) * deriv g s := by
      filter_upwards [eventually_gt_nhds ht] with s hs using hdy₂_eq s hs
    have hp1 := (Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := -b)).differentiableAt.const_mul
      (1 - b)
    have hp2 := (Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := 1 - b)).differentiableAt
    exact ((hp1.mul (hg_diff t ht)).add (hp2.mul (hdg_diff t ht))).congr_of_eventuallyEq hev
  obtain ⟨C12, hC12⟩ := tricomi_wronskian_const_on_Ioi a b
    hy₁_diff hdy₁_diff hy₂_diff hdy₂_diff
    (fun t _ ↦ Real.kummerM_ode a hb_ne t)
    (fun t ht ↦ kummerM_second_sol_ode a b hb'_ne ht)
  obtain ⟨Cu1, hCu1⟩ := tricomi_wronskian_const_on_Ioi a b hu_diff hdu_diff
    hy₁_diff hdy₁_diff
    (fun t ht ↦ real_kummerU_ode ha ht)
    (fun t _ ↦ Real.kummerM_ode a hb_ne t)
  obtain ⟨Cu2, hCu2⟩ := tricomi_wronskian_const_on_Ioi a b hu_diff hdu_diff hy₂_diff hdy₂_diff
    (fun t ht ↦ real_kummerU_ode ha ht)
    (fun t ht ↦ kummerM_second_sol_ode a b hb'_ne ht)
  have hC12_val : C12 = 1 - b := by
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (-t) * ((1 - b) * y₁ t * g t +
        t * (y₁ t * deriv g t - deriv y₁ t * g t))) (𝓝[>] 0) (𝓝 (1 - b)) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) (𝓝[>] 0) (𝓝 1) := by
        simpa using ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have hy1_0 : Tendsto y₁ (𝓝[>] 0) (𝓝 1) := by
        simpa [y₁] using ((Real.continuous_kummerM a hb_ne).tendsto 0).mono_left nhdsWithin_le_nhds
      have hg_0 : Tendsto g (𝓝[>] 0) (𝓝 1) := by
        simpa [g] using ((Real.continuous_kummerM (a - b + 1) hb'_ne).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have hdy1_0 : Tendsto (deriv y₁) (𝓝[>] 0) (𝓝 (a / b * Real.kummerM (a + 1) (b + 1) 0)) := by
        have hcont : Continuous (deriv y₁) := by
          rw [funext (Real.deriv_kummerM a hb_ne)]
          exact continuous_const.mul (Real.continuous_kummerM (a + 1) hb1_ne)
        have hlim0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [show deriv y₁ 0 = a / b * Real.kummerM (a + 1) (b + 1) 0 from
          Real.deriv_kummerM a hb_ne 0] at hlim0
      have hdg_0 : Tendsto (deriv g) (𝓝[>] 0)
          (𝓝 ((a - b + 1) / (2 - b) * Real.kummerM (a - b + 1 + 1) (2 - b + 1) 0)) := by
        have hcont : Continuous (deriv g) := by
          rw [funext (Real.deriv_kummerM (a - b + 1) hb'_ne)]
          exact continuous_const.mul (Real.continuous_kummerM (a - b + 1 + 1) hb'1_ne)
        have hlim0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [show deriv g 0 = (a - b + 1) / (2 - b) *
          Real.kummerM (a - b + 1 + 1) (2 - b + 1) 0 from
          Real.deriv_kummerM (a - b + 1) hb'_ne 0] at hlim0
      simpa using hexp.mul ((((hy1_0.const_mul (1 - b)).mul hg_0).add
        ((tendsto_id.mono_left nhdsWithin_le_nhds).mul
          ((hy1_0.mul hdg_0).sub (hdy1_0.mul hg_0)))))
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [← hC12 t ht, hdy₂_eq t ht]
    have hp_neg : t ^ b * t ^ (-b) = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    have hp_one : t ^ b * t ^ (1 - b) = t := by
      nth_rw 3 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; congr 1; ring
    dsimp only [y₂]
    linear_combination (Real.exp (-t) * ((1 - b) * y₁ t * g t)) * hp_neg +
      (Real.exp (-t) * (y₁ t * deriv g t - deriv y₁ t * g t)) * hp_one
  have hCu1_val : Cu1 = Real.Gamma b / Real.Gamma a := by
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    have hGb : Real.Gamma b ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have ht1 := (tendsto_rpow_mul_exp_neg_mul_u_mul_kummerM (p := a) (q := b)
      (α := a + 1) (β := b + 1) (m := b) ha (by linarith) (by linarith) (by linarith)).const_mul
      (a / b)
    have hz1 : b - a + (a + 1) - (b + 1) = 0 := by ring
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz1 h), Real.Gamma_add_one (by linarith : b ≠ 0),
      Real.Gamma_add_one ha.ne'] at ht1
    have hconst1 : a / b * (b * Real.Gamma b / (a * Real.Gamma a)) =
        Real.Gamma b / Real.Gamma a := by field_simp [ha.ne', (show b ≠ 0 by linarith), hGa, hGb]
    rw [hconst1] at ht1
    have ht2 := (tendsto_rpow_mul_exp_neg_mul_u_mul_kummerM (p := a + 1) (q := b + 1)
      (α := a) (β := b) (m := b) (by linarith) ha hab (by linarith)).const_mul a
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), mul_zero] at ht2
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (by simpa using ht1.add ht2)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    rw [← hCu1 t ht, hdu_eq t ht, Real.deriv_kummerM a hb_ne t]
    dsimp only [y₁, u, u1]; push_cast; ring
  have hCu2_val : Cu2 = Real.Gamma (2 - b) / Real.Gamma (a - b + 1) := by
    have hGa' : Real.Gamma (a - b + 1) ≠ 0 := (Real.Gamma_pos_of_pos ha').ne'
    have hGb' : Real.Gamma (2 - b) ≠ 0 := (Real.Gamma_pos_of_pos hb').ne'
    have htA := (tendsto_rpow_mul_exp_neg_mul_u_mul_kummerM (p := a) (q := b)
      (α := a - b + 1) (β := 2 - b) (m := 0) ha ha' hab' (by linarith)).const_mul (1 - b)
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), mul_zero] at htA
    have htB := (tendsto_rpow_mul_exp_neg_mul_u_mul_kummerM (p := a) (q := b)
      (α := a - b + 1 + 1) (β := 2 - b + 1) (m := 1) ha (by linarith) (by linarith)
      (by linarith)).const_mul ((a - b + 1) / (2 - b))
    have hzB : 1 - a + (a - b + 1 + 1) - (2 - b + 1) = 0 := by ring
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzB h),
      Real.Gamma_add_one hb'.ne', Real.Gamma_add_one ha'.ne'] at htB
    have hconstB : (a - b + 1) / (2 - b) *
        ((2 - b) * Real.Gamma (2 - b) / ((a - b + 1) * Real.Gamma (a - b + 1))) =
        Real.Gamma (2 - b) / Real.Gamma (a - b + 1) := by
      field_simp [ha'.ne', hb'.ne', hGa', hGb']
    rw [hconstB] at htB
    have htC := (tendsto_rpow_mul_exp_neg_mul_u_mul_kummerM (p := a + 1) (q := b + 1)
      (α := a - b + 1) (β := 2 - b) (m := 1) (by linarith) ha' hab' (by linarith)).const_mul a
    rw [ite_eq_right_iff.mpr (fun h ↦ by linarith), mul_zero] at htC
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_)
      (by simpa using (htA.add htB).add htC)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t (ht : 0 < t)
    rw [← hCu2 t ht, hdy₂_eq t ht, hdu_eq t ht, Real.deriv_kummerM (a - b + 1) hb'_ne t]
    dsimp only [y₂, g, u, u1]
    have hp_neg : t ^ b * t ^ (-b) = 1 := by rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
    have hp_one : t ^ b * t ^ (1 - b) = t := by
      nth_rw 3 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; congr 1; ring
    have hu1_eq : ((a + 1 : ℝ) : ℂ) = (a : ℂ) + 1 := by push_cast; rfl
    have hb1_eq : ((b + 1 : ℝ) : ℂ) = (b : ℂ) + 1 := by push_cast; rfl
    rw [hu1_eq, hb1_eq]
    linear_combination
      ((1 - b) * Real.exp (-t) *
        ((Complex.kummerU (a : ℂ) (b : ℂ) (t : ℂ)).re *
          Real.kummerM (a - b + 1) (2 - b) t)) * hp_neg +
      (Real.exp (-t) *
        ((a - b + 1) / (2 - b) *
          ((Complex.kummerU (a : ℂ) (b : ℂ) (t : ℂ)).re *
            Real.kummerM (a - b + 1 + 1) (2 - b + 1) t) +
          a * ((Complex.kummerU ((a : ℂ) + 1) ((b : ℂ) + 1) (t : ℂ)).re *
            Real.kummerM (a - b + 1) (2 - b) t))) * hp_one
  have hlagrange : (1 - b) * u x =
      (Real.Gamma (2 - b) / Real.Gamma (a - b + 1)) * y₁ x -
        (Real.Gamma b / Real.Gamma a) * y₂ x := by
    have h1 := hC12 x hx
    have h2 := hCu1 x hx
    have h3 := hCu2 x hx
    rw [hC12_val] at h1; rw [hCu1_val] at h2; rw [hCu2_val] at h3
    have hdet : u x * (x ^ b * Real.exp (-x) * (y₁ x * deriv y₂ x - deriv y₁ x * y₂ x)) =
        y₁ x * (x ^ b * Real.exp (-x) * (u x * deriv y₂ x - deriv u x * y₂ x)) -
          y₂ x * (x ^ b * Real.exp (-x) * (u x * deriv y₁ x - deriv u x * y₁ x)) := by ring
    rw [h1, h2, h3] at hdet
    linear_combination hdet
  have h1b_ne : 1 - b ≠ 0 := by linarith
  have hb1_ne' : b - 1 ≠ 0 := by linarith
  have hG1b : Real.Gamma (2 - b) / (1 - b) = Real.Gamma (1 - b) := by
    have h := Real.Gamma_add_one h1b_ne
    rw [show 1 - b + 1 = 2 - b by ring] at h; rw [h]; field_simp [h1b_ne]
  have hGb1 : -((Real.Gamma b) / (1 - b)) = Real.Gamma (b - 1) := by
    have h := Real.Gamma_add_one hb1_ne'
    rw [show b - 1 + 1 = b by ring] at h; rw [h]; field_simp [h1b_ne, hb1_ne']; ring
  have hdiv : u x =
      (Real.Gamma (2 - b) / (1 - b)) / Real.Gamma (a - b + 1) * y₁ x +
        (-(Real.Gamma b / (1 - b))) / Real.Gamma a * y₂ x := by
    have hmul : (1 - b) * (u x -
        ((Real.Gamma (2 - b) / (1 - b)) / Real.Gamma (a - b + 1) * y₁ x +
          (-(Real.Gamma b / (1 - b))) / Real.Gamma a * y₂ x)) = 0 := by
      have h1 : (1 - b) * (Real.Gamma (2 - b) / (1 - b)) = Real.Gamma (2 - b) :=
        mul_div_cancel₀ _ h1b_ne
      have h2 : (1 - b) * (Real.Gamma b / (1 - b)) = Real.Gamma b :=
        mul_div_cancel₀ _ h1b_ne
      linear_combination hlagrange -
        (y₁ x / Real.Gamma (a - b + 1)) * h1 + (y₂ x / Real.Gamma a) * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left h1b_ne)
  change u x = _
  rw [hdiv, hG1b, hGb1]
  dsimp only [y₁, y₂, g]
  ring

private lemma ascPochhammer_eval_real_nonneg {R : ℝ} (hR : 0 ≤ R) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval R := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by positivity)

private lemma differentiable_ascPochhammer_eval (n : ℕ) :
    Differentiable ℂ (fun a : ℂ ↦ (ascPochhammer ℂ n).eval a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_eval]
    exact ih.mul (differentiable_id.add_const _)

private lemma norm_ascPochhammer_eval_le_of_norm_le {a : ℂ} {R : ℝ} (hR : 0 ≤ R) (ha : ‖a‖ ≤ R)
    (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval R := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have h1 : ‖a + (n : ℂ)‖ ≤ R + (n : ℝ) := by
      calc ‖a + (n : ℂ)‖ ≤ ‖a‖ + ‖(n : ℂ)‖ := norm_add_le _ _
        _ ≤ R + (n : ℝ) := by simp [ha]
    exact mul_le_mul ih h1 (norm_nonneg _) (ascPochhammer_eval_real_nonneg hR n)

private lemma differentiable_regularizedHGFun_left (b z : ℂ) :
    Differentiable ℂ (fun a : ℂ ↦ Complex.regularizedHGFun {a} {b} z) := by
  intro a₀
  let R : ℝ := ‖a₀‖ + 1
  have hR : 0 < R := by positivity
  have hfun : (fun a : ℂ ↦ Complex.regularizedHGFun {a} {b} z) =
      fun a ↦ ∑' n : ℕ, Complex.regularizedHGFunCoeff {a} {b} n * z ^ n :=
    funext fun a ↦ (Complex.hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z).tsum_eq.symm
  have hu : Summable (fun n : ℕ ↦
      ‖Complex.regularizedHGFunCoeff {(R : ℂ)} {b} n * ((‖z‖ : ℝ) : ℂ) ^ n‖) :=
    Complex.summable_norm_regularizedHGFun (a := {(R : ℂ)}) (b := {b}) (by simp) ((‖z‖ : ℝ) : ℂ)
  have hdiff_on := Complex.differentiableOn_tsum_of_summable_norm hu
    (F := fun n (a : ℂ) ↦ Complex.regularizedHGFunCoeff {a} {b} n * z ^ n)
    (U := Metric.ball a₀ 1)
    (fun n ↦ by
      have hp : Differentiable ℂ (fun a : ℂ ↦
          ((ascPochhammer ℂ n).eval a / ((n ! : ℂ) * Complex.Gamma (b + n))) * z ^ n) :=
        ((differentiable_ascPochhammer_eval n).div_const _).mul_const _
      refine hp.differentiableOn.congr fun a _ ↦ ?_
      simp [Complex.regularizedHGFunCoeff])
    Metric.isOpen_ball
    (fun n a ha ↦ by
      have haR : ‖a‖ ≤ R := by
        have hdist : ‖a - a₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using ha
        calc ‖a‖ = ‖(a - a₀) + a₀‖ := by ring_nf
          _ ≤ ‖a - a₀‖ + ‖a₀‖ := norm_add_le _ _
          _ ≤ R := by dsimp [R]; linarith
      simp only [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
        norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg z)]
      have hpoch : ‖(ascPochhammer ℂ n).eval a‖ ≤ ‖(ascPochhammer ℂ n).eval (R : ℂ)‖ := by
        have hR_eq : ‖(ascPochhammer ℂ n).eval (R : ℂ)‖ = (ascPochhammer ℝ n).eval R := by
          have hc : (ascPochhammer ℂ n).eval (R : ℂ) = (((ascPochhammer ℝ n).eval R : ℝ) : ℂ) := by
            clear * -
            induction n with
            | zero => simp
            | succ k ih => simp [ascPochhammer_succ_eval, ih]
          rw [hc, Complex.norm_real,
            Real.norm_of_nonneg (ascPochhammer_eval_real_nonneg hR.le n)]
        rw [hR_eq]
        exact norm_ascPochhammer_eval_le_of_norm_le hR.le haR n
      gcongr)
  rw [hfun]
  exact hdiff_on.differentiableAt (Metric.ball_mem_nhds a₀ zero_lt_one)

private def tricomiRegModel (a : ℂ) (b x : ℝ) : ℂ :=
  ((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) *
    (Complex.regularizedHGFun {a} {(b : ℂ)} (x : ℂ) /
        Complex.Gamma (a - b + 1) -
      (x : ℂ) ^ (1 - (b : ℂ)) *
        Complex.regularizedHGFun {a - b + 1} {2 - (b : ℂ)} (x : ℂ) /
        Complex.Gamma a)

private lemma tricomiRegModel_eq_kummerM_sum (a : ℝ) {b : ℝ} (hb : ∀ k : ℤ, b ≠ k)
    {x : ℝ} (hx : 0 < x) :
    tricomiRegModel (a : ℂ) b x =
      ((Real.Gamma (1 - b) / Real.Gamma (a - b + 1) : ℝ) : ℂ) *
          Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ) +
        ((Real.Gamma (b - 1) / Real.Gamma a : ℝ) : ℂ) *
          ((x ^ (1 - b) : ℝ) : ℂ) *
          Complex.kummerM ((a - b + 1 : ℝ) : ℂ) ((2 - b : ℝ) : ℂ) (x : ℂ) := by
  dsimp only [tricomiRegModel]
  have hb_nat : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    exact hb (-(n : ℤ)) (by push_cast; linarith)
  have hb2_nat : ∀ n : ℕ, (2 - (b : ℂ)) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    exact hb ((n : ℤ) + 2) (by push_cast; linarith)
  have href1 : Real.Gamma (1 - b) * Real.Gamma b = Real.pi / Real.sin (Real.pi * b) := by
    rw [mul_comm]; exact Real.Gamma_mul_Gamma_one_sub b
  have href2 : Real.Gamma (b - 1) * Real.Gamma (2 - b) = -(Real.pi / Real.sin (Real.pi * b)) := by
    have h := Real.Gamma_mul_Gamma_one_sub (b - 1)
    rw [show 1 - (b - 1) = 2 - b by ring, show Real.pi * (b - 1) = Real.pi * b - Real.pi by ring,
      Real.sin_sub_pi, div_neg] at h
    exact h
  have href1C : (Real.Gamma (1 - b) : ℂ) * (Real.Gamma b : ℂ) =
      ((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, href1]
  have href2C : (Real.Gamma (b - 1) : ℂ) * (Real.Gamma (2 - b) : ℂ) =
      -((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, href2, Complex.ofReal_neg]
  have ha1_eq : ((a - b + 1 : ℝ) : ℂ) = (a : ℂ) - b + 1 := by push_cast; rfl
  have hb2_eq : ((2 - b : ℝ) : ℂ) = 2 - (b : ℂ) := by push_cast; rfl
  have h1b_eq : ((1 - b : ℝ) : ℂ) = 1 - (b : ℂ) := by push_cast; rfl
  have hM1 := Complex.kummerM_eq_Gamma_mul_regularizedHGFun (a : ℂ) hb_nat (x : ℂ)
  have hM2 := Complex.kummerM_eq_Gamma_mul_regularizedHGFun ((a - b + 1 : ℝ) : ℂ) hb2_nat (x : ℂ)
  rw [ha1_eq] at hM2
  rw [ha1_eq, hb2_eq, hM1, hM2, ← ha1_eq, ← hb2_eq,
    Complex.Gamma_ofReal b, Complex.Gamma_ofReal (2 - b),
    Complex.Gamma_ofReal (a - b + 1), Complex.Gamma_ofReal a, ha1_eq, hb2_eq,
    Complex.ofReal_cpow hx.le, h1b_eq,
    Complex.ofReal_div (Real.Gamma (1 - b)), Complex.ofReal_div (Real.Gamma (b - 1))]
  calc ((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) *
          (Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ) /
              (Real.Gamma (a - b + 1) : ℂ) -
            (x : ℂ) ^ (1 - (b : ℂ)) *
              Complex.regularizedHGFun {(a : ℂ) - b + 1} {2 - (b : ℂ)} (x : ℂ) /
              (Real.Gamma a : ℂ))
      = ((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) *
          (Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ) /
            (Real.Gamma (a - b + 1) : ℂ)) -
        ((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) *
          ((x : ℂ) ^ (1 - (b : ℂ)) *
            Complex.regularizedHGFun {(a : ℂ) - b + 1} {2 - (b : ℂ)} (x : ℂ) /
            (Real.Gamma a : ℂ)) := by ring
    _ = ((Real.Gamma (1 - b) : ℂ) * (Real.Gamma b : ℂ)) *
          (Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ) /
            (Real.Gamma (a - b + 1) : ℂ)) -
        (-((Real.Gamma (b - 1) : ℂ) * (Real.Gamma (2 - b) : ℂ))) *
          ((x : ℂ) ^ (1 - (b : ℂ)) *
            Complex.regularizedHGFun {(a : ℂ) - b + 1} {2 - (b : ℂ)} (x : ℂ) /
            (Real.Gamma a : ℂ)) := by rw [href1C, href2C]; ring
    _ = _ := by ring

private lemma kummerU_eq_regularizedHGFun_of_Ioo {a : ℂ} (ha : 0 < a.re) {b x : ℝ}
    (hb1 : 1 < b) (hb2 : b < 2) (hx : 0 < x) :
    Complex.kummerU a (b : ℂ) (x : ℂ) = tricomiRegModel a b x := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let f : ℂ → ℂ := fun w ↦ Complex.kummerU w (b : ℂ) (x : ℂ)
  let g : ℂ → ℂ := fun w ↦
    ((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) *
      (Complex.regularizedHGFun {w} {(b : ℂ)} (x : ℂ) *
          (Complex.Gamma (w - b + 1))⁻¹ -
        (x : ℂ) ^ (1 - (b : ℂ)) *
          Complex.regularizedHGFun {w - b + 1} {2 - (b : ℂ)} (x : ℂ) *
          (Complex.Gamma w)⁻¹)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf_ana : AnalyticOnNhd ℂ f U :=
    Complex.analyticOnNhd_kummerU_left (b : ℂ) (by simpa using hx)
  have hg_diff : Differentiable ℂ g := by
    have h1 : Differentiable ℂ (fun w : ℂ ↦ Complex.regularizedHGFun {w} {(b : ℂ)} (x : ℂ)) :=
      differentiable_regularizedHGFun_left (b : ℂ) (x : ℂ)
    have h2 : Differentiable ℂ (fun w : ℂ ↦ (Complex.Gamma (w - b + 1))⁻¹) :=
      Complex.differentiable_one_div_Gamma.comp ((differentiable_id.sub_const _).add_const _)
    have h3 : Differentiable ℂ
        (fun w : ℂ ↦ Complex.regularizedHGFun {w - b + 1} {2 - (b : ℂ)} (x : ℂ)) :=
      (differentiable_regularizedHGFun_left (2 - (b : ℂ)) (x : ℂ)).comp
        ((differentiable_id.sub_const _).add_const _)
    exact
      (((h1.mul h2).sub ((h3.const_mul _).mul Complex.differentiable_one_div_Gamma)).const_mul _)
  have hg_ana : AnalyticOnNhd ℂ g U := hg_diff.differentiableOn.analyticOnNhd hU_open
  have hb_int : ∀ k : ℤ, b ≠ k := fun k h ↦ by
    rcases le_or_gt k 1 with hk | hk
    · have : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      linarith
    · have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
  let t₀ : ℝ := b / 2
  have ht₀_mem : (t₀ : ℂ) ∈ U := by dsimp [U, t₀]; simp; linarith
  have hfreq : ∃ᶠ w in 𝓝[≠] (t₀ : ℂ), f w = g w := by
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨u, hu_open, ht₀u, hus⟩ := mem_nhdsWithin.mp hs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu_open (t₀ : ℂ) ht₀u
    let δ : ℝ := min (ε / 2) ((2 - b) / 4)
    have hδ : 0 < δ := lt_min (half_pos hε) (by linarith)
    refine ⟨((t₀ + δ : ℝ) : ℂ), hus ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show ((t₀ + δ : ℝ) : ℂ) - (t₀ : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith
    · dsimp only [f, g]
      have huC : Complex.kummerU ((t₀ + δ : ℝ) : ℂ) (b : ℂ) (x : ℂ) =
          (((Complex.kummerU ((t₀ + δ : ℝ) : ℂ) (b : ℂ) (x : ℂ)).re : ℝ) : ℂ) :=
        Complex.ext rfl (by simpa using Complex.kummerU_ofReal_im (t₀ + δ) b x)
      rw [huC, kummerU_connection_real_on_Ioo hb1 hb2
        (by dsimp [t₀, δ]; linarith [min_le_right (ε / 2) ((2 - b) / 4)])
        (by dsimp [t₀, δ]; linarith [min_le_right (ε / 2) ((2 - b) / 4)]) hx]
      push_cast [← Real.complex_kummerM_ofReal]
      have hmod := tricomiRegModel_eq_kummerM_sum (t₀ + δ) hb_int hx
      dsimp only [tricomiRegModel] at hmod
      push_cast at hmod
      simpa only [div_eq_mul_inv] using hmod.symm
  have heq := hf_ana.eqOn_of_preconnected_of_frequently_eq hg_ana
    (convex_halfSpace_re_gt 0).isPreconnected ht₀_mem hfreq ha
  dsimp only [f, g, tricomiRegModel] at heq
  simp only [div_eq_mul_inv] at heq ⊢
  exact heq

private lemma ascPochhammer_succ_eval_eq_mul (a : ℂ) (n : ℕ) :
    (ascPochhammer ℂ (n + 1)).eval a = a * (ascPochhammer ℂ n).eval (a + 1) := by
  have h1' : (Polynomial.X + 1 : Polynomial ℂ) =
      (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1',
    ascPochhammer_eval_comp]
  simp

private lemma regularizedHGFun_singleton_sub_mul_add_one (a b z : ℂ) :
    Complex.regularizedHGFun {a} {b} z - a * Complex.regularizedHGFun {a + 1} {b + 1} z =
      (b - a) * Complex.regularizedHGFun {a} {b + 1} z := by
  have h1 := Complex.hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z
  have h2 := (Complex.hasSum_regularizedHGFun (a := {a + 1}) (b := {b + 1}) (by simp) z).mul_left a
  have h3 :=
    (Complex.hasSum_regularizedHGFun (a := {a}) (b := {b + 1}) (by simp) z).mul_left (b - a)
  refine (h1.sub h2).unique (h3.congr_fun fun n ↦ ?_)
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton]
  have hpoch : a * (ascPochhammer ℂ n).eval (a + 1) = (ascPochhammer ℂ n).eval a * (a + n) := by
    rw [← ascPochhammer_succ_eval_eq_mul, ascPochhammer_succ_eval]
  have hG : (Complex.Gamma (b + n))⁻¹ = (b + n) * (Complex.Gamma (b + 1 + n))⁻¹ := by
    rw [show b + 1 + n = b + n + 1 by ring]
    exact Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b + n)
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  calc (ascPochhammer ℂ n).eval a / ((n ! : ℂ) * Complex.Gamma (b + n)) * z ^ n -
        a * ((ascPochhammer ℂ n).eval (a + 1) / ((n ! : ℂ) * Complex.Gamma (b + 1 + n)) * z ^ n)
      = ((ascPochhammer ℂ n).eval a * (n ! : ℂ)⁻¹ * (Complex.Gamma (b + n))⁻¹ -
          (a * (ascPochhammer ℂ n).eval (a + 1)) * (n ! : ℂ)⁻¹ *
            (Complex.Gamma (b + 1 + n))⁻¹) * z ^ n := by ring
    _ = ((ascPochhammer ℂ n).eval a * (n ! : ℂ)⁻¹ * ((b + n) * (Complex.Gamma (b + 1 + n))⁻¹) -
          ((ascPochhammer ℂ n).eval a * (a + n)) * (n ! : ℂ)⁻¹ *
            (Complex.Gamma (b + 1 + n))⁻¹) * z ^ n := by rw [hG, hpoch]
    _ = (b - a) *
          ((ascPochhammer ℂ n).eval a / ((n ! : ℂ) * Complex.Gamma (b + 1 + n)) * z ^ n) := by
          field_simp [hn_ne]; ring

private lemma regularizedHGFun_singleton_add_one_sub_self (a b z : ℂ) :
    Complex.regularizedHGFun {a + 1} {b} z - Complex.regularizedHGFun {a} {b} z =
      z * Complex.regularizedHGFun {a + 1} {b + 1} z := by
  have h1 := Complex.hasSum_regularizedHGFun (a := {a + 1}) (b := {b}) (by simp) z
  have h2 := Complex.hasSum_regularizedHGFun (a := {a}) (b := {b}) (by simp) z
  have h3 := (Complex.hasSum_regularizedHGFun (a := {a + 1}) (b := {b + 1}) (by simp) z).mul_left z
  have hsub := h1.sub h2
  rw [← hasSum_nat_add_iff' 1] at hsub
  simp only [Finset.range_one, Finset.sum_singleton, Complex.regularizedHGFunCoeff,
    Multiset.map_singleton, Multiset.prod_singleton, ascPochhammer_zero, Polynomial.eval_one,
    Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero, mul_one, sub_self, sub_zero] at hsub
  refine hsub.unique (h3.congr_fun fun n ↦ ?_)
  simp only [Complex.regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton]
  have hpoch : (ascPochhammer ℂ (n + 1)).eval (a + 1) - (ascPochhammer ℂ (n + 1)).eval a =
      ((n : ℂ) + 1) * (ascPochhammer ℂ n).eval (a + 1) := by
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval_eq_mul]; ring
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  have hfact : ((n + 1)! : ℂ) = ((n : ℂ) + 1) * (n ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hb_eq : b + ((n + 1 : ℕ) : ℂ) = b + 1 + n := by push_cast; ring
  calc (ascPochhammer ℂ (n + 1)).eval (a + 1) / (((n + 1)! : ℂ) * Complex.Gamma (b + ↑(n + 1))) *
          z ^ (n + 1) -
        (ascPochhammer ℂ (n + 1)).eval a / (((n + 1)! : ℂ) * Complex.Gamma (b + ↑(n + 1))) *
          z ^ (n + 1)
      = ((ascPochhammer ℂ (n + 1)).eval (a + 1) - (ascPochhammer ℂ (n + 1)).eval a) /
          (((n + 1)! : ℂ) * Complex.Gamma (b + ↑(n + 1))) * z ^ (n + 1) := by ring
    _ = z * ((ascPochhammer ℂ n).eval (a + 1) / ((n ! : ℂ) * Complex.Gamma (b + 1 + n)) *
          z ^ n) := by
          rw [hpoch, hfact, hb_eq, pow_succ']; field_simp [hn1]

private lemma tricomiRegModel_sub_one_second (a : ℂ) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    tricomiRegModel a (b - 1) x = tricomiRegModel a b x - a * tricomiRegModel (a + 1) b x := by
  dsimp only [tricomiRegModel]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hsin : ((Real.pi / Real.sin (Real.pi * (b - 1)) : ℝ) : ℂ) =
      -((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) := by
    rw [show Real.pi * (b - 1) = Real.pi * b - Real.pi by ring, Real.sin_sub_pi, div_neg,
      Complex.ofReal_neg]
  have h1 : Complex.regularizedHGFun {a} {(b : ℂ)} (x : ℂ) / Complex.Gamma (a - b + 1) -
      a * (Complex.regularizedHGFun {a + 1} {(b : ℂ)} (x : ℂ) / Complex.Gamma (a + 1 - b + 1)) =
      -(Complex.regularizedHGFun {a} {((b - 1 : ℝ) : ℂ)} (x : ℂ) /
        Complex.Gamma (a - ((b - 1 : ℝ) : ℂ) + 1)) := by
    have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a - b + 1)
    have hreg := regularizedHGFun_singleton_sub_mul_add_one a ((b : ℂ) - 1) (x : ℂ)
    rw [sub_add_cancel] at hreg
    have harg1 : a + 1 - b + 1 = a - b + 1 + 1 := by ring
    have harg2 : a - ((b - 1 : ℝ) : ℂ) + 1 = a - b + 1 + 1 := by push_cast; ring
    have hb_cast : ((b - 1 : ℝ) : ℂ) = (b : ℂ) - 1 := by push_cast; rfl
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, harg1, harg2, hb_cast, hG]
    linear_combination (Complex.Gamma (a - b + 1 + 1))⁻¹ * hreg
  have h2 : (x : ℂ) ^ (1 - (b : ℂ)) *
        Complex.regularizedHGFun {a - b + 1} {2 - (b : ℂ)} (x : ℂ) / Complex.Gamma a -
      a * ((x : ℂ) ^ (1 - (b : ℂ)) *
        Complex.regularizedHGFun {a + 1 - b + 1} {2 - (b : ℂ)} (x : ℂ) / Complex.Gamma (a + 1)) =
      -((x : ℂ) ^ (1 - ((b - 1 : ℝ) : ℂ)) *
        Complex.regularizedHGFun {a - ((b - 1 : ℝ) : ℂ) + 1} {2 - ((b - 1 : ℝ) : ℂ)} (x : ℂ) /
        Complex.Gamma a) := by
    have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a
    have hreg := regularizedHGFun_singleton_add_one_sub_self (a - b + 1) (2 - (b : ℂ)) (x : ℂ)
    have hpow : (x : ℂ) ^ (1 - (b : ℂ)) * (x : ℂ) = (x : ℂ) ^ (1 - ((b - 1 : ℝ) : ℂ)) := by
      nth_rw 2 [← Complex.cpow_one (x : ℂ)]
      rw [← Complex.cpow_add _ _ hx0]; congr 1; push_cast; ring
    have ha1 : a - b + 1 + 1 = a + 1 - b + 1 := by ring
    have ha2 : a - ((b - 1 : ℝ) : ℂ) + 1 = a - b + 1 + 1 := by push_cast; ring
    have hb2 : 2 - ((b - 1 : ℝ) : ℂ) = 2 - (b : ℂ) + 1 := by push_cast; ring
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, hG, ← ha1, ha2, hb2]
    calc (x : ℂ) ^ (1 - (b : ℂ)) *
            Complex.regularizedHGFun {a - b + 1} {2 - (b : ℂ)} (x : ℂ) *
              (a * (Complex.Gamma (a + 1))⁻¹) -
          a * ((x : ℂ) ^ (1 - (b : ℂ)) *
            Complex.regularizedHGFun {a - b + 1 + 1} {2 - (b : ℂ)} (x : ℂ) *
              (Complex.Gamma (a + 1))⁻¹)
        = -(a * (Complex.Gamma (a + 1))⁻¹ * (x : ℂ) ^ (1 - (b : ℂ)) *
            (Complex.regularizedHGFun {a - b + 1 + 1} {2 - (b : ℂ)} (x : ℂ) -
              Complex.regularizedHGFun {a - b + 1} {2 - (b : ℂ)} (x : ℂ))) := by ring
      _ = -(a * (Complex.Gamma (a + 1))⁻¹ * ((x : ℂ) ^ (1 - (b : ℂ)) * (x : ℂ)) *
            Complex.regularizedHGFun {a - b + 1 + 1} {2 - (b : ℂ) + 1} (x : ℂ)) := by
            rw [hreg]; ring
      _ = _ := by rw [hpow]; ring
  rw [hsin]
  linear_combination -((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) * (h1 - h2)

private lemma tricomiRegModel_add_one_second (a : ℂ) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    tricomiRegModel a (b + 1) x =
      tricomiRegModel a b x + a * tricomiRegModel (a + 1) (b + 1) x := by
  have h := tricomiRegModel_sub_one_second a (b + 1) hx
  rw [add_sub_cancel_right] at h
  linear_combination -h

private lemma mul_tricomiRegModel_add_one_second (a : ℂ) (b : ℝ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) * tricomiRegModel a (b + 1) x =
      ((x : ℂ) + a) * tricomiRegModel a b x +
        a * ((b : ℂ) - a - 1) * tricomiRegModel (a + 1) b x := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hrel : (x : ℂ) * tricomiRegModel (a + 1) (b + 1) x =
      tricomiRegModel a b x + ((b : ℂ) - a - 1) * tricomiRegModel (a + 1) b x := by
    dsimp only [tricomiRegModel]
    have hsin : ((Real.pi / Real.sin (Real.pi * (b + 1)) : ℝ) : ℂ) =
        -((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) := by
      rw [show Real.pi * (b + 1) = Real.pi * b + Real.pi by ring, Real.sin_add_pi, div_neg,
        Complex.ofReal_neg]
    have h1 : (x : ℂ) * (Complex.regularizedHGFun {a + 1} {((b + 1 : ℝ) : ℂ)} (x : ℂ) /
          Complex.Gamma (a + 1 - ((b + 1 : ℝ) : ℂ) + 1)) =
        -(Complex.regularizedHGFun {a} {(b : ℂ)} (x : ℂ) / Complex.Gamma (a - b + 1) +
          ((b : ℂ) - a - 1) *
            (Complex.regularizedHGFun {a + 1} {(b : ℂ)} (x : ℂ) /
              Complex.Gamma (a + 1 - b + 1))) := by
      have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (a - b + 1)
      have hreg := regularizedHGFun_singleton_add_one_sub_self a (b : ℂ) (x : ℂ)
      have harg1 : a + 1 - ((b + 1 : ℝ) : ℂ) + 1 = a - b + 1 := by push_cast; ring
      have harg2 : a + 1 - b + 1 = a - b + 1 + 1 := by ring
      have hb_cast : ((b + 1 : ℝ) : ℂ) = (b : ℂ) + 1 := by push_cast; rfl
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, harg1, harg2, hb_cast, hG]
      calc (x : ℂ) * (Complex.regularizedHGFun {a + 1} {(b : ℂ) + 1} (x : ℂ) *
              ((a - b + 1) * (Complex.Gamma (a - b + 1 + 1))⁻¹))
            = ((x : ℂ) * Complex.regularizedHGFun {a + 1} {(b : ℂ) + 1} (x : ℂ)) *
                ((a - b + 1) * (Complex.Gamma (a - b + 1 + 1))⁻¹) := by ring
          _ = (Complex.regularizedHGFun {a + 1} {(b : ℂ)} (x : ℂ) -
                Complex.regularizedHGFun {a} {(b : ℂ)} (x : ℂ)) *
                ((a - b + 1) * (Complex.Gamma (a - b + 1 + 1))⁻¹) := by rw [← hreg]
          _ = _ := by ring
    have h2 : (x : ℂ) * ((x : ℂ) ^ (1 - ((b + 1 : ℝ) : ℂ)) *
          Complex.regularizedHGFun {a + 1 - ((b + 1 : ℝ) : ℂ) + 1}
            {2 - ((b + 1 : ℝ) : ℂ)} (x : ℂ) / Complex.Gamma (a + 1)) =
        -(Complex.regularizedHGFun {a - b + 1} {2 - (b : ℂ)} (x : ℂ) *
            (x : ℂ) ^ (1 - (b : ℂ)) / Complex.Gamma a +
          ((b : ℂ) - a - 1) * ((x : ℂ) ^ (1 - (b : ℂ)) *
            Complex.regularizedHGFun {a + 1 - b + 1} {2 - (b : ℂ)} (x : ℂ) /
            Complex.Gamma (a + 1))) := by
      have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one a
      have hreg := regularizedHGFun_singleton_sub_mul_add_one (a - b + 1) (1 - (b : ℂ)) (x : ℂ)
      have hpow : (x : ℂ) * (x : ℂ) ^ (1 - ((b + 1 : ℝ) : ℂ)) = (x : ℂ) ^ (1 - (b : ℂ)) := by
        nth_rw 1 [← Complex.cpow_one (x : ℂ)]
        rw [← Complex.cpow_add _ _ hx0]; congr 1; push_cast; ring
      have ha1 : a + 1 - ((b + 1 : ℝ) : ℂ) + 1 = a - b + 1 := by push_cast; ring
      have ha2 : a + 1 - b + 1 = a - b + 1 + 1 := by ring
      have hb2 : 2 - ((b + 1 : ℝ) : ℂ) = 1 - (b : ℂ) := by push_cast; ring
      have hb2' : 1 - (b : ℂ) + 1 = 2 - (b : ℂ) := by ring
      rw [hb2'] at hreg
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ha1, ha2, hb2, hG]
      calc (x : ℂ) * ((x : ℂ) ^ (1 - ((b + 1 : ℝ) : ℂ)) *
              Complex.regularizedHGFun {a - b + 1} {1 - (b : ℂ)} (x : ℂ) *
              (Complex.Gamma (a + 1))⁻¹)
            = ((x : ℂ) * (x : ℂ) ^ (1 - ((b + 1 : ℝ) : ℂ))) *
                Complex.regularizedHGFun {a - b + 1} {1 - (b : ℂ)} (x : ℂ) *
                (Complex.Gamma (a + 1))⁻¹ := by ring
          _ = (x : ℂ) ^ (1 - (b : ℂ)) *
                Complex.regularizedHGFun {a - b + 1} {1 - (b : ℂ)} (x : ℂ) *
                (Complex.Gamma (a + 1))⁻¹ := by rw [hpow]
          _ = -((x : ℂ) ^ (1 - (b : ℂ)) * (Complex.Gamma (a + 1))⁻¹ *
                (a * Complex.regularizedHGFun {a - b + 1} {2 - (b : ℂ)} (x : ℂ) +
                  ((b : ℂ) - a - 1) *
                    Complex.regularizedHGFun {a - b + 1 + 1} {2 - (b : ℂ)} (x : ℂ))) := by
                linear_combination
                  ((x : ℂ) ^ (1 - (b : ℂ)) * (Complex.Gamma (a + 1))⁻¹) * hreg
          _ = _ := by ring
    rw [hsin]
    calc (x : ℂ) * (-((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) *
            (Complex.regularizedHGFun {a + 1} {((b + 1 : ℝ) : ℂ)} (x : ℂ) /
                Complex.Gamma (a + 1 - ((b + 1 : ℝ) : ℂ) + 1) -
              (x : ℂ) ^ (1 - ((b + 1 : ℝ) : ℂ)) *
                Complex.regularizedHGFun {a + 1 - ((b + 1 : ℝ) : ℂ) + 1}
                  {2 - ((b + 1 : ℝ) : ℂ)} (x : ℂ) / Complex.Gamma (a + 1)))
          = -((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) *
              ((x : ℂ) * (Complex.regularizedHGFun {a + 1} {((b + 1 : ℝ) : ℂ)} (x : ℂ) /
                Complex.Gamma (a + 1 - ((b + 1 : ℝ) : ℂ) + 1))) +
            ((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) *
              ((x : ℂ) * ((x : ℂ) ^ (1 - ((b + 1 : ℝ) : ℂ)) *
                Complex.regularizedHGFun {a + 1 - ((b + 1 : ℝ) : ℂ) + 1}
                  {2 - ((b + 1 : ℝ) : ℂ)} (x : ℂ) / Complex.Gamma (a + 1))) := by ring
        _ = _ := by rw [h1, h2]; ring
  rw [tricomiRegModel_add_one_second a b hx, mul_add, ← mul_assoc, mul_comm (x : ℂ) a,
    mul_assoc, hrel]
  ring

private lemma kummerU_eq_tricomiRegModel_of_add_nat {b₀ x : ℝ} (hb1 : 1 < b₀) (hb2 : b₀ < 2)
    (hx : 0 < x) (n : ℕ) :
    ∀ {a : ℂ}, 0 < a.re → Complex.kummerU a ((b₀ + n : ℝ) : ℂ) (x : ℂ) =
      tricomiRegModel a (b₀ + n) x := by
  induction n with
  | zero =>
    intro a ha
    simpa using kummerU_eq_regularizedHGFun_of_Ioo ha hb1 hb2 hx
  | succ n ih =>
    intro a ha
    have ha1 : 0 < (a + 1).re := by simp; linarith
    have hxC : 0 < ((x : ℂ)).re := by simpa using hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hb_eq : ((b₀ + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) = ((b₀ + n : ℝ) : ℂ) + 1 := by push_cast; ring
    have hmul : (x : ℂ) * Complex.kummerU a ((b₀ + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) (x : ℂ) =
        (x : ℂ) * tricomiRegModel a (b₀ + ((n + 1 : ℕ) : ℝ)) x := by
      rw [hb_eq, Complex.mul_kummerU_add_one_second ha ((b₀ + n : ℝ) : ℂ) hxC,
        ih ha, ih ha1, show b₀ + ((n + 1 : ℕ) : ℝ) = (b₀ + n) + 1 by push_cast; ring,
        mul_tricomiRegModel_add_one_second a (b₀ + n) hx]
    exact mul_left_cancel₀ hx0 hmul

private lemma kummerU_eq_tricomiRegModel_of_sub_nat {b₀ x : ℝ} (hb1 : 1 < b₀) (hb2 : b₀ < 2)
    (hx : 0 < x) (n : ℕ) :
    ∀ {a : ℂ}, 0 < a.re → Complex.kummerU a ((b₀ - n : ℝ) : ℂ) (x : ℂ) =
      tricomiRegModel a (b₀ - n) x := by
  induction n with
  | zero =>
    intro a ha
    simpa using kummerU_eq_regularizedHGFun_of_Ioo ha hb1 hb2 hx
  | succ n ih =>
    intro a ha
    have ha1 : 0 < (a + 1).re := by simp; linarith
    have hxC : 0 < ((x : ℂ)).re := by simpa using hx
    have hb_eq : ((b₀ - ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) = ((b₀ - n : ℝ) : ℂ) - 1 := by push_cast; ring
    rw [hb_eq, Complex.kummerU_sub_one_second ha ((b₀ - n : ℝ) : ℂ) hxC,
      ih ha, ih ha1, show b₀ - ((n + 1 : ℕ) : ℝ) = (b₀ - n) - 1 by push_cast; ring,
      tricomiRegModel_sub_one_second a (b₀ - n) hx]

/-- **Tricomi–Kummer regularized connection formula**: for `0 < a.re`, any non-integer real `b`
(`∀ k : ℤ, b ≠ k`), and `0 < x`,
`U(a, b, x) = (π / sin (π * b)) *`
`(₁F̃₁(a; b; x) / Γ(a - b + 1) - x ^ (1 - b) * ₁F̃₁(a - b + 1; 2 - b; x) / Γ(a))`. -/
theorem Complex.kummerU_eq_regularizedHGFun {a : ℂ} (ha : 0 < a.re) {b : ℝ}
    (hb : ∀ k : ℤ, b ≠ k) {x : ℝ} (hx : 0 < x) :
    Complex.kummerU a (b : ℂ) (x : ℂ) =
      ((Real.pi / Real.sin (Real.pi * b) : ℝ) : ℂ) *
        (Complex.regularizedHGFun {a} {(b : ℂ)} (x : ℂ) /
            Complex.Gamma (a - b + 1) -
          (x : ℂ) ^ (1 - (b : ℂ)) *
            Complex.regularizedHGFun {a - b + 1} {2 - (b : ℂ)} (x : ℂ) /
            Complex.Gamma a) := by
  let b₀ : ℝ := Int.fract b + 1
  have hb_ne_floor : b ≠ ⌊b⌋ := hb ⌊b⌋
  have hb_gt_floor : (⌊b⌋ : ℝ) < b :=
    lt_of_le_of_ne (Int.floor_le b) (Ne.symm hb_ne_floor)
  have hb1 : 1 < b₀ := by
    have : 0 < Int.fract b := Int.fract_pos.mpr hb_ne_floor
    dsimp [b₀]; linarith
  have hb2 : b₀ < 2 := by
    have : Int.fract b < 1 := Int.fract_lt_one b
    dsimp [b₀]; linarith
  let d : ℤ := ⌊b⌋ - 1
  have hb_repr : b = b₀ + (d : ℝ) := by
    dsimp [b₀, d]; push_cast
    linarith [Int.fract_add_floor b]
  rcases le_or_gt 0 d with hd | hd
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hd
    have hb_add : b = b₀ + (n : ℝ) := by rw [hb_repr, hn]; push_cast; rfl
    have h := kummerU_eq_tricomiRegModel_of_add_nat hb1 hb2 hx n ha
    rwa [← hb_add] at h
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, d = -(n : ℤ) := ⟨(-d).toNat, by omega⟩
    have hb_sub : b = b₀ - (n : ℝ) := by rw [hb_repr, hn]; push_cast; ring
    have h := kummerU_eq_tricomiRegModel_of_sub_nat hb1 hb2 hx n ha
    rwa [← hb_sub] at h

/-- **Tricomi–Kummer connection formula (complex Kummer `M` form)**: for real `0 < a`, non-integer
`b : ℝ` (`∀ k : ℤ, b ≠ k`), and `0 < x`,
`U(a, b, x) = (Γ(1 - b) / Γ(a - b + 1)) * M(a, b, x) +`
`(Γ(b - 1) / Γ(a)) * x ^ (1 - b) * M(a - b + 1, 2 - b, x)`. -/
theorem Complex.kummerU_connection_kummerM {a : ℝ} (ha : 0 < a) {b : ℝ}
    (hb : ∀ k : ℤ, b ≠ k) {x : ℝ} (hx : 0 < x) :
    Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ) =
      ((Real.Gamma (1 - b) / Real.Gamma (a - b + 1) : ℝ) : ℂ) *
          Complex.kummerM (a : ℂ) (b : ℂ) (x : ℂ) +
        ((Real.Gamma (b - 1) / Real.Gamma a : ℝ) : ℂ) *
          ((x ^ (1 - b) : ℝ) : ℂ) *
          Complex.kummerM ((a - b + 1 : ℝ) : ℂ) ((2 - b : ℝ) : ℂ) (x : ℂ) := by
  rw [Complex.kummerU_eq_regularizedHGFun (by simpa using ha) hb hx]
  exact tricomiRegModel_eq_kummerM_sum a hb hx

/-- **Tricomi–Kummer connection formula (real form)**: for real `0 < a`, non-integer `b : ℝ`
(`∀ k : ℤ, b ≠ k`), and `0 < x`,
`(Complex.kummerU a b x).re = (Γ(1 - b) / Γ(a - b + 1)) * M(a, b, x) +`
`(Γ(b - 1) / Γ(a)) * x ^ (1 - b) * M(a - b + 1, 2 - b, x)`. -/
theorem Real.kummerU_connection_kummerM {a : ℝ} (ha : 0 < a) {b : ℝ}
    (hb : ∀ k : ℤ, b ≠ k) {x : ℝ} (hx : 0 < x) :
    (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re =
      (Real.Gamma (1 - b) / Real.Gamma (a - b + 1)) * Real.kummerM a b x +
        (Real.Gamma (b - 1) / Real.Gamma a) * x ^ (1 - b) *
          Real.kummerM (a - b + 1) (2 - b) x := by
  have h := congrArg Complex.re (Complex.kummerU_connection_kummerM ha hb hx)
  rw [h, Real.kummerM_def, Real.kummerM_def, mul_assoc]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  ring

end ConnectionFormula

/-! ### Part 4: Small-Argument Two-Term Asymptotics and Non-Vacuity Witnesses -/

section SmallArgumentAsymptotics

private lemma tendsto_kummerM_sub_one_div_nhdsNE_zero (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    Tendsto (fun z : ℂ ↦ (Complex.kummerM a b z - 1) / z) (𝓝[≠] 0) (𝓝 (a / b)) := by
  have hd := Complex.hasDerivAt_kummerM a hb 0
  rw [Complex.kummerM_zero_right, mul_one] at hd
  simpa [div_eq_inv_mul] using hd.tendsto_slope_zero

private lemma tendsto_real_kummerM_sub_one_div_nhdsGT (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) :
    Tendsto (fun x : ℝ ↦ (Real.kummerM a b x - 1) / x) (𝓝[>] 0) (𝓝 (a / b)) := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hb n
  have hC := tendsto_kummerM_sub_one_div_nhdsNE_zero (a : ℂ) hbC
  have hmap : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ Complex.ofReal_ne_zero.mpr hx.ne'⟩
  have hre := Complex.continuous_re.continuousAt.tendsto.comp (hC.comp hmap)
  simp only [Function.comp_def, ← Complex.ofReal_div, Complex.ofReal_re] at hre
  refine hre.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [Real.complex_kummerM_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    ← Complex.ofReal_div, Complex.ofReal_re]

/-- **Complex small-argument two-term asymptotic expansion for Tricomi's `U`**: for real `0 < a`
and non-integer `b : ℝ` (`∀ k : ℤ, b ≠ k`),
`(U(a, b, x) - (Γ(1 - b) / Γ(a - b + 1) + (Γ(b - 1) / Γ(a)) * x ^ (1 - b))) / x ^ min 1 (2 - b)`
converges as `x → 0⁺` to `(Γ(1 - b) / Γ(a - b + 1)) * (a / b)` when `b < 1` and to
`(Γ(b - 1) / Γ(a)) * ((a - b + 1) / (2 - b))` when `1 < b`. -/
theorem Complex.tendsto_kummerU_sub_connection_div {a : ℝ} (ha : 0 < a) {b : ℝ}
    (hb : ∀ k : ℤ, b ≠ k) :
    Tendsto (fun x : ℝ ↦
        (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ) -
          (((Real.Gamma (1 - b) / Real.Gamma (a - b + 1) : ℝ) : ℂ) +
            ((Real.Gamma (b - 1) / Real.Gamma a : ℝ) : ℂ) * ((x ^ (1 - b) : ℝ) : ℂ))) /
          ((x ^ min 1 (2 - b) : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (if b < 1 then (((Real.Gamma (1 - b) / Real.Gamma (a - b + 1)) * (a / b) : ℝ) : ℂ)
        else (((Real.Gamma (b - 1) / Real.Gamma a) * ((a - b + 1) / (2 - b)) : ℝ) : ℂ))) := by
  have hb_nat : ∀ n : ℕ, b + n ≠ 0 := fun n h ↦ hb (-(n : ℤ)) (by push_cast; linarith)
  have hb2_nat : ∀ n : ℕ, (2 - b) + n ≠ 0 := fun n h ↦ hb ((n : ℤ) + 2) (by push_cast; linarith)
  have hM1 := tendsto_real_kummerM_sub_one_div_nhdsGT a hb_nat
  have hM2 := tendsto_real_kummerM_sub_one_div_nhdsGT (a - b + 1) hb2_nat
  let c₁ : ℝ := Real.Gamma (1 - b) / Real.Gamma (a - b + 1)
  let c₂ : ℝ := Real.Gamma (b - 1) / Real.Gamma a
  have hb_ne1 : b ≠ 1 := fun h ↦ hb 1 (by simpa using h)
  have hp_zero : ∀ {q : ℝ}, 0 < q → Tendsto (fun x : ℝ ↦ x ^ q) (𝓝[>] 0) (𝓝 0) :=
    fun {q} hq ↦ by
      simpa [Real.zero_rpow hq.ne'] using
        (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.mono_left nhdsWithin_le_nhds
  have hreal_lim : Tendsto (fun x : ℝ ↦
      c₁ * (x ^ (1 - min 1 (2 - b)) * ((Real.kummerM a b x - 1) / x)) +
      c₂ * (x ^ ((2 - b) - min 1 (2 - b)) * ((Real.kummerM (a - b + 1) (2 - b) x - 1) / x)))
      (𝓝[>] 0)
      (𝓝 (if b < 1 then c₁ * (a / b) else c₂ * ((a - b + 1) / (2 - b)))) := by
    rcases lt_or_gt_of_ne hb_ne1 with hlt | hgt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      have hmin : min 1 (2 - b) = 1 := min_eq_left (by linarith)
      have h1 : Tendsto (fun x : ℝ ↦ c₁ * (x ^ (1 - min 1 (2 - b)) *
          ((Real.kummerM a b x - 1) / x))) (𝓝[>] 0) (𝓝 (c₁ * (a / b))) := by
        refine (hM1.const_mul c₁).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x _
        rw [hmin, sub_self, Real.rpow_zero, one_mul]
      have h2 : Tendsto (fun x : ℝ ↦ c₂ * (x ^ ((2 - b) - min 1 (2 - b)) *
          ((Real.kummerM (a - b + 1) (2 - b) x - 1) / x))) (𝓝[>] 0) (𝓝 0) := by
        have hp : Tendsto (fun x : ℝ ↦ x ^ ((2 - b) - min 1 (2 - b))) (𝓝[>] 0) (𝓝 0) := by
          rw [hmin]; exact hp_zero (by linarith)
        simpa using (hp.mul hM2).const_mul c₂
      simpa only [add_zero] using h1.add h2
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hgt.le))]
      have hmin : min 1 (2 - b) = 2 - b := min_eq_right (by linarith)
      have h1 : Tendsto (fun x : ℝ ↦ c₁ * (x ^ (1 - min 1 (2 - b)) *
          ((Real.kummerM a b x - 1) / x))) (𝓝[>] 0) (𝓝 0) := by
        have hp : Tendsto (fun x : ℝ ↦ x ^ (1 - min 1 (2 - b))) (𝓝[>] 0) (𝓝 0) := by
          rw [hmin]; exact hp_zero (by linarith)
        simpa using (hp.mul hM1).const_mul c₁
      have h2 : Tendsto (fun x : ℝ ↦ c₂ * (x ^ ((2 - b) - min 1 (2 - b)) *
          ((Real.kummerM (a - b + 1) (2 - b) x - 1) / x))) (𝓝[>] 0)
          (𝓝 (c₂ * ((a - b + 1) / (2 - b)))) := by
        refine (hM2.const_mul c₂).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x _
        rw [hmin, sub_self, Real.rpow_zero, one_mul]
      simpa only [zero_add] using h1.add h2
  have hC_lim := (Complex.continuous_ofReal.tendsto _).comp hreal_lim
  simp only [Function.comp_def] at hC_lim
  rw [apply_ite (fun r : ℝ ↦ (r : ℂ))] at hC_lim
  refine hC_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have huC : Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ) =
      (((Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simpa using Complex.kummerU_ofReal_im a b x)
  let m : ℝ := min 1 (2 - b)
  have hxm_ne : x ^ m ≠ 0 := (Real.rpow_pos_of_pos hx m).ne'
  have hp1 : x ^ (1 - m) * x ^ m = x := by
    rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
  have hp2 : x ^ ((2 - b) - m) * x ^ m = x ^ (1 - b) * x := by
    rw [← Real.rpow_add hx, show (2 - b) - m + m = (1 - b) + 1 by ring,
      Real.rpow_add hx, Real.rpow_one]
  have hreal_eq : c₁ * (x ^ (1 - m) * ((Real.kummerM a b x - 1) / x)) +
      c₂ * (x ^ ((2 - b) - m) * ((Real.kummerM (a - b + 1) (2 - b) x - 1) / x)) =
      (c₁ * Real.kummerM a b x + c₂ * x ^ (1 - b) * Real.kummerM (a - b + 1) (2 - b) x -
        (c₁ + c₂ * x ^ (1 - b))) / x ^ m := by
    rw [eq_div_iff hxm_ne]
    have hmul1 : x ^ (1 - m) * ((Real.kummerM a b x - 1) / x) * x ^ m = Real.kummerM a b x - 1 := by
      calc x ^ (1 - m) * ((Real.kummerM a b x - 1) / x) * x ^ m
          = (x ^ (1 - m) * x ^ m) * ((Real.kummerM a b x - 1) / x) := by ring
        _ = x * ((Real.kummerM a b x - 1) / x) := by rw [hp1]
        _ = Real.kummerM a b x - 1 := mul_div_cancel₀ _ hx.ne'
    have hmul2 : x ^ ((2 - b) - m) * ((Real.kummerM (a - b + 1) (2 - b) x - 1) / x) * x ^ m =
        x ^ (1 - b) * (Real.kummerM (a - b + 1) (2 - b) x - 1) := by
      calc x ^ ((2 - b) - m) * ((Real.kummerM (a - b + 1) (2 - b) x - 1) / x) * x ^ m
          = (x ^ ((2 - b) - m) * x ^ m) * ((Real.kummerM (a - b + 1) (2 - b) x - 1) / x) := by ring
        _ = x ^ (1 - b) * (x * ((Real.kummerM (a - b + 1) (2 - b) x - 1) / x)) := by
            rw [hp2]; ring
        _ = x ^ (1 - b) * (Real.kummerM (a - b + 1) (2 - b) x - 1) := by
            rw [mul_div_cancel₀ _ hx.ne']
    linear_combination c₁ * hmul1 + c₂ * hmul2
  rw [huC, Real.kummerU_connection_kummerM ha hb hx]
  exact_mod_cast hreal_eq

/-- **Real small-argument two-term asymptotic expansion for Tricomi's `U`**: for real `0 < a`
and non-integer `b : ℝ` (`∀ k : ℤ, b ≠ k`),
`((Complex.kummerU a b x).re - (Γ(1 - b) / Γ(a - b + 1) + (Γ(b - 1) / Γ(a)) * x ^ (1 - b))) /`
`x ^ min 1 (2 - b)` converges as `x → 0⁺` to `(Γ(1 - b) / Γ(a - b + 1)) * (a / b)` when `b < 1`
and to `(Γ(b - 1) / Γ(a)) * ((a - b + 1) / (2 - b))` when `1 < b`. -/
theorem Real.tendsto_kummerU_sub_connection_nhdsGT {a : ℝ} (ha : 0 < a) {b : ℝ}
    (hb : ∀ k : ℤ, b ≠ k) :
    Tendsto (fun x : ℝ ↦
        ((Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re -
          (Real.Gamma (1 - b) / Real.Gamma (a - b + 1) +
            (Real.Gamma (b - 1) / Real.Gamma a) * x ^ (1 - b))) /
          x ^ min 1 (2 - b))
      (𝓝[>] 0)
      (𝓝 (if b < 1 then (Real.Gamma (1 - b) / Real.Gamma (a - b + 1)) * (a / b)
        else (Real.Gamma (b - 1) / Real.Gamma a) * ((a - b + 1) / (2 - b)))) := by
  have hC := Complex.tendsto_kummerU_sub_connection_div ha hb
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hC
  simp only [Function.comp_def, ← apply_ite (fun r : ℝ ↦ (r : ℂ)), Complex.ofReal_re] at hre
  refine hre.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  have hu_im : (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).im = 0 :=
    Complex.kummerU_ofReal_im a b x
  have hc : Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ) -
      (((Real.Gamma (1 - b) / Real.Gamma (a - b + 1) : ℝ) : ℂ) +
        ((Real.Gamma (b - 1) / Real.Gamma a : ℝ) : ℂ) * ((x ^ (1 - b) : ℝ) : ℂ)) =
      (((Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re -
        (Real.Gamma (1 - b) / Real.Gamma (a - b + 1) +
          (Real.Gamma (b - 1) / Real.Gamma a) * x ^ (1 - b)) : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simp [hu_im])
  rw [hc, ← Complex.ofReal_div, Complex.ofReal_re]

/-- **Boundary-layer pair small-argument asymptotic for `1 < b`**: for real `0 < a`, `1 < b`, and
`c : ℝ`,
`x ^ (b - 1) * ((U(a, b, x)).re + c * (U(a + 1, b, x)).re) → (Γ(b - 1) / Γ(a)) * (1 + c / a)`
as `x → 0⁺`. -/
theorem Real.tendsto_rpow_mul_kummerU_pair_nhdsGT {a b : ℝ} (ha : 0 < a) (hb : 1 < b) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (b - 1) *
        ((Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re +
          c * (Complex.kummerU ((a + 1 : ℝ) : ℂ) (b : ℂ) (x : ℂ)).re))
      (𝓝[>] 0)
      (𝓝 ((Real.Gamma (b - 1) / Real.Gamma a) * (1 + c / a))) := by
  have h1 := Real.tendsto_rpow_mul_kummerU_re_nhdsGT ha hb
  have h2 :=
    (Real.tendsto_rpow_mul_kummerU_re_nhdsGT (a := a + 1) (by linarith) hb).const_mul c
  have hsum := h1.add h2
  rw [Real.Gamma_add_one ha.ne'] at hsum
  have hlim : Real.Gamma (b - 1) / Real.Gamma a + c * (Real.Gamma (b - 1) / (a * Real.Gamma a)) =
      (Real.Gamma (b - 1) / Real.Gamma a) * (1 + c / a) := by
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    field_simp [ha.ne', hGa]
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  ring

/-- **Boundary-layer pair small-argument asymptotic for `b < 1`**: for real `0 < a`, non-integer
`b < 1` (`∀ k : ℤ, b ≠ k`), and `c : ℝ`,
`(U(a, b, x)).re + c * (U(a + 1, b, x)).re → (Γ(1 - b) / Γ(a - b + 1)) * (1 + c / (a - b + 1))`
as `x → 0⁺`. -/
theorem Real.tendsto_kummerU_pair_small_argument {a b : ℝ} (ha : 0 < a) (hb : ∀ k : ℤ, b ≠ k)
    (hb1 : b < 1) (c : ℝ) :
    Tendsto (fun x : ℝ ↦
        (Complex.kummerU (a : ℂ) (b : ℂ) (x : ℂ)).re +
          c * (Complex.kummerU ((a + 1 : ℝ) : ℂ) (b : ℂ) (x : ℂ)).re)
      (𝓝[>] 0)
      (𝓝 ((Real.Gamma (1 - b) / Real.Gamma (a - b + 1)) * (1 + c / (a - b + 1)))) := by
  have hb_nat : ∀ n : ℕ, b + n ≠ 0 := fun n h ↦ hb (-(n : ℤ)) (by push_cast; linarith)
  have hb2_nat : ∀ n : ℕ, (2 - b) + n ≠ 0 := fun n h ↦ hb ((n : ℤ) + 2) (by push_cast; linarith)
  have hsingle : ∀ α : ℝ, 0 < α →
      Tendsto (fun x : ℝ ↦ (Complex.kummerU (α : ℂ) (b : ℂ) (x : ℂ)).re)
        (𝓝[>] 0) (𝓝 (Real.Gamma (1 - b) / Real.Gamma (α - b + 1))) := by
    intro α hα
    have hM1 : Tendsto (Real.kummerM α b) (𝓝[>] 0) (𝓝 1) := by
      simpa [Real.kummerM_zero_right] using
        ((Real.continuous_kummerM α hb_nat).tendsto 0).mono_left nhdsWithin_le_nhds
    have hM2 : Tendsto (Real.kummerM (α - b + 1) (2 - b)) (𝓝[>] 0) (𝓝 1) := by
      simpa [Real.kummerM_zero_right] using
        ((Real.continuous_kummerM (α - b + 1) hb2_nat).tendsto 0).mono_left nhdsWithin_le_nhds
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (1 - b)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : 1 - b ≠ 0)] using
        (Real.continuousAt_rpow_const 0 (1 - b) (Or.inr (by linarith))).tendsto.mono_left
          nhdsWithin_le_nhds
    have hsum := (hM1.const_mul (Real.Gamma (1 - b) / Real.Gamma (α - b + 1))).add
      ((hpow.mul hM2).const_mul (Real.Gamma (b - 1) / Real.Gamma α))
    simp only [mul_one, mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Real.kummerU_connection_kummerM hα hb hx]; ring
  have hsum := (hsingle a ha).add ((hsingle (a + 1) (by linarith)).const_mul c)
  have hab_ne : a - b + 1 ≠ 0 := by linarith
  have hΓ_ne : Real.Gamma (a - b + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [show (a + 1) - b + 1 = (a - b + 1) + 1 by ring, Real.Gamma_add_one hab_ne] at hsum
  have hlim : Real.Gamma (1 - b) / Real.Gamma (a - b + 1) +
      c * (Real.Gamma (1 - b) / ((a - b + 1) * Real.Gamma (a - b + 1))) =
      (Real.Gamma (1 - b) / Real.Gamma (a - b + 1)) * (1 + c / (a - b + 1)) := by
    field_simp [hab_ne, hΓ_ne]
  rwa [hlim] at hsum

/-- **Concrete witness at `(a, b) = (1, 3 / 2)`**: for `0 < x`,
`(U(1, 3 / 2, x)).re = -2 * M(1, 3 / 2, x) + √π * x ^ (-(1 / 2)) * exp x`. -/
theorem Real.kummerU_three_halves_witness {x : ℝ} (hx : 0 < x) :
    (Complex.kummerU (1 : ℂ) ((3 / 2 : ℝ) : ℂ) (x : ℂ)).re =
      -2 * Real.kummerM 1 (3 / 2) x + Real.sqrt Real.pi * x ^ (-(1 / 2 : ℝ)) * Real.exp x := by
  have hb : ∀ k : ℤ, (3 / 2 : ℝ) ≠ k := by
    intro k h
    have hk : (3 : ℝ) = 2 * (k : ℝ) := by linarith
    exact absurd (by exact_mod_cast hk : (3 : ℤ) = 2 * k) (by omega)
  have hconn := Real.kummerU_connection_kummerM (a := 1) zero_lt_one hb hx
  norm_num [Real.Gamma_one] at hconn ⊢
  have hG_neg_half : Real.Gamma (-(1 / 2 : ℝ)) = -2 * Real.sqrt Real.pi := by
    have h1 := Real.Gamma_add_one (by norm_num : -(1 / 2 : ℝ) ≠ 0)
    norm_num [Real.Gamma_one_half_eq] at h1
    linarith
  have hM_half : Real.kummerM (1 / 2) (1 / 2) x = Real.exp x :=
    Real.kummerM_self (fun n h ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) x
  rw [hconn, hG_neg_half, Real.Gamma_one_half_eq, hM_half]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp [hsqrt_ne]

/-- **Concrete witness at `(a, b) = (1 / 2, 3 / 2)`**: for `0 < x`,
`(U(1 / 2, 3 / 2, x)).re = x ^ (-(1 / 2))`. -/
theorem Real.kummerU_half_three_halves_witness {x : ℝ} (hx : 0 < x) :
    (Complex.kummerU ((1 / 2 : ℝ) : ℂ) ((3 / 2 : ℝ) : ℂ) (x : ℂ)).re =
      x ^ (-(1 / 2 : ℝ)) := by
  have hb : ∀ k : ℤ, (3 / 2 : ℝ) ≠ k := by
    intro k h
    have hk : (3 : ℝ) = 2 * (k : ℝ) := by linarith
    exact absurd (by exact_mod_cast hk : (3 : ℤ) = 2 * k) (by omega)
  have hconn := Real.kummerU_connection_kummerM (a := 1 / 2) (by norm_num) hb hx
  norm_num [Real.Gamma_zero, Real.kummerM_zero_left] at hconn ⊢
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [hconn, Real.Gamma_one_half_eq, div_self hsqrt_ne, one_mul]

end SmallArgumentAsymptotics

end
