module

public import PaperLib.Analysis.ODE.DelayStability
public import PaperLib.Analysis.ODE.Hayes
public import PaperLib.Analysis.SpecialFunctions.ComplexLambertW
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Shinozaki--Mori Dominance and Delay Stability via the Lambert $W$ Function

This module establishes the Shinozaki--Mori (2006) principal-branch real-part dominance theorem
for the indexed complex branches `Complex.lambertW` ($W_z$), connects the shifted Hayes (1950)
stability threshold to `ODE.hayesTheta` and `ODE.hayesLowerBound` from
`PaperLib.Analysis.ODE.Hayes` for the scalar retarded quasipolynomial
$\lambda + a + b e^{-\lambda \tau} = 0$, computes the first-order derivative at $0$ and positive
divergence of $\mathrm{Re}(W_0(-x))$ as $x \to +\infty$, and bridges these bounds directly to
`ODE.IsDelayAsympStable` and `ODE.forall_re_neg_of_hayesCharFun_eq_zero_iff` on $1 \times 1$
retarded LTI systems.

## Main declarations

* `Complex.lambertWBranchDomain_zero_re_gt_neg_one`: every non-real point $w \in D_0$ satisfies
  $-1 < \mathrm{Re}(w)$.
* `Complex.re_lt_re_lambertW_zero_of_ne`, `Complex.re_le_re_lambertW_zero`,
  `Complex.re_lambertW_le_zero`: Shinozaki--Mori principal-branch real-part dominance (strict off
  the branch cut $(-\infty, -e^{-1})$ and non-strict globally).
* `Complex.add_mul_exp_neg_eq_zero_iff`, `Complex.lambertW_zero_re_pos_ofReal`,
  `Complex.lambertW_zero_re_pos_of_im_pos`: complete root parameterization of
  $\lambda + a + b e^{-\lambda\tau} = 0$ ($\tau > 0$) and positivity on $(0,\infty)$ and
  $i(0,\infty)$.
* `ODE.hayesTheta_neg_mem_Ioo`, `ODE.hayesTheta_neg_spec`, `ODE.neg_hayesLowerBound_neg_eq`,
  `ODE.pi_div_two_lt_neg_hayesLowerBound_neg`: bridge lemmas specializing `ODE.hayesTheta` and
  `ODE.hayesLowerBound` to negative arguments $-a$ ($a > 0$).
* `Complex.re_lambertW_zero_neg_lt_zero_iff`, `Complex.re_lambertW_zero_neg_eq_zero_iff`,
  `Complex.re_lambertW_zero_neg_gt_zero_iff`: Hayes stability threshold $\pi/2$ at level $0$.
* `Complex.lambertW_zero_neg_hayesBoundary`, `Complex.re_lambertW_zero_neg_lt_iff`,
  `Complex.re_lambertW_zero_neg_eq_iff`, `Complex.re_lambertW_zero_neg_gt_iff`: exact shifted
  boundary characterizations at level $a > 0$ in terms of `ODE.hayesLowerBound (-a)` and
  `ODE.hayesTheta (-a)`.
* `Complex.tendsto_re_lambertW_zero_neg_atTop`, `Real.hasStrictDerivAt_lambertW_zero`,
  `Real.hasDerivAt_lambertW_zero`, `Complex.hasDerivAt_lambertW_zero_ofReal_zero`,
  `Complex.tendsto_lambertW_zero_neg_add_div_nhdsGT_zero`: unbounded growth of
  $\mathrm{Re}(W_0(-x))$ and first-order derivative at $0$.
* `ODE.delayCharQuasipoly_finOne`, `ODE.delayCharQuasipoly_finOne_eq`,
  `ODE.delayCharQuasipoly_finOne_eq_neg_hayesCharFun`,
  `ODE.isDelayAsympStable_scalar_iff_hayes`, `ODE.isDelayAsympStable_scalar_iff`,
  `ODE.isDelayAsympStable_scalar_of_zero_neg`, `ODE.isDelayAsympStable_scalar_of_pos_neg`:
  exact Hayes stability characterizations for $1 \times 1$ retarded systems in
  `ODE.IsDelayAsympStable`.
* `Complex.lambertW_zero_neg_pi_div_two`, `Complex.lambertW_zero_neg_pi_div_two_re`,
  `Complex.lambertW_zero_neg_two_re_pos`, `Complex.lambertW_zero_neg_one_re_neg`,
  `Complex.lambertW_zero_I_re_pos`, `ODE.hayesTheta_neg_two_pi_div_three_sqrt_three`,
  `ODE.isDelayAsympStable_scalar_witness`, `ODE.not_isDelayAsympStable_scalar_boundary_witness`:
  concrete numerical and delay-stability witnesses.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Complex

/-! ### Polar helpers and `D₀` lower bound -/

private lemma mul_exp_eq_polar' (w : ℂ) :
    w * exp w =
      ((‖w‖ * Real.exp w.re : ℝ) : ℂ) * exp (((w.im + w.arg : ℝ) : ℂ) * I) := by
  have hw : w = (‖w‖ : ℂ) * exp ((w.arg : ℂ) * I) := (norm_mul_exp_arg_mul_I w).symm
  have hexp : exp w = ((Real.exp w.re : ℝ) : ℂ) * exp ((w.im : ℂ) * I) := by
    conv_lhs => rw [← re_add_im w]
    rw [exp_add, ofReal_exp]
  nth_rw 1 [hw, hexp]
  rw [mul_mul_mul_comm, ← ofReal_mul, ← exp_add]
  congr 2; push_cast; ring

private lemma norm_mul_exp_eq (w : ℂ) : ‖w * exp w‖ = ‖w‖ * Real.exp w.re := by
  rw [norm_mul, norm_exp]

private lemma exp_add_two_pi_int_mul_I' (α : ℝ) (z : ℤ) :
    exp (((α + 2 * (z : ℝ) * Real.pi : ℝ) : ℂ) * I) = exp ((α : ℂ) * I) := by
  rw [show (((α + 2 * (z : ℝ) * Real.pi : ℝ) : ℂ) * I) =
    (α : ℂ) * I + (z : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; ring]
  exact exp_periodic.int_mul z ((α : ℂ) * I)

private lemma im_add_arg_eq_of_mem_branchDomain' {z : ℤ} {w : ℂ}
    (hw : w ∈ lambertWBranchDomain z) (him : w.im ≠ 0) :
    w.im + w.arg = (w * exp w).arg + 2 * (z : ℝ) * Real.pi := by
  have hw0 : w ≠ 0 := fun h ↦ him (by simp [h])
  have hr : 0 < ‖w‖ * Real.exp w.re := mul_pos (norm_pos_iff.mpr hw0) (Real.exp_pos w.re)
  obtain ⟨hlo, hhi⟩ := (mem_lambertWBranchDomain_of_im_ne_zero_iff him).mp hw
  set θ : ℝ := w.im + w.arg
  set α : ℝ := θ - 2 * (z : ℝ) * Real.pi
  have hα : α ∈ Ioc (-Real.pi) Real.pi := ⟨by dsimp [α]; linarith, by dsimp [α]; linarith⟩
  have hθ : θ = α + 2 * (z : ℝ) * Real.pi := by dsimp [α]; ring
  have harg : (w * exp w).arg = α := by
    rw [mul_exp_eq_polar']
    change (((‖w‖ * Real.exp w.re : ℝ) : ℂ) * exp ((θ : ℂ) * I)).arg = α
    rw [hθ, exp_add_two_pi_int_mul_I', exp_mul_I]
    exact arg_mul_cos_add_sin_mul_I hr hα
  dsimp [α, θ] at harg; linarith

private lemma arg_pos_and_lt_pi_of_im_pos' {w : ℂ} (him : 0 < w.im) :
    0 < w.arg ∧ w.arg < Real.pi := by
  have hnonneg : 0 ≤ w.arg := arg_nonneg_iff.mpr him.le
  have hne : w.arg ≠ 0 := fun h0 ↦ him.ne' (arg_eq_zero_iff.mp h0).2
  exact ⟨lt_of_le_of_ne' hnonneg hne, arg_lt_pi_iff.mpr (Or.inr him.ne')⟩

private lemma im_add_arg_pos_of_im_pos' {w : ℂ} (him : 0 < w.im) : 0 < w.im + w.arg := by
  linarith [(arg_pos_and_lt_pi_of_im_pos' him).1]

private lemma arg_conj_of_im_ne_zero' {w : ℂ} (him : w.im ≠ 0) :
    (starRingEnd ℂ w).arg = -w.arg := by
  rw [arg_conj]; split_ifs with hpi
  · exact absurd (arg_eq_pi_iff.mp hpi).2 him
  · rfl

private lemma im_add_arg_conj_of_im_ne_zero' {w : ℂ} (him : w.im ≠ 0) :
    (starRingEnd ℂ w).im + (starRingEnd ℂ w).arg = -(w.im + w.arg) := by
  rw [conj_im, arg_conj_of_im_ne_zero' him]; ring

private lemma mul_exp_of_im_eq_zero' {w : ℂ} (him : w.im = 0) :
    w * exp w = ((w.re * Real.exp w.re : ℝ) : ℂ) := by
  have hw : (w.re : ℂ) = w := by apply Complex.ext <;> simp [him]
  conv_lhs => rw [← hw]
  rw [← ofReal_exp, ← ofReal_mul]

private lemma arg_of_re_neg_of_im_pos {w : ℂ} (hre : w.re < 0) (him : 0 < w.im) :
    w.arg = Real.pi - Real.arctan (w.im / (-w.re)) := by
  set v : ℂ := -w
  have hvre : 0 < v.re := by dsimp [v]; linarith
  have hvim : v.im < 0 := by dsimp [v]; linarith
  have harg_w : w.arg = v.arg + Real.pi := by
    simpa [v] using arg_neg_eq_arg_add_pi_of_im_neg hvim
  have hvnz : v ≠ 0 := fun h0 ↦ hvre.ne' (by simp [h0])
  have hv_mem : v.arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hvre))
  have htan : Real.tan v.arg = -(w.im / (-w.re)) := by
    rw [Real.tan_eq_sin_div_cos, sin_arg v, cos_arg hvnz]
    have hnorm : ‖w‖ ≠ 0 := by simpa [v] using norm_ne_zero_iff.mpr hvnz
    simp [v]; field_simp [hnorm]
  have hv_arg : v.arg = -Real.arctan (w.im / (-w.re)) := by
    rw [← Real.arctan_tan hv_mem.1 hv_mem.2, htan, Real.arctan_neg]
  linarith

private lemma branchDomain_zero_re_gt_neg_one_of_im_pos {w : ℂ}
    (hw : w ∈ lambertWBranchDomain 0) (him : 0 < w.im) : -1 < w.re := by
  rcases le_or_gt 0 w.re with hnonneg | hneg
  · linarith
  · have hw_le : w.im + w.arg ≤ Real.pi := by
      rcases mem_lambertWBranchDomain_zero_iff.mp hw with ⟨h0, _⟩ | ⟨_, _, hle⟩
      · exact absurd h0 him.ne'
      · exact hle
    have hw_arg : w.arg = Real.pi - Real.arctan (w.im / (-w.re)) :=
      arg_of_re_neg_of_im_pos hneg him
    have harc : Real.arctan (w.im / (-w.re)) < w.im / (-w.re) :=
      Real.arctan_lt_self (div_pos him (neg_pos.mpr hneg))
    have hmul : w.im * (-w.re) < w.im := (lt_div_iff₀ (neg_pos.mpr hneg)).mp (by linarith)
    nlinarith

/-- Every non-real element $w$ of the principal Lambert $W$ branch domain $D_0$ satisfies
$\mathrm{Re}(w) > -1$. -/
theorem lambertWBranchDomain_zero_re_gt_neg_one {w : ℂ}
    (hw : w ∈ lambertWBranchDomain 0) (him : w.im ≠ 0) : -1 < w.re := by
  rcases lt_or_gt_of_ne him with him_neg | him_pos
  · set v : ℂ := starRingEnd ℂ w
    have hv_im : 0 < v.im := by simp [v, him_neg]
    have hw_bounds : -Real.pi < w.im + w.arg ∧ w.im + w.arg ≤ Real.pi := by
      rcases mem_lambertWBranchDomain_zero_iff.mp hw with ⟨h0, _⟩ | ⟨_, hlo, hhi⟩
      · exact absurd h0 him
      · exact ⟨hlo, hhi⟩
    have hv_sum : v.im + v.arg = -(w.im + w.arg) := im_add_arg_conj_of_im_ne_zero' him
    have hv_mem : v ∈ lambertWBranchDomain 0 :=
      mem_lambertWBranchDomain_zero_iff.mpr (Or.inr ⟨hv_im.ne',
        by linarith [im_add_arg_pos_of_im_pos' hv_im, Real.pi_pos], by linarith⟩)
    simpa [v] using branchDomain_zero_re_gt_neg_one_of_im_pos hv_mem hv_im
  · exact branchDomain_zero_re_gt_neg_one_of_im_pos hw him_pos

/-! ### Shinozaki--Mori (2006) principal-branch real-part dominance -/

private lemma strictMonoOn_mul_exp_ge_neg_one :
    StrictMonoOn (fun w : ℝ ↦ w * Real.exp w) (Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1))
    (continuous_id.mul Real.continuous_exp).continuousOn fun w hw ↦ ?_
  rw [interior_Ici] at hw
  have hderiv : HasDerivAt (fun t : ℝ ↦ t * Real.exp t) ((w + 1) * Real.exp w) w := by
    convert (hasDerivAt_id' w).mul (Real.hasDerivAt_exp w) using 1
    ring
  rw [hderiv.deriv]
  exact mul_pos (by linarith [mem_Ioi.mp hw]) (Real.exp_pos w)

private lemma re_lt_norm_of_im_ne_zero {w : ℂ} (him : w.im ≠ 0) : |w.re| < ‖w‖ := by
  have hsq : |w.re| ^ 2 < ‖w‖ ^ 2 := by
    rw [sq_abs, ← normSq_eq_norm_sq, normSq_apply]
    nlinarith [sq_pos_iff.mpr him]
  exact (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq

private lemma radialProfile_pi_real_cut_impossible {x : ℝ} (hx_ge : -Real.exp (-1) ≤ x)
    (hx_neg : x < 0) {w : ℂ} (hw : w * exp w = (x : ℂ)) (hw_re : -1 ≤ w.re)
    (him : w.im ≠ 0) : False := by
  set w₀ : ℂ := lambertW 0 (x : ℂ)
  have hw₀_eq : w₀ = (Real.lambertW x : ℂ) := lambertW_zero_ofReal hx_ge
  have hw₀_im : w₀.im = 0 := by simp [hw₀_eq]
  have hw₀_mem : w₀ ∈ lambertWBranchDomain 0 := lambertW_mem_branchDomain (Or.inl rfl)
  have hw₀_mul : w₀ * exp w₀ = (x : ℂ) := lambertW_zero_mul_exp (x : ℂ)
  rcases le_or_gt Real.pi |w.im| with hpi_le | hpi_gt
  · have hnorm_ge : Real.pi ≤ ‖w‖ := hpi_le.trans (abs_im_le_norm w)
    have hnorm_u : ‖w * exp w‖ = -x := by
      rw [hw, norm_real, Real.norm_eq_abs, abs_of_neg hx_neg]
    have hmul_ge : Real.pi * Real.exp (-1) ≤ ‖w‖ * Real.exp w.re :=
      mul_le_mul hnorm_ge (Real.exp_le_exp.mpr hw_re) (Real.exp_pos _).le (norm_nonneg w)
    have hlt : Real.exp (-1) < Real.pi * Real.exp (-1) :=
      lt_mul_of_one_lt_left (Real.exp_pos _) (by linarith [Real.pi_gt_three])
    rw [← norm_mul_exp_eq w, hnorm_u] at hmul_ge
    linarith
  · set v : ℂ := if 0 < w.im then w else starRingEnd ℂ w
    have hv_im_pos : 0 < v.im := by
      dsimp [v]
      split_ifs with h
      · exact h
      · simp [lt_of_le_of_ne (not_lt.mp h) him]
    have hv_im_lt : v.im < Real.pi := by
      dsimp [v]
      split_ifs with h
      · exact (abs_lt.mp hpi_gt).2
      · simp only [conj_im]; linarith [(abs_lt.mp hpi_gt).1]
    have hv_mul : v * exp v = (x : ℂ) := by
      dsimp [v]
      split_ifs with h
      · exact hw
      · exact (conj_mul_exp_eq_iff_ofReal w x).mpr hw
    obtain ⟨hv_arg_pos, hv_arg_lt⟩ := arg_pos_and_lt_pi_of_im_pos' hv_im_pos
    set θ : ℝ := v.im + v.arg
    have hθ_pos : 0 < θ := add_pos hv_im_pos hv_arg_pos
    have hθ_lt : θ < 2 * Real.pi := by linarith
    have hr_eq : ‖v‖ * Real.exp v.re = -x := by
      rw [← norm_mul_exp_eq v, hv_mul, norm_real, Real.norm_eq_abs, abs_of_neg hx_neg]
    have hexp_eq : exp ((θ : ℂ) * I) = -1 := by
      have hpol := mul_exp_eq_polar' v
      rw [hv_mul, hr_eq] at hpol
      have hneg_x : (x : ℂ) = ((-x : ℝ) : ℂ) * (-1) := by push_cast; ring
      exact mul_left_cancel₀ (ofReal_ne_zero.mpr (neg_pos.mpr hx_neg).ne')
        (hpol.symm.trans hneg_x)
    have hsin_zero : Real.sin θ = 0 := by
      have him_eq := congrArg Complex.im hexp_eq
      rw [exp_mul_I, add_im, mul_im, I_re, I_im, ← ofReal_cos, ← ofReal_sin] at him_eq
      simpa only [ofReal_im, ofReal_re, mul_one, mul_zero, add_zero, zero_add, neg_im,
        one_im, neg_zero] using him_eq
    have hθ_pi : θ = Real.pi := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Real.sin_pos_of_pos_of_lt_pi hθ_pos hlt).ne' hsin_zero
      · exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith)).ne'
          (by rw [Real.sin_sub_pi, hsin_zero, neg_zero])
    have hv_mem : v ∈ lambertWBranchDomain 0 :=
      mem_lambertWBranchDomain_zero_iff.mpr
        (Or.inr ⟨hv_im_pos.ne', by linarith [Real.pi_pos], hθ_pi.le⟩)
    have hv_eq : v = w₀ :=
      injOn_mul_exp_lambertWBranchDomain 0 hv_mem hw₀_mem (hv_mul.trans hw₀_mul.symm)
    rw [hv_eq, hw₀_im] at hv_im_pos
    exact lt_irrefl 0 hv_im_pos

private lemma level_curve_psi_le {R a b : ℝ} (hR : 0 < R) (hab : a ≤ b)
    (hbdd : ∀ x ∈ Icc a b, |x| * Real.exp x < R) :
    let y : ℝ → ℝ := fun x ↦ Real.sqrt (R ^ 2 * Real.exp (-2 * x) - x ^ 2)
    let ψ : ℝ → ℝ := fun x ↦ y x + Real.arccos (x * Real.exp x / R)
    ψ b ≤ ψ a := by
  intro y ψ
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hrad_pos : ∀ x ∈ Icc a b, 0 < R ^ 2 * Real.exp (-2 * x) - x ^ 2 := by
      intro x hx
      have hsq : x ^ 2 * Real.exp (2 * x) < R ^ 2 := by
        have h1 :=
          (sq_lt_sq₀ (mul_nonneg (abs_nonneg x) (Real.exp_pos x).le) hR.le).mpr (hbdd x hx)
        have heq : (|x| * Real.exp x) ^ 2 = x ^ 2 * Real.exp (2 * x) := by
          rw [mul_pow, sq_abs, show Real.exp x ^ 2 = Real.exp (2 * x) by
            rw [sq, ← Real.exp_add]; ring_nf]
        linarith
      have hmul := mul_lt_mul_of_pos_right hsq (Real.exp_pos (-2 * x))
      have hleft : x ^ 2 * Real.exp (2 * x) * Real.exp (-2 * x) = x ^ 2 := by
        rw [mul_assoc, ← Real.exp_add, show 2 * x + -2 * x = 0 by ring, Real.exp_zero, mul_one]
      linarith
    have hcont : ContinuousOn ψ (Icc a b) := by
      refine Continuous.continuousOn ?_
      refine (Real.continuous_sqrt.comp ?_).add (Real.continuous_arccos.comp ?_)
      · exact (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).sub (continuous_id.pow 2)
      · exact (continuous_id.mul Real.continuous_exp).div_const R
    have hanti : StrictAntiOn ψ (Icc a b) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hx_icc : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
      have hrad : 0 < R ^ 2 * Real.exp (-2 * x) - x ^ 2 := hrad_pos x hx_icc
      have hy_pos : 0 < y x := Real.sqrt_pos.mpr hrad
      have hy_sq : y x ^ 2 = R ^ 2 * Real.exp (-2 * x) - x ^ 2 := Real.sq_sqrt hrad.le
      have h_rad_deriv : HasDerivAt (fun t : ℝ ↦ R ^ 2 * Real.exp (-2 * t) - t ^ 2)
          (-2 * (x ^ 2 + y x ^ 2 + x)) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * x)) x := by
          convert ((hasDerivAt_id' x).const_mul (-2 : ℝ)).exp using 1; ring
        convert (h1.const_mul (R ^ 2)).sub (by simpa using hasDerivAt_pow 2 x) using 1
        linarith
      have hy_deriv : HasDerivAt y (-(x ^ 2 + y x ^ 2 + x) / y x) x := by
        have hcomp := HasDerivAt.comp x (Real.hasDerivAt_sqrt hrad.ne') h_rad_deriv
        dsimp only [Function.comp_def] at hcomp
        convert hcomp using 1
        have hy_ne : Real.sqrt (R ^ 2 * Real.exp (-2 * x) - x ^ 2) ≠ 0 := hy_pos.ne'
        dsimp [y]; field_simp [hy_ne]
      have hu_lt : |x * Real.exp x / R| < 1 := by
        rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos x), abs_of_pos hR, div_lt_one hR]
        exact hbdd x hx_icc
      have hu_ne1 : x * Real.exp x / R ≠ -1 := fun h ↦ by
        rw [h, abs_neg, abs_one] at hu_lt; exact lt_irrefl 1 hu_lt
      have hu_ne2 : x * Real.exp x / R ≠ 1 := fun h ↦ by
        rw [h, abs_one] at hu_lt; exact lt_irrefl 1 hu_lt
      have hu_deriv :
          HasDerivAt (fun t : ℝ ↦ t * Real.exp t / R) ((x + 1) * Real.exp x / R) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * Real.exp t) ((x + 1) * Real.exp x) x := by
          convert (hasDerivAt_id' x).mul (Real.hasDerivAt_exp x) using 1; ring
        exact h1.div_const R
      have hsqrt_u : Real.sqrt (1 - (x * Real.exp x / R) ^ 2) = y x * Real.exp x / R := by
        have hid : 1 - (x * Real.exp x / R) ^ 2 = (y x * Real.exp x / R) ^ 2 := by
          have heq : Real.exp x ^ 2 * Real.exp (-2 * x) = 1 := by
            rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
          have hy2 : y x ^ 2 * Real.exp x ^ 2 = R ^ 2 - x ^ 2 * Real.exp x ^ 2 := by
            rw [hy_sq, sub_mul, mul_assoc, mul_comm (Real.exp (-2 * x)), heq, mul_one]
          field_simp [hR.ne']; linarith
        rw [hid, Real.sqrt_sq (by positivity)]
      have harccos_deriv : HasDerivAt (fun t : ℝ ↦ Real.arccos (t * Real.exp t / R))
          (-(x + 1) / y x) x := by
        have hcomp := HasDerivAt.comp x (Real.hasDerivAt_arccos hu_ne1 hu_ne2) hu_deriv
        dsimp only [Function.comp_def] at hcomp
        convert hcomp using 1
        rw [hsqrt_u]
        field_simp [hy_pos.ne', hR.ne', (Real.exp_pos x).ne']
      have hψ_deriv : HasDerivAt ψ (-((x + 1) ^ 2 + y x ^ 2) / y x) x := by
        convert hy_deriv.add harccos_deriv using 1
        field_simp [hy_pos.ne']; ring
      rw [hψ_deriv.deriv]
      exact div_neg_of_neg_of_pos
        (neg_lt_zero.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy_pos))) hy_pos
    exact (hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt).le

private lemma psi_eq_im_add_arg {R : ℝ} (hR : 0 < R) {z : ℂ} (hz_im : 0 < z.im)
    (hz_norm : ‖z‖ * Real.exp z.re = R) :
    Real.sqrt (R ^ 2 * Real.exp (-2 * z.re) - z.re ^ 2) +
        Real.arccos (z.re * Real.exp z.re / R) = z.im + z.arg := by
  have hnorm_eq : ‖z‖ = R * Real.exp (-z.re) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact eq_div_of_mul_eq (Real.exp_pos z.re).ne' hz_norm
  have hsq : z.re ^ 2 + z.im ^ 2 = R ^ 2 * Real.exp (-2 * z.re) := by
    have hns : normSq z = ‖z‖ ^ 2 := normSq_eq_norm_sq z
    have hns2 : normSq z = z.re ^ 2 + z.im ^ 2 := by rw [normSq_apply]; ring
    rw [← hns2, hns, hnorm_eq, mul_pow]
    congr 1; rw [sq, ← Real.exp_add]; ring_nf
  have hy : Real.sqrt (R ^ 2 * Real.exp (-2 * z.re) - z.re ^ 2) = z.im := by
    rw [show R ^ 2 * Real.exp (-2 * z.re) - z.re ^ 2 = z.im ^ 2 by linarith,
      Real.sqrt_sq hz_im.le]
  have hznz : z ≠ 0 := fun h0 ↦ hz_im.ne' (by simp [h0])
  obtain ⟨harg_pos, harg_lt⟩ := arg_pos_and_lt_pi_of_im_pos' hz_im
  have hcos : Real.cos z.arg = z.re * Real.exp z.re / R := by
    rw [cos_arg hznz, hnorm_eq, Real.exp_neg]
    field_simp [hR.ne', (Real.exp_pos z.re).ne']
  rw [hy, ← hcos, Real.arccos_cos harg_pos.le harg_lt.le]

private lemma re_lt_re_lambertW_zero_of_im_pos {u w : ℂ} (hu : u ≠ 0) (hw : w * exp w = u)
    (hne : w ≠ lambertW 0 u)
    (hcut : ¬ (∃ x : ℝ, u = (x : ℂ) ∧ x < -Real.exp (-1) ∧ w = lambertW (-1) u))
    (hw₀_im : 0 < (lambertW 0 u).im) : w.re < (lambertW 0 u).re := by
  set w₀ : ℂ := lambertW 0 u
  have hw₀_mem : w₀ ∈ lambertWBranchDomain 0 := lambertW_mem_branchDomain (Or.inl rfl)
  have hw₀_mul : w₀ * exp w₀ = u := lambertW_zero_mul_exp u
  have hw₀_re_gt : -1 < w₀.re :=
    lambertWBranchDomain_zero_re_gt_neg_one hw₀_mem hw₀_im.ne'
  have hw₀_sum : w₀.im + w₀.arg = u.arg := by
    have h := im_add_arg_eq_of_mem_branchDomain' hw₀_mem hw₀_im.ne'
    rw [hw₀_mul] at h; simpa using h
  have hu_arg_pos : 0 < u.arg := hw₀_sum ▸ im_add_arg_pos_of_im_pos' hw₀_im
  have hu_arg_le : u.arg ≤ Real.pi := arg_le_pi u
  by_contra hle
  push Not at hle
  have hw_im : w.im ≠ 0 := by
    intro him0
    have hw_mem : w ∈ lambertWBranchDomain 0 :=
      mem_lambertWBranchDomain_zero_iff.mpr (Or.inl ⟨him0, by linarith⟩)
    exact hne (injOn_mul_exp_lambertWBranchDomain 0 hw_mem hw₀_mem (hw.trans hw₀_mul.symm))
  set R : ℝ := ‖u‖
  have hR : 0 < R := norm_pos_iff.mpr hu
  have hw₀_norm : ‖w₀‖ * Real.exp w₀.re = R := by rw [← norm_mul_exp_eq w₀, hw₀_mul]
  have hw_norm : ‖w‖ * Real.exp w.re = R := by rw [← norm_mul_exp_eq w, hw]
  have hbdd : ∀ x ∈ Icc w₀.re w.re, |x| * Real.exp x < R := by
    intro x hx
    rcases le_or_gt x 0 with hx0 | hx0
    · have hw₀_le0 : w₀.re ≤ 0 := hx.1.trans hx0
      have h1 : w₀.re * Real.exp w₀.re ≤ x * Real.exp x :=
        strictMonoOn_mul_exp_ge_neg_one.monotoneOn
          hw₀_re_gt.le (mem_Ici.mpr (hw₀_re_gt.le.trans hx.1)) hx.1
      have h2 : |x| * Real.exp x ≤ |w₀.re| * Real.exp w₀.re := by
        rw [abs_of_nonpos hx0, abs_of_nonpos hw₀_le0]; linarith
      have h3 : |w₀.re| * Real.exp w₀.re < ‖w₀‖ * Real.exp w₀.re :=
        mul_lt_mul_of_pos_right (re_lt_norm_of_im_ne_zero hw₀_im.ne') (Real.exp_pos _)
      linarith
    · have h1 : x * Real.exp x ≤ w.re * Real.exp w.re :=
        strictMonoOn_mul_exp_ge_neg_one.monotoneOn
          (mem_Ici.mpr (hw₀_re_gt.le.trans hx.1)) (mem_Ici.mpr (hw₀_re_gt.le.trans hle)) hx.2
      have h2 : |x| * Real.exp x ≤ |w.re| * Real.exp w.re := by
        rw [abs_of_pos hx0, abs_of_pos (hx0.trans_le hx.2)]; exact h1
      have h3 : |w.re| * Real.exp w.re < ‖w‖ * Real.exp w.re :=
        mul_lt_mul_of_pos_right (re_lt_norm_of_im_ne_zero hw_im) (Real.exp_pos _)
      linarith
  have hψ_le := level_curve_psi_le hR hle hbdd
  dsimp only at hψ_le
  have hψ₀ : Real.sqrt (R ^ 2 * Real.exp (-2 * w₀.re) - w₀.re ^ 2) +
      Real.arccos (w₀.re * Real.exp w₀.re / R) = u.arg := by
    rw [psi_eq_im_add_arg hR hw₀_im hw₀_norm, hw₀_sum]
  set v : ℂ := if 0 < w.im then w else starRingEnd ℂ w
  have hv_im : 0 < v.im := by
    dsimp [v]; split_ifs with h
    · exact h
    · simp [lt_of_le_of_ne (not_lt.mp h) hw_im]
  have hv_re : v.re = w.re := by dsimp [v]; split_ifs <;> simp
  have hv_norm : ‖v‖ * Real.exp v.re = R := by dsimp [v]; split_ifs <;> simpa using hw_norm
  have hψw : Real.sqrt (R ^ 2 * Real.exp (-2 * w.re) - w.re ^ 2) +
      Real.arccos (w.re * Real.exp w.re / R) = v.im + v.arg := by
    rw [← hv_re]; exact psi_eq_im_add_arg hR hv_im hv_norm
  have hv_sum_le : v.im + v.arg ≤ u.arg := by linarith
  rcases lt_or_gt_of_ne hw_im with hw_neg | hw_pos
  · have hv_eq : v = starRingEnd ℂ w := by
      dsimp [v]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (h.not_ge hw_neg.le)
    rw [hv_eq] at hv_sum_le
    set wc : ℂ := starRingEnd ℂ w
    have hwc_im : 0 < wc.im := by simp [wc, hw_neg]
    have hwc_mul : wc * exp wc = starRingEnd ℂ u := by rw [← hw, map_mul, exp_conj]
    obtain ⟨z, hzc⟩ := exists_mem_lambertWBranchDomain wc
    have hwc_sum := im_add_arg_eq_of_mem_branchDomain' hzc hwc_im.ne'
    rw [hwc_mul] at hwc_sum
    have hwc_pos : 0 < wc.im + wc.arg := im_add_arg_pos_of_im_pos' hwc_im
    by_cases hu_im : u.im = 0
    · have hu_eq : (u.re : ℂ) = u := by apply Complex.ext <;> simp [hu_im]
      have hu_arg_pi : u.arg = Real.pi := by
        rcases eq_or_lt_of_le hu_arg_le with hpi | hlt
        · exact hpi
        · have hu_neg : u.re < 0 := by
            by_contra hge
            push Not at hge
            exact hu_arg_pos.ne' (by rw [← hu_eq]; exact arg_ofReal_of_nonneg hge)
          rw [← hu_eq, arg_ofReal_of_neg hu_neg]
      have hu_re_lt : u.re < -Real.exp (-1) := by
        by_contra hge
        push Not at hge
        have hw₀_real : w₀ = (Real.lambertW u.re : ℂ) := by
          dsimp [w₀]; rw [← hu_eq]; exact lambertW_zero_ofReal hge
        exact hw₀_im.ne' (by simp [hw₀_real])
      have hconj_u : starRingEnd ℂ u = u := by apply Complex.ext <;> simp [hu_im]
      rw [hconj_u, hu_arg_pi] at hwc_sum
      have hz_nonneg : 0 ≤ z := by
        by_contra hzn
        nlinarith [Real.pi_pos, show (z : ℝ) ≤ -1 by exact_mod_cast (by omega : z ≤ -1)]
      rcases eq_or_lt_of_le hz_nonneg with rfl | hz_pos
      · have hwc_eq : wc = w₀ := by
          refine injOn_mul_exp_lambertWBranchDomain 0 hzc hw₀_mem ?_
          dsimp only; rw [hwc_mul, hconj_u, hw₀_mul]
        have hw_cut : w = lambertW (-1) u := by
          have h1 : w = starRingEnd ℂ w₀ := by rw [← hwc_eq]; simp [wc]
          rw [h1, ← hu_eq]; dsimp [w₀]; rw [← hu_eq]
          exact (lambertW_neg_one_ofReal_of_lt hu_re_lt).symm
        exact hcut ⟨u.re, hu_eq.symm, hu_re_lt, hw_cut⟩
      · nlinarith [Real.pi_pos, show (1 : ℝ) ≤ z by exact_mod_cast (by omega : 1 ≤ z)]
    · have hu_arg_lt : u.arg < Real.pi := arg_lt_pi_iff.mpr (Or.inr hu_im)
      rw [arg_conj_of_im_ne_zero' hu_im] at hwc_sum
      have hz_pos : 1 ≤ z := by
        by_contra hzn
        nlinarith [Real.pi_pos, show (z : ℝ) ≤ 0 by exact_mod_cast (by omega : z ≤ 0)]
      nlinarith [Real.pi_pos, show (1 : ℝ) ≤ z by exact_mod_cast hz_pos]
  · have hv_eq : v = w := by dsimp [v]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hw_pos)
    rw [hv_eq] at hv_sum_le
    obtain ⟨z, hz⟩ := exists_mem_lambertWBranchDomain w
    have hw_sum := im_add_arg_eq_of_mem_branchDomain' hz hw_im
    rw [hw] at hw_sum
    have hw_pos_sum : 0 < w.im + w.arg := im_add_arg_pos_of_im_pos' hw_pos
    have hz_nonneg : 0 ≤ z := by
      by_contra hzn
      nlinarith [Real.pi_pos, show (z : ℝ) ≤ -1 by exact_mod_cast (by omega : z ≤ -1)]
    rcases eq_or_lt_of_le hz_nonneg with rfl | hz_pos
    · exact hne (injOn_mul_exp_lambertWBranchDomain 0 hz hw₀_mem (hw.trans hw₀_mul.symm))
    · nlinarith [Real.pi_pos, show (1 : ℝ) ≤ z by exact_mod_cast (by omega : 1 ≤ z)]

/-- **Shinozaki--Mori strict real-part dominance (2006)**: for every nonzero $u \in \mathbb{C}$
and every solution $w \in \mathbb{C}$ to $w e^w = u$ distinct from $W_0(u)$ and not lying on the
lower branch-cut conjugate $w = W_{-1}(x) = \overline{W_0(x)}$ for real $x < -e^{-1}$, one has
$\mathrm{Re}(w) < \mathrm{Re}(W_0(u))$. -/
theorem re_lt_re_lambertW_zero_of_ne {u w : ℂ} (hu : u ≠ 0) (hw : w * exp w = u)
    (hne : w ≠ lambertW 0 u)
    (hcut : ¬ (∃ x : ℝ, u = (x : ℂ) ∧ x < -Real.exp (-1) ∧ w = lambertW (-1) u)) :
    w.re < (lambertW 0 u).re := by
  set w₀ : ℂ := lambertW 0 u
  have hw₀_mem : w₀ ∈ lambertWBranchDomain 0 := lambertW_mem_branchDomain (Or.inl rfl)
  have hw₀_mul : w₀ * exp w₀ = u := lambertW_zero_mul_exp u
  by_cases hu_real_cut : u.im = 0 ∧ -Real.exp (-1) ≤ u.re
  · obtain ⟨hu_im, hu_ge⟩ := hu_real_cut
    have hu_eq : (u.re : ℂ) = u := by apply Complex.ext <;> simp [hu_im]
    have hw₀_real : w₀ = (Real.lambertW u.re : ℂ) := by
      dsimp [w₀]; rw [← hu_eq]; exact lambertW_zero_ofReal hu_ge
    have hw₀_im : w₀.im = 0 := by simp [hw₀_real]
    have hu_re_ne : u.re ≠ 0 := fun h0 ↦ hu (by rw [← hu_eq, h0, ofReal_zero])
    rcases lt_or_gt_of_ne hu_re_ne with hu_neg | hu_pos
    · by_contra hle
      push Not at hle
      have hw₀_ge : -1 ≤ w₀.re := by simpa [hw₀_real] using Real.lambertW_ge_neg_one hu_ge
      have hw_ge : -1 ≤ w.re := hw₀_ge.trans hle
      by_cases hw_im : w.im = 0
      · have hw_real : w.re * Real.exp w.re = u.re := by
          apply ofReal_injective; rw [← mul_exp_of_im_eq_zero' hw_im, hw, hu_eq]
        have hweq : w.re = Real.lambertW u.re := by
          rw [← Real.lambertW_mul_exp_self hw_ge, hw_real]
        exact hne (Complex.ext (by simp [hw₀_real, hweq]) (hw_im.trans hw₀_im.symm))
      · exact radialProfile_pi_real_cut_impossible hu_ge hu_neg (hu_eq ▸ hw) hw_ge hw_im
    · by_cases hw_im : w.im = 0
      · have hw_real : w.re * Real.exp w.re = u.re := by
          apply ofReal_injective; rw [← mul_exp_of_im_eq_zero' hw_im, hw, hu_eq]
        have hweq : w.re = Real.lambertW u.re :=
          (Real.mul_exp_eq_iff_of_nonneg hu_pos.le w.re).mp hw_real
        exact False.elim (hne (Complex.ext (by simp [hw₀_real, hweq]) (hw_im.trans hw₀_im.symm)))
      · by_contra hle
        push Not at hle
        have hw₀_pos : 0 < w₀.re := by simpa [hw₀_real] using Real.lambertW_pos hu_pos
        have hw_pos : 0 < w.re := hw₀_pos.trans_le hle
        have hnorm_gt : w.re < ‖w‖ := by
          have h := re_lt_norm_of_im_ne_zero hw_im; rwa [abs_of_pos hw_pos] at h
        have hmul_lt : w₀.re * Real.exp w₀.re < ‖w‖ * Real.exp w.re :=
          calc w₀.re * Real.exp w₀.re
              ≤ w.re * Real.exp w₀.re := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
            _ ≤ w.re * Real.exp w.re :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hw_pos.le
            _ < ‖w‖ * Real.exp w.re := mul_lt_mul_of_pos_right hnorm_gt (Real.exp_pos _)
        have hnorm_u : ‖w‖ * Real.exp w.re = u.re := by
          rw [← norm_mul_exp_eq w, hw]
          nth_rw 1 [← hu_eq]
          rw [norm_real, Real.norm_eq_abs, abs_of_pos hu_pos]
        have hmul₀ : w₀.re * Real.exp w₀.re = u.re := by
          simpa [hw₀_real] using Real.lambertW_mul_exp hu_ge
        linarith
  · have hw₀_im_ne : w₀.im ≠ 0 := by
      intro him0
      have hu_eq : u = ((w₀.re * Real.exp w₀.re : ℝ) : ℂ) := by
        rw [← hw₀_mul, mul_exp_of_im_eq_zero' him0]
      exact hu_real_cut ⟨by rw [hu_eq, ofReal_im], by
        rw [hu_eq, ofReal_re]; exact Real.neg_exp_neg_one_le_mul_exp w₀.re⟩
    rcases lt_or_gt_of_ne hw₀_im_ne with hw₀_neg | hw₀_pos
    · have hu_im : u.im ≠ 0 := by
        intro him0
        have hu_eq : (u.re : ℂ) = u := by apply Complex.ext <;> simp [him0]
        have hu_lt : u.re < -Real.exp (-1) := not_le.mp fun hge ↦ hu_real_cut ⟨him0, hge⟩
        have hw₀_sum := im_add_arg_eq_of_mem_branchDomain' hw₀_mem hw₀_im_ne
        rw [hw₀_mul, ← hu_eq,
          arg_ofReal_of_neg (hu_lt.trans (neg_lt_zero.mpr (Real.exp_pos (-1))))] at hw₀_sum
        have hw₀_arg_lt : w₀.arg < Real.pi := arg_lt_pi_iff.mpr (Or.inr hw₀_im_ne)
        push_cast at hw₀_sum; linarith
      set u' : ℂ := starRingEnd ℂ u
      set w' : ℂ := starRingEnd ℂ w
      have hu' : u' ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mpr hu
      have hw' : w' * exp w' = u' := by dsimp [w', u']; rw [← hw, map_mul, exp_conj]
      have hw₀' : lambertW 0 u' = starRingEnd ℂ w₀ := by
        simpa [u', w₀] using lambertW_conj_of_im_ne_zero 0 hu_im
      have hne' : w' ≠ lambertW 0 u' := fun h ↦ by
        rw [hw₀'] at h; exact hne ((starRingEnd ℂ).injective h)
      have hcut' : ¬ (∃ x : ℝ, u' = (x : ℂ) ∧ x < -Real.exp (-1) ∧ w' = lambertW (-1) u') := by
        rintro ⟨x, hx, _⟩
        exact hu_im (by simpa [u'] using (by rw [hx, ofReal_im] : u'.im = 0))
      have hw₀'_pos : 0 < (lambertW 0 u').im := by rw [hw₀']; simp [hw₀_neg]
      simpa [w', hw₀', w₀] using re_lt_re_lambertW_zero_of_im_pos hu' hw' hne' hcut' hw₀'_pos
    · exact re_lt_re_lambertW_zero_of_im_pos hu hw hne hcut hw₀_pos

/-- **Shinozaki--Mori real-part dominance (2006)**: for every $u, w \in \mathbb{C}$ satisfying
$w e^w = u$, one has $\mathrm{Re}(w) \le \mathrm{Re}(W_0(u))$. -/
theorem re_le_re_lambertW_zero {u w : ℂ} (hw : w * exp w = u) : w.re ≤ (lambertW 0 u).re := by
  by_cases hu : u = 0
  · subst hu; simp [(mul_exp_eq_zero_iff w).mp hw]
  · by_cases hne : w = lambertW 0 u
    · simp [hne]
    · by_cases hcut : ∃ x : ℝ, u = (x : ℂ) ∧ x < -Real.exp (-1) ∧ w = lambertW (-1) u
      · rcases hcut with ⟨x, rfl, hx, rfl⟩
        rw [lambertW_neg_one_ofReal_of_lt hx, conj_re]
      · exact (re_lt_re_lambertW_zero_of_ne hu hw hne hcut).le

/-- **Shinozaki--Mori branch ordering (2006)**: for every integer branch index $z \in \mathbb{Z}$
and $u \in \mathbb{C}$ with $z = 0$ or $u \neq 0$,
$\mathrm{Re}(W_z(u)) \le \mathrm{Re}(W_0(u))$. -/
theorem re_lambertW_le_zero (z : ℤ) {u : ℂ} (hu : z = 0 ∨ u ≠ 0) :
    (lambertW z u).re ≤ (lambertW 0 u).re :=
  re_le_re_lambertW_zero (lambertW_mul_exp hu)

/-! ### Scalar delay quasipolynomial and positivity -/

/-- Complete complex root parameterization of the scalar delay quasipolynomial
$\lambda + a + b e^{-\lambda \tau} = 0$ ($\tau > 0$) via `Complex.lambertW`. -/
theorem add_mul_exp_neg_eq_zero_iff {lam a b : ℂ} {τ : ℝ} (hτ : 0 < τ) :
    lam + a + b * exp (-lam * (τ : ℂ)) = 0 ↔
      ∃ κ : ℤ, (κ = 0 ∨ -(b * (τ : ℂ) * exp (a * (τ : ℂ))) ≠ 0) ∧
        lam = -a + (τ⁻¹ : ℂ) * lambertW κ (-(b * (τ : ℂ) * exp (a * (τ : ℂ)))) := by
  have hτ_nz : (τ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hτ.ne'
  have hfac_nz : (τ : ℂ) * exp ((lam + a) * (τ : ℂ)) ≠ 0 := mul_ne_zero hτ_nz (exp_ne_zero _)
  have hexp : exp (-lam * (τ : ℂ)) * exp ((lam + a) * (τ : ℂ)) = exp (a * (τ : ℂ)) := by
    rw [← exp_add]; congr 1; ring
  have hmul : (lam + a + b * exp (-lam * (τ : ℂ))) * ((τ : ℂ) * exp ((lam + a) * (τ : ℂ))) =
      ((lam + a) * (τ : ℂ)) * exp ((lam + a) * (τ : ℂ)) -
        (-(b * (τ : ℂ) * exp (a * (τ : ℂ)))) := by
    calc (lam + a + b * exp (-lam * (τ : ℂ))) * ((τ : ℂ) * exp ((lam + a) * (τ : ℂ)))
        = (lam + a) * (τ : ℂ) * exp ((lam + a) * (τ : ℂ)) +
            b * (τ : ℂ) * (exp (-lam * (τ : ℂ)) * exp ((lam + a) * (τ : ℂ))) := by ring
      _ = ((lam + a) * (τ : ℂ)) * exp ((lam + a) * (τ : ℂ)) -
            (-(b * (τ : ℂ) * exp (a * (τ : ℂ)))) := by rw [hexp]; ring
  have heq : lam + a + b * exp (-lam * (τ : ℂ)) = 0 ↔
      ((lam + a) * (τ : ℂ)) * exp ((lam + a) * (τ : ℂ)) =
        -(b * (τ : ℂ) * exp (a * (τ : ℂ))) := by
    rw [← mul_eq_zero_iff_right hfac_nz, hmul, sub_eq_zero]
  rw [heq, mul_exp_eq_iff_exists_lambertW]
  refine exists_congr fun κ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h; rw [← h]; field_simp [hτ_nz]; ring
  · intro h; rw [h]; field_simp [hτ_nz]; ring

/-- For every $x > 0$, $\mathrm{Re}(W_0(x)) > 0$. -/
theorem lambertW_zero_re_pos_ofReal {x : ℝ} (hx : 0 < x) :
    0 < (lambertW 0 (x : ℂ)).re := by
  rw [lambertW_zero_ofReal ((neg_lt_zero.mpr (Real.exp_pos (-1))).le.trans hx.le), ofReal_re]
  exact Real.lambertW_pos hx

/-- For every $y > 0$, $\mathrm{Re}(W_0(i y)) > 0$. -/
theorem lambertW_zero_re_pos_of_im_pos {y : ℝ} (hy : 0 < y) :
    0 < (lambertW 0 ((y : ℂ) * I)).re := by
  set u : ℂ := (y : ℂ) * I
  set w : ℂ := lambertW 0 u
  have hw_mem : w ∈ lambertWBranchDomain 0 := lambertW_mem_branchDomain (Or.inl rfl)
  have hw_mul : w * exp w = u := lambertW_zero_mul_exp u
  have hw_im_ne : w.im ≠ 0 := by
    intro him0
    have hu_im : u.im = 0 := by rw [← hw_mul, mul_exp_of_im_eq_zero' him0, ofReal_im]
    have : u.im = y := by simp [u]
    linarith
  have hw_sum : w.im + w.arg = Real.pi / 2 := by
    have h := im_add_arg_eq_of_mem_branchDomain' hw_mem hw_im_ne
    have hu_arg : u.arg = Real.pi / 2 := arg_eq_pi_div_two_iff.mpr ⟨by simp [u], by simp [u, hy]⟩
    rw [hw_mul, hu_arg] at h; simpa using h
  have hw_im_pos : 0 < w.im := by
    by_contra hle
    have harg_neg : w.arg < 0 := arg_neg_iff.mpr (lt_of_le_of_ne (not_lt.mp hle) hw_im_ne)
    linarith [Real.pi_pos]
  by_contra hre
  push Not at hre
  have hw_nz : w ≠ 0 := fun h0 ↦ hw_im_ne (by simp [h0])
  have hnot : ¬ (w.arg < Real.pi / 2) := by
    rw [arg_lt_pi_div_two_iff]; push Not; exact ⟨hre, hw_im_pos.le, hw_nz⟩
  linarith

end Complex

/-! ### Hayes critical angle and shifted boundary -/

namespace ODE

private lemma hayesTheta_neg_pos {a : ℝ} (ha : 0 < a) : 0 < hayesTheta (-a) :=
  (hayesTheta_mem_Ioo (by linarith)).1

private lemma hayesTheta_neg_ne_zero {a : ℝ} (ha : 0 < a) : hayesTheta (-a) ≠ 0 :=
  (hayesTheta_neg_pos ha).ne'

/-- Defining equation of `ODE.hayesTheta (-a)` for $a > 0$:
$-\vartheta(-a) \cos \vartheta(-a) / \sin \vartheta(-a) = a$. -/
theorem hayesTheta_neg_spec {a : ℝ} (ha : 0 < a) :
    -hayesTheta (-a) * Real.cos (hayesTheta (-a)) / Real.sin (hayesTheta (-a)) = a := by
  have h1 := congrArg Prod.fst (hayesHopfCurve_hayesTheta (by linarith : -a < 1))
  rw [hayesHopfCurve_of_ne_zero (hayesTheta_neg_ne_zero ha)] at h1
  dsimp only at h1
  linear_combination -h1

/-- Boundary identity for `ODE.hayesLowerBound (-a)`:
$-b(-a) = \vartheta(-a) / \sin \vartheta(-a)$. -/
theorem neg_hayesLowerBound_neg_eq {a : ℝ} (ha : 0 < a) :
    -hayesLowerBound (-a) = hayesTheta (-a) / Real.sin (hayesTheta (-a)) := by
  have h2 := congrArg Prod.snd (hayesHopfCurve_hayesTheta (by linarith : -a < 1))
  rw [hayesHopfCurve_of_ne_zero (hayesTheta_neg_ne_zero ha)] at h2
  dsimp only at h2
  rw [← h2]; ring

/-- For every $a > 0$, `ODE.hayesTheta (-a)` lies in $(\pi / 2, \pi)$. -/
theorem hayesTheta_neg_mem_Ioo {a : ℝ} (ha : 0 < a) :
    hayesTheta (-a) ∈ Ioo (Real.pi / 2) Real.pi := by
  have hmem := hayesTheta_mem_Ioo (by linarith : -a < 1)
  have hspec := hayesTheta_neg_spec ha
  have hsin_pos : 0 < Real.sin (hayesTheta (-a)) := Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
  have hcos_neg : Real.cos (hayesTheta (-a)) < 0 := by
    by_contra hle
    push Not at hle
    have hnum : -hayesTheta (-a) * Real.cos (hayesTheta (-a)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hmem.1.le) hle
    have hdiv : -hayesTheta (-a) * Real.cos (hayesTheta (-a)) / Real.sin (hayesTheta (-a)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hnum hsin_pos.le
    linarith
  have hgt : Real.pi / 2 < hayesTheta (-a) := by
    by_contra hle
    push Not at hle
    have hcos_nn : 0 ≤ Real.cos (hayesTheta (-a)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hmem.1], hle⟩
    linarith
  exact ⟨hgt, hmem.2⟩

/-- For every $a > 0$, $\pi / 2 < -b(-a)$ where $b(-a)$ is `ODE.hayesLowerBound (-a)`. -/
theorem pi_div_two_lt_neg_hayesLowerBound_neg {a : ℝ} (ha : 0 < a) :
    Real.pi / 2 < -hayesLowerBound (-a) := by
  rw [neg_hayesLowerBound_neg_eq ha]
  have hmem := hayesTheta_neg_mem_Ioo ha
  have hsin_pos : 0 < Real.sin (hayesTheta (-a)) :=
    Real.sin_pos_of_pos_of_lt_pi ((by positivity : (0 : ℝ) < Real.pi / 2).trans hmem.1) hmem.2
  have h1 : hayesTheta (-a) ≤ hayesTheta (-a) / Real.sin (hayesTheta (-a)) := by
    rw [le_div_iff₀ hsin_pos]
    exact mul_le_of_le_one_right (by linarith [Real.pi_pos, hmem.1]) (Real.sin_le_one _)
  exact hmem.1.trans_le h1

end ODE

namespace Complex

/-! ### Hayes boundary theorems at level $0$ and level $a > 0$ -/

private def radialLogProfilePi (φ : ℝ) : ℝ :=
  Real.log ((Real.pi - φ) / Real.sin φ) + (Real.pi - φ) * Real.cos φ / Real.sin φ

private def radialProfilePi (φ : ℝ) : ℝ :=
  (Real.pi - φ) / Real.sin φ * Real.exp ((Real.pi - φ) * Real.cos φ / Real.sin φ)

private lemma radialProfilePi_eq_exp {φ : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) :
    radialProfilePi φ = Real.exp (radialLogProfilePi φ) := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  dsimp [radialProfilePi, radialLogProfilePi]
  rw [Real.exp_add, Real.exp_log (div_pos (sub_pos.mpr hφ.2) hs)]

private lemma hasDerivAt_radialLogProfilePi {φ : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) :
    HasDerivAt radialLogProfilePi
      (-(Real.sin φ ^ 4 + (Real.sin φ * Real.cos φ + (Real.pi - φ)) ^ 2) /
        ((Real.pi - φ) * Real.sin φ ^ 2)) φ := by
  have hy : 0 < Real.pi - φ := sub_pos.mpr hφ.2
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hsub : HasDerivAt (fun t : ℝ ↦ Real.pi - t) (-1) φ := by
    simpa using (hasDerivAt_id' φ).const_sub Real.pi
  have hquot : HasDerivAt (fun t : ℝ ↦ (Real.pi - t) / Real.sin t)
      (((-1) * Real.sin φ - (Real.pi - φ) * Real.cos φ) / Real.sin φ ^ 2) φ :=
    hsub.div (Real.hasDerivAt_sin φ) hs.ne'
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log ((Real.pi - t) / Real.sin t))
      ((((-1) * Real.sin φ - (Real.pi - φ) * Real.cos φ) / Real.sin φ ^ 2) /
        ((Real.pi - φ) / Real.sin φ)) φ :=
    hquot.log (div_pos hy hs).ne'
  have hcot : HasDerivAt (fun t : ℝ ↦ (Real.pi - t) * Real.cos t / Real.sin t)
      ((((-1) * Real.cos φ + (Real.pi - φ) * (-Real.sin φ)) * Real.sin φ -
        (Real.pi - φ) * Real.cos φ * Real.cos φ) / Real.sin φ ^ 2) φ :=
    (hsub.mul (Real.hasDerivAt_cos φ)).div (Real.hasDerivAt_sin φ) hs.ne'
  have hsum : HasDerivAt radialLogProfilePi
      ((((-1) * Real.sin φ - (Real.pi - φ) * Real.cos φ) / Real.sin φ ^ 2) /
          ((Real.pi - φ) / Real.sin φ) +
        (((-1) * Real.cos φ + (Real.pi - φ) * (-Real.sin φ)) * Real.sin φ -
          (Real.pi - φ) * Real.cos φ * Real.cos φ) / Real.sin φ ^ 2) φ :=
    hlog.add hcot
  convert hsum using 1
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  field_simp [hy.ne', hs.ne']
  linear_combination (-(Real.sin φ ^ 2) + (Real.pi - φ) ^ 2) * hsc

private lemma strictAntiOn_radialProfilePi : StrictAntiOn radialProfilePi (Ioo 0 Real.pi) := by
  have hcont : ContinuousOn radialLogProfilePi (Ioo 0 Real.pi) :=
    fun _ hφ ↦ (hasDerivAt_radialLogProfilePi hφ).continuousAt.continuousWithinAt
  have hanti_log : StrictAntiOn radialLogProfilePi (Ioo 0 Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 Real.pi) hcont fun φ hφ ↦ ?_
    rw [interior_Ioo] at hφ
    rw [(hasDerivAt_radialLogProfilePi hφ).deriv]
    have hy : 0 < Real.pi - φ := sub_pos.mpr hφ.2
    have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have hnum : 0 < Real.sin φ ^ 4 + (Real.sin φ * Real.cos φ + (Real.pi - φ)) ^ 2 :=
      add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) (by positivity)
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  rw [radialProfilePi_eq_exp hφ₁, radialProfilePi_eq_exp hφ₂]
  exact Real.exp_lt_exp.mpr (hanti_log hφ₁ hφ₂ hlt)

private lemma radialProfilePi_pi_div_two : radialProfilePi (Real.pi / 2) = Real.pi / 2 := by
  dsimp [radialProfilePi]
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
  norm_num; ring

private lemma lambertW_zero_neg_polar_of_gt {x : ℝ} (hx : Real.exp (-1) < x) :
    let w := lambertW 0 (-(x : ℂ))
    w.arg ∈ Ioo 0 Real.pi ∧
      w.re = (Real.pi - w.arg) * Real.cos w.arg / Real.sin w.arg ∧
      x = radialProfilePi w.arg := by
  set w : ℂ := lambertW 0 (-(x : ℂ))
  have hx_pos : 0 < x := (Real.exp_pos (-1)).trans hx
  have hw_mem : w ∈ lambertWBranchDomain 0 := lambertW_mem_branchDomain (Or.inl rfl)
  have hw_mul : w * exp w = -(x : ℂ) := lambertW_zero_mul_exp (-(x : ℂ))
  have hw_im_ne : w.im ≠ 0 := by
    intro him0
    have hx_eq : w.re * Real.exp w.re = -x := by
      apply ofReal_injective; rw [← mul_exp_of_im_eq_zero' him0, hw_mul, ofReal_neg]
    exact Real.not_exists_mul_exp_eq_of_lt (by linarith) ⟨w.re, hx_eq⟩
  have hw_sum : w.im + w.arg = Real.pi := by
    have h := im_add_arg_eq_of_mem_branchDomain' hw_mem hw_im_ne
    have hneg : (-(x : ℂ)).arg = Real.pi := by
      rw [← ofReal_neg]; exact arg_ofReal_of_neg (neg_lt_zero.mpr hx_pos)
    rw [hw_mul, hneg] at h; push_cast at h; linarith
  have hw_arg_lt : w.arg < Real.pi := arg_lt_pi_iff.mpr (Or.inr hw_im_ne)
  have hw_im_pos : 0 < w.im := by linarith
  have hw_arg_pos : 0 < w.arg := (arg_pos_and_lt_pi_of_im_pos' hw_im_pos).1
  have hsin_pos : 0 < Real.sin w.arg := Real.sin_pos_of_pos_of_lt_pi hw_arg_pos hw_arg_lt
  have hnorm : ‖w‖ = (Real.pi - w.arg) / Real.sin w.arg := by
    rw [eq_div_iff hsin_pos.ne', norm_mul_sin_arg w]; linarith
  have hre : w.re = (Real.pi - w.arg) * Real.cos w.arg / Real.sin w.arg := by
    rw [← norm_mul_cos_arg w, hnorm, div_mul_eq_mul_div]
  have hx_eq : x = radialProfilePi w.arg := by
    have hx_norm : x = ‖w * exp w‖ := by
      rw [hw_mul, ← ofReal_neg, norm_real, Real.norm_eq_abs, abs_of_neg (neg_lt_zero.mpr hx_pos)]
      ring
    rw [hx_norm, norm_mul_exp_eq, hnorm, hre]; rfl
  exact ⟨⟨hw_arg_pos, hw_arg_lt⟩, hre, hx_eq⟩

private lemma exp_neg_one_lt_pi_div_two : Real.exp (-1) < Real.pi / 2 := by
  have h1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have h2 : Real.exp (-1) < 1 := by rw [Real.exp_neg, inv_lt_one_iff₀]; exact Or.inr h1
  linarith [Real.pi_gt_three]

/-- Exact principal-branch value at $-\pi/2$: $W_0(-\pi/2) = i \pi / 2$. -/
@[simp, grind =]
theorem lambertW_zero_neg_pi_div_two :
    lambertW 0 (-((Real.pi : ℂ) / 2)) = ((Real.pi / 2 : ℝ) : ℂ) * I := by
  rw [show (-((Real.pi : ℂ) / 2)) = (-(Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl]
  set w : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * I
  have hw_im : w.im = Real.pi / 2 := by simp [w]
  have hw_arg : w.arg = Real.pi / 2 :=
    arg_eq_pi_div_two_iff.mpr ⟨by simp [w], by simp [w, Real.pi_pos]⟩
  have hw_mem : w ∈ lambertWBranchDomain 0 := by
    refine mem_lambertWBranchDomain_zero_iff.mpr (Or.inr ⟨by simp [w, Real.pi_pos.ne'], ?_, ?_⟩)
    · rw [hw_im, hw_arg]; linarith [Real.pi_pos]
    · rw [hw_im, hw_arg]; ring_nf; rfl
  refine (lambertW_eq_iff (Or.inl rfl) hw_mem).mpr ?_
  rw [show w = ((Real.pi / 2 : ℝ) : ℂ) * I from rfl, exp_mul_I]
  have hcos : cos ((Real.pi / 2 : ℝ) : ℂ) = 0 := by
    rw [← ofReal_cos, Real.cos_pi_div_two, ofReal_zero]
  have hsin : sin ((Real.pi / 2 : ℝ) : ℂ) = 1 := by
    rw [← ofReal_sin, Real.sin_pi_div_two, ofReal_one]
  rw [hcos, hsin]
  linear_combination ((Real.pi / 2 : ℝ) : ℂ) * I_sq

/-- Vanishing real part at the Hayes threshold $-\pi/2$: $\mathrm{Re}(W_0(-\pi/2)) = 0$. -/
@[grind =]
theorem lambertW_zero_neg_pi_div_two_re :
    (lambertW 0 (-((Real.pi : ℂ) / 2))).re = 0 := by
  rw [lambertW_zero_neg_pi_div_two]; simp

private lemma re_lambertW_zero_neg_lt_zero_of_gt_exp {x : ℝ} (hx_gt : Real.exp (-1) < x) :
    (lambertW 0 (-x : ℂ)).re < 0 ↔ x < Real.pi / 2 := by
  obtain ⟨hφ_mem, hre, hx_prof⟩ := lambertW_zero_neg_polar_of_gt hx_gt
  set φ : ℝ := (lambertW 0 (-x : ℂ)).arg
  have hpi2_mem : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_mem.1 hφ_mem.2
  have hy_pos : 0 < Real.pi - φ := sub_pos.mpr hφ_mem.2
  have hre_iff : (lambertW 0 (-x : ℂ)).re < 0 ↔ Real.pi / 2 < φ := by
    rw [hre, div_lt_iff₀ hsin_pos, zero_mul, mul_neg_iff]
    constructor
    · rintro (⟨_, hcos⟩ | ⟨h1, _⟩)
      · by_contra hle
        push Not at hle
        have hnn : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ_mem.1], hle⟩
        linarith
      · linarith
    · intro hgt
      exact Or.inl ⟨hy_pos, Real.cos_neg_of_pi_div_two_lt_of_lt hgt
        (hφ_mem.2.trans (by linarith [Real.pi_pos]))⟩
  have hx_iff : x < Real.pi / 2 ↔ Real.pi / 2 < φ := by
    rw [hx_prof]
    nth_rw 1 [← radialProfilePi_pi_div_two]
    exact strictAntiOn_radialProfilePi.lt_iff_gt hφ_mem hpi2_mem
  exact hre_iff.trans hx_iff.symm

/-- Hayes stability criterion at level $0$: for $x > 0$, $\mathrm{Re}(W_0(-x)) < 0$ if and only
if $x < \pi / 2$. -/
theorem re_lambertW_zero_neg_lt_zero_iff {x : ℝ} (hx : 0 < x) :
    (lambertW 0 (-x : ℂ)).re < 0 ↔ x < Real.pi / 2 := by
  rcases le_or_gt x (Real.exp (-1)) with hx_le | hx_gt
  · have hge : -Real.exp (-1) ≤ -x := by linarith
    have hw_eq : lambertW 0 (-x : ℂ) = (Real.lambertW (-x) : ℂ) := by
      rw [← ofReal_neg]; exact lambertW_zero_ofReal hge
    have hw_neg : Real.lambertW (-x) < 0 := by
      rw [← Real.lambertW_zero]
      exact Real.lambertW_strictMonoOn hge (neg_nonpos.mpr (Real.exp_pos (-1)).le)
        (neg_lt_zero.mpr hx)
    simp [hw_eq, hw_neg, hx_le.trans_lt exp_neg_one_lt_pi_div_two]
  · exact re_lambertW_zero_neg_lt_zero_of_gt_exp hx_gt

/-- Hayes instability criterion at level $0$: for $x > 0$, $\mathrm{Re}(W_0(-x)) > 0$ if and only
if $\pi / 2 < x$. -/
theorem re_lambertW_zero_neg_gt_zero_iff {x : ℝ} (hx : 0 < x) :
    0 < (lambertW 0 (-x : ℂ)).re ↔ Real.pi / 2 < x := by
  rcases le_or_gt x (Real.exp (-1)) with hx_le | hx_gt
  · have hlt :=
      (re_lambertW_zero_neg_lt_zero_iff hx).mpr (hx_le.trans_lt exp_neg_one_lt_pi_div_two)
    exact iff_of_false hlt.not_gt (not_lt.mpr (hx_le.trans exp_neg_one_lt_pi_div_two.le))
  · obtain ⟨hφ_mem, hre, hx_prof⟩ := lambertW_zero_neg_polar_of_gt hx_gt
    set φ : ℝ := (lambertW 0 (-x : ℂ)).arg
    have hpi2_mem : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_mem.1 hφ_mem.2
    have hy_pos : 0 < Real.pi - φ := sub_pos.mpr hφ_mem.2
    have hre_iff : 0 < (lambertW 0 (-x : ℂ)).re ↔ φ < Real.pi / 2 := by
      rw [hre, lt_div_iff₀ hsin_pos, zero_mul, mul_pos_iff]
      constructor
      · rintro (⟨_, hcos⟩ | ⟨h1, _⟩)
        · by_contra hle
          push Not at hle
          rcases eq_or_lt_of_le hle with h | hgt
          · rw [← h, Real.cos_pi_div_two] at hcos; exact lt_irrefl 0 hcos
          · have := Real.cos_neg_of_pi_div_two_lt_of_lt hgt
              (hφ_mem.2.trans (by linarith [Real.pi_pos]))
            linarith
        · linarith
      · intro hlt
        exact Or.inl ⟨hy_pos, Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ_mem.1], hlt⟩⟩
    have hx_iff : Real.pi / 2 < x ↔ φ < Real.pi / 2 := by
      rw [hx_prof]
      nth_rw 1 [← radialProfilePi_pi_div_two]
      exact strictAntiOn_radialProfilePi.lt_iff_gt hpi2_mem hφ_mem
    exact hre_iff.trans hx_iff.symm

/-- Hayes boundary equality at level $0$: for $x > 0$, $\mathrm{Re}(W_0(-x)) = 0$ if and only if
$x = \pi / 2$. -/
theorem re_lambertW_zero_neg_eq_zero_iff {x : ℝ} (hx : 0 < x) :
    (lambertW 0 (-x : ℂ)).re = 0 ↔ x = Real.pi / 2 := by
  constructor
  · intro hz
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(re_lambertW_zero_neg_lt_zero_iff hx).mpr hlt]
    · linarith [(re_lambertW_zero_neg_gt_zero_iff hx).mpr hgt]
  · rintro rfl
    simp

/-- Exact principal-branch value at the shifted Hayes boundary: for $a > 0$,
$W_0(b(-a)\,e^a) = a + i\,\vartheta(-a)$, where $-b(-a) = \vartheta(-a)/\sin\vartheta(-a)$. -/
theorem lambertW_zero_neg_hayesBoundary {a : ℝ} (ha : 0 < a) :
    lambertW 0 ((-((-ODE.hayesLowerBound (-a)) * Real.exp a)) : ℂ) =
      (a : ℂ) + (ODE.hayesTheta (-a) : ℂ) * I := by
  set η : ℝ := ODE.hayesTheta (-a)
  have hη_mem : η ∈ Ioo (Real.pi / 2) Real.pi := ODE.hayesTheta_neg_mem_Ioo ha
  have hη_spec : -η * Real.cos η / Real.sin η = a := ODE.hayesTheta_neg_spec ha
  have hη_pos : 0 < η := (by positivity : (0 : ℝ) < Real.pi / 2).trans hη_mem.1
  have hsin_pos : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη_pos hη_mem.2
  have hr_pos : 0 < η / Real.sin η := div_pos hη_pos hsin_pos
  set w : ℂ := (a : ℂ) + (η : ℂ) * I
  have hw_polar : w = ((η / Real.sin η : ℝ) : ℂ) *
      ((Real.cos (Real.pi - η) : ℂ) + (Real.sin (Real.pi - η) : ℂ) * I) := by
    rw [Real.cos_pi_sub, Real.sin_pi_sub]
    have h1 : (a : ℂ) = ((η / Real.sin η : ℝ) : ℂ) * ((-Real.cos η : ℝ) : ℂ) := by
      rw [← ofReal_mul]; congr 1; rw [← hη_spec]; field_simp [hsin_pos.ne']
    have h2 : (η : ℂ) = ((η / Real.sin η : ℝ) : ℂ) * (Real.sin η : ℂ) := by
      rw [← ofReal_mul]; congr 1; field_simp [hsin_pos.ne']
    dsimp [w]; nth_rw 1 [h1]; nth_rw 1 [h2]; rw [ofReal_neg]; ring
  have hw_arg : w.arg = Real.pi - η := by
    rw [hw_polar, ofReal_cos, ofReal_sin]
    exact arg_mul_cos_add_sin_mul_I hr_pos
      ⟨by linarith [Real.pi_pos, hη_mem.2], by linarith [hη_mem.1, Real.pi_pos]⟩
  have hw_sum : w.im + w.arg = Real.pi := by
    have him : w.im = η := by simp [w]
    rw [him, hw_arg]; ring
  have hw_mem : w ∈ lambertWBranchDomain 0 :=
    mem_lambertWBranchDomain_zero_iff.mpr
      (Or.inr ⟨by simp [w, hη_pos.ne'], by linarith [Real.pi_pos], hw_sum.le⟩)
  have hneg_lb : -↑(ODE.hayesLowerBound (-a)) = ((η / Real.sin η : ℝ) : ℂ) := by
    exact_mod_cast ODE.neg_hayesLowerBound_neg_eq ha
  rw [hneg_lb]
  refine (lambertW_eq_iff (Or.inl rfl) hw_mem).mpr ?_
  have hexp_w : exp w = (Real.exp a : ℂ) * ((Real.cos η : ℂ) + (Real.sin η : ℂ) * I) := by
    dsimp [w]; rw [exp_add, ← ofReal_exp, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hprod : w * ((Real.cos η : ℂ) + (Real.sin η : ℂ) * I) =
      ((-(η / Real.sin η) : ℝ) : ℂ) := by
    have hre : a * Real.cos η - η * Real.sin η = -(η / Real.sin η) := by
      have hsc : Real.cos η ^ 2 + Real.sin η ^ 2 = 1 := Real.cos_sq_add_sin_sq η
      rw [← hη_spec]; field_simp [hsin_pos.ne']; linear_combination -hsc
    have him : a * Real.sin η + η * Real.cos η = 0 := by
      rw [← hη_spec]; field_simp [hsin_pos.ne']; ring
    calc ((a : ℂ) + (η : ℂ) * I) * ((Real.cos η : ℂ) + (Real.sin η : ℂ) * I)
        = ((a * Real.cos η - η * Real.sin η : ℝ) : ℂ) +
            ((a * Real.sin η + η * Real.cos η : ℝ) : ℂ) * I := by
          simp only [ofReal_add, ofReal_sub, ofReal_mul]
          linear_combination ((η : ℂ) * (Real.sin η : ℂ)) * I_sq
      _ = ((-(η / Real.sin η) : ℝ) : ℂ) := by rw [hre, him]; simp
  rw [hexp_w, ← mul_assoc, mul_comm w (Real.exp a : ℂ), mul_assoc, hprod, ← ofReal_mul]
  push_cast; ring

private lemma radialProfilePi_pi_sub_hayesTheta {a : ℝ} (ha : 0 < a) :
    radialProfilePi (Real.pi - ODE.hayesTheta (-a)) =
      (-ODE.hayesLowerBound (-a)) * Real.exp a := by
  rw [ODE.neg_hayesLowerBound_neg_eq ha]
  set η : ℝ := ODE.hayesTheta (-a)
  dsimp [radialProfilePi]
  rw [show Real.pi - (Real.pi - η) = η by ring, Real.cos_pi_sub, Real.sin_pi_sub,
    show η * (-Real.cos η) / Real.sin η = -η * Real.cos η / Real.sin η by ring,
    ODE.hayesTheta_neg_spec ha]

private lemma re_lambertW_zero_neg_lt_and_gt_of_gt_exp {a x : ℝ} (ha : 0 < a)
    (hx_gt : Real.exp (-1) < x) :
    ((lambertW 0 (-x : ℂ)).re < a ↔ x < (-ODE.hayesLowerBound (-a)) * Real.exp a) ∧
      (a < (lambertW 0 (-x : ℂ)).re ↔ (-ODE.hayesLowerBound (-a)) * Real.exp a < x) := by
  have hx : 0 < x := (Real.exp_pos (-1)).trans hx_gt
  set η : ℝ := ODE.hayesTheta (-a)
  set B : ℝ := (-ODE.hayesLowerBound (-a)) * Real.exp a
  obtain ⟨hφ_mem, hre, hx_prof⟩ := lambertW_zero_neg_polar_of_gt hx_gt
  set φ : ℝ := (lambertW 0 (-x : ℂ)).arg
  set φ₀ : ℝ := Real.pi - η
  have hη_mem : η ∈ Ioo (Real.pi / 2) Real.pi := ODE.hayesTheta_neg_mem_Ioo ha
  have hφ₀_mem : φ₀ ∈ Ioo 0 Real.pi :=
    ⟨by linarith [hη_mem.2], by linarith [hη_mem.1, Real.pi_pos]⟩
  have hφ₀_lt_pi2 : φ₀ < Real.pi / 2 := by dsimp [φ₀]; linarith [hη_mem.1]
  have hx_lt_iff : x < B ↔ φ₀ < φ := by
    dsimp [B]; rw [hx_prof, ← radialProfilePi_pi_sub_hayesTheta ha]
    exact strictAntiOn_radialProfilePi.lt_iff_gt hφ_mem hφ₀_mem
  have hx_gt_iff : B < x ↔ φ < φ₀ := by
    dsimp [B]; rw [hx_prof, ← radialProfilePi_pi_sub_hayesTheta ha]
    exact strictAntiOn_radialProfilePi.lt_iff_gt hφ₀_mem hφ_mem
  have h_re_nonpos_of_ge : Real.pi / 2 ≤ φ → (lambertW 0 (-x : ℂ)).re ≤ 0 := by
    intro hφ_ge
    by_contra hpos
    push Not at hpos
    have hx_gt_pi2 := (re_lambertW_zero_neg_gt_zero_iff hx).mp hpos
    have hpi2_mem : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hlt_pi2 : φ < Real.pi / 2 := by
      rw [hx_prof] at hx_gt_pi2
      nth_rw 1 [← radialProfilePi_pi_div_two] at hx_gt_pi2
      exact (strictAntiOn_radialProfilePi.lt_iff_gt hpi2_mem hφ_mem).mp hx_gt_pi2
    linarith
  have hre_of_lt : φ < Real.pi / 2 →
      Real.pi - φ ∈ Ioo (Real.pi / 2) Real.pi ∧
        (lambertW 0 (-x : ℂ)).re =
          -((Real.pi - φ) * Real.cos (Real.pi - φ) / Real.sin (Real.pi - φ)) := fun hφ_lt ↦
    ⟨⟨by linarith, by linarith [hφ_mem.1]⟩,
      by rw [hre, Real.cos_pi_sub, Real.sin_pi_sub]; ring⟩
  have h_spec_neg : -a = η * Real.cos η / Real.sin η := by
    have h := ODE.hayesTheta_neg_spec ha
    change -η * Real.cos η / Real.sin η = a at h
    rw [← h]; ring
  have hre_lt : (lambertW 0 (-x : ℂ)).re < a ↔ φ₀ < φ := by
    rcases lt_or_ge φ (Real.pi / 2) with hφ_lt | hφ_ge
    · obtain ⟨h_sub_mem, hre_eq⟩ := hre_of_lt hφ_lt
      have h_iff : (lambertW 0 (-x : ℂ)).re < a ↔ Real.pi - φ < η := by
        rw [hre_eq, neg_lt, h_spec_neg]
        exact ODE.strictAntiOn_mul_cos_div_sin.lt_iff_gt
          ⟨(by positivity : (0 : ℝ) < Real.pi / 2).trans hη_mem.1, hη_mem.2⟩
          ⟨(by positivity : (0 : ℝ) < Real.pi / 2).trans h_sub_mem.1, h_sub_mem.2⟩
      exact h_iff.trans ⟨fun h ↦ by dsimp [φ₀]; linarith, fun h ↦ by dsimp [φ₀] at h; linarith⟩
    · exact iff_of_true ((h_re_nonpos_of_ge hφ_ge).trans_lt ha) (hφ₀_lt_pi2.trans_le hφ_ge)
  have hre_gt : a < (lambertW 0 (-x : ℂ)).re ↔ φ < φ₀ := by
    rcases lt_or_ge φ (Real.pi / 2) with hφ_lt | hφ_ge
    · obtain ⟨h_sub_mem, hre_eq⟩ := hre_of_lt hφ_lt
      have h_iff : a < (lambertW 0 (-x : ℂ)).re ↔ η < Real.pi - φ := by
        rw [hre_eq, lt_neg, h_spec_neg]
        exact ODE.strictAntiOn_mul_cos_div_sin.lt_iff_gt
          ⟨(by positivity : (0 : ℝ) < Real.pi / 2).trans h_sub_mem.1, h_sub_mem.2⟩
          ⟨(by positivity : (0 : ℝ) < Real.pi / 2).trans hη_mem.1, hη_mem.2⟩
      exact h_iff.trans ⟨fun h ↦ by dsimp [φ₀]; linarith, fun h ↦ by dsimp [φ₀] at h; linarith⟩
    · exact iff_of_false ((h_re_nonpos_of_ge hφ_ge).trans_lt ha).not_gt
        (hφ₀_lt_pi2.trans_le hφ_ge).not_gt
  exact ⟨hre_lt.trans hx_lt_iff.symm, hre_gt.trans hx_gt_iff.symm⟩

private lemma hayesBoundary_gt_pi_div_two {a : ℝ} (ha : 0 < a) :
    Real.pi / 2 < (-ODE.hayesLowerBound (-a)) * Real.exp a := by
  have h1 := ODE.pi_div_two_lt_neg_hayesLowerBound_neg ha
  have hexp : 1 < Real.exp a := Real.one_lt_exp_iff.mpr ha
  have hpos : 0 < -ODE.hayesLowerBound (-a) :=
    (by positivity : (0 : ℝ) < Real.pi / 2).trans h1
  nlinarith [Real.pi_pos]

/-- **Shifted Hayes boundary (strict `<`)**: for $a > 0$ and $x > 0$,
$\mathrm{Re}(W_0(-x)) < a$ if and only if
$x < (-b(-a))\,e^a$. -/
theorem re_lambertW_zero_neg_lt_iff {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (lambertW 0 (-x : ℂ)).re < a ↔ x < (-ODE.hayesLowerBound (-a)) * Real.exp a := by
  rcases le_or_gt x (Real.exp (-1)) with hx_le | hx_gt
  · have hlt0 := (re_lambertW_zero_neg_lt_zero_iff hx).mpr
      (hx_le.trans_lt exp_neg_one_lt_pi_div_two)
    exact iff_of_true (hlt0.trans ha)
      (hx_le.trans_lt (exp_neg_one_lt_pi_div_two.trans (hayesBoundary_gt_pi_div_two ha)))
  · exact (re_lambertW_zero_neg_lt_and_gt_of_gt_exp ha hx_gt).1

/-- **Shifted Hayes boundary (strict `>`)**: for $a > 0$ and $x > 0$,
$a < \mathrm{Re}(W_0(-x))$ if and only if
$(-b(-a))\,e^a < x$. -/
theorem re_lambertW_zero_neg_gt_iff {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    a < (lambertW 0 (-x : ℂ)).re ↔ (-ODE.hayesLowerBound (-a)) * Real.exp a < x := by
  rcases le_or_gt x (Real.exp (-1)) with hx_le | hx_gt
  · have hlt0 := (re_lambertW_zero_neg_lt_zero_iff hx).mpr
      (hx_le.trans_lt exp_neg_one_lt_pi_div_two)
    exact iff_of_false (hlt0.trans ha).not_gt
      (hx_le.trans_lt (exp_neg_one_lt_pi_div_two.trans (hayesBoundary_gt_pi_div_two ha))).not_gt
  · exact (re_lambertW_zero_neg_lt_and_gt_of_gt_exp ha hx_gt).2

/-- **Shifted Hayes boundary (equality `=`)**: for $a > 0$ and $x > 0$,
$\mathrm{Re}(W_0(-x)) = a$ if and only if
$x = (-b(-a))\,e^a$. -/
theorem re_lambertW_zero_neg_eq_iff {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    (lambertW 0 (-x : ℂ)).re = a ↔ x = (-ODE.hayesLowerBound (-a)) * Real.exp a := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(re_lambertW_zero_neg_lt_iff ha hx).mpr hlt]
    · linarith [(re_lambertW_zero_neg_gt_iff ha hx).mpr hgt]
  · rintro rfl
    simpa [ofReal_mul, ofReal_neg, ofReal_exp] using
      congrArg Complex.re (lambertW_zero_neg_hayesBoundary ha)

/-! ### Divergence and first-order derivative at `0` -/

/-- As $x \to +\infty$, $\mathrm{Re}(W_0(-x)) \to +\infty$. -/
theorem tendsto_re_lambertW_zero_neg_atTop :
    Tendsto (fun x : ℝ ↦ (lambertW 0 (-x : ℂ)).re) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  set a : ℝ := max 1 (M + 1)
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left 1 (M + 1))
  have hM : M < a := by linarith [le_max_right 1 (M + 1)]
  set B : ℝ := (-ODE.hayesLowerBound (-a)) * Real.exp a
  have hB_pos : 0 < B :=
    (by positivity : (0 : ℝ) < Real.pi / 2).trans (hayesBoundary_gt_pi_div_two ha)
  refine ⟨B + 1, fun x hx ↦ ?_⟩
  have hre : a < (lambertW 0 (-x : ℂ)).re :=
    (re_lambertW_zero_neg_gt_iff ha (by linarith)).mpr (by linarith)
  linarith

end Complex

namespace Real

/-- Strict derivative of the principal real Lambert $W$ branch at $0$: $W_0'(0) = 1$. -/
theorem hasStrictDerivAt_lambertW_zero : HasStrictDerivAt Real.lambertW 1 0 := by
  have h := Real.hasStrictDerivAt_lambertW (neg_lt_zero.mpr (exp_pos (-1)))
  simpa using h

/-- Derivative of the principal real Lambert $W$ branch at $0$: $W_0'(0) = 1$. -/
theorem hasDerivAt_lambertW_zero : HasDerivAt Real.lambertW 1 0 :=
  hasStrictDerivAt_lambertW_zero.hasDerivAt

end Real

namespace Complex

/-- Derivative of $x \mapsto W_0(x)$ along the real axis at $0$: derivative $1$. -/
theorem hasDerivAt_lambertW_zero_ofReal_zero :
    HasDerivAt (fun x : ℝ ↦ lambertW 0 (x : ℂ)) 1 0 := by
  have hev : (fun x : ℝ ↦ lambertW 0 (x : ℂ)) =ᶠ[𝓝 0]
      (fun x : ℝ ↦ (Real.lambertW x : ℂ)) := by
    filter_upwards [Ici_mem_nhds (neg_lt_zero.mpr (Real.exp_pos (-1)))] with x hx
    exact lambertW_zero_ofReal hx
  have hd : HasDerivAt (fun x : ℝ ↦ (Real.lambertW x : ℂ)) 1 0 := by
    simpa [Function.comp_def] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 Real.hasDerivAt_lambertW_zero
  exact hd.congr_of_eventuallyEq hev

/-- First-order asymptotic at $0^-$: $\bigl(W_0(-x) + x\bigr) / x \to 0$ as $x \to 0^+$. -/
theorem tendsto_lambertW_zero_neg_add_div_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ (lambertW 0 (-x : ℂ) + (x : ℂ)) / (x : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hasDerivAt_lambertW_zero_ofReal_zero
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact neg_ne_zero.mpr (mem_Ioi.mp hx).ne'
  have hcomp := hslope.comp hneg
  have heq : (fun x : ℝ ↦ (lambertW 0 (-x : ℂ) + (x : ℂ)) / (x : ℂ)) =ᶠ[𝓝[>] 0]
      (fun x : ℝ ↦ (1 : ℂ) - slope (fun t : ℝ ↦ lambertW 0 (t : ℂ)) 0 (-x)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx_ne : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'
    simp only [slope_def_module, sub_zero, ofReal_zero, lambertW_zero_zero,
      Complex.real_smul, ofReal_inv, ofReal_neg]
    field_simp [hx_ne]; ring
  refine Tendsto.congr' heq.symm ?_
  simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hcomp

end Complex

/-! ### Bridge to scalar $1 \times 1$ retarded LTI stability (`ODE.IsDelayAsympStable`) -/

namespace ODE

/-- Explicit scalar characteristic quasi-polynomial on `Fin 1 × Fin 1`:
`delayCharQuasipoly A B τ z = A 0 0 + B 0 0 * exp (-z * τ) - z`. -/
theorem delayCharQuasipoly_finOne (A B : Matrix (Fin 1) (Fin 1) ℝ) (τ : ℝ) (z : ℂ) :
    delayCharQuasipoly A B τ z =
      (A 0 0 : ℂ) + (B 0 0 : ℂ) * Complex.exp (-z * (τ : ℂ)) - z := by
  simp only [delayCharQuasipoly_def, delayCharMatrix_def, Matrix.det_fin_one, Matrix.sub_apply,
    Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    ↓reduceIte, mul_one, Complex.coe_algebraMap]
  ring

/-- Explicit scalar characteristic quasi-polynomial for `Matrix.of ![![a₀]]` and
`Matrix.of ![![b₀]]`: `delayCharQuasipoly A B τ z = a₀ + b₀ * exp (-z * τ) - z`. -/
@[simp, grind =]
theorem delayCharQuasipoly_finOne_eq (a₀ b₀ τ : ℝ) (z : ℂ) :
    delayCharQuasipoly (Matrix.of ![![a₀]]) (Matrix.of ![![b₀]]) τ z =
      (a₀ : ℂ) + (b₀ : ℂ) * Complex.exp (-z * (τ : ℂ)) - z := by
  rw [delayCharQuasipoly_finOne]; simp

/-- Exact identification between `delayCharQuasipoly` on `1 × 1` matrices and `-hayesCharFun`:
`delayCharQuasipoly (of ![![a₀]]) (of ![![b₀]]) τ z = -hayesCharFun a₀ b₀ τ z`. -/
theorem delayCharQuasipoly_finOne_eq_neg_hayesCharFun (a₀ b₀ τ : ℝ) (z : ℂ) :
    delayCharQuasipoly (Matrix.of ![![a₀]]) (Matrix.of ![![b₀]]) τ z =
      -hayesCharFun a₀ b₀ τ z := by
  rw [delayCharQuasipoly_finOne_eq, hayesCharFun_apply, show -(τ : ℂ) * z = -z * (τ : ℂ) by ring]
  ring

/-- Complete Hayes stability equivalence for `ODE.IsDelayAsympStable` on `1 × 1` retarded systems
$x'(t) = a_0 x(t) + b_0 x(t - \tau)$ ($\tau > 0$), bridged directly from
`ODE.forall_re_neg_of_hayesCharFun_eq_zero_iff`. -/
theorem isDelayAsympStable_scalar_iff_hayes (a₀ b₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IsDelayAsympStable (Matrix.of ![![a₀]]) (Matrix.of ![![b₀]]) τ ↔
      τ * a₀ < 1 ∧ hayesLowerBound (τ * a₀) / τ < b₀ ∧ b₀ < -a₀ := by
  rw [isDelayAsympStable_iff]
  have hroot : (∀ z : ℂ, delayCharQuasipoly (Matrix.of ![![a₀]]) (Matrix.of ![![b₀]]) τ z = 0 →
      z.re < 0) ↔ (∀ z : ℂ, hayesCharFun a₀ b₀ τ z = 0 → z.re < 0) := by
    refine forall_congr' fun z ↦ ?_
    rw [delayCharQuasipoly_finOne_eq_neg_hayesCharFun, neg_eq_zero]
  exact hroot.trans (forall_re_neg_of_hayesCharFun_eq_zero_iff hτ)

/-- Complete Lambert $W$ characterization of `ODE.IsDelayAsympStable` for any scalar system
$x'(t) = a_0 x(t) + b_0 x(t - \tau)$ with $\tau > 0$: asymptotic stability holds iff
$\mathrm{Re}\bigl(W_0(b_0 \tau e^{-a_0 \tau})\bigr) < -a_0 \tau$. -/
theorem isDelayAsympStable_scalar_iff (a₀ b₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    IsDelayAsympStable (Matrix.of ![![a₀]]) (Matrix.of ![![b₀]]) τ ↔
      (Complex.lambertW 0 ((b₀ * τ * Real.exp (-a₀ * τ) : ℝ) : ℂ)).re < -a₀ * τ := by
  set u : ℂ := ((b₀ * τ * Real.exp (-a₀ * τ) : ℝ) : ℂ)
  have hu_eq : -((-b₀ : ℂ) * (τ : ℂ) * Complex.exp ((-a₀ : ℂ) * (τ : ℂ))) = u := by
    dsimp [u]
    rw [show ((-a₀ : ℂ) * (τ : ℂ)) = ((-a₀ * τ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast; ring
  have hroot : ∀ z : ℂ,
      delayCharQuasipoly (Matrix.of ![![a₀]]) (Matrix.of ![![b₀]]) τ z = 0 ↔
        ∃ κ : ℤ, (κ = 0 ∨ u ≠ 0) ∧ z = (a₀ : ℂ) + (τ⁻¹ : ℂ) * Complex.lambertW κ u := by
    intro z
    rw [delayCharQuasipoly_finOne_eq]
    have hneg : (a₀ : ℂ) + (b₀ : ℂ) * Complex.exp (-z * (τ : ℂ)) - z = 0 ↔
        z + (-a₀ : ℂ) + (-b₀ : ℂ) * Complex.exp (-z * (τ : ℂ)) = 0 := by
      constructor <;> intro h <;> linear_combination -h
    rw [hneg]
    have hiff := Complex.add_mul_exp_neg_eq_zero_iff (lam := z) (a := (-a₀ : ℂ))
      (b := (-b₀ : ℂ)) hτ
    rw [hu_eq] at hiff
    simpa only [neg_neg] using hiff
  rw [isDelayAsympStable_iff]
  constructor
  · intro hstab
    have h0 : delayCharQuasipoly (Matrix.of ![![a₀]]) (Matrix.of ![![b₀]]) τ
        ((a₀ : ℂ) + (τ⁻¹ : ℂ) * Complex.lambertW 0 u) = 0 :=
      (hroot _).mpr ⟨0, Or.inl rfl, rfl⟩
    have hre := hstab _ h0
    rw [← Complex.ofReal_inv] at hre
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul] at hre
    have h1 : τ⁻¹ * (Complex.lambertW 0 u).re < -a₀ := by linarith
    calc (Complex.lambertW 0 u).re = τ * (τ⁻¹ * (Complex.lambertW 0 u).re) := by
          field_simp [hτ.ne']
      _ < τ * (-a₀) := mul_lt_mul_of_pos_left h1 hτ
      _ = -a₀ * τ := by ring
  · intro hlt z hz
    obtain ⟨κ, hκ, rfl⟩ := (hroot z).mp hz
    have h1 : (Complex.lambertW κ u).re < -a₀ * τ :=
      (Complex.re_lambertW_le_zero κ hκ).trans_lt hlt
    have h2 : τ⁻¹ * (Complex.lambertW κ u).re < -a₀ := by
      rw [inv_mul_lt_iff₀ hτ]; linarith
    rw [← Complex.ofReal_inv]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    linarith

/-- Hayes stability criterion at zero instantaneous damping ($a_0 = 0$, $b_0 < 0$, $\tau > 0$):
`IsDelayAsympStable (of ![![0]]) (of ![![b₀]]) τ ↔ -b₀ * τ < Real.pi / 2`. -/
theorem isDelayAsympStable_scalar_of_zero_neg {b₀ τ : ℝ} (hτ : 0 < τ) (hb₀ : b₀ < 0) :
    IsDelayAsympStable (Matrix.of ![![0]]) (Matrix.of ![![b₀]]) τ ↔ -b₀ * τ < Real.pi / 2 := by
  rw [isDelayAsympStable_scalar_iff_hayes 0 b₀ hτ, mul_zero, hayesLowerBound_zero, div_lt_iff₀ hτ]
  constructor
  · rintro ⟨_, h2, _⟩; linarith
  · intro hlt; refine ⟨zero_lt_one, by linarith, by linarith⟩

/-- **Hayes exact delay-stability criterion for scalar systems**
($a_0 < 0$, $b_0 < 0$, $\tau > 0$): `x'(t) = a₀ x(t) + b₀ x(t - τ)` is asymptotically stable at
delay $\tau$ if and only if $-b_0 \tau < -b(\tau a_0)$. -/
theorem isDelayAsympStable_scalar_of_pos_neg {a₀ b₀ τ : ℝ} (hτ : 0 < τ)
    (ha₀ : a₀ < 0) (hb₀ : b₀ < 0) :
    IsDelayAsympStable (Matrix.of ![![a₀]]) (Matrix.of ![![b₀]]) τ ↔
      -b₀ * τ < -hayesLowerBound (τ * a₀) := by
  rw [isDelayAsympStable_scalar_iff_hayes a₀ b₀ hτ, div_lt_iff₀ hτ]
  have h1 : τ * a₀ < 1 := (mul_neg_of_pos_of_neg hτ ha₀).trans zero_lt_one
  constructor
  · rintro ⟨_, h2, _⟩; linarith
  · intro hlt; refine ⟨h1, by linarith, ?_⟩
    by_contra hge
    push Not at hge
    have hlow := hayesLowerBound_lt_neg_self h1
    nlinarith [mul_le_mul_of_nonneg_left hge hτ.le]

end ODE

/-! ### Concrete witnesses -/

namespace Complex

/-- Concrete Hayes unstable witness: $\mathrm{Re}(W_0(-2)) > 0$. -/
theorem lambertW_zero_neg_two_re_pos : 0 < (lambertW 0 (-2 : ℂ)).re := by
  have hpi : Real.pi / 2 < (2 : ℝ) := by linarith [Real.pi_lt_four]
  simpa using (re_lambertW_zero_neg_gt_zero_iff (x := 2) zero_lt_two).mpr hpi

/-- Concrete Hayes stable witness: $\mathrm{Re}(W_0(-1)) < 0$. -/
theorem lambertW_zero_neg_one_re_neg : (lambertW 0 (-1 : ℂ)).re < 0 := by
  have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  simpa using (re_lambertW_zero_neg_lt_zero_iff (x := 1) zero_lt_one).mpr hpi

/-- Concrete imaginary-axis positivity witness: $\mathrm{Re}(W_0(i)) > 0$. -/
theorem lambertW_zero_I_re_pos : 0 < (lambertW 0 I).re := by
  simpa using lambertW_zero_re_pos_of_im_pos (y := 1) zero_lt_one

end Complex

namespace ODE

/-- Exact closed-form evaluation of `ODE.hayesTheta` at $-2\pi/(3\sqrt{3})$:
$\vartheta\bigl(-2\pi/(3\sqrt{3})\bigr) = 2\pi/3$. -/
theorem hayesTheta_neg_two_pi_div_three_sqrt_three :
    hayesTheta (-(2 * Real.pi / (3 * Real.sqrt 3))) = 2 * Real.pi / 3 := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hpos : 0 < 2 * Real.pi / 3 := by positivity
  have hmem : 2 * Real.pi / 3 ∈ Ioo 0 Real.pi :=
    ⟨hpos, by linarith [Real.pi_pos]⟩
  refine (hayesTheta_unique hmem ?_).symm
  rw [hayesHopfCurve_of_ne_zero hpos.ne']
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hcos, hsin]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs3.ne']

/-- Concrete delay-stability witness: $x'(t) = -x(t) - 2 x(t - 1/2)$ is asymptotically stable. -/
theorem isDelayAsympStable_scalar_witness :
    IsDelayAsympStable (Matrix.of ![![(-1 : ℝ)]]) (Matrix.of ![![(-2 : ℝ)]]) (1 / 2) := by
  rw [isDelayAsympStable_scalar_of_pos_neg (by norm_num) (by norm_num) (by norm_num)]
  have hpi : -(-2 : ℝ) * (1 / 2) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  rw [show (1 / 2 : ℝ) * (-1 : ℝ) = -(1 / 2 : ℝ) by norm_num]
  exact hpi.trans (pi_div_two_lt_neg_hayesLowerBound_neg (by norm_num))

/-- Concrete Hayes boundary instability witness: at the critical delay
$\tau_0 = 2\pi/(3\sqrt{3})$, $x'(t) = -x(t) - 2 x(t - \tau_0)$ fails asymptotic stability. -/
theorem not_isDelayAsympStable_scalar_boundary_witness :
    ¬ IsDelayAsympStable (Matrix.of ![![(-1 : ℝ)]]) (Matrix.of ![![(-2 : ℝ)]])
      (2 * Real.pi / (3 * Real.sqrt 3)) := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hτ : 0 < 2 * Real.pi / (3 * Real.sqrt 3) := by positivity
  rw [isDelayAsympStable_scalar_of_pos_neg hτ (by norm_num) (by norm_num)]
  have heq : (2 * Real.pi / (3 * Real.sqrt 3)) * (-1 : ℝ) =
      -(2 * Real.pi / (3 * Real.sqrt 3)) := by ring
  rw [heq, neg_hayesLowerBound_neg_eq hτ, hayesTheta_neg_two_pi_div_three_sqrt_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hsin]
  have hid : (2 * Real.pi / 3) / (Real.sqrt 3 / 2) =
      -(-2 : ℝ) * (2 * Real.pi / (3 * Real.sqrt 3)) := by
    field_simp [hs3.ne']
  rw [hid]
  exact lt_irrefl _

end ODE

end
