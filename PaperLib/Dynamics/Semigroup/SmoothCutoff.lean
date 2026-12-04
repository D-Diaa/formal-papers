module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Smooth Unit Bump and Radial Cutoff Maps on Normed Spaces

This module defines the canonical $C^\infty$ transition bump function $\psi : \mathbb{R} \to
[0, 1]$ satisfying $\psi(t) = 1$ for $t \le 1$, $0 < \psi(t) < 1$ for $t \in (1, 2)$, $\psi(t) =
0$ for $t \ge 2$, and $|\psi'(t)| \le 2$ everywhere, together with the radial cutoff map
$\chi_\delta(u) = \psi(\|u\|^2 / \delta^2) u$ on any real normed space $E$ ($\delta > 0$) and its
sharp global Lipschitz estimate $\|\chi_\delta(u) - \chi_\delta(\bar{u})\| \le 9 \|u - \bar{u}\|$.

## Main declarations

* `Dynamics.smoothUnitBump`: $t \mapsto \mathrm{Real.smoothTransition}(2 - t)$, with `_def`,
  `_apply`, smoothness (`contDiff_smoothUnitBump`), support/range lemmas, and global derivative
  bound `abs_deriv_smoothUnitBump_le` / `lipschitzWith_smoothUnitBump`.
* `Dynamics.radialCutoff`: $u \mapsto \psi(\|u\|^2 / \delta^2) u$ on any real normed space $E$,
  with `_def`, `_apply`, identity inside $\|u\| \le \delta$ (`radialCutoff_eq_self`), vanishing
  outside $\|u\| \ge \sqrt{2}\delta$ (`radialCutoff_eq_zero`), uniform bound
  `norm_radialCutoff_le`, and global Lipschitz bound `norm_radialCutoff_sub_le` (Lipschitz
  constant $9$).
-/

public section

open Filter Real Set
open scoped ContDiff Topology

namespace Dynamics

section SmoothUnitBump

/-- Canonical $C^\infty$ bump function $\psi : \mathbb{R} \to [0, 1]$ equal to $1$ on
$(-\infty, 1]$, strictly in $(0, 1)$ on $(1, 2)$, and $0$ on $[2, \infty)$, defined via
`Real.smoothTransition (2 - t)`. -/
noncomputable def smoothUnitBump (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t)

/-- Definitional unfolding of `Dynamics.smoothUnitBump`. -/
lemma smoothUnitBump_def (t : ℝ) :
    smoothUnitBump t = Real.smoothTransition (2 - t) := by rfl

/-- Pointwise evaluation of `Dynamics.smoothUnitBump`. -/
@[simp, grind =]
lemma smoothUnitBump_apply (t : ℝ) :
    smoothUnitBump t = Real.smoothTransition (2 - t) := by rfl

/-- `smoothUnitBump` is $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_smoothUnitBump {n : ℕ∞} : ContDiff ℝ n smoothUnitBump := by
  rw [show smoothUnitBump = fun t : ℝ ↦ Real.smoothTransition (2 - t) from rfl]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- `smoothUnitBump` is differentiable everywhere on $\mathbb{R}$. -/
@[fun_prop]
theorem differentiable_smoothUnitBump : Differentiable ℝ smoothUnitBump :=
  (contDiff_smoothUnitBump (n := 1)).differentiable one_ne_zero

/-- `smoothUnitBump` is continuous on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_smoothUnitBump : Continuous smoothUnitBump :=
  differentiable_smoothUnitBump.continuous

/-- Nonnegativity of `smoothUnitBump`. -/
lemma smoothUnitBump_nonneg (t : ℝ) : 0 ≤ smoothUnitBump t :=
  Real.smoothTransition.nonneg _

/-- Upper bound `smoothUnitBump t ≤ 1`. -/
lemma smoothUnitBump_le_one (t : ℝ) : smoothUnitBump t ≤ 1 :=
  Real.smoothTransition.le_one _

/-- For $t \le 1$, `smoothUnitBump t = 1`. -/
lemma smoothUnitBump_eq_one_of_le_one {t : ℝ} (ht : t ≤ 1) : smoothUnitBump t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- For $t \ge 2$, `smoothUnitBump t = 0`. -/
lemma smoothUnitBump_eq_zero_of_two_le {t : ℝ} (ht : 2 ≤ t) : smoothUnitBump t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- On $(1, 2)$, $0 < \mathrm{smoothUnitBump}(t) < 1$. -/
lemma smoothUnitBump_mem_Ioo {t : ℝ} (ht1 : 1 < t) (ht2 : t < 2) :
    smoothUnitBump t ∈ Set.Ioo 0 1 :=
  ⟨Real.smoothTransition.pos_of_pos (by linarith),
    Real.smoothTransition.lt_one_of_lt_one (by linarith)⟩

/-- `smoothUnitBump` is antitone on $\mathbb{R}$. -/
lemma smoothUnitBump_antitone : Antitone smoothUnitBump := fun _ _ hxy ↦
  Real.smoothTransition.monotone (by linarith)

private lemma smoothTransition_eq_inv_one_add_exp {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.smoothTransition x = (1 + Real.exp (x⁻¹ - (1 - x)⁻¹))⁻¹ := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  simp only [Real.smoothTransition, expNegInvGlue, not_le.mpr hx0, not_le.mpr h1mx, ↓reduceIte]
  have hexp_pos : 0 < Real.exp (-x⁻¹) := Real.exp_pos _
  have h1 : Real.exp (-(1 - x)⁻¹) = Real.exp (-x⁻¹) * Real.exp (x⁻¹ - (1 - x)⁻¹) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden_pos : 0 < Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹) := by positivity
  have hfac : Real.exp (-x⁻¹) + Real.exp (-(1 - x)⁻¹) =
      Real.exp (-x⁻¹) * (1 + Real.exp (x⁻¹ - (1 - x)⁻¹)) := by
    rw [h1]; ring
  rw [hfac, div_mul_cancel_left₀ hexp_pos.ne']

private lemma abs_deriv_smoothTransition_le_two (x : ℝ) :
    |deriv Real.smoothTransition x| ≤ 2 := by
  have hdiff : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  rcases le_total x 0 with hx0 | hx0
  · rcases lt_or_eq_of_le hx0 with hlt | rfl
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] 0 := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [hev.deriv_eq]
      simp
    · have hleft : derivWithin Real.smoothTransition (Iic 0) 0 = 0 := by
        have hconst : EqOn Real.smoothTransition (fun _ ↦ 0) (Iic 0) :=
          fun y hy ↦ Real.smoothTransition.zero_of_nonpos hy
        have hd0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Iic 0) 0 :=
          hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)
        exact ((hd0.congr hconst Real.smoothTransition.zero).derivWithin
          (uniqueDiffWithinAt_Iic 0))
      have hderiv_eq : deriv Real.smoothTransition 0 =
          derivWithin Real.smoothTransition (Iic 0) 0 :=
        ((hdiff 0).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm
      rw [hderiv_eq, hleft]
      simp
  · rcases le_total 1 x with hx1 | hx1
    · rcases lt_or_eq_of_le hx1 with hgt | rfl
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] 1 := by
          filter_upwards [Ioi_mem_nhds hgt] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq]
        simp
      · have hright : derivWithin Real.smoothTransition (Ici 1) 1 = 0 := by
          have hconst : EqOn Real.smoothTransition (fun _ ↦ 1) (Ici 1) :=
            fun y hy ↦ Real.smoothTransition.one_of_one_le hy
          have hd1 : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Ici 1) 1 :=
            hasDerivWithinAt_const 1 (Ici 1) (1 : ℝ)
          exact ((hd1.congr hconst Real.smoothTransition.one).derivWithin
            (uniqueDiffWithinAt_Ici 1))
        have hderiv_eq : deriv Real.smoothTransition 1 =
            derivWithin Real.smoothTransition (Ici 1) 1 :=
          ((hdiff 1).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1)).symm
        rw [hderiv_eq, hright]
        simp
    · rcases eq_or_lt_of_le hx0 with rfl | hpos
      · have hleft : derivWithin Real.smoothTransition (Iic 0) 0 = 0 := by
          have hd0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Iic 0) 0 :=
            hasDerivWithinAt_const 0 (Iic 0) (0 : ℝ)
          exact (hd0.congr (fun y hy ↦ Real.smoothTransition.zero_of_nonpos hy)
            Real.smoothTransition.zero).derivWithin (uniqueDiffWithinAt_Iic 0)
        rw [((hdiff 0).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm,
          hleft]
        simp
      · rcases eq_or_lt_of_le hx1 with rfl | hlt1
        · have hright : derivWithin Real.smoothTransition (Ici 1) 1 = 0 := by
            have hd1 : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Ici 1) 1 :=
              hasDerivWithinAt_const 1 (Ici 1) (1 : ℝ)
            exact (hd1.congr (fun y hy ↦ Real.smoothTransition.one_of_one_le hy)
              Real.smoothTransition.one).derivWithin (uniqueDiffWithinAt_Ici 1)
          rw [((hdiff 1).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 1)).symm,
            hright]
          simp
        · have h1mx : 0 < 1 - x := sub_pos.mpr hlt1
          have hx_ne : x ≠ 0 := hpos.ne'
          have h1mx_ne : 1 - x ≠ 0 := h1mx.ne'
          set phi : ℝ → ℝ := fun z ↦ (1 + Real.exp (z⁻¹ - (1 - z)⁻¹))⁻¹
          have hEqOn : EqOn Real.smoothTransition phi (Ioo 0 1) :=
            fun z hz ↦ smoothTransition_eq_inv_one_add_exp hz.1 hz.2
          have hphi_deriv : HasDerivAt phi
              (Real.exp (x⁻¹ - (1 - x)⁻¹) / (1 + Real.exp (x⁻¹ - (1 - x)⁻¹)) ^ 2 *
                (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2)) x := by
            have hd_inv1 : HasDerivAt (fun z : ℝ ↦ z⁻¹) (-(x ^ 2)⁻¹) x :=
              hasDerivAt_inv hx_ne
            have hd_1mz : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x :=
              ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
            have hd_inv2 : HasDerivAt (fun z : ℝ ↦ (1 - z)⁻¹) (-(-1) / (1 - x) ^ 2) x :=
              (hasDerivAt_inv h1mx_ne).comp x hd_1mz |>.congr_deriv (by ring)
            have hd_exp_arg : HasDerivAt (fun z : ℝ ↦ z⁻¹ - (1 - z)⁻¹)
                (-(x ^ 2)⁻¹ - -(-1) / (1 - x) ^ 2) x := hd_inv1.sub hd_inv2
            have hd_exp : HasDerivAt (fun z : ℝ ↦ 1 + Real.exp (z⁻¹ - (1 - z)⁻¹))
                (Real.exp (x⁻¹ - (1 - x)⁻¹) * (-(x ^ 2)⁻¹ - -(-1) / (1 - x) ^ 2)) x :=
              ((hasDerivAt_const x (1 : ℝ)).add
                ((Real.hasDerivAt_exp _).comp x hd_exp_arg)).congr_deriv (by simp)
            have hden_pos : 0 < 1 + Real.exp (x⁻¹ - (1 - x)⁻¹) := by positivity
            have hd_phi := (hasDerivAt_inv hden_pos.ne').comp x hd_exp
            refine hd_phi.congr_deriv ?_
            have halg : -(x ^ 2)⁻¹ - -(-1) / (1 - x) ^ 2 = -(x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) := by
              field_simp [hx_ne, h1mx_ne]
              ring
            rw [halg]
            ring
          have hderiv_val : deriv Real.smoothTransition x =
              Real.exp (x⁻¹ - (1 - x)⁻¹) / (1 + Real.exp (x⁻¹ - (1 - x)⁻¹)) ^ 2 *
                (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) := by
            have hev : Real.smoothTransition =ᶠ[𝓝 x] phi :=
              eventuallyEq_of_mem (Ioo_mem_nhds hpos hlt1) hEqOn
            rw [hev.deriv_eq]
            exact hphi_deriv.deriv
          set u : ℝ := 2 * x - 1
          have hu_abs : |u| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
          have hu2_lt : u ^ 2 < 1 := by
            have := sq_lt_one_iff_abs_lt_one (a := u)
            exact this.mpr hu_abs
          have h1mu2_pos : 0 < 1 - u ^ 2 := sub_pos.mpr hu2_lt
          set w : ℝ := x⁻¹ - (1 - x)⁻¹
          have h1mu2 : 1 - u ^ 2 = 4 * x * (1 - x) := by dsimp only [u]; ring
          have hw_eq : w = -(4 * u) / (1 - u ^ 2) := by
            rw [h1mu2]
            dsimp only [w, u]
            field_simp [hx_ne, h1mx_ne]
            ring
          have hsum_sq : x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2 = 8 * (1 + u ^ 2) / (1 - u ^ 2) ^ 2 := by
            rw [h1mu2]
            dsimp only [u]
            field_simp [hx_ne, h1mx_ne]
            ring
          have hexp_sq : Real.exp w / (1 + Real.exp w) ^ 2 = (2 * Real.cosh (w / 2))⁻¹ ^ 2 := by
            have hcosh : 2 * Real.cosh (w / 2) = Real.exp (w / 2) + Real.exp (-(w / 2)) := by
              rw [Real.cosh_eq]; ring
            have hmul : Real.exp w = Real.exp (w / 2) * Real.exp (w / 2) := by
              rw [← Real.exp_add]; congr 1; ring
            have h1w : 1 = Real.exp (w / 2) * Real.exp (-(w / 2)) := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have hexp_pos : 0 < Real.exp (w / 2) := Real.exp_pos _
            have hcosh_pos : 0 < Real.cosh (w / 2) := Real.cosh_pos _
            rw [hcosh, hmul]
            nth_rw 1 [h1w]
            field_simp [hexp_pos.ne', hcosh_pos.ne']
            ring
          have hsinh_ge : |w / 2| ≤ |Real.sinh (w / 2)| := by
            have hpos_part : ∀ r : ℝ, 0 ≤ r → r ≤ Real.sinh r := fun r hr ↦ by
              rcases eq_or_lt_of_le hr with rfl | hpos
              · simp
              · have hs_deriv : ∀ s : ℝ,
                    HasDerivAt (fun t : ℝ ↦ Real.sinh t - t) (Real.cosh s - 1) s := fun s ↦ by
                  have hd : HasDerivAt (fun t : ℝ ↦ (Real.exp t - Real.exp (-t)) / 2 - t)
                      (Real.cosh s - 1) s := by
                    have h1 := Real.hasDerivAt_exp s
                    have h2 := (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
                    have h12 := (h1.sub h2).div_const 2 |>.sub (hasDerivAt_id s)
                    refine h12.congr_deriv ?_
                    rw [Real.cosh_eq]
                    ring
                  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
                  dsimp only
                  rw [Real.sinh_eq]
                obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ Real.sinh s - s)
                  (fun s ↦ Real.cosh s - 1) hpos
                  (Real.continuous_sinh.sub continuous_id).continuousOn
                  fun s _ ↦ hs_deriv s
                have hcosh_ge : 1 ≤ Real.cosh c := by
                  have hsq : 0 ≤ (Real.exp (c / 2) - Real.exp (-(c / 2))) ^ 2 := sq_nonneg _
                  have hmul : Real.exp (c / 2) * Real.exp (-(c / 2)) = 1 := by
                    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
                  have hexp_c : Real.exp c = Real.exp (c / 2) ^ 2 := by
                    rw [sq, ← Real.exp_add]; congr 1; ring
                  have hexp_nc : Real.exp (-c) = Real.exp (-(c / 2)) ^ 2 := by
                    rw [sq, ← Real.exp_add]; congr 1; ring
                  rw [Real.cosh_eq, hexp_c, hexp_nc]
                  nlinarith
                rw [Real.sinh_zero, sub_zero, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hc
                have hnn : 0 ≤ (Real.cosh c - 1) * r := mul_nonneg (by linarith) hr
                linarith
            rcases le_total 0 (w / 2) with hw0 | hw0
            · have hs := hpos_part (w / 2) hw0
              rw [abs_of_nonneg hw0, abs_of_nonneg (hw0.trans hs)]
              exact hs
            · have hs := hpos_part (-(w / 2)) (neg_nonneg.mpr hw0)
              have hs' : Real.sinh (w / 2) ≤ w / 2 := by
                have := Real.sinh_neg (w / 2)
                linarith
              rw [abs_of_nonpos hw0, abs_of_nonpos (hs'.trans hw0)]
              linarith
          have hcosh_lb : (1 + u ^ 2) / (1 - u ^ 2) ^ 2 ≤ Real.cosh (w / 2) ^ 2 := by
            have hsq1 : (w / 2) ^ 2 ≤ Real.sinh (w / 2) ^ 2 := sq_le_sq.mpr hsinh_ge
            have hcosh_id : Real.cosh (w / 2) ^ 2 = 1 + Real.sinh (w / 2) ^ 2 := by
              linarith [Real.cosh_sq_sub_sinh_sq (w / 2)]
            have hw2 : (w / 2) ^ 2 = 4 * u ^ 2 / (1 - u ^ 2) ^ 2 := by
              rw [hw_eq]
              field_simp [h1mu2_pos.ne']
              ring
            have hnum : 1 + u ^ 2 ≤ (1 - u ^ 2) ^ 2 + 4 * u ^ 2 := by
              nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]
            calc (1 + u ^ 2) / (1 - u ^ 2) ^ 2
                ≤ ((1 - u ^ 2) ^ 2 + 4 * u ^ 2) / (1 - u ^ 2) ^ 2 :=
                  div_le_div_of_nonneg_right hnum (sq_nonneg _)
              _ = 1 + 4 * u ^ 2 / (1 - u ^ 2) ^ 2 := by
                  field_simp [h1mu2_pos.ne']
              _ = 1 + (w / 2) ^ 2 := by rw [hw2]
              _ ≤ 1 + Real.sinh (w / 2) ^ 2 := add_le_add_right hsq1 1
              _ = Real.cosh (w / 2) ^ 2 := hcosh_id.symm
          have hpos_val : 0 ≤ deriv Real.smoothTransition x := by
            rw [hderiv_val]; positivity
          rw [abs_of_nonneg hpos_val, hderiv_val]
          change Real.exp w / (1 + Real.exp w) ^ 2 * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) ≤ 2
          rw [hexp_sq, hsum_sq]
          have hcosh_pos : 0 < Real.cosh (w / 2) := Real.cosh_pos _
          calc (2 * Real.cosh (w / 2))⁻¹ ^ 2 * (8 * (1 + u ^ 2) / (1 - u ^ 2) ^ 2)
              = 2 * ((1 + u ^ 2) / (1 - u ^ 2) ^ 2 / Real.cosh (w / 2) ^ 2) := by
                field_simp [hcosh_pos.ne', h1mu2_pos.ne']; ring
            _ ≤ 2 * 1 := by
                have : (1 + u ^ 2) / (1 - u ^ 2) ^ 2 / Real.cosh (w / 2) ^ 2 ≤ 1 :=
                  (div_le_one (sq_pos_of_pos hcosh_pos)).mpr hcosh_lb
                linarith
            _ = 2 := mul_one 2

/-- Derivative of `smoothUnitBump` is globally bounded by `2` in absolute value. -/
theorem abs_deriv_smoothUnitBump_le (t : ℝ) :
    |deriv smoothUnitBump t| ≤ 2 := by
  have hcomp : HasDerivAt smoothUnitBump (-deriv Real.smoothTransition (2 - t)) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t :=
      ((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hsm := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (2 - t)).hasDerivAt
    exact (hsm.comp t hd).congr_deriv (by ring)
  rw [show deriv smoothUnitBump t = -deriv Real.smoothTransition (2 - t) from hcomp.deriv, abs_neg]
  exact abs_deriv_smoothTransition_le_two (2 - t)

/-- `smoothUnitBump` is globally Lipschitz with constant `2`. -/
theorem lipschitzWith_smoothUnitBump : LipschitzWith 2 smoothUnitBump := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_smoothUnitBump fun t ↦ ?_
  rw [← NNReal.coe_le_coe]
  simpa [Real.norm_eq_abs] using abs_deriv_smoothUnitBump_le t

/-- Pairwise Lipschitz bound `|smoothUnitBump a - smoothUnitBump b| ≤ 2 * |a - b|`. -/
theorem abs_smoothUnitBump_sub_le (a b : ℝ) :
    |smoothUnitBump a - smoothUnitBump b| ≤ 2 * |a - b| := by
  simpa [Real.dist_eq, NNReal.coe_ofNat] using lipschitzWith_smoothUnitBump.dist_le_mul a b

end SmoothUnitBump

section RadialCutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical $C^\infty$-coefficient radial cutoff map
$\chi_\delta(u) = \psi(\|u\|^2 / \delta^2) u$ on any real normed space $E$ with radius
parameter $\delta > 0$. -/
noncomputable def radialCutoff (δ : ℝ) (u : E) : E :=
  smoothUnitBump (‖u‖ ^ 2 / δ ^ 2) • u

/-- Definitional unfolding of `Dynamics.radialCutoff`. -/
lemma radialCutoff_def (δ : ℝ) (u : E) :
    radialCutoff δ u = smoothUnitBump (‖u‖ ^ 2 / δ ^ 2) • u := by rfl

/-- Evaluation lemma for `Dynamics.radialCutoff`. -/
@[simp, grind =]
lemma radialCutoff_apply (δ : ℝ) (u : E) :
    radialCutoff δ u = smoothUnitBump (‖u‖ ^ 2 / δ ^ 2) • u := by rfl

/-- Inside the closed ball $\|u\| \le \delta$, `radialCutoff δ u = u`. -/
lemma radialCutoff_eq_self {δ : ℝ} (hδ : 0 < δ) {u : E} (hu : ‖u‖ ≤ δ) :
    radialCutoff δ u = u := by
  have hle : ‖u‖ ^ 2 / δ ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hδ)]
    exact sq_le_sq' (by linarith [norm_nonneg u]) hu
  rw [radialCutoff_apply, smoothUnitBump_eq_one_of_le_one hle, one_smul]

/-- Outside the ball $\|u\| \ge \sqrt{2} \delta$, `radialCutoff δ u = 0`. -/
lemma radialCutoff_eq_zero {δ : ℝ} (hδ : 0 < δ) {u : E} (hu : Real.sqrt 2 * δ ≤ ‖u‖) :
    radialCutoff δ u = 0 := by
  have hge : 2 ≤ ‖u‖ ^ 2 / δ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hδ)]
    have hsq : 2 * δ ^ 2 = (Real.sqrt 2 * δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq]
    have hneg : -(‖u‖) ≤ Real.sqrt 2 * δ := by
      have : 0 ≤ Real.sqrt 2 * δ := by positivity
      linarith [norm_nonneg u]
    exact sq_le_sq' hneg hu
  rw [radialCutoff_apply, smoothUnitBump_eq_zero_of_two_le hge, zero_smul]

/-- Global uniform bound `‖radialCutoff δ u‖ ≤ √2 * δ`. -/
lemma norm_radialCutoff_le {δ : ℝ} (hδ : 0 < δ) (u : E) :
    ‖radialCutoff δ u‖ ≤ Real.sqrt 2 * δ := by
  rcases le_or_gt (Real.sqrt 2 * δ) ‖u‖ with hu | hu
  · rw [radialCutoff_eq_zero hδ hu, norm_zero]
    positivity
  · rw [radialCutoff_apply, norm_smul, Real.norm_of_nonneg (smoothUnitBump_nonneg _)]
    calc smoothUnitBump (‖u‖ ^ 2 / δ ^ 2) * ‖u‖
        ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right (smoothUnitBump_le_one _) (norm_nonneg u)
      _ = ‖u‖ := one_mul _
      _ ≤ Real.sqrt 2 * δ := hu.le

private lemma norm_radialCutoff_sub_le_of_le {δ : ℝ} (hδ : 0 < δ) {u v : E}
    (huv : ‖u‖ ≤ ‖v‖) : ‖radialCutoff δ u - radialCutoff δ v‖ ≤ 9 * ‖u - v‖ := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  rcases le_or_gt (Real.sqrt 2 * δ) ‖u‖ with hu | hu
  · have hv : Real.sqrt 2 * δ ≤ ‖v‖ := hu.trans huv
    rw [radialCutoff_eq_zero hδ hu, radialCutoff_eq_zero hδ hv, sub_zero, norm_zero]
    positivity
  · rcases le_or_gt (Real.sqrt 2 * δ) ‖v‖ with hv | hv
    · have hzero : radialCutoff δ v = 0 := radialCutoff_eq_zero hδ hv
      have hψ2 : smoothUnitBump 2 = 0 := smoothUnitBump_eq_zero_of_two_le le_rfl
      have hdiff_r : Real.sqrt 2 * δ - ‖u‖ ≤ ‖v‖ - ‖u‖ := by linarith
      have hsub_norm : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le v u
      have hmul_r : ‖u‖ * (Real.sqrt 2 * δ + ‖u‖) ≤ 4 * δ ^ 2 := by
        have h1 : ‖u‖ ≤ Real.sqrt 2 * δ := hu.le
        have h2 : Real.sqrt 2 * δ + ‖u‖ ≤ 2 * (Real.sqrt 2 * δ) := by linarith
        calc ‖u‖ * (Real.sqrt 2 * δ + ‖u‖)
            ≤ (Real.sqrt 2 * δ) * (2 * (Real.sqrt 2 * δ)) := by gcongr
          _ = 2 * (Real.sqrt 2 * δ) ^ 2 := by ring
          _ = 2 * (2 * δ ^ 2) := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
          _ = 4 * δ ^ 2 := by ring
      rw [hzero, sub_zero, radialCutoff_apply, norm_smul, Real.norm_eq_abs, ← sub_zero
        (smoothUnitBump (‖u‖ ^ 2 / δ ^ 2)), ← hψ2]
      calc |smoothUnitBump (‖u‖ ^ 2 / δ ^ 2) - smoothUnitBump 2| * ‖u‖
          ≤ (2 * |‖u‖ ^ 2 / δ ^ 2 - 2|) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (abs_smoothUnitBump_sub_le _ _) hu0
        _ = 2 * (2 - ‖u‖ ^ 2 / δ ^ 2) * ‖u‖ := by
            have hlt2 : ‖u‖ ^ 2 / δ ^ 2 ≤ 2 := by
              rw [div_le_iff₀ hδ2, show 2 * δ ^ 2 = (Real.sqrt 2 * δ) ^ 2 by
                rw [mul_pow, Real.sq_sqrt (by norm_num)]]
              exact sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hu.le
            rw [abs_of_nonpos (by linarith), neg_sub]
        _ = 2 * (‖u‖ * (Real.sqrt 2 * δ + ‖u‖) / δ ^ 2) * (Real.sqrt 2 * δ - ‖u‖) := by
            have h2sq : (Real.sqrt 2 * δ) ^ 2 = 2 * δ ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
            have hsub :
                2 * δ ^ 2 - ‖u‖ ^ 2 = (Real.sqrt 2 * δ + ‖u‖) * (Real.sqrt 2 * δ - ‖u‖) := by
              rw [← h2sq]; ring
            calc 2 * (2 - ‖u‖ ^ 2 / δ ^ 2) * ‖u‖
                = 2 * ((2 * δ ^ 2 - ‖u‖ ^ 2) / δ ^ 2) * ‖u‖ := by field_simp [hδ2.ne']
              _ = 2 * (((Real.sqrt 2 * δ + ‖u‖) * (Real.sqrt 2 * δ - ‖u‖)) / δ ^ 2) * ‖u‖ := by
                  rw [hsub]
              _ = 2 * (‖u‖ * (Real.sqrt 2 * δ + ‖u‖) / δ ^ 2) * (Real.sqrt 2 * δ - ‖u‖) := by ring
        _ ≤ 2 * (4 * δ ^ 2 / δ ^ 2) * ‖u - v‖ := by
            have hcoeff : ‖u‖ * (Real.sqrt 2 * δ + ‖u‖) / δ ^ 2 ≤ 4 * δ ^ 2 / δ ^ 2 :=
              div_le_div_of_nonneg_right hmul_r hδ2.le
            have hnn1 : 0 ≤ ‖u‖ * (Real.sqrt 2 * δ + ‖u‖) / δ ^ 2 := by positivity
            have hnn2 : 0 ≤ Real.sqrt 2 * δ - ‖u‖ := by linarith
            calc 2 * (‖u‖ * (Real.sqrt 2 * δ + ‖u‖) / δ ^ 2) * (Real.sqrt 2 * δ - ‖u‖)
                ≤ 2 * (4 * δ ^ 2 / δ ^ 2) * (Real.sqrt 2 * δ - ‖u‖) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (by norm_num)) hnn2
              _ ≤ 2 * (4 * δ ^ 2 / δ ^ 2) * ‖u - v‖ :=
                  mul_le_mul_of_nonneg_left (hdiff_r.trans hsub_norm) (by positivity)
        _ = 8 * ‖u - v‖ := by field_simp [hδ2.ne']; ring
        _ ≤ 9 * ‖u - v‖ := by linarith [norm_nonneg (u - v)]
    · have hdecomp : radialCutoff δ u - radialCutoff δ v =
          (smoothUnitBump (‖u‖ ^ 2 / δ ^ 2) - smoothUnitBump (‖v‖ ^ 2 / δ ^ 2)) • u +
            smoothUnitBump (‖v‖ ^ 2 / δ ^ 2) • (u - v) := by
        simp only [radialCutoff_apply, sub_smul, smul_sub]; abel
      have hterm1 : ‖(smoothUnitBump (‖u‖ ^ 2 / δ ^ 2) -
            smoothUnitBump (‖v‖ ^ 2 / δ ^ 2)) • u‖ ≤ 8 * ‖u - v‖ := by
        have hmul_r : ‖u‖ * (‖u‖ + ‖v‖) ≤ 4 * δ ^ 2 := by
          have h2 : ‖u‖ + ‖v‖ ≤ 2 * (Real.sqrt 2 * δ) := by linarith
          calc ‖u‖ * (‖u‖ + ‖v‖)
              ≤ (Real.sqrt 2 * δ) * (2 * (Real.sqrt 2 * δ)) := by gcongr
            _ = 2 * (Real.sqrt 2 * δ) ^ 2 := by ring
            _ = 2 * (2 * δ ^ 2) := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
            _ = 4 * δ ^ 2 := by ring
        have hsub_norm : ‖v‖ - ‖u‖ ≤ ‖u - v‖ := by
          simpa [norm_sub_rev] using norm_sub_norm_le v u
        rw [norm_smul, Real.norm_eq_abs]
        calc |smoothUnitBump (‖u‖ ^ 2 / δ ^ 2) - smoothUnitBump (‖v‖ ^ 2 / δ ^ 2)| * ‖u‖
            ≤ (2 * |‖u‖ ^ 2 / δ ^ 2 - ‖v‖ ^ 2 / δ ^ 2|) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (abs_smoothUnitBump_sub_le _ _) hu0
          _ = 2 * (‖u‖ * (‖u‖ + ‖v‖) / δ ^ 2) * (‖v‖ - ‖u‖) := by
              have hnonpos : ‖u‖ ^ 2 / δ ^ 2 - ‖v‖ ^ 2 / δ ^ 2 ≤ 0 := by
                rw [sub_nonpos]
                exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) huv) hδ2.le
              rw [abs_of_nonpos hnonpos, neg_sub]
              field_simp [hδ2.ne']; ring
          _ ≤ 2 * (4 * δ ^ 2 / δ ^ 2) * ‖u - v‖ := by
              have hcoeff : ‖u‖ * (‖u‖ + ‖v‖) / δ ^ 2 ≤ 4 * δ ^ 2 / δ ^ 2 :=
                div_le_div_of_nonneg_right hmul_r hδ2.le
              calc 2 * (‖u‖ * (‖u‖ + ‖v‖) / δ ^ 2) * (‖v‖ - ‖u‖)
                  ≤ 2 * (4 * δ ^ 2 / δ ^ 2) * (‖v‖ - ‖u‖) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff (by norm_num))
                      (sub_nonneg.mpr huv)
                _ ≤ 2 * (4 * δ ^ 2 / δ ^ 2) * ‖u - v‖ :=
                    mul_le_mul_of_nonneg_left hsub_norm (by positivity)
          _ = 8 * ‖u - v‖ := by field_simp [hδ2.ne']; ring
      have hterm2 : ‖smoothUnitBump (‖v‖ ^ 2 / δ ^ 2) • (u - v)‖ ≤ 1 * ‖u - v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (smoothUnitBump_nonneg _)]
        exact mul_le_mul_of_nonneg_right (smoothUnitBump_le_one _) (norm_nonneg _)
      rw [hdecomp]
      calc ‖(smoothUnitBump (‖u‖ ^ 2 / δ ^ 2) - smoothUnitBump (‖v‖ ^ 2 / δ ^ 2)) • u +
              smoothUnitBump (‖v‖ ^ 2 / δ ^ 2) • (u - v)‖
          ≤ ‖(smoothUnitBump (‖u‖ ^ 2 / δ ^ 2) - smoothUnitBump (‖v‖ ^ 2 / δ ^ 2)) • u‖ +
              ‖smoothUnitBump (‖v‖ ^ 2 / δ ^ 2) • (u - v)‖ := norm_add_le _ _
        _ ≤ 8 * ‖u - v‖ + 1 * ‖u - v‖ := add_le_add hterm1 hterm2
        _ = 9 * ‖u - v‖ := by ring

/-- Global Lipschitz bound `‖radialCutoff δ u - radialCutoff δ v‖ ≤ 9 * ‖u - v‖` on any
real normed space $E$. -/
theorem norm_radialCutoff_sub_le {δ : ℝ} (hδ : 0 < δ) (u v : E) :
    ‖radialCutoff δ u - radialCutoff δ v‖ ≤ 9 * ‖u - v‖ := by
  rcases le_total ‖u‖ ‖v‖ with huv | hvu
  · exact norm_radialCutoff_sub_le_of_le hδ huv
  · simpa only [norm_sub_rev] using norm_radialCutoff_sub_le_of_le hδ hvu

/-- `radialCutoff δ` is globally `9`-Lipschitz on any real normed space $E$. -/
theorem lipschitzWith_radialCutoff {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith 9 (radialCutoff δ : E → E) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [dist_eq_norm] using norm_radialCutoff_sub_le hδ u v

end RadialCutoff

end Dynamics

end
