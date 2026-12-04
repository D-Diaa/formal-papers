/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Sharp One-Dimensional Sobolev Inequality on `ℝ`

This module establishes the sharp one-dimensional Sobolev inequality on `ℝ` for every exponent
`p > 2` and frequency parameter `α > 0`:
`(∫ (W_α'^2 + α^2 W_α^2)) / (∫ W_α^p)^(2/p) ≤ (∫ (f'^2 + α^2 f^2)) / (∫ |f|^p)^(2/p)`
for all `f ∈ C^1_c(ℝ)` with `∫ |f|^p > 0`, where `W_α(t) = cosh(((p - 2) / 2) * α * t)^(-2/(p-2))`
is the rescaled hyperbolic secant soliton. The proof uses an elementary Bogomolny factorization,
the Fundamental Theorem of Calculus, and weighted AM–GM under standard Lean axioms.

## Main declarations

* `PaperLib.Analysis.Sobolev.solitonProfile1D`,
  `PaperLib.Analysis.Sobolev.solitonProfile1D_def`,
  `PaperLib.Analysis.Sobolev.solitonProfile1D_pos`,
  `PaperLib.Analysis.Sobolev.solitonProfile1D_le_one`,
  `PaperLib.Analysis.Sobolev.solitonProfile1D_rpow_sub_two`,
  `PaperLib.Analysis.Sobolev.solitonProfile1D_le_exp`,
  `PaperLib.Analysis.Sobolev.hasDerivAt_solitonProfile1D`:
  the unit-amplitude hyperbolic secant soliton profile and its pointwise bounds and derivative.
* `PaperLib.Analysis.Sobolev.solitonProfile1D_integrable`,
  `PaperLib.Analysis.Sobolev.solitonProfile1D_virial_identity`,
  `PaperLib.Analysis.Sobolev.solitonProfile1D_lp_pos`:
  integrability, virial energy–`L^p` balance, and strict positivity of `∫ W₁^p`.
* `PaperLib.Analysis.Sobolev.sharp_oneDim_sobolev_inequality`:
  the sharp one-dimensional Sobolev inequality on `ℝ` for `p > 2` and `α > 0`.

## References

* G. A. Bliss, *An integral inequality*, J. London Math. Soc. **5** (1930), 40–46.
* F. Catrina and Z.-Q. Wang, *On the Caffarelli–Kohn–Nirenberg inequalities: sharp constants,
  existence (and nonexistence), and symmetry of extremal functions*, Comm. Pure Appl. Math.
  **54** (2001), no. 2, 229–258.
* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics **14**, AMS, 2001.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Interval NNReal Topology

namespace PaperLib.Analysis.Sobolev

/-! ### 1. Hyperbolic Secant Soliton Profile and Virial Identity -/

/-- The unit-amplitude one-dimensional hyperbolic secant soliton profile
`W₁(t) = cosh(((p - 2) / 2) * t) ^ (-(2 / (p - 2)))` attaining the sharp 1D Sobolev inequality
for `p > 2`. -/
def solitonProfile1D (p t : ℝ) : ℝ :=
  (Real.cosh (((p - 2) / 2) * t)) ^ (-(2 / (p - 2)))

/-- Definitional unfolding of `solitonProfile1D`. -/
theorem solitonProfile1D_def (p t : ℝ) :
    solitonProfile1D p t = (Real.cosh (((p - 2) / 2) * t)) ^ (-(2 / (p - 2))) := by
  rfl

/-- Strict positivity of `solitonProfile1D`. -/
theorem solitonProfile1D_pos (p t : ℝ) : 0 < solitonProfile1D p t :=
  Real.rpow_pos_of_pos (Real.cosh_pos _) _

/-- Upper bound `solitonProfile1D p t ≤ 1` for all `p > 2` and `t : ℝ`. -/
theorem solitonProfile1D_le_one {p : ℝ} (hp : 2 < p) (t : ℝ) :
    solitonProfile1D p t ≤ 1 := by
  unfold solitonProfile1D
  have hβ : 0 < (p - 2) / 2 := by linarith
  have hexp : -(2 / (p - 2)) ≤ 0 := by
    have : 0 < 2 / (p - 2) := by positivity
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos (Real.one_le_cosh _) hexp

/-- First derivative of `solitonProfile1D p` for `p > 2`:
`(solitonProfile1D p)'(t) = -tanh(((p - 2) / 2) * t) * solitonProfile1D p t`. -/
theorem hasDerivAt_solitonProfile1D {p : ℝ} (hp : 2 < p) (t : ℝ) :
    HasDerivAt (solitonProfile1D p)
      (-Real.tanh (((p - 2) / 2) * t) * solitonProfile1D p t) t := by
  have hp2 : p - 2 ≠ 0 := by linarith
  set β : ℝ := (p - 2) / 2
  have hinner : HasDerivAt (fun s ↦ Real.cosh (β * s)) (Real.sinh (β * t) * β) t := by
    have h1 : HasDerivAt (fun s ↦ β * s) β t := by
      simpa using (hasDerivAt_id t).const_mul β
    exact (Real.hasDerivAt_cosh (β * t)).comp t h1
  have hpow := hinner.rpow_const (p := -(2 / (p - 2))) (Or.inl (Real.cosh_pos _).ne')
  change HasDerivAt (fun s ↦ (Real.cosh (β * s)) ^ (-(2 / (p - 2)))) _ t
  convert hpow using 1
  have hcosh_pos : 0 < Real.cosh (β * t) := Real.cosh_pos _
  rw [show solitonProfile1D p t = (Real.cosh (β * t)) ^ (-(2 / (p - 2))) from rfl]
  rw [Real.rpow_sub hcosh_pos, Real.rpow_one, Real.tanh_eq_sinh_div_cosh]
  field_simp [hp2, hcosh_pos.ne']
  ring

private lemma solitonProfile1D_zero (p : ℝ) : solitonProfile1D p 0 = 1 := by
  simp [solitonProfile1D]

private lemma solitonProfile1D_neg (p t : ℝ) :
    solitonProfile1D p (-t) = solitonProfile1D p t := by
  simp [solitonProfile1D, mul_neg, Real.cosh_neg]

/-- Power reduction `solitonProfile1D p t ^ (p - 2) = cosh(((p - 2) / 2) * t) ^ (-2)` for
`p > 2`. -/
theorem solitonProfile1D_rpow_sub_two {p : ℝ} (hp : 2 < p) (t : ℝ) :
    solitonProfile1D p t ^ (p - 2) = (Real.cosh (((p - 2) / 2) * t)) ^ (-2 : ℝ) := by
  unfold solitonProfile1D
  rw [← Real.rpow_mul (Real.cosh_pos _).le]
  have hp2 : p - 2 ≠ 0 := by linarith
  congr 1
  field_simp [hp2]

/-- Exponential decay bound `solitonProfile1D p t ≤ 2^(2 / (p - 2)) * exp(-|t|)` for `p > 2`. -/
theorem solitonProfile1D_le_exp {p : ℝ} (hp : 2 < p) (t : ℝ) :
    solitonProfile1D p t ≤ (2 : ℝ) ^ (2 / (p - 2)) * Real.exp (-|t|) := by
  set β : ℝ := (p - 2) / 2
  have hβ : 0 < β := by positivity
  have hcosh_ge : Real.exp (β * |t|) / 2 ≤ Real.cosh (β * t) := by
    have h1 : Real.cosh (β * t) = Real.cosh (β * |t|) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, mul_neg, Real.cosh_neg]
    rw [h1, Real.cosh_eq]
    linarith [Real.exp_pos (-(β * |t|))]
  have hpos_lhs : 0 < Real.exp (β * |t|) / 2 := by positivity
  have hneg_exp : -(2 / (p - 2)) ≤ 0 := by
    have : 0 < 2 / (p - 2) := by positivity
    linarith
  have hstep : (Real.cosh (β * t)) ^ (-(2 / (p - 2))) ≤
      (Real.exp (β * |t|) / 2) ^ (-(2 / (p - 2))) :=
    Real.rpow_le_rpow_of_nonpos hpos_lhs hcosh_ge hneg_exp
  refine hstep.trans_eq ?_
  rw [Real.div_rpow (Real.exp_pos _).le (by norm_num),
    ← Real.exp_mul, Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]
  congr 2
  have hp2 : p - 2 ≠ 0 := by linarith
  dsimp only [β]
  field_simp [hp2]

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ Real.exp (-(c * |t|))) := by
  have hpos : IntegrableOn (fun t : ℝ ↦ Real.exp (-(c * |t|))) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -c) (by linarith) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_pos (mem_Ioi.mp ht)]
    ring_nf
  have hneg : IntegrableOn (fun t : ℝ ↦ Real.exp (-(c * |t|))) (Iic 0) := by
    have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (c * t)) (Iic 0) :=
      integrableOn_exp_mul_Iic hc 0
    refine h1.congr_fun ?_ measurableSet_Iic
    intro t ht
    dsimp only
    rw [abs_of_nonpos (mem_Iic.mp ht)]
    ring_nf
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

/-- Integrability of `W₁^2`, `(W₁')^2`, and `W₁^p` on `ℝ` for every `p > 2`. -/
theorem solitonProfile1D_integrable {p : ℝ} (hp : 2 < p) :
    Integrable (fun t : ℝ ↦ solitonProfile1D p t ^ 2) ∧
      Integrable (fun t : ℝ ↦ deriv (solitonProfile1D p) t ^ 2) ∧
      Integrable (fun t : ℝ ↦ solitonProfile1D p t ^ p) := by
  set C : ℝ := (2 : ℝ) ^ (2 / (p - 2))
  have hC : 0 < C := by positivity
  have hW_cont : Continuous (solitonProfile1D p) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inl (Real.cosh_pos _).ne'
  have hW_deriv : ∀ t, deriv (solitonProfile1D p) t =
      -Real.tanh (((p - 2) / 2) * t) * solitonProfile1D p t :=
    fun t ↦ (hasDerivAt_solitonProfile1D hp t).deriv
  have hsq : Integrable (fun t : ℝ ↦ solitonProfile1D p t ^ 2) := by
    refine ((integrable_exp_neg_mul_abs (c := 2) (by norm_num)).const_mul (C ^ 2)).mono'
      (hW_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle := solitonProfile1D_le_exp hp t
    have hsq_le : solitonProfile1D p t ^ 2 ≤ (C * Real.exp (-|t|)) ^ 2 :=
      pow_le_pow_left₀ (solitonProfile1D_pos p t).le hle 2
    refine hsq_le.trans_eq ?_
    rw [mul_pow, show Real.exp (-|t|) ^ 2 = Real.exp (-(2 * |t|)) by
      rw [sq, ← Real.exp_add]; congr 1; ring]
  have hd_cont : Continuous (deriv (solitonProfile1D p)) := by
    have h1 : deriv (solitonProfile1D p) =
        fun t ↦ -Real.tanh (((p - 2) / 2) * t) * solitonProfile1D p t := funext hW_deriv
    rw [h1]
    have htanh : Continuous Real.tanh := by
      rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
      exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
    exact (htanh.comp (continuous_const.mul continuous_id)).neg.mul hW_cont
  have hd_sq : Integrable (fun t : ℝ ↦ deriv (solitonProfile1D p) t ^ 2) := by
    refine hsq.mono' (hd_cont.pow 2).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), hW_deriv t, mul_pow, neg_sq]
    have htanh_le : Real.tanh (((p - 2) / 2) * t) ^ 2 ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_le_one (sq_pos_of_pos (Real.cosh_pos _))]
      linarith [Real.cosh_sq_sub_sinh_sq (((p - 2) / 2) * t)]
    nlinarith [sq_nonneg (solitonProfile1D p t)]
  have hp_int : Integrable (fun t : ℝ ↦ solitonProfile1D p t ^ p) := by
    refine hsq.mono'
      (hW_cont.rpow_const fun _ ↦ Or.inl (solitonProfile1D_pos p _).ne').aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (solitonProfile1D_pos p t).le _)]
    rw [← Real.rpow_natCast (solitonProfile1D p t) 2]
    exact Real.rpow_le_rpow_of_exponent_ge (solitonProfile1D_pos p t)
      (solitonProfile1D_le_one hp t) (by norm_num; linarith)
  exact ⟨hsq, hd_sq, hp_int⟩

/-- Virial energy–`L^p` balance `∫ (W₁'^2 + W₁^2) = (p / 2) * ∫ W₁^p` for `p > 2`. -/
theorem solitonProfile1D_virial_identity {p : ℝ} (hp : 2 < p) :
    ∫ t : ℝ, (deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2) =
      (p / 2) * ∫ t : ℝ, solitonProfile1D p t ^ p := by
  set β : ℝ := (p - 2) / 2
  have hβ : 0 < β := by positivity
  obtain ⟨hsq, hd_sq, hp_int⟩ := solitonProfile1D_integrable hp
  have hW_deriv : ∀ t, deriv (solitonProfile1D p) t = -Real.tanh (β * t) * solitonProfile1D p t :=
    fun t ↦ (hasDerivAt_solitonProfile1D hp t).deriv
  have hd_sq_id : ∀ t, deriv (solitonProfile1D p) t ^ 2 =
      solitonProfile1D p t ^ 2 - solitonProfile1D p t ^ p := by
    intro t
    rw [hW_deriv t, mul_pow, neg_sq, Real.tanh_eq_sinh_div_cosh, div_pow]
    have hc : Real.cosh (β * t) ^ 2 ≠ 0 := (sq_pos_of_pos (Real.cosh_pos _)).ne'
    have hcs := Real.cosh_sq_sub_sinh_sq (β * t)
    have hsh : Real.sinh (β * t) ^ 2 / Real.cosh (β * t) ^ 2 =
        1 - (Real.cosh (β * t)) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (Real.cosh_pos _).le, Real.rpow_two]
      field_simp [hc]
      linarith
    rw [hsh, ← solitonProfile1D_rpow_sub_two hp t, sub_mul, one_mul,
      ← Real.rpow_natCast (solitonProfile1D p t) 2,
      ← Real.rpow_add (solitonProfile1D_pos p t)]
    congr 2; push_cast; ring
  let G : ℝ → ℝ := fun t ↦ -Real.tanh (β * t) * solitonProfile1D p t ^ 2
  have hG_deriv : ∀ t, HasDerivAt G
      (deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2 -
        (p / 2) * solitonProfile1D p t ^ p) t := by
    intro t
    have htanh_d : HasDerivAt (fun s ↦ Real.tanh (β * s))
        ((1 / Real.cosh (β * t) ^ 2) * β) t := by
      have h1 : HasDerivAt (fun s ↦ β * s) β t := by
        simpa using (hasDerivAt_id t).const_mul β
      have h2 : HasDerivAt Real.tanh (1 / Real.cosh (β * t) ^ 2) (β * t) := by
        have h := (Real.hasDerivAt_sinh (β * t)).div (Real.hasDerivAt_cosh (β * t))
          (Real.cosh_pos _).ne'
        convert h using 1
        · funext x; exact Real.tanh_eq_sinh_div_cosh x
        · have := Real.cosh_sq_sub_sinh_sq (β * t)
          field_simp [(Real.cosh_pos _).ne']
          linarith
      exact h2.comp t h1
    have hW2_d : HasDerivAt (fun s ↦ solitonProfile1D p s ^ 2)
        (2 * solitonProfile1D p t * (-Real.tanh (β * t) * solitonProfile1D p t)) t := by
      have h := (hasDerivAt_solitonProfile1D hp t).pow 2
      convert h using 1
      ring
    have hG := htanh_d.neg.mul hW2_d
    convert hG using 1
    have h1 : 1 / Real.cosh (β * t) ^ 2 = solitonProfile1D p t ^ (p - 2) := by
      rw [solitonProfile1D_rpow_sub_two hp t, Real.rpow_neg (Real.cosh_pos _).le,
        Real.rpow_two, one_div]
    have h2 : solitonProfile1D p t ^ (p - 2) * solitonProfile1D p t ^ 2 =
        solitonProfile1D p t ^ p := by
      rw [← Real.rpow_natCast (solitonProfile1D p t) 2,
        ← Real.rpow_add (solitonProfile1D_pos p t)]
      congr 1; push_cast; ring
    have h3 : Real.tanh (β * t) ^ 2 * solitonProfile1D p t ^ 2 =
        deriv (solitonProfile1D p) t ^ 2 := by
      rw [hW_deriv t, mul_pow, neg_sq]
    rw [hd_sq_id t]
    have h4 : Real.tanh (β * t) ^ 2 * solitonProfile1D p t ^ 2 =
        solitonProfile1D p t ^ 2 - solitonProfile1D p t ^ p := by
      rw [h3, hd_sq_id t]
    rw [h1]
    dsimp only [β]
    calc solitonProfile1D p t ^ 2 - solitonProfile1D p t ^ p + solitonProfile1D p t ^ 2 -
            p / 2 * solitonProfile1D p t ^ p
        = -((p - 2) / 2) * (solitonProfile1D p t ^ (p - 2) * solitonProfile1D p t ^ 2) +
            2 * (solitonProfile1D p t ^ 2 - solitonProfile1D p t ^ p) := by
              rw [h2]; ring
      _ = -(solitonProfile1D p t ^ (p - 2) * ((p - 2) / 2)) * solitonProfile1D p t ^ 2 +
            -Real.tanh ((p - 2) / 2 * t) *
              (2 * solitonProfile1D p t *
                (-Real.tanh ((p - 2) / 2 * t) * solitonProfile1D p t)) := by
              rw [← h4]; ring
  have hG_bound : ∀ t, ‖G t‖ ≤ ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (-2 * |t|) := by
    intro t
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    have htanh_le : |Real.tanh (β * t)| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one, Real.tanh_eq_sinh_div_cosh, div_pow,
        div_le_one (sq_pos_of_pos (Real.cosh_pos _))]
      linarith [Real.cosh_sq_sub_sinh_sq (β * t)]
    have hW_le := solitonProfile1D_le_exp hp t
    calc |Real.tanh (β * t)| * |solitonProfile1D p t ^ 2|
        ≤ 1 * solitonProfile1D p t ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg (solitonProfile1D p t))]
            exact mul_le_mul_of_nonneg_right htanh_le (sq_nonneg _)
      _ = solitonProfile1D p t ^ 2 := one_mul _
      _ ≤ ((2 : ℝ) ^ (2 / (p - 2)) * Real.exp (-|t|)) ^ 2 :=
            pow_le_pow_left₀ (solitonProfile1D_pos p t).le hW_le 2
      _ = ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (-2 * |t|) := by
            rw [mul_pow, show Real.exp (-|t|) ^ 2 = Real.exp (-2 * |t|) by
              rw [sq, ← Real.exp_add]; congr 1; ring]
  have hG_top : Tendsto G atTop (𝓝 0) := by
    refine squeeze_zero_norm hG_bound ?_
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
    have h2 : Tendsto (fun t : ℝ ↦ ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (-2 * |t|))
        atTop (𝓝 0) := by
      have hev : (fun t : ℝ ↦ ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (-2 * |t|)) =ᶠ[atTop]
          fun t : ℝ ↦ ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (-2 * t) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [abs_of_nonneg ht]
      simpa using (h1.const_mul (((2 : ℝ) ^ (2 / (p - 2))) ^ 2)).congr' hev.symm
    exact h2
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    refine squeeze_zero_norm hG_bound ?_
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num))
    have h2 : Tendsto (fun t : ℝ ↦ ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (-2 * |t|))
        atBot (𝓝 0) := by
      have hev : (fun t : ℝ ↦ ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (-2 * |t|)) =ᶠ[atBot]
          fun t : ℝ ↦ ((2 : ℝ) ^ (2 / (p - 2))) ^ 2 * Real.exp (2 * t) := by
        filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
        rw [abs_of_nonpos ht]; ring_nf
      simpa using (h1.const_mul (((2 : ℝ) ^ (2 / (p - 2))) ^ 2)).congr' hev.symm
    exact h2
  have hadd : Integrable
      (fun t : ℝ ↦ deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2) :=
    hd_sq.add hsq
  have hzero := integral_of_hasDerivAt_of_tendsto hG_deriv
    (hadd.sub (hp_int.const_mul (p / 2))) hG_bot hG_top
  rw [sub_self, integral_sub hadd (hp_int.const_mul (p / 2)),
    integral_const_mul] at hzero
  linarith

/-- Strict positivity `0 < ∫ W₁^p` on `ℝ` for every `p > 2`. -/
theorem solitonProfile1D_lp_pos {p : ℝ} (hp : 2 < p) :
    0 < ∫ t : ℝ, solitonProfile1D p t ^ p := by
  obtain ⟨_, _, hp_int⟩ := solitonProfile1D_integrable hp
  have hcont : Continuous (fun t : ℝ ↦ solitonProfile1D p t ^ p) :=
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inl (Real.cosh_pos _).ne').rpow_const
      fun _ ↦ Or.inl (solitonProfile1D_pos p _).ne'
  exact integral_pos_of_integrable_nonneg_ne_zero hcont hp_int
    (fun t ↦ Real.rpow_nonneg (solitonProfile1D_pos p t).le _)
    (x := (0 : ℝ)) (Real.rpow_pos_of_pos (solitonProfile1D_pos p 0) p).ne'

private def bogomolnyWeight (p y : ℝ) : ℝ :=
  |y| * Real.sqrt (max 0 (1 - |y| ^ (p - 2)))

private lemma continuous_bogomolnyWeight {p : ℝ} (hp : 2 < p) :
    Continuous (bogomolnyWeight p) :=
  continuous_abs.mul (Real.continuous_sqrt.comp
    (continuous_const.max (continuous_const.sub
      (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith : 0 ≤ p - 2)))))

private lemma bogomolnyWeight_nonneg (p y : ℝ) : 0 ≤ bogomolnyWeight p y :=
  mul_nonneg (abs_nonneg y) (Real.sqrt_nonneg _)

private lemma bogomolnyWeight_sq {p : ℝ} (hp : 2 < p) {y : ℝ} (hy : |y| ≤ 1) :
    bogomolnyWeight p y ^ 2 = y ^ 2 - |y| ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp2_pos : 0 < p - 2 := by linarith
  have hpow_le : |y| ^ (p - 2) ≤ 1 := Real.rpow_le_one (abs_nonneg y) hy hp2_pos.le
  have hmax : max (0 : ℝ) (1 - |y| ^ (p - 2)) = 1 - |y| ^ (p - 2) :=
    max_eq_right (by linarith)
  simp only [bogomolnyWeight, mul_pow, sq_abs, hmax,
    Real.sq_sqrt (by linarith : 0 ≤ 1 - |y| ^ (p - 2))]
  rcases eq_or_lt_of_le (abs_nonneg y) with h0 | hpos
  · have hy0 : y = 0 := abs_eq_zero.mp h0.symm
    subst hy0
    simp [Real.zero_rpow hp_pos.ne']
  · rw [mul_sub, mul_one, ← sq_abs y, ← Real.rpow_natCast |y| 2, ← Real.rpow_add hpos]
    congr 2; push_cast; ring

private lemma solitonProfile1D_bogomolny_const {p : ℝ} (hp : 2 < p) :
    4 * (∫ y in (0 : ℝ)..1, bogomolnyWeight p y) =
      ((p - 2) / 2) * ∫ t : ℝ, solitonProfile1D p t ^ p := by
  set β : ℝ := (p - 2) / 2
  have hβ : 0 < β := by positivity
  obtain ⟨hW_sq, hWd_sq, hW_p⟩ := solitonProfile1D_integrable hp
  have hW_virial := solitonProfile1D_virial_identity hp
  have hh_cont : Continuous (bogomolnyWeight p) := continuous_bogomolnyWeight hp
  let Φ : ℝ → ℝ := fun s ↦ ∫ y in (0 : ℝ)..s, bogomolnyWeight p y
  have hΦ_deriv : ∀ s, HasDerivAt Φ (bogomolnyWeight p s) s :=
    fun s ↦ intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable _ _)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
  have hΦ_zero : Φ 0 = 0 := intervalIntegral.integral_same
  have hW_deriv : ∀ t, deriv (solitonProfile1D p) t = -Real.tanh (β * t) * solitonProfile1D p t :=
    fun t ↦ (hasDerivAt_solitonProfile1D hp t).deriv
  have hIoi_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s ↦ -2 * Φ (solitonProfile1D p s))
        (deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2 -
          solitonProfile1D p t ^ p) t := by
    intro t ht
    have hcomp : HasDerivAt (fun s ↦ -2 * Φ (solitonProfile1D p s))
        (-2 * (bogomolnyWeight p (solitonProfile1D p t) *
          (-Real.tanh (((p - 2) / 2) * t) * solitonProfile1D p t))) t :=
      ((hΦ_deriv (solitonProfile1D p t)).comp t
        (hasDerivAt_solitonProfile1D hp t)).const_mul (-2)
    convert hcomp using 1
    have hW_pos : 0 < solitonProfile1D p t := solitonProfile1D_pos p t
    have hW_le1 : |solitonProfile1D p t| ≤ 1 := by
      rw [abs_of_pos hW_pos]; exact solitonProfile1D_le_one hp t
    have htanh_nn : 0 ≤ Real.tanh (β * t) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hβ.le (mem_Ioi.mp ht).le))
        (Real.cosh_pos _).le
    have hhW : bogomolnyWeight p (solitonProfile1D p t) =
        Real.tanh (β * t) * solitonProfile1D p t := by
      have hsq1 : bogomolnyWeight p (solitonProfile1D p t) ^ 2 =
          (Real.tanh (β * t) * solitonProfile1D p t) ^ 2 := by
        rw [bogomolnyWeight_sq hp hW_le1, abs_of_pos hW_pos, mul_pow,
          Real.tanh_eq_sinh_div_cosh, div_pow]
        have hc : Real.cosh (β * t) ^ 2 ≠ 0 := (sq_pos_of_pos (Real.cosh_pos _)).ne'
        have hcs := Real.cosh_sq_sub_sinh_sq (β * t)
        have hsh : Real.sinh (β * t) ^ 2 / Real.cosh (β * t) ^ 2 =
            1 - (Real.cosh (β * t)) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg (Real.cosh_pos _).le, Real.rpow_two]
          field_simp [hc]; linarith
        rw [hsh, ← solitonProfile1D_rpow_sub_two hp t, sub_mul, one_mul,
          ← Real.rpow_natCast (solitonProfile1D p t) 2, ← Real.rpow_add hW_pos]
        congr 2; push_cast; ring
      exact (sq_eq_sq₀ (bogomolnyWeight_nonneg p (solitonProfile1D p t))
        (mul_nonneg htanh_nn hW_pos.le)).mp hsq1
    rw [hhW, hW_deriv t]
    have hW_sq_eq : solitonProfile1D p t ^ 2 - solitonProfile1D p t ^ p =
        (Real.tanh (β * t) * solitonProfile1D p t) ^ 2 := by
      rw [← hhW, bogomolnyWeight_sq hp hW_le1, abs_of_pos hW_pos]
    rw [add_sub_assoc, hW_sq_eq]
    dsimp only [β]
    ring
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun s ↦ (hΦ_deriv s).continuousAt
  have hW_cont : Continuous (solitonProfile1D p) :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).rpow_const
      fun _ ↦ Or.inl (Real.cosh_pos _).ne'
  have hW_top : Tendsto (solitonProfile1D p) atTop (𝓝 0) := by
    refine squeeze_zero (fun t ↦ (solitonProfile1D_pos p t).le)
      (solitonProfile1D_le_exp hp) ?_
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hev : (fun t : ℝ ↦ (2 : ℝ) ^ (2 / (p - 2)) * Real.exp (-|t|)) =ᶠ[atTop]
        fun t : ℝ ↦ (2 : ℝ) ^ (2 / (p - 2)) * Real.exp (-t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [abs_of_nonneg ht]
    simpa using (h1.const_mul ((2 : ℝ) ^ (2 / (p - 2)))).congr' hev.symm
  have haddW : Integrable (fun t : ℝ ↦
      deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2) :=
    hWd_sq.add hW_sq
  have hsubW : Integrable (fun t : ℝ ↦
      deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2 -
        solitonProfile1D p t ^ p) :=
    haddW.sub hW_p
  have hIoi_eq : ∫ t in Ioi (0 : ℝ),
      (deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2 -
        solitonProfile1D p t ^ p) = 2 * Φ 1 := by
    have hcw : ContinuousWithinAt (fun s ↦ -2 * Φ (solitonProfile1D p s)) (Ici 0) 0 :=
      (continuous_const.mul (hΦ_cont.comp hW_cont)).continuousWithinAt
    have hlim : Tendsto (fun s ↦ -2 * Φ (solitonProfile1D p s)) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun s ↦ -2 * Φ (solitonProfile1D p s)) atTop (𝓝 (-2 * Φ 0)) :=
        (hΦ_cont.continuousAt.tendsto.comp hW_top).const_mul (-2)
      simpa [hΦ_zero] using h1
    have h := integral_Ioi_of_hasDerivAt_of_tendsto hcw
      (fun t ht ↦ hIoi_deriv t ht) hsubW.integrableOn hlim
    simpa [solitonProfile1D_zero] using h
  have heven : ∀ t : ℝ,
      deriv (solitonProfile1D p) (-t) ^ 2 + solitonProfile1D p (-t) ^ 2 -
        solitonProfile1D p (-t) ^ p =
      deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2 -
        solitonProfile1D p t ^ p := by
    intro t
    rw [solitonProfile1D_neg, hW_deriv (-t), hW_deriv t, solitonProfile1D_neg,
      mul_neg, Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg,
      Real.tanh_eq_sinh_div_cosh]
    ring
  have hIic_eq : ∫ t in Iic (0 : ℝ),
      (deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2 -
        solitonProfile1D p t ^ p) = 2 * Φ 1 := by
    have hsub := integral_comp_neg_Ioi (c := (0 : ℝ))
      (f := fun t ↦ deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2 -
        solitonProfile1D p t ^ p)
    rw [neg_zero] at hsub
    rw [← hsub]
    exact (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ heven t).trans hIoi_eq
  have hfull : ∫ t : ℝ,
      (deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2 -
        solitonProfile1D p t ^ p) = 4 * Φ 1 := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hsubW.integrableOn hsubW.integrableOn,
      hIic_eq, hIoi_eq]
    ring
  rw [integral_sub haddW hW_p, hW_virial] at hfull
  dsimp only [Φ] at hfull
  dsimp only [β]
  linarith

private lemma sharp_oneDim_sobolev_unit {p : ℝ} (hp : 2 < p)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (hf_pos : 0 < ∫ t : ℝ, |f t| ^ p) :
    (∫ t : ℝ, (deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2)) /
        (∫ t : ℝ, solitonProfile1D p t ^ p) ^ (2 / p) ≤
      (∫ t : ℝ, (deriv f t ^ 2 + f t ^ 2)) /
        (∫ t : ℝ, |f t| ^ p) ^ (2 / p) := by
  have hp_pos : 0 < p := by linarith
  have hW_lp_pos : 0 < ∫ t : ℝ, solitonProfile1D p t ^ p := solitonProfile1D_lp_pos hp
  have hW_virial := solitonProfile1D_virial_identity hp
  have hh_cont : Continuous (bogomolnyWeight p) := continuous_bogomolnyWeight hp
  let Φ : ℝ → ℝ := fun s ↦ ∫ y in (0 : ℝ)..s, bogomolnyWeight p y
  have hΦ_deriv : ∀ s, HasDerivAt Φ (bogomolnyWeight p s) s :=
    fun s ↦ intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable _ _)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
  have hΦ_zero : Φ 0 = 0 := intervalIntegral.integral_same
  have h4Φ : 4 * Φ 1 = ((p - 2) / 2) * ∫ t : ℝ, solitonProfile1D p t ^ p :=
    solitonProfile1D_bogomolny_const hp
  -- Normalize f by M = max |f| > 0
  have hf_cont : Continuous f := hf.continuous
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, ∀ t : ℝ, |f t| ≤ |f t₀| := by
    have hne : (tsupport f).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hf0 : ∀ t, f t = 0 := fun t ↦ by
        by_contra hne0
        have : t ∈ tsupport f := subset_closure hne0
        rw [hempty] at this; exact this
      have : ∫ t : ℝ, |f t| ^ p = 0 := by
        simp [hf0, Real.zero_rpow hp_pos.ne']
      linarith
    obtain ⟨t₀, _, ht₀_max⟩ := hsupp.exists_isMaxOn hne hf_cont.abs.continuousOn
    refine ⟨t₀, fun t ↦ ?_⟩
    by_cases ht : t ∈ tsupport f
    · exact ht₀_max ht
    · have h0 : f t = 0 := image_eq_zero_of_notMem_tsupport ht
      rw [h0, abs_zero]
      exact abs_nonneg _
  set M : ℝ := |f t₀|
  have hM_pos : 0 < M := by
    refine lt_of_le_of_ne (abs_nonneg _) fun h0 ↦ ?_
    have hf0 : ∀ t, f t = 0 := fun t ↦ abs_eq_zero.mp (le_antisymm (h0 ▸ ht₀ t) (abs_nonneg _))
    have : ∫ t : ℝ, |f t| ^ p = 0 := by simp [hf0, Real.zero_rpow hp_pos.ne']
    linarith
  have hft₀_ne : f t₀ ≠ 0 := by intro h0; simp [M, h0] at hM_pos
  set σ : ℝ := if 0 ≤ f t₀ then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hσ_abs : |σ| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  let g : ℝ → ℝ := fun t ↦ (σ / M) * f t
  have hg_t₀ : g t₀ = 1 := by
    dsimp only [g, σ, M]
    split_ifs with hsign
    · rw [abs_of_nonneg hsign]; field_simp [hft₀_ne]
    · rw [abs_of_neg (not_le.mp hsign)]; field_simp [hft₀_ne]
  have hg_le1 : ∀ t, |g t| ≤ 1 := by
    intro t
    dsimp only [g]
    rw [abs_mul, abs_div, hσ_abs, abs_of_pos hM_pos, one_div, inv_mul_le_iff₀ hM_pos, mul_one]
    exact ht₀ t
  have hg_cd : ContDiff ℝ 1 g := contDiff_const.mul hf
  have hg_supp : HasCompactSupport g := hsupp.mul_left
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : ℝ)
  set a₀ : ℝ := min t₀ (-R) - 1
  set b₀ : ℝ := max t₀ R + 1
  have ha₀_lt : a₀ < t₀ := by dsimp only [a₀]; linarith [min_le_left t₀ (-R)]
  have ht₀_lt : t₀ < b₀ := by dsimp only [b₀]; linarith [le_max_left t₀ R]
  have hg_a₀ : g a₀ = 0 := by
    by_contra hne
    have hmem : a₀ ∈ closedBall (0 : ℝ) R := hR (subset_closure hne)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hmem
    linarith [min_le_right t₀ (-R)]
  have hg_b₀ : g b₀ = 0 := by
    by_contra hne
    have hmem : b₀ ∈ closedBall (0 : ℝ) R := hR (subset_closure hne)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at hmem
    linarith [le_max_right t₀ R]
  -- Bogomolny lower bound E₁(g) - N₁(g) ≥ 4 Φ(1)
  have hg_deriv : ∀ t, deriv g t = (σ / M) * deriv f t :=
    fun t ↦ deriv_const_mul _ (hf.differentiable one_ne_zero t)
  have hg_d_int : Integrable (fun t : ℝ ↦ deriv g t ^ 2) :=
    ((hg_cd.continuous_deriv le_rfl).pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using hg_supp.deriv.mul_left (f := deriv g))
  have hg_sq_int : Integrable (fun t : ℝ ↦ g t ^ 2) :=
    (hg_cd.continuous.pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using hg_supp.mul_left (f := g))
  have hg_p_int : Integrable (fun t : ℝ ↦ |g t| ^ p) :=
    (hg_cd.continuous.abs.rpow_const fun _ ↦ Or.inr hp_pos.le).integrable_of_hasCompactSupport
      (hg_supp.comp_left (g := fun y : ℝ ↦ |y| ^ p) (by simp [Real.zero_rpow hp_pos.ne']))
  have hg_add_int : Integrable (fun t : ℝ ↦ deriv g t ^ 2 + g t ^ 2) := hg_d_int.add hg_sq_int
  have hQ_int : Integrable (fun t : ℝ ↦ deriv g t ^ 2 + g t ^ 2 - |g t| ^ p) :=
    hg_add_int.sub hg_p_int
  have hQ_nn : ∀ t, 0 ≤ deriv g t ^ 2 + g t ^ 2 - |g t| ^ p := fun t ↦ by
    have := bogomolnyWeight_sq hp (hg_le1 t)
    linarith [sq_nonneg (deriv g t), sq_nonneg (bogomolnyWeight p (g t))]
  have hleft_le : 2 * Φ 1 ≤ ∫ t in Ioc a₀ t₀, (deriv g t ^ 2 + g t ^ 2 - |g t| ^ p) := by
    have hftc : ∫ t in a₀..t₀, (2 * bogomolnyWeight p (g t) * deriv g t) = 2 * Φ 1 := by
      have hd : ∀ t ∈ uIcc a₀ t₀,
          HasDerivAt (fun s ↦ 2 * Φ (g s)) (2 * bogomolnyWeight p (g t) * deriv g t) t :=
        fun t _ ↦ by
          have h1 : HasDerivAt (fun s ↦ 2 * Φ (g s))
              (2 * (bogomolnyWeight p (g t) * deriv g t)) t :=
            ((hΦ_deriv (g t)).comp t (hg_cd.differentiable one_ne_zero t).hasDerivAt).const_mul 2
          convert h1 using 1; ring
      have hc : Continuous (fun t ↦ 2 * bogomolnyWeight p (g t) * deriv g t) :=
        (continuous_const.mul (hh_cont.comp hg_cd.continuous)).mul (hg_cd.continuous_deriv le_rfl)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
      rw [hg_t₀, hg_a₀, hΦ_zero]; ring
    rw [← hftc, intervalIntegral.integral_of_le ha₀_lt.le]
    refine setIntegral_mono_on
      (((continuous_const.mul (hh_cont.comp hg_cd.continuous)).mul
        (hg_cd.continuous_deriv le_rfl)).integrableOn_Ioc)
      hQ_int.integrableOn measurableSet_Ioc fun t _ ↦ ?_
    have := bogomolnyWeight_sq hp (hg_le1 t)
    nlinarith [sq_nonneg (deriv g t - bogomolnyWeight p (g t))]
  have hright_le : 2 * Φ 1 ≤ ∫ t in Ioc t₀ b₀, (deriv g t ^ 2 + g t ^ 2 - |g t| ^ p) := by
    have hftc : ∫ t in t₀..b₀, (-(2 * bogomolnyWeight p (g t) * deriv g t)) = 2 * Φ 1 := by
      have hd : ∀ t ∈ uIcc t₀ b₀,
          HasDerivAt (fun s ↦ -(2 * Φ (g s))) (-(2 * bogomolnyWeight p (g t) * deriv g t)) t :=
        fun t _ ↦ by
          have h1 : HasDerivAt (fun s ↦ -(2 * Φ (g s)))
              (-(2 * (bogomolnyWeight p (g t) * deriv g t))) t :=
            (((hΦ_deriv (g t)).comp t
              (hg_cd.differentiable one_ne_zero t).hasDerivAt).const_mul 2).neg
          convert h1 using 1; ring
      have hc : Continuous (fun t ↦ -(2 * bogomolnyWeight p (g t) * deriv g t)) :=
        ((continuous_const.mul (hh_cont.comp hg_cd.continuous)).mul
          (hg_cd.continuous_deriv le_rfl)).neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
      rw [hg_t₀, hg_b₀, hΦ_zero]; ring
    rw [← hftc, intervalIntegral.integral_of_le ht₀_lt.le]
    refine setIntegral_mono_on
      ((((continuous_const.mul (hh_cont.comp hg_cd.continuous)).mul
        (hg_cd.continuous_deriv le_rfl)).neg).integrableOn_Ioc)
      hQ_int.integrableOn measurableSet_Ioc fun t _ ↦ ?_
    have := bogomolnyWeight_sq hp (hg_le1 t)
    nlinarith [sq_nonneg (deriv g t + bogomolnyWeight p (g t))]
  have hdisj : Disjoint (Ioc a₀ t₀) (Ioc t₀ b₀) :=
    Set.disjoint_left.mpr fun t h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have hBog : 4 * Φ 1 ≤ ∫ t : ℝ, (deriv g t ^ 2 + g t ^ 2 - |g t| ^ p) := by
    calc 4 * Φ 1 = 2 * Φ 1 + 2 * Φ 1 := by ring
      _ ≤ (∫ t in Ioc a₀ t₀, (deriv g t ^ 2 + g t ^ 2 - |g t| ^ p)) +
            ∫ t in Ioc t₀ b₀, (deriv g t ^ 2 + g t ^ 2 - |g t| ^ p) := add_le_add hleft_le hright_le
      _ = ∫ t in Ioc a₀ t₀ ∪ Ioc t₀ b₀, (deriv g t ^ 2 + g t ^ 2 - |g t| ^ p) :=
            (setIntegral_union hdisj measurableSet_Ioc hQ_int.integrableOn hQ_int.integrableOn).symm
      _ ≤ ∫ t : ℝ, (deriv g t ^ 2 + g t ^ 2 - |g t| ^ p) :=
            setIntegral_le_integral hQ_int (Eventually.of_forall hQ_nn)
  -- Step 4: Scale back to f and apply weighted AM-GM
  have hEg : ∫ t : ℝ, (deriv g t ^ 2 + g t ^ 2) =
      (1 / M ^ 2) * ∫ t : ℝ, (deriv f t ^ 2 + f t ^ 2) := by
    rw [← integral_const_mul]
    congr 1; funext t
    rw [hg_deriv t]
    dsimp only [g]
    rw [mul_pow, mul_pow, ← mul_add, div_pow, hσ_sq]
  have hNg : ∫ t : ℝ, |g t| ^ p = (1 / M ^ p) * ∫ t : ℝ, |f t| ^ p := by
    rw [← integral_const_mul]
    congr 1; funext t
    dsimp only [g]
    rw [abs_mul, abs_div, hσ_abs, abs_of_pos hM_pos,
      Real.mul_rpow (by positivity) (abs_nonneg _),
      Real.div_rpow zero_le_one hM_pos.le, Real.one_rpow]
  rw [integral_sub hg_add_int hg_p_int, hEg, hNg, h4Φ] at hBog
  have hEf_ge : ((p - 2) / 2) * (∫ t : ℝ, solitonProfile1D p t ^ p) * M ^ 2 +
      (∫ t : ℝ, |f t| ^ p) * M ^ (2 - p) ≤
      ∫ t : ℝ, (deriv f t ^ 2 + f t ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hBog (sq_nonneg M)
    have hMp : (1 / M ^ p) * (∫ t : ℝ, |f t| ^ p) * M ^ 2 =
        (∫ t : ℝ, |f t| ^ p) * M ^ (2 - p) := by
      rw [Real.rpow_sub hM_pos, Real.rpow_two]
      field_simp [(Real.rpow_pos_of_pos hM_pos p).ne']
    have hM2 : (1 / M ^ 2) * (∫ t : ℝ, (deriv f t ^ 2 + f t ^ 2)) * M ^ 2 =
        ∫ t : ℝ, (deriv f t ^ 2 + f t ^ 2) := by
      field_simp [hM_pos.ne']
    have hrhs : ((1 / M ^ 2) * (∫ t : ℝ, (deriv f t ^ 2 + f t ^ 2)) -
        (1 / M ^ p) * (∫ t : ℝ, |f t| ^ p)) * M ^ 2 =
        (∫ t : ℝ, (deriv f t ^ 2 + f t ^ 2)) - (∫ t : ℝ, |f t| ^ p) * M ^ (2 - p) := by
      rw [sub_mul, hM2, hMp]
    linarith
  -- Weighted AM-GM with weights w₁ = (p - 2) / p, w₂ = 2 / p
  set w₁ : ℝ := (p - 2) / p
  set w₂ : ℝ := 2 / p
  have hw₁ : 0 ≤ w₁ := by positivity
  have hw₂ : 0 ≤ w₂ := by positivity
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hp_pos.ne']; ring
  set x₁ : ℝ := (p / 2) * (∫ t : ℝ, solitonProfile1D p t ^ p) * M ^ 2
  set x₂ : ℝ := (p / 2) * (∫ t : ℝ, |f t| ^ p) * M ^ (2 - p)
  have hx₁ : 0 ≤ x₁ := by positivity
  have hx₂ : 0 ≤ x₂ := by positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂ hx₁ hx₂ hw_sum
  have hrhs_eq : w₁ * x₁ + w₂ * x₂ =
      ((p - 2) / 2) * (∫ t : ℝ, solitonProfile1D p t ^ p) * M ^ 2 +
        (∫ t : ℝ, |f t| ^ p) * M ^ (2 - p) := by
    dsimp only [w₁, w₂, x₁, x₂]
    field_simp [hp_pos.ne']
  have hlhs_eq : x₁ ^ w₁ * x₂ ^ w₂ =
      ((∫ t : ℝ, (deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2)) /
        (∫ t : ℝ, solitonProfile1D p t ^ p) ^ (2 / p)) *
        (∫ t : ℝ, |f t| ^ p) ^ (2 / p) := by
    dsimp only [x₁, x₂]
    rw [Real.mul_rpow (by positivity) (sq_nonneg M),
      Real.mul_rpow (by positivity) hW_lp_pos.le,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hM_pos.le _),
      Real.mul_rpow (by positivity) hf_pos.le]
    have hM_cancel : (M ^ 2) ^ w₁ * (M ^ (2 - p)) ^ w₂ = 1 := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM_pos.le, ← Real.rpow_mul hM_pos.le,
        ← Real.rpow_add hM_pos]
      have hexp : (2 : ℝ) * w₁ + (2 - p) * w₂ = 0 := by
        dsimp only [w₁, w₂]; field_simp [hp_pos.ne']; ring
      push_cast
      rw [hexp, Real.rpow_zero]
    have hp2_merge : (p / 2) ^ w₁ * (p / 2) ^ w₂ = p / 2 := by
      rw [← Real.rpow_add (by positivity), hw_sum, Real.rpow_one]
    have hW_merge : (∫ t : ℝ, solitonProfile1D p t ^ p) ^ w₁ =
        (∫ t : ℝ, solitonProfile1D p t ^ p) / (∫ t : ℝ, solitonProfile1D p t ^ p) ^ (2 / p) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hW_lp_pos _).ne', ← Real.rpow_add hW_lp_pos,
        hw_sum, Real.rpow_one]
    rw [hW_virial]
    calc (p / 2) ^ w₁ * (∫ t : ℝ, solitonProfile1D p t ^ p) ^ w₁ * (M ^ 2) ^ w₁ *
            ((p / 2) ^ w₂ * (∫ t : ℝ, |f t| ^ p) ^ w₂ * (M ^ (2 - p)) ^ w₂)
        = ((p / 2) ^ w₁ * (p / 2) ^ w₂) * (∫ t : ℝ, solitonProfile1D p t ^ p) ^ w₁ *
            ((M ^ 2) ^ w₁ * (M ^ (2 - p)) ^ w₂) * (∫ t : ℝ, |f t| ^ p) ^ w₂ := by ring
      _ = (p / 2) * ((∫ t : ℝ, solitonProfile1D p t ^ p) /
            (∫ t : ℝ, solitonProfile1D p t ^ p) ^ (2 / p)) * 1 *
            (∫ t : ℝ, |f t| ^ p) ^ (2 / p) := by rw [hp2_merge, hW_merge, hM_cancel]
      _ = p / 2 * (∫ t : ℝ, solitonProfile1D p t ^ p) /
            (∫ t : ℝ, solitonProfile1D p t ^ p) ^ (2 / p) *
            (∫ t : ℝ, |f t| ^ p) ^ (2 / p) := by ring
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hf_pos _)]
  calc ((∫ t : ℝ, (deriv (solitonProfile1D p) t ^ 2 + solitonProfile1D p t ^ 2)) /
          (∫ t : ℝ, solitonProfile1D p t ^ p) ^ (2 / p)) * (∫ t : ℝ, |f t| ^ p) ^ (2 / p)
      = x₁ ^ w₁ * x₂ ^ w₂ := hlhs_eq.symm
    _ ≤ w₁ * x₁ + w₂ * x₂ := hamgm
    _ ≤ ∫ t : ℝ, (deriv f t ^ 2 + f t ^ 2) := hrhs_eq ▸ hEf_ge

/-- **Sharp one-dimensional Sobolev inequality on `ℝ` (standard Lean axioms)**: for all `p > 2`,
`α > 0`, and `f ∈ C^1_c(ℝ)` with `∫ |f(t)|^p dt > 0`, the scaled hyperbolic secant soliton
`W_α(t) = solitonProfile1D p (α * t)` attains the sharp constant:
`(∫ (W_α'^2 + α^2 W_α^2)) / (∫ W_α^p)^(2/p) ≤ (∫ (f'^2 + α^2 f^2)) / (∫ |f|^p)^(2/p)`. -/
theorem sharp_oneDim_sobolev_inequality {p α : ℝ} (hp : 2 < p) (hα : 0 < α)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f)
    (hf_pos : 0 < ∫ t : ℝ, |f t| ^ p) :
    (∫ t : ℝ, (deriv (fun s ↦ solitonProfile1D p (α * s)) t ^ 2 +
        α ^ 2 * solitonProfile1D p (α * t) ^ 2)) /
        (∫ t : ℝ, solitonProfile1D p (α * t) ^ p) ^ (2 / p) ≤
      (∫ t : ℝ, (deriv f t ^ 2 + α ^ 2 * f t ^ 2)) /
        (∫ t : ℝ, |f t| ^ p) ^ (2 / p) := by
  let g : ℝ → ℝ := fun s ↦ f (s / α)
  have hg_cd : ContDiff ℝ 1 g := hf.comp (contDiff_id.div_const α)
  have hg_supp : HasCompactSupport g := by
    have hcomp := hsupp.comp_homeomorph (Homeomorph.mulRight₀ α⁻¹ (inv_ne_zero hα.ne'))
    convert hcomp using 1
    funext s; simp [g, div_eq_mul_inv]
  have hNg : ∫ s : ℝ, |g s| ^ p = α * ∫ t : ℝ, |f t| ^ p := by
    have h := Measure.integral_comp_div (fun t : ℝ ↦ |f t| ^ p) α
    simpa [g, abs_of_pos hα] using h
  have hg_pos : 0 < ∫ s : ℝ, |g s| ^ p := by rw [hNg]; exact mul_pos hα hf_pos
  have hEg : ∫ s : ℝ, (deriv g s ^ 2 + g s ^ 2) =
      α⁻¹ * ∫ t : ℝ, (deriv f t ^ 2 + α ^ 2 * f t ^ 2) := by
    have hgd : ∀ s, deriv g s = deriv f (s / α) * α⁻¹ := fun s ↦ by
      have h1 : HasDerivAt (fun u ↦ u / α) α⁻¹ s := by
        simpa using (hasDerivAt_id s).div_const α
      exact ((hf.differentiable one_ne_zero (s / α)).hasDerivAt.comp s h1).deriv
    have heq : (fun s : ℝ ↦ deriv g s ^ 2 + g s ^ 2) =
        fun s : ℝ ↦ α⁻¹ ^ 2 * (deriv f (s / α) ^ 2 + α ^ 2 * f (s / α) ^ 2) := by
      funext s; rw [hgd s]; dsimp only [g]; field_simp [hα.ne']
    rw [heq, integral_const_mul, Measure.integral_comp_div
      (fun t : ℝ ↦ deriv f t ^ 2 + α ^ 2 * f t ^ 2) α, abs_of_pos hα, smul_eq_mul]
    field_simp [hα.ne']
  have hNW : ∫ t : ℝ, solitonProfile1D p (α * t) ^ p =
      α⁻¹ * ∫ s : ℝ, solitonProfile1D p s ^ p := by
    have h := Measure.integral_comp_mul_left (fun s : ℝ ↦ solitonProfile1D p s ^ p) α
    simpa [abs_of_pos hα] using h
  have hEW : ∫ t : ℝ, (deriv (fun s ↦ solitonProfile1D p (α * s)) t ^ 2 +
        α ^ 2 * solitonProfile1D p (α * t) ^ 2) =
      α * ∫ s : ℝ, (deriv (solitonProfile1D p) s ^ 2 + solitonProfile1D p s ^ 2) := by
    have hWd : ∀ t, deriv (fun s ↦ solitonProfile1D p (α * s)) t =
        deriv (solitonProfile1D p) (α * t) * α := fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      rw [(hasDerivAt_solitonProfile1D hp (α * t)).deriv]
      exact ((hasDerivAt_solitonProfile1D hp (α * t)).comp t h1).deriv
    have heq : (fun t : ℝ ↦ deriv (fun s ↦ solitonProfile1D p (α * s)) t ^ 2 +
          α ^ 2 * solitonProfile1D p (α * t) ^ 2) =
        fun t : ℝ ↦ α ^ 2 * (deriv (solitonProfile1D p) (α * t) ^ 2 +
          solitonProfile1D p (α * t) ^ 2) := by
      funext t; rw [hWd t]; ring
    rw [heq, integral_const_mul, Measure.integral_comp_mul_left
      (fun s : ℝ ↦ deriv (solitonProfile1D p) s ^ 2 + solitonProfile1D p s ^ 2) α,
      abs_inv, abs_of_pos hα, smul_eq_mul]
    field_simp [hα.ne']
  have hunit := sharp_oneDim_sobolev_unit hp hg_cd hg_supp hg_pos
  have hscale_pos : 0 < α ^ (1 + 2 / p) := Real.rpow_pos_of_pos hα _
  have h1 : (∫ t : ℝ, (deriv (fun s ↦ solitonProfile1D p (α * s)) t ^ 2 +
        α ^ 2 * solitonProfile1D p (α * t) ^ 2)) /
        (∫ t : ℝ, solitonProfile1D p (α * t) ^ p) ^ (2 / p) =
      α ^ (1 + 2 / p) *
        ((∫ s : ℝ, (deriv (solitonProfile1D p) s ^ 2 + solitonProfile1D p s ^ 2)) /
          (∫ s : ℝ, solitonProfile1D p s ^ p) ^ (2 / p)) := by
    rw [hEW, hNW, Real.mul_rpow (inv_nonneg.mpr hα.le) (solitonProfile1D_lp_pos hp).le,
      Real.inv_rpow hα.le, Real.rpow_add hα, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hα _).ne']
  have h2 : (∫ t : ℝ, (deriv f t ^ 2 + α ^ 2 * f t ^ 2)) /
        (∫ t : ℝ, |f t| ^ p) ^ (2 / p) =
      α ^ (1 + 2 / p) *
        ((∫ s : ℝ, (deriv g s ^ 2 + g s ^ 2)) /
          (∫ s : ℝ, |g s| ^ p) ^ (2 / p)) := by
    have hEf : ∫ t : ℝ, (deriv f t ^ 2 + α ^ 2 * f t ^ 2) =
        α * ∫ s : ℝ, (deriv g s ^ 2 + g s ^ 2) := by
      rw [hEg]; field_simp [hα.ne']
    have hNf : ∫ t : ℝ, |f t| ^ p = α⁻¹ * ∫ s : ℝ, |g s| ^ p := by
      rw [hNg]; field_simp [hα.ne']
    rw [hEf, hNf, Real.mul_rpow (inv_nonneg.mpr hα.le) hg_pos.le,
      Real.inv_rpow hα.le, Real.rpow_add hα, Real.rpow_one]
    field_simp [(Real.rpow_pos_of_pos hα _).ne']
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hunit hscale_pos.le

end PaperLib.Analysis.Sobolev

end
