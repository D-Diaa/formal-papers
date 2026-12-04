/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FractionalCalculus.Tempered
public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Tempered Fractional Derivatives, Mittag-Leffler Eigenfunctions, and Shifted Weyl Operators

This module develops classical identities in fractional calculus (Kilbas–Srivastava–Trujillo 2006;
Sabzikar–Meerschaert–Chen 2015; Beghin 2015) under standard Lean axioms, building on the tempered
fractional calculus of `PaperLib.Analysis.FractionalCalculus.Tempered` and the Mittag-Leffler
integral formulas of `PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics`:

1. **Prabhakar exponential kernel reduction**: for $\beta > 0$ and $z \in \mathbb{R}$,
   $E_{1,\beta}^\beta(z) = e^z / \Gamma(\beta)$, specializing at $\beta = 1 - \nu$ to
   $t^{-\nu} E_{1,1-\nu}^{1-\nu}(-\eta t) = t^{-\nu} e^{-\eta t} / \Gamma(1 - \nu)$.
2. **Fractional calculus of Mittag-Leffler functions**: the Riemann–Liouville derivative identity
   $(D_{0^+}^\alpha E_\alpha(w (\cdot)^\alpha))(t) = w E_\alpha(w t^\alpha) +
   t^{-\alpha} / \Gamma(1 - \alpha)$ and the self-order Caputo eigenfunction specialization
   $({}^C D_{0^+}^\alpha E_\alpha(w (\cdot)^\alpha))(t) = w E_\alpha(w t^\alpha)$.
3. **Tempered Riemann–Liouville and tempered Caputo derivatives**: exponential conjugation of
   $D_{a^+}^{\nu,\eta} f(t) = e^{-\eta t} D_{a^+}^\nu (e^{\eta \cdot} f)(t)$ and algebraic,
   boundary-defect, eigenfunction, order-$\tfrac{1}{2}$ error-function, continuity, Laplace
   transform, and Laplace uniqueness properties for `MeasureTheory.temperedCaputoDeriv` on real
   normed spaces.
4. **Shifted right-sided Weyl fractional derivative**: $(c - d/dt)^\beta$ for $\beta > 0$,
   $c > 0$, with linearity on smooth bounded-derivative functions, exponential eigenfunction
   action $(c - d/dt)^\beta e^{-\mu t} = (c + \mu)^\beta e^{-\mu t}$, and integer-order
   binomial differential expansion.

## Main declarations

* `Real.prabhakar_one_self_eq_exp_div_Gamma`,
  `Real.rpow_mul_prabhakar_one_sub_eq_exp_div_Gamma`
* `MeasureTheory.riemannLiouvilleDeriv_mittagLefflerOne_mul_rpow`,
  `MeasureTheory.caputoDeriv_self_mittagLefflerOne_mul_rpow`,
  `MeasureTheory.deriv_mittagLefflerOne_one_mul`
* `MeasureTheory.temperedRiemannLiouvilleDeriv`,
  `MeasureTheory.temperedRiemannLiouvilleDeriv_eq_temperedCaputoDeriv_add`,
  `MeasureTheory.temperedCaputoDeriv_exp_neg_mul_mittagLefflerOne`,
  `MeasureTheory.temperedRiemannLiouvilleDeriv_exp_neg_mul_mittagLefflerOne`,
  `MeasureTheory.temperedCaputoDeriv_one_half_const`,
  `MeasureTheory.continuousOn_temperedCaputoDeriv`,
  `MeasureTheory.integrableOn_exp_neg_mul_temperedCaputoDeriv`,
  `MeasureTheory.laplace_temperedCaputoDeriv`, `MeasureTheory.eqOn_Ioi_of_laplace_eq`
* `MeasureTheory.shiftedWeylDeriv`, `MeasureTheory.shiftedWeylDeriv_add`,
  `MeasureTheory.shiftedWeylDeriv_sub`, `MeasureTheory.shiftedWeylDeriv_const_mul`,
  `MeasureTheory.shiftedWeylDeriv_finset_sum`, `MeasureTheory.shiftedWeylDeriv_exp_neg_mul`,
  `MeasureTheory.shiftedWeylDeriv_natCast`
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Real

/-! ### Prabhakar Exponential Reduction -/

private lemma ascPochhammer_eval_mul_Gamma {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (ascPochhammer ℝ n).eval β * Real.Gamma β = Real.Gamma (β + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.cast_add, Nat.cast_one, ← add_assoc,
      Real.Gamma_add_one (by positivity), mul_comm]

/-- Exponential reduction of the three-parameter Prabhakar function: for $\beta > 0$ and
$z \in \mathbb{R}$, $E_{1,\beta}^\beta(z) = e^z / \Gamma(\beta)$. -/
theorem prabhakar_one_self_eq_exp_div_Gamma {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    Real.prabhakar 1 β β z = Real.exp z / Real.Gamma β := by
  have hGβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
  have hexp : HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℝ) / Real.Gamma β)
      (Real.exp z / Real.Gamma β) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp z).div_const (Real.Gamma β)
  refine (Real.hasSum_prabhakar one_pos β β z).unique (hexp.congr_fun fun n ↦ ?_)
  have hGn : Real.Gamma (β + n) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [one_mul, add_comm (n : ℝ) β, ← ascPochhammer_eval_mul_Gamma hβ n]
  have hpoch : (ascPochhammer ℝ n).eval β ≠ 0 := fun h0 ↦
    hGn (by rw [← ascPochhammer_eval_mul_Gamma hβ n, h0, zero_mul])
  field_simp [hGβ, hfac, hpoch]

/-- Tempered boundary kernel identity: for $\nu < 1$ and $\eta, t \in \mathbb{R}$,
$t^{-\nu} E_{1, 1 - \nu}^{1 - \nu}(-\eta t) = t^{-\nu} e^{-\eta t} / \Gamma(1 - \nu)$. -/
theorem rpow_mul_prabhakar_one_sub_eq_exp_div_Gamma {ν t : ℝ} (hν1 : ν < 1) (η : ℝ) :
    t ^ (-ν) * Real.prabhakar 1 (1 - ν) (1 - ν) (-η * t) =
      t ^ (-ν) * Real.exp (-η * t) / Real.Gamma (1 - ν) := by
  rw [prabhakar_one_self_eq_exp_div_Gamma (sub_pos.mpr hν1), mul_div_assoc]

end Real

namespace MeasureTheory

/-! ### Private Integration and Differentiation Helpers -/

private lemma indicator_Ioi_comp_sub_right (f : ℝ → ℝ) (a : ℝ) :
    (Ioi a).indicator (fun t ↦ f (t - a)) = fun t ↦ (Ioi 0).indicator f (t - a) := by
  ext t; by_cases h : a < t
  · rw [Set.indicator_of_mem (mem_Ioi.mpr h), Set.indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr h))]
  · rw [Set.indicator_of_notMem (by simpa [mem_Ioi] using h),
      Set.indicator_of_notMem (by simpa [mem_Ioi, sub_pos] using h)]

private lemma integrableOn_Ioi_comp_sub_right {f : ℝ → ℝ} {a : ℝ} :
    IntegrableOn (fun t ↦ f (t - a)) (Ioi a) ↔ IntegrableOn f (Ioi 0) := by
  rw [← integrable_indicator_iff measurableSet_Ioi, ← integrable_indicator_iff measurableSet_Ioi,
    indicator_Ioi_comp_sub_right]
  exact (measurePreserving_sub_right volume a).integrable_comp_emb
    (MeasurableEquiv.subRight a).measurableEmbedding (g := (Ioi 0).indicator f)

private lemma integral_Ioi_comp_sub_right (f : ℝ → ℝ) (a : ℝ) :
    (∫ t in Ioi a, f (t - a)) = ∫ v in Ioi (0 : ℝ), f v := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    indicator_Ioi_comp_sub_right, integral_sub_right_eq_self]

private lemma integrableOn_rpow_mul_exp_neg_mul {q b : ℝ} (hq : -1 < q) (hb : 0 < b) :
    IntegrableOn (fun v : ℝ ↦ v ^ q * Real.exp (-b * v)) (Ioi 0) := by
  simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow hq one_pos hb

private lemma integral_rpow_mul_exp_neg_mul {q b : ℝ} (hq : -1 < q) (hb : 0 < b) :
    (∫ v in Ioi (0 : ℝ), v ^ q * Real.exp (-b * v)) = b ^ (-(q + 1)) * Real.Gamma (q + 1) := by
  simpa only [Real.rpow_one, div_one, mul_one] using
    integral_rpow_mul_exp_neg_mul_rpow one_pos hq hb

private lemma iteratedDeriv_exp_mul (a : ℝ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s : ℝ ↦ Real.exp (a * s)) t = a ^ n * Real.exp (a * t) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun s : ℝ ↦ Real.exp (a * s)) =
      fun s ↦ a ^ n * Real.exp (a * s) from funext ih]
    have hd : HasDerivAt (fun s : ℝ ↦ a ^ n * Real.exp (a * s))
        (a ^ n * (Real.exp (a * t) * a)) t :=
      (((hasDerivAt_id' t).const_mul a).exp.congr_deriv (by ring)).const_mul (a ^ n)
    rw [hd.deriv, pow_succ]; ring

private lemma hasDerivAt_exp_mul_fun (a : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (τ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.exp (a * u) * g u)
      (Real.exp (a * τ) * (a * g τ + deriv g τ)) τ := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (a * u)) (Real.exp (a * τ) * a) τ := by
    simpa [mul_one] using ((hasDerivAt_id' τ).const_mul a).exp
  exact (hd1.mul (hg.differentiable one_ne_zero τ).hasDerivAt).congr_deriv (by ring)

private lemma integrableOn_exp_mul_of_nonneg {w : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : IntegrableOn w (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-a * t) * w t) (Ioi 0) := by
  refine hw.norm.mono' (((Real.continuous_exp.comp
    (continuous_const.mul continuous_id)).aestronglyMeasurable).mul hw.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg (w t))
    (Real.exp_le_one_iff.mpr (show -a * t ≤ 0 by nlinarith [mem_Ioi.mp ht]))

/-! ### Fractional Calculus of Mittag-Leffler Functions -/

/-- Riemann–Liouville fractional derivative of the one-parameter Mittag-Leffler function:
for $0 < \alpha < 1$, $w \in \mathbb{R}$, and $t > 0$,
$(D_{0^+}^\alpha E_\alpha(w (\cdot)^\alpha))(t) =
w E_\alpha(w t^\alpha) + t^{-\alpha} / \Gamma(1 - \alpha)$. -/
theorem riemannLiouvilleDeriv_mittagLefflerOne_mul_rpow {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (w : ℝ) (ht : 0 < t) :
    riemannLiouvilleDeriv α 0 (fun s : ℝ ↦ Real.mittagLefflerOne α (w * s ^ α)) t =
      w * Real.mittagLefflerOne α (w * t ^ α) + t ^ (-α) / Real.Gamma (1 - α) := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - α) 0
      (fun s : ℝ ↦ Real.mittagLefflerOne α (w * s ^ α)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ s ^ ((2 - α) - 1) * Real.prabhakar α (2 - α) 1 (w * s ^ α) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hcongr : riemannLiouvilleIntegral (1 - α) 0
        (fun u : ℝ ↦ Real.mittagLefflerOne α (w * u ^ α)) s =
        riemannLiouvilleIntegral (1 - α) 0
          (fun u : ℝ ↦ u ^ ((1 : ℝ) - 1) * Real.mittagLeffler α 1 (w * u ^ α)) s :=
      riemannLiouvilleIntegral_congr fun u _ ↦ by
        rw [sub_self, Real.rpow_zero, one_mul, Real.mittagLefflerOne_def]
    rw [hcongr, riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα0 (by linarith) one_pos w hs,
      Real.prabhakar_one_gamma, show (1 - α) + 1 = 2 - α by ring]
  have hd := (Real.hasDerivAt_rpow_mul_prabhakar hα0 (2 - α) 1 w ht).congr_of_eventuallyEq hev
  rw [hd.deriv, Real.prabhakar_one_gamma, show (2 - α) - 2 = -α by ring,
    show (2 - α) - 1 = 1 - α by ring]
  have hshift := Real.mul_mittagLeffler_add_left hα0 (1 - α) (w * t ^ α)
  rw [show α + (1 - α) = 1 by ring, ← Real.mittagLefflerOne_def] at hshift
  have hML : Real.mittagLeffler α (1 - α) (w * t ^ α) =
      w * t ^ α * Real.mittagLefflerOne α (w * t ^ α) + (Real.Gamma (1 - α))⁻¹ := by linarith
  have hcancel : t ^ (-α) * t ^ α = 1 := by rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  rw [hML, mul_add, ← mul_assoc, mul_left_comm (t ^ (-α)) w, hcancel, mul_one, ← div_eq_mul_inv]

/-- Caputo fractional eigenfunction identity for the one-parameter Mittag-Leffler function:
for $0 < \alpha < 1$, $w \in \mathbb{R}$, and $t > 0$,
$({}^C D_{0^+}^\alpha E_\alpha(w (\cdot)^\alpha))(t) = w E_\alpha(w t^\alpha)$. -/
theorem caputoDeriv_self_mittagLefflerOne_mul_rpow {α t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (w : ℝ) (ht : 0 < t) :
    caputoDeriv α 0 (fun s : ℝ ↦ Real.mittagLefflerOne α (w * s ^ α)) t =
      w * Real.mittagLefflerOne α (w * t ^ α) := by
  rw [caputoDeriv_mittagLefflerOne_mul_rpow hα0 hα1 w ht, sub_self, Real.rpow_zero, mul_one,
    show α + 1 - α = 1 by ring, ← Real.mittagLefflerOne_def]

/-- Classical ($\alpha = 1$) eigenfunction identity: $\frac{d}{dt} E_1(w t) = w E_1(w t)$. -/
theorem deriv_mittagLefflerOne_one_mul (w t : ℝ) :
    deriv (fun s : ℝ ↦ Real.mittagLefflerOne 1 (w * s)) t =
      w * Real.mittagLefflerOne 1 (w * t) := by
  simp_rw [Real.mittagLefflerOne_one]
  exact (((hasDerivAt_id' t).const_mul w).exp.congr_deriv (by ring)).deriv

/-! ### Tempered Riemann–Liouville and Tempered Caputo Derivatives -/

section TemperedDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma deriv_const_smul_real (c : ℝ) (f : ℝ → E) (s : ℝ) :
    deriv (c • f) s = c • deriv f s := by
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hf : DifferentiableAt ℝ f s
    · exact (hf.hasDerivAt.const_smul c).deriv
    · have hcf : ¬ DifferentiableAt ℝ (c • f) s := fun h ↦ hf <| by
        have heq : c⁻¹ • (c • f) = f := by ext u; simp [smul_smul, inv_mul_cancel₀ hc]
        simpa [heq] using h.const_smul c⁻¹
      rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hcf, smul_zero]

/-- Left-sided tempered Riemann–Liouville fractional derivative
$D_{a^+}^{\nu,\eta} f(t) = e^{-\eta t} D_{a^+}^\nu (s \mapsto e^{\eta s} f(s))(t)$. -/
noncomputable def temperedRiemannLiouvilleDeriv (ν η a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  Real.exp (-η * t) • riemannLiouvilleDeriv ν a (fun s ↦ Real.exp (η * s) • f s) t

/-- Definitional unfolding of `MeasureTheory.temperedRiemannLiouvilleDeriv`. -/
theorem temperedRiemannLiouvilleDeriv_def (ν η a : ℝ) (f : ℝ → E) (t : ℝ) :
    temperedRiemannLiouvilleDeriv ν η a f t =
      Real.exp (-η * t) • riemannLiouvilleDeriv ν a (fun s ↦ Real.exp (η * s) • f s) t := by
  rfl

/-- At zero tempering $\eta = 0$, `temperedRiemannLiouvilleDeriv` reduces to
`riemannLiouvilleDeriv`. -/
@[simp] theorem temperedRiemannLiouvilleDeriv_zero_tempering (ν a : ℝ) (f : ℝ → E) (t : ℝ) :
    temperedRiemannLiouvilleDeriv ν 0 a f t = riemannLiouvilleDeriv ν a f t := by
  simp [temperedRiemannLiouvilleDeriv_def]

/-- The tempered Riemann–Liouville derivative of the zero function vanishes. -/
@[simp] theorem temperedRiemannLiouvilleDeriv_zero (ν η a : ℝ) (t : ℝ) :
    temperedRiemannLiouvilleDeriv ν η a (0 : ℝ → E) t = 0 := by
  rw [temperedRiemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
  have hi : riemannLiouvilleIntegral (1 - ν) a (fun s : ℝ ↦ Real.exp (η * s) • (0 : ℝ → E) s) =
      fun _ ↦ (0 : E) := by
    ext x; rw [show (fun s : ℝ ↦ Real.exp (η * s) • (0 : ℝ → E) s) = 0 from by ext; simp,
      riemannLiouvilleIntegral_zero]
  rw [hi, deriv_const t (0 : E), smul_zero]

/-- The tempered Caputo derivative of the zero function vanishes. -/
@[simp] theorem temperedCaputoDeriv_zero (ν η a : ℝ) (t : ℝ) :
    temperedCaputoDeriv ν η a (0 : ℝ → E) t = 0 := by
  rw [temperedCaputoDeriv_def,
    show temperedFirstDeriv η (0 : ℝ → E) = 0 from by ext s; simp [temperedFirstDeriv_def],
    temperedRLIntegral_zero]

/-- Negation commutes with the tempered Riemann–Liouville derivative. -/
@[simp] theorem temperedRiemannLiouvilleDeriv_neg (ν η a : ℝ) (f : ℝ → E) (t : ℝ) :
    temperedRiemannLiouvilleDeriv ν η a (-f) t = -temperedRiemannLiouvilleDeriv ν η a f t := by
  rw [temperedRiemannLiouvilleDeriv_def, temperedRiemannLiouvilleDeriv_def,
    riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
  have hi : riemannLiouvilleIntegral (1 - ν) a (fun s ↦ Real.exp (η * s) • (-f) s) =
      -riemannLiouvilleIntegral (1 - ν) a (fun s ↦ Real.exp (η * s) • f s) := by
    ext x
    rw [show (fun s : ℝ ↦ Real.exp (η * s) • (-f) s) = -(fun s ↦ Real.exp (η * s) • f s) from by
      ext s; simp, riemannLiouvilleIntegral_neg]; rfl
  rw [hi, show deriv (-riemannLiouvilleIntegral (1 - ν) a (fun s ↦ Real.exp (η * s) • f s)) t =
    -deriv (riemannLiouvilleIntegral (1 - ν) a (fun s ↦ Real.exp (η * s) • f s)) t from
    deriv.neg, smul_neg]

/-- Negation commutes with the tempered Caputo derivative. -/
@[simp] theorem temperedCaputoDeriv_neg (ν η a : ℝ) (f : ℝ → E) (t : ℝ) :
    temperedCaputoDeriv ν η a (-f) t = -temperedCaputoDeriv ν η a f t := by
  rw [temperedCaputoDeriv_def, temperedCaputoDeriv_def,
    show temperedFirstDeriv η (-f) = -temperedFirstDeriv η f from by
      ext s; simp only [temperedFirstDeriv_def, Pi.neg_apply, deriv.neg, smul_neg]; abel,
    temperedRLIntegral_neg]

/-- Scalar multiplication commutes with the tempered Riemann–Liouville derivative. -/
@[simp] theorem temperedRiemannLiouvilleDeriv_const_smul (ν η a c : ℝ) (f : ℝ → E) (t : ℝ) :
    temperedRiemannLiouvilleDeriv ν η a (c • f) t =
      c • temperedRiemannLiouvilleDeriv ν η a f t := by
  rw [temperedRiemannLiouvilleDeriv_def, temperedRiemannLiouvilleDeriv_def,
    riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
  have hi : riemannLiouvilleIntegral (1 - ν) a (fun s ↦ Real.exp (η * s) • (c • f) s) =
      c • riemannLiouvilleIntegral (1 - ν) a (fun s ↦ Real.exp (η * s) • f s) := by
    ext x
    rw [show (fun s : ℝ ↦ Real.exp (η * s) • (c • f) s) = c • (fun s ↦ Real.exp (η * s) • f s)
      from by ext s; exact smul_comm _ _ _, riemannLiouvilleIntegral_const_smul]; rfl
  rw [hi, deriv_const_smul_real, smul_comm]

/-- Scalar multiplication commutes with the tempered Caputo derivative. -/
@[simp] theorem temperedCaputoDeriv_const_smul (ν η a c : ℝ) (f : ℝ → E) (t : ℝ) :
    temperedCaputoDeriv ν η a (c • f) t = c • temperedCaputoDeriv ν η a f t := by
  rw [temperedCaputoDeriv_def, temperedCaputoDeriv_def,
    show temperedFirstDeriv η (c • f) = c • temperedFirstDeriv η f from by
      ext s; simp only [temperedFirstDeriv_def, Pi.smul_apply, deriv_const_smul_real, smul_add,
        smul_comm η c],
    temperedRLIntegral_const_smul]

/-- The tempered Riemann–Liouville derivative vanishes strictly below the base point $a$. -/
theorem temperedRiemannLiouvilleDeriv_of_lt {ν η a t : ℝ} (h : t < a) (f : ℝ → E) :
    temperedRiemannLiouvilleDeriv ν η a f t = 0 := by
  rw [temperedRiemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - ν) a (fun s ↦ Real.exp (η * s) • f s) =ᶠ[𝓝 t]
      fun _ ↦ (0 : E) := by
    filter_upwards [Iio_mem_nhds h] with x hx
    exact riemannLiouvilleIntegral_of_le (mem_Iio.mp hx).le _
  rw [((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq hev).deriv, smul_zero]

/-- Kernel of the tempered Caputo derivative: $s \mapsto e^{-\eta s} c$ is annihilated by
${}^C D_{a^+}^{\nu, \eta}$. -/
theorem temperedCaputoDeriv_exp_neg_mul_smul (ν η a : ℝ) (c : E) (t : ℝ) :
    temperedCaputoDeriv ν η a (fun s ↦ Real.exp (-η * s) • c) t = 0 := by
  have hdiff : DifferentiableOn ℝ (fun s : ℝ ↦ Real.exp (-η * s) • c) (Ioo a t) :=
    fun s _ ↦ (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul
      contDiff_const).differentiable one_ne_zero s).differentiableWithinAt
  rw [temperedCaputoDeriv_eq_exp_smul_caputoDeriv_of_differentiableOn hdiff,
    show (fun s : ℝ ↦ Real.exp (η * s) • (Real.exp (-η * s) • c)) = fun _ ↦ c from by
      ext s; rw [smul_smul, ← Real.exp_add, show η * s + -η * s = 0 by ring, Real.exp_zero,
        one_smul], caputoDeriv_const, smul_zero]

/-- **Tempered Caputo–Riemann–Liouville boundary defect formula**: on a real Banach space $E$,
for $\nu < 1$, $f$ of class $C^1$ on $[a, b]$, and $x \in (a, b)$,
$D_{a^+}^{\nu,\eta} f(x) = {}^C D_{a^+}^{\nu,\eta} f(x) +
\frac{(x - a)^{-\nu} e^{-\eta(x - a)}}{\Gamma(1 - \nu)} f(a)$. -/
theorem temperedRiemannLiouvilleDeriv_eq_temperedCaputoDeriv_add [CompleteSpace E]
    {ν η a b x : ℝ} {f : ℝ → E} (hν1 : ν < 1)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Ioo a b) :
    temperedRiemannLiouvilleDeriv ν η a f x =
      temperedCaputoDeriv ν η a f x +
        ((x - a) ^ (-ν) * Real.exp (-η * (x - a)) / Real.Gamma (1 - ν)) • f a := by
  have hg : ContDiffOn ℝ 1 (fun s : ℝ ↦ Real.exp (η * s) • f s) (Icc a b) :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.of_le le_top).smul hf
  rw [temperedRiemannLiouvilleDeriv_def, temperedCaputoDeriv_eq_exp_smul_caputoDeriv hf
      (Ioo_subset_Icc_self hx),
    riemannLiouvilleDeriv_eq_caputoDeriv_add hν1 hg hx, smul_add, smul_smul, smul_smul]
  congr 2
  have hexp_mul : Real.exp (-η * x) * Real.exp (η * a) = Real.exp (-η * (x - a)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-η * x) * ((x - a) ^ (-ν) / Real.Gamma (1 - ν)) * Real.exp (η * a)
      = (x - a) ^ (-ν) * (Real.exp (-η * x) * Real.exp (η * a)) / Real.Gamma (1 - ν) := by ring
    _ = (x - a) ^ (-ν) * Real.exp (-η * (x - a)) / Real.Gamma (1 - ν) := by rw [hexp_mul]

/-- Continuity of the tempered Caputo derivative on $[a, \infty)$ for globally $C^1$ functions
when $\nu < 1$. -/
theorem continuousOn_temperedCaputoDeriv {ν η a : ℝ} (hν1 : ν < 1)
    {f : ℝ → E} (hf : ContDiff ℝ 1 f) :
    ContinuousOn (temperedCaputoDeriv ν η a f) (Ici a) := by
  intro x hx
  have hcont_tfd : Continuous (temperedFirstDeriv η f) := by
    change Continuous fun t ↦ η • f t + deriv f t
    exact (continuous_const.smul hf.continuous).add (hf.continuous_deriv le_rfl)
  have htemp : ContinuousOn (temperedCaputoDeriv ν η a f) (Icc a (x + 1)) := by
    rw [show temperedCaputoDeriv ν η a f =
      temperedRLIntegral (1 - ν) η a (temperedFirstDeriv η f) from
      funext fun y ↦ temperedCaputoDeriv_def ν η a f y]
    exact continuousOn_temperedRLIntegral (by linarith) (by linarith [mem_Ici.mp hx])
      hcont_tfd.continuousOn
  exact (htemp x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr
    ⟨Iio (x + 1), isOpen_Iio, by simp, fun y hy ↦ ⟨hy.2, (mem_Iio.mp hy.1).le⟩⟩)

end TemperedDef

/-! ### Tempered Eigenfunctions, Order-`1/2` Evaluation, and Laplace Transform -/

/-- Tempered Caputo eigenfunction identity: for $0 < \nu < 1$, $\eta, w \in \mathbb{R}$, and
$t > 0$,
${}^C D_{0^+}^{\nu,\eta}(s \mapsto e^{-\eta s} E_\nu(w s^\nu))(t) =
w e^{-\eta t} E_\nu(w t^\nu)$. -/
theorem temperedCaputoDeriv_exp_neg_mul_mittagLefflerOne {ν t : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (η w : ℝ) (ht : 0 < t) :
    temperedCaputoDeriv ν η 0
        (fun s : ℝ ↦ Real.exp (-η * s) * Real.mittagLefflerOne ν (w * s ^ ν)) t =
      w * (Real.exp (-η * t) * Real.mittagLefflerOne ν (w * t ^ ν)) := by
  have hdiff : DifferentiableOn ℝ
      (fun s : ℝ ↦ Real.exp (-η * s) * Real.mittagLefflerOne ν (w * s ^ ν)) (Ioo 0 t) :=
    fun s hs ↦ ((((hasDerivAt_id s).const_mul (-η)).exp).mul
      (Real.hasDerivAt_mittagLefflerOne_mul_rpow hν0 w hs.1)).differentiableAt
        |>.differentiableWithinAt
  rw [temperedCaputoDeriv_eq_exp_smul_caputoDeriv_of_differentiableOn hdiff, smul_eq_mul,
    show (fun s : ℝ ↦ Real.exp (η * s) • (Real.exp (-η * s) * Real.mittagLefflerOne ν (w * s ^ ν)))
      = fun s : ℝ ↦ Real.mittagLefflerOne ν (w * s ^ ν) from by
        ext s; rw [smul_eq_mul, ← mul_assoc, ← Real.exp_add, show η * s + -η * s = 0 by ring,
          Real.exp_zero, one_mul],
    caputoDeriv_self_mittagLefflerOne_mul_rpow hν0 hν1 w ht]; ring

/-- Tempered Riemann–Liouville derivative of the tempered Mittag-Leffler function: for
$0 < \nu < 1$, $\eta, w \in \mathbb{R}$, and $t > 0$,
$D_{0^+}^{\nu,\eta}(s \mapsto e^{-\eta s} E_\nu(w s^\nu))(t) =
w e^{-\eta t} E_\nu(w t^\nu) + t^{-\nu} e^{-\eta t} / \Gamma(1 - \nu)$. -/
theorem temperedRiemannLiouvilleDeriv_exp_neg_mul_mittagLefflerOne {ν t : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (η w : ℝ) (ht : 0 < t) :
    temperedRiemannLiouvilleDeriv ν η 0
        (fun s : ℝ ↦ Real.exp (-η * s) * Real.mittagLefflerOne ν (w * s ^ ν)) t =
      w * (Real.exp (-η * t) * Real.mittagLefflerOne ν (w * t ^ ν)) +
        t ^ (-ν) * Real.exp (-η * t) / Real.Gamma (1 - ν) := by
  rw [temperedRiemannLiouvilleDeriv_def, smul_eq_mul,
    show (fun s : ℝ ↦ Real.exp (η * s) • (Real.exp (-η * s) * Real.mittagLefflerOne ν (w * s ^ ν)))
      = fun s : ℝ ↦ Real.mittagLefflerOne ν (w * s ^ ν) from by
        ext s; rw [smul_eq_mul, ← mul_assoc, ← Real.exp_add, show η * s + -η * s = 0 by ring,
          Real.exp_zero, one_mul],
    riemannLiouvilleDeriv_mittagLefflerOne_mul_rpow hν0 hν1 w ht]; ring

/-- Action of the order-$\tfrac{1}{2}$ tempered Caputo derivative on constants: for $\eta > 0$,
$t > 0$, and $c \in \mathbb{R}$,
${}^C D_{0^+}^{1/2,\eta}(s \mapsto c)(t) = \sqrt{\eta}\,\mathrm{erf}(\sqrt{\eta t})\,c$. -/
theorem temperedCaputoDeriv_one_half_const {η t : ℝ} (hη : 0 < η) (ht : 0 < t) (c : ℝ) :
    temperedCaputoDeriv (1 / 2) η 0 (fun _ : ℝ ↦ c) t =
      Real.sqrt η * TauCeti.Real.erf (Real.sqrt (η * t)) * c := by
  have hG : Real.Gamma (1 - (1 / 2 : ℝ)) = Real.sqrt Real.pi := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.Gamma_one_half_eq]
  have hdiff : DifferentiableOn ℝ (fun _ : ℝ ↦ c) (Ioo 0 t) := differentiableOn_const c
  rw [temperedCaputoDeriv_eq_exp_smul_caputoDeriv_of_differentiableOn hdiff, caputoDeriv_def,
    riemannLiouvilleIntegral_def, smul_eq_mul]
  have hderiv : ∀ s : ℝ, deriv (fun u : ℝ ↦ Real.exp (η * u) • c) s = η * Real.exp (η * s) * c :=
    fun s ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (η * u) * c) (η * Real.exp (η * s) * c) s := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (((hasDerivAt_id' s).const_mul η).exp.mul_const c)
      simpa [smul_eq_mul] using hd.deriv
  have hpull : Real.exp (-η * t) * ∫ s in Ioo (0 : ℝ) t,
      ((t - s) ^ (1 - (1 / 2 : ℝ) - 1) / Real.Gamma (1 - (1 / 2 : ℝ))) •
        deriv (fun u : ℝ ↦ Real.exp (η * u) • c) s =
      c * ∫ s in Ioo (0 : ℝ) t,
        (η / Real.sqrt Real.pi) * ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-η * (t - s))) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul, hderiv s, hG, show (1 : ℝ) - 1 / 2 - 1 = -(1 / 2 : ℝ) by norm_num]
    have hexp : Real.exp (-η * t) * Real.exp (η * s) = Real.exp (-η * (t - s)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-η * t) * ((t - s) ^ (-(1 / 2 : ℝ)) / Real.sqrt Real.pi *
            (η * Real.exp (η * s) * c))
        = c * ((η / Real.sqrt Real.pi) * ((t - s) ^ (-(1 / 2 : ℝ)) *
            (Real.exp (-η * t) * Real.exp (η * s)))) := by ring
      _ = c * ((η / Real.sqrt Real.pi) *
            ((t - s) ^ (-(1 / 2 : ℝ)) * Real.exp (-η * (t - s)))) := by rw [hexp]
  rw [hpull, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun v : ℝ ↦ (η / Real.sqrt Real.pi) * (v ^ (-(1 / 2 : ℝ)) * Real.exp (-η * v)))
    t (a := (0 : ℝ)) (b := t)
  simp only [sub_self, sub_zero] at hsub
  rw [hsub]
  let G : ℝ → ℝ := fun v ↦ Real.sqrt η * TauCeti.Real.erf (Real.sqrt (η * v))
  have hG_deriv : ∀ v ∈ Ioo (0 : ℝ) t,
      HasDerivAt G ((η / Real.sqrt Real.pi) * (v ^ (-(1 / 2 : ℝ)) * Real.exp (-η * v))) v := by
    intro v hv
    have hηv : 0 < η * v := mul_pos hη hv.1
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.sqrt (η * x)) (η / (2 * Real.sqrt (η * v))) v :=
      ((Real.hasDerivAt_sqrt hηv.ne').comp v ((hasDerivAt_id' v).const_mul η)).congr_deriv
        (by ring)
    refine (((TauCeti.Real.hasDerivAt_erf (Real.sqrt (η * v))).comp v h1).const_mul
      (Real.sqrt η)).congr_deriv ?_
    rw [Real.sq_sqrt hηv.le, Real.sqrt_mul hη.le, Real.rpow_neg hv.1.le, ← Real.sqrt_eq_rpow]
    have hsη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have hsv : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv.1).ne'
    have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsη, hsv, hspi]
  have hint : IntervalIntegrable
      (fun v : ℝ ↦ (η / Real.sqrt Real.pi) * (v ^ (-(1 / 2 : ℝ)) * Real.exp (-η * v)))
      volume 0 t := by
    refine ((intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2 : ℝ)) (by norm_num)).const_mul
      (η / Real.sqrt Real.pi)).mono_fun' ?_ ?_
    · rw [uIoc_of_le ht.le]
      exact (continuousOn_const.mul ((continuousOn_id.rpow_const fun v (hv : v ∈ Ioc 0 t) ↦
        Or.inl hv.1.ne').mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)
        ).continuousOn)).aestronglyMeasurable measurableSet_Ioc
    · rw [uIoc_of_le ht.le]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have h1 : Real.exp (-η * v) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hv.1])
      have hv_nn : 0 ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv.1.le _
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg hη.le (Real.sqrt_nonneg _)),
        abs_of_nonneg hv_nn, abs_of_pos (Real.exp_pos _)]
      calc (η / Real.sqrt Real.pi) * (v ^ (-(1 / 2 : ℝ)) * Real.exp (-η * v))
          ≤ (η / Real.sqrt Real.pi) * (v ^ (-(1 / 2 : ℝ)) * 1) := by gcongr
        _ = (η / Real.sqrt Real.pi) * v ^ (-(1 / 2 : ℝ)) := by rw [mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
    (continuous_const.mul (TauCeti.Real.continuous_erf.comp
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)))).continuousOn
    hG_deriv hint]
  simp only [Pi.mul_apply, Function.comp_apply, id_eq, mul_zero, Real.sqrt_zero,
    TauCeti.Real.erf_zero, sub_zero]; ring

/-- Exponential integrability of the tempered Caputo derivative on $(0, \infty)$ for a $C^1$
function with bounded value and derivative on $[0, \infty)$. -/
theorem integrableOn_exp_neg_mul_temperedCaputoDeriv {ν η s : ℝ}
    (hν1 : ν < 1) (hη : 0 ≤ η) (hs : 0 < s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hbdd : ∃ C, ∀ t ≥ 0, |g t| ≤ C ∧ |deriv g t| ≤ C) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * temperedCaputoDeriv ν η 0 g t) (Ioi 0) := by
  obtain ⟨C, hC⟩ := hbdd
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-s * t) * temperedCaputoDeriv ν η 0 g t)
      (Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuousOn_temperedCaputoDeriv hν1 hg).mono Ioi_subset_Ici_self)
  refine ((integrableOn_rpow_mul_exp_neg_mul (q := 1 - ν) (by linarith) hs).const_mul
    ((η + 1) * C / Real.Gamma (2 - ν))).mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hnorm_le : ‖temperedCaputoDeriv ν η 0 g t‖ ≤
      ((η + 1) * C / Real.Gamma (2 - ν)) * t ^ (1 - ν) := by
    rw [temperedCaputoDeriv_eq_exp_smul_caputoDeriv_of_differentiableOn
        (hg.differentiable one_ne_zero).differentiableOn,
      caputoDeriv_def, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := norm_riemannLiouvilleIntegral_le (α := 1 - ν) (a := 0) (x := t)
      (M := Real.exp (η * t) * ((η + 1) * C))
      (f := deriv (fun u : ℝ ↦ Real.exp (η * u) • g u)) (by linarith) ht0.le fun τ hτ ↦ by
        simp only [smul_eq_mul, (hasDerivAt_exp_mul_fun η hg τ).deriv, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        have hτ_le := hC τ hτ.1.le
        have hsum : |η * g τ + deriv g τ| ≤ (η + 1) * C :=
          calc |η * g τ + deriv g τ| ≤ |η * g τ| + |deriv g τ| := abs_add_le _ _
            _ = η * |g τ| + |deriv g τ| := by rw [abs_mul, abs_of_nonneg hη]
            _ ≤ η * C + C := add_le_add (mul_le_mul_of_nonneg_left hτ_le.1 hη) hτ_le.2
            _ = (η + 1) * C := by ring
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2.le hη)) hsum
          (abs_nonneg _) (Real.exp_pos _).le
    rw [sub_zero, show (1 : ℝ) - ν + 1 = 2 - ν by ring, Real.norm_eq_abs] at h1
    have hcancel : Real.exp (-η * t) * Real.exp (η * t) = 1 := by
      rw [← Real.exp_add, show -η * t + η * t = 0 by ring, Real.exp_zero]
    calc Real.exp (-η * t) * |riemannLiouvilleIntegral (1 - ν) 0 _ t|
        ≤ Real.exp (-η * t) * (Real.exp (η * t) * ((η + 1) * C) * t ^ (1 - ν) /
            Real.Gamma (2 - ν)) := by gcongr
      _ = (Real.exp (-η * t) * Real.exp (η * t)) *
            (((η + 1) * C / Real.Gamma (2 - ν)) * t ^ (1 - ν)) := by ring
      _ = ((η + 1) * C / Real.Gamma (2 - ν)) * t ^ (1 - ν) := by rw [hcancel, one_mul]
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-s * t) * ‖temperedCaputoDeriv ν η 0 g t‖
      ≤ Real.exp (-s * t) * (((η + 1) * C / Real.Gamma (2 - ν)) * t ^ (1 - ν)) := by gcongr
    _ = ((η + 1) * C / Real.Gamma (2 - ν)) * (t ^ (1 - ν) * Real.exp (-s * t)) := by ring

/-- **Laplace transform of the tempered Caputo derivative**: for $\nu < 1$, $\eta \ge 0$,
$s > 0$, and $g \in C^1(\mathbb{R})$ with $g$ and $g'$ bounded on $[0, \infty)$,
$\int_0^\infty e^{-st} ({}^C D_{0^+}^{\nu,\eta} g)(t)\,dt =
(s + \eta)^\nu \int_0^\infty e^{-st} g(t)\,dt - (s + \eta)^{\nu - 1} g(0)$. -/
theorem laplace_temperedCaputoDeriv {ν η s : ℝ}
    (hν1 : ν < 1) (hη : 0 ≤ η) (hs : 0 < s) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hbdd : ∃ C, ∀ t ≥ 0, |g t| ≤ C ∧ |deriv g t| ≤ C) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * temperedCaputoDeriv ν η 0 g t) =
      (s + η) ^ ν * (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * g t) -
        (s + η) ^ (ν - 1) * g 0 := by
  obtain ⟨C, hC⟩ := hbdd
  have hsη : 0 < s + η := by linarith
  have hG : 0 < Real.Gamma (1 - ν) := Real.Gamma_pos_of_pos (by linarith)
  have hexp_int : IntegrableOn (fun τ : ℝ ↦ Real.exp (-s * τ)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hbdd_int : ∀ (w : ℝ → ℝ), Continuous w → (∀ t ≥ 0, |w t| ≤ C) →
      IntegrableOn (fun τ : ℝ ↦ Real.exp (-s * τ) * w τ) (Ioi 0) := fun w hw hCw ↦ by
    refine (hexp_int.const_mul C).mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hw).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hCw τ (mem_Ioi.mp hτ).le) (Real.exp_pos _).le
  have hg_int := hbdd_int g hg.continuous (fun t ht ↦ (hC t ht).1)
  have hdg_int := hbdd_int (deriv g) (hg.continuous_deriv le_rfl) (fun t ht ↦ (hC t ht).2)
  let K : ℝ → ℝ := fun v ↦ v ^ (-ν) * Real.exp (-(s + η) * v)
  let H : ℝ → ℝ := fun τ ↦ Real.exp (-s * τ) * (η * g τ + deriv g τ)
  have hK_int : IntegrableOn K (Ioi 0) := integrableOn_rpow_mul_exp_neg_mul (by linarith) hsη
  have hH_eq : H = fun τ ↦ η * (Real.exp (-s * τ) * g τ) + Real.exp (-s * τ) * deriv g τ := by
    ext τ; dsimp only [H]; ring
  have hH_int : IntegrableOn H (Ioi 0) := by rw [hH_eq]; exact (hg_int.const_mul η).add hdg_int
  have hrew : (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * temperedCaputoDeriv ν η 0 g t) =
      (Real.Gamma (1 - ν))⁻¹ * ∫ t in Ioi (0 : ℝ), ∫ τ in Ioo (0 : ℝ) t, K (t - τ) * H τ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [temperedCaputoDeriv_eq_exp_smul_caputoDeriv_of_differentiableOn
        (hg.differentiable one_ne_zero).differentiableOn,
      caputoDeriv_def, riemannLiouvilleIntegral_def, smul_eq_mul,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    simp only [smul_eq_mul, (hasDerivAt_exp_mul_fun η hg τ).deriv,
      show (1 : ℝ) - ν - 1 = -ν by ring, K, H]
    have hexp : Real.exp (-s * t) * (Real.exp (-η * t) * Real.exp (η * τ)) =
        Real.exp (-(s + η) * (t - τ)) * Real.exp (-s * τ) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp (-s * t) * (Real.exp (-η * t) *
            ((t - τ) ^ (-ν) / Real.Gamma (1 - ν) * (Real.exp (η * τ) * (η * g τ + deriv g τ))))
        = (Real.Gamma (1 - ν))⁻¹ * ((t - τ) ^ (-ν) *
            (Real.exp (-s * t) * (Real.exp (-η * t) * Real.exp (η * τ))) *
            (η * g τ + deriv g τ)) := by ring
      _ = (Real.Gamma (1 - ν))⁻¹ * ((t - τ) ^ (-ν) * Real.exp (-(s + η) * (t - τ)) *
            (Real.exp (-s * τ) * (η * g τ + deriv g τ))) := by rw [hexp]; ring
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 then K (p.1 - p.2) * H p.2 else 0
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    have hKm : Measurable K := (measurable_id.pow_const (-ν)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
    have hHm : Measurable H := ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).mul
      ((continuous_const.mul hg.continuous).add (hg.continuous_deriv le_rfl))).measurable
    exact (Measurable.ite (isOpen_lt continuous_snd continuous_fst).measurableSet
      ((hKm.comp (measurable_fst.sub measurable_snd)).mul (hHm.comp measurable_snd))
      measurable_const).aestronglyMeasurable
  have hF_slice : ∀ τ t : ℝ, F (t, τ) = (Ioi τ).indicator (fun t ↦ K (t - τ) * H τ) t := by
    intro τ t; dsimp only [F]; by_cases h : τ < t
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, Set.indicator_of_mem (mem_Ioi.mpr h)]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
        Set.indicator_of_notMem (by simpa [mem_Ioi] using h)]
  have hF_prod : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨(ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun τ hτ ↦ ?_),
      (hH_int.norm.const_mul (∫ v in Ioi (0 : ℝ), ‖K v‖)).congr
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun τ hτ ↦ ?_))⟩
    · have hτ0 : 0 < τ := mem_Ioi.mp hτ
      have h1 : IntegrableOn (fun t ↦ K (t - τ) * H τ) (Ioi τ) :=
        integrableOn_Ioi_comp_sub_right.mpr (hK_int.mul_const (H τ))
      have h2 : Integrable ((Ioi τ).indicator (fun t ↦ K (t - τ) * H τ)) μ := by
        rw [integrable_indicator_iff measurableSet_Ioi]
        change Integrable _ ((volume.restrict (Ioi 0)).restrict (Ioi τ))
        rw [Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hτ0.le]
        exact h1
      exact h2.congr (Filter.Eventually.of_forall fun t ↦ (hF_slice τ t).symm)
    · have hτ0 : 0 < τ := mem_Ioi.mp hτ
      symm
      calc ∫ t, ‖F (t, τ)‖ ∂μ
          = ∫ t in Ioi (0 : ℝ), (Ioi τ).indicator (fun t ↦ ‖K (t - τ) * H τ‖) t :=
            setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
              rw [hF_slice τ t, norm_indicator_eq_indicator_norm]
        _ = ∫ t in Ioi τ, ‖K (t - τ) * H τ‖ := by
            rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
              Ioi_inter_Ioi, max_eq_left hτ0.le]
        _ = ∫ v in Ioi (0 : ℝ), ‖K v * H τ‖ :=
            integral_Ioi_comp_sub_right (fun v ↦ ‖K v * H τ‖) τ
        _ = (∫ v in Ioi (0 : ℝ), ‖K v‖) * ‖H τ‖ := by
            simp_rw [norm_mul]; exact integral_mul_const _ _
  have hconv : (∫ t in Ioi (0 : ℝ), ∫ τ in Ioo (0 : ℝ) t, K (t - τ) * H τ) =
      (∫ v in Ioi (0 : ℝ), K v) * (∫ τ in Ioi (0 : ℝ), H τ) := by
    have hL : (∫ t in Ioi (0 : ℝ), ∫ τ in Ioo (0 : ℝ) t, K (t - τ) * H τ) =
        ∫ t, ∫ τ, F (t, τ) ∂μ ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have h1 : (∫ τ, F (t, τ) ∂μ) =
          ∫ τ in Ioi (0 : ℝ), (Iio t).indicator (fun τ ↦ K (t - τ) * H τ) τ := by
        refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
        dsimp only [F]; by_cases h : τ < t
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, Set.indicator_of_mem (mem_Iio.mpr h)]
        · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h,
            Set.indicator_of_notMem (by simpa [mem_Iio] using h)]
      rw [h1, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Iio_inter_Ioi]
    have hR : (∫ τ, ∫ t, F (t, τ) ∂μ ∂μ) =
        (∫ v in Ioi (0 : ℝ), K v) * (∫ τ in Ioi (0 : ℝ), H τ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      have hτ0 : 0 < τ := mem_Ioi.mp hτ
      calc ∫ t, F (t, τ) ∂μ
          = ∫ t in Ioi (0 : ℝ), (Ioi τ).indicator (fun t ↦ K (t - τ) * H τ) t :=
            setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hF_slice τ t
        _ = ∫ t in Ioi τ, K (t - τ) * H τ := by
            rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
              Ioi_inter_Ioi, max_eq_left hτ0.le]
        _ = ∫ v in Ioi (0 : ℝ), K v * H τ := integral_Ioi_comp_sub_right (fun v ↦ K v * H τ) τ
        _ = (∫ v in Ioi (0 : ℝ), K v) * H τ := integral_mul_const _ _
    rw [hL, integral_integral_swap hF_prod, hR]
  have hK_val : (∫ v in Ioi (0 : ℝ), K v) = (s + η) ^ (ν - 1) * Real.Gamma (1 - ν) := by
    have h1 := integral_rpow_mul_exp_neg_mul (q := -ν) (b := s + η) (by linarith) hsη
    have h2 : -(-ν + 1) = ν - 1 := by ring
    have h3 : -ν + 1 = 1 - ν := by ring
    dsimp only [K]; rw [h1, h2, h3]
  have hibp : (∫ τ in Ioi (0 : ℝ), Real.exp (-s * τ) * deriv g τ) =
      s * (∫ τ in Ioi (0 : ℝ), Real.exp (-s * τ) * g τ) - g 0 := by
    have hderiv_u : ∀ τ ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ ↦ Real.exp (-s * x) * g x)
        (Real.exp (-s * τ) * deriv g τ - s * (Real.exp (-s * τ) * g τ)) τ := fun τ _ ↦
      (hasDerivAt_exp_mul_fun (-s) hg τ).congr_deriv (by ring)
    have htend : Tendsto (fun x : ℝ ↦ Real.exp (-s * x) * g x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun x : ℝ ↦ C * Real.exp (-s * x)) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hC x hx).1 (Real.exp_pos _).le
      · have h0 : Tendsto (fun x : ℝ ↦ C * Real.exp (-s * x)) atTop (𝓝 (C * 0)) :=
          (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))).const_mul C
        simpa only [mul_zero] using h0
    have hint_diff := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_u
      (hdg_int.sub (hg_int.const_mul s)) htend
    rw [integral_sub hdg_int (hg_int.const_mul s), integral_const_mul, mul_zero,
      Real.exp_zero, one_mul, zero_sub] at hint_diff
    linarith
  have hH_val : (∫ τ in Ioi (0 : ℝ), H τ) =
      (s + η) * (∫ τ in Ioi (0 : ℝ), Real.exp (-s * τ) * g τ) - g 0 := by
    rw [hH_eq, integral_add (hg_int.const_mul η) hdg_int, integral_const_mul, hibp]; ring
  rw [hrew, hconv, hK_val, hH_val]
  have hrpow : (s + η) ^ (ν - 1) * (s + η) = (s + η) ^ ν := by
    rw [← Real.rpow_add_one hsη.ne', sub_add_cancel]
  calc (Real.Gamma (1 - ν))⁻¹ * ((s + η) ^ (ν - 1) * Real.Gamma (1 - ν) *
          ((s + η) * (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * g t) - g 0))
      = (s + η) ^ (ν - 1) * (s + η) * (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * g t) -
          (s + η) ^ (ν - 1) * g 0 := by field_simp [hG.ne']
    _ = (s + η) ^ ν * (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * g t) -
          (s + η) ^ (ν - 1) * g 0 := by rw [hrpow]

/-- **Continuous Laplace transform uniqueness on $(0, \infty)$**: if two continuous functions
$f, g$ on $(0, \infty)$ are exponentially integrable at abscissa $s_0$ and have identical Laplace
transforms for all $s > s_0$, then $f = g$ everywhere on $(0, \infty)$. -/
theorem eqOn_Ioi_of_laplace_eq {f g : ℝ → ℝ} {s₀ : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * f t) (Ioi 0))
    (hg_int : IntegrableOn (fun t ↦ Real.exp (-s₀ * t) * g t) (Ioi 0))
    (heq : ∀ s, s₀ < s →
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * f t) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * g t) :
    EqOn f g (Ioi 0) := by
  let s₁ : ℝ := s₀ + 1
  let h : ℝ → ℝ := fun t ↦ Real.exp (-s₁ * t) * (f t - g t)
  have hh_cont : ContinuousOn h (Ioi 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hf.sub hg)
  have hh_int : IntegrableOn h (Ioi 0) := by
    have h1 := integrableOn_exp_mul_of_nonneg zero_le_one (hf_int.sub hg_int)
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [h, s₁]
    rw [Pi.sub_apply, ← mul_sub, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  let hp : ℝ → ℝ := fun t ↦ max (h t) 0
  let hm : ℝ → ℝ := fun t ↦ max (-h t) 0
  have hpm_sub : ∀ t, hp t - hm t = h t := fun t ↦ by
    dsimp only [hp, hm]; rcases le_total (h t) 0 with ht | ht
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]; ring
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]; ring
  have hp_int : IntegrableOn hp (Ioi 0) := hh_int.pos_part
  have hm_int : IntegrableOn hm (Ioi 0) := hh_int.neg.pos_part
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let ρ₁ : Measure ℝ := μ₀.withDensity (fun t ↦ ENNReal.ofReal (hp t))
  let ρ₂ : Measure ℝ := μ₀.withDensity (fun t ↦ ENNReal.ofReal (hm t))
  let ν₁ : Measure ℝ≥0 := ρ₁.map Real.toNNReal
  let ν₂ : Measure ℝ≥0 := ρ₂.map Real.toNNReal
  have hfin : ∀ (w : ℝ → ℝ), IntegrableOn w (Ioi 0) →
      IsFiniteMeasure ((μ₀.withDensity (fun t ↦ ENNReal.ofReal (w t))).map Real.toNNReal) := by
    intro w hw; refine ⟨?_⟩
    rw [Measure.map_apply continuous_real_toNNReal.measurable MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hw.hasFiniteIntegral
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hfin₁ : IsFiniteMeasure ν₁ := hfin hp hp_int
  have hfin₂ : IsFiniteMeasure ν₂ := hfin hm hm_int
  have hlap_eq : ∀ r : ℝ, 0 ≤ r →
      (∫ x : ℝ≥0, Real.exp (-r * (x : ℝ)) ∂ν₁) = ∫ x : ℝ≥0, Real.exp (-r * (x : ℝ)) ∂ν₂ := by
    intro r hr
    have hev : ∀ (w : ℝ → ℝ), IntegrableOn w (Ioi 0) → (∀ t, 0 ≤ w t) →
        (∫ x : ℝ≥0, Real.exp (-r * (x : ℝ)) ∂((μ₀.withDensity
          (fun t ↦ ENNReal.ofReal (w t))).map Real.toNNReal)) =
          ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * w t := fun w hw hwnn ↦ by
      have hmeas : AEStronglyMeasurable (fun x : ℝ≥0 ↦ Real.exp (-r * (x : ℝ)))
          ((μ₀.withDensity (fun t ↦ ENNReal.ofReal (w t))).map Real.toNNReal) :=
        (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable
      rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hmeas,
        integral_withDensity_eq_integral_toReal_smul₀
          hw.aestronglyMeasurable.aemeasurable.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [Real.coe_toNNReal t (mem_Ioi.mp ht).le, ENNReal.toReal_ofReal (hwnn t),
        smul_eq_mul, mul_comm]
    rw [hev hp hp_int (fun _ ↦ le_max_right _ _), hev hm hm_int (fun _ ↦ le_max_right _ _)]
    have hfi : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₁ + r) * t) * f t) (Ioi 0) :=
      (integrableOn_exp_mul_of_nonneg (by linarith : 0 ≤ 1 + r) hf_int).congr_fun
        (fun t _ ↦ by dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; dsimp only [s₁]; ring)
        measurableSet_Ioi
    have hgi : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₁ + r) * t) * g t) (Ioi 0) :=
      (integrableOn_exp_mul_of_nonneg (by linarith : 0 ≤ 1 + r) hg_int).congr_fun
        (fun t _ ↦ by dsimp only; rw [← mul_assoc, ← Real.exp_add]; congr 2; dsimp only [s₁]; ring)
        measurableSet_Ioi
    have hsub0 : (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * hp t) -
        (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * hm t) = 0 := by
      rw [← integral_sub (integrableOn_exp_mul_of_nonneg hr hp_int)
        (integrableOn_exp_mul_of_nonneg hr hm_int)]
      have h1 : (∫ t in Ioi (0 : ℝ), (Real.exp (-r * t) * hp t - Real.exp (-r * t) * hm t)) =
          ∫ t in Ioi (0 : ℝ), (Real.exp (-(s₁ + r) * t) * f t - Real.exp (-(s₁ + r) * t) * g t) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          rw [← mul_sub, hpm_sub t]; dsimp only [h]
          rw [← mul_assoc, ← Real.exp_add, show -r * t + -s₁ * t = -(s₁ + r) * t by ring, mul_sub]
      rw [h1, integral_sub hfi hgi, heq (s₁ + r) (by dsimp only [s₁]; linarith), sub_self]
    linarith
  have hν_eq : ν₁ = ν₂ := TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq hlap_eq
  intro t ht
  by_contra hne
  have hhne : h t ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' (sub_ne_zero.mpr hne)
  have hcontra : ∀ (w₁ w₂ : ℝ → ℝ),
      (μ₀.withDensity (fun u ↦ ENNReal.ofReal (w₁ u))).map Real.toNNReal =
        (μ₀.withDensity (fun u ↦ ENNReal.ofReal (w₂ u))).map Real.toNNReal →
      ContinuousOn w₁ (Ioi 0) → 0 < w₁ t → (∀ u, 0 < w₁ u → w₂ u = 0) → False := by
    intro w₁ w₂ heqw hw₁_cont hw₁_pos hdisj
    have hmem : {u : ℝ | w₁ t / 2 < w₁ u} ∈ 𝓝 t :=
      (hw₁_cont.continuousAt (isOpen_Ioi.mem_nhds ht)).eventually
        (isOpen_Ioi.mem_nhds (half_lt_self hw₁_pos))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmem (isOpen_Ioi.mem_nhds ht))
    let S : Set ℝ := Ioo (t - δ) (t + δ)
    have hS_sub : S ⊆ Ioi 0 := fun u hu ↦ (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])).2
    have hS_gt : ∀ u ∈ S, w₁ t / 2 < w₁ u := fun u hu ↦ (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2])).1
    let T : Set ℝ≥0 := ((↑) : ℝ≥0 → ℝ) ⁻¹' S
    have hT_meas : MeasurableSet T := NNReal.continuous_coe.measurable measurableSet_Ioo
    have hpre : Real.toNNReal ⁻¹' T = S := by
      ext u; simp only [T, Set.mem_preimage]
      constructor
      · intro hu; rcases le_or_gt u 0 with hu0 | hu0
        · exfalso; rw [Real.toNNReal_of_nonpos hu0, NNReal.coe_zero] at hu
          exact (lt_irrefl (0 : ℝ)) (hS_sub hu)
        · rwa [Real.coe_toNNReal u hu0.le] at hu
      · intro hu; rwa [Real.coe_toNNReal u (mem_Ioi.mp (hS_sub hu)).le]
    have hmeas_eq : (μ₀.withDensity (fun u ↦ ENNReal.ofReal (w₁ u))) S =
        (μ₀.withDensity (fun u ↦ ENNReal.ofReal (w₂ u))) S := by
      have hT := congrArg (fun m : Measure ℝ≥0 ↦ m T) heqw
      simpa only [Measure.map_apply continuous_real_toNNReal.measurable hT_meas, hpre] using hT
    have h0 : (μ₀.withDensity (fun u ↦ ENNReal.ofReal (w₂ u))) S = 0 := by
      rw [withDensity_apply _ measurableSet_Ioo]
      refine setLIntegral_eq_zero measurableSet_Ioo fun u hu ↦ ?_
      simp [hdisj u (lt_trans (half_pos hw₁_pos) (hS_gt u hu))]
    have hpos : 0 < (μ₀.withDensity (fun u ↦ ENNReal.ofReal (w₁ u))) S := by
      rw [withDensity_apply _ measurableSet_Ioo]
      have hlb : ENNReal.ofReal (w₁ t / 2) * μ₀ S ≤ ∫⁻ u in S, ENNReal.ofReal (w₁ u) ∂μ₀ := by
        calc ENNReal.ofReal (w₁ t / 2) * μ₀ S = ∫⁻ _ in S, ENNReal.ofReal (w₁ t / 2) ∂μ₀ := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ u in S, ENNReal.ofReal (w₁ u) ∂μ₀ :=
              setLIntegral_mono' measurableSet_Ioo fun u hu ↦
                ENNReal.ofReal_le_ofReal (hS_gt u hu).le
      have hμS : 0 < μ₀ S := by
        rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hS_sub,
          Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hw₁_pos)).ne' hμS.ne')
        hlb
    rw [hmeas_eq, h0] at hpos; exact lt_irrefl 0 hpos
  rcases lt_or_gt_of_ne hhne with hneg | hpos
  · exact hcontra hm hp hν_eq.symm (hh_cont.neg.sup continuousOn_const)
      (by simp [hm, neg_pos.mpr hneg]) fun u hu ↦ by
        dsimp only [hp, hm] at hu ⊢
        exact max_eq_right (by linarith [(by simpa [lt_max_iff] using hu : 0 < -h u)])
  · exact hcontra hp hm hν_eq (hh_cont.sup continuousOn_const)
      (by simp [hp, hpos]) fun u hu ↦ by
        dsimp only [hp, hm] at hu ⊢
        exact max_eq_right (by linarith [(by simpa [lt_max_iff] using hu : 0 < h u)])

/-! ### Shifted Right-Sided Weyl Fractional Derivative -/

/-- Shifted right-sided Weyl fractional derivative $(c - d/dt)^\beta f(t)$:
for $\beta = n \in \mathbb{N}$, $e^{ct} (-1)^n \frac{d^n}{dt^n}(e^{-ct} f(t))$;
for non-integer $\beta$ with $m = \lfloor \beta \rfloor + 1$,
$e^{ct} \frac{(-1)^m}{\Gamma(m - \beta)} \frac{d^m}{dt^m}
\int_t^\infty (s - t)^{m - 1 - \beta} e^{-cs} f(s)\,ds$. -/
noncomputable def shiftedWeylDeriv (β c : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let n : ℕ := ⌊β⌋₊
  if β = (n : ℝ) then
    Real.exp (c * t) * (-1 : ℝ) ^ n *
      iteratedDeriv n (fun s : ℝ ↦ Real.exp (-c * s) * f s) t
  else
    let m : ℕ := n + 1
    Real.exp (c * t) * ((-1 : ℝ) ^ m / Real.Gamma ((m : ℝ) - β)) *
      iteratedDeriv m (fun u : ℝ ↦
        ∫ s in Ioi u, (s - u) ^ ((m : ℝ) - 1 - β) * Real.exp (-c * s) * f s) t

/-- Definitional unfolding of `MeasureTheory.shiftedWeylDeriv`. -/
theorem shiftedWeylDeriv_def (β c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftedWeylDeriv β c f t =
      let n : ℕ := ⌊β⌋₊
      if β = (n : ℝ) then
        Real.exp (c * t) * (-1 : ℝ) ^ n *
          iteratedDeriv n (fun s : ℝ ↦ Real.exp (-c * s) * f s) t
      else
        let m : ℕ := n + 1
        Real.exp (c * t) * ((-1 : ℝ) ^ m / Real.Gamma ((m : ℝ) - β)) *
          iteratedDeriv m (fun u : ℝ ↦
            ∫ s in Ioi u, (s - u) ^ ((m : ℝ) - 1 - β) * Real.exp (-c * s) * f s) t := by
  rfl

/-- The shifted Weyl fractional derivative of the zero function vanishes. -/
@[simp] theorem shiftedWeylDeriv_zero (β c t : ℝ) :
    shiftedWeylDeriv β c (0 : ℝ → ℝ) t = 0 := by
  rw [shiftedWeylDeriv_def]; dsimp only; split_ifs <;> simp

/-- Scalar multiplication commutes with the shifted Weyl fractional derivative. -/
@[simp] theorem shiftedWeylDeriv_const_mul (β c a : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftedWeylDeriv β c (fun s ↦ a * f s) t = a * shiftedWeylDeriv β c f t := by
  rw [shiftedWeylDeriv_def, shiftedWeylDeriv_def]; dsimp only; split_ifs
  · rw [show (fun s : ℝ ↦ Real.exp (-c * s) * (a * f s)) =
      fun s ↦ a * (Real.exp (-c * s) * f s) from by ext s; ring, iteratedDeriv_const_mul_field]
    ring
  · have h1 : (fun u : ℝ ↦ ∫ s in Ioi u,
        (s - u) ^ (((⌊β⌋₊ + 1 : ℕ) : ℝ) - 1 - β) * Real.exp (-c * s) * (a * f s)) =
        fun u : ℝ ↦ a * ∫ s in Ioi u,
          (s - u) ^ (((⌊β⌋₊ + 1 : ℕ) : ℝ) - 1 - β) * Real.exp (-c * s) * f s := by
      ext u; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    rw [h1, iteratedDeriv_const_mul_field]; ring

/-- Negation commutes with the shifted Weyl fractional derivative. -/
@[simp] theorem shiftedWeylDeriv_neg (β c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    shiftedWeylDeriv β c (-f) t = -shiftedWeylDeriv β c f t := by
  rw [show (-f : ℝ → ℝ) = fun s ↦ (-1 : ℝ) * f s from by ext s; simp,
    shiftedWeylDeriv_const_mul, neg_one_mul]

private lemma weylKernel_shift (α c : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    (∫ s in Ioi u, (s - u) ^ (α - 1) * Real.exp (-c * s) * f s) =
      Real.exp (-c * u) *
        ∫ v in Ioi (0 : ℝ), v ^ (α - 1) * Real.exp (-c * v) * f (u + v) := by
  rw [← integral_const_mul]
  have h1 : (∫ s in Ioi u, (s - u) ^ (α - 1) * Real.exp (-c * s) * f s) =
      ∫ s in Ioi u, Real.exp (-c * u) *
        ((s - u) ^ (α - 1) * Real.exp (-c * (s - u)) * f (u + (s - u))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [add_sub_cancel, show Real.exp (-c * u) *
      ((s - u) ^ (α - 1) * Real.exp (-c * (s - u)) * f s) =
      (s - u) ^ (α - 1) * (Real.exp (-c * u) * Real.exp (-c * (s - u))) * f s by ring,
      ← Real.exp_add, show -c * u + -c * (s - u) = -c * s by ring]
  rw [h1]
  exact integral_Ioi_comp_sub_right
    (fun v ↦ Real.exp (-c * u) * (v ^ (α - 1) * Real.exp (-c * v) * f (u + v))) u

private lemma weylSmooth_aestronglyMeasurable (α c x : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    AEStronglyMeasurable (fun v : ℝ ↦ v ^ (α - 1) * Real.exp (-c * v) * g (x + v))
      (volume.restrict (Ioi (0 : ℝ))) :=
  (((continuousOn_id.rpow_const fun v (hv : v ∈ Ioi (0 : ℝ)) ↦ Or.inl hv.ne').mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
    (hg.comp (continuous_const.add continuous_id)).continuousOn).aestronglyMeasurable
    measurableSet_Ioi

private lemma hasDerivAt_weylSmooth {α c t C : ℝ} (hα : 0 < α) (hc : 0 < c)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hC : ∀ s, t - 1 ≤ s → |g s| ≤ C ∧ |deriv g s| ≤ C) {u : ℝ} (hu : u ∈ Metric.ball t 1) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ v in Ioi (0 : ℝ), v ^ (α - 1) * Real.exp (-c * v) * g (x + v))
      (∫ v in Ioi (0 : ℝ), v ^ (α - 1) * Real.exp (-c * v) * deriv g (u + v)) u := by
  have hbound : IntegrableOn (fun v : ℝ ↦ C * (v ^ (α - 1) * Real.exp (-c * v))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul (q := α - 1) (by linarith) hc).const_mul C
  have hge : ∀ x ∈ Metric.ball t 1, ∀ v ∈ Ioi (0 : ℝ), t - 1 ≤ x + v := fun x hx v hv ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx; linarith [mem_Ioi.mp hv]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0 : ℝ)))
    (F' := fun x v ↦ v ^ (α - 1) * Real.exp (-c * v) * deriv g (x + v))
    (s := Metric.ball t 1) (Metric.isOpen_ball.mem_nhds hu)
    (Filter.Eventually.of_forall fun x ↦ weylSmooth_aestronglyMeasurable α c x hg.continuous)
    ?_ (weylSmooth_aestronglyMeasurable α c u (hg.continuous_deriv le_rfl)) ?_ hbound ?_).2
  · refine hbound.mono' (weylSmooth_aestronglyMeasurable α c u hg.continuous) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv _),
      abs_of_pos (Real.exp_pos _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC (u + v) (hge u hu v hv)).1
      (mul_nonneg (Real.rpow_pos_of_pos hv _).le (Real.exp_pos _).le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv _),
      abs_of_pos (Real.exp_pos _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC (x + v) (hge x hx v hv)).2
      (mul_nonneg (Real.rpow_pos_of_pos hv _).le (Real.exp_pos _).le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _ x _
    have hd : HasDerivAt (fun y : ℝ ↦ g (y + v)) (deriv g (x + v)) x :=
      ((hg.differentiable one_ne_zero (x + v)).hasDerivAt.comp x
        ((hasDerivAt_id' x).add_const v)).congr_deriv (mul_one _)
    exact hd.const_mul (v ^ (α - 1) * Real.exp (-c * v))

private lemma contDiffOn_weylSmooth {α c t C : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∀ (k : ℕ) (f : ℝ → ℝ), ContDiff ℝ k f →
      (∀ j ≤ k, ∀ s, t - 1 ≤ s → |iteratedDeriv j f s| ≤ C) →
      ContDiffOn ℝ k
        (fun u : ℝ ↦ ∫ v in Ioi (0 : ℝ), v ^ (α - 1) * Real.exp (-c * v) * f (u + v))
        (Metric.ball t 1) := by
  intro k
  induction k with
  | zero =>
    intro f hf hbdd
    rw [Nat.cast_zero, contDiffOn_zero]
    have hdom := (integrableOn_rpow_mul_exp_neg_mul (q := α - 1) (by linarith) hc).const_mul C
    refine continuousOn_of_dominated (bound := fun v : ℝ ↦ C * (v ^ (α - 1) * Real.exp (-c * v)))
      (fun u _ ↦ weylSmooth_aestronglyMeasurable α c u hf.continuous) (fun u hu ↦ ?_) hdom ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
      have h0 : |f (u + v)| ≤ C := by
        simpa only [iteratedDeriv_zero] using hbdd 0 le_rfl (u + v) (by linarith [mem_Ioi.mp hv])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hv _),
        abs_of_pos (Real.exp_pos _), mul_comm C]
      exact mul_le_mul_of_nonneg_left h0
        (mul_nonneg (Real.rpow_pos_of_pos hv _).le (Real.exp_pos _).le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      exact (continuous_const.mul (hf.continuous.comp (continuous_id.add continuous_const))
        ).continuousOn
  | succ k ih =>
    intro f hf hbdd
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_pos k)
    have hC1 : ∀ s, t - 1 ≤ s → |f s| ≤ C ∧ |deriv f s| ≤ C := fun s hs ↦
      ⟨by simpa only [iteratedDeriv_zero] using hbdd 0 (Nat.zero_le _) s hs,
       by simpa only [iteratedDeriv_one] using hbdd 1 (Nat.succ_le_succ (Nat.zero_le k)) s hs⟩
    have hhd : ∀ u ∈ Metric.ball t 1, HasDerivAt
        (fun x : ℝ ↦ ∫ v in Ioi (0 : ℝ), v ^ (α - 1) * Real.exp (-c * v) * f (x + v))
        (∫ v in Ioi (0 : ℝ), v ^ (α - 1) * Real.exp (-c * v) * deriv f (u + v)) u :=
      fun u hu ↦ hasDerivAt_weylSmooth hα hc hf1 hC1 hu
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun u hu ↦ (hhd u hu).differentiableAt.differentiableWithinAt,
      fun hω ↦ absurd hω (by simp), ?_⟩
    have hdf : ContDiff ℝ k (deriv f) :=
      (contDiff_succ_iff_deriv.mp (by simpa only [Nat.cast_add, Nat.cast_one] using hf)).2.2
    exact (ih (deriv f) hdf fun j hj s hs ↦ by
      rw [← iteratedDeriv_succ']; exact hbdd (j + 1) (Nat.succ_le_succ hj) s hs).congr
      fun u hu ↦ (hhd u hu).deriv

private lemma weylKernel_integrableOn {α c t C : ℝ} (hα : 0 < α) (hc : 0 < c)
    {f : ℝ → ℝ} (hf : Continuous f) (hC : ∀ s, t - 1 ≤ s → |f s| ≤ C)
    {u : ℝ} (hu : u ∈ Metric.ball t 1) :
    IntegrableOn (fun s : ℝ ↦ (s - u) ^ (α - 1) * Real.exp (-c * s) * f s) (Ioi u) := by
  have h1 : IntegrableOn (fun v : ℝ ↦
      Real.exp (-c * u) * (v ^ (α - 1) * Real.exp (-c * v) * f (u + v))) (Ioi 0) := by
    refine ((integrableOn_rpow_mul_exp_neg_mul (q := α - 1) (by linarith) hc).const_mul
      (Real.exp (-c * u) * C)).mono'
      ((weylSmooth_aestronglyMeasurable α c u hf).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hu
    have hKnn : 0 ≤ v ^ (α - 1) * Real.exp (-c * v) :=
      mul_nonneg (Real.rpow_pos_of_pos hv _).le (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.rpow_pos_of_pos hv _), abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-c * u) * (v ^ (α - 1) * Real.exp (-c * v) * |f (u + v)|)
        ≤ Real.exp (-c * u) * (v ^ (α - 1) * Real.exp (-c * v) * C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hC (u + v) (by linarith [mem_Ioi.mp hv])) hKnn) (Real.exp_pos _).le
      _ = Real.exp (-c * u) * C * (v ^ (α - 1) * Real.exp (-c * v)) := by ring
  refine (integrableOn_Ioi_comp_sub_right.mpr h1).congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [add_sub_cancel, show Real.exp (-c * u) *
    ((s - u) ^ (α - 1) * Real.exp (-c * (s - u)) * f s) =
    (s - u) ^ (α - 1) * (Real.exp (-c * u) * Real.exp (-c * (s - u))) * f s by ring,
    ← Real.exp_add, show -c * u + -c * (s - u) = -c * s by ring]

private lemma weylKernel_contDiffAt {α c t C : ℝ} (hα : 0 < α) (hc : 0 < c) {m : ℕ}
    {f : ℝ → ℝ} (hf : ContDiff ℝ m f)
    (hC : ∀ j ≤ m, ∀ s, t - 1 ≤ s → |iteratedDeriv j f s| ≤ C) :
    ContDiffAt ℝ m (fun u : ℝ ↦ ∫ s in Ioi u, (s - u) ^ (α - 1) * Real.exp (-c * s) * f s) t := by
  rw [show (fun u : ℝ ↦ ∫ s in Ioi u, (s - u) ^ (α - 1) * Real.exp (-c * s) * f s) =
    fun u : ℝ ↦ Real.exp (-c * u) *
      ∫ v in Ioi (0 : ℝ), v ^ (α - 1) * Real.exp (-c * v) * f (u + v) from
    funext (weylKernel_shift α c f)]
  exact (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top).contDiffOn.mul
    (contDiffOn_weylSmooth hα hc m f hf hC)).contDiffAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))

/-- Additivity of the shifted Weyl fractional derivative on $C^{\lfloor\beta\rfloor + 1}$ functions
with bounded derivatives on $[t - 1, \infty)$. -/
theorem shiftedWeylDeriv_add {β c : ℝ} {f g : ℝ → ℝ} {t : ℝ} (hc : 0 < c)
    (hf : ContDiff ℝ (⌊β⌋₊ + 1 : ℕ) f) (hg : ContDiff ℝ (⌊β⌋₊ + 1 : ℕ) g)
    (hf_bdd : ∃ C, ∀ k ≤ ⌊β⌋₊ + 1, ∀ s, t - 1 ≤ s → |iteratedDeriv k f s| ≤ C)
    (hg_bdd : ∃ C, ∀ k ≤ ⌊β⌋₊ + 1, ∀ s, t - 1 ≤ s → |iteratedDeriv k g s| ≤ C) :
    shiftedWeylDeriv β c (f + g) t = shiftedWeylDeriv β c f t + shiftedWeylDeriv β c g t := by
  rw [shiftedWeylDeriv_def, shiftedWeylDeriv_def, shiftedWeylDeriv_def]; dsimp only
  split_ifs with h
  · have hfn : ContDiffAt ℝ ⌊β⌋₊ (fun s : ℝ ↦ Real.exp (-c * s) * f s) t :=
      (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top).mul
        (hf.of_le (by exact_mod_cast Nat.le_succ ⌊β⌋₊))).contDiffAt
    have hgn : ContDiffAt ℝ ⌊β⌋₊ (fun s : ℝ ↦ Real.exp (-c * s) * g s) t :=
      (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top).mul
        (hg.of_le (by exact_mod_cast Nat.le_succ ⌊β⌋₊))).contDiffAt
    rw [show (fun s : ℝ ↦ Real.exp (-c * s) * (f + g) s) =
      (fun s : ℝ ↦ Real.exp (-c * s) * f s) + (fun s : ℝ ↦ Real.exp (-c * s) * g s) from by
        ext s; simp [mul_add], iteratedDeriv_add hfn hgn]; ring
  · obtain ⟨Cf, hCf⟩ := hf_bdd
    obtain ⟨Cg, hCg⟩ := hg_bdd
    have hα : 0 < ((⌊β⌋₊ + 1 : ℕ) : ℝ) - β := by
      push_cast; exact sub_pos.mpr (Nat.lt_floor_add_one β)
    have hα' : ((⌊β⌋₊ + 1 : ℕ) : ℝ) - 1 - β = (((⌊β⌋₊ + 1 : ℕ) : ℝ) - β) - 1 := by ring
    simp_rw [hα']
    have hev : (fun u : ℝ ↦ ∫ s in Ioi u,
          (s - u) ^ ((((⌊β⌋₊ + 1 : ℕ) : ℝ) - β) - 1) * Real.exp (-c * s) * (f + g) s) =ᶠ[𝓝 t]
        (fun u : ℝ ↦ ∫ s in Ioi u,
          (s - u) ^ ((((⌊β⌋₊ + 1 : ℕ) : ℝ) - β) - 1) * Real.exp (-c * s) * f s) +
        (fun u : ℝ ↦ ∫ s in Ioi u,
          (s - u) ^ ((((⌊β⌋₊ + 1 : ℕ) : ℝ) - β) - 1) * Real.exp (-c * s) * g s) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with u hu
      simp only [Pi.add_apply, mul_add]
      exact integral_add
        (weylKernel_integrableOn hα hc hf.continuous (fun s hs ↦ by
          simpa only [iteratedDeriv_zero] using hCf 0 (Nat.zero_le _) s hs) hu)
        (weylKernel_integrableOn hα hc hg.continuous (fun s hs ↦ by
          simpa only [iteratedDeriv_zero] using hCg 0 (Nat.zero_le _) s hs) hu)
    rw [hev.iteratedDeriv_eq,
      iteratedDeriv_add (weylKernel_contDiffAt hα hc hf hCf) (weylKernel_contDiffAt hα hc hg hCg)]
    ring

/-- Subtractivity of the shifted Weyl fractional derivative on $C^{\lfloor\beta\rfloor + 1}$
functions with bounded derivatives on $[t - 1, \infty)$. -/
theorem shiftedWeylDeriv_sub {β c : ℝ} {f g : ℝ → ℝ} {t : ℝ} (hc : 0 < c)
    (hf : ContDiff ℝ (⌊β⌋₊ + 1 : ℕ) f) (hg : ContDiff ℝ (⌊β⌋₊ + 1 : ℕ) g)
    (hf_bdd : ∃ C, ∀ k ≤ ⌊β⌋₊ + 1, ∀ s, t - 1 ≤ s → |iteratedDeriv k f s| ≤ C)
    (hg_bdd : ∃ C, ∀ k ≤ ⌊β⌋₊ + 1, ∀ s, t - 1 ≤ s → |iteratedDeriv k g s| ≤ C) :
    shiftedWeylDeriv β c (f - g) t = shiftedWeylDeriv β c f t - shiftedWeylDeriv β c g t := by
  obtain ⟨Cg, hCg⟩ := hg_bdd
  have hg' : ContDiff ℝ (⌊β⌋₊ + 1 : ℕ) (-g) := hg.neg
  have hg_neg : ∃ C, ∀ k ≤ ⌊β⌋₊ + 1, ∀ s, t - 1 ≤ s → |iteratedDeriv k (-g) s| ≤ C :=
    ⟨Cg, fun k hk s hs ↦ by rw [iteratedDeriv_neg, abs_neg]; exact hCg k hk s hs⟩
  rw [sub_eq_add_neg, shiftedWeylDeriv_add hc hf hg' hf_bdd hg_neg,
    shiftedWeylDeriv_neg, sub_eq_add_neg]

/-- Finite-sum linearity of the shifted Weyl fractional derivative on $C^{\lfloor\beta\rfloor + 1}$
functions with bounded derivatives on $[t - 1, \infty)$. -/
theorem shiftedWeylDeriv_finset_sum {ι : Type*} {β c : ℝ} {I : Finset ι}
    {F : ι → ℝ → ℝ} {t : ℝ} (hc : 0 < c)
    (hF : ∀ i ∈ I, ContDiff ℝ (⌊β⌋₊ + 1 : ℕ) (F i))
    (hF_bdd : ∀ i ∈ I, ∃ C, ∀ k ≤ ⌊β⌋₊ + 1, ∀ s, t - 1 ≤ s → |iteratedDeriv k (F i) s| ≤ C) :
    shiftedWeylDeriv β c (fun s ↦ ∑ i ∈ I, F i s) t =
      ∑ i ∈ I, shiftedWeylDeriv β c (F i) t := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact shiftedWeylDeriv_zero β c t
  | @insert a s ha ih =>
    have hFs : ∀ i ∈ s, ContDiff ℝ (⌊β⌋₊ + 1 : ℕ) (F i) :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hBs : ∀ i ∈ s, ∃ C, ∀ k ≤ ⌊β⌋₊ + 1, ∀ x, t - 1 ≤ x → |iteratedDeriv k (F i) x| ≤ C :=
      fun i hi ↦ hF_bdd i (Finset.mem_insert_of_mem hi)
    have hsum_cd : ContDiff ℝ (⌊β⌋₊ + 1 : ℕ) (fun x ↦ ∑ i ∈ s, F i x) := ContDiff.sum hFs
    have hsum_bdd : ∃ C, ∀ k ≤ ⌊β⌋₊ + 1, ∀ x, t - 1 ≤ x →
        |iteratedDeriv k (fun y ↦ ∑ i ∈ s, F i y) x| ≤ C := by
      choose C hC using fun i : s ↦ hBs i.1 i.2
      refine ⟨∑ i ∈ s.attach, C i, fun k hk x hx ↦ ?_⟩
      rw [iteratedDeriv_fun_sum fun i hi ↦
        ((hFs i hi).of_le (by exact_mod_cast hk)).contDiffAt]
      calc |∑ i ∈ s, iteratedDeriv k (F i) x|
          ≤ ∑ i ∈ s, |iteratedDeriv k (F i) x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ s.attach, |iteratedDeriv k (F i.1) x| := (Finset.sum_attach s _).symm
        _ ≤ ∑ i ∈ s.attach, C i := Finset.sum_le_sum fun i _ ↦ hC i k hk x hx
    have hfun : (fun x ↦ ∑ i ∈ insert a s, F i x) = F a + fun x ↦ ∑ i ∈ s, F i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      shiftedWeylDeriv_add hc (hF a (Finset.mem_insert_self a s)) hsum_cd
        (hF_bdd a (Finset.mem_insert_self a s)) hsum_bdd, ih hFs hBs]

/-- **Exponential eigenfunction action of the shifted Weyl fractional derivative**: for
$\beta, c, \mu \in \mathbb{R}$ with $\mu > -c$ and $t \in \mathbb{R}$,
$(c - d/dt)^\beta (s \mapsto e^{-\mu s})(t) = (c + \mu)^\beta e^{-\mu t}$. -/
theorem shiftedWeylDeriv_exp_neg_mul {β c μ : ℝ} (hμ : -c < μ) (t : ℝ) :
    shiftedWeylDeriv β c (fun s : ℝ ↦ Real.exp (-μ * s)) t =
      (c + μ) ^ β * Real.exp (-μ * t) := by
  have hcμ : 0 < c + μ := by linarith
  rw [shiftedWeylDeriv_def]; dsimp only
  split_ifs with h
  · have hcomb : (fun s : ℝ ↦ Real.exp (-c * s) * Real.exp (-μ * s)) =
        fun s : ℝ ↦ Real.exp (-(c + μ) * s) := by
      ext s; rw [← Real.exp_add]; congr 1; ring
    have hsign : (-1 : ℝ) ^ ⌊β⌋₊ * (-1 : ℝ) ^ ⌊β⌋₊ = 1 := by rw [← mul_pow]; norm_num
    have hexp : Real.exp (c * t) * Real.exp (-(c + μ) * t) = Real.exp (-μ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hβ_eq : (c + μ) ^ β = (c + μ) ^ ⌊β⌋₊ := by
      rw [show (c + μ) ^ β = (c + μ) ^ (⌊β⌋₊ : ℝ) from congrArg ((c + μ) ^ ·) h, Real.rpow_natCast]
    rw [hcomb, iteratedDeriv_exp_mul, neg_pow (c + μ), hβ_eq]
    calc Real.exp (c * t) * (-1 : ℝ) ^ ⌊β⌋₊ *
            ((-1 : ℝ) ^ ⌊β⌋₊ * (c + μ) ^ ⌊β⌋₊ * Real.exp (-(c + μ) * t))
        = ((-1 : ℝ) ^ ⌊β⌋₊ * (-1 : ℝ) ^ ⌊β⌋₊) * (c + μ) ^ ⌊β⌋₊ *
            (Real.exp (c * t) * Real.exp (-(c + μ) * t)) := by ring
      _ = (c + μ) ^ ⌊β⌋₊ * Real.exp (-μ * t) := by rw [hsign, hexp, one_mul]
  · set m : ℕ := ⌊β⌋₊ + 1
    have hmβ : 0 < (m : ℝ) - β := by
      dsimp only [m]; push_cast; exact sub_pos.mpr (Nat.lt_floor_add_one β)
    have hGm : Real.Gamma ((m : ℝ) - β) ≠ 0 := (Real.Gamma_pos_of_pos hmβ).ne'
    have hI : (fun u : ℝ ↦ ∫ s in Ioi u,
        (s - u) ^ ((m : ℝ) - 1 - β) * Real.exp (-c * s) * Real.exp (-μ * s)) =
        fun u : ℝ ↦ ((c + μ) ^ (β - (m : ℝ)) * Real.Gamma ((m : ℝ) - β)) *
          Real.exp (-(c + μ) * u) := by
      ext u
      have hrew : (∫ s in Ioi u,
          (s - u) ^ ((m : ℝ) - 1 - β) * Real.exp (-c * s) * Real.exp (-μ * s)) =
          ∫ s in Ioi u, Real.exp (-(c + μ) * u) *
            ((s - u) ^ ((m : ℝ) - 1 - β) * Real.exp (-(c + μ) * (s - u))) :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
          have he : Real.exp (-c * s) * Real.exp (-μ * s) =
              Real.exp (-(c + μ) * u) * Real.exp (-(c + μ) * (s - u)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [mul_assoc, he]; ring
      rw [hrew, integral_Ioi_comp_sub_right
        (fun v ↦ Real.exp (-(c + μ) * u) * (v ^ ((m : ℝ) - 1 - β) * Real.exp (-(c + μ) * v))) u,
        integral_const_mul,
        integral_rpow_mul_exp_neg_mul (q := (m : ℝ) - 1 - β) (b := c + μ) (by linarith) hcμ,
        show -(((m : ℝ) - 1 - β) + 1) = β - (m : ℝ) by ring,
        show ((m : ℝ) - 1 - β) + 1 = (m : ℝ) - β by ring]; ring
    rw [hI, iteratedDeriv_const_mul_field, iteratedDeriv_exp_mul, neg_pow (c + μ)]
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
    have hexp : Real.exp (c * t) * Real.exp (-(c + μ) * t) = Real.exp (-μ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrpow : (c + μ) ^ (β - (m : ℝ)) * (c + μ) ^ m = (c + μ) ^ β := by
      rw [← Real.rpow_natCast (c + μ) m, ← Real.rpow_add hcμ, sub_add_cancel]
    calc Real.exp (c * t) * ((-1 : ℝ) ^ m / Real.Gamma ((m : ℝ) - β)) *
            ((c + μ) ^ (β - (m : ℝ)) * Real.Gamma ((m : ℝ) - β) *
              ((-1 : ℝ) ^ m * (c + μ) ^ m * Real.exp (-(c + μ) * t)))
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
            (Real.Gamma ((m : ℝ) - β) / Real.Gamma ((m : ℝ) - β)) *
            ((c + μ) ^ (β - (m : ℝ)) * (c + μ) ^ m) *
            (Real.exp (c * t) * Real.exp (-(c + μ) * t)) := by ring
      _ = (c + μ) ^ β * Real.exp (-μ * t) := by
          rw [hsign, div_self hGm, hrpow, hexp, one_mul, one_mul]

/-- **Binomial differential expansion of the shifted Weyl derivative at integer orders**: for
$m \in \mathbb{N}$, $c \in \mathbb{R}$, $f \in C^m(\mathbb{R})$, and $t \in \mathbb{R}$,
$(c - d/dt)^m f(t) = \sum_{r = 0}^m (-1)^r \binom{m}{r} c^{m - r} f^{(r)}(t)$. -/
theorem shiftedWeylDeriv_natCast (m : ℕ) {c : ℝ} (f : ℝ → ℝ)
    (hf : ContDiff ℝ m f) (t : ℝ) :
    shiftedWeylDeriv (m : ℝ) c f t =
      ∑ r ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ r * (m.choose r : ℝ) * c ^ (m - r) * iteratedDeriv r f t := by
  rw [shiftedWeylDeriv_def]; dsimp only
  rw [Nat.floor_natCast, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hexp_cd : ContDiffAt ℝ m (fun s : ℝ ↦ Real.exp (-c * s)) t :=
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top).contDiffAt
  change Real.exp (c * t) * (-1 : ℝ) ^ m *
    iteratedDeriv m ((fun s : ℝ ↦ Real.exp (-c * s)) * f) t = _
  rw [iteratedDeriv_mul hexp_cd hf.contDiffAt, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show m + 1 - 1 - i = m - i by omega, Nat.choose_symm him, Nat.sub_sub_self him,
    iteratedDeriv_exp_mul, neg_pow c]
  have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - i) = (-1 : ℝ) ^ i := by
    rw [← pow_add, show m + (m - i) = i + 2 * (m - i) by omega, pow_add, pow_mul]; norm_num
  have hexp : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
    rw [← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero]
  calc Real.exp (c * t) * (-1 : ℝ) ^ m *
          ((m.choose i : ℝ) * ((-1 : ℝ) ^ (m - i) * c ^ (m - i) * Real.exp (-c * t)) *
            iteratedDeriv i f t)
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - i)) * (m.choose i : ℝ) * c ^ (m - i) *
          (Real.exp (c * t) * Real.exp (-c * t)) * iteratedDeriv i f t := by ring
    _ = (-1 : ℝ) ^ i * (m.choose i : ℝ) * c ^ (m - i) * iteratedDeriv i f t := by
        rw [hsign, hexp, mul_one]

end MeasureTheory
