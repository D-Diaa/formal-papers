module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Operational Calculus for the Complex Laplace Transform

This module develops the operational calculus of the unilateral complex Laplace transform
$\mathcal{L}(f)(s) = \int_0^\infty \mathrm{e}^{-s t} f(t)\,\mathrm{d}t$ on $(0, \infty)$ for
complex-valued functions $f \colon \mathbb{R} \to \mathbb{C}$ and complex frequencies
$s \in \mathbb{C}$, bridging `MeasureTheory.complexLaplaceTransform` with
`PaleyWiener.oneSidedLaplace`, `LaplaceTransform.laplaceTransform`, and
`LaplaceTransform.realLaplaceTransform`:
- Bochner integrability predicate `ComplexLaplaceIntegrable` and transform
  `complexLaplaceTransform` with unfolding, congruence, linearity, abscissa monotonicity, and
  carrier equivalence lemmas (`complexLaplaceTransform_eq_oneSidedLaplace`,
  `complexLaplaceTransform_ofReal_eq_laplaceTransform`).
- Exponential-order and bounded-function integrability criteria
  (`complexLaplaceIntegrable_of_norm_le_exp`, `complexLaplaceIntegrable_of_bdd`,
  `complexLaplaceIntegrable_of_continuousOn_exp`).
- Improper integration-by-parts derivative rules up to order three on $[0, \infty)$
  (`complexLaplaceTransform_deriv_of_integrable`, `complexLaplaceTransform_deriv`,
  `complexLaplaceTransform_deriv_two`, `complexLaplaceTransform_deriv_three`).
- Closed-form transforms for complex exponentials, constants, trigonometric modes, and
  phase-shifted trigonometric modes (`complexLaplaceTransform_cexp`,
  `complexLaplaceTransform_const`, `complexLaplaceTransform_cos`, `complexLaplaceTransform_sin`,
  `complexLaplaceTransform_cos_sub`, `complexLaplaceTransform_sin_sub`).
- Uniqueness bridge to Lerch's theorem on $[0, \infty)$ (`eqOn_of_complexLaplaceTransform_eq`),
  together with concrete evaluation and abscissa-boundary sharpness witnesses
  (`complexLaplaceTransform_cos_one_witness`, `complexLaplaceIntegrable_const_iff`,
  `not_complexLaplaceIntegrable_const_zero`).

## Main declarations

- `MeasureTheory.ComplexLaplaceIntegrable`, `MeasureTheory.complexLaplaceTransform`,
  `MeasureTheory.complexLaplaceTransform_eq_oneSidedLaplace`,
  `MeasureTheory.complexLaplaceTransform_ofReal_eq_laplaceTransform`,
  `MeasureTheory.complexLaplaceTransform_ofReal_eq_realLaplaceTransform`
- `MeasureTheory.ComplexLaplaceIntegrable.add`, `MeasureTheory.ComplexLaplaceIntegrable.sub`,
  `MeasureTheory.ComplexLaplaceIntegrable.const_mul`, `MeasureTheory.complexLaplaceTransform_add`,
  `MeasureTheory.complexLaplaceTransform_sub`, `MeasureTheory.complexLaplaceTransform_const_mul`
- `MeasureTheory.complexLaplaceIntegrable_of_norm_le_exp`,
  `MeasureTheory.complexLaplaceIntegrable_of_bdd`
- `MeasureTheory.complexLaplaceTransform_deriv`, `MeasureTheory.complexLaplaceTransform_deriv_two`,
  `MeasureTheory.complexLaplaceTransform_deriv_three`
- `MeasureTheory.complexLaplaceTransform_cexp`,
  `MeasureTheory.complexLaplaceTransform_const`, `MeasureTheory.complexLaplaceTransform_cos`,
  `MeasureTheory.complexLaplaceTransform_sin`, `MeasureTheory.complexLaplaceTransform_cos_sub`,
  `MeasureTheory.complexLaplaceTransform_sin_sub`
- `MeasureTheory.eqOn_of_complexLaplaceTransform_eq`
- `MeasureTheory.complexLaplaceTransform_cos_one_witness`,
  `MeasureTheory.not_complexLaplaceIntegrable_const_zero`
-/

@[expose] public section

namespace MeasureTheory

open Filter Set
open scoped Topology

section DefinitionsAndLinearity

/-- Integrability predicate for the unilateral complex Laplace transform:
$t \mapsto \mathrm{e}^{-s t} f(t)$ is Bochner integrable on $(0, \infty)$. -/
def ComplexLaplaceIntegrable (f : ℝ → ℂ) (s : ℂ) : Prop :=
  IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) * f t) (Set.Ioi (0 : ℝ))

/-- Unfolding lemma for `ComplexLaplaceIntegrable`. -/
lemma complexLaplaceIntegrable_def (f : ℝ → ℂ) (s : ℂ) :
    ComplexLaplaceIntegrable f s =
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) * f t) (Set.Ioi (0 : ℝ)) :=
  rfl

/-- Definitional characterization of `ComplexLaplaceIntegrable`. -/
@[simp, grind =]
lemma complexLaplaceIntegrable_iff (f : ℝ → ℂ) (s : ℂ) :
    ComplexLaplaceIntegrable f s ↔
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) * f t) (Set.Ioi (0 : ℝ)) :=
  Iff.rfl

/-- The unilateral complex Laplace transform
$\mathcal{L}(f)(s) = \int_0^\infty \mathrm{e}^{-s t} f(t)\,\mathrm{d}t$. -/
noncomputable def complexLaplaceTransform (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  PaleyWiener.oneSidedLaplace f s

/-- Function-level unfolding lemma for `complexLaplaceTransform`. -/
lemma complexLaplaceTransform_def (f : ℝ → ℂ) :
    complexLaplaceTransform f =
      fun s ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(s * (t : ℂ))) * f t := by
  ext s
  simp only [complexLaplaceTransform, PaleyWiener.oneSidedLaplace_def, neg_mul]

/-- Pointwise evaluation of `complexLaplaceTransform` as a set integral on $(0, \infty)$. -/
@[simp, grind =]
lemma complexLaplaceTransform_apply (f : ℝ → ℂ) (s : ℂ) :
    complexLaplaceTransform f s =
      ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-(s * (t : ℂ))) * f t := by
  simp only [complexLaplaceTransform, PaleyWiener.oneSidedLaplace_def, neg_mul]

/-- Bridge identifying `MeasureTheory.complexLaplaceTransform` directly with
`PaleyWiener.oneSidedLaplace`. -/
theorem complexLaplaceTransform_eq_oneSidedLaplace (f : ℝ → ℂ) (s : ℂ) :
    complexLaplaceTransform f s = PaleyWiener.oneSidedLaplace f s := rfl

/-- Bridge identifying `MeasureTheory.complexLaplaceTransform` on real-valued functions with
`LaplaceTransform.laplaceTransform`. -/
theorem complexLaplaceTransform_ofReal_eq_laplaceTransform (f : ℝ → ℝ) (s : ℂ) :
    complexLaplaceTransform (fun t : ℝ ↦ (f t : ℂ)) s = LaplaceTransform.laplaceTransform f s := by
  simp only [complexLaplaceTransform_apply, LaplaceTransform.laplaceTransform_def, neg_mul]

/-- Bridge identifying `MeasureTheory.complexLaplaceTransform` at real frequency `σ` with the
coercion of `LaplaceTransform.realLaplaceTransform`. -/
theorem complexLaplaceTransform_ofReal_eq_realLaplaceTransform (f : ℝ → ℝ) (σ : ℝ) :
    complexLaplaceTransform (fun t : ℝ ↦ (f t : ℂ)) (σ : ℂ) =
      (LaplaceTransform.realLaplaceTransform f σ : ℂ) := by
  rw [complexLaplaceTransform_ofReal_eq_laplaceTransform, LaplaceTransform.laplaceTransform_ofReal]

/-- Invariance of `ComplexLaplaceIntegrable` under almost-everywhere equality on $(0, \infty)$. -/
lemma ComplexLaplaceIntegrable.congr_ae {f g : ℝ → ℂ} {s : ℂ}
    (hf : ComplexLaplaceIntegrable f s) (hfg : f =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g) :
    ComplexLaplaceIntegrable g s := by
  rw [complexLaplaceIntegrable_iff] at hf ⊢
  exact hf.congr (hfg.mono fun t ht ↦ by dsimp only; rw [ht])

/-- Congruence of `complexLaplaceTransform` under pointwise equality on $(0, \infty)$. -/
lemma complexLaplaceTransform_congr {f g : ℝ → ℂ} {s : ℂ} (hfg : Set.EqOn f g (Set.Ioi (0 : ℝ))) :
    complexLaplaceTransform f s = complexLaplaceTransform g s := by
  rw [complexLaplaceTransform_apply, complexLaplaceTransform_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hfg ht]

/-- The zero function is complex-Laplace integrable at every frequency $s \in \mathbb{C}$. -/
lemma complexLaplaceIntegrable_zero (s : ℂ) : ComplexLaplaceIntegrable 0 s := by
  simp [complexLaplaceIntegrable_iff]

/-- The complex Laplace transform of the zero function vanishes identically. -/
lemma complexLaplaceTransform_zero (s : ℂ) : complexLaplaceTransform 0 s = 0 := by
  simp [complexLaplaceTransform_apply]

/-- Addition preserves `ComplexLaplaceIntegrable`. -/
theorem ComplexLaplaceIntegrable.add {f g : ℝ → ℂ} {s : ℂ}
    (hf : ComplexLaplaceIntegrable f s) (hg : ComplexLaplaceIntegrable g s) :
    ComplexLaplaceIntegrable (fun t ↦ f t + g t) s := by
  rw [complexLaplaceIntegrable_iff] at hf hg ⊢
  exact (hf.add hg).congr_fun (fun t _ ↦ by dsimp; ring) measurableSet_Ioi

/-- Subtraction preserves `ComplexLaplaceIntegrable`. -/
theorem ComplexLaplaceIntegrable.sub {f g : ℝ → ℂ} {s : ℂ}
    (hf : ComplexLaplaceIntegrable f s) (hg : ComplexLaplaceIntegrable g s) :
    ComplexLaplaceIntegrable (fun t ↦ f t - g t) s := by
  rw [complexLaplaceIntegrable_iff] at hf hg ⊢
  exact (hf.sub hg).congr_fun (fun t _ ↦ by dsimp; ring) measurableSet_Ioi

/-- Negation preserves `ComplexLaplaceIntegrable`. -/
theorem ComplexLaplaceIntegrable.neg {f : ℝ → ℂ} {s : ℂ}
    (hf : ComplexLaplaceIntegrable f s) :
    ComplexLaplaceIntegrable (fun t ↦ -f t) s := by
  rw [complexLaplaceIntegrable_iff] at hf ⊢
  exact hf.neg.congr_fun (fun t _ ↦ by dsimp; ring) measurableSet_Ioi

/-- Left scalar multiplication preserves `ComplexLaplaceIntegrable`. -/
theorem ComplexLaplaceIntegrable.const_mul {f : ℝ → ℂ} {s : ℂ}
    (hf : ComplexLaplaceIntegrable f s) (c : ℂ) :
    ComplexLaplaceIntegrable (fun t ↦ c * f t) s := by
  rw [complexLaplaceIntegrable_iff] at hf ⊢
  exact IntegrableOn.congr_fun (hf.const_mul c) (fun t _ ↦ by ring) measurableSet_Ioi

/-- Additivity of `complexLaplaceTransform` for complex-Laplace integrable functions. -/
theorem complexLaplaceTransform_add {f g : ℝ → ℂ} {s : ℂ}
    (hf : ComplexLaplaceIntegrable f s) (hg : ComplexLaplaceIntegrable g s) :
    complexLaplaceTransform (fun t ↦ f t + g t) s =
      complexLaplaceTransform f s + complexLaplaceTransform g s := by
  rw [complexLaplaceIntegrable_iff] at hf hg
  rw [complexLaplaceTransform_apply, complexLaplaceTransform_apply, complexLaplaceTransform_apply,
    ← integral_add hf hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Subtractivity of `complexLaplaceTransform` for complex-Laplace integrable functions. -/
theorem complexLaplaceTransform_sub {f g : ℝ → ℂ} {s : ℂ}
    (hf : ComplexLaplaceIntegrable f s) (hg : ComplexLaplaceIntegrable g s) :
    complexLaplaceTransform (fun t ↦ f t - g t) s =
      complexLaplaceTransform f s - complexLaplaceTransform g s := by
  rw [complexLaplaceIntegrable_iff] at hf hg
  rw [complexLaplaceTransform_apply, complexLaplaceTransform_apply, complexLaplaceTransform_apply,
    ← integral_sub hf hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Negation commutes with `complexLaplaceTransform`. -/
theorem complexLaplaceTransform_neg (f : ℝ → ℂ) (s : ℂ) :
    complexLaplaceTransform (fun t ↦ -f t) s = -complexLaplaceTransform f s := by
  rw [complexLaplaceTransform_apply, complexLaplaceTransform_apply, ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Complex scalar homogeneity of `complexLaplaceTransform`. -/
theorem complexLaplaceTransform_const_mul (c : ℂ) (f : ℝ → ℂ) (s : ℂ) :
    complexLaplaceTransform (fun t ↦ c * f t) s = c * complexLaplaceTransform f s := by
  rw [complexLaplaceTransform_apply, complexLaplaceTransform_apply, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- Abscissa monotonicity of `ComplexLaplaceIntegrable`: integrability at $s_0$ implies
integrability at every $s$ with $\mathrm{Re}(s_0) \le \mathrm{Re}(s)$. -/
theorem ComplexLaplaceIntegrable.mono_re {f : ℝ → ℂ} {s₀ s : ℂ}
    (hf : ComplexLaplaceIntegrable f s₀) (hs : s₀.re ≤ s.re) :
    ComplexLaplaceIntegrable f s := by
  rw [complexLaplaceIntegrable_iff] at hf ⊢
  have h_meas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) * f t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have heq : (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) * f t) =
        fun t : ℝ ↦ Complex.exp (-((s - s₀) * (t : ℂ))) *
          (Complex.exp (-(s₀ * (t : ℂ))) * f t) := by
      ext t
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      ring
    rw [heq]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hf.aestronglyMeasurable
  refine hf.norm.mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hre : (-(s * (t : ℂ))).re ≤ (-(s₀ * (t : ℂ))).re := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hs (mem_Ioi.mp ht).le
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hre) (norm_nonneg (f t))

end DefinitionsAndLinearity

section ExponentialIntegrability

/-- Exponential-order integrability: if $f$ is strongly measurable on $(0, \infty)$ and
satisfies $\|f(t)\| \le C \mathrm{e}^{M t}$ for all $t \ge 0$, then $f$ is complex-Laplace
integrable at every $s \in \mathbb{C}$ with $M < \mathrm{Re}(s)$. -/
theorem complexLaplaceIntegrable_of_norm_le_exp {f : ℝ → ℂ} {s : ℂ} {C M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))))
    (hf_bound : ∀ t ≥ (0 : ℝ), ‖f t‖ ≤ C * Real.exp (M * t)) (hs : M < s.re) :
    ComplexLaplaceIntegrable f s := by
  rw [complexLaplaceIntegrable_iff]
  have hδ : 0 < s.re - M := sub_pos.mpr hs
  have h_meas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) * f t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hf_meas
  refine ((exp_neg_integrableOn_Ioi (0 : ℝ) hδ).const_mul (max C 0)).mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hre : (-(s * (t : ℂ))).re = -s.re * t := by
    simp [Complex.neg_re, Complex.mul_re]
  rw [norm_mul, Complex.norm_exp, hre]
  calc Real.exp (-s.re * t) * ‖f t‖
      ≤ Real.exp (-s.re * t) * (max C 0 * Real.exp (M * t)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact (hf_bound t ht_pos.le).trans
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
    _ = max C 0 * Real.exp (-(s.re - M) * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-- Bounded-function integrability: a bounded strongly measurable function on $(0, \infty)$ is
complex-Laplace integrable at every $s \in \mathbb{C}$ with $0 < \mathrm{Re}(s)$. -/
theorem complexLaplaceIntegrable_of_bdd {f : ℝ → ℂ} {s : ℂ} {C : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))))
    (hf_bound : ∀ t ≥ (0 : ℝ), ‖f t‖ ≤ C) (hs : 0 < s.re) :
    ComplexLaplaceIntegrable f s :=
  complexLaplaceIntegrable_of_norm_le_exp hf_meas
    (fun t ht ↦ by simpa using hf_bound t ht) hs

/-- Continuous functions on $[0, \infty)$ of exponential order $M$ are complex-Laplace integrable
for all $s \in \mathbb{C}$ with $M < \mathrm{Re}(s)$. -/
theorem complexLaplaceIntegrable_of_continuousOn_exp {f : ℝ → ℂ} {s : ℂ} {C M : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)))
    (hf_bound : ∀ t ≥ (0 : ℝ), ‖f t‖ ≤ C * Real.exp (M * t)) (hs : M < s.re) :
    ComplexLaplaceIntegrable f s :=
  complexLaplaceIntegrable_of_norm_le_exp
    ((hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    hf_bound hs

end ExponentialIntegrability

section DerivativeRules

/-- Improper integration by parts on $(0, \infty)$ for the complex Laplace transform without
extra growth bounds: if $f$ is right-continuous at $0$, differentiable on $(0, \infty)$ with
derivative $f'$, and both $f$ and $f'$ are complex-Laplace integrable at $s$, then
$\mathcal{L}(f')(s) = s\,\mathcal{L}(f)(s) - f(0)$. -/
theorem complexLaplaceTransform_deriv_of_integrable {f f' : ℝ → ℂ} {s : ℂ}
    (hf_cont : ContinuousWithinAt f (Set.Ici (0 : ℝ)) 0)
    (hf_deriv : ∀ t > (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : ComplexLaplaceIntegrable f s)
    (hf'_int : ComplexLaplaceIntegrable f' s) :
    complexLaplaceTransform f' s = s * complexLaplaceTransform f s - f 0 := by
  rw [complexLaplaceIntegrable_iff] at hf_int hf'_int
  let w : ℝ → ℂ := fun t ↦ Complex.exp (-(s * (t : ℂ))) * f t
  let w' : ℝ → ℂ := fun t ↦
    Complex.exp (-(s * (t : ℂ))) * f' t - s * (Complex.exp (-(s * (t : ℂ))) * f t)
  have hw_cont : ContinuousWithinAt w (Set.Ici (0 : ℝ)) 0 :=
    (Continuous.continuousWithinAt (by fun_prop)).mul hf_cont
  have hw_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt w (w' t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -(s * (r : ℂ))) (-s) t := by
      have hid : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) (1 : ℂ) t :=
        (hasDerivAt_id t).ofReal_comp
      exact (((hid.const_mul s).neg).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (-(s * (r : ℂ))))
        (Complex.exp (-(s * (t : ℂ))) * (-s)) t :=
      (Complex.hasDerivAt_exp _).comp t hlin
    have hprod := hexp.mul (hf_deriv t (mem_Ioi.mp ht))
    refine hprod.congr_deriv ?_
    dsimp only [w']
    ring
  have hw'_int : IntegrableOn w' (Set.Ioi (0 : ℝ)) :=
    hf'_int.sub (hf_int.const_mul s)
  have hw_tend : Tendsto w atTop (𝓝 0) := by
    let L : ℂ := w 1 + ∫ t in Set.Ioi (1 : ℝ), w' t
    have hw'_int1 : IntegrableOn w' (Set.Ioi (1 : ℝ)) :=
      hw'_int.mono_set (Ioi_subset_Ioi zero_le_one)
    have hlim_int := intervalIntegral_tendsto_integral_Ioi 1 hw'_int1 tendsto_id
    have hw_lim_L : Tendsto w atTop (𝓝 L) := by
      have hev : (fun T : ℝ ↦ w 1 + ∫ t in (1 : ℝ)..T, w' t) =ᶠ[atTop] w := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
        have hdiff_on : ∀ t ∈ Set.uIcc 1 T, HasDerivAt w (w' t) t := fun t ht ↦ by
          rw [Set.uIcc_of_le hT] at ht
          exact hw_deriv t (lt_of_lt_of_le zero_lt_one ht.1)
        have hint_T : IntervalIntegrable w' volume 1 T :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
            (hw'_int1.mono_set Ioc_subset_Ioi_self)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff_on hint_T, add_sub_cancel]
      exact (tendsto_const_nhds.add hlim_int).congr' hev
    have hL_zero : L = 0 := by
      by_contra hL
      have hpos : 0 < ‖L‖ / 2 := half_pos (norm_pos_iff.mpr hL)
      have hev_norm : ∀ᶠ t in atTop, ‖L‖ / 2 ≤ ‖w t‖ := by
        have hnhds := Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hL))
        filter_upwards [hw_lim_L.norm.eventually hnhds] with t ht
        exact ht.le
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hev_norm.and (eventually_gt_atTop (0 : ℝ)))
      have hw_norm : IntegrableOn (fun t ↦ ‖w t‖) (Set.Ioi (0 : ℝ)) := hf_int.norm
      have hw_T₀ : IntegrableOn (fun t ↦ ‖w t‖) (Set.Ioi T₀) :=
        hw_norm.mono_set (Ioi_subset_Ioi (hT₀ T₀ le_rfl).2.le)
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ ‖L‖ / 2) (Set.Ioi T₀) := by
        refine hw_T₀.mono' aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_pos hpos]
        exact (hT₀ t (mem_Ioi.mp ht).le).1
      rw [integrableOn_const_iff] at hconst_int
      rcases hconst_int with hzero | hfin
      · exact hpos.ne' (eNorm_eq_zero.mp hzero)
      · exact (by simp [Real.volume_Ioi] : ¬ volume (Set.Ioi T₀) < ⊤) hfin
    rwa [hL_zero] at hw_lim_L
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hw_cont hw_deriv hw'_int hw_tend
  have hw0 : w 0 = f 0 := by simp [w]
  rw [hw0, zero_sub] at hftc
  have hsplit : (∫ t in Set.Ioi (0 : ℝ), w' t) =
      complexLaplaceTransform f' s - s * complexLaplaceTransform f s := by
    rw [complexLaplaceTransform_apply, complexLaplaceTransform_apply,
      integral_sub hf'_int (hf_int.const_mul s), integral_const_mul]
  rw [hsplit] at hftc
  exact sub_eq_iff_eq_add'.mp hftc |>.trans (sub_eq_add_neg _ _).symm

/-- First-order Laplace derivative rule on $[0, \infty)$: under continuity on $[0, \infty)$,
differentiability on $(0, \infty)$, exponential bound $\|f(t)\| \le C \mathrm{e}^{M t}$ with
$M < \mathrm{Re}(s)$, and complex-Laplace integrability of $f'$ at $s$, we have
$\mathcal{L}(f')(s) = s\,\mathcal{L}(f)(s) - f(0)$. -/
theorem complexLaplaceTransform_deriv {f f' : ℝ → ℂ} {s : ℂ} {C M : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)))
    (hf_deriv : ∀ t > (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_bound : ∀ t ≥ (0 : ℝ), ‖f t‖ ≤ C * Real.exp (M * t)) (hs : M < s.re)
    (hf'_int : ComplexLaplaceIntegrable f' s) :
    complexLaplaceTransform f' s = s * complexLaplaceTransform f s - f 0 :=
  complexLaplaceTransform_deriv_of_integrable (hf_cont 0 (mem_Ici.mpr le_rfl)) hf_deriv
    (complexLaplaceIntegrable_of_continuousOn_exp hf_cont hf_bound hs) hf'_int

/-- Second-order Laplace derivative rule on $[0, \infty)$:
$\mathcal{L}(f'')(s) = s^2\,\mathcal{L}(f)(s) - s\,f(0) - f'(0)$. -/
theorem complexLaplaceTransform_deriv_two {f f' f'' : ℝ → ℂ} {s : ℂ} {C₀ M₀ C₁ M₁ : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)))
    (hf'_cont : ContinuousOn f' (Set.Ici (0 : ℝ)))
    (hf_deriv : ∀ t > (0 : ℝ), HasDerivAt f (f' t) t)
    (hf'_deriv : ∀ t > (0 : ℝ), HasDerivAt f' (f'' t) t)
    (hf_bound : ∀ t ≥ (0 : ℝ), ‖f t‖ ≤ C₀ * Real.exp (M₀ * t))
    (hf'_bound : ∀ t ≥ (0 : ℝ), ‖f' t‖ ≤ C₁ * Real.exp (M₁ * t))
    (hs₀ : M₀ < s.re) (hs₁ : M₁ < s.re)
    (hf''_int : ComplexLaplaceIntegrable f'' s) :
    complexLaplaceTransform f'' s =
      s ^ 2 * complexLaplaceTransform f s - s * f 0 - f' 0 := by
  have hf'_int : ComplexLaplaceIntegrable f' s :=
    complexLaplaceIntegrable_of_continuousOn_exp hf'_cont hf'_bound hs₁
  have h1 := complexLaplaceTransform_deriv hf_cont hf_deriv hf_bound hs₀ hf'_int
  have h2 := complexLaplaceTransform_deriv hf'_cont hf'_deriv hf'_bound hs₁ hf''_int
  rw [h2, h1]
  ring

/-- Third-order Laplace derivative rule on $[0, \infty)$:
$\mathcal{L}(f''')(s) = s^3\,\mathcal{L}(f)(s) - s^2\,f(0) - s\,f'(0) - f''(0)$. -/
theorem complexLaplaceTransform_deriv_three {f f' f'' f''' : ℝ → ℂ} {s : ℂ}
    {C₀ M₀ C₁ M₁ C₂ M₂ : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)))
    (hf'_cont : ContinuousOn f' (Set.Ici (0 : ℝ)))
    (hf''_cont : ContinuousOn f'' (Set.Ici (0 : ℝ)))
    (hf_deriv : ∀ t > (0 : ℝ), HasDerivAt f (f' t) t)
    (hf'_deriv : ∀ t > (0 : ℝ), HasDerivAt f' (f'' t) t)
    (hf''_deriv : ∀ t > (0 : ℝ), HasDerivAt f'' (f''' t) t)
    (hf_bound : ∀ t ≥ (0 : ℝ), ‖f t‖ ≤ C₀ * Real.exp (M₀ * t))
    (hf'_bound : ∀ t ≥ (0 : ℝ), ‖f' t‖ ≤ C₁ * Real.exp (M₁ * t))
    (hf''_bound : ∀ t ≥ (0 : ℝ), ‖f'' t‖ ≤ C₂ * Real.exp (M₂ * t))
    (hs₀ : M₀ < s.re) (hs₁ : M₁ < s.re) (hs₂ : M₂ < s.re)
    (hf'''_int : ComplexLaplaceIntegrable f''' s) :
    complexLaplaceTransform f''' s =
      s ^ 3 * complexLaplaceTransform f s - s ^ 2 * f 0 - s * f' 0 - f'' 0 := by
  have hf''_int : ComplexLaplaceIntegrable f'' s :=
    complexLaplaceIntegrable_of_continuousOn_exp hf''_cont hf''_bound hs₂
  have h12 := complexLaplaceTransform_deriv_two hf_cont hf'_cont hf_deriv hf'_deriv
    hf_bound hf'_bound hs₀ hs₁ hf''_int
  have h3 := complexLaplaceTransform_deriv hf''_cont hf''_deriv hf''_bound hs₂ hf'''_int
  rw [h3, h12]
  ring

end DerivativeRules

section ClosedForms

/-- Non-vanishing of $s^2 + \omega^2$ on the open right half-plane $\mathrm{Re}(s) > 0$ for any
real frequency $\omega \in \mathbb{R}$. -/
private theorem add_sq_ofReal_ne_zero {s : ℂ} (hs : 0 < s.re) (ω : ℝ) :
    s ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := by
  have hfac : s ^ 2 + (ω : ℂ) ^ 2 = (s - (ω : ℂ) * Complex.I) * (s + (ω : ℂ) * Complex.I) := by
    calc s ^ 2 + (ω : ℂ) ^ 2 = s ^ 2 - ((ω : ℂ) * Complex.I) ^ 2 := by
          rw [mul_pow, Complex.I_sq]; ring
      _ = (s - (ω : ℂ) * Complex.I) * (s + (ω : ℂ) * Complex.I) := by ring
  have hminus : s - (ω : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.zero_re] at hre
    linarith
  have hplus : s + (ω : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, zero_mul, sub_zero, Complex.zero_re] at hre
    linarith
  rw [hfac]
  exact mul_ne_zero hminus hplus

/-- The complex exponential $t \mapsto \mathrm{e}^{a t}$ is complex-Laplace integrable whenever
$\mathrm{Re}(a) < \mathrm{Re}(s)$. -/
theorem complexLaplaceIntegrable_cexp (a : ℂ) {s : ℂ} (hs : a.re < s.re) :
    ComplexLaplaceIntegrable (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) s := by
  refine complexLaplaceIntegrable_of_continuousOn_exp (by fun_prop) (C := 1) (M := a.re)
    (fun t _ ↦ ?_) hs
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, one_mul]

/-- Complex exponential transform: $\mathcal{L}(t \mapsto \mathrm{e}^{a t})(s) = (s - a)^{-1}$
for $\mathrm{Re}(a) < \mathrm{Re}(s)$. -/
theorem complexLaplaceTransform_cexp (a : ℂ) {s : ℂ} (hs : a.re < s.re) :
    complexLaplaceTransform (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) s = (s - a)⁻¹ := by
  rw [complexLaplaceTransform_apply]
  have heq :
      (fun t : ℝ ↦ Complex.exp (-(s * (t : ℂ))) * Complex.exp (a * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp ((-(s - a)) * (t : ℂ)) := by
    ext t
    rw [← Complex.exp_add]
    congr 1
    ring
  have hre : (-(s - a)).re < 0 := by
    rw [Complex.neg_re, Complex.sub_re]
    linarith
  have hsa : s - a ≠ 0 := fun h ↦ by
    have hre' : (s - a).re = 0 := by rw [h, Complex.zero_re]
    rw [Complex.neg_re] at hre
    linarith
  rw [heq, integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp [hsa]

/-- Constant-function transform:
$\mathcal{L}(c)(s) = c / s$ for $\mathrm{Re}(s) > 0$. -/
theorem complexLaplaceTransform_const (c : ℂ) {s : ℂ} (hs : 0 < s.re) :
    complexLaplaceTransform (fun _ : ℝ ↦ c) s = c / s := by
  have heq : (fun _ : ℝ ↦ c) = fun t : ℝ ↦ c * Complex.exp ((0 : ℂ) * (t : ℂ)) := by
    ext t
    simp
  rw [heq, complexLaplaceTransform_const_mul, complexLaplaceTransform_cexp 0 (by simpa using hs),
    sub_zero, div_eq_mul_inv]

/-- Cosine transform:
$\mathcal{L}(\cos(\omega \cdot))(s) = \frac{s}{s^2 + \omega^2}$ for $\omega \in \mathbb{R}$ and
$\mathrm{Re}(s) > 0$. -/
theorem complexLaplaceTransform_cos (ω : ℝ) {s : ℂ} (hs : 0 < s.re) :
    complexLaplaceTransform (fun t : ℝ ↦ (Real.cos (ω * t) : ℂ)) s =
      s / (s ^ 2 + (ω : ℂ) ^ 2) := by
  let a : ℂ := Complex.I * (ω : ℂ)
  have ha_re : a.re < s.re := by simpa [a] using hs
  have hna_re : (-a).re < s.re := by simpa [a] using hs
  have hint1 := complexLaplaceIntegrable_cexp a ha_re
  have hint2 := complexLaplaceIntegrable_cexp (-a) hna_re
  have heuler : (fun t : ℝ ↦ (Real.cos (ω * t) : ℂ)) =
      fun t : ℝ ↦ (1 / 2 : ℂ) * (Complex.exp (a * (t : ℂ)) + Complex.exp ((-a) * (t : ℂ))) := by
    ext t
    rw [Complex.ofReal_cos, Complex.cos]
    have he1 : a * (t : ℂ) = (ω : ℂ) * (t : ℂ) * Complex.I := by dsimp [a]; ring
    have he2 : (-a) * (t : ℂ) = -((ω : ℂ) * (t : ℂ) * Complex.I) := by dsimp [a]; ring
    rw [he1, he2, Complex.ofReal_mul, neg_mul]
    ring
  rw [heuler, complexLaplaceTransform_const_mul, complexLaplaceTransform_add hint1 hint2,
    complexLaplaceTransform_cexp a ha_re, complexLaplaceTransform_cexp (-a) hna_re]
  have ha_re0 : a.re = 0 := by simp [a]
  have h1 : s - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hre := congrArg Complex.re h
    rw [hre, ha_re0] at hs
    exact lt_irrefl 0 hs
  have h2 : s - (-a) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hre := congrArg Complex.re h
    rw [hre, Complex.neg_re, ha_re0, neg_zero] at hs
    exact lt_irrefl 0 hs
  have hden := add_sq_ofReal_ne_zero hs ω
  have ha2 : a ^ 2 = -((ω : ℂ) ^ 2) := by
    dsimp [a]
    rw [mul_pow, Complex.I_sq]
    ring
  field_simp [h1, h2, hden]
  linear_combination 2 * s * ha2

/-- Sine transform:
$\mathcal{L}(\sin(\omega \cdot))(s) = \frac{\omega}{s^2 + \omega^2}$ for $\omega \in \mathbb{R}$
and $\mathrm{Re}(s) > 0$. -/
theorem complexLaplaceTransform_sin (ω : ℝ) {s : ℂ} (hs : 0 < s.re) :
    complexLaplaceTransform (fun t : ℝ ↦ (Real.sin (ω * t) : ℂ)) s =
      (ω : ℂ) / (s ^ 2 + (ω : ℂ) ^ 2) := by
  let a : ℂ := Complex.I * (ω : ℂ)
  have ha_re : a.re < s.re := by simpa [a] using hs
  have hna_re : (-a).re < s.re := by simpa [a] using hs
  have hint1 := complexLaplaceIntegrable_cexp a ha_re
  have hint2 := complexLaplaceIntegrable_cexp (-a) hna_re
  have heuler : (fun t : ℝ ↦ (Real.sin (ω * t) : ℂ)) =
      fun t : ℝ ↦
        (1 / (2 * Complex.I) : ℂ) * (Complex.exp (a * (t : ℂ)) - Complex.exp ((-a) * (t : ℂ))) := by
    ext t
    rw [Complex.ofReal_sin, Complex.sin]
    have he1 : a * (t : ℂ) = (ω : ℂ) * (t : ℂ) * Complex.I := by dsimp [a]; ring
    have he2 : (-a) * (t : ℂ) = -((ω : ℂ) * (t : ℂ) * Complex.I) := by dsimp [a]; ring
    rw [he1, he2, Complex.ofReal_mul]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    rw [Complex.I_sq]
    ring
  rw [heuler, complexLaplaceTransform_const_mul, complexLaplaceTransform_sub hint1 hint2,
    complexLaplaceTransform_cexp a ha_re, complexLaplaceTransform_cexp (-a) hna_re]
  have ha_re0 : a.re = 0 := by simp [a]
  have h1 : s - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hre := congrArg Complex.re h
    rw [hre, ha_re0] at hs
    exact lt_irrefl 0 hs
  have h2 : s - (-a) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hre := congrArg Complex.re h
    rw [hre, Complex.neg_re, ha_re0, neg_zero] at hs
    exact lt_irrefl 0 hs
  have hden := add_sq_ofReal_ne_zero hs ω
  have ha_eq : a = Complex.I * (ω : ℂ) := rfl
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp [h1, h2, hden, hI]
  rw [ha_eq]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc (s - -(Complex.I * (ω : ℂ)) - (s - Complex.I * (ω : ℂ))) * (s ^ 2 + (ω : ℂ) ^ 2)
      = 2 * Complex.I * (ω : ℂ) * (s ^ 2 + (ω : ℂ) ^ 2) := by ring
    _ = 2 * Complex.I * (ω : ℂ) * (s ^ 2 - (Complex.I * (ω : ℂ)) ^ 2) := by
        rw [mul_pow, hI2]; ring
    _ = 2 * Complex.I * (s - Complex.I * (ω : ℂ)) * (s - -(Complex.I * (ω : ℂ))) * (ω : ℂ) := by
        ring

/-- Phase-shifted cosine transform:
$\mathcal{L}(t \mapsto \cos(\alpha_0 - k t))(s) =
\frac{s \cos \alpha_0 + k \sin \alpha_0}{s^2 + k^2}$ for $\alpha_0, k \in \mathbb{R}$ and
$\mathrm{Re}(s) > 0$. -/
theorem complexLaplaceTransform_cos_sub (α₀ k : ℝ) {s : ℂ} (hs : 0 < s.re) :
    complexLaplaceTransform (fun t : ℝ ↦ (Real.cos (α₀ - k * t) : ℂ)) s =
      (s * (Real.cos α₀ : ℂ) + (k : ℂ) * (Real.sin α₀ : ℂ)) / (s ^ 2 + (k : ℂ) ^ 2) := by
  have hint_cos : ComplexLaplaceIntegrable (fun t : ℝ ↦ (Real.cos (k * t) : ℂ)) s :=
    complexLaplaceIntegrable_of_bdd (Continuous.aestronglyMeasurable (by fun_prop))
      (fun t _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one (k * t))
      hs
  have hint_sin : ComplexLaplaceIntegrable (fun t : ℝ ↦ (Real.sin (k * t) : ℂ)) s :=
    complexLaplaceIntegrable_of_bdd (Continuous.aestronglyMeasurable (by fun_prop))
      (fun t _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_sin_le_one (k * t))
      hs
  have hexp : (fun t : ℝ ↦ (Real.cos (α₀ - k * t) : ℂ)) =
      fun t : ℝ ↦
        (Real.cos α₀ : ℂ) * (Real.cos (k * t) : ℂ) +
          (Real.sin α₀ : ℂ) * (Real.sin (k * t) : ℂ) := by
    ext t
    rw [Real.cos_sub]
    push_cast
    rfl
  rw [hexp, complexLaplaceTransform_add (hint_cos.const_mul _) (hint_sin.const_mul _),
    complexLaplaceTransform_const_mul, complexLaplaceTransform_const_mul,
    complexLaplaceTransform_cos k hs, complexLaplaceTransform_sin k hs]
  have hden := add_sq_ofReal_ne_zero hs k
  field_simp [hden]

/-- Phase-shifted sine transform:
$\mathcal{L}(t \mapsto \sin(\alpha_0 - k t))(s) =
\frac{s \sin \alpha_0 - k \cos \alpha_0}{s^2 + k^2}$ for $\alpha_0, k \in \mathbb{R}$ and
$\mathrm{Re}(s) > 0$. -/
theorem complexLaplaceTransform_sin_sub (α₀ k : ℝ) {s : ℂ} (hs : 0 < s.re) :
    complexLaplaceTransform (fun t : ℝ ↦ (Real.sin (α₀ - k * t) : ℂ)) s =
      (s * (Real.sin α₀ : ℂ) - (k : ℂ) * (Real.cos α₀ : ℂ)) / (s ^ 2 + (k : ℂ) ^ 2) := by
  have hint_cos : ComplexLaplaceIntegrable (fun t : ℝ ↦ (Real.cos (k * t) : ℂ)) s :=
    complexLaplaceIntegrable_of_bdd (Continuous.aestronglyMeasurable (by fun_prop))
      (fun t _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one (k * t))
      hs
  have hint_sin : ComplexLaplaceIntegrable (fun t : ℝ ↦ (Real.sin (k * t) : ℂ)) s :=
    complexLaplaceIntegrable_of_bdd (Continuous.aestronglyMeasurable (by fun_prop))
      (fun t _ ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_sin_le_one (k * t))
      hs
  have hexp : (fun t : ℝ ↦ (Real.sin (α₀ - k * t) : ℂ)) =
      fun t : ℝ ↦
        (Real.sin α₀ : ℂ) * (Real.cos (k * t) : ℂ) -
          (Real.cos α₀ : ℂ) * (Real.sin (k * t) : ℂ) := by
    ext t
    rw [Real.sin_sub]
    push_cast
    rfl
  rw [hexp, complexLaplaceTransform_sub (hint_cos.const_mul _) (hint_sin.const_mul _),
    complexLaplaceTransform_const_mul, complexLaplaceTransform_const_mul,
    complexLaplaceTransform_cos k hs, complexLaplaceTransform_sin k hs]
  have hden := add_sq_ofReal_ne_zero hs k
  field_simp [hden]

end ClosedForms

section UniquenessAndWitnesses

/-- At a real frequency $\sigma \in \mathbb{R}$, `complexLaplaceTransform` of a coerced real-valued
function equals the coerced real Laplace integral on $(0, \infty)$. -/
theorem complexLaplaceTransform_ofReal (f : ℝ → ℝ) (σ : ℝ) :
    complexLaplaceTransform (fun t : ℝ ↦ (f t : ℂ)) (σ : ℂ) =
      ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-(σ * t)) * f t : ℝ) : ℂ) := by
  rw [complexLaplaceTransform_apply, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    push_cast
    rfl

private lemma integrableOn_real_exp_neg_mul_of_abs_le {f : ℝ → ℝ} {C M σ : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)))
    (hf_bound : ∀ t ≥ (0 : ℝ), |f t| ≤ C * Real.exp (M * t)) (hσ : M < σ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(σ * t)) * f t) (Set.Ioi (0 : ℝ)) := by
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have h_meas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-(σ * t)) * f t)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hf_meas
  refine ((exp_neg_integrableOn_Ioi (0 : ℝ) (sub_pos.mpr hσ)).const_mul (max C 0)).mono' h_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(σ * t)) * |f t|
      ≤ Real.exp (-(σ * t)) * (max C 0 * Real.exp (M * t)) :=
        mul_le_mul_of_nonneg_left
          ((hf_bound t (mem_Ioi.mp ht).le).trans
            (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le))
          (Real.exp_pos _).le
    _ = max C 0 * Real.exp (-(σ - M) * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-- Uniqueness of the complex Laplace transform on $[0, \infty)$ for continuous exponentially
bounded real functions: if $f, g \colon \mathbb{R} \to \mathbb{R}$ are continuous on $[0, \infty)$
and exponentially bounded, and their complex Laplace transforms agree on a right half-plane
$\mathrm{Re}(s) > s_0$, then $f(t) = g(t)$ for all $t \ge 0$. -/
theorem eqOn_of_complexLaplaceTransform_eq {f g : ℝ → ℝ} {C₁ M₁ C₂ M₂ s₀ : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)))
    (hg_cont : ContinuousOn g (Set.Ici (0 : ℝ)))
    (hf_bound : ∀ t ≥ (0 : ℝ), |f t| ≤ C₁ * Real.exp (M₁ * t))
    (hg_bound : ∀ t ≥ (0 : ℝ), |g t| ≤ C₂ * Real.exp (M₂ * t))
    (hlap : ∀ s : ℂ, s₀ < s.re →
      complexLaplaceTransform (fun t : ℝ ↦ (f t : ℂ)) s =
        complexLaplaceTransform (fun t : ℝ ↦ (g t : ℂ)) s) :
    Set.EqOn f g (Set.Ici (0 : ℝ)) := by
  let σ₀ : ℝ := max (max M₁ M₂ + 1) (s₀ + 1)
  have hσ₀_M₁ : M₁ < σ₀ := by
    have : M₁ ≤ max M₁ M₂ := le_max_left M₁ M₂
    have : max M₁ M₂ + 1 ≤ σ₀ := le_max_left _ _
    linarith
  have hσ₀_M₂ : M₂ < σ₀ := by
    have : M₂ ≤ max M₁ M₂ := le_max_right M₁ M₂
    have : max M₁ M₂ + 1 ≤ σ₀ := le_max_left _ _
    linarith
  have hσ₀_s₀ : s₀ < σ₀ := by
    have : s₀ + 1 ≤ σ₀ := le_max_right _ _
    linarith
  have hf_int := integrableOn_real_exp_neg_mul_of_abs_le hf_cont hf_bound hσ₀_M₁
  have hg_int := integrableOn_real_exp_neg_mul_of_abs_le hg_cont hg_bound hσ₀_M₂
  have hlap_real : ∀ σ ≥ σ₀,
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(σ * t)) * f t) =
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(σ * t)) * g t := by
    intro σ hσ
    have hgt : s₀ < (σ : ℂ).re := by
      rw [Complex.ofReal_re]
      exact lt_of_lt_of_le hσ₀_s₀ hσ
    have hc := hlap (σ : ℂ) hgt
    rw [complexLaplaceTransform_ofReal, complexLaplaceTransform_ofReal] at hc
    exact Complex.ofReal_injective hc
  have h_ioi : Set.EqOn f g (Set.Ioi (0 : ℝ)) :=
    eq_of_laplace_eq_of_continuousOn
      (hf_cont.mono Ioi_subset_Ici_self) (hg_cont.mono Ioi_subset_Ici_self)
      hf_int hg_int hlap_real
  intro t ht
  rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
  · have hf_lim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hf_cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hg_lim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) :=
      (hg_cont 0 (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hev : f =ᶠ[𝓝[>] (0 : ℝ)] g :=
      eventually_nhdsWithin_of_forall fun u hu ↦ h_ioi hu
    exact tendsto_nhds_unique_of_eventuallyEq hf_lim hg_lim hev
  · exact h_ioi ht_pos

/-- Concrete witness evaluating $\mathcal{L}(\cos)(2) = 2 / 5$. -/
theorem complexLaplaceTransform_cos_one_witness :
    complexLaplaceTransform (fun t : ℝ ↦ (Real.cos t : ℂ)) (2 : ℂ) = (2 / 5 : ℂ) := by
  have h := complexLaplaceTransform_cos (1 : ℝ) (s := (2 : ℂ)) (by norm_num)
  have hcos : (fun t : ℝ ↦ (Real.cos t : ℂ)) = fun t : ℝ ↦ (Real.cos (1 * t) : ℂ) := by
    ext t
    rw [one_mul]
  rw [hcos, h]
  norm_num

/-- Exact abscissa characterization for nonzero constants: $c \neq 0$ is complex-Laplace
integrable at $s$ if and only if $\mathrm{Re}(s) > 0$. -/
theorem complexLaplaceIntegrable_const_iff {c : ℂ} (hc : c ≠ 0) (s : ℂ) :
    ComplexLaplaceIntegrable (fun _ : ℝ ↦ c) s ↔ 0 < s.re := by
  constructor
  · intro hint
    rw [complexLaplaceIntegrable_iff] at hint
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-s.re * t)) (Set.Ioi (0 : ℝ)) := by
      have hscaled : IntegrableOn (fun t : ℝ ↦ ‖c‖⁻¹ * ‖Complex.exp (-(s * (t : ℂ))) * c‖)
          (Set.Ioi (0 : ℝ)) := hint.norm.const_mul ‖c‖⁻¹
      refine hscaled.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
      have hre : (-(s * (t : ℂ))).re = -s.re * t := by
        simp [Complex.neg_re, Complex.mul_re]
      dsimp only
      rw [norm_mul, Complex.norm_exp, hre]
      field_simp [hc_pos.ne']
    have hlt := (TauCeti.integrableOn_exp_mul_Ioi_iff (a := -s.re) (c := 0)).mp hexp
    linarith
  · intro hs
    exact complexLaplaceIntegrable_of_bdd aestronglyMeasurable_const
      (C := ‖c‖) (fun _ _ ↦ le_rfl) hs

/-- Boundary sharpness counterexample: the nonzero constant $1$ fails to be complex-Laplace
integrable at $s = 0$. -/
theorem not_complexLaplaceIntegrable_const_zero :
    ¬ ComplexLaplaceIntegrable (fun _ : ℝ ↦ (1 : ℂ)) (0 : ℂ) := by
  rw [complexLaplaceIntegrable_const_iff one_ne_zero (0 : ℂ)]
  simp

end UniquenessAndWitnesses

end MeasureTheory
