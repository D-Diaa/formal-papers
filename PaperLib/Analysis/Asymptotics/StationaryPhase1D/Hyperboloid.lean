module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Defs.Filter

import PaperLib.Analysis.Asymptotics.StationaryPhase1D.NonStationaryIBP
import PaperLib.Analysis.Asymptotics.StationaryPhase1D.StationaryPhase
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Relativistic Hyperboloid Stationary Phase and Sharpness Witnesses

This module specializes the one-dimensional stationary phase and non-stationary integration-by-parts
machinery to the relativistic Klein–Gordon / Dirac hyperboloid phase
$\Psi_a(q) = \sqrt{1 + q^2} + a q$ ($a \in \mathbb{R}$):

* Smoothness $\Psi_a \in C^\infty(\mathbb{R})$, explicit derivatives
  $\Psi_a'(q) = q / \sqrt{1 + q^2} + a$ and $\Psi_a''(q) = ((1 + q^2)\sqrt{1 + q^2})^{-1} > 0$,
  and for $|a| < 1$ the unique stationary momentum $q_*(a) = -a / \sqrt{1 - a^2}$ with
  $\Psi_a(q_*(a)) = \sqrt{1 - a^2}$ and $\Psi_a''(q_*(a)) = (1 - a^2)\sqrt{1 - a^2}$.
* Subluminal ($|a| < 1$) leading-order dispersive stationary phase asymptotics both for Bochner
  integrable amplitudes ($g, g' \in L^1(\mathbb{R})$) and for conditionally convergent symmetric
  improper integrals ($\lim_{q \to \pm\infty} g(q) = 0$, $g' \in L^1(\mathbb{R})$).
* Concrete Lorentzian ($g_0(q) = (1 + q^2)^{-1}$) and odd rational ($g_1(q) = q / (1 + q^2)$)
  positive witnesses in the subluminal regime $|a| < 1$, contrasted with superluminal ($|a| > 1$)
  $\mathcal{O}(\lambda^{-1})$ rapid decay and $o(\lambda^{-1 / 2})$ vanishing.

## Main declarations

* `Asymptotics.hyperboloidPhase`, `Asymptotics.hyperboloidPhase_def`,
  `Asymptotics.hyperboloidPhase_apply`
* `Asymptotics.hyperboloidStationaryPt`, `Asymptotics.hyperboloidStationaryPt_def`,
  `Asymptotics.hyperboloidStationaryPt_zero`
* `Asymptotics.contDiff_hyperboloidPhase`, `Asymptotics.deriv_hyperboloidPhase`,
  `Asymptotics.deriv_deriv_hyperboloidPhase`, `Asymptotics.deriv_deriv_hyperboloidPhase_pos`
* `Asymptotics.deriv_hyperboloidPhase_stationaryPt`,
  `Asymptotics.deriv_hyperboloidPhase_eq_zero_iff`,
  `Asymptotics.hyperboloidPhase_stationaryPt`,
  `Asymptotics.deriv_deriv_hyperboloidPhase_stationaryPt`
* `Asymptotics.tendsto_stationaryPhase1D_hyperboloidPhase`
* `Asymptotics.tendsto_stationaryPhase1D_hyperboloidPhase_improper`
* `Asymptotics.tendsto_stationaryPhase1D_hyperboloidPhase_zero_lorentzian`
* `Asymptotics.tendsto_stationaryPhase1D_hyperboloidPhase_improper_odd_rational`
* `Asymptotics.isBigO_integral_hyperboloidPhase_lorentzian_of_one_lt_abs`
* `Asymptotics.tendsto_sqrt_mul_integral_hyperboloidPhase_lorentzian_zero_of_one_lt_abs`
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Asymptotics

/-! ### Definition and Regularity of the Relativistic Hyperboloid Phase -/

/-- Relativistic hyperboloid phase $\Psi_a(q) = \sqrt{1 + q^2} + a q$ for velocity parameter
$a \in \mathbb{R}$ and momentum $q \in \mathbb{R}$. -/
def hyperboloidPhase (a q : ℝ) : ℝ :=
  √(1 + q ^ 2) + a * q

/-- Defining equation for `Asymptotics.hyperboloidPhase` as a function of momentum. -/
theorem hyperboloidPhase_def (a : ℝ) :
    hyperboloidPhase a = fun q ↦ √(1 + q ^ 2) + a * q := by rfl

/-- Pointwise evaluation of `Asymptotics.hyperboloidPhase`. -/
@[simp, grind =]
theorem hyperboloidPhase_apply (a q : ℝ) :
    hyperboloidPhase a q = √(1 + q ^ 2) + a * q := by rfl

/-- Evaluation of `Asymptotics.hyperboloidPhase` at $q = 0$. -/
theorem hyperboloidPhase_zero_right (a : ℝ) :
    hyperboloidPhase a 0 = 1 := by
  simp

/-- Evaluation of `Asymptotics.hyperboloidPhase` at velocity $a = 0$. -/
theorem hyperboloidPhase_zero_left (q : ℝ) :
    hyperboloidPhase 0 q = √(1 + q ^ 2) := by
  simp

/-- Subluminal stationary momentum $q_*(a) = -a / \sqrt{1 - a^2}$ associated to
`Asymptotics.hyperboloidPhase`. -/
def hyperboloidStationaryPt (a : ℝ) : ℝ :=
  -a / √(1 - a ^ 2)

/-- Defining formula for `Asymptotics.hyperboloidStationaryPt`. -/
theorem hyperboloidStationaryPt_def (a : ℝ) :
    hyperboloidStationaryPt a = -a / √(1 - a ^ 2) := by rfl

/-- At zero velocity $a = 0$, the stationary momentum vanishes. -/
@[simp, grind =]
theorem hyperboloidStationaryPt_zero :
    hyperboloidStationaryPt 0 = 0 := by
  simp [hyperboloidStationaryPt_def]

/-- For every $a \in \mathbb{R}$ and smoothness order $n$, `hyperboloidPhase a` is $C^n$ on `ℝ`. -/
@[fun_prop]
theorem contDiff_hyperboloidPhase {n : WithTop ℕ∞} (a : ℝ) :
    ContDiff ℝ n (hyperboloidPhase a) := by
  rw [hyperboloidPhase_def]
  exact ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun q ↦ by positivity).add
    (contDiff_const.mul contDiff_id)

/-- Explicit `HasDerivAt` for `hyperboloidPhase a` at any $q \in \mathbb{R}$. -/
theorem hasDerivAt_hyperboloidPhase (a q : ℝ) :
    HasDerivAt (hyperboloidPhase a) (q / √(1 + q ^ 2) + a) q := by
  rw [hyperboloidPhase_def]
  have hsq : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * q) q := by
    simpa using (hasDerivAt_pow 2 q).const_add 1
  have hsqrt := hsq.sqrt (by positivity)
  have hlin : HasDerivAt (fun y : ℝ ↦ a * y) a q := by
    simpa using (hasDerivAt_id q).const_mul a
  refine (hsqrt.add hlin).congr_deriv ?_
  have hs : √(1 + q ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs]

/-- First derivative of `hyperboloidPhase a`: $\Psi_a'(q) = q / \sqrt{1 + q^2} + a$. -/
theorem deriv_hyperboloidPhase (a q : ℝ) :
    deriv (hyperboloidPhase a) q = q / √(1 + q ^ 2) + a :=
  (hasDerivAt_hyperboloidPhase a q).deriv

/-- Explicit `HasDerivAt` for `deriv (hyperboloidPhase a)` at any $q \in \mathbb{R}$. -/
theorem hasDerivAt_deriv_hyperboloidPhase (a q : ℝ) :
    HasDerivAt (deriv (hyperboloidPhase a)) (((1 + q ^ 2) * √(1 + q ^ 2))⁻¹) q := by
  rw [funext (deriv_hyperboloidPhase a)]
  have hsq : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * q) q := by
    simpa using (hasDerivAt_pow 2 q).const_add 1
  have hs_pos : 0 < √(1 + q ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt : HasDerivAt (fun y : ℝ ↦ √(1 + y ^ 2)) (q / √(1 + q ^ 2)) q := by
    refine (hsq.sqrt (by positivity)).congr_deriv ?_
    field_simp [hs_pos.ne']
  have hquot := ((hasDerivAt_id q).div hsqrt hs_pos.ne').add_const a
  refine hquot.congr_deriv ?_
  have hsq_s : √(1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
  have hpos1 : (1 + q ^ 2 : ℝ) ≠ 0 := by positivity
  dsimp only [id]
  rw [hsq_s, one_mul]
  field_simp [hs_pos.ne', hpos1]
  linear_combination hsq_s

/-- Second derivative of `hyperboloidPhase a`:
$\Psi_a''(q) = ((1 + q^2)\sqrt{1 + q^2})^{-1} = (1 + q^2)^{-3 / 2}$. -/
theorem deriv_deriv_hyperboloidPhase (a q : ℝ) :
    deriv (deriv (hyperboloidPhase a)) q = ((1 + q ^ 2) * √(1 + q ^ 2))⁻¹ :=
  (hasDerivAt_deriv_hyperboloidPhase a q).deriv

/-- Strict convexity: $\Psi_a''(q) > 0$ for all $a, q \in \mathbb{R}$. -/
theorem deriv_deriv_hyperboloidPhase_pos (a q : ℝ) :
    0 < deriv (deriv (hyperboloidPhase a)) q := by
  rw [deriv_deriv_hyperboloidPhase]
  positivity

/-! ### Subluminal Stationary Geometry ($|a| < 1$) -/

private lemma one_sub_sq_pos_of_abs_lt_one {a : ℝ} (ha : |a| < 1) :
    0 < 1 - a ^ 2 := by
  have hsq : a ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg a]
  linarith

private lemma one_add_hyperboloidStationaryPt_sq {a : ℝ} (ha : |a| < 1) :
    1 + (hyperboloidStationaryPt a) ^ 2 = (1 - a ^ 2)⁻¹ := by
  have hpos : 0 < 1 - a ^ 2 := one_sub_sq_pos_of_abs_lt_one ha
  rw [hyperboloidStationaryPt_def, div_pow, neg_sq, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

private lemma sqrt_one_add_hyperboloidStationaryPt_sq {a : ℝ} (ha : |a| < 1) :
    √(1 + (hyperboloidStationaryPt a) ^ 2) = (√(1 - a ^ 2))⁻¹ := by
  rw [one_add_hyperboloidStationaryPt_sq ha, Real.sqrt_inv]

/-- For $|a| < 1$, `hyperboloidStationaryPt a` is a critical point of `hyperboloidPhase a`. -/
theorem deriv_hyperboloidPhase_stationaryPt {a : ℝ} (ha : |a| < 1) :
    deriv (hyperboloidPhase a) (hyperboloidStationaryPt a) = 0 := by
  have hs : 0 < √(1 - a ^ 2) := Real.sqrt_pos.mpr (one_sub_sq_pos_of_abs_lt_one ha)
  rw [deriv_hyperboloidPhase, sqrt_one_add_hyperboloidStationaryPt_sq ha,
    hyperboloidStationaryPt_def]
  field_simp [hs.ne']
  ring

/-- For $|a| < 1$, `hyperboloidStationaryPt a` is the unique critical point of `hyperboloidPhase a`
on `ℝ`. -/
theorem deriv_hyperboloidPhase_eq_zero_iff {a q : ℝ} (ha : |a| < 1) :
    deriv (hyperboloidPhase a) q = 0 ↔ q = hyperboloidStationaryPt a := by
  have hmono : StrictMono (deriv (hyperboloidPhase a)) :=
    strictMono_of_deriv_pos (deriv_deriv_hyperboloidPhase_pos a)
  constructor
  · intro h0
    exact hmono.injective (h0.trans (deriv_hyperboloidPhase_stationaryPt ha).symm)
  · rintro rfl
    exact deriv_hyperboloidPhase_stationaryPt ha

/-- At the stationary momentum $q_*(a)$, the hyperboloid phase evaluates to $\sqrt{1 - a^2}$. -/
theorem hyperboloidPhase_stationaryPt {a : ℝ} (ha : |a| < 1) :
    hyperboloidPhase a (hyperboloidStationaryPt a) = √(1 - a ^ 2) := by
  have hpos : 0 < 1 - a ^ 2 := one_sub_sq_pos_of_abs_lt_one ha
  have hs : 0 < √(1 - a ^ 2) := Real.sqrt_pos.mpr hpos
  rw [hyperboloidPhase_apply, sqrt_one_add_hyperboloidStationaryPt_sq ha,
    hyperboloidStationaryPt_def]
  field_simp [hs.ne']
  exact (Real.sq_sqrt hpos.le).symm

/-- At the stationary momentum $q_*(a)$, the second derivative evaluates to
$(1 - a^2)\sqrt{1 - a^2} = (1 - a^2)^{3 / 2}$. -/
theorem deriv_deriv_hyperboloidPhase_stationaryPt {a : ℝ} (ha : |a| < 1) :
    deriv (deriv (hyperboloidPhase a)) (hyperboloidStationaryPt a) =
      (1 - a ^ 2) * √(1 - a ^ 2) := by
  rw [deriv_deriv_hyperboloidPhase, one_add_hyperboloidStationaryPt_sq ha,
    Real.sqrt_inv, ← mul_inv, inv_inv]

/-- Uniform exterior non-stationarity bound for $|a| < 1$: there exists $c_0 > 0$ such that
$|\Psi_a'(q)| \ge c_0$ whenever $|q - q_*(a)| \ge 1$. -/
theorem exists_pos_le_abs_deriv_hyperboloidPhase_exterior {a : ℝ} (ha : |a| < 1) :
    ∃ c₀ > 0, ∀ q : ℝ, 1 ≤ |q - hyperboloidStationaryPt a| →
      c₀ ≤ |deriv (hyperboloidPhase a) q| := by
  have hmono : StrictMono (deriv (hyperboloidPhase a)) :=
    strictMono_of_deriv_pos (deriv_deriv_hyperboloidPhase_pos a)
  have hcrit := deriv_hyperboloidPhase_stationaryPt ha
  set q₀ : ℝ := hyperboloidStationaryPt a
  set cL : ℝ := -deriv (hyperboloidPhase a) (q₀ - 1)
  set cR : ℝ := deriv (hyperboloidPhase a) (q₀ + 1)
  have hcL : 0 < cL := by
    have : deriv (hyperboloidPhase a) (q₀ - 1) < deriv (hyperboloidPhase a) q₀ :=
      hmono (by linarith)
    linarith
  have hcR : 0 < cR := by
    have : deriv (hyperboloidPhase a) q₀ < deriv (hyperboloidPhase a) (q₀ + 1) :=
      hmono (by linarith)
    linarith
  refine ⟨min cL cR, lt_min hcL hcR, fun q hq ↦ ?_⟩
  rcases le_abs.mp hq with hpos | hneg
  · have hle : deriv (hyperboloidPhase a) (q₀ + 1) ≤ deriv (hyperboloidPhase a) q :=
      hmono.monotone (by linarith)
    rw [abs_of_pos (by linarith)]
    exact (min_le_right _ _).trans hle
  · have hle : deriv (hyperboloidPhase a) q ≤ deriv (hyperboloidPhase a) (q₀ - 1) :=
      hmono.monotone (by linarith)
    rw [abs_of_neg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)

/-! ### Subluminal Dispersive Stationary Phase Asymptotics ($|a| < 1$) -/

/-- Subluminal ($|a| < 1$) dispersive stationary phase asymptotics for Bochner integrable amplitudes
$g \in C^1(\mathbb{R}; \mathbb{C})$ satisfying $g, g' \in L^1(\mathbb{R})$. -/
theorem tendsto_stationaryPhase1D_hyperboloidPhase {a : ℝ} {g : ℝ → ℂ}
    (ha : |a| < 1) (hg : ContDiff ℝ 1 g)
    (hg_int : Integrable g) (hdg_int : Integrable (deriv g)) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((lam * √(1 - a ^ 2) : ℝ) : ℂ)) *
        ∫ q : ℝ, Complex.exp (Complex.I * ((lam * hyperboloidPhase a q : ℝ) : ℂ)) * g q)
      atTop
      (𝓝 (((√(2 * Real.pi / ((1 - a ^ 2) * √(1 - a ^ 2))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * g (hyperboloidStationaryPt a))) := by
  have h := tendsto_stationaryPhase1D_of_secondDeriv_pos
    (contDiff_hyperboloidPhase a) (deriv_hyperboloidPhase_stationaryPt ha)
    (deriv_deriv_hyperboloidPhase_pos a) hg hg_int hdg_int
  rwa [hyperboloidPhase_stationaryPt ha, deriv_deriv_hyperboloidPhase_stationaryPt ha] at h

/-- Subluminal ($|a| < 1$) dispersive stationary phase convergence and asymptotics for conditionally
convergent $C^1$ amplitudes satisfying $\lim_{q \to \pm\infty} g(q) = 0$ and
$g' \in L^1(\mathbb{R})$, without requiring $g \in L^1(\mathbb{R})$. -/
theorem tendsto_stationaryPhase1D_hyperboloidPhase_improper {a : ℝ} {g : ℝ → ℂ}
    (ha : |a| < 1) (hg : ContDiff ℝ 1 g)
    (hg_bot : Tendsto g atBot (𝓝 0)) (hg_top : Tendsto g atTop (𝓝 0))
    (hdg_int : Integrable (deriv g)) :
    (∀ lam : ℝ, 0 < lam → ∃ I_lam : ℂ,
      Tendsto (fun R : ℝ ↦
        ∫ q in (-R)..R,
          Complex.exp (Complex.I * ((lam * hyperboloidPhase a q : ℝ) : ℂ)) * g q)
        atTop (𝓝 I_lam)) ∧
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((lam * √(1 - a ^ 2) : ℝ) : ℂ)) *
        limUnder atTop (fun R : ℝ ↦
          ∫ q in (-R)..R,
            Complex.exp (Complex.I * ((lam * hyperboloidPhase a q : ℝ) : ℂ)) * g q))
      atTop
      (𝓝 (((√(2 * Real.pi / ((1 - a ^ 2) * √(1 - a ^ 2))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) * g (hyperboloidStationaryPt a))) := by
  have h := tendsto_stationaryPhase1D_improper_of_secondDeriv_pos
    (contDiff_hyperboloidPhase a) (deriv_hyperboloidPhase_stationaryPt ha)
    (deriv_deriv_hyperboloidPhase_pos a) hg hg_bot hg_top hdg_int
  rwa [hyperboloidPhase_stationaryPt ha, deriv_deriv_hyperboloidPhase_stationaryPt ha] at h

/-! ### Lorentzian and Odd-Rational Positive Witnesses and Superluminal Sharpness -/

private lemma contDiff_lorentzian {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : ℝ ↦ ((1 + q ^ 2 : ℝ) : ℂ)⁻¹) := by
  have hreal : ContDiff ℝ n (fun q : ℝ ↦ (1 + q ^ 2)⁻¹) :=
    (contDiff_const.add (contDiff_id.pow 2)).inv fun q ↦ by positivity
  have heq : (fun q : ℝ ↦ ((1 + q ^ 2 : ℝ) : ℂ)⁻¹) =
      Complex.ofRealCLM ∘ fun q : ℝ ↦ (1 + q ^ 2)⁻¹ := by
    ext q; simp
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp hreal

private lemma integrable_lorentzian :
    Integrable (fun q : ℝ ↦ ((1 + q ^ 2 : ℝ) : ℂ)⁻¹) := by
  refine integrable_of_norm_le_div_one_add_sq (C := 1)
    (contDiff_lorentzian (n := 1)).continuous fun q ↦ ?_
  have hpos : 0 < 1 + q ^ 2 := by positivity
  rw [norm_inv, Complex.norm_of_nonneg hpos.le, one_div]

private lemma deriv_lorentzian (q : ℝ) :
    deriv (fun y : ℝ ↦ ((1 + y ^ 2 : ℝ) : ℂ)⁻¹) q =
      (((-(2 * q) / (1 + q ^ 2) ^ 2 : ℝ)) : ℂ) := by
  have hsq : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * q) q := by
    simpa using (hasDerivAt_pow 2 q).const_add 1
  have hinv : HasDerivAt (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) (-(2 * q) / (1 + q ^ 2) ^ 2) q :=
    hsq.inv (by positivity)
  have hc : HasDerivAt (fun y : ℝ ↦ (((1 + y ^ 2)⁻¹ : ℝ) : ℂ))
      (((-(2 * q) / (1 + q ^ 2) ^ 2 : ℝ)) : ℂ) q :=
    hinv.ofReal_comp
  have hfn : (fun y : ℝ ↦ (((1 + y ^ 2)⁻¹ : ℝ) : ℂ)) =
      fun y : ℝ ↦ ((1 + y ^ 2 : ℝ) : ℂ)⁻¹ := by
    ext y; simp
  rw [← hfn]
  exact hc.deriv

private lemma integrable_deriv_lorentzian :
    Integrable (deriv (fun q : ℝ ↦ ((1 + q ^ 2 : ℝ) : ℂ)⁻¹)) := by
  have hcont : Continuous (deriv (fun q : ℝ ↦ ((1 + q ^ 2 : ℝ) : ℂ)⁻¹)) :=
    (contDiff_lorentzian (n := 1)).continuous_deriv_one
  refine integrable_of_norm_le_div_one_add_sq (C := 1) hcont fun q ↦ ?_
  have hpos : 0 < 1 + q ^ 2 := by positivity
  rw [deriv_lorentzian, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos (pow_pos hpos 2)]
  have h2q : 2 * |q| ≤ 1 + q ^ 2 := by
    nlinarith [sq_nonneg (1 - |q|), sq_abs q]
  calc
    2 * |q| / (1 + q ^ 2) ^ 2 ≤ (1 + q ^ 2) / (1 + q ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right h2q (by positivity)
    _ = 1 / (1 + q ^ 2) := by field_simp [hpos.ne']

/-- Concrete subluminal ($a = 0$) stationary-phase benchmark witness for the Lorentzian amplitude
$g_0(q) = (1 + q^2)^{-1}$. -/
theorem tendsto_stationaryPhase1D_hyperboloidPhase_zero_lorentzian :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) * Complex.exp (-Complex.I * (lam : ℂ)) *
        ∫ q : ℝ, Complex.exp (Complex.I * ((lam * √(1 + q ^ 2) : ℝ) : ℂ)) *
          ((1 + q ^ 2 : ℝ) : ℂ)⁻¹)
      atTop
      (𝓝 (((√(2 * Real.pi) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ)))) := by
  have ha : |(0 : ℝ)| < 1 := by norm_num
  have h := tendsto_stationaryPhase1D_hyperboloidPhase ha contDiff_lorentzian
    integrable_lorentzian integrable_deriv_lorentzian
  simp only [zero_pow two_ne_zero, sub_zero, Real.sqrt_one, mul_one, div_one,
    hyperboloidStationaryPt_zero, add_zero, Complex.ofReal_one, inv_one,
    hyperboloidPhase_apply, zero_mul] at h
  exact h

/-- The leading-order asymptotic coefficient $\sqrt{2\pi}\,e^{i \pi / 4}$ of the $a = 0$ Lorentzian
hyperboloid integral is non-zero. -/
theorem tendsto_stationaryPhase1D_hyperboloidPhase_zero_lorentzian_ne_zero :
    (((√(2 * Real.pi) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4 : ℂ))) ≠ 0 :=
  mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne')
    (Complex.exp_ne_zero _)

/-- Concrete subluminal ($|a| < 1$) improper stationary-phase witness for the non-$L^1(\mathbb{R})$
odd rational amplitude $g_1(q) = q / (1 + q^2)$. -/
theorem tendsto_stationaryPhase1D_hyperboloidPhase_improper_odd_rational {a : ℝ} (ha : |a| < 1) :
    (∀ lam : ℝ, 0 < lam → ∃ I_lam : ℂ,
      Tendsto (fun R : ℝ ↦
        ∫ q in (-R)..R,
          Complex.exp (Complex.I * ((lam * hyperboloidPhase a q : ℝ) : ℂ)) *
            ((q : ℂ) / ((1 + q ^ 2 : ℝ) : ℂ)))
        atTop (𝓝 I_lam)) ∧
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((lam * √(1 - a ^ 2) : ℝ) : ℂ)) *
        limUnder atTop (fun R : ℝ ↦
          ∫ q in (-R)..R,
            Complex.exp (Complex.I * ((lam * hyperboloidPhase a q : ℝ) : ℂ)) *
              ((q : ℂ) / ((1 + q ^ 2 : ℝ) : ℂ))))
      atTop
      (𝓝 (((√(2 * Real.pi / ((1 - a ^ 2) * √(1 - a ^ 2))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi / 4 : ℂ)) *
        ((hyperboloidStationaryPt a : ℂ) /
          ((1 + (hyperboloidStationaryPt a) ^ 2 : ℝ) : ℂ)))) := by
  let g₁ : ℝ → ℂ := fun q ↦ (q : ℂ) / ((1 + q ^ 2 : ℝ) : ℂ)
  have hg₁_eq : g₁ = fun q : ℝ ↦ ((q / (1 + q ^ 2) : ℝ) : ℂ) := by
    ext q; simp [g₁]
  have hg₁_cd : ContDiff ℝ 1 g₁ := by
    rw [hg₁_eq]
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun q ↦ by positivity)
  have hg₁_top : Tendsto g₁ atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    dsimp only [g₁]
    have hpos : 0 < 1 + q ^ 2 := by positivity
    rw [norm_div, Complex.norm_of_nonneg hq.le, Complex.norm_of_nonneg hpos.le,
      div_le_iff₀ hpos]
    have hmul : q⁻¹ * q ^ 2 = q := by field_simp [hq.ne']
    nlinarith [inv_pos.mpr hq]
  have hg₁_bot : Tendsto g₁ atBot (𝓝 0) := by
    have hneg_zero : Tendsto (fun q : ℝ ↦ (-q)⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_neg_atBot_atTop
    refine squeeze_zero_norm' ?_ hneg_zero
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with q hq
    dsimp only [g₁]
    have hnq : 0 < -q := by linarith
    have hpos : 0 < 1 + q ^ 2 := by positivity
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hq,
      Complex.norm_of_nonneg hpos.le, div_le_iff₀ hpos]
    have hmul : (-q)⁻¹ * q ^ 2 = -q := by field_simp [hnq.ne']
    nlinarith [inv_pos.mpr hnq]
  have hdg₁_eq : ∀ q : ℝ,
      deriv g₁ q = (((1 - q ^ 2) / (1 + q ^ 2) ^ 2 : ℝ) : ℂ) := fun q ↦ by
    rw [hg₁_eq]
    have hsq : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * q) q := by
      simpa using (hasDerivAt_pow 2 q).const_add 1
    have hquot : HasDerivAt (fun y : ℝ ↦ y / (1 + y ^ 2))
        ((1 - q ^ 2) / (1 + q ^ 2) ^ 2) q := by
      refine ((hasDerivAt_id q).div hsq (by positivity)).congr_deriv ?_
      dsimp only [id]; ring
    exact hquot.ofReal_comp.deriv
  have hdg₁_int : Integrable (deriv g₁) := by
    refine integrable_of_norm_le_div_one_add_sq (C := 1) hg₁_cd.continuous_deriv_one fun q ↦ ?_
    have hpos : 0 < 1 + q ^ 2 := by positivity
    rw [hdg₁_eq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hpos 2)]
    have habs : |1 - q ^ 2| ≤ 1 + q ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg q], by nlinarith [sq_nonneg q]⟩
    calc
      |1 - q ^ 2| / (1 + q ^ 2) ^ 2 ≤ (1 + q ^ 2) / (1 + q ^ 2) ^ 2 :=
        div_le_div_of_nonneg_right habs (by positivity)
      _ = 1 / (1 + q ^ 2) := by field_simp [hpos.ne']
  exact tendsto_stationaryPhase1D_hyperboloidPhase_improper ha hg₁_cd hg₁_bot hg₁_top hdg₁_int

/-- Uniform reverse-triangle lower bound on the hyperboloid phase derivative:
$|\Psi_a'(q)| \ge |a| - 1$ for all $a, q \in \mathbb{R}$ (strictly positive when $|a| > 1$). -/
theorem sub_one_le_abs_deriv_hyperboloidPhase (a q : ℝ) :
    |a| - 1 ≤ |deriv (hyperboloidPhase a) q| := by
  rw [deriv_hyperboloidPhase]
  have hs_pos : 0 < √(1 + q ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hq_le : |q / √(1 + q ^ 2)| ≤ 1 := by
    rw [abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos, one_mul]
    exact Real.abs_le_sqrt (by linarith)
  have htri : |a| ≤ |q / √(1 + q ^ 2) + a| + |q / √(1 + q ^ 2)| := by
    have := abs_sub_le a (-q / √(1 + q ^ 2)) 0
    have heq1 : a - -q / √(1 + q ^ 2) = q / √(1 + q ^ 2) + a := by ring
    have heq2 : |-q / √(1 + q ^ 2) - 0| = |q / √(1 + q ^ 2)| := by
      rw [sub_zero, neg_div, abs_neg]
    rw [sub_zero, heq1, heq2] at this
    exact this
  linarith

private lemma integrable_deriv_div_lorentzian_of_one_lt_abs {a : ℝ} (ha : 1 < |a|) :
    (∀ q : ℝ, DifferentiableAt ℝ
      (fun y ↦ ((1 + y ^ 2 : ℝ) : ℂ)⁻¹ / ((deriv (hyperboloidPhase a) y : ℝ) : ℂ)) q) ∧
    Integrable (fun q ↦ deriv
      (fun y ↦ ((1 + y ^ 2 : ℝ) : ℂ)⁻¹ / ((deriv (hyperboloidPhase a) y : ℝ) : ℂ)) q) := by
  set c₀ : ℝ := |a| - 1
  have hc₀ : 0 < c₀ := by linarith
  have hlb : ∀ q : ℝ, c₀ ≤ |deriv (hyperboloidPhase a) q| :=
    sub_one_le_abs_deriv_hyperboloidPhase a
  have hΨ : ContDiff ℝ 2 (hyperboloidPhase a) := contDiff_hyperboloidPhase a
  refine ⟨fun q ↦ ((contDiff_lorentzian (n := 1)).differentiable one_ne_zero q).div
      (Complex.ofRealCLM.differentiableAt.comp q (hΨ.differentiable_deriv_two q))
      (Complex.ofReal_ne_zero.mpr fun h0 ↦ by
        have := hlb q; rw [h0, abs_zero] at this; linarith), ?_⟩
  rw [← integrableOn_univ]
  refine integrableOn_deriv_div_deriv_of_bdd MeasurableSet.univ hc₀
    (B := 1 / c₀ ^ 2) hΨ (contDiff_lorentzian (n := 1))
    (fun q _ ↦ hlb q) (fun q _ ↦ ?_)
    integrable_lorentzian.integrableOn integrable_deriv_lorentzian.integrableOn
  rw [deriv_deriv_hyperboloidPhase, abs_of_pos (by positivity)]
  have h1 : ((1 + q ^ 2) * √(1 + q ^ 2))⁻¹ ≤ 1 := by
    have hs1 : 1 ≤ √(1 + q ^ 2) := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg q])
    have hge1 : 1 ≤ (1 + q ^ 2) * √(1 + q ^ 2) := by nlinarith [sq_nonneg q, hs1]
    exact inv_le_one_of_one_le₀ hge1
  have hsq_lb : c₀ ^ 2 ≤ (deriv (hyperboloidPhase a) q) ^ 2 := by
    rw [← sq_abs (deriv (hyperboloidPhase a) q)]
    exact pow_le_pow_left₀ hc₀.le (hlb q) 2
  exact div_le_div₀ zero_le_one h1 (sq_pos_of_pos hc₀) hsq_lb

/-- Superluminal ($|a| > 1$) rapid $\mathcal{O}(\lambda^{-1})$ decay for the Lorentzian hyperboloid
oscillatory integral. -/
theorem isBigO_integral_hyperboloidPhase_lorentzian_of_one_lt_abs {a : ℝ} (ha : 1 < |a|) :
    (fun lam : ℝ ↦ ∫ q : ℝ,
      Complex.exp (Complex.I * ((lam * hyperboloidPhase a q : ℝ) : ℂ)) *
        ((1 + q ^ 2 : ℝ) : ℂ)⁻¹) =O[atTop]
      (fun lam : ℝ ↦ lam⁻¹) := by
  obtain ⟨hq_diff, hdq_int⟩ := integrable_deriv_div_lorentzian_of_one_lt_abs ha
  exact isBigO_integral_cexp_mul (c₀ := |a| - 1) (by linarith)
    (fun q ↦ (contDiff_hyperboloidPhase (n := 1) a).differentiable one_ne_zero q)
    hq_diff (sub_one_le_abs_deriv_hyperboloidPhase a) integrable_lorentzian hdq_int

/-- Superluminal ($|a| > 1$) $o(\lambda^{-1 / 2})$ vanishing for the Lorentzian hyperboloid
oscillatory integral, demonstrating sharpness of the subluminal $|a| < 1$ hypothesis. -/
theorem tendsto_sqrt_mul_integral_hyperboloidPhase_lorentzian_zero_of_one_lt_abs
    {a : ℝ} (ha : 1 < |a|) :
    Tendsto
      (fun lam : ℝ ↦ ((√lam : ℝ) : ℂ) *
        ∫ q : ℝ, Complex.exp (Complex.I * ((lam * hyperboloidPhase a q : ℝ) : ℂ)) *
          ((1 + q ^ 2 : ℝ) : ℂ)⁻¹)
      atTop (𝓝 0) := by
  obtain ⟨hq_diff, hdq_int⟩ := integrable_deriv_div_lorentzian_of_one_lt_abs ha
  exact tendsto_sqrt_mul_integral_cexp_mul_zero (c₀ := |a| - 1) (by linarith)
    (fun q ↦ (contDiff_hyperboloidPhase (n := 1) a).differentiable one_ne_zero q)
    hq_diff (sub_one_le_abs_deriv_hyperboloidPhase a) integrable_lorentzian hdq_int

end Asymptotics
